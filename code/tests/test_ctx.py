"""Affine contexts and the second-moment certificate pieces (friedman/ctx_*.py)."""

import unittest
from fractions import Fraction

import numpy as np

from friedman import ctx_engine as ce
from friedman import ctx_tables as ct
from friedman import orderly_engine as oe


def _vals(dig, base):
    return oe.values(dig, base)  # exact, both signs


def _ref(pre, post, base, memo):
    """Contexts T -> U*T + Y of [pre][T][post], by the definition: the path from the root to T, each
    step a value of the next piece outward (right: A±c, A*c, A/c; left: c±A, c*A)."""
    key = (pre, post)
    if key in memo:
        return memo[key]
    out = {(Fraction(1), Fraction(0))} if not pre and not post else set()
    for k in range(len(post)):
        for U, Y in _ref(pre, post[:k], base, memo):
            for c in _vals(post[k:], base):
                out |= {(U, Y + c), (U, Y - c), (U * c, Y * c)}
                if c:
                    out.add((U / c, Y / c))
    for j in range(1, len(pre) + 1):
        for U, Y in _ref(pre[j:], post, base, memo):
            for c in _vals(pre[:j], base):
                out |= {(U, c + Y), (-U, c - Y), (c * U, c * Y)}
    out = {(U, Y) for U, Y in out if U != 0 and U.numerator < 2**64 and U.denominator < 2**64
           and abs(Y.numerator) < 2**64 and Y.denominator < 2**64}
    memo[key] = out
    return out


def _canon_ints(S):
    out = set()
    for U, Y in S:
        if U < 0:
            U, Y = -U, -Y
        if U.denominator == 1 and Y.denominator == 1:
            out.add((int(U), int(Y)))
    return out


class Contexts(unittest.TestCase):

    def test_engine_matches_definition(self):
        base, pat = 10, (3, 5, 7)
        cx = ce.Contexts(base, pat)
        memo = {}
        dig = lambda ph, n: tuple(pat[(ph + i) % 3] for i in range(n))
        for (a, i, g, k) in [(0, 0, 0, 2), (0, 1, 1, 1), (1, 2, 0, 1), (2, 1, 2, 2), (0, 3, 1, 0), (1, 0, 2, 3)]:
            A = cx.ints(a, i, g, k)
            got = {(int(r[0]), -int(r[2]) if r[4] else int(r[2])) for r in A}
            want = _canon_ints(_ref(dig(a, i), dig(g, k), base, memo))
            self.assertEqual(got, want, (a, i, g, k))

    def test_unions_counts(self):
        # new integer contexts of class r = 0 (pre lengths 0, 3), start 0, post phase 0 (as first measured)
        C = ce.unions(10, (3, 5, 7), 4, verbose=False)
        self.assertEqual([len(C[0, 0, 0, m]) for m in range(1, 5)], [3, 19, 183, 1321])
        # (1, 0) (no context) is never counted, and the sets of one (h, r, g) are disjoint
        for (h, r, g, m), A in C.items():
            self.assertFalse(np.any((A[:, 0] == 1) & (A[:, 2] == 0)))
            if m > 1:
                prev = {tuple(x) for x in C[h, r, g, m - 1].tolist()}
                self.assertFalse(prev & {tuple(x) for x in A.tolist()})


class Helpers(unittest.TestCase):

    def test_cooccurrence(self):
        rng = np.random.default_rng(1)
        sets = [np.unique(rng.integers(0, 60, size=n).astype(np.uint64)) for n in (10, 30, 25, 0)]
        M = ct.cooccurrence(sets)
        for a in range(4):
            for b in range(4):
                self.assertEqual(M[a, b], len(set(sets[a].tolist()) & set(sets[b].tolist())))

    def test_cooccurrence_repeated_keys(self):
        # fingerprint keys can repeat inside a set: intersections stay upper bounds, the diagonal counts records
        sets = [np.array([5, 5, 7], np.uint64), np.array([5, 5, 5], np.uint64), np.array([5], np.uint64)]
        M = ct.cooccurrence(sets)
        self.assertEqual([M[0, 0], M[1, 1], M[2, 2]], [3, 3, 1])
        self.assertEqual([M[0, 1], M[0, 2], M[1, 2]], [2, 1, 1])

    def test_hash_collision_is_harmless(self):
        # two contexts with the same 64-bit hash (referee report, 8 Nov 2026): (U, Y) = (2, 0) and (3, 14321346784865822271)
        rows = np.array([[2, 1, 0, 1, 0], [3, 1, 14321346784865822271, 1, 0]], np.uint64)
        h = ct._ctx_hash(rows)
        self.assertEqual(h[0], h[1])
        C = {'ab': rows, 'a': rows[:1], 'b': rows[1:], 'b2': rows[1:]}
        cks = ['ab', 'a', 'b', 'b2']
        M = ct.cooccurrence(ct.ctx_ids(C, cks))
        self.assertEqual(M[0, 0], 2)
        self.assertEqual([M[0, 1], M[0, 2], M[1, 2], M[2, 3]], [1, 1, 0, 1])
        BP = ct.ctx_badpairs(C, cks, [(0, 1)], {(0, 1): np.array([2], np.uint64)})
        self.assertEqual(BP[0, 0, 0, 0], 1)  # x = 2 divides U = 2 only
        self.assertEqual(BP[0, 0, 1, 1], 1)
        self.assertEqual([BP[0, 0, 2, 2], BP[0, 0, 2, 3], BP[0, 0, 1, 2]], [0, 0, 0])

    def test_big_buckets_group_exactly(self):
        from friedman import ctx_tables_big as cb
        A3 = np.array([[2, 0, 0], [3, 14321346784865822271, 0]], np.uint64)
        h = cb._hash3(A3)
        self.assertEqual(h[0], h[1])
        # set 0 = {A}, set 1 = {B}, set 2 = {B}, as bucket rows (hash, U, |Y|, sign, set id)
        rows = np.column_stack([h[[1, 0, 1]], A3[[1, 0, 1]], np.array([1, 0, 2], np.uint64)])
        A, gid, shared = cb.exact_groups(rows)
        self.assertEqual(shared, 1)
        CC = np.zeros((3, 3), np.int64)
        ct._cooc_acc(CC, gid, A[:, 4].astype(np.int64))
        self.assertEqual(CC.tolist(), [[1, 0, 0], [0, 1, 1], [0, 1, 1]])
        mkeys, mvals, maxx = ct._xmap([(0, 1)], {(0, 1): np.array([2], np.uint64)})
        BP = np.zeros((1, 1, 3, 3), np.int32)
        cb._badpair_acc(BP, gid, A[:, 1].copy(), A[:, 4].astype(np.int64), mkeys, mvals, maxx)
        self.assertEqual(BP[0, 0].tolist(), [[1, 0, 0], [0, 0, 0], [0, 0, 0]])

    def test_merge_and_mark(self):
        a = np.array([1, 4, 7, 9, 12], np.uint64)
        b = np.array([2, 4, 9, 10, 12, 15], np.uint64)
        self.assertEqual(ct._merge_count(a, b), 3)
        q = np.array([4, 4, 5, 12], np.uint64)
        rows = np.array([3, 0, 1, 2], np.int64)
        bits = ct._mark(q, rows, b, np.zeros(4, np.uint64), np.uint64(2))
        self.assertEqual(bits.tolist(), [2, 0, 2, 2])

    def test_inexact_lo(self):
        d = {'xlo0': np.array([5, 1, 2, 2, 3, 5, 5], np.float32), 'xlo0_ex': np.array([2, 5, 5], np.float32)}
        self.assertEqual(ct.inexact_lo(d).tolist(), [1.0, 2.0, 3.0, 5.0])

    def test_badpair(self):
        # x = 3 in both x pieces, contexts with U = 6 (twice, in sets 0 and 1) and U = 7
        xex = {(0, 1): np.array([3], np.uint64), (1, 1): np.array([3, 5], np.uint64)}
        pieces = [(0, 1), (1, 1)]
        C = {'a': np.array([[6, 1, 1, 1, 0], [7, 1, 0, 1, 0]], np.uint64), 'b': np.array([[6, 1, 1, 1, 0]], np.uint64)}
        BP = ct.ctx_badpairs(C, ['a', 'b'], pieces, xex)
        self.assertEqual(BP[0, 1, 0, 1], 1)  # x = 3 in both pieces, context (6, 1) in both sets
        self.assertEqual(BP[1, 1, 0, 0], 1)  # piece (1,1): only 3 divides 6; 7 has no divisor among {3, 5}
        self.assertEqual(BP[0, 0, 1, 1], 1)


class BruteForce(unittest.TestCase):
    """ctx_ops' layout and pair series against a direct enumeration of layouts by chain (friedman/ctx_bruteforce.py)."""

    @classmethod
    def setUpClass(cls):
        from friedman import ctx_bruteforce as cb
        cls.cb = cb
        cls.D = cb.random_sets(1)
        cls.T = cb.tables(cls.D)

    def test_pair_weight(self):
        from friedman import ctx_ops
        s = Fraction(1, 3)
        self.assertEqual(ctx_ops.pair_weight(s)(2, 5), s ** 7)
        self.assertEqual(ctx_ops.pair_weight((Fraction(2), Fraction(3)))(2, 1), 12)

    def test_random_tables(self):
        res = self.cb.compare(self.D, 8, verbose=False, T=self.T)
        self.assertTrue(self.cb.ok(res), self.cb.report(res))
        self.assertGreater(res['layouts'], 10000)
        # the operator counts some pairs of nonexistent layouts (x | U across slot types), never fewer pairs
        self.assertGreater(res['pairs_op'], res['pairs_bf'])
        self.assertEqual(res['pairs_op'], res['pairs_model'])

    def test_real_tables(self):
        cb = self.cb
        D = cb.real_sets(4, 3, rate=0.01, ctx_rate=0.02, small=8)
        res = cb.compare(D, 10, verbose=False)
        self.assertTrue(cb.ok(res), cb.report(res))
        self.assertGreaterEqual(res['levels'], 5)

    def test_table_builders_agree(self):
        cb = self.cb
        D = cb.random_sets(2, ML=4, MC=3, px=0.1, pu=0.1, py=0.1, pc=0.015)
        T = cb.tables(D)
        self.assertEqual(cb.helper_tables(D, T), [])
        self.assertEqual(cb.same_tables(T, cb.big_tables(D)), [])

    def test_exact_check_agrees_with_floats(self):
        # ctx_exact's two decisions (the last step of the base-10 proof) on both sides of the float
        # growth rates: layouts diverge at z = 1/(0.99 mu), not at 1/(1.02 mu); pairs are bounded at
        # s = 1/(1.01 sqrt(rho)), not at 1/(0.98 sqrt(rho)) (~20 s)
        from friedman import ctx_exact as cx, ctx_ops as co
        mu, rho, _ = co.summary(self.T)
        mu, t = Fraction(mu), Fraction(rho ** 0.5)
        self.assertTrue(cx.verify_single(self.T, 1 / (mu * Fraction(99, 100)), max_height=200, verbose=False)[0])
        self.assertFalse(cx.verify_single(self.T, 1 / (mu * Fraction(102, 100)), max_height=200, verbose=False)[0])
        self.assertTrue(cx.pair_bound(self.T, 1 / (t * Fraction(101, 100)), verbose=False)[0])
        self.assertFalse(cx.pair_bound(self.T, 1 / (t * Fraction(98, 100)), verbose=False)[0])

    def test_catches_broken_tables(self):
        import copy
        cb = self.cb
        # pairs between contexts and combos left out: an undercount
        T = copy.deepcopy(self.T)
        T['CUY'] = {}
        self.assertTrue(cb.compare(self.D, 8, verbose=False, T=T)['pair_under'])
        # shared x values between different pieces left out: an undercount
        T = copy.deepcopy(self.T)
        T['I']['x'] = np.diag(np.diag(T['I']['x']))
        self.assertTrue(cb.compare(self.D, 8, verbose=False, T=T)['pair_under'])
        # x | U layouts not subtracted: layouts no longer match
        T = copy.deepcopy(self.T)
        T['BAD'] = {k: 0 for k in T['BAD']}
        self.assertTrue(cb.compare(self.D, 8, verbose=False, T=T)['single_mismatch'])


if __name__ == "__main__":
    unittest.main()
