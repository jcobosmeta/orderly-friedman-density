"""The compiled value sets (friedman/orderly_engine.py) against the pure-Python ones."""

import random
import unittest
from fractions import Fraction
from math import gcd

import numpy as np

from friedman import orderly, orderly_base as ob, orderly_engine as oe

U = np.uint64


def ref_values(dig, base, memo):
    """orderly_base.values with every result normalized (Fraction(k, 1) -> k): the closure the
    rules define. orderly._combine leaves a + b and a·b of two fractions as Fraction(k, 1), and
    then skips them as exponents (type(b) is int), so its sets can be slightly smaller."""
    got = memo.get((base, dig))
    if got is not None:
        return got
    out = set()
    c = ob.chunk_value(dig, base)
    if c is not None:
        out.add(c)
    for i in range(1, len(dig)):
        tmp = set()
        orderly._combine(ref_values(dig[:i], base, memo), ref_values(dig[i:], base, memo), tmp)
        out |= {orderly._norm(v) if type(v) is Fraction else v for v in tmp}
    out |= {-v for v in out}
    memo[base, dig] = frozenset(out)
    return memo[base, dig]


def _cases(seed=7):
    rng = random.Random(seed)
    out = []
    for base in (2, 3, 5, 7, 9, 10, 16):
        for L in range(1, 6):
            for _ in range(5):
                dig = tuple(rng.randrange(0, base) for _ in range(L))
                if L > 1 and rng.random() < 0.5:
                    dig = (rng.randrange(1, base),) + dig[1:]
                out.append((base, dig))
    out += [(9, (3, 5, 7, 3, 5, 7)), (10, (2, 3, 5, 7, 2, 3)), (7, (3, 4, 5, 6, 3, 4)), (5, (2, 3, 4, 2, 3, 4))]
    return out


class Arithmetic(unittest.TestCase):

    def test_divlu(self):
        rng = random.Random(1)
        for _ in range(5000):
            v = rng.randrange(1, 2 ** rng.randrange(1, 65))
            u1, u0 = rng.randrange(0, v), rng.randrange(0, 2**64)
            q, r = oe._divlu(U(u1), U(u0), U(v))
            self.assertEqual((int(q), int(r)), divmod(u1 * 2**64 + u0, v))

    def test_rational_ops(self):
        rng = random.Random(2)

        def rnd():
            return rng.randrange(0, 2 ** rng.choice([1, 2, 8, 20, 32, 40, 60, 63, 64]))

        for _ in range(20000):
            p, q, r, s = rnd(), rnd() or 1, rnd(), rnd() or 1
            if rng.random() < 0.3:
                s = q
            g = gcd(p, q)
            p, q = p // g, q // g
            g = gcd(r, s)
            r, s = r // g, s // g
            a, b = Fraction(p, q), Fraction(r, s)
            for fn, want in ((lambda: oe._addsub(U(p), U(q), U(r), U(s), False), a + b),
                             (lambda: oe._addsub(U(p), U(q), U(r), U(s), True), abs(a - b)),
                             (lambda: oe._mul(U(p), U(q), U(r), U(s)), a * b)):
                ok, n, d = fn()
                fits = want.numerator < 2**64 and want.denominator < 2**64
                self.assertEqual(ok, fits, (p, q, r, s))
                if ok:
                    self.assertEqual((int(n), int(d)), (want.numerator, want.denominator))

    def test_radical_free(self):
        rng = random.Random(3)
        vs = [0, 1, 2, 3, 4, 8, 9, 12, 2**63, 2**64 - 1, 3**40, (2**32 - 1) ** 2, 7**22, 6**24,
              (2**21 + 1) ** 3, 2**62 + 1] + [rng.randrange(2, 2**64) for _ in range(300)] + \
             [rng.randrange(2, 3000) ** rng.randrange(2, 6) for _ in range(300)]
        got = oe.radical_free_mask(np.array(vs, np.uint64))
        self.assertEqual(got.tolist(), [ob.radical_free(v) for v in vs])

    def test_factor(self):
        rng = random.Random(4)
        ns = [1, 2, 97, 2**61 - 1, (2**31 - 1) * (2**31 + 11), 4294967291 * 4294967279,
              999983 * 1000003, 1009**2, 1009**6, 2**64 - 1] + [rng.randrange(2, 2**64) for _ in range(200)]
        ps = np.empty(64, np.uint64)
        es = np.empty(64, np.int64)
        for n in ns:
            k = oe._factor(U(n), ps, es)
            self.assertEqual({int(ps[i]): int(es[i]) for i in range(k)}, ob.factor(n), n)


class ValueSets(unittest.TestCase):

    def test_match_reference(self):
        memo = {}
        for base, dig in _cases():
            want = ref_values(dig, base, memo)
            self.assertEqual(oe.values(dig, base), want, (base, dig))

    def test_superset_of_orderly_base(self):
        # the unnormalized Python sets are subsets (equal on most strings)
        for base, dig in _cases()[::7]:
            self.assertLessEqual(ob.values(dig, base), oe.values(dig, base), (base, dig))

    def test_ints_only(self):
        for base, dig in _cases()[::3]:
            sets = oe.ValueSets(base)
            n, d = sets.get(dig)
            want = np.sort(n[d == 1]).tolist()
            self.assertEqual(oe.ValueSets(base).ints(dig).tolist(), want, (base, dig))

    def test_disk_cache(self):
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp:
            a = oe.ValueSets(7, Path(tmp), disk_len=3)
            n1, d1 = a.get((3, 4, 5, 6))
            i1 = a.ints((4, 5, 6, 3))
            b = oe.ValueSets(7, Path(tmp), disk_len=3)  # reads them back
            n2, d2 = b.get((3, 4, 5, 6))
            self.assertEqual(sorted(zip(n1.tolist(), d1.tolist())), sorted(zip(n2.tolist(), d2.tolist())))
            self.assertEqual(b.ints((4, 5, 6, 3)).tolist(), i1.tolist())

    def test_cap(self):
        # numerators and denominators up to 2^64 − 1: 3^40 and 3^−40 fit, 3^41 doesn't
        vals = set(zip(*(x.tolist() for x in oe.ValueSets(10).get((3, 4, 0)))))
        self.assertIn((3**40, 1), vals)
        self.assertIn((1, 3**40), vals)
        n, d = oe.ValueSets(10).get((3, 4, 1))
        self.assertTrue(all(int(v) % 3**41 for v in n.tolist() if v))
        self.assertTrue(all(int(v) % 3**41 for v in d.tolist()))


class Certificate(unittest.TestCase):

    def _ref_slot_sets(self, base, pattern, max_len):
        """orderly_base.slot_sets from the normalized reference sets."""
        memo = {}
        P = len(pattern)
        S = {"x": {}, "u": {}, "y": {}, "z": {}, "zbig": {}}
        for h in range(P):
            seen = set()
            for L in range(1, max_len + 1):
                vals = ref_values(oe.piece(pattern, h, L), base, memo)
                pos = {v for v in vals if type(v) is int and v >= 1} - seen
                seen |= pos
                S["u"][h, L] = {v for v in pos if v >= 2}
                S["x"][h, L] = {v for v in S["u"][h, L] if ob.radical_free(v)}
                S["y"][h, L] = 2 * len(pos)
                S["z"][h, L] = len(pos)
                S["zbig"][h, L] = sum(1 for v in pos if v >= 73)
        return S

    def test_slot_sets_and_pairs(self):
        for base, pattern, L in ((7, (3, 4), 5), (9, (3, 5, 7), 5), (8, (2, 5, 7), 4)):
            want = self._ref_slot_sets(base, pattern, L)
            got = oe.slot_sets(base, pattern, L, cache=False)
            for k in ("x", "u"):
                self.assertEqual({key: set(v.tolist()) for key, v in got[k].items()}, want[k])
            for k in ("y", "z", "zbig"):
                self.assertEqual(got[k], want[k])
            self.assertEqual(oe.xu_pairs(got), ob.xu_pairs(want))

    def test_counts_cover_orderly_base(self):
        # every positive integer orderly_base counts, the engine counts too
        S1 = ob.slot_sets(7, (3, 4, 5, 6), 5)
        S2 = oe.slot_sets(7, (3, 4, 5, 6), 5, cache=False)
        for h, L in S1["u"]:
            total = lambda S: sum(S["z"][h, K] for K in range(1, L + 1))
            self.assertGreaterEqual(total(S2), total(S1))

    def test_base_7_and_8_proved(self):
        r = oe.certificate(7, (3, 4, 5, 6), 6, verbose=False)
        self.assertTrue(r["proved"])
        self.assertEqual(r["height"], 2)
        r = oe.certificate(8, (3, 5, 7), 7, verbose=False)
        self.assertTrue(r["proved"])
        self.assertGreater(r["rho"], 1.0)


if __name__ == "__main__":
    unittest.main()
