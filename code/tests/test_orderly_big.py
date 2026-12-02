"""Fingerprint value sets past the 64-bit cap (friedman/orderly_big.py): sound lower bounds."""

import random
import unittest
from fractions import Fraction

import numpy as np

from friedman import orderly, orderly_base as ob, orderly_big as big, orderly_engine as oe
from tests.test_orderly_engine import ref_values


def _lg(x: int) -> float:
    import math
    x = int(x)
    return math.log2(x) if x.bit_length() < 1000 else x.bit_length() - 60 + math.log2(x >> (x.bit_length() - 60))


def _val(n: int, p: int) -> int:
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


class AtCap64(unittest.TestCase):

    def test_same_as_exact_engine(self):
        rng = random.Random(3)
        for base in (3, 7, 9, 10):
            for L in range(1, 6):
                dig = (rng.randrange(1, base),) + tuple(rng.randrange(0, base) for _ in range(L - 1))
                bs = big.BigSets(base, 64).get(dig)
                self.assertTrue(all(bs.FL & big.F_EX))
                got = {Fraction(int(n), int(d)) for n, d in zip(bs.R[:, big.EN], bs.R[:, big.ED])}
                self.assertEqual(got, {abs(v) for v in oe.values(dig, base)}, (base, dig))
                for r, fl in zip(bs.R, bs.FL):  # residues and sign agree with the exact value
                    v = Fraction(int(r[big.EN]), int(r[big.ED])) * (-1 if fl & big.F_NEG else 1)
                    k1 = v.numerator % big.P1 * pow(v.denominator, -1, big.P1) * 2**64 % big.P1
                    self.assertEqual(k1, int(r[big.K1]))


class PastTheCap(unittest.TestCase):
    """Every record is a real value of the string, and every flag and bound holds."""

    @classmethod
    def setUpClass(cls):
        cls.cases = [(9, (3, 5, 7, 3, 5)), (9, (7, 3, 5, 7)), (10, (2, 3, 5, 7, 2)), (5, (2, 3, 4, 2, 3))]
        old = orderly.CAP_BITS, orderly.MAX_EXP
        orderly.CAP_BITS = orderly.MAX_EXP = 256
        try:
            memo = {}
            cls.refs = {c: ref_values(c[1], c[0], memo) for c in cls.cases}
        finally:
            orderly.CAP_BITS, orderly.MAX_EXP = old

    def test_records_sound(self):
        for base, dig in self.cases:
            bykey = {big.key_of(v): abs(v) for v in self.refs[base, dig]}
            bs = big.BigSets(base, 256).get(dig)
            self.assertGreaterEqual(len(bs), 0.99 * len(bykey))
            for r, f, fl in zip(bs.R, bs.F, bs.FL):
                v = bykey[int(r[big.K1]), int(r[big.K2])]  # a real value
                if fl & big.F_INT:
                    self.assertEqual(v.denominator, 1)
                    if v:
                        self.assertGreaterEqual(_lg(v.numerator), f[big.LO] - 1e-6)
                if fl & big.F_EX:
                    self.assertEqual(Fraction(int(r[big.EN]), int(r[big.ED])), v)
                if v:
                    self.assertLessEqual(_lg(v.numerator), f[big.HN] + 1e-6)
                    self.assertLessEqual(_lg(v.denominator), f[big.HD] + 1e-6)
                if fl & big.F_V64:
                    r64 = v.numerator * pow(v.denominator, -1, 2**64) % 2**64
                    self.assertIn(int(r[big.R64]), (r64, -r64 % 2**64))

    def test_certified_slots(self):
        pk = big.power_keys(256)
        pT = big._key_table(pk)
        cert = total = 0
        for base, dig in self.cases:
            bykey = {big.key_of(v): abs(v) for v in self.refs[base, dig]}
            s = big.BigSets(base, 256).ints(dig)
            isx, isu, isy, z80, vex, vlo = big.classify(s.R, s.F, s.FL, 256, 256, 256, pk, pT, 256, 257, 240)
            for i in range(len(s)):
                n = bykey[int(s.R[i, big.K1]), int(s.R[i, big.K2])].numerator
                if isx[i]:
                    self.assertTrue(ob.radical_free(n), n)
                if isu[i]:
                    self.assertGreaterEqual(n, 2)
                if isy[i]:
                    self.assertNotEqual(n, 0)
                for t, p in enumerate((2, 3, 5, 7)):
                    if n and vex[i, t] < 99:
                        self.assertEqual(vex[i, t], _val(n, p))
                    if n:
                        self.assertLessEqual(vlo[i, t], _val(n, p))
                if ob.radical_free(n):
                    total += 1
                    cert += bool(isx[i])
        self.assertGreater(cert, 0.98 * total)

    def test_power_keys(self):
        keys = {tuple(k) for k in big.power_keys(256).tolist()}
        self.assertIn(big.key_of(2**53), keys)
        self.assertIn(big.key_of(3**59), keys)
        self.assertNotIn(big.key_of(2**53 + 1), keys)
        self.assertNotIn(big.key_of(2**47), keys)  # k = 47 is tested by residues, not listed


class PairBound(unittest.TestCase):

    def test_xu_pairs_never_overcount(self):
        # W[x piece, u piece] <= the true number of pairs with x ∤ u (exact big integers)
        from friedman.orderly_engine import piece
        cap, pat, base, ML = 256, (3, 5, 7), 9, 4
        old = orderly.CAP_BITS, orderly.MAX_EXP
        orderly.CAP_BITS = orderly.MAX_EXP = cap
        try:
            memo = {}
            sets = big.BigSets(base, cap)
            D = big.piece_data(sets, pat, ML, cap, cap, cap, False, ckpt=False)
            W = big.xu_pairs(D)
            pk = big.power_keys(cap)
            pT = big._key_table(pk)
            X, Us = {}, {}
            for h in range(3):
                seen = set()
                for L in range(1, ML + 1):
                    dig = piece(pat, h, L)
                    bykey = {big.key_of(v): abs(v) for v in ref_values(dig, base, memo)}
                    s = sets.get(dig) if L < ML else sets.ints(dig)
                    keys = [(int(a), int(b)) for a, b in s.R[:, :2]]
                    ints = (s.FL & big.F_INT) != 0
                    new = np.array([bool(ints[i]) and keys[i] not in seen for i in range(len(s))], bool)
                    seen |= {keys[i] for i in range(len(s)) if ints[i]}
                    R, F, FL = s.R[new], s.F[new], s.FL[new]
                    isx, isu, *_ = big.classify(R, F, FL, cap, cap, cap, pk, pT, cap, big.z_min(cap),
                                                big.z_height(cap, cap))
                    vals = [bykey[int(a), int(b)].numerator for a, b in R[:, :2]]
                    X[h, L] = [v for v, f in zip(vals, isx) if f]
                    Us[h, L] = [v for v, f in zip(vals, isu) if f]
        finally:
            orderly.CAP_BITS, orderly.MAX_EXP = old
        for xk in X:
            self.assertEqual(len(X[xk]), D[xk]["nx"])
            for uk in Us:
                self.assertLessEqual(W[xk, uk], sum(1 for x in X[xk] for u in Us[uk] if u % x), (xk, uk))


class Streaming(unittest.TestCase):

    def test_streamed_integers_match(self):
        sets = big.BigSets(9, 1024)
        for dig in [(3, 5, 7, 3, 5, 7), (5, 7, 3, 5, 7)]:
            a = sets.ints(dig)
            want = set(zip(a.R[:, 0].tolist(), a.R[:, 1].tolist()))
            for full_len in (3, 4):
                b = big.ints_streamed(sets, dig, full_len, chunk=3000)
                self.assertEqual(set(zip(b.R[:, 0].tolist(), b.R[:, 1].tolist())), want)


class Certificate(unittest.TestCase):

    def test_matveev_bits(self):
        # 2^78 at heights 4096 (the slotted level 1), more for taller values; the 64-bit lemma's
        # 2^73 is above what it needs
        self.assertEqual(big.matveev_bits(4096, 4096, 4096), 78)
        self.assertLessEqual(big.matveev_bits(64, 64, 64), 73)
        self.assertGreater(big.matveev_bits(16384, 16384, 16384), 80)
        # the levels separate: slot-free x^z (z < 2^Z1A) below the slotted level 1
        for B in (64, 256, 4096, 16384):
            self.assertLess(B.bit_length() - 1 + big.z1a_bits(B, B, B), big.matveev_bits(B, B, B))
        self.assertEqual(big.z1a_bits(4096, 4096, 4096), 63)

    def test_saved_certificates_recheck(self):
        from pathlib import Path
        root = Path(__file__).resolve().parent.parent / "sequences" / "A080035"
        for name in ("certificate_b9_357.json", "certificate_b9_357_9digits.json", "certificate_b9_357_10digits.json"):
            r = big.recheck(root / name)
            self.assertTrue(r["proved"], name)
            self.assertGreater(r["rho"], 1.0)

    def test_growth_and_y_levels(self):
        # λ* (nested_growth) is where the float radius crosses 1; letting y range up to level
        # h − 1 only adds
        r = big.certificate(9, (3, 5, 7), 5, cap=1024, verbose=False)
        S, W = r["S"], r["W"]
        lam = ob.nested_growth(3, S, W)
        self.assertAlmostEqual(ob.nested_radius(3, S, W, 1 / lam), 1.0, delta=1e-3)
        self.assertAlmostEqual(ob.nested_radius(3, S, W, 1 / 9), r["rho"], delta=1e-9)
        self.assertGreaterEqual(ob.nested_radius(3, S, W, 1 / 9, y_lag1=True), r["rho"])

    def test_level1_slots_help(self):
        r0 = big.certificate(9, (3, 5, 7), 5, cap=1024, verbose=False, level1_slots=False)
        r1 = big.certificate(9, (3, 5, 7), 5, cap=1024, verbose=False, level1_slots=True)
        self.assertGreaterEqual(r1["rho"], r0["rho"])

    def test_cap_64_matches_engine(self):
        # same counts as the exact engine; level 1 needs z > 64 here, as there
        r1 = big.certificate(9, (3, 5, 7), 5, cap=64, verbose=False)
        r2 = oe.certificate(9, (3, 5, 7), 5, verbose=False)
        self.assertEqual(r1["counts"]["x"], r2["counts"]["x"])
        self.assertAlmostEqual(r1["rho"], r2["rho"], delta=0.005)

    def test_bigger_cap_helps(self):
        r64 = big.certificate(9, (3, 5, 7), 5, cap=64, verbose=False)
        r = big.certificate(9, (3, 5, 7), 5, cap=1024, verbose=False)
        self.assertGreater(r["rho"], r64["rho"])


if __name__ == "__main__":
    unittest.main()
