import unittest
from fractions import Fraction

# The terms of A080035 below 10^5 (OEIS b-file).
TERMS_1E5 = [
    127, 343, 736, 1285, 2187, 2502, 2592, 2737, 3125, 3685, 3864, 3972, 4096, 6455, 11264,
    11664, 12850, 13825, 14641, 15552, 15585, 15612, 15613, 15617, 15618, 15621, 15622, 15623,
    15624, 15626, 15632, 15633, 15642, 15645, 15655, 15656, 15662, 15667, 15688, 15698, 16377,
    16384, 16447, 16875, 17536, 18432, 19453, 19683, 19739, 23328, 24546, 24576, 26244, 26364,
    27639, 28224, 28559, 28671, 29282, 29524, 32759, 32765, 32768, 32771, 32785, 34425, 35721,
    36850, 37179, 38856, 39283, 39342, 39343, 39358, 39363, 39366, 39369, 39372, 39382, 43775,
    45632, 45927, 45947, 46626, 46630, 46632, 46633, 46644, 46648, 46651, 46652, 46655, 46656,
    46660, 46663, 46673, 46684, 46688, 52488, 59052, 63945, 64550, 65471, 66339, 67234, 69984,
    98415]


from friedman import orderly, orderly_base as ob


class AnyBase(unittest.TestCase):
    """friedman/orderly_base.py: A080035's rules in base b (notes/density.md)."""

    def test_base_10_value_sets(self):
        for s in ("7", "05", "127", "1285", "9999", "2050"):
            self.assertEqual(ob.values(tuple(map(int, s)), 10), orderly.values(s), s)

    def test_base_10_terms(self):
        found = ob.terms_with_digits(10, 3) + ob.terms_with_digits(10, 4)
        self.assertEqual(found, [n for n in TERMS_1E5 if n < 10**4])

    def test_digits(self):
        self.assertEqual(ob.digits_of(6, 2), (1, 1, 0))
        self.assertEqual(ob.digits_of(0, 3), (0,))
        self.assertEqual(ob.chunk_value((2, 2), 3), 8)
        self.assertIsNone(ob.chunk_value((0, 1), 2))

    def test_small_base_terms(self):
        # is_term's lookups against building every root value directly
        for base, D in ((2, 5), (3, 4)):
            for n in range(base ** (D - 1), base**D):
                s = ob.digits_of(n, base)
                direct = any(n in _top(s[:i], s[i:], base) for i in range(1, len(s)))
                self.assertEqual(ob.is_term(n, base), direct, (base, n))

    def test_radical_free(self):
        rf = [v for v in range(30) if ob.radical_free(v)]
        self.assertEqual(rf, [2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23,
                              24, 26, 28, 29])
        self.assertFalse(ob.radical_free(3**41))
        self.assertTrue(ob.radical_free(3**41 + 1))


class BrandLemma(unittest.TestCase):
    """Brand's counting lemma, as in the docstring of friedman/orderly_base.py."""

    def test_brand_base_2_table(self):
        # Brand, arXiv:1310.2390, Table 1: 0, 2, 1, 3, 7, 23 new radical-free values of 1^n
        self.assertEqual(ob.piece_counts(2, (1,), 6), [[0, 0, 2, 1, 3, 7, 23]])

    def test_base_3_two_twos(self):
        # 22 (base 3) = 8; 2+2 = 2×2 = 2^2 = 4; 2−2 = 0; 2/2 = 1: no new radical-free value
        self.assertEqual(ob.piece_counts(3, (2,), 2), [[0, 1, 0]])

    def test_small_bases_proved(self):
        for base, digit in ((2, 1), (3, 2), (4, 3)):
            r = ob.certificate(base, (digit,), 6)
            self.assertTrue(r["proved"], base)
            self.assertGreater(r["rho"], 1)

    def test_base_5_proved(self):
        # notes/density.md: base 5 with the pattern 234, pieces up to 6 digits
        r = ob.certificate(5, (2, 3, 4), 6)
        self.assertTrue(r["proved"])
        self.assertGreater(r["growth"], 5)
        # 662, 4395 before the Fraction(k, 1) fix (11 Nov 2026): whole sums and products are exponents now
        self.assertEqual(r["Q"][0], [0, 1, 3, 14, 80, 663, 4433])

    def test_not_proved_when_short(self):
        r = ob.certificate(5, (2, 3, 4), 4)
        self.assertFalse(r["proved"])
        self.assertLess(r["rho"], 1)

    def test_exceeds_one(self):
        self.assertTrue(ob.exceeds_one([[Fraction(1, 2), Fraction(3, 4)], [Fraction(3, 4), Fraction(1, 2)]]))
        self.assertFalse(ob.exceeds_one([[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]))

    def test_lemma_matrix(self):
        M = ob.lemma_matrix(5, [[0, 1, 2], [0, 3, 4]])
        self.assertEqual(M, [[Fraction(2, 25), Fraction(1, 5)], [Fraction(3, 5), Fraction(4, 25)]])


class SlotEncoding(unittest.TestCase):
    """The x^E·u + y encoding (density.md, "A better encoding")."""

    def test_factor(self):
        import random
        rng = random.Random(1)
        for n in [1, 2, 97, 2**61 - 1, (2**31 - 1) * (2**31 + 11), 600851475143] +                  [rng.randrange(2, 2**64) for _ in range(30)]:
            f = ob.factor(n)
            prod = 1
            for p, e in f.items():
                self.assertTrue(ob._is_prime(p), (n, p))
                prod *= p**e
            self.assertEqual(prod, n)
        self.assertEqual(sorted(ob.divisors(12)), [1, 2, 3, 4, 6, 12])

    def test_product_lemma_small(self):
        # x^E·u determines (x, E, u) when x is radical-free, x ∤ u, all < 2^B and E >= 2B²
        B = 3
        xs = [x for x in range(2, 2**B) if ob.radical_free(x)]
        seen = {}
        for E in range(2 * B * B, 2 * B * B + 4):
            for x in xs:
                for u in range(1, 2**B):
                    if u % x:
                        v = x**E * u
                        self.assertNotIn(v, seen, (x, E, u, seen.get(v)))
                        seen[v] = (x, E, u)

    def test_product_lemma_needs_large_E(self):
        # below the bound it fails: 2^2 × 3 = 3^1 × 4 (and 3 ∤ 4)
        self.assertEqual(2**2 * 3, 3**1 * 4)

    def test_sums_separate(self):
        # sanity check only (the lemma needs E >= 2^(B+9); Matveev's bound): x^E·u + y with
        # |y| < 2^B stay distinct here too
        B = 3
        xs = [x for x in range(2, 2**B) if ob.radical_free(x)]
        seen = set()
        for E in range(40, 43):
            for x in xs:
                for u in range(1, 2**B):
                    if u % x:
                        for y in range(-(2**B) + 1, 2**B):
                            v = x**E * u + y
                            self.assertNotIn(v, seen)
                            seen.add(v)

    def _synthetic(self, P, x, u, y):
        S = {"x": {}, "u": {}, "y": {}, "z": {}}
        for h in range(P):
            for L in (1, 2):
                S["x"][h, L] = set(range(10, 10 + x[h][L - 1]))
                S["u"][h, L] = set(range(10**6 + 1, 10**6 + 1 + u[h][L - 1]))
                S["y"][h, L] = y[h][L - 1]
                S["z"][h, L] = 1
        return S

    def test_operator_reduces_to_towers(self):
        # no u or y values: the operator's spectral radius is that of Brand's matrix
        x = [[1, 3], [2, 5]]
        S = self._synthetic(2, x, [[0, 0], [0, 0]], [[0, 0], [0, 0]])
        W = ob.xu_pairs(S)
        A = ob.slot_operator(3, 2, S, W)
        Q = [[0] + x[0], [0] + x[1]]
        self.assertAlmostEqual(ob.spectral_radius(A), ob.spectral_radius(ob.lemma_matrix(3, Q)))

    def test_operator_product_form(self):
        # with no x dividing a u, the radius is rho(M_x) · rho((I + M_u)(I + M_y))
        import numpy as np
        x, u, y = [[1, 3], [2, 5]], [[2, 4], [1, 7]], [[3, 1], [2, 6]]
        S = self._synthetic(2, x, u, y)
        W = ob.xu_pairs(S)  # never more than all pairs
        for (xk, uk), w in W.items():
            self.assertLessEqual(w, len(S["x"][xk]) * len(S["u"][uk]))
        W = {(xk, uk): len(S["x"][xk]) * len(S["u"][uk]) for (xk, uk) in W}
        A = ob.slot_operator(3, 2, S, W)
        mat = lambda c: ob.lemma_matrix(3, [[0] + c[0], [0] + c[1]])
        Mx, Mu, My = (np.array(mat(c), dtype=float) for c in (x, u, y))
        I = np.eye(2)
        want = ob.spectral_radius(Mx) * ob.spectral_radius((I + Mu) @ (I + My))
        self.assertAlmostEqual(ob.spectral_radius(A), want)

    def test_xu_pairs_exact(self):
        S = {"x": {(0, 1): {2, 3, 7}}, "u": {(0, 1): {4, 9, 10, 11}}, "y": {(0, 1): 1}, "z": {(0, 1): 1}}
        # pairs with x | u: (2,4), (2,10), (3,9): 12 − 3
        self.assertEqual(ob.xu_pairs(S)[(0, 1), (0, 1)], 9)

    def test_base_7_proved(self):
        r = ob.nested_certificate(7, (3, 4, 5, 6), 6)
        self.assertTrue(r["proved"])
        self.assertEqual(r["height"], 2)  # the slots alone already pass
        self.assertGreater(r["rho"], 1.2)

    def test_nested_sums_only_help(self):
        # base 8 with 6-digit pieces: not enough, but each level adds (density.md: 7 digits pass)
        r = ob.nested_certificate(8, (3, 5, 7), 6, max_height=10)
        self.assertFalse(r["proved"])
        rhos = [x for _, x in r["history"]]
        self.assertEqual(rhos, sorted(rhos))
        self.assertGreater(rhos[-1], rhos[0] + 0.05)

    def test_level_one_threshold_follows_cap(self):
        S = ob.slot_sets(7, (3, 4), 3)
        for key, n in S["zbig"].items():
            self.assertLessEqual(n, S["z"][key])
        self.assertEqual(sum(S["zbig"].values()), sum(
            1 for h in range(2) for L in range(1, 4)
            for v in ob.values(tuple((3, 4)[(h + i) % 2] for i in range(L)), 7)
            if type(v) is int and v >= 73 and not any(
                v in ob.values(tuple((3, 4)[(h + i) % 2] for i in range(K)), 7) for K in range(1, L))))


class Suffixes(unittest.TestCase):

    def test_power_prefixes(self):
        self.assertIn("108", ob.power_prefixes(3, 8))  # 10^8
        self.assertIn("258", ob.power_prefixes(3, 8))  # (2 × 5)^8

    def test_short_suffixes(self):
        # density.md: no suffix with a 3-digit prefix and a 1- or 2-digit tail
        self.assertEqual(ob.suffixes(3, 1), [])
        self.assertEqual(ob.suffixes(3, 2), [])

    def test_checkpoint(self):
        import tempfile, os
        with tempfile.TemporaryDirectory() as d:
            ck = os.path.join(d, "ck.jsonl")
            self.assertEqual(ob.suffixes(3, 1, checkpoint=ck), [])
            with open(ck, encoding="utf-8") as f:
                n = sum(1 for _ in f)
            self.assertEqual(n, len(ob.power_prefixes(3, 4)))
            self.assertEqual(ob.suffixes(3, 1, checkpoint=ck), [])  # read back, not rerun


class FormalBound(unittest.TestCase):

    def test_counts(self):
        A = ob.formal_counts(9)
        self.assertEqual(A[:4], [0, 1, 7, 71])  # 3 digits: 1 chunk, 24 sums, 22 products, 24 powers
        self.assertEqual(A[5], 12369)
        self.assertEqual(A[9], 789956737)

    def test_bound_holds(self):
        # every value is ± one class: 2·A[k] bounds the sets the checker builds
        A = ob.formal_counts(5)
        for s in ("9", "98", "987", "9876", "98765"):
            self.assertLessEqual(len(orderly.values(s)), 2 * A[len(s)], s)

    def test_growth(self):
        self.assertAlmostEqual(ob.formal_growth(), 20.0222, places=3)

    def test_division_free(self):
        # + − × and positive exponents only: every value an integer (density.md, base 10)
        A = ob.formal_counts(7, division_free=True)
        self.assertEqual(A[1:8], [1, 5, 35, 301, 2911, 30245, 329647])
        self.assertAlmostEqual(ob.formal_growth(division_free=True), 13.9028, places=3)
        # 2 digits a, b: the chunk ab, a+b, a−b, a×b, a^b


def _top(A, B, base):
    """Values of A op B at the root (a direct, slow version of is_term's lookups)."""
    out: set = set()
    orderly._combine(ob.values(A, base), ob.values(B, base), out)
    return out | {-v for v in out}


if __name__ == "__main__":
    unittest.main()
