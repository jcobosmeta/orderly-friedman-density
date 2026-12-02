"""The independent value sets (ptp/orderly_check.py) against the other implementations, and the
base-5 certificate they give on their own."""

import json
import random
import unittest
from fractions import Fraction
from pathlib import Path

from ptp import orderly_base as ob, orderly_check as oc, orderly_engine as oe

ROOT = Path(__file__).resolve().parent.parent

# density.md and the paper draft: new radical-free values of the pieces of 234234... in base 5
BASE5 = [[1, 3, 14, 80, 663, 4433], [1, 3, 18, 89, 676, 4727], [0, 3, 15, 83, 576, 4762]]


class Base5(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.Q = oc.piece_counts(5, (2, 3, 4), 6)

    def test_counts_match_the_write_up(self):
        self.assertEqual(self.Q, BASE5)

    def test_counts_match_orderly_base(self):
        self.assertEqual([[0] + row for row in self.Q], ob.piece_counts(5, (2, 3, 4), 6))

    def test_certificate_passes(self):
        ok, v = oc.towers_certificate(5, self.Q)
        self.assertTrue(ok)
        # the inequality itself, once more, from the counts alone
        P = len(self.Q)
        M = [[Fraction(0)] * P for _ in range(P)]
        for h in range(P):
            for L, q in enumerate(self.Q[h], 1):
                M[h][(h + L) % P] += Fraction(q, 5**L)
        for i in range(P):
            self.assertGreater(sum(M[i][j] * v[j] for j in range(P)), v[i])
            self.assertGreater(v[i], 0)

    def test_five_digits_do_not_pass(self):
        ok, _ = oc.towers_certificate(5, [row[:5] for row in self.Q])
        self.assertFalse(ok)


class Nested(unittest.TestCase):
    """The nested slot encoding, rebuilt from its definition, against orderly_base's certificate."""

    def test_base_6(self):
        r = oc.nested_certificate(6, (3, 4, 5), 6)
        self.assertTrue(r["proved"])
        self.assertEqual(r["level"], 2)
        self.assertAlmostEqual(r["radii"][0], 2.909, places=3)

    def test_same_tables_and_radius_as_orderly_base(self):
        base, pattern, max_len = 6, (3, 4, 5), 5
        T = oc.slot_tables(base, pattern, max_len)
        S = ob.slot_sets(base, pattern, max_len)
        W = ob.xu_pairs(S)
        for key in S["x"]:
            self.assertEqual(set(T["x"][key]), S["x"][key], key)
            self.assertEqual(set(T["u"][key]), S["u"][key], key)
            self.assertEqual(T["y"][key], S["y"][key], key)
            self.assertEqual(T["z"][key], S["zbig"][key], key)
        for (xk, uk), w in W.items():
            self.assertEqual(oc.good_pairs(T["x"][xk], T["u"][uk]), w, (xk, uk))
        mine = oc.nested_certificate(base, pattern, max_len, max_level=4)
        theirs = ob.nested_certificate(base, pattern, max_len, max_height=4)
        self.assertEqual(mine["proved"], theirs["proved"])
        for a, (_, b) in zip(mine["radii"], theirs["history"]):
            self.assertAlmostEqual(a, b, places=9)


class PastSixtyFourBits(unittest.TestCase):
    """The nested certificate at a cap above 64 (values that don't fit numpy's uint64)."""

    def test_good_pairs_with_big_values(self):
        xs = [3, 2**70 + 1, 7]
        us = [2**70 + 1, 21, 3 * (2**70 + 1), 10]
        want = sum(1 for x in xs for u in us if u % x)
        self.assertEqual(oc.good_pairs(xs, us), want)
        self.assertEqual(oc.good_pairs([3, 7], [21, 10, 9]), 3)  # the numpy path: (3,10), (7,10), (7,9)

    def test_nested_at_cap_128(self):
        r = oc.nested_certificate(6, (3, 4, 5), 4, cap=128, max_level=3)
        self.assertTrue(r["proved"])


class AgainstTheEngine(unittest.TestCase):

    def test_same_sets_at_cap_64(self):
        rng = random.Random(11)
        cases = [(10, (1, 9, 9)), (10, (0, 9, 9, 3)), (10, (2, 1, 8, 7)), (10, (1, 0, 0, 0, 7)),
                 (9, (3, 5, 7, 3, 5)), (5, (2, 3, 4, 2, 3))]
        for base in (2, 3, 5, 7, 9, 10, 16):
            for L in range(1, 6):
                for _ in range(3):
                    cases.append((base, tuple(rng.randrange(0, base) for _ in range(L))))
        sets = {}
        for base, dig in cases:
            V = sets.setdefault(base, oc.Values(base))
            self.assertEqual(set(V(dig)), {Fraction(v) for v in oe.values(dig, base)}, (base, dig))

    def test_rules(self):
        v = oc.values((2, 1, 8, 7), 10)
        self.assertIn(2187, v)  # (2 + 1^8)^7
        self.assertIn(Fraction(1, 2187), v)  # (2 + 1^8)^(-7)
        self.assertEqual(oc.power(Fraction(0), 0, 64), None)
        self.assertEqual(oc.power(Fraction(0), -2, 64), None)
        self.assertEqual(oc.power(Fraction(-1), 10**30 + 1, 64), -1)
        self.assertEqual(oc.power(Fraction(2), 63, 64), 2**63)
        self.assertEqual(oc.power(Fraction(2), 64, 64), None)
        self.assertEqual(oc.power(Fraction(2, 3), -3, 64), Fraction(27, 8))
        self.assertTrue(oc.perfect_power(3**57))
        self.assertFalse(oc.perfect_power(3**57 + 1))


class Base9Fingerprints(unittest.TestCase):
    """The saved base-9 certificate counts only what the fingerprint engine can certify. Summed
    over the lengths up to L, its counts can't be above the exact ones."""

    def test_certified_counts_are_not_above_the_exact_ones(self):
        cert = json.loads((ROOT / "sequences/A080035/certificate_b9_357_9digits.json").read_text())
        self.assertEqual(cert["params"]["cap"], 4096)
        stats = oc.piece_stats(9, (3, 5, 7), 5, cap=4096)
        for h in range(3):
            cx = cy = ex = ey = 0
            for L in range(1, 6):
                s = stats[h][L - 1]
                cx += cert["x"][f"{h},{L}"]
                cy += cert["y"][f"{h},{L}"]
                ex += s["x"]
                ey += 2 * s["nonzero"]  # a y is a nonzero integer, with either sign
                self.assertLessEqual(cx, ex, (h, L))
                self.assertLessEqual(cy, ey, (h, L))
            self.assertGreater(cx, 0.95 * ex)  # and it certifies nearly all of them
        # the totals the engine prints for the 5-digit pieces (values = nonnegative half)
        self.assertEqual([stats[h][4]["values"] for h in range(3)], [6781, 6799, 6898])


if __name__ == "__main__":
    unittest.main()
