"""Export a nested certificate's numbers as Lean data (bases 8 and 9; hypothesis approach).

Pattern 357. The counts per piece (x, u, y, z and the pairs (x, u) with x ∤ u) come from the main
repository:

- base 8: pieces of up to 7 digits, values below 2^64, from ptp/orderly_check.py (exact value
  sets); the pairs follow the tag rule: per x the better of "u < x" and "t does not divide u" for
  a tag t = p^a dividing x (p a prime below 64), either of which gives x ∤ u;
- base 9: pieces of up to 10 digits, values below 2^4096, level-1 exponents in [4097, 2^4001), no
  slots at level 1, from sequences/A080035/certificate_b9_357.json (ptp/orderly_big.py, by
  fingerprints; counts can only come out low).

In Lean these counts are the hypotheses Base8Counts and Base9Counts; everything below is checked
by the kernel (B is the base):

- tbB, twB, tyB: the counts (level-1 pairs x^z, pairs (x, U), y values with both signs);
- TB[l][h][n]: the layouts of level l of n digits from phase h, by the paper's recursion
  (`NestCert.nestG`), for levels up to LS + 1 and lengths up to MY;
- YLB[k][g][n]: the y options of level k + 2 (piece values plus twice the layouts of levels
  <= k + 1), read by the level checks (`locB`) instead of re-summed in every term;
- vtB: a positive vector for the renewal family of levels above LS (y nested from levels <= LS,
  y up to MY digits) at the growth rate MU;
- DPB: the renewal family's count, checked entry by entry, for the window.

Base 8 has LS = 6, y up to 40 digits, MU = 1601/200 (radius 1.019). Base 9 needs y up to 72
digits: at rate 9 the long y's carry much of the growth (radius at 1/MU: 0.94 with y up to 40
digits, 1.0098 at 72), with LS = 8 and MU = 9001/1000.

Usage (from this repo's root; needs the main repo at ../power-tower-parker):
    python scripts/export_nest.py BASE [--write]   (base 8 about 20 minutes, base 9 one; writes all)
    python scripts/export_nest.py BASE --checks    (only CertB/Defs.lean, the checks, CertB/All.lean)
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAIN = os.path.abspath(os.path.join(HERE, "..", "power-tower-parker"))
P = 3

# per base: piece length, levels with nested y (LS), y length, rate, float iterations for the
# vector, the kernel check modules (level-table parts by level, count-table entries per module,
# sized so each module stays near 6-7 GB), and where the counts come from
CONFIG = {
    8: dict(LMAX=7, LS=6, MY=40, MU=Fraction(1601, 200), ITERS=80, D_PART=32,
            T_PARTS=lambda l: [(0, 41)],
            SOURCE="the main repository's `ptp/orderly_check.py` (pairs by the tag rule)"),
    9: dict(LMAX=10, LS=8, MY=72, MU=Fraction(9001, 1000), ITERS=60, D_PART=8,
            T_PARTS=lambda l: [(0, 73)] if l < 2 else [(0, 37), (37, 12), (49, 9), (58, 8), (66, 7)],
            SOURCE="the main repository's `certificate_b9_357.json`"),
}


def configure(base):
    global BASE, LMAX, LS, MX, MU_, MY, LEVELS, NMAX, MU, VMAX, ITERS, D_PART, T_PARTS, SOURCE, TABLES
    c = CONFIG[base]
    BASE, LMAX, LS, MY, MU, ITERS, D_PART, SOURCE = (base, c["LMAX"], c["LS"], c["MY"], c["MU"],
                                                     c["ITERS"], c["D_PART"], c["SOURCE"])
    MX = MU_ = LMAX                   # slot bounds for x and u: the longest piece
    LEVELS, NMAX = LS + 1, MY         # the table: levels 0..LS+1, lengths 0..MY
    VMAX = 10**6                      # vector entries are at most this
    T_PARTS = {l: c["T_PARTS"](l) for l in range(LEVELS + 1)}
    TABLES = tables8 if base == 8 else tables9


def _b(s):
    """Fill in the base: generated names carry `@B` (`T@Bf` is `T8f` or `T9f`)."""
    return s.replace("@B", str(BASE))


def _write(path, text):
    with open(_b(path), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(_b(text))


# ---------------------------------------------------------------- the counts

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]


def tags_of(x):
    out = []
    for p in SMALL:
        if x % p == 0:
            t = p
            while x % (t * p) == 0:
                t *= p
            out.append(t)
    return out


def tag_pairs(xs, us):
    """Pairs by the tag rule: per x, max(#{u < x}, #{u : t ∤ u}) over its tags t."""
    import bisect
    us_sorted = sorted(us)
    nd = {}
    total = 0
    for x in xs:
        best = bisect.bisect_left(us_sorted, x)
        for t in tags_of(x):
            if t not in nd:
                nd[t] = sum(1 for u in us if u % t)
            best = max(best, nd[t])
        total += best
    return total


def tables8():
    sys.path.insert(0, MAIN)
    import ptp.orderly_check as oc
    T = oc.slot_tables(BASE, (3, 5, 7), LMAX, 64)
    xs, us = T["x"], T["u"]
    base = [[[0] * (LMAX + 1) for _ in range(LMAX + 1)] for _ in range(P)]
    w = [[[[0] * (LMAX + 1) for _ in range(P)] for _ in range(LMAX + 1)] for _ in range(P)]
    yc = [[0] + [T["y"][g, L] for L in range(1, LMAX + 1)] for g in range(P)]
    for h in range(P):
        for L1 in range(1, LMAX + 1):
            for L in range(1, LMAX + 1):
                base[h][L1][L] = len(xs[h, L1]) * T["z"][(h + L1) % P, L]
            for g in range(P):
                w[h][L1][g][0] = len(xs[h, L1])
                for Lu in range(1, LMAX + 1):
                    w[h][L1][g][Lu] = tag_pairs(xs[h, L1], us[g, Lu])
        print(f"  pairs from phase {h} counted", flush=True)
    return base, w, yc


def tables9():
    path = os.path.join(MAIN, "sequences", "A080035", "certificate_b9_357.json")
    D = json.load(open(path, encoding="utf-8"))
    assert D["base"] == BASE and D["pattern"] == "357" and D["max_len"] == LMAX and D["proved"]
    pr = D["params"]
    assert (pr["Bx"], pr["Bu"], pr["By"], pr["z_min"], pr["z_height"], pr["level1_slots"]) == \
        (4096, 4096, 4096, 4097, 4000, False)

    def k2(s):
        return tuple(int(t) for t in s.split(","))
    X = {k2(k): v for k, v in D["x"].items()}
    Y = {k2(k): v for k, v in D["y"].items()}
    Z = {k2(k): v for k, v in D["zbig"].items()}
    W = {}
    for k, v in D["W"].items():
        a, b = k.split(";")
        W[k2(a), k2(b)] = v
    base = [[[0] * (LMAX + 1) for _ in range(LMAX + 1)] for _ in range(P)]
    w = [[[[0] * (LMAX + 1) for _ in range(P)] for _ in range(LMAX + 1)] for _ in range(P)]
    yc = [[0] + [Y[g, L] for L in range(1, LMAX + 1)] for g in range(P)]
    for h in range(P):
        for L1 in range(1, LMAX + 1):
            for L in range(1, LMAX + 1):
                base[h][L1][L] = X[h, L1] * Z[(h + L1) % P, L]
            for g in range(P):
                w[h][L1][g][0] = X[h, L1]
                for Lu in range(1, LMAX + 1):
                    w[h][L1][g][Lu] = W[(h, L1), (g, Lu)]
    return base, w, yc


# ---------------------------------------------------------------- the tables and the checks

def get(t, *ix):
    for i in ix:
        if i < 0 or i >= len(t):
            return 0
        t = t[i]
    return t


def levels(base, w, yc):
    """G[l][h][n] (exactly NestCert.nestG, lengths <= NMAX) and the y options YL[k][g][n] of
    level k + 2."""
    G = [[[0] * (NMAX + 1) for _ in range(P)] for _ in range(LEVELS + 1)]
    YL = []
    for n in range(NMAX + 1):
        for h in range(P):
            G[1][h][n] = sum(get(base, h, i + 1, n - (i + 1)) for i in range(n))
    for k in range(LEVELS - 1):   # level k + 2 from level k + 1
        yl = [[0] + [get(yc, g, Ly) + 2 * sum(G[j][g][Ly] for j in range(k + 2)) for Ly in range(1, NMAX + 1)]
              for g in range(P)]
        YL.append(yl)
        for n in range(NMAX + 1):
            for h in range(P):
                s = 0
                for i in range(min(n, MX)):
                    for Lu in range(MU_ + 1):
                        for Ly in range(n):
                            if i + 1 + Lu + Ly >= n:
                                break
                            ww = get(w, h, i + 1, (h + n - (Lu + Ly)) % P, Lu)
                            if ww:
                                ya = 1 if Ly == 0 else yl[(h + n - Ly) % P][Ly]
                                s += ww * G[k + 1][(h + i + 1) % P][n - (i + 1 + Lu + Ly)] * ya
                G[k + 2][h][n] = s
    return G, YL


def renew(yc, G):
    """The renewal family's y options: piece values and twice the layouts of levels <= LS."""
    return [[1] + [get(yc, g, Ly) + 2 * sum(G[j][g][Ly] for j in range(LS + 1)) for Ly in range(1, MY + 1)]
            for g in range(P)]


def sub_mod(a, c):
    return (a + P * c - c) % P


def apply_T(w, yr, mu, v):
    out = [[0] * P for _ in range(P)]
    for h in range(P):
        for e in range(P):
            s = 0
            for i in range(MX):
                for Lu in range(MU_ + 1):
                    for Ly in range(MY + 1):
                        g = sub_mod(e, Lu + Ly)
                        ww = get(w, h, i + 1, g, Lu)
                        if ww:
                            s += ww * yr[sub_mod(e, Ly)][Ly] / mu ** (i + 1 + Lu + Ly) * v[(h + i + 1) % P][g]
            out[h][e] = s
    return out


def vector(w, yr):
    v = [[1.0] * P for _ in range(P)]
    rho = 0.0
    for _ in range(ITERS):
        t = apply_T(w, yr, float(MU), v)
        rho = max(max(r) for r in t) / max(max(r) for r in v)
        top = max(max(r) for r in t)
        v = [[x / top for x in r] for r in t]
    vi = [[max(1, round(x * VMAX)) for x in r] for r in v]
    tv = apply_T(w, yr, MU, [[Fraction(x) for x in r] for r in vi])
    ok = all(tv[h][e] >= vi[h][e] for h in range(P) for e in range(P))
    return rho, vi, ok


def dp(base_r, w, yr, nmax):
    """SlotCert.dpCount of the renewal counts (base = level LS + 1)."""
    D = [[0] * (nmax + 1) for _ in range(P)]
    for n in range(1, nmax + 1):
        for h in range(P):
            s = sum(get(base_r, h, i + 1, n - (i + 1)) if i + 1 <= n else 0 for i in range(MX))
            for i in range(MX):
                for Lu in range(MU_ + 1):
                    for Ly in range(MY + 1):
                        if i + 1 + Lu + Ly < n:
                            s += (get(w, h, i + 1, (h + n - (Lu + Ly)) % P, Lu) * get(yr, (h + n - Ly) % P, Ly)
                                  * D[(h + i + 1) % P][n - (i + 1 + Lu + Ly)])
            D[h][n] = s
    return D


def lean_list(x) -> str:
    if isinstance(x, list):
        return "[" + ", ".join(lean_list(y) for y in x) + "]"
    return str(x)


def write_checks(ROOT, n0):
    """The shared definitions and one small module per kernel check (bounded memory)."""
    HDR = "import OrderlyFriedman.Cert@B.Defs\n\nnamespace OrderlyFriedman\nopen Cert@B SlotCert NestCert\n\n"
    GEN = "(generated by scripts/export_nest.py --checks; don't edit)"
    WIN = MX + MU_ + MY
    NTOP = n0 + WIN
    defs = f"""/-
# Base-@B certificate: the definitions its checks share {GEN}

The counts `K@B` (from the tables), the table of level counts `T@Bf`, the `y` options per level
`Y@Bf`, the renewal family's coefficients `K@Br` (its `y` options are `Y@Bf`'s top row), and the table
`DP@Bf` of the kernel's count. Each check lives in its own small module (`Cert@B/Chk*.lean`) so the
kernel's memory stays bounded.
-/
import OrderlyFriedman.Cert@B.Tables
import OrderlyFriedman.NestCheck

namespace OrderlyFriedman
open Cert@B SlotCert NestCert

/-- The repeated digits of base @B. -/
def pat@B : List ℕ := [3, 5, 7]

/-- The promised counts (zero outside the tables). -/
def K@B : NestCounts where
  base h L1 L := get3 tb@B h L1 L
  w h L1 g Lu := get4 tw@B h L1 g Lu
  yc g Ly := get2 ty@B g Ly

/-- The table of level counts, zero outside levels `≤ {LEVELS}`, phases `< 3`, lengths `≤ {NMAX}`. -/
def T@Bf (ℓ h n : ℕ) : ℕ := if ℓ ≤ {LEVELS} ∧ h < 3 ∧ n ≤ {NMAX} then get3 T@B ℓ h n else 0

/-- The `y` options of level `k + 2`, zero outside `k < {LEVELS - 1}`, phases `< 3`, lengths `≤ {NMAX}`. -/
def Y@Bf (k g Ly : ℕ) : ℕ := if k < {LEVELS - 1} ∧ g < 3 ∧ Ly ≤ {NMAX} then get3 YL@B k g Ly else 0

/-- The renewal family's coefficients as the kernel reads them: `renewK`'s, with the `y` options
read from `Y@Bf` (levels up to {LS}). -/
def K@Br : SlotCounts where
  base h L1 L := (renewK {LS} K@B T@Bf).base h L1 L
  w h L1 g Lu := (renewK {LS} K@B T@Bf).w h L1 g Lu
  yc g Ly := if Ly = 0 then 1 else Y@Bf {LS - 1} g Ly

/-- The table of the kernel's count, zero past its range. -/
def DP@Bf (h n : ℕ) : ℕ := if h < 3 ∧ n ≤ n0@B + {WIN} then get2 DP@B h n else 0

end OrderlyFriedman
"""
    _write(os.path.join(ROOT, "Cert@B", "Defs.lean"), defs)
    mods = []
    for k in range(LEVELS - 1):
        name = f"ChkY{k}"
        mods.append(name)
        body = (f"/- Base-@B certificate: the y options of level {k + 2} {GEN} -/\n" + HDR +
                f"theorem Y@B_le{k} : ∀ g < 3, ∀ Ly < {NMAX + 1}, Y@Bf {k} g Ly ≤\n"
                f"    K@B.yc g Ly + 2 * ((List.range {k + 2}).map fun j => T@Bf j g Ly).sum := by\n"
                "  decide +kernel\n\nend OrderlyFriedman\n")
        _write(os.path.join(ROOT, "Cert@B", name + ".lean"), body)
    for l in range(LEVELS + 1):
        for h in range(P):
            for part, (lo, cnt) in enumerate(T_PARTS[l]):
                name = f"ChkT{l}{h}{'abcdefgh'[part]}"
                mods.append(name)
                body = (f"/- Base-@B certificate: level table, level {l}, phase {h}, lengths {lo} to {lo + cnt - 1} {GEN} -/\n"
                        + HDR +
                        f"theorem T@B_loc{l}_{h}{'abcdefgh'[part]} : ∀ n < {lo + cnt}, {lo} ≤ n →\n"
                        f"    T@Bf {l} {h} n ≤ locB 3 {MX} {MU_} K@B T@Bf Y@Bf {l} {h} n := by\n"
                        "  decide +kernel\n\nend OrderlyFriedman\n")
                _write(os.path.join(ROOT, "Cert@B", name + ".lean"), body)
    for h in range(P):
        for part, lo in enumerate(range(0, NTOP + 1, D_PART)):
            cnt = min(D_PART, NTOP + 1 - lo)
            name = f"ChkD{h}_{part:02d}"
            mods.append(name)
            body = (f"/- Base-@B certificate: count table, phase {h}, lengths {lo} to {lo + cnt - 1} {GEN} -/\n" + HDR +
                    f"theorem DP@B_loc{h}_{part:02d} : ∀ n < {lo + cnt}, {lo} ≤ n →\n"
                    f"    DP@Bf {h} n ≤ locD 3 {MX} {MU_} {MY} K@Br DP@Bf {h} n := by\n"
                    "  decide +kernel\n\nend OrderlyFriedman\n")
            _write(os.path.join(ROOT, "Cert@B", name + ".lean"), body)
    misc = (f"/- Base-@B certificate: the growth step, the window, the vector {GEN} -/\n" + HDR +
            f"theorem step@B : StepOk 3 {MX} {MU_} {MY} K@Br {MU.numerator} {MU.denominator} vt@B := by\n"
            "  unfold StepOk; decide +kernel\n\n"
            f"theorem DP@B_win : ∀ n < {WIN + 1}, ∀ h < 3, 1 ≤ DP@Bf h (n0@B + n) := by decide +kernel\n\n"
            f"theorem DP@B_range : n0@B + {WIN} = {NTOP} := by decide\n\n"
            f"theorem vt@B_le : ∀ h < 3, ∀ e < 3, get2 vt@B h e ≤ {VMAX} := by decide +kernel\n\n"
            "theorem vt@B_pos : ∀ h < 3, ∀ e < 3, 1 ≤ get2 vt@B h e := by decide +kernel\n\n"
            "end OrderlyFriedman\n")
    _write(os.path.join(ROOT, "Cert@B", "ChkMisc.lean"), misc)
    mods.append("ChkMisc")
    write_all(ROOT, mods, NTOP)
    return mods


def _split(los):
    """A tactic splitting `n` into the ranges `[los[i], los[i+1])` (one goal each)."""
    if len(los) == 1:
        return "skip"
    cases = [f"n < {los[1]}"] + [f"({a} ≤ n ∧ n < {b})" for a, b in zip(los[1:], los[2:])] + [f"{los[-1]} ≤ n"]
    return f"rcases (by omega : {' ∨ '.join(cases)}) with {' | '.join(['h'] * len(cases))}"


def write_all(ROOT, mods, NTOP):
    """Cert@B/All.lean: imports every check and puts the pieces together (one lemma per table)."""
    GEN = "(generated by scripts/export_nest.py --checks; don't edit)"
    L = [f"/-\n# Base-@B certificate: every check, put together {GEN}\n-/"]
    L += [f"import OrderlyFriedman.Cert@B.{m}" for m in mods]
    L += ["import Mathlib.Tactic.IntervalCases", "", "namespace OrderlyFriedman", "open Cert@B SlotCert NestCert", ""]
    L += ["/-- The `y` options are below the true ones. -/",
          "theorem Y@B_all : ∀ k g Ly, Y@Bf k g Ly ≤ ySum K@B T@Bf k g Ly := by",
          "  intro k g Ly",
          f"  by_cases hr : k < {LEVELS - 1} ∧ g < 3 ∧ Ly ≤ {NMAX}",
          "  · obtain ⟨hk, hg, hLy⟩ := hr",
          "    interval_cases k"]
    L += [f"    · exact Y@B_le{k} g hg Ly (by omega)" for k in range(LEVELS - 1)]
    L += ["  · simp [Y@Bf, hr]", ""]
    L += ["/-- **The table is a lower bound for the level counts** (checked entry by entry). -/",
          f"theorem T@B_all : ∀ ℓ h n, T@Bf ℓ h n ≤ locB 3 {MX} {MU_} K@B T@Bf Y@Bf ℓ h n := by",
          "  intro ℓ h n",
          f"  by_cases hr : ℓ ≤ {LEVELS} ∧ h < 3 ∧ n ≤ {NMAX}",
          "  · obtain ⟨hℓ, hh, hn⟩ := hr",
          "    interval_cases ℓ <;> interval_cases h"]
    for l in range(LEVELS + 1):
        for h in range(P):
            alts = " | ".join(f"exact T@B_loc{l}_{h}{'abcdefgh'[q]} n (by omega) (by omega)"
                              for q in range(len(T_PARTS[l])))
            L.append("    · " + _split([lo for lo, _ in T_PARTS[l]]))
            L.append(f"      all_goals first | {alts}")
    L += ["  · simp [T@Bf, hr]", ""]
    L += ["/-- The count table, checked entry by entry. -/",
          f"theorem DP@B_all : ∀ n ≤ {NTOP}, ∀ h < 3, DP@Bf h n ≤ locD 3 {MX} {MU_} {MY} K@Br DP@Bf h n := by",
          "  intro n hn h hh",
          "  interval_cases h"]
    nparts = len(range(0, NTOP + 1, D_PART))
    for h in range(P):
        alts = " | ".join(f"exact DP@B_loc{h}_{q:02d} n (by omega) (by omega)" for q in range(nparts))
        L.append("  · " + _split(list(range(0, NTOP + 1, D_PART))))
        L.append(f"    all_goals first | {alts}")
    L += ["", "end OrderlyFriedman", ""]
    _write(os.path.join(ROOT, "Cert@B", "All.lean"), "\n".join(L))


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if not args or not args[0].isdigit() or int(args[0]) not in CONFIG:
        print(__doc__)
        return 2
    configure(int(args[0]))
    root = os.path.join(HERE, "OrderlyFriedman")
    if "--checks" in sys.argv:
        src = open(_b(os.path.join(root, "Cert@B", "Tables.lean")), encoding="utf-8").read()
        n0 = int(src.split(_b("def n0@B : ℕ := "))[1].split()[0])
        mods = write_checks(root, n0)
        print(f"wrote Defs.lean and {len(mods)} check modules")
        return 0
    base, w, yc = TABLES()
    G, YL = levels(base, w, yc)
    yr = renew(yc, G)
    assert yr == [[1] + YL[LS - 1][g][1:MY + 1] for g in range(P)]
    rho, v, ok = vector(w, yr)
    print(f"radius at 1/{MU}: {rho:.5f}; integer vector passes: {ok}", flush=True)
    base_r = [[[0] * (NMAX + 1) for _ in range(2)] for _ in range(P)]
    for h in range(P):
        for L in range(NMAX):
            base_r[h][1][L] = G[LS + 1][h][L + 1]
    WIN = MX + MU_ + MY
    nd = 200
    D = dp(base_r, w, yr, nd)
    n0 = next(n for n in range(nd + 1) if all(D[h][m] >= 1 for h in range(P) for m in range(n, n + WIN + 1)))
    print(f"window from n0 = {n0} (to {n0 + WIN})")
    if "--write" not in sys.argv or not ok:
        return 0 if ok else 1
    out = os.path.join(root, "Cert@B")
    os.makedirs(_b(out), exist_ok=True)
    TT = [[G[l][h] for h in range(P)] for l in range(LEVELS + 1)]
    lines = [
        "/-",
        "# Base-@B certificate numbers (generated by scripts/export_nest.py; don't edit)",
        "",
        "`tb@B[h][L1][L]`, `tw@B[h][L1][g][Lu]`, `ty@B[g][Ly]`: the counts that the hypothesis `Base@BCounts`",
        "promises (level-1 pairs, pairs `(x, U)` with `x ∤ U`, `y` values with both signs), from",
        f"{SOURCE}. `T@B[l][h][n]`: layouts of level `l` (the paper's",
        "recursion); `YL@B[k][g][n]`: the `y` options of level `k + 2`; `vt@B`: the growth vector at",
        f"`μ = {MU.numerator}/{MU.denominator}`; `DP@B`: the renewal family's count. The kernel checks all",
        "but the counts (`Cert@B/Chk*.lean`).",
        "-/",
        "import OrderlyFriedman.NestSlots",
        "",
        "namespace OrderlyFriedman.Cert@B",
        "",
        f"def tb@B : List (List (List ℕ)) := {lean_list(base)}",
        "",
        f"def tw@B : List (List (List (List ℕ))) := {lean_list(w)}",
        "",
        f"def ty@B : List (List ℕ) := {lean_list(yc)}",
        "",
        f"def T@B : List (List (List ℕ)) := {lean_list(TT)}",
        "",
        f"def YL@B : List (List (List ℕ)) := {lean_list(YL)}",
        "",
        f"def vt@B : List (List ℕ) := {lean_list(v)}",
        "",
        f"def DP@B : List (List ℕ) := {lean_list([row[:n0 + WIN + 1] for row in D])}",
        "",
        f"/-- The window: every phase has a layout at every length from `{n0}` to `{n0 + WIN}`. -/",
        f"def n0@B : ℕ := {n0}",
        "",
        "end OrderlyFriedman.Cert@B",
    ]
    _write(os.path.join(out, "Tables.lean"), "\n".join(lines) + "\n")
    print("wrote", _b(os.path.join(out, "Tables.lean")))
    mods = write_checks(root, n0)
    print(f"wrote Defs.lean and {len(mods)} check modules")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
