"""Export the base-9 nested certificate's numbers as Lean data (hypothesis approach).

Base 9, pattern 357, pieces of up to 10 digits, values below 2^4096, level-1 exponents z with
4097 <= z < 2^4001, no slots at level 1. The counts per piece (x, u, y, z and the pairs (x, u) with
x ∤ u) are those of the main repository's certificate `sequences/A080035/certificate_b9_357.json`
(ptp/orderly_big.py, by fingerprints; rechecked there by `orderly_big --recheck`). In Lean these
counts are the hypothesis `Base9Counts`; everything below is checked by the kernel:

- tb9, tw9, ty9: the counts (level-1 pairs x^z, pairs (x, U), y values with both signs);
- T9[l][h][n]: the layouts of level l of n digits from phase h, by the paper's recursion
  (`NestCert.nestG`), for l <= 9 and n <= 72;
- YL9[k][g][n]: the y options of level k + 2 (piece values plus twice the layouts of levels
  <= k + 1), read by the level checks instead of re-summed in every term;
- vt9: a positive vector for the renewal family of levels >= 9 (y nested from levels <= 8, y up
  to 72 digits) at growth rate MU = 9001/1000;
- DP9: the renewal family's count, checked entry by entry, for the window.

Nested y must reach 72 digits: at rate 9 the long y's carry much of the growth (radius at 1/MU:
0.94 with y up to 40 digits, 1.0098 at 72).

Usage (from this repo's root; needs the main repo at ../power-tower-parker):
    python scripts/export_nest9.py [--write]      (a few minutes; writes everything)
    python scripts/export_nest9.py --checks       (only Cert9/Defs.lean, the checks and Cert9/All.lean)
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT = os.path.join(HERE, "..", "power-tower-parker", "sequences", "A080035", "certificate_b9_357.json")

BASE, P, LMAX = 9, 3, 10
LS, MX, MU_, MY = 8, 10, 10, 72   # nested y from levels <= LS; slot bounds x, u, y
LEVELS, NMAX = LS + 1, MY         # the table: levels 0..9, lengths 0..72
MU = Fraction(9001, 1000)         # certified growth rate (> 9)
VMAX = 10**6                      # vector entries are at most this

# kernel check modules: (first n, count) per part of the level table, by level
T_PARTS = {0: [(0, 73)], 1: [(0, 73)]}
for _l in range(2, LEVELS + 1):
    T_PARTS[_l] = [(0, 37), (37, 12), (49, 9), (58, 8), (66, 7)]
D_PART = 8                        # entries of the count table per check module


def tables():
    D = json.load(open(CERT, encoding="utf-8"))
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
    for _ in range(60):
        t = apply_T(w, yr, float(MU), v)
        rho = max(max(r) for r in t) / max(max(r) for r in v)
        top = max(max(r) for r in t)
        v = [[x / top for x in r] for r in t]
    vi = [[max(1, round(x * VMAX)) for x in r] for r in v]
    tv = apply_T(w, yr, MU, [[Fraction(x) for x in r] for r in vi])
    ok = all(tv[h][e] >= vi[h][e] for h in range(P) for e in range(P))
    return rho, vi, ok


def dp(base_r, w, yr, nmax):
    """SlotCert.dpCount3 of the renewal counts (base = level LS + 1)."""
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
    HDR = "import PtpLean.Cert9.Defs\n\nnamespace PtpLean\nopen Cert9 SlotCert NestCert\n\n"
    GEN = "(generated by scripts/export_nest9.py --checks; don't edit)"
    WIN = MX + MU_ + MY
    NTOP = n0 + WIN
    defs = f"""/-
# Base-9 certificate: the definitions its checks share {GEN}

The counts `K9` (from the tables), the table of level counts `T9f`, the `y` options per level
`Y9f`, the renewal family's coefficients `K9r` (its `y` options are `Y9f`'s top row), and the table
`DP9f` of the kernel's count. Each check lives in its own small module (`Cert9/Chk*.lean`) so the
kernel's memory stays bounded.
-/
import PtpLean.Cert9.Tables
import PtpLean.NestCheck

namespace PtpLean
open Cert9 SlotCert NestCert

/-- The repeated digits of base 9. -/
def pat9 : List ℕ := [3, 5, 7]

/-- The promised counts (zero outside the tables). -/
def K9 : NestCounts where
  base h L1 L := get3 tb9 h L1 L
  w h L1 g Lu := get4 tw9 h L1 g Lu
  yc g Ly := get2 ty9 g Ly

/-- The table of level counts, zero outside levels `≤ {LEVELS}`, phases `< 3`, lengths `≤ {NMAX}`. -/
def T9f (ℓ h n : ℕ) : ℕ := if ℓ ≤ {LEVELS} ∧ h < 3 ∧ n ≤ {NMAX} then get3 T9 ℓ h n else 0

/-- The `y` options of level `k + 2`, zero outside `k < {LEVELS - 1}`, phases `< 3`, lengths `≤ {NMAX}`. -/
def Y9f (k g Ly : ℕ) : ℕ := if k < {LEVELS - 1} ∧ g < 3 ∧ Ly ≤ {NMAX} then get3 YL9 k g Ly else 0

/-- The renewal family's coefficients as the kernel reads them: `renewK`'s, with the `y` options
read from `Y9f` (levels up to {LS}). -/
def K9r : SlotCounts where
  base h L1 L := (renewK {LS} K9 T9f).base h L1 L
  w h L1 g Lu := (renewK {LS} K9 T9f).w h L1 g Lu
  yc g Ly := if Ly = 0 then 1 else Y9f {LS - 1} g Ly

/-- The table of the kernel's count, zero past its range. -/
def DP9f (h n : ℕ) : ℕ := if h < 3 ∧ n ≤ n09 + {WIN} then get2 DP9 h n else 0

end PtpLean
"""
    open(os.path.join(ROOT, "Cert9", "Defs.lean"), "w", encoding="utf-8", newline="\n").write(defs)
    mods = []
    for k in range(LEVELS - 1):
        name = f"ChkY{k}"
        mods.append(name)
        body = (f"/- Base-9 certificate: the y options of level {k + 2} {GEN} -/\n" + HDR +
                f"theorem Y9_le{k} : ∀ g < 3, ∀ Ly < {NMAX + 1}, Y9f {k} g Ly ≤\n"
                f"    K9.yc g Ly + 2 * ((List.range {k + 2}).map fun j => T9f j g Ly).sum := by\n"
                "  decide +kernel\n\nend PtpLean\n")
        open(os.path.join(ROOT, "Cert9", name + ".lean"), "w", encoding="utf-8", newline="\n").write(body)
    for l in range(LEVELS + 1):
        for h in range(P):
            for part, (lo, cnt) in enumerate(T_PARTS[l]):
                name = f"ChkT{l}{h}{'abcdefgh'[part]}"
                mods.append(name)
                body = (f"/- Base-9 certificate: level table, level {l}, phase {h}, lengths {lo} to {lo + cnt - 1} {GEN} -/\n"
                        + HDR +
                        f"theorem T9_loc{l}_{h}{'abcdefgh'[part]} : ∀ n < {lo + cnt}, {lo} ≤ n →\n"
                        f"    T9f {l} {h} n ≤ locBY 3 {MX} {MU_} K9 T9f Y9f {l} {h} n := by\n"
                        "  decide +kernel\n\nend PtpLean\n")
                open(os.path.join(ROOT, "Cert9", name + ".lean"), "w", encoding="utf-8", newline="\n").write(body)
    for h in range(P):
        for part, lo in enumerate(range(0, NTOP + 1, D_PART)):
            cnt = min(D_PART, NTOP + 1 - lo)
            name = f"ChkD{h}_{part:02d}"
            mods.append(name)
            body = (f"/- Base-9 certificate: count table, phase {h}, lengths {lo} to {lo + cnt - 1} {GEN} -/\n" + HDR +
                    f"theorem DP9_loc{h}_{part:02d} : ∀ n < {lo + cnt}, {lo} ≤ n →\n"
                    f"    DP9f {h} n ≤ locD 3 {MX} {MU_} {MY} K9r DP9f {h} n := by\n"
                    "  decide +kernel\n\nend PtpLean\n")
            open(os.path.join(ROOT, "Cert9", name + ".lean"), "w", encoding="utf-8", newline="\n").write(body)
    misc = (f"/- Base-9 certificate: the growth step, the window, the vector {GEN} -/\n" + HDR +
            f"theorem step9 : StepOk3 3 {MX} {MU_} {MY} K9r {MU.numerator} {MU.denominator} vt9 := by\n"
            "  unfold StepOk3; decide +kernel\n\n"
            f"theorem DP9_win : ∀ n < {WIN + 1}, ∀ h < 3, 1 ≤ DP9f h (n09 + n) := by decide +kernel\n\n"
            f"theorem DP9_range : n09 + {WIN} = {NTOP} := by decide\n\n"
            f"theorem vt9_le : ∀ h < 3, ∀ e < 3, get2 vt9 h e ≤ {VMAX} := by decide +kernel\n\n"
            "theorem vt9_pos : ∀ h < 3, ∀ e < 3, 1 ≤ get2 vt9 h e := by decide +kernel\n\n"
            "end PtpLean\n")
    open(os.path.join(ROOT, "Cert9", "ChkMisc.lean"), "w", encoding="utf-8", newline="\n").write(misc)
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
    """Cert9/All.lean: imports every check and puts the pieces together (one lemma per table)."""
    GEN = "(generated by scripts/export_nest9.py --checks; don't edit)"
    L = [f"/-\n# Base-9 certificate: every check, put together {GEN}\n-/"]
    L += [f"import PtpLean.Cert9.{m}" for m in mods]
    L += ["import Mathlib.Tactic.IntervalCases", "", "namespace PtpLean", "open Cert9 SlotCert NestCert", ""]
    L += ["/-- The `y` options are below the true ones. -/",
          "theorem Y9_all : ∀ k g Ly, Y9f k g Ly ≤",
          "    K9.yc g Ly + 2 * ((List.range (k + 2)).map fun j => T9f j g Ly).sum := by",
          "  intro k g Ly",
          f"  by_cases hr : k < {LEVELS - 1} ∧ g < 3 ∧ Ly ≤ {NMAX}",
          "  · obtain ⟨hk, hg, hLy⟩ := hr",
          "    interval_cases k"]
    L += [f"    · exact Y9_le{k} g hg Ly (by omega)" for k in range(LEVELS - 1)]
    L += ["  · simp [Y9f, hr]", ""]
    L += ["/-- **The table is a lower bound for the level counts** (checked entry by entry). -/",
          f"theorem T9_all : ∀ ℓ h n, T9f ℓ h n ≤ locBY 3 {MX} {MU_} K9 T9f Y9f ℓ h n := by",
          "  intro ℓ h n",
          f"  by_cases hr : ℓ ≤ {LEVELS} ∧ h < 3 ∧ n ≤ {NMAX}",
          "  · obtain ⟨hℓ, hh, hn⟩ := hr",
          "    interval_cases ℓ <;> interval_cases h"]
    for l in range(LEVELS + 1):
        for h in range(P):
            alts = " | ".join(f"exact T9_loc{l}_{h}{'abcdefgh'[q]} n (by omega) (by omega)"
                              for q in range(len(T_PARTS[l])))
            L.append("    · " + _split([lo for lo, _ in T_PARTS[l]]))
            L.append(f"      all_goals first | {alts}")
    L += ["  · simp [T9f, hr]", ""]
    L += ["/-- The count table, checked entry by entry. -/",
          f"theorem DP9_all : ∀ n ≤ {NTOP}, ∀ h < 3, DP9f h n ≤ locD 3 {MX} {MU_} {MY} K9r DP9f h n := by",
          "  intro n hn h hh",
          "  interval_cases h"]
    nparts = len(range(0, NTOP + 1, D_PART))
    for h in range(P):
        alts = " | ".join(f"exact DP9_loc{h}_{q:02d} n (by omega) (by omega)" for q in range(nparts))
        L.append("  · " + _split(list(range(0, NTOP + 1, D_PART))))
        L.append(f"    all_goals first | {alts}")
    L += ["", "end PtpLean", ""]
    open(os.path.join(ROOT, "Cert9", "All.lean"), "w", encoding="utf-8", newline="\n").write("\n".join(L))


def main() -> int:
    root = os.path.join(HERE, "PtpLean")
    if "--checks" in sys.argv:
        src = open(os.path.join(root, "Cert9", "Tables.lean"), encoding="utf-8").read()
        n0 = int(src.split("def n09 : ℕ := ")[1].split()[0])
        mods = write_checks(root, n0)
        print(f"wrote Defs.lean and {len(mods)} check modules")
        return 0
    base, w, yc = tables()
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
    out = os.path.join(root, "Cert9")
    os.makedirs(out, exist_ok=True)
    T9 = [[G[l][h] for h in range(P)] for l in range(LEVELS + 1)]
    lines = [
        "/-",
        "# Base-9 certificate numbers (generated by scripts/export_nest9.py; don't edit)",
        "",
        "`tb9[h][L1][L]`, `tw9[h][L1][g][Lu]`, `ty9[g][Ly]`: the counts that the hypothesis `Base9Counts`",
        "promises (level-1 pairs, pairs `(x, U)` with `x ∤ U`, `y` values with both signs), from the",
        "main repository's `certificate_b9_357.json`. `T9[l][h][n]`: layouts of level `l` (the paper's",
        "recursion); `YL9[k][g][n]`: the `y` options of level `k + 2`; `vt9`: the growth vector at",
        f"`μ = {MU.numerator}/{MU.denominator}`; `DP9`: the renewal family's count. The kernel checks all",
        "but the counts (`Cert9/Chk*.lean`).",
        "-/",
        "import PtpLean.NestSlots",
        "",
        "namespace PtpLean.Cert9",
        "",
        f"def tb9 : List (List (List ℕ)) := {lean_list(base)}",
        "",
        f"def tw9 : List (List (List (List ℕ))) := {lean_list(w)}",
        "",
        f"def ty9 : List (List ℕ) := {lean_list(yc)}",
        "",
        f"def T9 : List (List (List ℕ)) := {lean_list(T9)}",
        "",
        f"def YL9 : List (List (List ℕ)) := {lean_list(YL)}",
        "",
        f"def vt9 : List (List ℕ) := {lean_list(v)}",
        "",
        f"def DP9 : List (List ℕ) := {lean_list([row[:n0 + WIN + 1] for row in D])}",
        "",
        f"/-- The window: every phase has a layout at every length from `{n0}` to `{n0 + WIN}`. -/",
        f"def n09 : ℕ := {n0}",
        "",
        "end PtpLean.Cert9",
    ]
    with open(os.path.join(out, "Tables.lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")
    print("wrote", os.path.join(out, "Tables.lean"))
    mods = write_checks(root, n0)
    print(f"wrote Defs.lean and {len(mods)} check modules")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
