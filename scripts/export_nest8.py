"""Export the base-8 nested certificate's numbers as Lean data (hypothesis approach).

Base 8, pattern 357, pieces of up to 7 digits, values capped at 64 bits. The counts per piece
(x, u, y, z) are those of ptp/orderly_check.py (the main repository's independent value-set
implementation), and the pairs (x, u) follow the tag rule: per x the better of "u < x" and
"t does not divide u" for a tag t = p^a that divides x (p a prime below 64), either of which gives
x ∤ u. In Lean these counts are the hypothesis `Base8Counts`; everything below is checked by the
kernel:

- tb8, tw8, ty8: the counts (level-1 pairs x^z, pairs (x, U), y values with both signs);
- T8[l][h][n]: the layouts of level l of n digits from phase h, by the paper's recursion
  (`NestCert.nestG`), for l <= 7 and n <= 40;
- vt8: a positive vector for the renewal family of levels >= 7 (y nested from levels <= 6,
  y up to 40 digits) at growth rate MU = 1601/200.

Usage (from this repo's root; needs the main repo at ../power-tower-parker):
    python scripts/export_nest8.py [--write]      (about 20 minutes; writes everything)
    python scripts/export_nest8.py --checks       (only Cert8/Defs.lean and the check modules)
"""

from __future__ import annotations

import os
import sys
from fractions import Fraction

MAIN = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "..", "power-tower-parker")
sys.path.insert(0, os.path.abspath(MAIN))
import ptp.orderly_check as oc  # noqa: E402

BASE, PAT, LMAX, CAP = 8, (3, 5, 7), 7, 64
P = len(PAT)
LS, MX, MU_, MY = 6, 7, 7, 40   # nested y from levels <= LS; slot bounds x, u, y
LEVELS, NMAX = LS + 1, MY       # the table: levels 1..7, lengths 0..40
MU = Fraction(1601, 200)        # certified growth rate (> 8)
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
    n = len(us)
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


def tables():
    T = oc.slot_tables(BASE, PAT, LMAX, CAP)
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


def get(t, *ix):
    for i in ix:
        if i < 0 or i >= len(t):
            return 0
        t = t[i]
    return t


def levels(base, w, yc):
    """G[l][h][n], exactly NestCert.nestG (lengths <= NMAX)."""
    G = [[[0] * (NMAX + 1) for _ in range(P)] for _ in range(LEVELS + 1)]
    for n in range(NMAX + 1):
        for h in range(P):
            G[1][h][n] = sum(get(base, h, i + 1, n - (i + 1)) for i in range(n))
    for k in range(LEVELS - 1):   # level k + 2 from level k + 1
        for n in range(NMAX + 1):
            for h in range(P):
                s = 0
                for i in range(n):
                    for Lu in range(n):
                        for Ly in range(n):
                            if i + 1 + Lu + Ly >= n:
                                continue
                            ww = get(w, h, i + 1, (h + n - (Lu + Ly)) % P, Lu)
                            if not ww:
                                continue
                            gy = (h + n - Ly) % P
                            ya = 1 if Ly == 0 else get(yc, gy, Ly) + 2 * sum(G[j][gy][Ly] for j in range(k + 2))
                            s += ww * G[k + 1][(h + i + 1) % P][n - (i + 1 + Lu + Ly)] * ya
                G[k + 2][h][n] = s
    return G


def renew(w, yc, G):
    """The renewal counts: w, and y options with nesting from levels <= LS."""
    yr = [[1] + [get(yc, g, Ly) + 2 * sum(G[j][g][Ly] for j in range(LS + 1)) for Ly in range(1, MY + 1)]
          for g in range(P)]
    return yr


def sub_mod(a, c):
    return (a + P * c - c) % P


def apply_T(w, yr, mu, v):
    out = [[Fraction(0)] * P for _ in range(P)]
    for h in range(P):
        for e in range(P):
            s = Fraction(0)
            for i in range(MX):
                for Lu in range(MU_ + 1):
                    for Ly in range(MY + 1):
                        g = sub_mod(e, Lu + Ly)
                        ww = get(w, h, i + 1, g, Lu)
                        if ww:
                            s += Fraction(ww * yr[sub_mod(e, Ly)][Ly]) / mu ** (i + 1 + Lu + Ly) * v[(h + i + 1) % P][g]
            out[h][e] = s
    return out


def vector(w, yr):
    v = [[1.0] * P for _ in range(P)]
    muf = float(MU)
    for _ in range(80):
        t = [[0.0] * P for _ in range(P)]
        for h in range(P):
            for e in range(P):
                s = 0.0
                for i in range(MX):
                    for Lu in range(MU_ + 1):
                        for Ly in range(MY + 1):
                            g = sub_mod(e, Lu + Ly)
                            ww = get(w, h, i + 1, g, Lu)
                            if ww:
                                s += ww * yr[sub_mod(e, Ly)][Ly] / muf ** (i + 1 + Lu + Ly) * v[(h + i + 1) % P][g]
                t[h][e] = s
        rho = max(max(r) for r in t) / max(max(r) for r in v)
        top = max(max(r) for r in t)
        v = [[x / top for x in r] for r in t]
    vi = [[max(1, round(x * 10**6)) for x in r] for r in v]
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


def _dedent4(s):
    """The generator's multi-line strings sit inside a function: drop the 4 spaces it adds."""
    out = "\n".join(l[4:] if l.startswith("    ") else l for l in s.splitlines())
    return out.rstrip() + "\n"


def write_checks(ROOT):
    """The shared definitions and one small module per kernel check (bounded memory)."""
    HDR = "import PtpLean.Cert8.Defs\n\nnamespace PtpLean\nopen Cert8 SlotCert NestCert\n\n"
    GEN = "(generated by scripts/export_nest8.py --checks; don't edit)"

    # 1. shared definitions
    defs = f'''/-
    # Base-8 certificate: the definitions its checks share {GEN}

    The counts `K8` (from the tables), the table of level counts `T8f`, the renewal family's
    coefficients `K8r` (with the `y` options precomputed), and the table `DP8f` of the kernel's count.
    Each check lives in its own small module (`Cert8/Chk*.lean`) so the kernel's memory stays bounded.
    -/
    import PtpLean.Cert8.Tables
    import PtpLean.NestCheck

    namespace PtpLean
    open Cert8 SlotCert NestCert

    /-- The repeated digits of base 8. -/
    def pat8 : List ℕ := [3, 5, 7]

    /-- The promised counts (zero outside the tables). -/
    def K8 : NestCounts where
      base h L1 L := get3 tb8 h L1 L
      w h L1 g Lu := get4 tw8 h L1 g Lu
      yc g Ly := get2 ty8 g Ly

    /-- The table of level counts, zero outside levels `≤ 7`, phases `< 3`, lengths `≤ 40`. -/
    def T8f (ℓ h n : ℕ) : ℕ := if ℓ ≤ 7 ∧ h < 3 ∧ n ≤ 40 then get3 T8 ℓ h n else 0

    /-- The renewal family's coefficients as the kernel reads them: `renewK`'s, with the `y` options
    precomputed (`YC8`, checked in `Cert8/ChkMisc.lean`). -/
    def K8r : SlotCounts where
      base h L1 L := (renewK 6 K8 T8f).base h L1 L
      w h L1 g Lu := (renewK 6 K8 T8f).w h L1 g Lu
      yc g Ly := if g < 3 ∧ Ly ≤ 40 then get2 YC8 g Ly else 0

    /-- The table of the kernel's count, zero past its range. -/
    def DP8f (h n : ℕ) : ℕ := if h < 3 ∧ n ≤ n08 + 54 then get2 DP8 h n else 0

    end PtpLean
    '''
    open(os.path.join(ROOT, 'Cert8', 'Defs.lean'), 'w', encoding='utf-8', newline='\n').write(_dedent4(defs))

    mods = []
    for l in range(8):
        for h in range(3):
            name = f"ChkT{l}{h}"
            mods.append(name)
            body = (f"/- Base-8 certificate: level table, level {l}, phase {h} {GEN} -/\n" + HDR +
                    f"theorem T8_loc{l}_{h} : ∀ n < 41, T8f {l} {h} n ≤ locB 3 7 7 K8 T8f {l} {h} n := by\n"
                    "  decide +kernel\n\nend PtpLean\n")
            open(os.path.join(ROOT, 'Cert8', name + '.lean'), 'w', encoding='utf-8', newline='\n').write(body)
    for h in range(3):
        for part, (lo, cnt) in enumerate([(0, 32), (32, 32)]):
            name = f"ChkD{h}{'ab'[part]}"
            mods.append(name)
            body = (f"/- Base-8 certificate: count table, phase {h}, lengths {lo} to {lo + cnt - 1} {GEN} -/\n" + HDR +
                    f"theorem DP8_loc{h}{'ab'[part]} : ∀ n < {cnt}, DP8f {h} ({lo} + n) ≤ locD 3 7 7 40 K8r DP8f {h} ({lo} + n) := by\n"
                    "  decide +kernel\n\nend PtpLean\n")
            open(os.path.join(ROOT, 'Cert8', name + '.lean'), 'w', encoding='utf-8', newline='\n').write(body)
    misc = (f"/- Base-8 certificate: the y options, the growth step, the window, the vector {GEN} -/\n" + HDR + '''theorem YC8_le_lit : ∀ g < 3, ∀ Ly < 41, get2 YC8 g Ly ≤ (renewK 6 K8 T8f).yc g Ly := by
      decide +kernel

    theorem step8 : StepOk3 3 7 7 40 K8r 1601 200 vt8 := by
      unfold StepOk3; decide +kernel

    theorem DP8_win : ∀ n < 7 + 7 + 40 + 1, ∀ h < 3, 1 ≤ DP8f h (n08 + n) := by decide +kernel

    theorem DP8_range : n08 + 54 < 64 := by decide

    theorem vt8_le : ∀ h < 3, ∀ e < 3, get2 vt8 h e ≤ 1000000 := by decide +kernel

    theorem vt8_pos : ∀ h < 3, ∀ e < 3, 1 ≤ get2 vt8 h e := by decide +kernel

    end PtpLean
    ''')
    open(os.path.join(ROOT, 'Cert8', 'ChkMisc.lean'), 'w', encoding='utf-8', newline='\n').write(_dedent4(misc))
    mods.append("ChkMisc")

    return mods


def main() -> int:
    if "--checks" in sys.argv:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        mods = write_checks(os.path.join(root, "PtpLean"))
        print(f"wrote Defs.lean and {len(mods)} check modules")
        return 0
    base, w, yc = tables()
    G = levels(base, w, yc)
    yr = renew(w, yc, G)
    rho, v, ok = vector(w, yr)
    print(f"radius at 1/{MU}: {rho:.4f}; integer vector passes: {ok}")
    # renewal base: level LS + 1 counts, as SlotCounts.base h 1 L = T(LS+1) h (L + 1)
    base_r = [[[0] * (NMAX + 1) for _ in range(2)] for _ in range(P)]
    for h in range(P):
        for L in range(NMAX):
            base_r[h][1][L] = G[LS + 1][h][L + 1]
    D = dp(base_r, w, yr, 80)
    first = next(n for n in range(81) if all(D[h][m] >= 1 for h in range(P) for m in range(n, min(81, n + MX + MU_ + MY + 1))))
    print(f"window from n0 = {first} (to {first + MX + MU_ + MY})")
    if "--write" not in sys.argv:
        return 0
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out = os.path.join(root, "PtpLean", "Cert8")
    os.makedirs(out, exist_ok=True)
    T8 = [[G[l][h] for h in range(P)] for l in range(LEVELS + 1)]
    lines = [
        "/-",
        "# Base-8 certificate numbers (generated by scripts/export_nest8.py; don't edit)",
        "",
        "`tb8[h][L1][L]`, `tw8[h][L1][g][Lu]`, `ty8[g][Ly]`: the counts that the hypothesis `Base8Counts`",
        "promises (level-1 pairs, pairs `(x, U)` with `x ∤ U`, `y` values with both signs).",
        "`T8[l][h][n]`: layouts of level `l` (the paper's recursion), `vt8`: the growth vector at",
        f"`μ = {MU.numerator}/{MU.denominator}`. The kernel checks `T8` and `vt8` (`Cert8.lean`).",
        "-/",
        "import PtpLean.NestSlots",
        "",
        "namespace PtpLean.Cert8",
        "",
        f"def tb8 : List (List (List ℕ)) := {lean_list(base)}",
        "",
        f"def tw8 : List (List (List (List ℕ))) := {lean_list(w)}",
        "",
        f"def ty8 : List (List ℕ) := {lean_list(yc)}",
        "",
        f"def T8 : List (List (List ℕ)) := {lean_list(T8)}",
        "",
        f"def vt8 : List (List ℕ) := {lean_list(v)}",
        "",
        "/-- The renewal family's `y` options (`renewK`'s `yc`: piece values plus twice the values of",
        "levels up to 6), precomputed so the kernel's count reads them; checked against `T8`. -/",
        f"def YC8 : List (List ℕ) := {lean_list(yr)}",
        "",
        "/-- The kernel's count of the renewal family, `DP8[h][n]` for `n ≤ n08 + 54`, as a table: checked",
        "one entry at a time (`table_le_dpCount3`), so the window needs no evaluation of `dpCount3`. -/",
        f"def DP8 : List (List ℕ) := {lean_list([row[:first + MX + MU_ + MY + 1] for row in D])}",
        "",
        f"/-- The window: every phase has a layout at every length from `{first}` to"
        f" `{first + MX + MU_ + MY}`. -/",
        f"def n08 : ℕ := {first}",
        "",
        "end PtpLean.Cert8",
    ]
    with open(os.path.join(out, "Tables.lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")
    print("wrote", os.path.join(out, "Tables.lean"))
    mods = write_checks(os.path.join(root, "PtpLean"))
    print(f"wrote Defs.lean and {len(mods)} check modules")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
