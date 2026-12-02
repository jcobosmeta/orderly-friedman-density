"""Export a slot certificate (OrderlyFriedman/Slots.lean) as Lean data: witnesses, count tables, growth vector.

Base 6 (pattern 345) and base 7 (pattern 3456). For each phase h and length L = 1..6: the
positive integers that the piece of phase h and length L makes and no shorter piece of the same
phase makes, with values capped at 64 bits (A080035's rules otherwise), each with one expression
on the piece's digits, and a flag for the ones usable as x (>= 2, not a perfect power). From
them the slot sets: x, u (>= 2), y (+-v), z (>= 73).

Also the count tables (level-1 pairs x^z, pairs x, u with u < x, y choices) and a positive
vector v with T v >= v for the one-level operator T at 1/MU (dpCount_growth).

Lean checks every witness and every table entry, so nothing here has to be trusted: this script
only proposes. Written from the rules alone; it imports nothing outside the standard library.

Usage (from the repo root):  python scripts/export_slots.py 6 --write   (about 15 s; base 7 longer)
Writes OrderlyFriedman/Cert<base>/W*.lean and OrderlyFriedman/Cert<base>/Tables.lean. Without --write it only
prints the set sizes, the growth check and the first counts.
"""

from __future__ import annotations

import bisect
import os
import sys
from fractions import Fraction

# base -> (pattern, certified growth rate MU > base, files per phase)
PRESETS = {
    6: ((3, 4, 5), Fraction(13, 2), 4),  # true rate ~6.85
    7: ((3, 4, 5, 6), Fraction(351, 50), 4),  # true rate ~7.08; radius 1.045 at 7.02
}
MAX_LEN, CAP = 6, 64
ZMIN = 73
CHUNK = 400  # witnesses per Lean definition
BASE, PATTERN, MU, FILES_PER_PHASE = 6, PRESETS[6][0], PRESETS[6][1], PRESETS[6][2]
P = len(PATTERN)


def configure(base: int) -> None:
    global BASE, PATTERN, MU, FILES_PER_PHASE, P
    BASE = base
    PATTERN, MU, FILES_PER_PHASE = PRESETS[base]
    P = len(PATTERN)
    _memo.clear()


def fits(v: Fraction) -> bool:
    return not (abs(v.numerator) >> CAP or v.denominator >> CAP)


def power(a: Fraction, e: int):
    """a^e for an integer e, or None if undefined or past the cap (as in orderly_check)."""
    if e == 0:
        return None if a == 0 else Fraction(1)
    if a == 0:
        return Fraction(0) if e > 0 else None
    if abs(a) == 1:
        return Fraction(1) if (a == 1 or e % 2 == 0) else Fraction(-1)
    n, d, k = abs(a.numerator), a.denominator, abs(e)
    if (n > 1 and (n.bit_length() - 1) * k >= CAP) or (d > 1 and (d.bit_length() - 1) * k >= CAP):
        return None
    N, Dn = n**k, d**k
    if N >> CAP or Dn >> CAP:
        return None
    sign = -1 if (a < 0 and k % 2) else 1
    return Fraction(sign * N, Dn) if e > 0 else Fraction(sign * Dn, N)


_memo: dict[tuple, dict] = {}


def values(dig: tuple) -> dict:
    """value -> one Lean expression (a string) with that value, over the digits `dig`."""
    got = _memo.get(dig)
    if got is not None:
        return got
    out: dict = {}
    if dig[0] != 0 or len(dig) == 1:
        v = 0
        for d in dig:
            v = v * BASE + d
        if not v >> CAP:
            out[Fraction(v)] = "(chunk [" + ", ".join(map(str, dig)) + "])"
    for i in range(1, len(dig)):
        A, B = values(dig[:i]), values(dig[i:])
        for a, ea in A.items():
            for b, eb in B.items():
                for v, op in ((a + b, "add"), (a * b, "mul")):
                    if v not in out and fits(v):
                        out[v] = f"({op} {ea} {eb})"
                if b != 0:
                    v = a / b
                    if v not in out and fits(v):
                        out[v] = f"(div {ea} {eb})"
                if b.denominator == 1:
                    v = power(a, b.numerator)
                    if v is not None and v not in out:
                        out[v] = f"(pow {ea} {eb})"
    for v, e in list(out.items()):
        if -v not in out:
            out[-v] = f"(neg {e})"
    _memo[dig] = out
    return out


def perfect_power(n: int) -> bool:
    bits = n.bit_length()
    for k in range(2, bits + 1):
        lo, hi = 1, 1 << (bits // k + 1)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid**k <= n:
                lo = mid
            else:
                hi = mid - 1
        if lo >= 2 and lo**k == n:
            return True
    return False


def phase_witnesses(h: int):
    """(L, v, expression, is_x) for phase h, sorted by v; and the sets by length."""
    seen: set = set()
    out = []
    for L in range(1, MAX_LEN + 1):
        vals = values(tuple(PATTERN[(h + i) % P] for i in range(L)))
        ints = {v.numerator for v in vals if v.denominator == 1 and v >= 1}
        new = ints - seen
        seen |= ints
        for v in new:
            out.append((L, v, vals[Fraction(v)], v >= 2 and not perfect_power(v)))
    out.sort(key=lambda t: t[1])
    return out


def sets(ws):
    S = {k: {L: [] for L in range(1, MAX_LEN + 1)} for k in "xuaz"}
    for L, v, _, isx in ws:  # ws is sorted by v, so every list is sorted
        S["a"][L].append(v)
        if v >= 2:
            S["u"][L].append(v)
        if isx:
            S["x"][L].append(v)
        if v >= ZMIN:
            S["z"][L].append(v)
    return S


def tables(S):
    """base[h][L1][L], w[h][L1][g][Lu], yc[g][Ly] (0 where a slot is out of range)."""
    M = MAX_LEN
    base = [[[0] * (M + 1) for _ in range(M + 1)] for _ in range(P)]
    w = [[[[0] * (M + 1) for _ in range(P)] for _ in range(M + 1)] for _ in range(P)]
    yc = [[1] + [2 * len(S[g]["a"][L]) for L in range(1, M + 1)] for g in range(P)]
    for h in range(P):
        for L1 in range(1, M + 1):
            xs = S[h]["x"][L1]
            for L in range(1, M + 1):
                base[h][L1][L] = len(xs) * len(S[(h + L1) % P]["z"][L])
            for g in range(P):
                w[h][L1][g][0] = len(xs)
                for Lu in range(1, M + 1):
                    us = S[g]["u"][Lu]
                    w[h][L1][g][Lu] = sum(bisect.bisect_left(us, x) for x in xs)
    return base, w, yc


def sub_mod(a: int, c: int) -> int:
    return (a + P * c - c) % P


def dp_counts(base, w, yc, n_max):
    """dpCount(h, n) for n <= n_max, as NestSlots' slotTable computes it (Mx = Mu = My = M)."""
    M = MAX_LEN
    K = lambda f, *a: f(*a)
    def B(h, L1, L):
        return base[h][L1][L] if L1 <= M and L <= M else 0
    def W(h, L1, g, Lu):
        return w[h][L1][g][Lu] if L1 <= M and Lu <= M else 0
    def Y(g, Ly):
        return yc[g][Ly] if Ly <= M else 0
    D = [[0] * (n_max + 1) for _ in range(P)]
    for n in range(1, n_max + 1):
        for h in range(P):
            s = sum(B(h, i + 1, n - (i + 1)) for i in range(M) if i + 1 <= n)
            for i in range(M):
                for Lu in range(M + 1):
                    for Ly in range(M + 1):
                        if i + 1 + Lu + Ly < n:
                            s += (W(h, i + 1, (h + n - (Lu + Ly)) % P, Lu) * Y((h + n - Ly) % P, Ly)
                                  * D[(h + i + 1) % P][n - (i + 1 + Lu + Ly)])
            D[h][n] = s
    return D


def apply_T(w, yc, mu: Fraction, v):
    """(T v)[h][e] = sum of w * yc / mu^len * v[(h + i + 1) % P][subMod e (Lu + Ly)]."""
    M = MAX_LEN
    out = [[Fraction(0)] * P for _ in range(P)]
    for h in range(P):
        for e in range(P):
            s = Fraction(0)
            for i in range(M):
                for Lu in range(M + 1):
                    for Ly in range(M + 1):
                        g = sub_mod(e, Lu + Ly)
                        s += (Fraction(w[h][i + 1][g][Lu] * yc[sub_mod(e, Ly)][Ly])
                              / mu ** (i + 1 + Lu + Ly) * v[(h + i + 1) % P][g])
            out[h][e] = s
    return out


def growth_vector(w, yc, mu):
    """A positive integer vector v with T v >= v at 1/mu (power iteration, then rounding)."""
    v = [[1.0] * P for _ in range(P)]
    for _ in range(60):
        t = apply_T(w, yc, mu, [[Fraction(x) for x in r] for r in v])
        t = [[float(x) for x in r] for r in t]
        rho = max(max(r) for r in t) / max(max(r) for r in v)
        top = max(max(r) for r in t)
        v = [[x / top for x in r] for r in t]
    vi = [[max(1, round(x * 10**6)) for x in r] for r in v]
    tv = apply_T(w, yc, mu, [[Fraction(x) for x in r] for r in vi])
    ok = all(tv[h][e] >= vi[h][e] for h in range(P) for e in range(P))
    return rho, vi, ok


PARTS = "abcdefgh"


def write_part(h: int, f: int, ws: list, path: str) -> None:
    names = []
    lines = [
        "/-",
        f"# Base-{BASE} certificate, phase {h}, part {PARTS[f]} (generated by scripts/export_slots.py; don't edit)",
        "",
        f"{len(ws)} witnesses `⟨L, v, e, isX⟩`: the piece of `{star()}` from phase {h} of length `L` makes",
        "`v` by the expression `e`. Sorted by `v`. Each chunk is checked by the kernel.",
        "-/",
        "import OrderlyFriedman.SlotCheck",
        "",
        f"namespace OrderlyFriedman.Cert{BASE}",
        "open Expr",
        "",
    ]
    for c in range(0, len(ws), CHUNK):
        name = f"w{h}{PARTS[f]}_{c // CHUNK}"
        names.append(name)
        lines.append(f"def {name} : List SWit := [")
        chunk = ws[c:c + CHUNK]
        for i, (L, v, e, isx) in enumerate(chunk):
            lines.append(f"  ⟨{L}, {v}, {e}, {'true' if isx else 'false'}⟩" + ("," if i + 1 < len(chunk) else "]"))
        lines.append("")
        lines.append(f"theorem {name}_ok : {name}.all (SWit.ok {BASE} {lean_list(list(PATTERN))} {h}) = true := by")
        lines.append("  decide +kernel")
        lines.append("")
    whole = f"W{h}{PARTS[f]}"
    lines.append(f"/-- Part {PARTS[f]} of phase {h}. -/")
    lines.append(f"def {whole} : List SWit := " + " ++ ".join(names))
    lines.append("")
    lines.append(f"theorem {whole}_ok : {whole}.all (SWit.ok {BASE} {lean_list(list(PATTERN))} {h}) = true := by")
    lines.append(f"  simp only [{whole}, List.all_append, " + ", ".join(f"{n}_ok" for n in names)
                 + ", Bool.and_self]")
    lines.append("")
    lines.append(f"end OrderlyFriedman.Cert{BASE}")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


def star() -> str:
    return "".join(map(str, PATTERN)) + "…"


def lean_list(x) -> str:
    if isinstance(x, list):
        return "[" + ", ".join(lean_list(y) for y in x) + "]"
    return str(x)


def write_tables(base, w, yc, v, path: str) -> None:
    lines = [
        "/-",
        f"# Base-{BASE} certificate: count tables and growth vector (generated by scripts/export_slots.py; don't edit)",
        "",
        f"`tb{BASE}[h][L1][L]`: level-1 pairs `x^z`; `tw{BASE}[h][L1][g][Lu]`: pairs `(x, U)` with `U < x`",
        f"(`Lu = 0`: no `u`); `ty{BASE}[g][Ly]`: choices for `y` (`Ly = 0`: none). `vt{BASE}[h][e]`: the growth",
        f"vector at `μ = {MU.numerator}/{MU.denominator}`. The kernel checks every entry (`Cert{BASE}.lean`).",
        "-/",
        "import OrderlyFriedman.SlotCheck",
        "",
        f"namespace OrderlyFriedman.Cert{BASE}",
        "",
        f"def tb{BASE} : List (List (List ℕ)) := {lean_list(base)}",
        "",
        f"def tw{BASE} : List (List (List (List ℕ))) := {lean_list(w)}",
        "",
        f"def ty{BASE} : List (List ℕ) := {lean_list(yc)}",
        "",
        f"def vt{BASE} : List (List ℕ) := {lean_list(v)}",
        "",
        f"end OrderlyFriedman.Cert{BASE}",
    ]
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    configure(int(args[0]) if args else 6)
    W = [phase_witnesses(h) for h in range(P)]
    S = [sets(ws) for ws in W]
    for h in range(P):
        print(f"phase {h}: {len(W[h])} witnesses; by length: "
              + " ".join(f"{L}:{len(S[h]['a'][L])}/{len(S[h]['u'][L])}/{len(S[h]['x'][L])}/{len(S[h]['z'][L])}"
                         for L in range(1, MAX_LEN + 1)) + "  (all/u/x/z)")
    base, w, yc = tables(S)
    rho, v, ok = growth_vector(w, yc, MU)
    print(f"radius at 1/{MU}: {rho:.4f}; integer vector passes: {ok}")
    D = dp_counts(base, w, yc, 40)
    for n in range(0, 41):
        print(n, [D[h][n] for h in range(P)])
    if "--write" not in sys.argv:
        return 0
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    outdir = os.path.join(root, "OrderlyFriedman", f"Cert{BASE}")
    os.makedirs(outdir, exist_ok=True)
    for h in range(P):
        ws = W[h]
        n = len(ws)
        for f in range(FILES_PER_PHASE):
            part = ws[f * n // FILES_PER_PHASE:(f + 1) * n // FILES_PER_PHASE]
            write_part(h, f, part, os.path.join(outdir, f"W{h}{PARTS[f]}.lean"))
    write_tables(base, w, yc, v, os.path.join(outdir, "Tables.lean"))
    write_lists(S, os.path.join(outdir, "Lists.lean"))
    for h in range(P):
        write_phase(h, os.path.join(outdir, f"P{h}.lean"))
    print(f"wrote {outdir}")
    return 0


def write_lists(S, path: str) -> None:
    """The slot lists by phase and length (index 0 = length 0, empty), as literals: the table
    checks run on these, and each phase file checks them against the witnesses."""
    M = MAX_LEN
    xs = [[[]] + [S[h]["x"][L] for L in range(1, M + 1)] for h in range(P)]
    us = [[[]] + [S[h]["u"][L] for L in range(1, M + 1)] for h in range(P)]
    zn = [[0] + [len(S[h]["z"][L]) for L in range(1, M + 1)] for h in range(P)]
    yn = [[0] + [len(S[h]["a"][L]) for L in range(1, M + 1)] for h in range(P)]
    lines = [
        "/-",
        f"# Base-{BASE} certificate: the slot lists (generated by scripts/export_slots.py; don't edit)",
        "",
        f"`xl{BASE}[h][L]`, `ul{BASE}[h][L]`: the `x` and `u` values of the piece of phase `h` and length `L`,",
        f"sorted; `zn{BASE}[h][L]`, `yn{BASE}[h][L]`: how many `z` values and positive values it has.",
        "The phase files `P*.lean` check each against the witnesses.",
        "-/",
        "import OrderlyFriedman.SlotCheck",
        "",
        f"namespace OrderlyFriedman.Cert{BASE}",
        "",
    ]
    # long literals are cut into chunks of CHUNK (Lean's list syntax nests one level per entry)
    for name, T in (("xl", xs), ("ul", us)):
        rows = []
        for h in range(P):
            row = []
            for L in range(M + 1):
                lst = T[h][L]
                parts = []
                for c in range(0, len(lst), CHUNK):
                    pn = f"{name}{BASE}_{h}_{L}_{c // CHUNK}"
                    lines.append(f"def {pn} : List ℕ := {lean_list(lst[c:c + CHUNK])}")
                    parts.append(pn)
                row.append(" ++ ".join(parts) if parts else "[]")
            rows.append("[" + ", ".join(f"({r})" if "++" in r else r for r in row) + "]")
        lines.append("")
        lines.append(f"def {name}{BASE} : List (List (List ℕ)) := [" + ",\n  ".join(rows) + "]")
        lines.append("")
    lines += [
        f"def zn{BASE} : List (List ℕ) := {lean_list(zn)}",
        "",
        f"def yn{BASE} : List (List ℕ) := {lean_list(yn)}",
        "",
        f"end OrderlyFriedman.Cert{BASE}",
    ]
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


def write_phase(h: int, path: str) -> None:
    """Phase h: its witnesses joined, checked, sorted, and its slot lists checked against them."""
    B, M = BASE, MAX_LEN
    Wn = f"W{B}_{h}"
    parts = [f"W{h}{PARTS[f]}" for f in range(FILES_PER_PHASE)]
    pat = lean_list(list(PATTERN))
    lines = [
        "/-",
        f"# Base-{B} certificate, phase {h} (generated by scripts/export_slots.py; don't edit)",
        "",
        f"The witnesses of phase {h}, checked, sorted, and the slot lists of `Lists.lean` checked",
        "against them, one length at a time (each check is a small kernel computation).",
        "-/",
    ] + [f"import OrderlyFriedman.Cert{B}.{q}" for q in parts] + [
        f"import OrderlyFriedman.Cert{B}.Lists",
        "import Mathlib.Tactic.IntervalCases",
        "",
        f"namespace OrderlyFriedman.Cert{B}",
        "",
        f"/-- All witnesses of phase {h}. -/",
        f"def {Wn} : List SWit := " + " ++ ".join(parts),
        "",
        f"theorem {Wn}_ok : {Wn}.all (SWit.ok {B} {pat} {h}) = true := by",
        f"  simp only [{Wn}, List.all_append, " + ", ".join(f"{q}_ok" for q in parts) + ", Bool.and_self]",
        "",
        f"theorem {Wn}_sorted : strictInc ({Wn}.map (·.v)) = true := by",
        "  decide +kernel",
        "",
    ]
    checks = {
        "x": (f"sel {Wn} {{L}} qX = (xl{B}.getD {h} []).getD {{L}} []", None),
        "u": (f"sel {Wn} {{L}} qU = (ul{B}.getD {h} []).getD {{L}} []", None),
        "z": (f"(sel {Wn} {{L}} (qZ {ZMIN})).length = get2 zn{B} {h} {{L}}", None),
        "y": (f"(sel {Wn} {{L}} qY).length = get2 yn{B} {h} {{L}}", None),
    }
    for k, (stmt, _) in checks.items():
        for L in range(M + 1):
            lines.append(f"theorem {Wn}_{k}{L} : {stmt.format(L=L)} := by decide +kernel")
        allstmt = stmt.replace("{L}", "L")
        lines.append("")
        lines.append(f"theorem {Wn}_{k}s : ∀ L < {M + 1}, {allstmt} := by")
        lines.append(f"  intro L hL; interval_cases L")
        lines.append("  exacts [" + ", ".join(f"{Wn}_{k}{L}" for L in range(M + 1)) + "]")
        lines.append("")
    lines.append(f"end OrderlyFriedman.Cert{B}")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")

if __name__ == "__main__":
    raise SystemExit(main())
