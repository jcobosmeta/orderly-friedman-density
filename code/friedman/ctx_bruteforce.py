"""Brute-force check of the base-10 second-moment operators (friedman/ctx_ops.py) on small exact tables.

Check 1 of notes/review_b10.md ("Operator against definition, small sizes").

The operators never look at values: they combine counts and intersection sizes (how many x two pieces
share, how many contexts two context sets share, ...). This module starts from the sets themselves and
counts by the definition:

1. Small exact sets, indexed like the real ones: for each piece (start phase h, length L) the x, u, y and
   level-1 exponent values (za: slot-free, zb: slotted), and the context sets C[h, r, g, m] (start h,
   pre-length class r, post phase g, m digits in all) with their U-only subsets. `real_sets` takes them
   from the digits of 357357... (exact value sets at cap 64, `ctx_engine.unions`), thinned by a hash of
   the value so that a value is kept or dropped everywhere at once; `random_sets` draws them from small
   ranges, so values are shared between pieces, phases and context sets far more often than in real data,
   and x | U is common.
2. `brute`: every layout of an n-digit run, n <= N, from every start phase, by the layout rules (the options
   in ctx_ops.OPTS): level 1 is x^z (z in za), or a slotted x^z (z in zb) followed by the identity, a context
   or a combo (u piece then y piece, longer than MC); level k >= 2 is the same with a level-(k-1) value
   as E, plus the nested forms (identity or a u piece, or a U-only context, then +- a value of level
   <= k-1). Layouts with x | U don't exist. Layouts are grouped by their chain (x, E, U, Y, with E and a
   nested Y by their own chains), which by the decoding lemma (density.md) is the same as grouping by
   value. So layouts and ordered pairs of layouts with equal values are counted exactly, per level, start
   and end phases and lengths.
3. The same numbers from the code of the proof: `ctx_ops.single_parts` with z a truncated power series and
   the level recursion of `ctx_exact.verify_single`; `ctx_exact.pair_bound`'s terms (with every x | U
   correction) and `ctx_ops.pair_parts`' level 1 with s = (sA, sB), two variables, so that a pair of lengths
   (a, b) weighs sA^a sB^b (ctx_ops.pair_weight; the proof uses one s, i.e. s^(a + b)), and the level
   recursion of `ctx_exact._levels_then_tail`. The tables come from `tables` (plain Python sets);
   `helper_tables` rebuilds the parts that ctx_tables' compiled helpers make, and they must agree.

The layout counts must match exactly, and the pair counts must never be lower than the brute force's.
They are higher where pairs of nonexistent layouts are counted: the operator subtracts x | U pairs for two
contexts, two combos, two U-only contexts and two u pieces, but not across a context and a combo or a
U-only context and a u piece (no table for those). `brute(..., model=True)` keeps those layouts as
phantoms, tagged with their slot types at the x | U nodes, and counts the phantom pairs that are crossed at
every such node: that count must equal the operator's on every entry, which accounts for all of the excess.

    python -m friedman.ctx_bruteforce                  # the standard runs, ~2.5 min, 2 GB
    python -m friedman.ctx_bruteforce --real 5 4 12    # pieces <= 5 digits, contexts <= 4, layouts up to 12 digits
    python -m friedman.ctx_bruteforce --seeds 3-40     # random tables (memory: ~0.5 GB per million chains)
"""
import argparse
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np

from . import ctx_exact
from . import ctx_ops

PATTERN = (3, 5, 7)


# ------------------------------------------------------------------ small exact sets

def _keep(a, rate, salt, small=20):
    """Hash thinning: keep the value a (an integer >= 0) with probability ~rate, the same everywhere; values
    below `small` are always kept (they are the ones most shared between pieces)."""
    if a < small or rate >= 1:
        return True
    h = ((a * 0x9E3779B97F4A7C15 + salt * 0xBF58476D1CE4E5B9) & (2**64 - 1)) >> 40
    return h < rate * 2**24


def _perfect_power(a):
    for k in range(2, a.bit_length() + 1):
        r = round(a ** (1 / k))
        for c in (r - 1, r, r + 1):
            if c >= 2 and c ** k == a:
                return True
    return False


def real_sets(ML=4, MC=3, rate=0.02, ctx_rate=None, zsplit=100, salt=1, small=20, base=10, pattern=PATTERN):
    """Sets from the digits of the pattern: the integers each piece makes that are new for its start (exact
    value sets, cap 64), and the integer contexts of ctx_engine.unions. Piece values are kept by `_keep`
    (rate, all values below `small`), contexts by a hash of (U, Y) (ctx_rate, small ones too: there are
    many). za: new integers 2 <= z < zsplit, zb: z >= zsplit."""
    from . import ctx_engine as ce
    from . import orderly_engine as oe
    P = len(pattern)
    vs = oe.ValueSets(base)
    X, U, Ya, ZA, ZB = {}, {}, {}, {}, {}
    for h in range(P):
        seen = set()
        for L in range(1, ML + 1):
            dig = tuple(pattern[(h + i) % P] for i in range(L))
            ints = {abs(int(v)) for v in oe.values(dig, base, vs) if Fraction(v).denominator == 1}
            new = {a for a in ints - seen if _keep(a, rate, salt, small)}
            seen |= ints
            X[h, L] = {a for a in new if a >= 2 and not _perfect_power(a)}
            U[h, L] = {a for a in new if a >= 2}
            Ya[h, L] = {a for a in new if a >= 1}
            ZA[h, L] = {a for a in new if 2 <= a < zsplit}
            ZB[h, L] = {a for a in new if a >= zsplit}
    cr = rate if ctx_rate is None else ctx_rate
    C = {}
    for (h, r, g, m), A in ce.unions(base, pattern, MC, verbose=False).items():
        S = set()
        for row in A.tolist():
            Uv, Yv = int(row[0]), (-int(row[2]) if row[4] else int(row[2]))
            if _keep((Uv << 40) ^ (Yv & (2**40 - 1)), cr, salt, 0):
                S.add((Uv, Yv))
        C[h, r, g, m] = S
    return dict(P=P, ML=ML, MC=MC, X=X, U=U, Ya=Ya, ZA=ZA, ZB=ZB, C=C)


def random_sets(seed=1, ML=3, MC=2, P=3, px=0.15, pu=0.15, py=0.12, pz=0.25, pc=0.04, vmax=12, cmax=4):
    """Sets drawn at random from small ranges, so that values coincide often (between pieces, phases, context
    sets, contexts and combos) and x | U is common. Contexts (U, Y): 1 <= U <= cmax, |Y| <= cmax, new
    across m for each (h, r, g) as in the real sets; U-only ones (Y = 0) four times as likely."""
    rng = np.random.default_rng(seed)
    nonpow = [a for a in range(2, vmax + 1) if not _perfect_power(a)]
    X, U, Ya, ZA, ZB = {}, {}, {}, {}, {}
    for h in range(P):
        for L in range(1, ML + 1):
            X[h, L] = {a for a in nonpow if rng.random() < px}
            U[h, L] = {a for a in range(2, vmax + 1) if rng.random() < pu}
            Ya[h, L] = {a for a in range(1, vmax + 1) if rng.random() < py}
            ZA[h, L] = {a for a in range(2, 6) if rng.random() < pz}
            ZB[h, L] = {a for a in range(6, 10) if rng.random() < pz}
    C = {}
    allc = [(a, b) for a in range(1, cmax + 1) for b in range(-cmax, cmax + 1) if (a, b) != (1, 0)]
    for h in range(P):
        for r in range(P):
            for g in range(P):
                used = set()
                for m in range(1, MC + 1):
                    S = {c for c in allc if c not in used and rng.random() < pc * (1 + (c[1] == 0) * 3)}
                    used |= S
                    C[h, r, g, m] = S
    return dict(P=P, ML=ML, MC=MC, X=X, U=U, Ya=Ya, ZA=ZA, ZB=ZB, C=C)


def _ctx_sets(D):
    """The context sets as ctx_tables keys them: (h, r, g, m) and the U-only ones (h, r, g, m, 0)."""
    C = {k: set(v) for k, v in D['C'].items() if v}
    for k in list(C):
        z = {c for c in C[k] if c[1] == 0}
        if z:
            C[k + (0,)] = z
    return C


def sizes(D):
    P, ML = D['P'], D['ML']
    out = {cls: [[len(D[cls][h, L]) for L in range(1, ML + 1)] for h in range(P)] for cls in ('X', 'U', 'Ya', 'ZA', 'ZB')}
    out['C'] = [sum(len(v) for (h, r, g, m), v in D['C'].items() if m == mm) for mm in range(1, D['MC'] + 1)]
    return out


# ------------------------------------------------------------------ tables, as ctx_tables builds them

def tables(D):
    """The table dict ctx_ops reads (same keys and meaning as ctx_tables.build_tables), from the sets."""
    P, ML = D['P'], D['ML']
    X, U, Ya, ZA, ZB = D['X'], D['U'], D['Ya'], D['ZA'], D['ZB']
    pieces = sorted((h, L) for h in range(P) for L in range(1, ML + 1))
    pidx = {p: i for i, p in enumerate(pieces)}
    cnt = {'x': {p: len(X[p]) for p in pieces}, 'u': {p: len(U[p]) for p in pieces},
           'y': {p: 2 * len(Ya[p]) for p in pieces}, 'zbig': {p: len(ZA[p]) for p in pieces},
           'zslot': {p: len(ZB[p]) for p in pieces}}
    W = {(a, b): sum(1 for x in X[a] for u in U[b] if u % x) for a in pieces for b in pieces}
    C = _ctx_sets(D)
    cks = sorted(C, key=lambda c: (len(c), c))
    cidx = {c: i for i, c in enumerate(cks)}
    I = {}
    for cls, S in (('x', X), ('u', U), ('y', Ya), ('za', ZA), ('zb', ZB)):
        I[cls] = np.array([[len(S[a] & S[b]) for b in pieces] for a in pieces], np.int64)
    CC = np.array([[len(C[a] & C[b]) for b in cks] for a in cks], np.int64)
    CUY = {}
    for c in cks:
        for pu in pieces:
            n = sum(1 for (Uv, Yv) in C[c] if Yv == 0 and Uv in U[pu])
            if n:
                CUY[c, pu, None] = n
            for py in pieces:
                if py[0] == (pu[0] + pu[1]) % P:
                    n = sum(1 for (Uv, Yv) in C[c] if Yv != 0 and Uv in U[pu] and abs(Yv) in Ya[py])
                    if n:
                        CUY[c, pu, py] = n
        for py in pieces:
            n = sum(1 for (Uv, Yv) in C[c] if Uv == 1 and Yv != 0 and abs(Yv) in Ya[py])
            if n:
                CUY[c, None, py] = n
    BAD = {(p, c): sum(1 for x in X[p] for (Uv, _) in C[c] if Uv % x == 0) for p in pieces for c in cks}
    npc, nc = len(pieces), len(cks)
    BP = np.zeros((npc, npc, nc, nc), np.int32)
    for a in range(nc):
        for b in range(nc):
            shared = C[cks[a]] & C[cks[b]]
            if not shared:
                continue
            for ia, pa in enumerate(pieces):
                for ib, pb in enumerate(pieces):
                    BP[ia, ib, a, b] = sum(1 for x in X[pa] & X[pb] for (Uv, _) in shared if Uv % x == 0)
    BPu = np.zeros((npc, npc, npc, npc), np.int32)
    for ia, pa in enumerate(pieces):
        for ib, pb in enumerate(pieces):
            xs = X[pa] & X[pb]
            if not xs:
                continue
            for ua, qa in enumerate(pieces):
                for ub, qb in enumerate(pieces):
                    BPu[ia, ib, ua, ub] = sum(1 for x in xs for u in U[qa] & U[qb] if u % x == 0)
    return dict(P=P, ML=ML, MC=D['MC'], pieces=pieces, pidx=pidx, cnt=cnt, W=W, C={c: len(C[c]) for c in cks},
                cks=cks, cidx=cidx, I=I, CC=CC, CUY=CUY, BAD=BAD, BP=BP, BPu=BPu)


def helper_tables(D, T):
    """The parts of the tables that ctx_tables' compiled helpers build (piece and context intersections, x | U
    counts and pairs), from the same sets as uint64 keys and context rows; returns the names that differ."""
    from . import ctx_tables as ct
    from .orderly_engine import _bad_counts
    pieces, cks = T['pieces'], T['cks']
    bad = []
    for cls, S in (('x', D['X']), ('u', D['U']), ('y', D['Ya']), ('za', D['ZA']), ('zb', D['ZB'])):
        arrs = [np.sort(ct._k1_of(np.array(sorted(S[p]), np.uint64))) for p in pieces]
        if not np.array_equal(ct.cooccurrence(arrs), T['I'][cls]):
            bad.append(f'I[{cls}]')
    C = _ctx_sets(D)
    rows = {}
    for c in cks:
        A = np.ones((len(C[c]), 5), np.uint64)
        for i, (Uv, Yv) in enumerate(sorted(C[c])):
            A[i, 0], A[i, 2], A[i, 4] = Uv, abs(Yv), int(Yv < 0)
        rows[c] = A
    if not np.array_equal(ct.cooccurrence(ct.ctx_ids(rows, cks)), T['CC']):
        bad.append('CC')
    xex = {p: np.array(sorted(D['X'][p]), np.uint64) for p in pieces}
    if not np.array_equal(ct.ctx_badpairs(rows, cks, pieces, xex), T['BP']):
        bad.append('BP')
    uex = {p: np.array(sorted(D['U'][p]), np.uint64) for p in pieces}
    if not np.array_equal(ct.u_badpairs(uex, pieces, xex), T['BPu']):
        bad.append('BPu')
    mkeys, mvals, maxx = ct._xmap(pieces, xex)
    for c in cks:
        us = rows[c][:, 0].copy()
        b = _bad_counts(us, mkeys, mvals, len(pieces), maxx) if len(us) and maxx else np.zeros(len(pieces), np.int64)
        if any(int(b[i]) != T['BAD'][p, c] for i, p in enumerate(pieces)):
            bad.append(f'BAD {c}')
            break
    return bad


WORK = __import__('pathlib').Path(__file__).resolve().parents[1] / 'data' / 'checkpoints' / 'ctx_bruteforce'


def big_tables(D, work=None):
    """The tables as the proof's run built them: ctx_tables_big.main on the sets D, written in its input formats
    (counts.json, x_exact.npz, sorted K1 keys per piece and class, contexts as (U, |Y|, sign) rows; every x
    exact, so piece_extras has no fingerprint-only x). Files go to a temporary folder under data/checkpoints."""
    import json
    import pickle
    import tempfile
    from pathlib import Path
    from . import ctx_tables as ct
    from . import ctx_tables_big as ctb
    from . import orderly_big as big
    P, ML, MC = D['P'], D['ML'], D['MC']
    assert P == len(PATTERN)
    pieces = sorted((h, L) for h in range(P) for L in range(1, ML + 1))
    WORK.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work or WORK) as tmp:
        tmp = Path(tmp)
        keydir, ctxdir, out = tmp / 'keys', tmp / 'ctx', tmp / 'out'
        (keydir / 'npy').mkdir(parents=True)
        ctxdir.mkdir()
        nm = lambda p: f'{p[0]},{p[1]}'
        T = tables(D)
        counts = {k: {nm(p): v for p, v in T['cnt'][k].items()} for k in T['cnt']}
        counts['W'] = {f'{nm(a)};{nm(b)}': v for (a, b), v in T['W'].items()}
        (keydir / 'counts.json').write_text(json.dumps(counts))
        np.savez(keydir / 'x_exact.npz', **{f'{h}_{L}': np.array(sorted(D['X'][h, L]), np.uint64) for h, L in pieces})
        for p in pieces:
            for cls, S in (('x', D['X']), ('u', D['U']), ('y', D['Ya']), ('za', D['ZA']), ('zb', D['ZB'])):
                k = np.unique(ct._k1_of(np.array(sorted(S[p]), np.uint64)))
                np.save(keydir / 'npy' / f'{ct.piece_name(PATTERN, *p)}_{cls}.npy', k)

        def rows(S):
            A = np.zeros((len(S), 3), np.uint64)
            for i, (Uv, Yv) in enumerate(sorted(S)):
                A[i] = (Uv, abs(Yv), int(Yv < 0))
            return A
        below = {f'{h}_{r}_{g}_{m}': rows(S) for (h, r, g, m), S in D['C'].items() if m < MC}
        np.savez(ctxdir / f'below_{MC}.npz', **below)
        for h in range(P):
            for r in range(P):
                for g in range(P):
                    np.save(ctxdir / f'{h}_{r}_{g}_{MC}.npy', rows(D['C'].get((h, r, g, MC), set())))
        extras = {p: {'hx': np.zeros(big.NCLS, np.int64), 'hx_ex': np.zeros(big.NCLS, np.int64),
                      'xlo0': np.zeros(0, np.float32), 'xlo0_ex': np.zeros(0, np.float32),
                      'u_exact': np.array(sorted(D['U'][p]), np.uint64)} for p in pieces}
        saved_extras, saved_argv = ct.piece_extras, sys.argv
        ct.piece_extras = lambda pattern, ps: {p: extras[p] for p in ps}
        sys.argv = ['ctx_tables_big', str(keydir), ''.join(map(str, PATTERN)), str(ML), str(MC),
                    str(ctxdir / f'below_{MC}.npz'), str(ctxdir), 'none', str(out)]
        try:
            import contextlib
            import io
            with contextlib.redirect_stdout(io.StringIO()):
                ctb.main()
        finally:
            ct.piece_extras, sys.argv = saved_extras, saved_argv
        with open(out / 'tables.pkl', 'rb') as f:
            return pickle.load(f)


def same_tables(A, B):
    """Names of the tables that differ between A and B, matching context sets by key (a set that is empty in
    one, and absent from the other, counts as equal)."""
    bad = []
    for k in ('P', 'ML', 'MC', 'pieces', 'cnt', 'W'):
        if A[k] != B[k]:
            bad.append(k)
    for c in ('x', 'u', 'y', 'za', 'zb'):
        if not np.array_equal(A['I'][c], B['I'][c]):
            bad.append(f'I[{c}]')
    keys = sorted(set(A['cks']) | set(B['cks']), key=lambda c: (len(c), c))
    size = lambda T, c: T['C'].get(c, 0)
    if any(size(A, c) != size(B, c) for c in keys):
        bad.append('C')
    cc = lambda T, a, b: int(T['CC'][T['cidx'][a], T['cidx'][b]]) if a in T['cidx'] and b in T['cidx'] else 0
    if any(cc(A, a, b) != cc(B, a, b) for a in keys for b in keys):
        bad.append('CC')
    nz = lambda d: {k: v for k, v in d.items() if v}
    for k in ('CUY', 'BAD'):
        if nz(A[k]) != nz(B[k]):
            bad.append(k)

    def bp(T):
        out = {}
        for ia, ib, a, b in zip(*np.nonzero(T['BP'])):
            out[T['pieces'][ia], T['pieces'][ib], T['cks'][a], T['cks'][b]] = int(T['BP'][ia, ib, a, b])
        return out
    if bp(A) != bp(B):
        bad.append('BP')
    if not np.array_equal(A['BPu'], B['BPu']):
        bad.append('BPu')
    return bad


# ------------------------------------------------------------------ brute force: layouts grouped by chain

# Slot types at a node (the part after E): 'i' identity, 'c' context, 'b' combo (u piece then y piece), and
# before a nested y 'u' (identity or u piece) or '0' (U-only context). At a node where x | U the layout
# doesn't exist. The pair operator subtracts such pairs for two equal types, but not across these:
CROSS = {('c', 'b'), ('b', 'c'), ('u', '0'), ('0', 'u')}


def _cross(sa, sb):
    return all((a, b) in CROSS for a, b in zip(sa, sb))


def brute(D, N, verbose=False, max_chains=4_000_000, model=False):
    """Every layout of n <= N digits from every start phase, grouped by chain. Returns
    (single, pair, model_pair, nchains): single[k][h, e, n] = layouts of level k, start h, end e, n digits;
    pair[k][hA * P + hB, eA * P + eB, a, b] = ordered pairs of level-k layouts with the same chain, of a and
    b digits. With model=True, layouts with x | U at some node are kept as phantoms, tagged with their slot
    types at those nodes, and model_pair also counts the pairs of phantoms whose types are crossed (CROSS) at
    every such node: what the pair operator counts, by construction."""
    t0 = time.time()
    P, ML, MC = D['P'], D['ML'], D['MC']
    X, U, Ya, ZA, ZB = D['X'], D['U'], D['Ya'], D['ZA'], D['ZB']
    get = lambda S, ph, L: S.get((ph % P, L), ()) if 1 <= L <= ML else ()
    C = {k: sorted(v) for k, v in D['C'].items()}
    C0 = {k: sorted(Uv for Uv, Yv in v if Yv == 0) for k, v in C.items()}
    # combos (class 0): u piece (or none: u = 1) then y piece (or none: y = 0), L2 + L3 > MC
    combos = defaultdict(list)
    for g in range(P):
        for L2 in range(0, ML + 1):
            for L3 in range(0, ML + 1):
                if L2 + L3 <= MC:
                    continue
                us = sorted(get(U, g, L2)) if L2 else [1]
                ys = sorted(get(Ya, g + L2, L3)) if L3 else [0]
                for u in us:
                    for y in ys:
                        for sy in ((y, -y) if y else (0,)):
                            combos[g, L2 + L3].append((u, sy))
    ids = {}
    levels = []

    def cid(key, lev):
        i = ids.get(key)
        if i is None:
            i = ids[key] = len(levels)
            levels.append(lev)
        return i

    # Lay[h][n]: {level: {(chain id, phantom tags): number of layouts}}
    Lay = [[{} for _ in range(N + 1)] for _ in range(P)]

    def nested_ys(ph, t, maxlev):
        """(+- chain, tags, multiplicity) of the layouts of t digits from phase ph, level <= maxlev."""
        if t < 1:
            return []
        out = []
        for lev, d in Lay[ph % P][t].items():
            if lev <= maxlev:
                for (yid, sg), mu in d.items():
                    out.append(((1, yid), sg, mu))
                    out.append(((-1, yid), sg, mu))
        return out

    def slots(h, r, g, t, levE):
        """{U: [(Y key, tags of Y, slot type, multiplicity)]}: the parts after E (pre part included) that
        make t digits."""
        out = defaultdict(list)
        if r == 0 and t == 0:
            out[1].append((0, (), 'i', 1))  # identity
        if 1 <= t <= MC:
            for Uv, Yv in C.get((h, r, g, t), ()):  # contexts
                out[Uv].append((Yv, (), 'c', 1))
        if r == 0:
            for u, y in combos.get((g, t), ()):
                out[u].append((y, (), 'b', 1))
        if levE >= 1:  # nested y: identity or u piece (class 0), or a U-only context (any class)
            if r == 0:
                for L2 in range(0, ML + 1):
                    ys = nested_ys(g + L2, t - L2, levE)
                    if ys:
                        for u in (sorted(get(U, g, L2)) if L2 else [1]):
                            out[u].extend((Yk, sg, 'u', mu) for Yk, sg, mu in ys)
            for m in range(1, MC + 1):
                us = C0.get((h, r, g, m), ())
                if us:
                    ys = nested_ys(g + m - r, t - m, levE)
                    if ys:
                        for Uv in us:
                            out[Uv].extend((Yk, sg, '0', mu) for Yk, sg, mu in ys)
        return out

    for n in range(1, N + 1):
        for h in range(P):
            acc = defaultdict(int)
            # level 1, slot-free: x^z
            for L1 in range(1, min(ML, n - 1) + 1):
                for x in get(X, h, L1):
                    for z in get(ZA, h + L1, n - L1):
                        acc[cid((x, z, 1, 0), 1), ()] += 1
            # slotted: [pre] x^E [post]
            for r in range(P):
                for L1 in range(1, ML + 1):
                    xs = sorted(get(X, h + r, L1))
                    if not xs:
                        continue
                    h2 = (h + r + L1) % P
                    for lenE in range(1, n - L1 + 1):
                        t = n - L1 - lenE
                        g = (h2 + lenE) % P
                        groups = defaultdict(list)  # level of E -> [(E key, tags, multiplicity)]
                        for z in get(ZB, h2, lenE):
                            groups[0].append((z, (), 1))  # level-1 slotted: E is a piece value
                        for lev, d in Lay[h2][lenE].items():
                            groups[lev].extend((-1 - eid, sg, mu) for (eid, sg), mu in d.items())
                        for levE, Es in groups.items():
                            sl = slots(h, r, g, t, levE)
                            if not sl:
                                continue
                            for x in xs:
                                for Uv, yl in sl.items():
                                    bad = Uv % x == 0  # x | U: no such layout (a phantom in the model)
                                    if bad and not model:
                                        continue
                                    for Ek, sE, mu in Es:
                                        for Yk, sY, typ, my in yl:
                                            sg = sE + sY + (typ,) if bad else sE + sY
                                            acc[cid((x, Ek, Uv, Yk), levE + 1), sg] += mu * my
            byl = defaultdict(dict)
            for key, mu in acc.items():
                byl[levels[key[0]]][key] = mu
            Lay[h][n] = dict(byl)
        if verbose:
            print(f'    n = {n}: {len(levels):,} chains [{time.time() - t0:.0f}s]', flush=True)
        if len(levels) > max_chains:
            raise MemoryError(f'more than {max_chains:,} chains at n = {n}: use smaller sets or a smaller N')
    # counts
    K = max(levels) if levels else 1
    S = P * P
    single = {k: np.zeros((P, P, N + 1), np.int64) for k in range(1, K + 1)}
    pair = {k: np.zeros((S, S, N + 1, N + 1), np.int64) for k in range(1, K + 1)}
    mpair = {k: np.zeros((S, S, N + 1, N + 1), np.int64) for k in range(1, K + 1)} if model else None
    occ = defaultdict(list)
    for h in range(P):
        for n in range(1, N + 1):
            for lev, d in Lay[h][n].items():
                for (c, sg), mu in d.items():
                    if not sg:
                        single[lev][h, (h + n) % P, n] += mu
                    occ[c].append((h, n, sg, mu))
    nreal = 0
    for c, oc in occ.items():
        k = levels[c]
        nreal += not oc[0][2]
        for (ha, na, sa, ma) in oc:
            for (hb, nb, sb, mb) in oc:
                idx = (ha * P + hb, ((ha + na) % P) * P + (hb + nb) % P, na, nb)
                if not sa:  # then sb is empty too: the x | U nodes are a property of the chain
                    pair[k][idx] += ma * mb
                    if model:
                        mpair[k][idx] += ma * mb
                elif _cross(sa, sb):
                    mpair[k][idx] += ma * mb
    return single, pair, mpair, nreal


# ------------------------------------------------------------------ the operators, with z and s as series

class Series:
    """Truncated power series in k variables (every exponent <= Series.D), exact coefficients: enough arithmetic
    for ctx_ops and ctx_exact to run with z = Series.var(0, 1), or with s = (Series.var(0, 2), Series.var(1, 2))
    (ctx_ops.pair_weight then weighs a pair of lengths a, b by sA^a sB^b)."""
    D = 20
    __slots__ = ('c',)

    def __init__(self, c):
        self.c = {e: v for e, v in c.items() if v and max(e) <= Series.D}

    @staticmethod
    def var(i, k):
        return Series({tuple(int(t == i) for t in range(k)): 1})

    def _co(self, o):
        if isinstance(o, Series):
            return o.c
        k = len(next(iter(self.c))) if self.c else 1
        return {(0,) * k: o} if o else {}

    def __add__(self, o):
        c = dict(self.c)
        for e, v in self._co(o).items():
            c[e] = c.get(e, 0) + v
        return Series(c)

    __radd__ = __add__

    def __neg__(self):
        return Series({e: -v for e, v in self.c.items()})

    def __sub__(self, o):
        return self + (-Series(self._co(o)))

    def __rsub__(self, o):
        return Series(self._co(o)) - self

    def __mul__(self, o):
        if not isinstance(o, Series):
            return Series({e: v * o for e, v in self.c.items()})
        c = {}
        for e1, v1 in self.c.items():
            for e2, v2 in o.c.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                c[e] = c.get(e, 0) + v1 * v2
        return Series(c)

    __rmul__ = __mul__

    def __truediv__(self, o):
        assert not isinstance(o, Series)
        return Series({e: Fraction(v) / o for e, v in self.c.items()})

    def __pow__(self, n):
        (e, v), = self.c.items()
        assert v == 1
        return Series({tuple(n * t for t in e): 1})

    def __bool__(self):
        return bool(self.c)

    def __ge__(self, o):
        assert o == 0
        return all(v >= 0 for v in self.c.values())

    def __repr__(self):
        return f'Series({self.c})'


def _arr(M, D, k):
    """Matrix of Series / numbers -> int64 array [i, j, exponents...]; every coefficient must be an integer."""
    a = np.zeros((len(M), len(M[0])) + (D + 1,) * k, np.int64)
    for i, row in enumerate(M):
        for j, v in enumerate(row):
            co = v.c if isinstance(v, Series) else ({(0,) * k: v} if v else {})
            for e, q in co.items():
                q = Fraction(q)
                assert q.denominator == 1, ('non-integer weight', i, j, e, q)
                a[(i, j) + e] = int(q)
    return a


def _pmm(A, B, k):
    """Product of matrices of truncated series in k variables: A[i, m, e] B[m, j, e'] -> [i, j, e + e'];
    A may also be a row A[m, e]."""
    D = A.shape[-1] - 1
    out = np.zeros(A.shape[:-k - 1] + B.shape[1:], np.int64)
    if not A.any() or not B.any():
        return out
    if float(np.abs(A).max()) * float(np.abs(B).max()) * B.shape[0] * (D + 1) ** k > 2.0 ** 62:
        raise OverflowError('series coefficients near the int64 limit')
    row = A.ndim == 1 + k
    spec = 'm,mj...->j...' if row else 'im,mj...->ij...'
    lead = (slice(None),) * (1 if row else 2)
    for e in zip(*np.nonzero(np.any(A != 0, axis=tuple(range(A.ndim - k))))):
        e = tuple(int(t) for t in e)
        b = B[(slice(None), slice(None)) + tuple(slice(0, D + 1 - t) for t in e)]
        out[lead + tuple(slice(t, None) for t in e)] += np.einsum(spec, A[(Ellipsis,) + e], b)
    return out


def op_single(T, N):
    """Layout series of the operator, per level: {k: [h, e, n]} for n <= N."""
    Series.D = N
    P = T['P']
    M, Nm, G1, N0 = ctx_ops.single_parts(T, Series.var(0, 1))
    M = {k: _arr(v, N, 1) for k, v in M.items()}
    Nm = {k: _arr(v, N, 1) for k, v in Nm.items()}
    N0 = {k: _arr(v, N, 1) for k, v in N0.items()}
    G = {1: _arr(G1, N, 1)}
    Ssum = np.zeros_like(G[1])
    k = 1
    while G[k].any():  # as ctx_exact.verify_single: E of level k, nested y of level <= k
        Ssum = Ssum + G[k]
        Gh = np.zeros_like(G[1])
        for (h, r, L1), m_ in M.items():
            h2 = (h + r + L1) % P
            R = m_.copy()
            for X_ in ([Nm[h, L1]] if r == 0 and (h, L1) in Nm else []) + ([N0[h, r, L1]] if (h, r, L1) in N0 else []):
                R += _pmm(X_, 2 * Ssum, 1)
            Gh[h] += _pmm(G[k][h2], R, 1)
        k += 1
        G[k] = Gh
    del G[k]
    return G


def op_pair_terms(T, N):
    """ctx_exact.pair_bound's terms (Rw, NB per (start pair, E-start pair), every x | U correction applied)
    and ctx_ops.pair_parts' level 1, with s = (sA, sB) two series variables truncated at degree N each."""
    Series.D = N
    got = {}
    orig = ctx_exact._levels_then_tail

    def capture(terms, G1, S, verbose, t0, inflate, H=None):
        got['terms'], got['G1'] = terms, G1
        return True, None
    ctx_exact._levels_then_tail = capture
    try:
        ctx_exact.pair_bound(T, (Series.var(0, 2), Series.var(1, 2)), verbose=False)
    finally:
        ctx_exact._levels_then_tail = orig
    terms = [(hs, h2, _arr(Rw, N, 2), None if NB is None else _arr(NB, N, 2)) for hs, h2, Rw, NB in got['terms']]
    return terms, _arr(got['G1'], N, 2)


def op_pair(T, N):
    """Pair series of the operator, per level: {k: [hA*P+hB, eA*P+eB, a, b]} for a, b <= N."""
    terms, G1 = op_pair_terms(T, N)
    G = {1: G1}
    Ysum = G1.copy()
    k = 1
    while G[k].any():  # as ctx_exact._apply: E of level k, nested y of level <= k
        new = np.zeros_like(G1)
        for hs, h2, Rw, NB in terms:
            R = Rw if NB is None else Rw + _pmm(NB, 2 * Ysum, 2)
            new[hs] += _pmm(G[k][h2], R, 2)
        k += 1
        G[k] = new
        Ysum = Ysum + new
    del G[k]
    return G


# ------------------------------------------------------------------ comparison

def compare(D, N, verbose=True, T=None, model=True, max_chains=4_000_000):
    """Brute force vs operators on the sets D, layouts of up to N digits: layouts per (level, start, end, n),
    pairs per (level, start pair, end pair, a, b). Returns a summary dict."""
    t0 = time.time()
    T = tables(D) if T is None else T
    single_bf, pair_bf, mpair_bf, nchains = brute(D, N, verbose=verbose, model=model, max_chains=max_chains)
    t1 = time.time()
    single_op = op_single(T, N)
    pair_op = op_pair(T, N)
    K = max(set(single_bf) | set(single_op) | set(pair_op))
    P = D['P']
    S = P * P
    res = dict(N=N, chains=nchains, levels=K, single_mismatch=[], pair_under=[], layouts=0, layouts_n=[0] * (N + 1),
               pairs_bf=0, pairs_op=0, same_bf=[0] * (N + 1), same_op=[0] * (N + 1), over_entries=0,
               exact_entries=0, over_by_level={}, model=model, model_mismatch=[], pairs_model=0)
    zs = lambda d, k, shp: d.get(k, np.zeros(shp, np.int64))
    for k in range(1, K + 1):
        a = zs(single_bf, k, (P, P, N + 1))
        b = zs(single_op, k, (P, P, N + 1))
        res['layouts'] += int(a.sum())
        for n in range(N + 1):
            res['layouts_n'][n] += int(a[..., n].sum())
        for idx in zip(*np.nonzero(a != b)):
            res['single_mismatch'].append((k,) + tuple(int(i) for i in idx) + (int(a[idx]), int(b[idx])))
        pa = zs(pair_bf, k, (S, S, N + 1, N + 1))
        pb = zs(pair_op, k, (S, S, N + 1, N + 1))
        res['pairs_bf'] += int(pa.sum())
        res['pairs_op'] += int(pb.sum())
        for n in range(N + 1):
            res['same_bf'][n] += int(pa[:, :, n, n].sum())
            res['same_op'][n] += int(pb[:, :, n, n].sum())
        for idx in zip(*np.nonzero(pb < pa)):
            res['pair_under'].append((k,) + tuple(int(i) for i in idx) + (int(pa[idx]), int(pb[idx])))
        over = pb > pa
        res['over_entries'] += int(over.sum())
        res['exact_entries'] += int(((pb == pa) & (pa > 0)).sum())
        if over.any():
            res['over_by_level'][k] = (int(pa.sum()), int(pb.sum()))
        if model:
            pm = zs(mpair_bf, k, (S, S, N + 1, N + 1))
            res['pairs_model'] += int(pm.sum())
            for idx in zip(*np.nonzero(pm != pb)):
                res['model_mismatch'].append((k,) + tuple(int(i) for i in idx) + (int(pm[idx]), int(pb[idx])))
    res['seconds_brute'] = round(t1 - t0, 1)
    res['seconds'] = round(time.time() - t0, 1)
    if verbose:
        print(report(res), flush=True)
    return res


def ok(res):
    """The operator passes: layouts exact, pairs never below, and (if modelled) the excess fully explained."""
    return not res['single_mismatch'] and not res['pair_under'] and not res['model_mismatch']


def report(res):
    N = res['N']
    lines = [f"  layouts up to {N} digits: {res['layouts']:,} layouts with {res['chains']:,} distinct values, "
             f"levels up to {res['levels']} ({res['seconds_brute']} s brute force, {res['seconds']} s in all)",
             '  layouts: ' + ('operator equal on every entry' if not res['single_mismatch'] else
                              f"DIFFERENT on {len(res['single_mismatch'])} entries: {res['single_mismatch'][:3]}") +
             f" ({res['layouts_n'][N]:,} at n = {N})",
             f"  pairs (both lengths <= {N}): brute force {res['pairs_bf']:,}, operator {res['pairs_op']:,} "
             f"(x{res['pairs_op'] / max(res['pairs_bf'], 1):.5f}); equal on {res['exact_entries']:,} entries, "
             f"operator above on {res['over_entries']:,}, below on {len(res['pair_under'])}",
             f"  same-length pairs at n = {N}: brute force {res['same_bf'][N]:,}, operator {res['same_op'][N]:,}"]
    if res['over_by_level']:
        lines.append('  levels where the operator is above (brute force / operator): ' +
                     ', '.join(f'{k}: {a:,} / {b:,}' for k, (a, b) in sorted(res['over_by_level'].items())))
    if res['model']:
        lines.append(f"  pairs as the operator counts them (plus phantom pairs crossed at every x | U node): "
                     f"{res['pairs_model']:,}, " + ('operator equal on every entry' if not res['model_mismatch']
                                                    else f"DIFFERENT on {len(res['model_mismatch'])} entries: "
                                                    f"{res['model_mismatch'][:3]}"))
    if res['pair_under']:
        lines.append(f"  UNDERCOUNT (level, start pair, end pair, a, b, brute force, operator): {res['pair_under'][:5]}")
    lines.append('  PASS' if ok(res) else '  FAIL')
    return '\n'.join(lines)


STANDARD = [
    ('pattern 357, pieces <= 5 digits, contexts <= 4 (values >= 20 kept at 1/1000, contexts at 1/100)',
     lambda: real_sets(5, 4, rate=0.001, ctx_rate=0.01), 12),
    ('pattern 357, pieces <= 4 digits, contexts <= 3 (values >= 8 kept at 1/100, contexts at 1/50)',
     lambda: real_sets(4, 3, rate=0.01, ctx_rate=0.02, small=8), 13),
    ('random tables (seed 1), pieces <= 3 digits, contexts <= 2', lambda: random_sets(1), 10),
    ('random tables (seed 2), pieces <= 4 digits, contexts <= 3',
     lambda: random_sets(2, ML=4, MC=3, px=0.1, pu=0.1, py=0.1, pc=0.015), 13),
]


def run(name, make, N, model=True, big=True, max_chains=4_000_000):
    """One comparison with its table checks; returns True when everything agrees."""
    print(name, flush=True)
    D = make()
    print(f'  sets per (phase, length) and contexts per m: {sizes(D)}', flush=True)
    T = tables(D)
    hb = helper_tables(D, T)
    print(f"  ctx_tables' compiled helpers on the same sets: {'same tables' if not hb else 'DIFFERENT: ' + ', '.join(hb)}",
          flush=True)
    if big:
        hb += same_tables(T, big_tables(D))
        print(f"  ctx_tables_big (the proof's table builder) on the same sets: "
              f"{'same tables' if not hb else 'DIFFERENT: ' + ', '.join(hb)}", flush=True)
    while True:
        try:
            res = compare(D, N, verbose=False, T=T, model=model, max_chains=max_chains)
            break
        except MemoryError as e:  # too many chains: the largest N that fits
            print(f'  {e}; trying N = {N - 1}', flush=True)
            N -= 1
    print(report(res), flush=True)
    return ok(res) and not hb


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--real', nargs=3, type=int, metavar=('ML', 'MC', 'N'), help='pattern 357 tables')
    ap.add_argument('--rate', type=float, default=0.001, help='share of piece values >= --small kept (--real)')
    ap.add_argument('--ctx-rate', type=float, default=0.01, help='share of contexts kept (--real)')
    ap.add_argument('--small', type=int, default=20, help='piece values below this are always kept (--real)')
    ap.add_argument('--random', nargs=4, type=int, metavar=('SEED', 'ML', 'MC', 'N'), help='random tables')
    ap.add_argument('--seeds', type=str, help='random tables for seeds A-B (pieces <= 3, contexts <= 2, N = 9)')
    ap.add_argument('--max-chains', type=int, default=4_000_000, help='stop past this many chains (~0.5 GB per million)')
    ap.add_argument('--no-model', action='store_true', help='skip the phantom count that explains the excess')
    ap.add_argument('--no-big', action='store_true', help="skip ctx_tables_big's tables")
    a = ap.parse_args()
    if sys.stdout.encoding.lower() != 'utf-8':
        sys.stdout.reconfigure(encoding='utf-8')
    runs = []
    if a.real:
        runs.append((f'pattern 357, pieces <= {a.real[0]} digits, contexts <= {a.real[1]}',
                     lambda: real_sets(a.real[0], a.real[1], rate=a.rate, ctx_rate=a.ctx_rate, small=a.small), a.real[2]))
    if a.random:
        runs.append((f'random tables (seed {a.random[0]}), pieces <= {a.random[1]} digits, contexts <= {a.random[2]}',
                     lambda: random_sets(a.random[0], ML=a.random[1], MC=a.random[2]), a.random[3]))
    if a.seeds:
        lo, hi = (int(t) for t in a.seeds.split('-'))
        runs += [(f'random tables (seed {sd})', (lambda sd=sd: random_sets(sd)), 9) for sd in range(lo, hi + 1)]
    runs = runs or STANDARD
    good = [run(name, make, N, model=not a.no_model, big=not a.no_big, max_chains=a.max_chains)
            for name, make, N in runs]
    print(f'all {len(good)} runs pass' if all(good) else f'{good.count(False)} of {len(good)} runs FAILED', flush=True)
    return 0 if all(good) else 1


if __name__ == '__main__':
    sys.exit(main())
