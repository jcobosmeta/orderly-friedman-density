"""Operators for ctxcert: layouts (single) and colliding pairs (pair), in floats or exact Fractions."""
import sys
from .tables_io import load_tables
from fractions import Fraction
import numpy as np
OPTS = {"combos": True, "nested": True, "ctx": True, "minL_shift": 0, "u0": True}


def single_parts(T, z, classes=None, nested=True):
    """Per level start h: list of (h2, M) with M[g, e] the weight of a level whose E runs h2 -> g and
    which ends at e (x factor included); N[(h, h2)] the r = 0 'identity or u piece' factor before a nested y.
    Also level-1 matrix G1."""
    P, ML, MC = T['P'], T['ML'], T['MC']
    cnt, W, C, BAD = T['cnt'], T['W'], T['C'], T['BAD']
    X, Y, ZA, ZB = cnt['x'], cnt['y'], cnt['zbig'], cnt['zslot']
    classes = range(P) if classes is None else classes
    one = 1.0 if isinstance(z, float) else Fraction(1)
    zero = 0 * one
    Lz = range(1, ML + 1)
    # M[(h, r, L1)] : P x P
    M = {}
    for h in range(P):
        for r in classes:
            for L1 in Lz:
                px = ((h + r) % P, L1)
                nx = X.get(px, 0)
                if not nx or (r and L1 < OPTS['minL_shift']):
                    continue
                m_ = [[zero] * P for _ in range(P)]
                zx = z ** L1
                if r == 0:
                    for g in range(P):
                        m_[g][g] += nx * zx
                for g in range(P):
                    for mm in range(1, MC + 1):
                        c = (h, r, g, mm)
                        n = C.get(c, 0)
                        if n:
                            w = nx * n - BAD.get((px, c), 0)
                            m_[g][(g + mm - r) % P] += w * zx * z ** mm
                    if r == 0 and OPTS['combos']:
                        for L2 in range(0, ML + 1):
                            for L3 in range(0, ML + 1):
                                if L2 + L3 <= MC:
                                    continue
                                if L2:
                                    wu = W.get((px, (g, L2)), 0)
                                else:
                                    wu = nx
                                wy = Y.get(((g + L2) % P, L3), 0) if L3 else 1
                                if wu and wy:
                                    m_[g][(g + L2 + L3) % P] += wu * wy * zx * z ** (L2 + L3)
                M[h, r, L1] = m_
    N0 = {}
    if nested and OPTS['u0']:
        for h in range(P):
            for r in classes:
                for L1 in Lz:
                    px = ((h + r) % P, L1)
                    nx = X.get(px, 0)
                    if not nx or (r and L1 < OPTS['minL_shift']):
                        continue
                    n_ = [[zero] * P for _ in range(P)]
                    any_ = False
                    for g in range(P):
                        for mm in range(1, MC + 1):
                            c = (h, r, g, mm, 0)
                            n = C.get(c, 0)
                            if n:
                                n_[g][(g + mm - r) % P] += (nx * n - BAD.get((px, c), 0)) * z ** (L1 + mm)
                                any_ = True
                    if any_:
                        N0[h, r, L1] = n_
    N = {}
    if nested:
        for h in range(P):
            for L1 in Lz:
                px = (h, L1)
                nx = X.get(px, 0)
                if not nx:
                    continue
                n_ = [[zero] * P for _ in range(P)]
                for g in range(P):
                    n_[g][g] += nx * z ** L1
                    for L2 in Lz:
                        w = W.get((px, (g, L2)), 0)
                        if w:
                            n_[g][(g + L2) % P] += w * z ** (L1 + L2)
                N[h, L1] = n_
    # level 1
    G1 = [[zero] * P for _ in range(P)]
    for h in range(P):
        for L1 in Lz:
            nx = X.get((h, L1), 0)
            for L in Lz:
                za = ZA.get(((h + L1) % P, L), 0)
                if nx and za:
                    G1[h][(h + L1 + L) % P] += nx * za * z ** (L1 + L)
        for (hh, r, L1), m_ in M.items():
            if hh != h:
                continue
            for L in Lz:
                zb = ZB.get(((h + r + L1) % P, L), 0)
                if zb:
                    g = (h + r + L1 + L) % P
                    for e in range(P):
                        G1[h][e] += zb * z ** L * m_[g][e]
    return M, N, G1, N0


def pair_weight(s):
    """Weight of a pair of parts of lengths a (layout A) and b (layout B): s^(a + b). The brute-force check
    (ctx_bruteforce) passes s = (sA, sB) to weigh sA^a sB^b instead, so pairs of different lengths stay apart."""
    if isinstance(s, tuple):
        sA, sB = s
        return lambda a, b: sA ** a * sB ** b
    return lambda a, b: s ** (a + b)


def pair_parts(T, s, classes=None, nested=True):
    """Same for pairs of layouts with equal values; s = z^(1/2): a pair of lengths (a, b) weighs s^(a + b).
    States are pairs of phases (a, b) -> a * P + b."""
    P, ML, MC = T['P'], T['ML'], T['MC']
    pw = pair_weight(s)
    I, CC, CUY = T['I'], T['CC'], T['CUY']
    pidx, cidx, cks = T['pidx'], T['cidx'], T['cks']
    classes = list(range(P)) if classes is None else list(classes)
    S = P * P
    one = 1.0 if isinstance(s, float) else Fraction(1)
    zero = 0 * one
    st = lambda a, b: (a % P) * P + (b % P)
    pieces = T['pieces']
    def ii(cls, pa, pb):
        if pa not in pidx or pb not in pidx:
            return 0
        return int(I[cls][pidx[pa], pidx[pb]])
    # context x context weights, per (hA, rA, hB, rB): S x S matrix (gA,gB) -> (eA,eB)
    Rctx = {}
    for hA in range(P):
        for hB in range(P):
            for rA in classes:
                for rB in classes:
                    R = [[zero] * S for _ in range(S)]
                    if rA == 0 and rB == 0:
                        for t in range(S):
                            R[t][t] += one
                    for gA in range(P):
                        for gB in range(P):
                            for mA in range(1, MC + 1):
                                a = cidx.get((hA, rA, gA, mA))
                                if a is None:
                                    continue
                                for mB in range(1, MC + 1):
                                    b = cidx.get((hB, rB, gB, mB))
                                    if b is None:
                                        continue
                                    w = int(CC[a, b])
                                    if w:
                                        R[st(gA, gB)][st(gA + mA - rA, gB + mB - rB)] += w * pw(mA, mB)
                    Rctx[hA, rA, hB, rB] = R
    # combos (class 0 only): list of (gA, eA, length, kind, pu, py)
    combos = []
    for g in (range(P) if OPTS['combos'] else []):
        for L2 in range(0, ML + 1):
            for L3 in range(0, ML + 1):
                if L2 + L3 <= MC:
                    continue
                pu = (g, L2) if L2 else None
                py = ((g + L2) % P, L3) if L3 else None
                combos.append((g, (g + L2 + L3) % P, L2 + L3, pu, py))
    def combo_pair(ca, cb):
        _, _, _, pua, pya = ca
        _, _, _, pub, pyb = cb
        if (pua is None) != (pub is None) or (pya is None) != (pyb is None):
            return 0
        w = 1
        if pua is not None:
            w *= ii('u', pua, pub)
        if pya is not None:
            w *= 2 * ii('y', pya, pyb)
        return w
    for hA in range(P):
        for hB in range(P):
            if 0 in classes:
                # combo x combo
                R = Rctx[hA, 0, hB, 0]
                for ca in combos:
                    for cb in combos:
                        w = combo_pair(ca, cb)
                        if w:
                            R[st(ca[0], cb[0])][st(ca[1], cb[1])] += w * pw(ca[2], cb[2])
                # context(A, any class) x combo(B)  and symmetric
                for rA in classes:
                    RA = Rctx[hA, rA, hB, 0]
                    RB = Rctx[hB, 0, hA, rA] if (hB, 0, hA, rA) != (hA, rA, hB, 0) else None
                    for gA in range(P):
                        for mA in range(1, MC + 1):
                            c = (hA, rA, gA, mA)
                            if c not in cidx:
                                continue
                            for cb in combos:
                                w = CUY.get((c, cb[3], cb[4]), 0)
                                if w:
                                    RA[st(gA, cb[0])][st(gA + mA - rA, cb[1])] += w * pw(mA, cb[2])
    # the symmetric halves: context(B) x combo(A) -- add by transposing roles
    for hA in range(P):
        for hB in range(P):
            if 0 in classes:
                for rB in classes:
                    R = Rctx[hA, 0, hB, rB]
                    for gB in range(P):
                        for mB in range(1, MC + 1):
                            c = (hB, rB, gB, mB)
                            if c not in cidx:
                                continue
                            for ca in combos:
                                w = CUY.get((c, ca[3], ca[4]), 0)
                                if w:
                                    R[st(ca[0], gB)][st(ca[1], gB + mB - rB)] += w * pw(ca[2], mB)
    # x pairs and per-level terms: list of (hsA, hsB pair state, rA, rB, h2 state, weight)
    xterms = []
    for hA in range(P):
        for hB in range(P):
            for rA in classes:
                for rB in classes:
                    for LA in range(1, ML + 1):
                        for LB in range(1, ML + 1):
                            if (rA and LA < OPTS['minL_shift']) or (rB and LB < OPTS['minL_shift']):
                                continue
                            pa_, pb_ = ((hA + rA) % P, LA), ((hB + rB) % P, LB)
                            w = ii('x', pa_, pb_)
                            if w:
                                xterms.append((st(hA, hB), rA, rB, st(hA + rA + LA, hB + rB + LB), w * pw(LA, LB),
                                               hA, hB, pa_, pb_, pw(LA, LB), w))
    # nested: identity or u piece, both
    Nn = [[zero] * S for _ in range(S)]
    if nested:
        for t in range(S):
            Nn[t][t] += one
        for pa in pieces:
            for pb in pieces:
                w = ii('u', pa, pb)
                if w:
                    Nn[st(*pa[:1], *pb[:1])][st(pa[0] + pa[1], pb[0] + pb[1])] += w * pw(pa[1], pb[1])
    # nested factor per class pair: U-only contexts (and for class 0 also identity / u pieces), both sides
    N0pair = {}
    for hA in range(P):
        for hB in range(P):
            for rA in classes:
                for rB in classes:
                    R = [row[:] for row in Nn] if (rA == 0 and rB == 0) else [[zero] * S for _ in range(S)]
                    if nested and OPTS['u0']:
                        for gA in range(P):
                            for gB in range(P):
                                for mA in range(1, MC + 1):
                                    a = cidx.get((hA, rA, gA, mA, 0))
                                    for mB in range(1, MC + 1):
                                        b = cidx.get((hB, rB, gB, mB, 0))
                                        if a is not None and b is not None:
                                            w = int(CC[a, b])
                                            if w:
                                                R[st(gA, gB)][st(gA + mA - rA, gB + mB - rB)] += w * pw(mA, mB)
                                    if a is not None and rB == 0:  # U-only context (A) vs u piece (B)
                                        for Lu in range(1, ML + 1):
                                            w = CUY.get(((hA, rA, gA, mA, 0), (gB, Lu), None), 0)
                                            if w:
                                                R[st(gA, gB)][st(gA + mA - rA, gB + Lu)] += w * pw(mA, Lu)
                                    b = cidx.get((hB, rB, gB, mA, 0))
                                    if b is not None and rA == 0:  # u piece (A) vs U-only context (B)
                                        for Lu in range(1, ML + 1):
                                            w = CUY.get(((hB, rB, gB, mA, 0), (gA, Lu), None), 0)
                                            if w:
                                                R[st(gA, gB)][st(gA + Lu, gB + mA - rB)] += w * pw(Lu, mA)
                    N0pair[hA, rA, hB, rB] = R
    # level 1
    G1 = [[zero] * S for _ in range(S)]
    for (hs, rA, rB, h2, w, hA, hB, *_) in xterms:
        _ = _
        if rA == 0 and rB == 0:
            for pa in pieces:
                if pa[0] != h2 // P:
                    continue
                for pb in pieces:
                    if pb[0] != h2 % P:
                        continue
                    za = ii('za', pa, pb)
                    if za:
                        G1[hs][st(pa[0] + pa[1], pb[0] + pb[1])] += w * za * pw(pa[1], pb[1])
        R = Rctx[hA, rA, hB, rB]
        bpm = bp_matrix(T, s, hA, rA, hB, rB, _[0], _[1]) if 'BP' in T else None
        if bpm is not None:
            R = [[R[a][b] - bpm[a][b] / _[3] for b in range(S)] for a in range(S)]
        if rA == 0 and rB == 0:
            cc, _cn = bpu_matrices(T, s, _[0], _[1])
            if cc is not None:
                R = [[R[a][b] - cc[a][b] / _[3] for b in range(S)] for a in range(S)]
        for pa in pieces:
            if pa[0] != h2 // P:
                continue
            for pb in pieces:
                if pb[0] != h2 % P:
                    continue
                zb = ii('zb', pa, pb)
                if zb:
                    g = st(pa[0] + pa[1], pb[0] + pb[1])
                    for e in range(S):
                        if R[g][e]:
                            G1[hs][e] += w * zb * pw(pa[1], pb[1]) * R[g][e]
    return Rctx, xterms, Nn, G1, N0pair


def bp_matrix(T, s, hA, rA, hB, rB, pa, pb, tag=()):
    """Pairs (x, context) with x | U, x in both x pieces, context in both sets: S x S matrix, or None."""
    BP, pidx, cidx = T['BP'], T['pidx'], T['cidx']
    P, MC = T['P'], T['MC']
    S = P * P
    pw = pair_weight(s)
    if pa not in pidx or pb not in pidx:
        return None
    ia, ib = pidx[pa], pidx[pb]
    sub = BP[ia, ib]
    if not sub.any():
        return None
    one = 1.0 if isinstance(s, float) else Fraction(1)
    M = [[0 * one] * S for _ in range(S)]
    for gA in range(P):
        for gB in range(P):
            for mA in range(1, MC + 1):
                a = cidx.get((hA, rA, gA, mA) + tag)
                if a is None:
                    continue
                for mB in range(1, MC + 1):
                    b = cidx.get((hB, rB, gB, mB) + tag)
                    if b is None:
                        continue
                    v = int(sub[a, b])
                    if v:
                        M[(gA % P) * P + gB % P][((gA + mA - rA) % P) * P + (gB + mB - rB) % P] += v * pw(mA, mB)
    return M


def bpu_matrices(T, s, pa, pb):
    """x | u inside pairs (class 0, both x exact in pa and pb, u exact in both u pieces): the combo part
    (u-only, u then y; S x S) and the nested part (u piece before a nested y; S x S), or (None, None)."""
    if 'BPu' not in T:
        return None, None
    BPu, pidx, pieces = T['BPu'], T['pidx'], T['pieces']
    P, ML, MC = T['P'], T['ML'], T['MC']
    S = P * P
    pw = pair_weight(s)
    if pa not in pidx or pb not in pidx:
        return None, None
    sub = BPu[pidx[pa], pidx[pb]]
    if not sub.any():
        return None, None
    I = T['I']
    one = 1.0 if isinstance(s, float) else Fraction(1)
    Cc = [[0 * one] * S for _ in range(S)]
    Cn = [[0 * one] * S for _ in range(S)]
    for ua in pieces:
        for ub in pieces:
            v = int(sub[pidx[ua], pidx[ub]])
            if not v:
                continue
            gA, gB = ua[0], ub[0]
            a0 = (gA % P) * P + gB % P
            Cn[a0][((gA + ua[1]) % P) * P + (gB + ub[1]) % P] += v * pw(ua[1], ub[1])
            if OPTS['combos']:
                if ua[1] > MC and ub[1] > MC:  # u-only
                    Cc[a0][((gA + ua[1]) % P) * P + (gB + ub[1]) % P] += v * pw(ua[1], ub[1])
                for L3A in range(1, ML + 1):
                    if ua[1] + L3A <= MC:
                        continue
                    ya = ((gA + ua[1]) % P, L3A)
                    for L3B in range(1, ML + 1):
                        if ub[1] + L3B <= MC:
                            continue
                        yb = ((gB + ub[1]) % P, L3B)
                        if ya in pidx and yb in pidx:
                            yy = 2 * int(I['y'][pidx[ya], pidx[yb]])
                            if yy:
                                Cc[a0][((gA + ua[1] + L3A) % P) * P + (gB + ub[1] + L3B) % P] += \
                                    v * yy * pw(ua[1] + L3A, ub[1] + L3B)
    return Cc, Cn


def _np(M):
    return np.array([[float(v) for v in row] for row in M])


def radius_single(T, z, classes=None, max_height=200):
    P = T['P']
    M, N, G1, N0 = single_parts(T, z, classes)
    M = {k: _np(v) for k, v in M.items()}
    N = {k: _np(v) for k, v in N.items()}
    N0 = {k: _np(v) for k, v in N0.items()}
    G = [None, _np(G1)]
    Ssum = np.zeros((P, P))
    rho = 0
    for hgt in range(2, max_height + 1):
        Ssum = Ssum + G[hgt - 1]
        A = np.zeros((P, P, P, P))  # [h, e, h2, g]
        Gh = np.zeros((P, P))
        for (h, r, L1), m_ in M.items():
            h2 = (h + r + L1) % P
            R = m_ + (N[h, L1] @ (2 * Ssum) if r == 0 and (h, L1) in N and OPTS['nested'] else 0)
            if (h, r, L1) in N0:
                R = R + N0[h, r, L1] @ (2 * Ssum)
            A[h, :, h2, :] += R.T
            Gh[h] += G[hgt - 1][h2] @ R
        new = float(max(abs(np.linalg.eigvals(A.reshape(P * P, P * P)))))
        G.append(Gh)
        if new > 1 or (hgt > 6 and abs(new - rho) < 1e-10):
            return new
        rho = new
    return rho


def pair_terms(T, s, classes=None):
    """Aggregated pair terms: {(hs, h2): (Rw, NB)} in floats, with every x | U / x | u correction applied,
    so that one level is new[hs] += G[h2] @ (Rw + NB @ (2 * Ysum))."""
    P = T['P']
    S = P * P
    Rctx, xterms, Nn, G1, N0pair = pair_parts(T, s, classes)
    Rctx = {k: _np(v) for k, v in Rctx.items()}
    N0pair = {k: _np(v) for k, v in N0pair.items()}
    agg = {}
    BPU = {}
    for (hs, rA, rB, h2, w, hA, hB, pa, pb, sw, xx) in xterms:
        Rw = w * Rctx[hA, rA, hB, rB]
        NB = w * N0pair[hA, rA, hB, rB] if OPTS['nested'] else np.zeros((S, S))
        if 'BP' in T:
            bpm = bp_matrix(T, s, hA, rA, hB, rB, pa, pb)
            if bpm is not None:
                Rw = Rw - sw * _np(bpm)
            if OPTS['nested'] and OPTS['u0']:
                bpm0 = bp_matrix(T, s, hA, rA, hB, rB, pa, pb, (0,))
                if bpm0 is not None:
                    NB = NB - sw * _np(bpm0)
        if rA == 0 and rB == 0:
            if (pa, pb) not in BPU:
                cc, cn = bpu_matrices(T, s, pa, pb)
                BPU[pa, pb] = None if cc is None else (_np(cc), _np(cn))
            if BPU[pa, pb] is not None:
                cc, cn = BPU[pa, pb]
                Rw = Rw - sw * cc
                if OPTS['nested']:
                    NB = NB - sw * cn
        if (hs, h2) in agg:
            a, b = agg[hs, h2]
            agg[hs, h2] = (a + Rw, b + NB)
        else:
            agg[hs, h2] = (Rw, NB)
    return agg, _np(G1)


def radius_pair(T, s, classes=None, max_height=400):
    P = T['P']
    S = P * P
    agg, G1 = pair_terms(T, s, classes)
    G = [None, G1]
    Ssum = np.zeros((S, S))
    rho = 0
    for hgt in range(2, max_height + 1):
        Ssum = Ssum + G[hgt - 1]
        A = np.zeros((S, S, S, S))
        Gh = np.zeros((S, S))
        for (hs, h2), (Rw, NB) in agg.items():
            R = Rw + NB @ (2 * Ssum)
            A[hs, :, h2, :] += R.T
            Gh[hs] += G[hgt - 1][h2] @ R
        new = float(max(abs(np.linalg.eigvals(A.reshape(S * S, S * S)))))
        G.append(Gh)
        if new > 1 or (hgt > 6 and abs(new - rho) < 1e-10):
            return new
        rho = new
    return rho


def growth(f, T, lo=2.0, hi=40.0, it=30, **kw):
    for _ in range(it):
        mid = (lo + hi) / 2
        if f(T, 1 / mid, **kw) > 1:
            lo = mid
        else:
            hi = mid
    return lo


def summary(T, classes=None):
    mu = growth(radius_single, T, classes=classes)
    # pair: radius at s with pair lengths weighted s^(a+b); rho = 1/s^2
    lo, hi = 1.5, 7.0  # in terms of 1/s
    for _ in range(30):
        mid = (lo + hi) / 2
        if radius_pair(T, 1 / mid, classes=classes) > 1:
            lo = mid
        else:
            hi = mid
    rho = lo * lo
    return mu, rho, mu * mu / rho


if __name__ == '__main__':
    T = load_tables(sys.argv[1])
    for cls in ((0,), None):
        mu, rho, d = summary(T, cls)
        print(f'classes {cls or "all"}: layouts mu {mu:.3f}, pairs rho {rho:.3f}, distinct >= mu^2/rho = {d:.3f}', flush=True)
