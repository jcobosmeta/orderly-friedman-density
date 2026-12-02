"""Exact checks for ctxcert's tables.

Layouts: at z = 1/mu the nested layout counts grow without end (as orderly_base.nested_certificate:
exceeds_one on the level operator once its y-factor is large enough, with every G entry > 0), so
limsup |layouts_n|^(1/n) >= mu.

Pairs: with s = 1/t, the pair generating function (a pair of lengths a, b weighs s^(a+b)) is finite:
a matrix B with  G1 + L_B(B) <= B  entrywise (L_B: one more level, with the nested y-factor built from B)
bounds the sum over all levels (induction: the y-factor at each level is at most the one from B).
So colliding pairs of length-n layouts are at most C t^(2n), and distinct values >= layouts^2 / pairs
>= c (mu^2 / t^2)^n. The lemma holds in base b when mu / t > sqrt(b)."""
import sys
from .tables_io import load_tables
import time
from fractions import Fraction
import numpy as np

from . import ctx_ops as ctxop
from .orderly_base import exceeds_one, spectral_radius


def _floor(q, den=10**30):
    return Fraction(q.numerator * den // q.denominator, den)


def _ceil(q, den=10**30):
    return Fraction(-((-q.numerator * den) // q.denominator), den)


def verify_single(T, z, max_height=80, verbose=True):
    P = T['P']
    M, N, G1, N0 = ctxop.single_parts(T, z)
    zero = Fraction(0)
    G = [None, [[_floor(q) for q in row] for row in G1]]
    Ssum = [[zero] * P for _ in range(P)]
    for hgt in range(2, max_height + 1):
        for i in range(P):
            for j in range(P):
                Ssum[i][j] += G[hgt - 1][i][j]
        twoS = [[2 * v for v in row] for row in Ssum]
        A = [[zero] * (P * P) for _ in range(P * P)]
        Gh = [[zero] * P for _ in range(P)]
        for (h, r, L1), m_ in M.items():
            h2 = (h + r + L1) % P
            R = [row[:] for row in m_]
            for Nm in ([N[h, L1]] if r == 0 and (h, L1) in N else []) + ([N0[h, r, L1]] if (h, r, L1) in N0 else []):
                for g in range(P):
                    for e in range(P):
                        R[g][e] += sum(Nm[g][k] * twoS[k][e] for k in range(P))
            for g in range(P):
                for e in range(P):
                    if R[g][e]:
                        A[h * P + e][h2 * P + g] += R[g][e]
                        Gh[h][e] += G[hgt - 1][h2][g] * R[g][e]
        rho = spectral_radius(A)
        if verbose:
            print(f'    level {hgt}: radius {rho:.5f}', flush=True)
        if exceeds_one(A) and all(q > 0 for row in G[hgt - 1] for q in row):
            return True, hgt, rho
        G.append([[_floor(q) for q in row] for row in Gh])
        if hgt > 8 and rho < 0.999 and abs(rho - spectral_radius_prev) < 1e-9:
            return False, hgt, rho
        spectral_radius_prev = rho
    return False, max_height, rho


def _level_float(T, s, B):
    """G1 + L_B(B) in floats (pair operator), and the pieces to redo it exactly."""
    pass


def pair_bound(T, s, inflate=Fraction(1001, 1000), iters=4000, verbose=True):
    """Find B with G1 + L_B(B) <= B (exactly) at s (Fraction); returns (ok, B)."""
    P = T['P']
    S = P * P
    # exact building blocks
    t0 = time.time()
    Rctx, xterms, Nn, G1, N0pair = ctxop.pair_parts(T, s)
    if verbose:
        print(f'    pair parts built [{time.time()-t0:.0f}s]', flush=True)
    # per xterm: base matrix Rw0 = w*Rctx - sw*corr_ctx - sw*corr_combo (exact), and nested factor
    # NB_x = w*Nn - sw*cn (exact): R_B = Rw0 + NB_x @ (2 B)
    terms = []
    for (hs, rA, rB, h2, w, hA, hB, pa, pb, sw, xx) in xterms:
        R = Rctx[hA, rA, hB, rB]
        Rw = [[w * R[a][b] for b in range(S)] for a in range(S)]
        bpm = ctxop.bp_matrix(T, s, hA, rA, hB, rB, pa, pb)
        if bpm is not None:
            for a in range(S):
                for b in range(S):
                    Rw[a][b] -= sw * bpm[a][b]
        N0 = N0pair[hA, rA, hB, rB]
        NB = [[w * N0[a][b] for b in range(S)] for a in range(S)]
        bpm0 = ctxop.bp_matrix(T, s, hA, rA, hB, rB, pa, pb, (0,)) if ctxop.OPTS['u0'] else None
        if bpm0 is not None:
            for a in range(S):
                for b in range(S):
                    NB[a][b] -= sw * bpm0[a][b]
        if rA == 0 and rB == 0:
            cc, cn = ctxop.bpu_matrices(T, s, pa, pb)
            if cc is not None:
                for a in range(S):
                    for b in range(S):
                        Rw[a][b] -= sw * cc[a][b]
                        NB[a][b] -= sw * cn[a][b]
        if not any(v for row in NB for v in row):
            NB = None
        assert all(v >= 0 for row in Rw for v in row)
        assert NB is None or all(v >= 0 for row in NB for v in row)
        terms.append((hs, h2, Rw, NB))
    # aggregate terms with the same (start pair, E-start pair): a level is linear in (Rw, NB)
    agg = {}
    for hs, h2, Rw, NB in terms:
        if (hs, h2) not in agg:
            agg[hs, h2] = [[row[:] for row in Rw], None]
        else:
            A = agg[hs, h2][0]
            for a in range(S):
                for b in range(S):
                    A[a][b] += Rw[a][b]
        if NB is not None:
            if agg[hs, h2][1] is None:
                agg[hs, h2][1] = [row[:] for row in NB]
            else:
                A = agg[hs, h2][1]
                for a in range(S):
                    for b in range(S):
                        A[a][b] += NB[a][b]
    if verbose:
        print(f'    {len(terms)} terms, {len(agg)} after aggregation [{time.time()-t0:.0f}s]', flush=True)
    terms = [(hs, h2, Rw, NB) for (hs, h2), (Rw, NB) in agg.items()]
    return _levels_then_tail(terms, G1, S, verbose, t0, inflate)


def _apply(terms, S, Gprev, Ysum, exact):
    """One level: new[hs] = sum over terms of Gprev[h2] @ (Rw + NB @ (2 Ysum))."""
    if not exact:
        new = np.zeros((S, S))
        for hs, h2, Rw, NB in terms:
            R = Rw if NB is None else Rw + NB @ (2 * Ysum)
            new[hs] += Gprev[h2] @ R
        return new
    new = [[Fraction(0)] * S for _ in range(S)]
    twoY = [[2 * v for v in row] for row in Ysum]
    cacheNY = {}
    for hs, h2, Rw, NB in terms:
        row = Gprev[h2]
        if not any(row):
            continue
        if NB is None:
            R = Rw
        else:
            key = id(NB)
            if key not in cacheNY:
                cacheNY[key] = [[sum(NB[a][k] * twoY[k][b] for k in range(S) if NB[a][k] and twoY[k][b])
                                 for b in range(S)] for a in range(S)]
            NY = cacheNY[key]
            R = [[Rw[a][b] + NY[a][b] for b in range(S)] for a in range(S)]
        for e in range(S):
            acc = 0
            for g in range(S):
                if row[g] and R[g][e]:
                    acc += row[g] * R[g][e]
            new[hs][e] += acc
    return [[_ceil(v) for v in r] for r in new]


def _levels_then_tail(terms, G1, S, verbose, t0, inflate, H=None):
    tf = [(hs, h2, np.array(Rw, float), None if NB is None else np.array(NB, float)) for hs, h2, Rw, NB in terms]
    # floats first: how many levels until the level sums are tiny
    G = np.array(G1, float)
    Ysum = G.copy()
    Hf = None
    for h in range(2, 3000):
        G = _apply(tf, S, G, Ysum, False)
        Ysum = Ysum + G
        if G.max() < 1e-12 * Ysum.max():
            Hf = h
            break
        if not np.isfinite(G.max()) or G.max() > 1e40:
            return False, None
    if Hf is None:
        return False, None
    H = H or min(Hf, 400)
    if verbose:
        print(f'    floats: level sums settle by level {Hf}; exact levels up to {H} [{time.time()-t0:.0f}s]', flush=True)
    # exact levels 1..H (rounded up)
    Gq = [[_ceil(Fraction(v)) for v in row] for row in G1]
    Yq = [row[:] for row in Gq]
    for h in range(2, H + 1):
        Gq = _apply(terms, S, Gq, Yq, True)  # y from levels <= h - 1
        Yq = [[Yq[a][b] + Gq[a][b] for b in range(S)] for a in range(S)]
        if verbose and h % 20 == 0:
            print(f'      exact level {h} [{time.time()-t0:.0f}s]', flush=True)
    # tail: X >= L_{Yq + X}(Gq + X), found in floats and checked exactly
    GH = np.array([[float(v) for v in row] for row in Gq])
    YH = np.array([[float(v) for v in row] for row in Yq])
    X = np.zeros((S, S))
    for it in range(500):
        newX = _apply(tf, S, GH + X, YH + X, False)
        if np.allclose(newX, X, rtol=1e-12, atol=1e-300):
            X = newX
            break
        X = newX
    Xq = [[_ceil(Fraction(float(v)) * inflate) + Fraction(1, 10**25) for v in row] for row in X]
    YX = [[Yq[a][b] + Xq[a][b] for b in range(S)] for a in range(S)]
    GX = [[Gq[a][b] + Xq[a][b] for b in range(S)] for a in range(S)]
    lhs = _apply(terms, S, GX, YX, True)
    ok = all(lhs[a][b] <= Xq[a][b] for a in range(S) for b in range(S))
    if verbose:
        print(f'    tail check: {"OK" if ok else "FAILED"} (tail max {float(max(max(r) for r in Xq)):.3g}, '
              f'total max {float(max(max(r) for r in YX)):.4g}) [{time.time()-t0:.0f}s]', flush=True)
    return ok, YX


if __name__ == '__main__':
    T = load_tables(sys.argv[1])
    base = int(sys.argv[2])
    mu_f, rho_f, d = ctxop.summary(T)
    print(f'floats: layouts mu {mu_f:.4f}, pairs rho {rho_f:.4f}, distinct >= {d:.4f} (needs > {base})', flush=True)
    # exact: mu slightly below mu_f, t slightly above sqrt(rho_f)
    mu = Fraction(mu_f).limit_denominator(1000) - Fraction(5, 1000)
    t = Fraction(rho_f ** 0.5).limit_denominator(1000) + Fraction(2, 1000)
    print(f'  checking layouts at z = 1/{float(mu):.4f}', flush=True)
    ok1, hgt, rho = verify_single(T, 1 / mu, max_height=400, verbose=False)
    print(f'  layouts grow faster than {float(mu):.4f}^n: {ok1} (level {hgt}, radius {rho:.5f})', flush=True)
    print(f'  checking pairs at s = 1/{float(t):.4f} (pairs grow at most {float(t*t):.4f}^n)', flush=True)
    ok2, B = pair_bound(T, 1 / t)
    print(f'  pairs bounded: {ok2}', flush=True)
    ratio = mu / t
    # the bound is printed rounded down (until 16 Nov 2026 it was rounded to nearest: the 11/8 run's
    # log says 10.0023 for a square between 10.00225 and 10.00226)
    r2 = ratio * ratio
    down = r2.numerator * 10**4 // r2.denominator
    print(f'  mu/t = {float(ratio):.5f} vs sqrt({base}) = {base ** 0.5:.5f}: distinct values grow at least '
          f'{down // 10**4}.{down % 10**4:04d}^n', flush=True)
    print('LEMMA PROVED' if ok1 and ok2 and ratio * ratio > base else 'not proved', flush=True)
