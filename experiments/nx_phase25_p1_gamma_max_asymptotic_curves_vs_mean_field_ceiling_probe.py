r"""
REPORT NX — PROBE B (§11.392 — Phase 25 Wave 11) — Answering #2487: [NX3].

[NX3] ASYMPTOTIC CURVE OF THE ZERO-TABLE CONTINUOUS-RAY gamma_max(q, L) vs THE MEAN-FIELD CEILING gamma_*(q)
  - gamma_max(q, L) := sup{gamma : the L-level active-orbit geometric-mean operator has rmin > 1.00005}
    (165 power iterations, as in the Batch 39-41 engine), found by bisection to about 1e-4, for q = 3 (L <= 10),
    5 (L <= 8), 7 (L <= 7), 9 (L <= 5) and 11 (L <= 5).
  - Reference thresholds: gamma_*(q) solves 2^gamma = 1 + q^{gamma - 1} (Stage 676 mean-field ceiling), and
    gamma_{L^2}(q) = 1 - log_q((q - 1)/2).
  - gamma_max(q, L) increases with L and stays strictly below gamma_*(q) at every computed L. A 3-point Aitken
    extrapolation of the last three values gives (EXTRAPOLATIONS from short windows, not limits):
      3x+1 (L <= 10): 0.9821, but the increment ratios are rising (0.77 -> 0.81), so convergence is
             sub-geometric; this is consistent with gamma_* = 1 and does not establish it;
      5x+1 (L <= 8): 0.6142, i.e. above gamma_{L^2}(5) = 0.5693 and below gamma_*(5) = 0.6509;
      7x+1 (L <= 7): 0.3680 vs gamma_*(7) = 0.3735;  11x+1 (L <= 5): 0.1943 vs 0.1959;
      9x+1 (L <= 5): 0.2608, which OVERSHOOTS gamma_*(9) = 0.2581 and the Stage-676 ceiling 13/50. This shows
             that 3-point extrapolation on such short windows is unreliable.
    Nothing here is a limit theorem.
"""

import math
import time

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT NX — PROBE B (§11.392 — Asymptotic gamma_max(q, L) Curves vs Mean-Field Ceiling gamma_*(q) and gamma_{L^2}(q))")
print("=" * 130)


def build(q_base: int, L: int):
    Q = set()
    x = 1
    while x not in Q:
        Q.add(x)
        x = (2 * x) % q_base
    M = q_base**L
    Mp = M // q_base
    in_Q = np.array([(r in Q) for r in range(q_base)], dtype=bool)
    us = np.arange(M, dtype=np.int64)
    us = us[in_Q[us % q_base]]
    u2i = np.full(M, -1, dtype=np.int64)
    u2i[us] = np.arange(len(us), dtype=np.int64)
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % q_base == 0) & in_Q[((2 * us - 1) // q_base) % q_base])[0]
    wb = ((2 * us[act] - 1) // q_base) % Mp
    lifts = np.stack([u2i[wb + kk * Mp] for kk in range(q_base)], axis=0)
    return us, nxt2, act, lifts


def rate(q_base: int, st, g: float, iters: int = 165) -> float:
    us, nxt2, act, lifts = st
    w2, wa = 2.0 ** (-g), (q_base / 2.0) ** g
    v = np.ones(len(us))
    for _ in range(iters):
        vn = w2 * v[nxt2]
        vn[act] += wa * np.exp(np.sum(np.log(v[lifts]), axis=0) / q_base)
        v = vn / float(np.mean(vn))
    vn = w2 * v[nxt2]
    vn[act] += wa * np.exp(np.sum(np.log(v[lifts]), axis=0) / q_base)
    return float(np.min(vn / v))


def gamma_star(q: int) -> float:
    lo, hi = 1e-6, 1.0
    f = lambda g: 2.0**g - 1.0 - q ** (g - 1.0)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


PLAN = {3: 10, 5: 8, 7: 7, 9: 5, 11: 5}
TOL = 1.5e-4
curves = {}
for q, Lmax in PLAN.items():
    gs = gamma_star(q) if q > 3 else 1.0
    gl2 = 1.0 - math.log((q - 1) / 2.0) / math.log(q)
    vals = []
    lo_prev = 0.02
    for L in range(2, Lmax + 1):
        st = build(q, L)
        lo, hi = max(0.01, lo_prev - 0.003), gs + 0.03
        assert rate(q, st, lo) > 1.00005
        assert rate(q, st, hi) <= 1.00005
        while hi - lo > TOL:
            mid = 0.5 * (lo + hi)
            if rate(q, st, mid) > 1.00005:
                lo = mid
            else:
                hi = mid
        vals.append(lo)
        lo_prev = lo
    curves[q] = vals
    assert all(vals[i + 1] > vals[i] - TOL for i in range(len(vals) - 1))
    assert all(v < gs for v in vals)
    d = np.diff(vals)
    g0, g1, g2 = vals[-3], vals[-2], vals[-1]
    den = (g2 - g1) - (g1 - g0)
    aitken = g2 - (g2 - g1) ** 2 / den if den < 0 else float("nan")
    ratios = [d[i + 1] / d[i] for i in range(len(d) - 1) if d[i] > 0]
    print(
        f"  q={q:2d}: gamma_*={gs:.5f} gamma_L2={gl2:.5f} | gamma_max(L=2..{Lmax}) = " + ", ".join(f"{v:.4f}" for v in vals)
    )
    print(
        f"        gap to gamma_* at L={Lmax}: {gs - vals[-1]:.4f} | increment ratios (last 3) = " + ", ".join(f"{r:.3f}" for r in ratios[-3:])
        + f" | Aitken gamma_inf ~ {aitken:.4f} (EXTRAPOLATION)"
    )
    if q == 5:
        assert vals[-1] > gl2  # 5x+1 has already crossed the L^2 threshold at L=8
    if q == 3:
        assert vals[-1] > 0.955

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NX PROBE B COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
