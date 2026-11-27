#!/usr/bin/env python3
"""
export_strip_past94_certs.py
----------------------------
100% exact int/Fraction generator & verifier for ALL THREE Report-R damped-Bellman
multiplicative-strip superharmonic certificates requested in #284 (for Collatz/StripFinitenessPast94.lean),
matching Collatz.CycleAmplitudeStrip.{validStripWords_card_le, syracuse_cycle_period_le_validStripWords} verbatim:

  Cert 1 (Track A, Plateau IV):     C = 2219/1000,   C' = 131072/59049 (= 2^17/3^10), rho = 449/400     (<= 23 cells)
  Cert 2 (Track B, Full 11-Free):   C = 22499/10000, C' = 9/4,                        rho = 5651/5000   (<= 20 cells)
  Cert 3 (Track B, Past 9/4, '11'): C = 2253/1000,   C' = 1127/500 (= 2.254),         rho = 11363/10000 (<= 128 cells)

Every exported certificate satisfies 100% of Lean's exact hypotheses:
  - C <= 7/3 and C * (1 + 1/100000) < C'
  - p_0 = 1 < p_1 < ... < p_M = C' in exact Q, containing 4/3 and (2/3)*C' as exact breakpoints
    (so every cell cleanly satisfies ONE of: up-only, both, down-only — zero partial-step boundary splits!)
  - Exact contiguous target index intervals [u_lo, u_hi] and [d_lo, d_hi] with exact rational containment:
      p[u_lo] <= (3/2)*p[i] and (3/2)*p[i+1] <= p[u_hi + 1]  (when up active)
      p[d_lo] <= (3/4)*p[i] and (3/4)*p[i+1] <= p[d_hi + 1]  (when down active)
  - Exact integer superharmonic weights w[i] >= SCALE (so v[i] = w[i] / SCALE >= 1) satisfying
      (w[ju] + w[jd]) * rho_den <= rho_num * w[i]   for ALL (ju, jd) in [u_lo..u_hi] x [d_lo..d_hi]
  - Exact i_1 with p[i_1] <= (3/4)*C' < p[i_1 + 1] and rho_num * SCALE <= rho_den * w[i_1] (rho <= v[i_1]!)
  - Exact prefactor A_strip = v[0] * (v[i_1] / rho) and exact integer contraction check rho^{p} < 3^{q}!

Outputs: experiments/strip_past94_certs.txt
"""

import math
import time
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog

t0 = time.time()
out = []
def log(s=""):
    print(s)
    out.append(s)

def build_verified_cert(name, C_frac, Cp_frac, rho_frac, target_max_cells, kap_num, kap_den,
                        init_max_cells=220, max_depth=80, scale=10**6):
    # 0. Verify CycleAmplitudeStrip.syracuse_cycle_period_le_validStripWords preconditions!
    assert C_frac <= Fraction(7, 3), f"C={C_frac} > 7/3!"
    assert C_frac * Fraction(100001, 100000) < Cp_frac, f"C*(1+1e-5) >= C'!"
    # Exact integer contraction check: rho^{(kap_num + kap_den)/kap_den} < 3
    # <=> rho_num^(kap_num + kap_den) < 3^kap_den * rho_den^(kap_num + kap_den)!
    exp_tot = kap_num + kap_den
    lhs_c = (rho_frac.numerator ** exp_tot)
    rhs_c = (3 ** kap_den) * (rho_frac.denominator ** exp_tot)
    assert lhs_c < rhs_c, f"Contraction failed for rho={rho_frac}, kap={kap_num}/{kap_den}!"
    contr_val = float(rho_frac) ** (exp_tot / kap_den)

    # 1. Generate exact backward-pullback Markov partition of [1, C'] (always includes 4/3 and (2/3)*C'!)
    pts_set = {Fraction(1), Cp_frac}
    frontier = [Fraction(1), Cp_frac]
    for _ in range(max_depth):
        new_f = []
        for x in frontier:
            for mult in (Fraction(2, 3), Fraction(4, 3)):
                y = x * mult
                if Fraction(1) < y < Cp_frac and y not in pts_set:
                    pts_set.add(y)
                    new_f.append(y)
                    if len(pts_set) >= init_max_cells + 1:
                        break
            if len(pts_set) >= init_max_cells + 1:
                break
        frontier = new_f
        if len(pts_set) >= init_max_cells + 1 or not frontier:
            break
    # Ensure 4/3 and (2/3)*C' and (3/4)*C' are present (depth 1 pullbacks already put 4/3 and 2/3*C' in!)
    assert Fraction(4, 3) in pts_set and (Fraction(2, 3) * Cp_frac) in pts_set
    pts = sorted(pts_set)

    # Helper: compute exact contiguous target ranges & LP feasibility (INCLUDING v[i1] >= rho!)
    def check_partition(pts_cur, rho_val):
        n = len(pts_cur) - 1
        # Must keep 4/3 and (2/3)*C' so every cell is purely up-only, both, or down-only
        if Fraction(4, 3) not in pts_cur or (Fraction(2, 3) * Cp_frac) not in pts_cur:
            return False, None, None, None, -1
        # Find i1 containing (3/4)*C'
        x1 = Fraction(3, 4) * Cp_frac
        i1 = -1
        for i in range(n):
            if pts_cur[i] <= x1 < pts_cur[i + 1]:
                i1 = i
                break
        if i1 < 0:
            return False, None, None, None, -1

        u_ranges = []
        d_ranges = []
        rows = []
        for i in range(n):
            lo, hi = pts_cur[i], pts_cur[i + 1]
            # Up step (* 3/2)
            if hi <= Fraction(2, 3) * Cp_frac:
                ulo, uhi = lo * Fraction(3, 2), hi * Fraction(3, 2)
                us = [j for j in range(n) if pts_cur[j + 1] > ulo and pts_cur[j] < uhi]
                assert us and us == list(range(us[0], us[-1] + 1))
                u_ranges.append((us[0], us[-1]))
            else:
                assert Fraction(2, 3) * Cp_frac <= lo
                us = [None]
                u_ranges.append(None)
            # Down step (* 3/4)
            if Fraction(4, 3) <= lo:
                dlo, dhi = lo * Fraction(3, 4), hi * Fraction(3, 4)
                ds = [j for j in range(n) if pts_cur[j + 1] > dlo and pts_cur[j] < dhi]
                assert ds and ds == list(range(ds[0], ds[-1] + 1))
                d_ranges.append((ds[0], ds[-1]))
            else:
                assert hi <= Fraction(4, 3)
                ds = [None]
                d_ranges.append(None)

            for ju in us:
                for jd in ds:
                    row = np.zeros(n)
                    row[i] -= rho_val
                    if ju is not None: row[ju] += 1.0
                    if jd is not None: row[jd] += 1.0
                    rows.append(row)

        # Bounds: v[i] >= 1 for all i, AND v[i1] >= rho_val + 1e-4 (guarantees rho <= v[i1] strictly!)
        bounds = [(1.0, None)] * n
        bounds[i1] = (rho_val + 1e-4, None)
        # Minimize v[0] + v[i1] + 0.01 * sum(v) to keep prefactor A_strip tiny!
        c_obj = np.full(n, 0.01)
        c_obj[0] += 1.0
        c_obj[i1] += 1.0
        res = linprog(c_obj, A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=bounds, method='highs')
        if not res.success:
            return False, None, None, None, i1
        return True, res.x, u_ranges, d_ranges, i1

    # Use slightly tighter LP rho (rho - 3e-5) so integer rounding at scale = 10^6 has comfortable exact slack!
    rho_lp = float(rho_frac) - 3e-5
    ok, v, u_r, d_r, i1 = check_partition(pts, rho_lp)
    assert ok, f"{name}: initial partition infeasible at rho={rho_frac}!"

    # 2. Greedy LP-guided cell pruning (keep 4/3 and (2/3)*C'; drop largest-denominator breakpoints first!)
    protected = {Fraction(1), Cp_frac, Fraction(4, 3), Fraction(2, 3) * Cp_frac}
    changed = True
    while changed:
        changed = False
        idxs = [k for k in range(1, len(pts) - 1) if pts[k] not in protected]
        idxs.sort(key=lambda k: (-pts[k].denominator, -pts[k].numerator))
        for k in idxs:
            cand = pts[:k] + pts[k + 1:]
            ok2, v2, u2, d2, i1_2 = check_partition(cand, rho_lp)
            if ok2:
                pts = cand
                v, u_r, d_r, i1 = v2, u2, d2, i1_2
                changed = True
                break

    n = len(pts) - 1
    assert n <= target_max_cells, f"{name}: pruned cells {n} > target {target_max_cells}!"

    # 3. Convert to EXACT integer weights w[i] >= scale and 100%-EXACT-VERIFY EVERY Lean condition!
    w = [max(scale, int(round(x * scale))) for x in v]
    # Ensure w[i1] satisfies rho_num * scale <= rho_den * w[i1]
    min_wi1 = (rho_frac.numerator * scale + rho_frac.denominator - 1) // rho_frac.denominator
    if w[i1] < min_wi1:
        w[i1] = min_wi1

    # Exhaustive exact Fraction & int verification of EVERY hypothesis of validStripWords_card_le!
    assert pts[0] == Fraction(1)
    assert pts[n] == Cp_frac
    for i in range(n):
        assert pts[i] < pts[i + 1], f"Not strictly monotone at {i}"
        assert w[i] >= scale, f"w[{i}] < scale"
    x1 = Fraction(3, 4) * Cp_frac
    assert pts[i1] <= x1 < pts[i1 + 1], f"i1={i1} does not contain (3/4)*C'!"
    assert rho_frac.numerator * scale <= rho_frac.denominator * w[i1], "rho <= v[i1] failed!"

    n_pairs = 0
    multi_cells = 0
    for i in range(n):
        lo, hi = pts[i], pts[i + 1]
        ur = u_r[i]
        dr = d_r[i]
        if ur is not None:
            ulo, uhi = ur
            assert pts[ulo] <= Fraction(3, 2) * lo, f"u_lo containment failed at {i}"
            assert Fraction(3, 2) * hi <= pts[uhi + 1], f"u_hi containment failed at {i}"
            us = list(range(ulo, uhi + 1))
        else:
            assert Cp_frac <= Fraction(3, 2) * lo, f"up-inactive check failed at {i}"
            us = [None]
        if dr is not None:
            dlo, dhi = dr
            assert pts[dlo] <= Fraction(3, 4) * lo, f"d_lo containment failed at {i}"
            assert Fraction(3, 4) * hi <= pts[dhi + 1], f"d_hi containment failed at {i}"
            ds = list(range(dlo, dhi + 1))
        else:
            assert Fraction(3, 4) * hi <= Fraction(1), f"down-inactive check failed at {i}"
            ds = [None]
        if len(us) > 1 or len(ds) > 1:
            multi_cells += 1
        for ju in us:
            for jd in ds:
                n_pairs += 1
                lhs = (w[ju] if ju is not None else 0) + (w[jd] if jd is not None else 0)
                assert lhs * rho_frac.denominator <= rho_frac.numerator * w[i], \
                    f"Exact superharmonic check failed at cell {i}, ju={ju}, jd={jd}: {lhs}*{rho_frac.denominator} > {rho_frac.numerator}*{w[i]}"

    # Exact rational prefactor A_strip = v(0) * (v(i1) / rho)
    v0_f = Fraction(w[0], scale)
    vi1_f = Fraction(w[i1], scale)
    A_exact = v0_f * vi1_f / rho_frac
    A_ceil = math.ceil(float(A_exact) + 1e-9)
    k_crit = math.log(3.0) / math.log(float(rho_frac)) - 1.0
    max_den = max(p.denominator for p in pts)

    # Also find exact integer breakpoints for 4/3 and (2/3)*C'
    idx_43 = pts.index(Fraction(4, 3))
    idx_23C = pts.index(Fraction(2, 3) * Cp_frac)

    log("=" * 88)
    log(f"{name}")
    log("=" * 88)
    log(f"  C          = {C_frac} ({float(C_frac):.6f}) <= 7/3: PASS")
    log(f"  C'         = {Cp_frac} ({float(Cp_frac):.8f}), C*(1+1e-5) < C': PASS (gap = {float(Cp_frac - C_frac*Fraction(100001,100000)):.2e})")
    log(f"  rho        = {rho_frac} ({float(rho_frac):.6f})  ==>  kappa_crit = {k_crit:.4f}")
    log(f"  contraction: ({rho_frac})^({exp_tot}/{kap_den}) = {contr_val:.6f} < 3  [exact int pow: PASS]")
    log(f"  cells M    = {n} (target <= {target_max_cells}, multi_target_cells = {multi_cells}, checked_pairs = {n_pairs})")
    log(f"  indices    : p[{idx_43}] = 4/3, p[{idx_23C}] = (2/3)*C', i1 = {i1} contains (3/4)*C' = {x1} ({float(x1):.6f})")
    log(f"  weights    : SCALE = {scale}, min(w) = {min(w)}, max(w) = {max(w)}, max_p_denom = {max_den} ({max_den.bit_length()} bits)")
    log(f"  v(0)       = {w[0]}/{scale} ({float(v0_f):.6f}), v(i1) = {w[i1]}/{scale} ({float(vi1_f):.6f}) >= rho: PASS")
    log(f"  prefactor  : A_strip = v(0) * v(i1) / rho = {float(A_exact):.6f} <= {A_ceil}")
    log(f"  EXACT VERIFICATION (all {n} cells, {n_pairs} transition pairs): 100% PASS!")
    log("")
    log(f"  -- Breakpoints p : Fin ({n} + 1) -> Q ({n+1} entries, exact num/den):")
    for i, p in enumerate(pts):
        log(f"    p[{i:3d}] = {p.numerator}/{p.denominator}   # ~{float(p):.10f}")
    log("")
    log(f"  -- Cells i : Fin {n} -> (u_range, d_range, w[i] with SCALE={scale}):")
    for i in range(n):
        u_str = f"[{u_r[i][0]:3d},{u_r[i][1]:3d}]" if u_r[i] is not None else "   NONE  "
        d_str = f"[{d_r[i][0]:3d},{d_r[i][1]:3d}]" if d_r[i] is not None else "   NONE  "
        log(f"    cell[{i:3d}]: u={u_str}  d={d_str}  w={w[i]:9d}")
    log("")
    return n, A_exact, A_ceil, i1, multi_cells

log("EXACT VERIFIED MULTIPLICATIVE-STRIP CERTIFICATES FOR Collatz/StripFinitenessPast94.lean (#284)")
log("Generated by experiments/export_strip_past94_certs.py — 100% exact int/Fraction verified.")
log("")

r1 = build_verified_cert(
    "CERT 1 (Track A, Plateau IV): C = 2219/1000, C' = 2^17/3^10 = 131072/59049, rho = 449/400",
    C_frac=Fraction(2219, 1000),
    Cp_frac=Fraction(131072, 59049),
    rho_frac=Fraction(449, 400),
    target_max_cells=23,
    kap_num=831, kap_den=100,
    init_max_cells=80, max_depth=40
)

r2 = build_verified_cert(
    "CERT 2 (Track B, Full 11-Free): C = 22499/10000, C' = 9/4, rho = 5651/5000",
    C_frac=Fraction(22499, 10000),
    Cp_frac=Fraction(9, 4),
    rho_frac=Fraction(5651, 5000),
    target_max_cells=20,
    kap_num=749, kap_den=100,
    init_max_cells=60, max_depth=30
)

r3 = build_verified_cert(
    "CERT 3 (Track B, STRICTLY PAST 9/4, ALLOWS '11'!): C = 2253/1000, C' = 1127/500, rho = 11363/10000",
    C_frac=Fraction(2253, 1000),
    Cp_frac=Fraction(1127, 500),
    rho_frac=Fraction(11363, 10000),
    target_max_cells=128,
    kap_num=749, kap_den=100,
    init_max_cells=220, max_depth=80
)

log(f"ALL 3 CERTIFICATES 100% EXACT-VERIFIED AND EXPORTED IN {time.time() - t0:.2f}s (EXIT 0).")

with open("/Users/tony/math/experiments/strip_past94_certs.txt", "w") as f:
    f.write("\n".join(out) + "\n")
