#!/usr/bin/env python3
"""
export_strip_2275_certs.py
--------------------------
100% exact int/Fraction generator & verbatim StripFinitenessPast94.checkStripCert verifier
for the two Report-T Note 1 strip certificates requested in #319 (for Collatz/RecordRhinAndPostPNTCycles.lean):

  Cert A (Zero-PNT literal C = 2249/1000 < 9/4):
    C = 2249/1000, C' = 22495/10000 (= 4499/2000), check kap_req > 8.20 (exact int pow with p=100, q=920!)
  Cert B (WeakPNT literal C = 91/40 = 2.275 > 9/4, '11'-allowed!):
    C = 91/40, C' = 22755/10000 (= 4551/2000 < 2^63/3^39 = 2.275940!), check kap_req > 7.390 (exact int pow with p=100, q=839!) and <= 70 cells!

Verifies 100% of StripFinitenessPast94.lean's EXACT boolean kernel verifier:
  - checkStripHeader (positivity, M + 1 <= 2^depth, p[0] = 1, p[M] = C', p[i1] <= (3/4)*C' < p[i1+1], rho <= v[i1])
  - checkStripMono   (strict monotonicity of p[0..M], pDen > 0, v[i] >= vScale)
  - checkStripCell   (exact uRange/dRange containment and rhoDen * (uMax + dMax) <= rhoNum * v[i])
  - Exact syracuse_cycles_strip_finite_of_cert preconditions:
      0 < C <= 7/3, C * (1 + 1/100000) < cNum / cDen, rhoDen <= rhoNum, rhoNum^q < 3^p * rhoDen^q!

Outputs: experiments/strip_2275_certs.txt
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


def verify_lean_checkStripCert(M, depth, cNum, cDen, rhoNum, rhoDen, vScale, i1, pNum, pDen, v, uRange, dRange):
    """Exact bit-for-bit Python mirror of StripFinitenessPast94.checkStripCert."""
    # checkStripHeader
    assert 0 < M
    assert M + 1 <= (1 << depth)
    assert 0 < cNum and 0 < cDen
    assert 0 < rhoNum and 0 < rhoDen
    assert 0 < vScale
    assert i1 < M
    assert pNum[0] == pDen[0]
    assert pNum[M] * cDen == cNum * pDen[M]
    assert 4 * pNum[i1] * cDen <= 3 * cNum * pDen[i1]
    assert 3 * cNum * pDen[i1 + 1] < 4 * pNum[i1 + 1] * cDen
    assert rhoNum * vScale <= rhoDen * v[i1]

    # checkStripMono
    for i in range(M + 1):
        assert 0 < pDen[i]
    for i in range(M):
        assert pNum[i] * pDen[i + 1] < pNum[i + 1] * pDen[i]
        assert vScale <= v[i]

    # checkStripCell
    for i in range(M):
        piN, piD = pNum[i], pDen[i]
        pi1N, pi1D = pNum[i + 1], pDen[i + 1]
        vi = v[i]
        ur = uRange[i]
        dr = dRange[i]
        if ur is None:
            assert 2 * cNum * piD <= 3 * piN * cDen
            uMax = 0
        else:
            lo, hi = ur
            assert lo <= hi and hi < M
            assert 2 * pNum[lo] * piD <= 3 * piN * pDen[lo]
            assert (hi + 1 == M) or (3 * pi1N * pDen[hi + 1] <= 2 * pNum[hi + 1] * pi1D)
            uMax = max(v[lo:hi + 1])
        if dr is None:
            assert 3 * pi1N <= 4 * pi1D
            dMax = 0
        else:
            lo, hi = dr
            assert lo <= hi and hi < M
            assert (lo == 0) or (4 * pNum[lo] * piD <= 3 * piN * pDen[lo])
            assert 3 * pi1N * pDen[hi + 1] <= 4 * pNum[hi + 1] * pi1D
            dMax = max(v[lo:hi + 1])
        assert rhoDen * (uMax + dMax) <= rhoNum * vi
    return True


def find_min_rho_and_prune(name, C_frac, Cp_frac, kap_num, kap_den, target_max_cells,
                           rho_frac_override=None, init_max_cells=220, max_depth=80, scale=10**6):
    # Precondition checks for syracuse_cycles_strip_finite_of_cert
    assert Fraction(0) < C_frac <= Fraction(7, 3), f"C={C_frac} out of (0, 7/3]!"
    assert C_frac * Fraction(100001, 100000) < Cp_frac, f"C*(1+1e-5) >= C'!"

    # 1. Build backward-pullback Markov partition of [1, C']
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
    assert Fraction(4, 3) in pts_set and (Fraction(2, 3) * Cp_frac) in pts_set
    pts = sorted(pts_set)

    def check_partition(pts_cur, rho_val):
        n = len(pts_cur) - 1
        if Fraction(4, 3) not in pts_cur or (Fraction(2, 3) * Cp_frac) not in pts_cur:
            return False, None, None, None, -1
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
            if hi <= Fraction(2, 3) * Cp_frac:
                ulo, uhi = lo * Fraction(3, 2), hi * Fraction(3, 2)
                us = [j for j in range(n) if pts_cur[j + 1] > ulo and pts_cur[j] < uhi]
                assert us and us == list(range(us[0], us[-1] + 1))
                u_ranges.append((us[0], us[-1]))
            else:
                assert Fraction(2, 3) * Cp_frac <= lo
                us = [None]
                u_ranges.append(None)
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
                    if ju is not None:
                        row[ju] += 1.0
                    if jd is not None:
                        row[jd] += 1.0
                    rows.append(row)

        bounds = [(1.0, None)] * n
        bounds[i1] = (rho_val + 1e-4, None)
        c_obj = np.full(n, 0.01)
        c_obj[0] += 1.0
        c_obj[i1] += 1.0
        res = linprog(c_obj, A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=bounds, method="highs")
        if not res.success:
            return False, None, None, None, i1
        return True, res.x, u_ranges, d_ranges, i1

    # Binary search exact feasible rho on initial partition
    lo_r, hi_r = 1.05, 1.20
    for _ in range(32):
        mid = 0.5 * (lo_r + hi_r)
        ok_m, _, _, _, _ = check_partition(pts, mid)
        if ok_m:
            hi_r = mid
        else:
            lo_r = mid
    rho_min_init = hi_r
    kap_max_init = math.log(3.0) / math.log(rho_min_init) - 1.0

    if rho_frac_override is not None:
        rho_frac = rho_frac_override
    else:
        # Round up cleanly to 50000ths with tiny slack for pruning & integer rounding
        num = math.ceil((rho_min_init + 5e-5) * 50000)
        rho_frac = Fraction(num, 50000)

    # Exact integer contraction check: rhoNum^(kap_num + kap_den) < 3^kap_den * rhoDen^(kap_num + kap_den)
    p_exp = kap_den
    q_exp = kap_num + kap_den
    assert rho_frac.denominator <= rho_frac.numerator
    assert (rho_frac.numerator ** q_exp) < (3 ** p_exp) * (rho_frac.denominator ** q_exp), \
        f"Contraction failed for rho={rho_frac}, kap={kap_num}/{kap_den}!"
    contr_val = float(rho_frac) ** (q_exp / p_exp)

    # Use slightly tighter LP rho so rounding at scale=10^6 stays strictly feasible
    rho_lp = float(rho_frac) - 2.5e-5
    ok, v, u_r, d_r, i1 = check_partition(pts, rho_lp)
    assert ok, f"{name}: initial partition infeasible at rho_lp={rho_lp} (rho_min={rho_min_init})!"

    # 2. Greedy LP-guided cell pruning (drop largest-denominator breakpoints first; protect 4/3 and (2/3)*C')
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

    M = len(pts) - 1
    assert M <= target_max_cells, f"{name}: pruned M={M} > target {target_max_cells}!"
    depth = math.ceil(math.log2(M + 1))

    # 3. Convert to exact integer weights & verify verbatim Lean checkStripCert!
    w = [max(scale, int(round(x * scale))) for x in v]
    min_wi1 = (rho_frac.numerator * scale + rho_frac.denominator - 1) // rho_frac.denominator
    if w[i1] < min_wi1:
        w[i1] = min_wi1

    pNum = [p.numerator for p in pts]
    pDen = [p.denominator for p in pts]
    verify_lean_checkStripCert(
        M, depth, Cp_frac.numerator, Cp_frac.denominator,
        rho_frac.numerator, rho_frac.denominator, scale, i1,
        pNum, pDen, w, u_r, d_r
    )

    n_pairs = sum((1 if u_r[i] is None else u_r[i][1] - u_r[i][0] + 1) *
                  (1 if d_r[i] is None else d_r[i][1] - d_r[i][0] + 1) for i in range(M))
    multi_cells = sum(1 for i in range(M)
                      if (u_r[i] is not None and u_r[i][1] > u_r[i][0]) or
                         (d_r[i] is not None and d_r[i][1] > d_r[i][0]))
    v0_f = Fraction(w[0], scale)
    vi1_f = Fraction(w[i1], scale)
    A_exact = v0_f * vi1_f / rho_frac
    A_ceil = math.ceil(float(A_exact) + 1e-9)
    kap_req = math.log(3.0) / math.log(float(rho_frac)) - 1.0
    max_den = max(pDen)
    max_num = max(pNum)
    idx_43 = pts.index(Fraction(4, 3))
    idx_23C = pts.index(Fraction(2, 3) * Cp_frac)

    log("=" * 92)
    log(f"{name}")
    log("=" * 92)
    log(f"  Literal C   = {C_frac} ({float(C_frac):.6f}) <= 7/3: PASS")
    log(f"  Cert C'     = {Cp_frac} ({float(Cp_frac):.8f}), cNum={Cp_frac.numerator}, cDen={Cp_frac.denominator}")
    log(f"  Endpoint    : C*(1 + 1/100000) = {float(C_frac * Fraction(100001, 100000)):.8f} < C' (gap = {float(Cp_frac - C_frac * Fraction(100001, 100000)):.2e}): PASS")
    log(f"  Plateau rho : init_min_rho = {rho_min_init:.8f} (max_kap_req = {kap_max_init:.6f})")
    log(f"  Cert rho    = {rho_frac} ({float(rho_frac):.8f})  ==>  kap_req = {kap_req:.6f}")
    log(f"  Contraction : p = {p_exp}, q = {q_exp} (for kappa = {kap_num}/{kap_den} = {kap_num/kap_den:.4f}):")
    log(f"                ({rho_frac})^({q_exp}/{p_exp}) = {contr_val:.8f} < 3  [EXACT INT POW: PASS]")
    log(f"  Partition   : M = {M} cells (<= {target_max_cells}), depth = {depth} (M+1={M+1} <= 2^{depth}={1<<depth})")
    log(f"                multi_cells = {multi_cells}, checked_pairs = {n_pairs}")
    log(f"                p[{idx_43}] = 4/3, p[{idx_23C}] = (2/3)*C', i1 = {i1} contains (3/4)*C' = {Fraction(3,4)*Cp_frac} ({float(Fraction(3,4)*Cp_frac):.6f})")
    log(f"  Sizes       : vScale = {scale}, min(v) = {min(w)}, max(v) = {max(w)}, max_pNum_bits = {max_num.bit_length()}, max_pDen_bits = {max_den.bit_length()}")
    log(f"  Prefactor   : v(0)={w[0]}/{scale}, v(i1)={w[i1]}/{scale} >= rho | A_strip = {float(A_exact):.6f} <= {A_ceil}")
    log(f"  LEAN checkStripCert MIRROR (Header + Mono + all {M} Cells): 100% PASS!")
    log("")
    log(f"  -- Breakpoints p[0..{M}] ({M+1} exact rationals pNum/pDen):")
    for i, p in enumerate(pts):
        log(f"    p[{i:3d}] = {p.numerator}/{p.denominator}   # ~{float(p):.10f}")
    log("")
    log(f"  -- Cells cell[0..{M-1}] (uRange, dRange, v[i] with vScale={scale}):")
    for i in range(M):
        u_str = f"some ({u_r[i][0]:2d}, {u_r[i][1]:2d})" if u_r[i] is not None else "none         "
        d_str = f"some ({d_r[i][0]:2d}, {d_r[i][1]:2d})" if d_r[i] is not None else "none         "
        log(f"    cell[{i:3d}]: u={u_str}  d={d_str}  v={w[i]:9d}")
    log("")
    return M, depth, rho_frac, kap_req, A_exact, max_den.bit_length(), i1


log("EXACT LP-PRUNED STRIP CERTIFICATES WITH ENDPOINT CUSHION (#319, Report T Note 1)")
log("Matches Collatz/StripFinitenessPast94.lean `StripCert` & `checkStripCert` verbatim.")
log("")

# Cert A: Zero-PNT literal C = 2249/1000 -> C' = 22495/10000 = 4499/2000 (needs kap_req > 8.20!)
resA = find_min_rho_and_prune(
    "CERT A (Zero-PNT literal C = 2249/1000 < 9/4): C' = 22495/10000 (= 4499/2000)",
    C_frac=Fraction(2249, 1000),
    Cp_frac=Fraction(22495, 10000),
    kap_num=820, kap_den=100,
    target_max_cells=70,
    rho_frac_override=None,
    init_max_cells=200, max_depth=80
)

# Cert B: WeakPNT literal C = 91/40 = 2.275 > 9/4 ('11'-allowed!) -> C' = 22755/10000 = 4551/2000 < 2^63/3^39 = 2.275940!
# (Note: 2276/1000 = 2.2760 lies 6e-5 ABOVE the 2^63/3^39 = 2.275940 plateau jump where rho jumps from 1.13972 to 1.14194!)
resB = find_min_rho_and_prune(
    "CERT B (WeakPNT literal C = 91/40 = 2.275 > 9/4, '11'-allowed!): C' = 22755/10000 (= 4551/2000 < 2^63/3^39)",
    C_frac=Fraction(91, 40),
    Cp_frac=Fraction(4551, 2000),
    kap_num=739, kap_den=100,
    target_max_cells=70,
    rho_frac_override=None,
    init_max_cells=220, max_depth=80
)

log(f"BOTH CERTIFICATES 100% VERIFIED AGAINST LEAN checkStripCert IN {time.time() - t0:.2f}s (EXIT 0).")

with open("/Users/tony/math/experiments/strip_2275_certs.txt", "w") as f:
    f.write("\n".join(out) + "\n")
