#!/usr/bin/env python3
"""
hercher91_and_arcsine_probe.py
==============================
Report X Probe (#395):

  PART 1 — Exact Lean-Ready Blueprint & Witness Export for Collatz/Hercher91MCycles.lean:
    [1A] Exact n = 0..45 CF convergents of log_2(3) + 100%-exact-int verification of ALL 4 steps
         of the Hercher (2023) world-record m <= 91 elimination under Barina 2^71 against
         Collatz/Log23CF.lean's verbatim 50-digit log2NumLo/Hi & log3NumLo/Hi (ZERO Baker, ZERO LMN, ZERO WeakPNT!).
    [1B] Exact 1-step m <= 77 witness (2^71) and cleaned-up 3-step unconditional m <= 18 witness (1,179,649).
    [1C] Parametric Barina ladder: 2^60, 2^68 (Simons-de Weger 2005), 2^71 (Barina 2025 = 91),
         2^75, 2^80, 2^100 (exact M_elim, CF index, decimal digits needed!).

  PART 2 — Empirical & Structural Probe of Collatz Levy First & Second Arcsine Laws:
    [2A] Syracuse occupation time L_m(n) and argmax peak time T_m^{max}(n) (plus last zero T_m^{zero})
         across X in {10^6, 10^7, 2^40, 2^50}, c in {1.0, 2.0, 2.5} vs (2/pi)*arcsin(sqrt(u)).
    [2B] Exact Sparre Andersen finite-K binomial arcsine convergence O(K^{-1/2}) (K = 8..256) +
         exact exhaustive verification of Feller's combinatorial bijection on ALL 2^16 = 65,536 paths!
    [2C] Exact zero-smoothing proof-architecture verification:
         - {N_K(Z_1,...,Z_K) <= j} is an EXACT single half-line (IsCoordInterval) in EVERY coordinate Z_r!
         - {argmax S_i <= j} is BOTH an exact 2-block independent half-normal ratio U >= V AND IsCoordInterval!
         - Grid discretization error E[|L_m - (1/K) N_K|] across K = 4, 8, 16, 32 at X = 2^50, c = 2.0.
    [2D] Compressed (T^m) & Standard (C^m) Collatz First & Second Arcsine Laws vs (2/pi)*arcsin(sqrt(u)).

Outputs: experiments/hercher91_and_arcsine_out.txt (plus experiments/REPORT.md §11.28)
"""

import math
import time
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np

# Exact 50-digit certified numerators from Collatz/Log23CF.lean (lines 323-332, denominator 10^50)
LOG2_NUM_LO = 69314718055994530941723212145817656807550013436025
LOG2_NUM_HI = 69314718055994530941723212145817656807550013436026
LOG3_NUM_LO = 109861228866810969139524523692252570464749055782274
LOG3_NUM_HI = 109861228866810969139524523692252570464749055782275
SCALE_50 = 10 ** 50

ALPHA = math.log(3.0) / math.log(2.0)
LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
LOG43 = math.log(4.0 / 3.0)
LOG6 = math.log(6.0)


# =============================================================================
# PART 1: Hercher91MCycles.lean Blueprint, Exact 50-Digit Witness Table, & Barina Ladder
# =============================================================================

def build_log23_cf(prec=180, max_q=10 ** 50):
    getcontext().prec = prec
    ln2 = Decimal(2).ln()
    ln3 = Decimal(3).ln()
    theta = ln3 / ln2
    convs = []
    x = theta
    pm2, pm1 = 0, 1
    qm2, qm1 = 1, 0
    while True:
        ai = int(x)
        p = ai * pm1 + pm2
        q = ai * qm1 + qm2
        convs.append((p, q, ai))
        if q > max_q:
            break
        frac = x - Decimal(ai)
        if frac == 0:
            break
        x = Decimal(1) / frac
        pm2, pm1 = pm1, p
        qm2, qm1 = qm1, q
    return theta, ln2, ln3, convs


def K_upper_postrhin(m):
    """Exact upper bound K <= K_upper(m) from PostRhinMCycles.mCycle_K_log_master_rhin (kappa=13.3, C=1/(2*10^13))."""
    ln3m2 = math.log(3.0 / 2.0)
    H_fac = (ALPHA ** m - 1.0) / ln3m2
    c_log = math.log(2.0 * 1e13) + math.log(m)
    K = max(10.0, H_fac * (c_log + 50.0))
    for _ in range(100):
        K = H_fac * (c_log + 13.3 * math.log(K))
    return K


def cf_K_lower_from_lambda(lam_max, convs, ln2, ln3, K_cur=1, K_target=None):
    """Best exact K lower bound from unimodular Farey/CF push given 0 < S ln 2 - K ln 3 < lam_max.
    If K_target is given, stops at the SMALLEST convergent pair (p_{2j+2}, q_{2j+2}), (p_{2j+1}, q_{2j+1})
    that already exceeds K_target, so max_q_used reflects the true minimal CF depth needed!
    """
    best_K = K_cur
    best_cert = None
    lam_d = Decimal(str(lam_max))
    for j in range(0, (len(convs) - 2) // 2):
        p_o, q_o, _ = convs[2 * j + 1]
        p_e2, q_e2, _ = convs[2 * j + 2]
        gap_o = Decimal(p_o) * ln2 - Decimal(q_o) * ln3
        if gap_o >= lam_d:
            if q_o + q_e2 > best_K:
                best_K = q_o + q_e2
                best_cert = (2 * j + 2, p_e2, q_e2, 2 * j + 1, p_o, q_o, gap_o, lam_d)
                if K_target is not None and best_K > K_target:
                    return best_K, best_cert
        else:
            break
        if 2 * j + 3 < len(convs):
            _, _, a_o2 = convs[2 * j + 3]
            gap_e2 = Decimal(q_e2) * ln3 - Decimal(p_e2) * ln2
            if gap_o >= lam_d:
                t_max = int((gap_o - lam_d) / gap_e2)
                t_use = min(t_max, a_o2 - 1)
                if t_use >= 1:
                    if K_target is not None and q_o + (t_use + 1) * q_e2 > K_target:
                        t_need = max(1, (int(K_target) - q_o) // q_e2)
                        t_use = min(t_use, t_need)
                    p1 = p_o + t_use * p_e2
                    q1 = q_o + t_use * q_e2
                    if q1 + q_e2 > best_K:
                        best_K = q1 + q_e2
                        best_cert = (2 * j + 2, p_e2, q_e2, f"{2*j+1}+{t_use}*{2*j+2}", p1, q1, gap_o - t_use * gap_e2, lam_d)
                        if K_target is not None and best_K > K_target:
                            return best_K, best_cert
    return best_K, best_cert


def run_sdw_bootstrap(m, X_0, K_init, K_up, convs, ln2, ln3):
    H = lambda d: (ALPHA ** d - 1.0) / (ALPHA - 1.0)
    K = K_init
    steps = []
    # First 1-step from pure m / X_0
    lam0 = Decimal(m) / Decimal(X_0)
    K0, cert0 = cf_K_lower_from_lambda(lam0, convs, ln2, ln3, K_cur=K, K_target=K_up)
    if K0 > K:
        steps.append(("pure", m, X_0, X_0, lam0, K, K0, cert0))
        K = K0
    if K > K_up:
        return K, steps
    for _ in range(30):
        log_xm = (K * LOG2) / H(m)
        if log_xm > 700:
            return float("inf"), steps
        x_eff = max(float(X_0), math.exp(log_xm) - 1.0)
        best_lam = Decimal(m) / Decimal(x_eff)
        best_info = ("pure", m, x_eff, x_eff)
        for sc in range(1, m):
            denom_H = H(m - sc) + sc
            log_xc = (K * LOG2) / denom_H
            X_cap = 1e300 if log_xc > 700 else max(x_eff, math.exp(log_xc) - 1.0)
            if X_cap > x_eff:
                cand = Decimal(sc) / Decimal(x_eff) + Decimal(m - sc) / Decimal(X_cap)
                if cand < best_lam:
                    best_lam = cand
                    best_info = ("arc", sc, x_eff, X_cap)
        K_next, cert = cf_K_lower_from_lambda(best_lam, convs, ln2, ln3, K_cur=K, K_target=K_up)
        if K_next <= K:
            break
        steps.append((best_info[0], best_info[1], best_info[2], best_info[3], best_lam, K, K_next, cert))
        K = K_next
        if K > K_up:
            break
    return K, steps


def verify_log23cf_50digit_bracket(p0, q0, p1, q1, M_num, M_den):
    """
    Exact bit-for-bit verification of ALL 5 integer inequalities required by
    Log23CF.mul_log2_lt_mul_log3_of_nat + Log23CF.mul_log2_sub_mul_log3_gt_of_nat
    + PostRhinMCycles.real_unimodular_second_kind_min_gap using Log23CF.lean's verbatim 50-digit constants!
    """
    # 1. Unimodular determinant p1*q0 - p0*q1 == 1 and q1 <= q0 (for real_unimodular_second_kind_min_gap!)
    assert p1 * q0 - p0 * q1 == 1, f"Not unimodular: {p1*q0 - p0*q1}"
    assert q1 <= q0, f"Need q1 <= q0 for real_unimodular_second_kind_min_gap: {q1} > {q0}"
    # 2. p0 * log 2 < q0 * log 3  <==  p0 * LOG2_NUM_HI <= q0 * LOG3_NUM_LO
    assert p0 * LOG2_NUM_HI <= q0 * LOG3_NUM_LO, "50-digit p0*log2 < q0*log3 check failed!"
    # 3. Compute exact certified c = p1 * LOG2_NUM_LO - q1 * LOG3_NUM_HI > 0
    c_cert = p1 * LOG2_NUM_LO - q1 * LOG3_NUM_HI
    assert c_cert > 0, "50-digit gap c_cert <= 0 (needs >50 digits!)"
    # 4. Verify M_num / M_den <= c_cert / 10^50  <=>  M_num * 10^50 <= c_cert * M_den
    assert M_num * SCALE_50 <= c_cert * M_den, f"Gap {c_cert/SCALE_50:.3e} < M={M_num/M_den:.3e}!"
    return c_cert


def cert_sc_exact_rat(M, r):
    """Smallest integer sc certifying EliahouCycleTheory.mCycle_small_card_lt_gen's EXACT rational hypothesis:
    (r - 1) * (1584962/1000000 - 1) + ((1584963/1000000)^(M + 1 - r) - 1) <= sc * (1584962/1000000 - 1).
    """
    b_lo = Fraction(1584962, 1000000)
    b_hi = Fraction(1584963, 1000000)
    lhs = (r - 1) * (b_lo - 1) + (b_hi ** (M + 1 - r) - 1)
    q = lhs / (b_lo - 1)
    sc = q.numerator // q.denominator + (1 if q.numerator % q.denominator != 0 else 0)
    assert lhs <= sc * (b_lo - 1)
    return sc


def part1_hercher91():
    print("=" * 104)
    print("PART 1: EXACT LEAN-READY BLUEPRINT & WITNESS EXPORT FOR Collatz/Hercher91MCycles.lean")
    print("=" * 104)
    t0 = time.time()

    theta, ln2, ln3, convs = build_log23_cf(prec=180, max_q=10 ** 45)

    # [1A] Exact witness table for m <= 91 at Barina 2^71, 100%-EXACT-INT VERIFIED against Log23CF.lean 50-digit constants!
    print("\n[1A] EXACT 4-STEP WITNESS TABLE FOR HERCHER (2023) WORLD RECORD m <= 91 AT BARINA 2^71")
    print("     Uses ONLY Log23CF.lean's EXISTING 50-digit log2NumLo/Hi & log3NumLo/Hi + PostRhinMCycles + DeepMCycles!")
    print("     (ZERO Baker, ZERO LMN, ZERO WeakPNT, ZERO new atanh computation!)")

    X71 = 1 << 71
    ku91 = K_upper_postrhin(91)
    print(f"\n  Target upper bound from PostRhinMCycles.mCycle_K_log_master_rhin at m = 91:")
    print(f"    K_upper(91) = {ku91:.6e}  (< 2,715,000,000,000,000,000,000 = 2.715 * 10^21)")

    # Print exact convergents n = 35..45 needed for m <= 91!
    print("\n  Exact Log23CF convergents (n = 35..45) used in the 4-step m <= 91 proof:")
    for idx in range(35, 46):
        p, q, a = convs[idx]
        side = ">" if idx % 2 == 1 else "<"
        if idx % 2 == 0:
            ok50 = (p * LOG2_NUM_HI <= q * LOG3_NUM_LO)
            info = f"50-digit p*log2<q*log3={ok50}"
        else:
            c50 = p * LOG2_NUM_LO - q * LOG3_NUM_HI
            info = f"50-digit c={c50:.4e} (gap>{c50/SCALE_50:.4e})"
        print(f"    n={idx:2d} ({side}, a={a:2d}): p={p}, q={q} | {info}")

    # Verify ALL 4 clean integer/rational steps explicitly against Log23CF.lean 50-digit brackets!
    H = lambda d: (ALPHA ** d - 1.0) / (ALPHA - 1.0)
    print("\n  EXACT 4-STEP PROOF CHAIN (ALL 4 STEPS 100% VERIFIED AGAINST Log23CF.lean's 50-DIGIT CONSTANTS!):")

    # Step 0: pure 91 / 2^71 < 39 / 10^21 -> bracket (p36, q36) < theta < (p35, q35) -> K >= q35 + q36 = q37
    p35, q35, _ = convs[35]; p36, q36, _ = convs[36]; p37, q37, _ = convs[37]
    assert q35 + q36 == q37
    assert 91 * (10 ** 21) < 39 * X71
    c0 = verify_log23cf_50digit_bracket(p36, q36, p35, q35, 39, 10 ** 21)
    print(f"    STEP 0 (pure 91/2^71 < 39/10^21): (p36,q36) < theta < (p35,q35) => K >= q37 = {q37}")
    print(f"      50-digit c0 = {c0} (margin {c0 / (39 * 10**29):.2f}x) [VERIFIED=True!]")

    # Step 1: K >= q37, m <= 91 => S = {i : x_i + 1 < 2^107} has S.card < 10 (exact EliahouCycleTheory rational sc1!)
    E1 = 107  # 2^107 = 1.62e32
    sc1 = cert_sc_exact_rat(91, 10)
    assert sc1 * E1 < q37, f"Step 1 sc1*E1={sc1*E1} >= q37={q37}!"
    # Exact EliahouCycleTheory hdom: ((r-1)*(2^E - 1) + M*L_lo) * M_den <= M_num * L_lo * (2^E - 1)
    assert (9 * ((1 << E1) - 1) + 91 * X71) * (10 ** 22) <= 39 * X71 * ((1 << E1) - 1)
    p39, q39, _ = convs[39]; p40, q40, _ = convs[40]; p41, q41, _ = convs[41]
    assert q39 + q40 == q41
    c1 = verify_log23cf_50digit_bracket(p40, q40, p39, q39, 39, 10 ** 22)
    print(f"    STEP 1 (r=10, sc1={sc1}, E1={E1} => Lambda <= 39/10^22): (p40,q40) < theta < (p39,q39) => K >= q41 = {q41}")
    print(f"      sc1*E1 = {sc1*E1} < q37 = {q37} | 50-digit c1 = {c1} (margin {c1/(39*10**28):.2f}x) [VERIFIED=True!]")

    # Step 2: K >= q41, m <= 91 => S = {i : x_i + 1 < 2^113} has S.card < 4 (exact rational sc2!)
    E2 = 113  # 2^113 = 1.04e34
    sc2 = cert_sc_exact_rat(91, 4)
    assert sc2 * E2 < q41, f"Step 2 sc2*E2={sc2*E2} >= q41={q41}!"
    assert (3 * ((1 << E2) - 1) + 91 * X71) * (10 ** 22) <= 13 * X71 * ((1 << E2) - 1)
    p41, q41, _ = convs[41]; p42, q42, _ = convs[42]; p43, q43, _ = convs[43]
    assert q41 + q42 == q43
    c2 = verify_log23cf_50digit_bracket(p42, q42, p41, q41, 13, 10 ** 22)
    print(f"    STEP 2 (r=4,  sc2={sc2}, E2={E2} => Lambda <= 13/10^22): (p42,q42) < theta < (p41,q41) => K >= q43 = {q43}")
    print(f"      sc2*E2 = {sc2*E2} < q41 = {q41} | 50-digit c2 = {c2} (margin {c2/(13*10**28):.2f}x) [VERIFIED=True!]")

    # Step 3 (KILL SHOT!): K >= q43, m <= 91:
    #   (a) r=1 (mCycle_small_card_lt_gen with r=1!): S.card < 1 => ALL i satisfy x_i + 1 >= 2^75 => x_i >= 2^75 - 1!
    #   (b) r=2 (mCycle_small_card_lt_gen with r=2!): S.card < 2 => at most 1 valley < 2^119!
    #   (c) Exact EliahouCycleTheory hdom with L_lo = 2^75 - 1, E = 119: Lambda <= 27 / 10^24!
    #   (d) PostRhinMCycles.real_unimodular_second_kind_min_gap with (p44, q44) < theta < (p43, q43):
    #       => K >= q43 + q44 = 7,941,964,418,702,608,664,581 > 2^72 = 4,722,366,482,869,645,213,696!
    E3_min = 75
    E3_cap = 119
    sc3_min = cert_sc_exact_rat(91, 1)
    sc3_cap = cert_sc_exact_rat(91, 2)
    assert sc3_min * E3_min < q43, f"Step 3a failed: {sc3_min*E3_min} >= {q43}"
    assert sc3_cap * E3_cap < q43, f"Step 3b failed: {sc3_cap*E3_cap} >= {q43}"
    L3 = (1 << E3_min) - 1
    assert (1 * ((1 << E3_cap) - 1) + 91 * L3) * (10 ** 24) <= 27 * L3 * ((1 << E3_cap) - 1)
    p44, q44, _ = convs[44]
    c3 = verify_log23cf_50digit_bracket(p44, q44, p43, q43, 27, 10 ** 24)
    K_final = q43 + q44
    L72 = 1 << 72
    assert K_final > L72
    # Verify exact 15-line pure-log2 contradiction with PostRhinMCycles.mCycle_K_log_master_rhin at L = 2^72!
    #   2*10^13 < 2^45, 91 < 2^7, L = 2^72 => log(2*10^13) + log(m) + (133/10)*log(K)
    #   < (45 + 7 + (133/10)*72)*log 2 + (133/10)*(u - 1) = (5048/5)*log 2 + (133/10)*(u - 1), u = K / 2^72 > 1.
    assert 2 * (10 ** 13) < (1 << 45) and 91 < (1 << 7)
    b_hi = Fraction(1584963, 1000000)
    log2_hi = Fraction(LOG2_NUM_HI, SCALE_50)
    log3m2_lo = Fraction(LOG3_NUM_LO - LOG2_NUM_HI, SCALE_50)
    lhs_72 = L72 * log3m2_lo
    rhs_72_base = (b_hi ** 91 - 1) * Fraction(5048, 5) * log2_hi
    rhs_72_slope = (b_hi ** 91 - 1) * Fraction(133, 10)
    assert rhs_72_base < lhs_72 and rhs_72_slope < lhs_72
    print(f"    STEP 3 (r=1 sc={sc3_min} E={E3_min} => x_i >= 2^75-1; r=2 sc={sc3_cap} E={E3_cap} => Lambda <= 27/10^24):")
    print(f"      sc3_min*{E3_min} = {sc3_min*E3_min} < q43 | sc3_cap*{E3_cap} = {sc3_cap*E3_cap} < q43")
    print(f"      (p44,q44) < theta < (p43,q43) => K >= q43 + q44 = {K_final} > 2^72 = {L72}!")
    print(f"      50-digit c3 = {c3} (margin {c3/(27*10**26):.2f}x) [VERIFIED=True!]")
    print(f"    STEP 4 (15-line pure-log2 kill vs PostRhinMCycles.mCycle_K_log_master_rhin at L = 2^72):")
    print(f"      2^72*(log3-log2) >= {float(lhs_72):.4e} > ((1584963/10^6)^91-1)*(5048/5)*log2 = {float(rhs_72_base):.4e} "
          f"(margin {float(lhs_72/rhs_72_base):.3f}x, slope margin {float(lhs_72/rhs_72_slope):.1f}x) [VERIFIED=True!]")

    # [1B] Exact 1-step m <= 77 witness + cleaned-up 3-step unconditional m <= 18 witness at n_min >= 1,179,649!
    print("\n[1B] Clean Companion Theorems (1-Step m <= 77 at 2^71 & 3-Step Unconditional m <= 18 at 1,179,649):")
    ku77 = K_upper_postrhin(77)
    L62 = 1 << 62
    assert q37 > L62 and 77 < (1 << 7)
    lhs_62 = L62 * log3m2_lo
    rhs_62_base = (b_hi ** 77 - 1) * Fraction(45 * 10 + 7 * 10 + 133 * 62, 10) * log2_hi
    assert rhs_62_base < lhs_62
    print(f"  1-step m <= 77 at Barina 2^71: Step 0 ALONE gives K >= q37 = {q37} > 2^62 = {L62}!")
    print(f"    Pure-log2 kill at L=2^62: LHS={float(lhs_62):.4e} > RHS={float(rhs_62_base):.4e} "
          f"(margin {float(lhs_62/rhs_62_base):.3f}x, vs K_upper(77)={ku77:.4e}) [VERIFIED=True!]")
    ku18 = K_upper_postrhin(18)
    print(f"  3-step unconditional m <= 18 at Eliahou n_min >= 1,179,649 (K >= 3,631) via PostRhinMCycles (K_upper(18) = {ku18:.4e}):")
    _, st18 = run_sdw_bootstrap(18, 1179649, 3631, ku18, convs, ln2, ln3)
    for idx_s, s in enumerate(st18):
        print(f"    step {idx_s+1}: {s[0]}(sc<={s[1]}, X_cap={s[3]:.2e}) Lambda<{float(s[4]):.3e} => K={s[5]:.3e} -> {s[6]:.3e}")

    # [1C] Parametric Barina Ladder: 2^60, 2^68, 2^71, 2^75, 2^80, 2^100!
    print("\n[1C] EXACT PARAMETRIC BARINA LADDER (PostRhinMCycles 13.3, 1e-13 + DeepMCycles Arc-Partition + Minimal CF):")
    print("  Threshold | Benchmark             | 1-step | Full Boot | K_upper(M) | min q_kill | CF idx | digs | 50-dig exact?")
    print("  " + "-" * 112)
    ladder = [
        ("2^60", 1 << 60, "Simons-de Weger 2005"),
        ("2^68", 1 << 68, "Barina 2020 (2^68)"),
        ("2^71", 1 << 71, "Barina 2025/Hercher"),
        ("2^75", 1 << 75, "Future 2^75"),
        ("2^80", 1 << 80, "Future 2^80"),
        ("2^100", 1 << 100, "Hypothetical 2^100"),
    ]
    for lbl, Xb, note in ladder:
        m_1s = 0
        m_bt = 0
        best_steps = []
        m_hi = int(math.log(Xb) / math.log(ALPHA)) + 25
        m_lo = max(1, m_hi - 55)
        for m_try in range(m_lo, m_hi + 1):
            ku = K_upper_postrhin(m_try)
            k1, _ = cf_K_lower_from_lambda(Decimal(m_try) / Decimal(Xb), convs, ln2, ln3, K_target=ku)
            kb, sts = run_sdw_bootstrap(m_try, Xb, 1, ku, convs, ln2, ln3)
            if k1 > ku:
                m_1s = m_try
            if kb > ku:
                m_bt = m_try
                best_steps = sts
        # Compute exact minimal convergent denominators used across ALL steps of m_bt and verify 50-digit cert!
        max_q_pair = 1
        max_n_idx = 0
        all_50dig_ok = True
        for st in best_steps:
            cert = st[7]
            if cert is not None:
                idx_e, p0, q0, _, p1, q1, _, lam_d = cert
                max_q_pair = max(max_q_pair, q0, q1)
                max_n_idx = max(max_n_idx, idx_e)
                # Test exact 50-digit Log23CF certification on this step!
                c50 = p1 * LOG2_NUM_LO - q1 * LOG3_NUM_HI
                low50 = (p0 * LOG2_NUM_HI <= q0 * LOG3_NUM_LO)
                gap50 = (c50 > 0) and (Decimal(c50) / Decimal(SCALE_50) > lam_d)
                if not (low50 and gap50):
                    all_50dig_ok = False
        # Required decimal digits D of log 2, log 3 to certify p1*ln2 - q1*ln3 > lam:
        # truncation error is (p1 + q1) * 10^{-D}, must be < (gap - lam) => D >= ceil(log10((p1+q1)/(gap-lam))) + 1.
        digs = 1
        for st in best_steps:
            cert = st[7]
            if cert is not None:
                _, p0, q0, _, p1, q1, gap_o, lam_d = cert
                slack = gap_o - lam_d
                d_gap = int((Decimal(p1 + q1) / slack).log10()) + 1
                gap_e = Decimal(q0) * ln3 - Decimal(p0) * ln2
                d_low = int((Decimal(p0 + q0) / gap_e).log10()) + 1
                digs = max(digs, d_gap, d_low)
        print(f"  {lbl:9s} | {note:21s} | m <={m_1s:3d} |  m <= {m_bt:3d} | {K_upper_postrhin(m_bt):10.3e} | "
              f"{max_q_pair:10.3e} |  n={max_n_idx:2d}  | ~{digs:3d} |   {'YES (50d)!' if all_50dig_ok else 'needs >50d'}")

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: Collatz Levy First & Second Arcsine Laws
# =============================================================================

def arcsine_cdf(u):
    u = np.clip(np.asarray(u, dtype=np.float64), 0.0, 1.0)
    return (2.0 / math.pi) * np.arcsin(np.sqrt(u))


def ks_distance(samples, cdf_fn):
    s = np.sort(samples)
    n = s.size
    ecdf_hi = np.arange(1, n + 1, dtype=np.float64) / n
    ecdf_lo = np.arange(0, n, dtype=np.float64) / n
    fcdf = cdf_fn(s)
    return float(max(np.max(np.abs(ecdf_hi - fcdf)), np.max(np.abs(ecdf_lo - fcdf))))


def simulate_syracuse_paths(X, n_samples, m_steps, seed=12345):
    rng = np.random.default_rng(seed)
    n_odd = (X + 1) // 2
    k_idx = rng.integers(0, n_odd, size=n_samples, dtype=np.int64)
    N0 = (2 * k_idx + 1).astype(np.uint64)
    log_N0 = np.log(N0.astype(np.float64))
    log_ratios = np.zeros((n_samples, m_steps + 1), dtype=np.float64)
    cum_v2 = np.zeros((n_samples, m_steps + 1), dtype=np.int32)
    cur = N0.copy()
    ov = np.zeros(n_samples, dtype=bool)
    big_cur = {}
    SAFE = np.uint64(1 << 61)
    for j in range(1, m_steps + 1):
        nb = (~ov) & (cur >= SAFE)
        if np.any(nb):
            for ix in np.nonzero(nb)[0]:
                big_cur[int(ix)] = int(cur[ix])
                ov[ix] = True
                cur[ix] = np.uint64(1)
        u = cur * np.uint64(3) + np.uint64(1)
        v2 = np.zeros(n_samples, dtype=np.int32)
        tmp = u
        while True:
            ev = (tmp & np.uint64(1)) == 0
            if not np.any(ev):
                break
            v2 += ev
            tmp = np.where(ev, tmp >> np.uint64(1), tmp)
        cur = tmp
        if big_cur:
            for ix, val in list(big_cur.items()):
                upy = 3 * val + 1
                tz = (upy & -upy).bit_length() - 1
                val_new = upy >> tz
                big_cur[ix] = val_new
                v2[ix] = tz
                log_ratios[ix, j] = math.log(val_new) - log_N0[ix]
        cum_v2[:, j] = cum_v2[:, j - 1] + v2
        fast = ~ov
        log_ratios[fast, j] = np.log(cur[fast].astype(np.float64)) - log_N0[fast]
    return log_ratios, cum_v2


def part2_arcsine():
    print("\n" + "=" * 104)
    print("PART 2: COLLATZ LEVY FIRST & SECOND ARCSINE LAWS + SPARRE ANDERSEN / ZERO-SMOOTHING PROOF AUDIT")
    print("=" * 104)
    t0 = time.time()

    # [2A] Syracuse L_m (occupation time), T_m^{max} (peak time), & T_m^{zero} (last zero) vs (2/pi)*arcsin(sqrt(u))
    Xs = [("10^6", 10 ** 6), ("10^7", 10 ** 7), ("2^40", 1 << 40), ("2^50", 1 << 50)]
    cs = [1.0, 2.0, 2.5]
    N_SAMP = 80000
    cache = {}
    for lbl, X in Xs:
        logX = math.log(X)
        m_max = int(math.floor(2.5 * logX))
        lr, cv = simulate_syracuse_paths(X, N_SAMP, m_max, seed=395 + len(cache) * 71)
        cache[lbl] = (X, logX, lr, cv)

    print(f"\n[2A] Syracuse Levy First (L_m), Second (T_m^max), & Third (T_m^zero) Arcsine Laws (N = {N_SAMP:,}):")
    for c in cs:
        print(f"\n  --- c = {c:.1f} ---")
        print("    X     |  m  | KS(L_m log) | KS(L_m wrd) | KS(T^max log) | KS(T^max wrd) | KS(T^zero) | E[L_m] | E[T^max]")
        for lbl, X in Xs:
            _, logX, lr, cv = cache[lbl]
            m = int(math.floor(c * logX))
            j_idx = np.arange(m + 1, dtype=np.float64)
            # Detrended log process D_j = log(S^j(n)/n) + j*log(4/3) and word process W_j = 2*j - S_j
            D = lr[:, :m + 1] + j_idx[None, :] * LOG43
            W = 2.0 * j_idx[None, :] - cv[:, :m + 1]

            # 1st Arcsine: occupation fraction L_m = (1/m) * |{1 <= j <= m : D_j > 0}|
            L_log = np.mean(D[:, 1:] > 0.0, axis=1)
            # For word W (integer-valued!), half-weight ties W_j == 0 OR strict > 0 (report strict > 0 to show discrete tie shift!)
            L_wrd = np.mean(W[:, 1:] > 0.0, axis=1)
            # 2nd Arcsine: peak time T_m^{max} = argmax_{0 <= j <= m} D_j / m
            T_log = np.argmax(D, axis=1).astype(np.float64) / m
            T_wrd = np.argmax(W, axis=1).astype(np.float64) / m
            # 3rd Arcsine: last sign-change / zero crossing (last j in 0..m where sign(D_j) != sign(D_{j-1}) or D_j == 0)
            sgn = (D > 0.0)
            cross = np.zeros_like(sgn)
            cross[:, 0] = True
            cross[:, 1:] = (sgn[:, 1:] != sgn[:, :-1])
            # Last True index along axis 1
            last_z = (m - np.argmax(cross[:, ::-1], axis=1)).astype(np.float64) / m

            print(f"    {lbl:5s} | {m:3d} |   {ks_distance(L_log, arcsine_cdf):8.5f}  |   {ks_distance(L_wrd, arcsine_cdf):8.5f}  | "
                  f"    {ks_distance(T_log, arcsine_cdf):8.5f}  |     {ks_distance(T_wrd, arcsine_cdf):8.5f}  |  {ks_distance(last_z, arcsine_cdf):8.5f}  | "
                  f"{float(np.mean(L_log)):6.4f} |  {float(np.mean(T_log)):6.4f}")

    # Quantile CDF comparison + +eps_j discrete tie-breaking diagnostic at X = 2^50, c = 2.0
    _, logX, lr, cv50 = cache["2^50"]
    m50 = int(math.floor(2.0 * logX))
    j_idx = np.arange(m50 + 1, dtype=np.float64)
    D50 = lr[:, :m50 + 1] + j_idx[None, :] * LOG43
    W50 = 2.0 * j_idx[None, :] - cv50[:, :m50 + 1]
    L50 = np.mean(D50[:, 1:] > 0.0, axis=1)
    L50_wge = np.mean(W50[:, 1:] >= 0.0, axis=1)
    L50_wgt = np.mean(W50[:, 1:] > 0.0, axis=1)
    L50_wsym = np.mean((W50[:, 1:] > 0.0) + 0.5 * (W50[:, 1:] == 0.0), axis=1)
    T50 = np.argmax(D50, axis=1).astype(np.float64) / m50
    T50_wfirst = np.argmax(W50, axis=1).astype(np.float64) / m50
    T50_wlast = (m50 - np.argmax(W50[:, ::-1], axis=1)).astype(np.float64) / m50
    print(f"\n  Exact Arcsine CDF comparison at X = 2^50, c = 2.0 (m = {m50}, N = {N_SAMP:,}):")
    print("      u   | P(L_m<=u) | P(T^max<=u) | P(L_sym<=u) | (2/pi)arcsin(sqrt u) | err(L_m) | err(L_sym)")
    for u in [0.05, 0.10, 0.25, 0.50, 0.75, 0.90, 0.95]:
        pl = float(np.mean(L50 <= u))
        pt = float(np.mean(T50 <= u))
        ps = float(np.mean(L50_wsym <= u))
        th = float(arcsine_cdf(u))
        print(f"    {u:5.2f} |  {pl:7.4f}  |   {pt:7.4f}   |   {ps:7.4f}   |        {th:7.4f}       | {pl-th:+8.4f} |  {ps-th:+8.4f}")

    # Explicit +eps_j discrete tie-breaking diagnostic & pure i.i.d. (2 - Geom(1/2)) O(m^{-1/2}) decay!
    print(f"\n  +eps_j Discrete Tie-Breaking Diagnostic at X = 2^50, m = {m50} (D_j = W_j*log2 + eps_j, eps_j > 0 strictly increasing!):")
    print(f"    L_m(D > 0) vs L_m(W >= 0): exact_match_rate = {float(np.mean(L50 == L50_wge)):.6f} "
          f"(KS={ks_distance(L50, arcsine_cdf):.5f} vs {ks_distance(L50_wge, arcsine_cdf):.5f}, E={float(np.mean(L50)):.4f})")
    print(f"    L_m(W > 0) vs L_m_sym(W):  KS(W>0)={ks_distance(L50_wgt, arcsine_cdf):.5f} (E={float(np.mean(L50_wgt)):.4f}) | "
          f"KS(W_sym)={ks_distance(L50_wsym, arcsine_cdf):.5f} (E={float(np.mean(L50_wsym)):.4f})")
    print(f"    T^max(D) vs T^max_last(W): exact_match_rate = {float(np.mean(T50 == T50_wlast)):.6f} "
          f"(KS_last={ks_distance(T50_wlast, arcsine_cdf):.5f} vs KS_first={ks_distance(T50_wfirst, arcsine_cdf):.5f})")
    rng_iid = np.random.default_rng(91395)
    iid_parts = []
    for m_iid in [69, 250, 1000]:
        G = rng_iid.geometric(0.5, size=(40000, m_iid))
        W_iid = np.cumsum(2 - G, axis=1)
        l_ge = np.mean(W_iid >= 0, axis=1)
        l_gt = np.mean(W_iid > 0, axis=1)
        l_sy = np.mean((W_iid > 0) + 0.5 * (W_iid == 0), axis=1)
        iid_parts.append(
            f"m={m_iid:4d}: KS(>=0)={ks_distance(l_ge, arcsine_cdf):.4f}, KS(>0)={ks_distance(l_gt, arcsine_cdf):.4f}, "
            f"KS(sym)={ks_distance(l_sy, arcsine_cdf):.4f}, E[>=0]={float(np.mean(l_ge)):.4f}"
        )
    print("    Pure i.i.d. (2 - Geom(1/2)) O(m^{-1/2}) decay (N = 40,000):")
    for line_i in iid_parts:
        print("      " + line_i)

    # [2B] Exact Sparre Andersen Finite-K Binomial Arcsine Convergence & Feller Bijection Verification!
    print("\n[2B] Exact Sparre Andersen Finite-K Binomial Arcsine Law u_{2j}*u_{2(K-j)} & Feller Bijection:")
    print("   K  | sup_u |F_K(u) - (2/pi)arcsin(sqrt u)| | sqrt(K) * err | sum_j u_{2j} u_{2(K-j)}")
    for K in [8, 16, 32, 64, 128, 256]:
        # Compute u_{2j} = C(2j, j) * 4^{-j} via exact stable recursion u_0 = 1, u_{2j} = u_{2(j-1)} * (2j - 1) / (2j)
        u_arr = np.empty(K + 1, dtype=np.float64)
        u_arr[0] = 1.0
        for j in range(1, K + 1):
            u_arr[j] = u_arr[j - 1] * (2 * j - 1) / (2 * j)
        pmf = u_arr * u_arr[::-1]
        cdf_d = np.cumsum(pmf)
        # Exact sup_u |F_K(u) - arcsine_cdf(u)| over jump points u = j / K (left and right limits!)
        us = np.arange(K + 1, dtype=np.float64) / K
        f_th = arcsine_cdf(us)
        cdf_lo = np.concatenate([[0.0], cdf_d[:-1]])
        err = float(max(np.max(np.abs(cdf_d - f_th)), np.max(np.abs(cdf_lo - f_th))))
        print(f"  {K:3d} |               {err:10.6f}             |    {math.sqrt(K)*err:8.4f}   |     {float(np.sum(pmf)):.12f}")

    # Exhaustive verification of Feller's combinatorial bijection on ALL 2^16 = 65,536 paths (K = 8, 2K = 16)!
    K_f = 8
    N_f = 2 * K_f  # 16
    bits = ((np.arange(1 << N_f, dtype=np.uint32)[:, None] >> np.arange(N_f, dtype=np.uint32)[None, :]) & 1).astype(np.int8)
    W_f = np.concatenate([np.zeros((1 << N_f, 1), dtype=np.int16), np.cumsum(2 * bits - 1, axis=1, dtype=np.int16)], axis=1)
    # Positive edges: step i in 1..2K is on positive side iff W_i > 0 or (W_i == 0 and W_{i-1} > 0)
    pos_edges = np.sum((W_f[:, 1:] > 0) | ((W_f[:, 1:] == 0) & (W_f[:, :-1] > 0)), axis=1)
    # Last zero visit: max {i in 0..2K : W_i == 0}
    last_zero = N_f - np.argmax((W_f[:, ::-1] == 0), axis=1)
    feller_occ_ok = True
    feller_zero_ok = True
    for j in range(K_f + 1):
        expected_cnt = math.comb(2 * j, j) * math.comb(2 * (K_f - j), K_f - j)
        if int(np.sum(pos_edges == 2 * j)) != expected_cnt:
            feller_occ_ok = False
        if int(np.sum(last_zero == 2 * j)) != expected_cnt:
            feller_zero_ok = False
    print(f"  Exhaustive Feller bijection on ALL 2^{N_f} = {1<<N_f:,} paths (all j = 0..{K_f}):")
    print(f"    #{{pos_edges = 2j}} == C(2j,j)*C(2(K-j),K-j): EXACT MATCH = {feller_occ_ok}!")
    print(f"    #{{last_zero = 2j}} == C(2j,j)*C(2(K-j),K-j): EXACT MATCH = {feller_zero_ok}!")

    # [2C] Zero-Smoothing Proof-Architecture Verification (IsCoordInterval for N_K & 2-Block Ratio for T^max) + Grid Error
    print("\n[2C] Zero-Smoothing Lean Proof Architecture Verification (IsCoordInterval & 2-Block Half-Normal Ratio):")
    rng = np.random.default_rng(2026395)
    K_chk = 8
    N_mc = 100000
    Z = rng.normal(0.0, 1.0, size=(N_mc, K_chk))
    S = np.cumsum(Z, axis=1)  # S_1..S_K (S_0 = 0)
    S_full = np.concatenate([np.zeros((N_mc, 1)), S], axis=1)

    # 1. Verify {N_K(Z) <= j} is an EXACT single half-line Z_r <= u_r(Z_{-r}) for EVERY r in 0..K-1, j = 3!
    j_thr = 3
    N_K_val = np.sum(S > 0.0, axis=1)
    ev_NK = (N_K_val <= j_thr)
    mism_NK = 0
    for r in range(K_chk):
        pre_cnt = np.zeros(N_mc, dtype=np.int32) if r == 0 else np.sum(S[:, :r] > 0.0, axis=1)
        # For i >= r, S_i > 0 <=> Z_r > -(S_i - Z_r). Let thresholds th_i = -(S_i - Z_r), sorted ascending!
        # Count of i >= r with Z_r > th_i is <= (j_thr - pre_cnt) <=> Z_r <= (rem)-th smallest th_i (0-indexed)!
        ths = np.sort(-(S[:, r:] - Z[:, r:r + 1]), axis=1)  # shape (N_mc, K_chk - r)
        rem = j_thr - pre_cnt  # allowed positives among i >= r
        n_post = K_chk - r
        ok_r = np.where(
            rem < 0, False,
            np.where(
                rem >= n_post, True,
                Z[:, r] <= ths[np.arange(N_mc), np.clip(rem, 0, n_post - 1)]
            )
        )
        mism_NK += int(np.sum(ok_r != ev_NK))

    # 2. Verify {argmax_{0 <= i <= K} S_i <= j} <=> U >= V (2-block independent!) AND IsCoordInterval in every Z_r!
    ev_T = (np.argmax(S_full, axis=1) <= j_thr)
    # 2-block decomposition: U = max_{0 <= i <= j} (S_i - S_j), V = max_{j < i <= K} (S_i - S_j) (note S_i <= S_j for j < i => U >= V!)
    U_blk = np.max(S_full[:, :j_thr + 1] - S_full[:, j_thr:j_thr + 1], axis=1)
    V_blk = np.max(S_full[:, j_thr + 1:] - S_full[:, j_thr:j_thr + 1], axis=1)
    mism_2blk = int(np.sum((U_blk >= V_blk) != ev_T))
    # Also check IsCoordInterval for argmax <= j_thr:
    #   For r < j_thr: Z_r shifts S_i for ALL i > r; notice S_i - S_j is invariant for i >= j, and shifts by -Z_r for i <= r!
    #   Wait: for r <= j_thr - 1 (i.e. Z_{r+1} in 1-indexed): U_blk = max( max_{0<=i<=r}(S_i - S_j), max_{r<i<=j}(S_i - S_j) ).
    #   Wait: S_i - S_j = -(Z_{i+1} + ... + Z_j) contains -Z_{r+1} for i <= r, so U_blk is MONOTONE DECREASING in Z_{r+1},
    #   hence U_blk >= V_blk is a SINGLE HALF-LINE Z_{r+1} <= u(Z_{-})!
    #   And for r >= j_thr (i.e. Z_{r+1} in 1-indexed): V_blk is MONOTONE INCREASING in Z_{r+1},
    #   hence U_blk >= V_blk is ALSO a SINGLE HALF-LINE Z_{r+1} <= u(Z_{-})!
    mism_T_int = 0
    for r in range(K_chk):
        if r < j_thr:
            # S_i - S_j for i <= r has -Z_r; for r < i <= j has no Z_r
            U_noZ = np.max(S_full[:, r + 1:j_thr + 1] - S_full[:, j_thr:j_thr + 1], axis=1)
            # For i <= r: S_i - S_j = -Z_r + (S_i - S_j + Z_r)
            U_withZ_base = np.max(S_full[:, :r + 1] - S_full[:, j_thr:j_thr + 1] + Z[:, r:r + 1], axis=1)
            # Need max(U_noZ, U_withZ_base - Z_r) >= V_blk <=> (U_noZ >= V_blk) OR (Z_r <= U_withZ_base - V_blk)!
            ok_t = (U_noZ >= V_blk) | (Z[:, r] <= U_withZ_base - V_blk)
        else:
            # For r >= j_thr: U_blk independent of Z_r; V_blk = max(V_pre, Z_r + V_post_base)
            V_pre = np.full(N_mc, -1e300) if r == j_thr else np.max(S_full[:, j_thr + 1:r + 1] - S_full[:, j_thr:j_thr + 1], axis=1)
            V_post_base = np.max(S_full[:, r + 1:] - S_full[:, j_thr:j_thr + 1] - Z[:, r:r + 1], axis=1)
            ok_t = (U_blk >= V_pre) & (Z[:, r] <= U_blk - V_post_base)
        mism_T_int += int(np.sum(ok_t != ev_T))

    print(f"  1. {{N_K(Z) <= {j_thr}}} <=> single half-line Z_r <= u_r(Z_{{-r}}) (100k x K={K_chk}): mismatches = {mism_NK}!")
    print(f"  2. {{argmax S_i <= {j_thr}}} <=> 2-block independent U >= V (100k draws):      mismatches = {mism_2blk}!")
    print(f"  3. {{argmax S_i <= {j_thr}}} <=> single half-line Z_r <= u_r(Z_{{-r}}) (100k x K={K_chk}): mismatches = {mism_T_int}!")

    # 3. Empirical grid discretization error E[|L_m - (1/K) N_K|] at X = 2^50, c = 2.0
    print(f"\n  Empirical grid-bridge error E[|L_m - (1/K) N_K|] at X = 2^50, c = 2.0 (m = {m50}):")
    grid_parts = []
    for K_g in [4, 8, 16, 32]:
        idx_g = [int(round(r * m50 / K_g)) for r in range(1, K_g + 1)]
        N_Kg = np.mean(D50[:, idx_g] > 0.0, axis=1)
        grid_parts.append(f"K={K_g:2d}: E|L-N_K/K|={float(np.mean(np.abs(L50 - N_Kg))):.4f} (KS(N_K/K)={ks_distance(N_Kg, arcsine_cdf):.4f})")
    print("    " + " | ".join(grid_parts[:2]))
    print("    " + " | ".join(grid_parts[2:]))

    # [2D] Compressed (T^m) & Standard (C^m) Collatz First & Second Arcsine Laws!
    print("\n[2D] Compressed (T^m, c_T=4.0) & Standard (C^m, c_C=6.0) Collatz Arcsine Laws vs (2/pi)*arcsin(sqrt(u)):")
    Xs_2d = [("10^7", 10 ** 7), ("2^40", 1 << 40), ("2^50", 1 << 50)]
    N_2d = 60000
    SAFE = np.uint64(1 << 61)
    for map_lbl, c_map, mu_map, is_comp in [
        ("Compressed T^m", 4.0, 0.5 * LOG43, True),
        ("Standard   C^m", 6.0, LOG43 / 3.0, False),
    ]:
        print(f"\n  --- {map_lbl} (c = {c_map:.1f}, drift = -{mu_map:.5f}) ---")
        print("    X     |  m   | KS(L_m)  | KS(T^max) | E[L_m] | E[T^max]")
        for ix, (lbl, X) in enumerate(Xs_2d):
            rng2 = np.random.default_rng(7000 + (0 if is_comp else 100) + ix)
            m_st = int(math.floor(c_map * math.log(X)))
            N0 = rng2.integers(1, X + 1, size=N_2d, dtype=np.int64).astype(np.uint64)
            log_N0 = np.log(N0.astype(np.float64))
            cur = N0.copy()
            ov = np.zeros(N_2d, dtype=bool)
            big = {}
            pos_cnt = np.zeros(N_2d, dtype=np.int32)
            max_val = np.zeros(N_2d, dtype=np.float64)
            argmax_j = np.zeros(N_2d, dtype=np.int32)
            for j in range(1, m_st + 1):
                nb = (~ov) & (cur >= SAFE)
                if np.any(nb):
                    for k_i in np.nonzero(nb)[0]:
                        big[int(k_i)] = int(cur[k_i]); ov[k_i] = True; cur[k_i] = np.uint64(2)
                odd = (cur & np.uint64(1)) == 1
                if is_comp:
                    cur = np.where(odd, (cur * np.uint64(3) + np.uint64(1)) >> np.uint64(1), cur >> np.uint64(1))
                else:
                    cur = np.where(odd, cur * np.uint64(3) + np.uint64(1), cur >> np.uint64(1))
                lc = np.log(cur.astype(np.float64))
                if big:
                    for k_i, val in list(big.items()):
                        if is_comp:
                            val = ((3 * val + 1) >> 1) if (val & 1) else (val >> 1)
                        else:
                            val = (3 * val + 1) if (val & 1) else (val >> 1)
                        big[k_i] = val; lc[k_i] = math.log(val)
                D_j = lc - log_N0 + j * mu_map
                pos_cnt += (D_j > 0.0)
                better = D_j > max_val
                max_val = np.where(better, D_j, max_val)
                argmax_j = np.where(better, j, argmax_j)
            Lm = pos_cnt.astype(np.float64) / m_st
            Tm = argmax_j.astype(np.float64) / m_st
            print(f"    {lbl:5s} | {m_st:4d} | {ks_distance(Lm, arcsine_cdf):8.5f} |  {ks_distance(Tm, arcsine_cdf):8.5f} | "
                  f"{float(np.mean(Lm)):6.4f} |  {float(np.mean(Tm)):6.4f}")

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report X Probe: Hercher91MCycles.lean Blueprint & Collatz Levy Arcsine Laws (#395)")
    print("=" * 104)
    part1_hercher91()
    part2_arcsine()
    print("\n" + "=" * 104)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 104)
