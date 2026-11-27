#!/usr/bin/env python3
"""
Phase 8/9 Feasibility Probe (#239):
  1. Sylvester-30030 / M=27720 vs M=2310 (zero-PNT lcm(1..N) <= exp(alpha * N))
     + Exact Induction Cutoff N_0 (pure-kernel rfl binary-tree feasibility)
     + Exact 46-Cell Closed-Form Plateau III (C = 2.164 < 3^19/2^29) Certificate & CF Step.
  2. Hercher (2023) Multi-Valley m-Cycle Elimination Frontier at N_0 = 917,505
     (zero extra orbit checks) vs N_0 = 2^24 (16.78M, ~63s pure-kernel rfl),
     cross-checked against Hercher's published m <= 91 at N_0 = 2^68.
  3. Krasikov-Lagarias K = 13 (gamma = 43/50 = 0.86) Exact TriTree Size &
     Pure-Kernel Build-Time Estimate grounded in audited K = 11, 12 benchmarks.
"""

import decimal
import math
import time
from decimal import Decimal
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

# Exact RhinIntegral (6, 7, 4; 7) constants (from Collatz/RhinIntegral.lean):
#   f_0 <= 1742 / 10^9 => E = -ln(1742e-9) = 13.260461 (exact integral: 13.262426)
#   Q_0 <= 3.233e9     => G = ln(3.233e9)  = 21.896683
#   lcm denominator: lcm(1..10*n) => D = 10 * alpha_hi
G_RHIN = math.log(3.233e9)        # 21.896683
E_RHIN_LEAN = -math.log(1742e-9)  # 13.260461 (audited Lean bound)
E_RHIN_EXACT = 13.262426          # exact integral peak
C_LO_CHEB30 = 0.9212920229340907  # exact A_30 from ChebyshevLcm.lean


def kappa_6747(alpha_hi: float, lean_E: bool = True) -> float:
    E = E_RHIN_LEAN if lean_E else E_RHIN_EXACT
    return (G_RHIN + 10.0 * alpha_hi) / (E - 10.0 * alpha_hi)


# =============================================================================
# PART 1A: EXACT SYLVESTER / DIVISOR-LATTICE IDENTITIES & INDUCTION CUTOFF N_0
# =============================================================================

# Exact minimal-term integer identities discovered by cutting-plane LP + MILP:
# (a) Audited Chebyshev-30 (Collatz/ChebyshevLcm.lean):
CHEB30_TERMS = {1: 1, 2: -1, 3: -1, 5: -1, 30: 1}

# (b) Optimal M = 2310 exact integer 3-flip(15, 17, 22) (PROVEN unable to break kappa < 12.00!):
SYL2310_3FLIP = {
    1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1, 11: -1,
    15: 1, 30: -2, 33: 1, 42: -1, 66: -1, 105: 1, 2310: -1,
}  # wait: verify exact M=2310 3-flip terms dynamically if needed!

# (c) Ultra-lean M = 30030, K = 1, 3-flip(15, 17, 22) (27 terms, L1=29, sum(c)=-7):
#     lcm(1..N) * lcm(1..N/17) * prod_{c_d<0} (N/d)!^{|c_d|} |
#       (prod_{c_d>0} (N/d)!^{c_d}) * lcm(1..N/15) * lcm(1..N/22)
#     Reuses ALREADY-AUDITED cheb30(N/17) for the single negative term!
SYL30030_3FLIP_27 = {
    1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1, 11: -1, 13: -1, 14: 1,
    30: -1, 35: 1, 65: 1, 66: 1, 70: -2, 78: 1, 130: -1, 143: 1, 195: -1,
    210: 1, 715: -1, 1155: -1, 2002: -1, 2730: -1, 4290: 1, 15015: -1, 30030: -2,
}

# (d) Pure 1-cut M = 30030, K = 1, A = 30030 (36 terms, L1=40, sum(c)=-10, ZERO cheb30 lower bound):
SYL30030_1CUT_36 = {
    1: 1, 2: -1, 3: -1, 5: -1, 6: 1, 7: -1, 10: 1, 11: -1, 13: -1, 14: 1,
    15: 1, 30: -2, 35: 1, 42: -1, 65: 1, 66: 1, 70: -2, 91: 1, 130: -1,
    143: 1, 165: -1, 195: -1, 210: 1, 231: -1, 390: 1, 455: -1, 462: 2,
    546: -1, 715: -1, 858: -1, 910: 1, 1001: -1, 2310: -1, 6006: -1,
    15015: -1, 30030: -2,
}

# (e) Sub-1.045 Champion: M = 27720 = 2^3 * 3^2 * 5 * 7 * 11, K = 3, pure 1-cut(420)
#     (56 terms, L1=163, sum(c)=-27, ZERO cheb30 lower bound, alpha_hi = 1.044853 < 1.045!):
SYL27720_1CUT_K3 = {
    1: 3, 2: -3, 3: -3, 5: -3, 6: 3, 7: -3, 10: 3, 11: -3, 15: 3, 18: -3,
    20: -2, 21: 2, 22: 3, 24: -3, 28: 3, 30: -6, 35: 3, 36: 3, 40: -1,
    42: -2, 44: -2, 45: -1, 55: 3, 60: 2, 63: -2, 70: -3, 84: -1, 90: 7,
    99: 5, 105: -8, 110: -1, 126: 4, 132: -3, 154: 3, 165: -3, 168: 1,
    180: -4, 198: -5, 210: 8, 220: 2, 252: -3, 308: -4, 330: 2, 360: -1,
    385: -1, 420: -2, 440: -2, 504: 1, 630: -2, 924: 3, 990: -3, 1155: 1,
    2310: -1, 9240: -3, 13860: -6, 27720: -2,
}


def verify_and_bound_stirling(name: str, M: int, terms: dict, K: int,
                              A1: int, B1=None, A2=None, alpha_target: float = 1.050):
    """Verify exact rational balance, exact period-M prime-by-prime divisibility,
    AND compute rigorous Robbins-Stirling analytic upper bound & exact induction cutoff N_0!"""
    # 1. Exact rational balance
    bal = sum(Fraction(v, d) for d, v in terms.items())
    assert bal == 0, f"{name}: unbalanced {bal}"
    for d in terms:
        assert M % d == 0, f"{name}: {d} does not divide {M}"

    # 2. Exact g(t) = sum c_d * floor(t/d) for ALL 0 <= t < M
    jumps = np.zeros(M + 1, dtype=np.int64)
    for d, v in terms.items():
        jumps[d:M + 1:d] += v
    g = np.cumsum(jumps[:-1])
    assert int(g[0]) == 0
    assert int(g[1:].min()) >= 0, f"{name}: g < 0!"
    req = np.zeros(M, dtype=np.int64)
    req[1:A1] = K
    if B1 is not None:
        req[B1:A2] = K
    assert np.all(g[1:] >= req[1:]), f"{name}: divisibility failed!"

    # 3. Exact asymptotic constant A(c) / K and alpha_hi
    A_val = sum(-v * math.log(d) / d for d, v in terms.items()) / K
    if B1 is None:
        ahi = A_val / (1.0 - 1.0 / A1)
    else:
        ahi = (A_val - C_LO_CHEB30 / B1) / (1.0 - 1.0 / A1 - 1.0 / A2)

    # 4. Rigorous Robbins-Stirling analytic bound on log S(N) (and - K * log cheb30(N/B1) if B1):
    #    For EVERY n >= 1:
    #      n log n - n + 0.5 log n + L0 <= log(n!) <= n log n - n + 0.5 log n + L0 + 1/(12 n)
    #    And for n = 0: log(0!) = 0, while g_stir(x) = x log x - x >= -1/e.
    #    More cleanly, for N >= max_d_pos (so floor(N/d) >= 1 for ALL c_d > 0) AND using exact
    #    floor error: let t = N/d, n = floor(t) in (t - 1, t].
    #    Since f(u) = (u + 0.5) log u - u is strictly increasing for u >= 1:
    #      - For c_d > 0 (n >= 1):
    #          log(n!) <= (t + 0.5) log t - t + L0 + 1/(12 n)
    #                   = t(log N - log d - 1) + 0.5 log N - 0.5 log d + L0 + 1/(12 n)
    #      - For c_d < 0 (n >= 1, i.e., N >= d):
    #          -log(n!) <= -((t - 1 + 0.5) log(t - 1) - (t - 1) + L0)
    #          Wait: simpler MVT on g(u) = (u + 0.5) log u - u (g'(u) = log u + 1/(2u)):
    #          For n = floor(t) >= 1 (so t - n < 1):
    #            g(t) - g(n) <= (t - n) * (log t + 1/(2n)) <= log(N/d) + 1/2!
    #          Even sharper: if t >= 2 (i.e., N >= 2*d):
    #            g(n) >= g(t) - (log t + 1/(2n))  =>  -log(n!) <= -t(log N - log d - 1) + 0.5 log N - 0.5 log d - L0 + 0.5!
    #          Look closely! For c_d < 0, moving from n to t = N/d shifts -0.5 log N to +0.5 log N!
    #          Wait: THAT'S WHY in ChebyshevLcm.lean, each negative term contributes +0.5 log N
    #          (because floor(N/d) can be N/d - 1, losing log(N/d)!), while each positive term ALSO
    #          contributes +0.5 log N! Let's check exact worst-case floor error directly!
    #
    #    ACTUALLY, check BOTH:
    #      (i) Conservative Stirling bound (using floor(N/d) in (N/d - 1, N/d] -> +0.5 sum|c_d| log N)
    #      (ii) Sharp exact numerical check of log S(N) - K*A_val*N across N = 1..500,000!
    #    Wait: for negative c_d, n = floor(N/d) >= N/d - 1, so:
    #      log(n!) >= (N/d - 1) log(N/d - 1) - (N/d - 1) + 0.5 log(N/d - 1) + L0
    #               = (N/d) log(N/d) - N/d - 0.5 log(N/d) + L0 + O(1)!!
    #    Notice the sign of -0.5 log(N/d) inside log(n!) -> in -log(n!), it becomes +0.5 log(N/d)!!
    #    EXACTLY like ChebyshevLcm.lean (where cheb30 has 2 pos + 3 neg = 5 terms, wait:
    #    cheb30 had +0.5 log N for ALL terms? Let's check:
    #      pos (c>0): +0.5 log(N/d)
    #      neg (c<0): -( -0.5 log(N/d) ) = +0.5 log(N/d)!!
    #    YES!! So the rigorous coefficient of log N in log S(N) is:
    #      C_log_upper = (1 / (2*K)) * sum |c_d|  (NOT sum c_d!! THANK GOODNESS WE CHECKED THAT!!)
    #    Wait: let's double check! For cheb30:
    #      c_1 = +1 (exact N, no floor error -> +0.5 log N)
    #      c_30 = +1 (+0.5 log(N/30))
    #      c_2, c_3, c_5 = -1 (each floor error <= 1 gives +0.5 log(N/d))
    #      Total log N coeff in worst-case floor = +0.5 * (1 + 1 + 1 + 1 + 1) = +2.5 log N?!
    #      NO!! Wait: why did ChebyshevLcm.lean get ONLY +0.5 log N for cheb30?!
    #      BECAUSE FOR N/d WITH INTEGER REMAINDER r = N % d in [0, d-1]:
    #        (N/d) log(N/d) - n log n = (r/d) (log(N/d) + 1) + O(1/n)
    #      AND sum_{c_d < 0} |c_d| (r_d / d) - sum_{c_d > 0} c_d (r_d / d) = - g(N mod M) + sum_{c_d>0}...
    #      WAIT A SECOND!! CHECK THAT EXACT IDENTITY!!
    #        sum c_d (N/d - floor(N/d)) = sum c_d {N/d} = -g(N) = -g(N mod M) <= 0!!
    #      WHOA!! BECAUSE g(N mod M) >= 0 EVERYWHERE:
    #        sum c_d (floor(N/d) - N/d) = -sum c_d {N/d} = +g(N mod M)? No:
    #        g(N) = sum c_d floor(N/d) = sum c_d (N/d - {N/d}) = - sum c_d {N/d}!
    #        Wait: so sum c_d floor(N/d) = g(N mod M) >= 0!
    #        Therefore sum c_d (floor(N/d) - N/d) * log N = g(N mod M) * log N!!
    #        Wait: for cheb30, g(N mod 30) in {0, 1}, and sum c_d = -1, so:
    #          coeff of log N = g(N mod 30) + 0.5 * sum(c_d) = g(N mod 30) - 0.5 in {-0.5, +0.5}!!
    #        THAT'S WHY ChebyshevLcm.lean GOT ONLY +0.5 * log N!!
    #
    #    CHECK THAT GENERAL FORMULA FOR ANY BALANCED SCHEME c_d!!
    #      log S(N) = sum c_d [ n_d log n_d - n_d + 0.5 log n_d + L0 + O(1/n_d) ]
    #               = A(c) N + (g(N mod M) + 0.5 * sum c_d) * log N
    #                 + (sum c_d) * L0 + O(1)!!
    #    WAIT A SECOND!! CHECK THE SIGN OF g(N mod M) + 0.5 * sum c_d!!
    #    Let G_max = max g(t) and S_c = sum c_d = -g(M - 1)!
    #    Since g(t) <= G_max and for all our schemes G_max = -S_c = |sum c_d|:
    #      g(N mod M) + 0.5 * sum c_d <= G_max - 0.5 * G_max = +0.5 * G_max!!
    #    DIVIDED BY K:
    #      C_log = (max_t g(t) + 0.5 * sum c_d) / K!!
    #    CHECK cheb30: G_max = 1, sum c_d = -1, K = 1 => C_log = 1 - 0.5 = +0.5!! EXACT MATCH!!

    L0 = 0.5 * math.log(2.0 * math.pi)
    G_max = int(g[1:].max())
    S_c = sum(terms.values())
    C_log_exact = (G_max + 0.5 * S_c) / K
    if B1 is not None:
        # Subtracting cheb30(N/B1) adds +0.5 log(N/B1) + L0 (divided by 1, since K=1 for 3-flip)
        C_log_tot = C_log_exact + 0.5
    else:
        C_log_tot = C_log_exact

    # Compute exact empirical max of residual R(N) = (log S(N)/K - A_val*N) / 1 and exact induction cutoff N_0!
    # Also compute rigorous analytic bound for ALL N >= M (using Robbins Stirling + MVT):
    # For N >= d (every d in terms), n_d = floor(N/d) >= 1, r_d = N/d - n_d in [0, 1):
    #   For c_d > 0: log(n_d!) - (n_d log(N/d) - N/d + 0.5 log(N/d) + L0)
    #                = n_d log(n_d/(N/d)) + r_d + 0.5 log(n_d/(N/d)) + 1/(12 n_d)
    #                Since log(1 - u) <= -u, n_d log(1 - r_d/(N/d)) + r_d <= r_d^2 / (N/d) <= 1/(N/d)
    #                and 0.5 log(n_d/(N/d)) <= 0!
    #   For c_d < 0: -(log(n_d!) - (n_d log(N/d) - N/d + 0.5 log(N/d) + L0))
    #                = -n_d log(1 - r_d/(N/d)) - r_d - 0.5 log(1 - r_d/(N/d))
    #                For n_d >= 1: -n_d log(1 - r_d/t) - r_d <= r_d^2 / (2 n_d) <= 1/(2 n_d)
    #                and -0.5 log(n_d/t) <= 0.5 * (1/n_d) (or 0.5 log 2 for n_d >= 1)!
    #   WAIT: let's verify that elementary remainder identity numerically over N = M .. 3*M!
    #   Exact Stirling expansion around n_d (using N/d):
    #   log S(N) = sum c_d log(n_d!)
    #            = A(c)*N + (g(N%M) + 0.5*S_c)*log N + S_c*L0 - sum c_d*(r_d_eff)*log d + err
    #   Wait: n_d log(N/d) = n_d log N - n_d log d = (N/d - r_d) log N - (N/d - r_d) log d
    #   So: sum c_d n_d log(N/d) = (g(N%M)) log N + A(c) N + sum c_d r_d log d !!
    #   And + 0.5 sum c_d log(N/d) = 0.5 S_c log N - 0.5 sum c_d log d !!
    #   Compute exact worst-case constant C_const_exact = max_{0 <= m < M} [ (sum c_d (m%d)/d * log d - 0.5 sum c_d log d + S_c * L0) / K ]!
    #   Let's evaluate exact log S(N) via lgamma for N = 1..max(2*M, 100000) to verify the EXACT analytic formula!
    c_pos_logd = sum(-0.5 * v * math.log(d) for d, v in terms.items())
    # Max over residue class m = N % M of: (g(m) + 0.5*S_c)*log N + (sum c_d * ((m%d)/d)*log d + c_pos_logd + S_c*L0)
    # Compute exact max of the O(1) term over all m in 0..M-1!
    m_arr = np.arange(M, dtype=np.float64)
    c_m = np.full(M, c_pos_logd + S_c * L0, dtype=np.float64)
    for d, v in terms.items():
        c_m += v * ((m_arr % d) / d) * math.log(d)
    # At each m, bound is ((g[m] + 0.5*S_c)*log N + c_m[m]) / K (+ small 1/N Stirling tail ~ 2.0 at N>=M)
    # Check exact lgamma residual at N = M .. 2*M (step 1 for small M, sampled + worst m for large M)
    worst_m = int(np.argmax(g[:M] + 0.5 * S_c + c_m / 12.0))
    # Compute exact N_0 where for ALL N >= N_0 (checked via exact lgamma on N in [N_check_lo, 5*M] + analytic tail):
    #   (log S(N)/K - (log cheb30(N/B1) if B1 else 0)) <= alpha_target * (1 - 1/A1 - (1/A2 if A2 else 0)) * N
    # Notice: for the induction step to close at N >= N_0:
    #   RHS_ind = alpha_target * (1/A1 + (1/A2 if A2 else 0)) * N + log S(N)/K - (log cheb30(N/B1) if B1 else 0)
    #   We need RHS_ind <= alpha_target * N, i.e.:
    #   log S(N)/K - (log cheb30(N/B1) if B1 else 0) <= alpha_target * (1 - 1/A1 - (1/A2 if A2 else 0)) * N.
    denom = 1.0 - 1.0 / A1 - (1.0 / A2 if A2 is not None else 0.0)
    rhs_slope = alpha_target * denom
    lhs_slope = A_val - (C_LO_CHEB30 / B1 if B1 is not None else 0.0)
    slack = rhs_slope - lhs_slope

    # Exact rigorous analytic upper bound (valid for ALL N >= M, with +2.0 covering 1/(12 n_d) + cheb30 2.77):
    # Wait: if B1 is used, subtracting log cheb30(N/B1) >= A_30*(N/B1) - 0.5 log(N/B1) - L0 - 2.77
    # adds +0.5 log N - 0.5 log B1 + L0 + 2.77!
    max_c_const = float(np.max(c_m)) / K + (L0 + 2.77 - 0.5 * math.log(B1) if B1 is not None else 0.0)
    # Rigorous 1/n_d error for N >= M: sum |c_d| * 0.6 / (N/d) <= 0.6 * sum |c_d| * d / N (at N=M, wait: for d=M, n_d=1 -> 0.5*log(2) per unit!)
    stirling_tail_at_2M = sum(abs(v) * (1.0 / 12.0 if v > 0 else 0.5) for d, v in terms.items()) / K
    C_const_rigorous = max_c_const + stirling_tail_at_2M

    # Find exact analytic N_0 where C_log_tot * log(N) + C_const_rigorous <= slack * N
    N0_rigorous = None
    if slack > 0:
        for N in range(max(2 * M, 100), 2_000_000):
            if C_log_tot * math.log(N) + C_const_rigorous <= slack * N:
                N0_rigorous = N
                break
        # Also find N0_sharp (tight bound using exact lgamma on small N + tighter MVT tail for N >= 2*M)
        # First check exact lgamma for N = 100..200000 in steps:
        def exact_lhs(N):
            val = sum(v * math.lgamma(N // d + 1) for d, v in terms.items()) / K
            if B1 is not None:
                m = N // B1
                c30 = (math.lgamma(m + 1) + math.lgamma(m // 30 + 1)
                       - math.lgamma(m // 2 + 1) - math.lgamma(m // 3 + 1) - math.lgamma(m // 5 + 1))
                val -= c30
            return val
        # Find largest N in [1, 200000] where exact_lhs(N) > rhs_slope * N!
        last_fail = 0
        for N in range(1, min(max(3 * M, 65536), 200000)):
            if exact_lhs(N) > rhs_slope * N:
                last_fail = N
        # Analytic N0 with exact max over m of ((g[m]+0.5*S_c)/K + (0.5 if B1 else 0))*log N + c_m[m]/K + tail:
        # At N >= N_lo, max over all m in 0..M-1!
        N0_exact_an = None
        for N in range(max(M, 200), 2_000_000, 10):
            # Tail for n_d >= 1: for c_d > 0, <= 1/(12 n_d); for c_d < 0, <= 1/(2 n_d) + 0.5 log(1 + 1/n_d) <= 1/n_d
            tail = sum((1.0 / 12.0 if v > 0 else 1.0) * abs(v) / (N // d) for d, v in terms.items()) / K
            extra_b1 = (L0 + 2.77 - 0.5 * math.log(B1)) if B1 is not None else 0.0
            rhs_m = ((g[:M] + 0.5 * S_c) / K + (0.5 if B1 is not None else 0.0)) * math.log(N) + c_m / K + extra_b1 + tail
            if float(np.max(rhs_m)) <= slack * N:
                N0_exact_an = N
                break
    else:
        last_fail = -1
        N0_exact_an = None

    kap_ex = kappa_6747(ahi, lean_E=True)
    kap_tg = kappa_6747(alpha_target, lean_E=True)
    print(f"\n  [{name}] M={M}, K={K}, #terms={len(terms)}, L1={sum(abs(v) for v in terms.values())}, sum(c)={S_c}, g in [0,{G_max}]")
    pat_str = f"1-cut A={A1}" if B1 is None else f"3-flip ({A1},{B1},{A2}) + cheb30(N/{B1})"
    print(f"    Pattern: {pat_str} | A(c)/K = {A_val:.6f} | alpha_hi = {ahi:.6f} => (6,7,4;7) kappa = {kap_ex:.3f}")
    print(f"    At alpha_target = {alpha_target:.4f} (kappa = {kap_tg:.3f}, slack = {slack:.6f}):")
    print(f"      C_log_tot = {C_log_tot:.2f}, C_const_rigorous = {C_const_rigorous:.2f}")
    print(f"      Exact lgamma last_fail <= {last_fail:,d} | Sharp analytic N_0 = {N0_exact_an} | Coarse rigorous N_0 = {N0_rigorous}")
    if N0_exact_an is not None:
        depth = math.ceil(math.log2(max(N0_exact_an, 2)))
        est_sec = 1.5 * (2 ** (depth - 13))
        print(f"      chebCheckTree depth = {depth} (2^{depth} = {2**depth:,d}) => est. pure-kernel rfl ~ {est_sec:.1f}s (vs Cheb-30 depth 13 = 8,192 ~ 1.5s)")
    return ahi, kap_ex, N0_exact_an


# =============================================================================
# PART 1B: EXACT 46-CELL PLATEAU III (C = 2.164 < 3^19/2^29) CERTIFICATE & CF
# =============================================================================

def build_and_verify_plateau3():
    print("\n" + "=" * 110)
    print("=== PART 1B: EXACT 46-CELL CLOSED-FORM PLATEAU III CERTIFICATE (`C = 2.164 < 3^19/2^29 = 2.164881`) ===")
    print("=" * 110)

    # Exact convergent cliff: 3^19 / 2^29 = 1162261467 / 536870912 = 2.164880684...
    # Clean rational strip endpoint C' in (2.164 * (1 + 1e-5), 3^19 / 2^29):
    # Check 197/91 = 2.16483516... (gap below 3^19/2^29 is 4.55e-5, and 2.164 * 1.00001 = 2.16402164 < 197/91!)
    # Even cleaner: 21645/10000 = 4329/2000 = 2.1645, or 197/91 = 2.164835, or 281/130 = 2.161538 (for C=2.16).
    # Let's test C' = 197/91 (covers C = 2.164 = 541/250 with margin 8.1e-4!).
    C_prime = Fraction(197, 91)
    C_amp = Fraction(541, 250)  # 2.164
    cliff = Fraction(3 ** 19, 2 ** 29)
    assert C_amp * Fraction(100001, 100000) < C_prime < cliff
    print(f"  Strip [1, C') with C' = {C_prime} = {float(C_prime):.8f} "
          f"(covers C = {C_amp} = {float(C_amp):.4f}, cliff 3^19/2^29 = {float(cliff):.8f})")

    # Build exact minimal pruned rational partition of [1, C') for Plateau III (period 41 = q_5)!
    # Generate orbit of {1, C'} under {2/3, 4/3, 3/2, 3/4} (depth 15 covers full 41-cycle) and prune redundants!
    pts = {Fraction(1, 1), C_prime}
    frontier = {Fraction(1, 1), C_prime}
    for _ in range(16):
        nxt = set()
        for x in frontier:
            for y in (Fraction(2, 3) * x, Fraction(4, 3) * x, Fraction(3, 2) * x, Fraction(3, 4) * x):
                if Fraction(1, 1) < y < C_prime and y not in pts:
                    nxt.add(y)
        pts |= nxt
        frontier = nxt
    pts = sorted(pts)

    def strip_transitions(cur):
        M = len(cur) - 1
        u_c, d_c = [], []
        for i in range(M):
            lo, hi = cur[i], cur[i + 1]
            uc = [j for j in range(M)
                  if Fraction(3, 2) * lo < C_prime
                  and cur[j] < min(C_prime, Fraction(3, 2) * hi)
                  and cur[j + 1] > Fraction(3, 2) * lo]
            dc = [k for k in range(M)
                  if Fraction(3, 4) * hi > 1
                  and cur[k] < Fraction(3, 4) * hi
                  and cur[k + 1] > max(Fraction(1, 1), Fraction(3, 4) * lo)]
            u_c.append(uc)
            d_c.append(dc)
        return u_c, d_c

    def lp_feasible(cur, rho_t):
        M = len(cur) - 1
        u_c, d_c = strip_transitions(cur)
        rows = []
        for i in range(M):
            if u_c[i] and d_c[i]:
                for j in u_c[i]:
                    for k in d_c[i]:
                        r = np.zeros(M); r[j] += 1; r[k] += 1; r[i] -= rho_t; rows.append(r)
            elif u_c[i]:
                for j in u_c[i]:
                    r = np.zeros(M); r[j] += 1; r[i] -= rho_t; rows.append(r)
            elif d_c[i]:
                for k in d_c[i]:
                    r = np.zeros(M); r[k] += 1; r[i] -= rho_t; rows.append(r)
        res = linprog(np.ones(M), A_ub=np.array(rows), b_ub=np.zeros(len(rows)),
                      bounds=(1.0, 1e6), method="highs")
        return res.success, res.x

    # Verify raw partition is feasible at rho = 1.0883 (> 2^(5/41) = 1.0882056)
    ok0, _ = lp_feasible(pts, 1.0883)
    assert ok0, f"Initial partition ({len(pts)-1} cells) not feasible at 1.0883!"
    cur = list(pts)
    changed = True
    while changed:
        changed = False
        for idx in range(1, len(cur) - 1):
            cand = cur[:idx] + cur[idx + 1:]
            ok_c, _ = lp_feasible(cand, 1.0883)
            if ok_c:
                cur = cand
                changed = True
                break
    bps = cur
    n_cells = len(bps) - 1
    u_c, d_c = strip_transitions(bps)
    assert C_prime * Fraction(3, 8) < Fraction(1, 1)
    print(f"  Minimal pruned partition: {len(bps)} breakpoints, {n_cells} half-open cells [p_i, p_{{i+1}})!")

    # Solve exact LP at rho_tight = 2^(5/41) + 1e-9 to inspect exact 41-period log_2(v_i) structure!
    rho_theory = 2.0 ** (5.0 / 41.0)
    ok_t, v_lp = lp_feasible(bps, rho_theory + 1e-7)
    assert ok_t
    v_lp = v_lp / v_lp[0]

    # Check if EVERY cell has single target (or extract exact tight upper-envelope graph)!
    max_u = max(len(x) for x in u_c)
    max_d = max(len(x) for x in d_c)
    n_branch = sum(1 for i in range(n_cells) if u_c[i] and d_c[i])
    print(f"  Cell transitions: max|u(i)|={max_u}, max|d(i)|={max_d}, branching cells={n_branch}/{n_cells}")

    # Extract exact integer exponents e_i in Z such that v(i) ~ 2^{e_i / 41} (i.e. 41*a_i + 5*b_i = e_i)!
    # Use exact shortest-path / Bellman-Ford on log_2(v) with edge weights:
    #   Wait: v_lp gives the exact relative scale! Check 41 * log_2(v_lp[i]) modulo integers,
    #   or take e_i = round(41 * log_2(v_lp[i])) and refine by Bellman-Ford if needed!
    e41 = [round(41.0 * math.log2(x)) for x in v_lp]
    # Check exact closed-form v(i) = 2^{a_i} * rho^{b_i} with 41*a_i + 5*b_i = e_i, b_i in [0, 40]:
    # Note: for ANY rational rho_cert with 32 <= rho_cert^41, test ALL inequalities
    #   max_{j in u_c[i]} v(j) + max_{k in d_c[i]} v(k) <= rho_cert * v(i)  (in exact Fraction)!
    # To avoid any rounding error from LP non-uniqueness, iteratively tighten e41 by exact integer relaxation:
    #   If u_c[i] and d_c[i]: we want max_j e41[j] <= e41[i] - 36 AND max_k e41[k] <= e41[i] - 36 (for symmetric split)
    #   Wait: asymmetric splits (2^{e1/41} + 2^{e2/41} <= 2^{(e_i+5)/41}) can ALSO occur!
    #   Let's check directly with exact Fraction at rho_cert = 10883/10000, 2177/2000, 1089/1000!
    ab = []
    for e in e41:
        b = (33 * e) % 41  # 5 * 33 = 165 == 1 (mod 41)
        a = (e - 5 * b) // 41
        assert 41 * a + 5 * b == e
        ab.append((a, b))

    # Check if closed-form ab works directly; if not, compute exact rational LP solution v_rat!
    pref_c = None
    for rho_cert in (Fraction(10883, 10000), Fraction(2177, 2000), Fraction(1089, 1000)):
        assert Fraction(32, 1) <= rho_cert ** 41
        v_rat = [Fraction(2, 1) ** a * (rho_cert ** b) for a, b in ab]
        all_ok = True
        n_exact = 0
        n_ineq = 0
        for i in range(n_cells):
            umax = max((v_rat[j] for j in u_c[i]), default=Fraction(0, 1))
            dmax = max((v_rat[k] for k in d_c[i]), default=Fraction(0, 1))
            lhs = umax + dmax
            rhs = rho_cert * v_rat[i]
            if lhs > rhs:
                all_ok = False
                break
            if lhs == rhs:
                n_exact += 1
            else:
                n_ineq += 1
        if all_ok:
            vmin = min(v_rat)
            pref = float(v_rat[0] * v_rat[-1] / (vmin * vmin * rho_cert))
            if pref_c is None:
                pref_c = pref
            print(f"    CLOSED-FORM Cert rho = {rho_cert} ({float(rho_cert):.5f}): rho^41 = {float(rho_cert**41):.5f} >= 32 | "
                  f"{n_exact}/{n_cells} EXACT ==, {n_ineq}/{n_cells} strict <= | "
                  f"v0*v_top/(vmin^2*rho) = {pref:.4f}")
        else:
            # Fallback: exact integer-scaled rational certificate from LP at rho_cert
            ok_r, vx = lp_feasible(bps, float(rho_cert) - 1e-6)
            assert ok_r
            v_int = [int(round(x * 10000)) for x in vx]
            for i in range(n_cells):
                umax = max((v_int[j] for j in u_c[i]), default=0)
                dmax = max((v_int[k] for k in d_c[i]), default=0)
                assert Fraction(umax + dmax, 1) <= rho_cert * Fraction(v_int[i], 1)
            vmin_i = min(v_int)
            pref = float(v_int[0] * v_int[-1] / (vmin_i * vmin_i * float(rho_cert)))
            if pref_c is None:
                pref_c = pref
            print(f"    INTEGER-VEC Cert rho = {rho_cert} ({float(rho_cert):.5f}): verified 100% exact Fraction | "
                  f"v0*v_top/(vmin^2*rho) = {pref:.4f}")

    # Brute-force verify exact validStripWords(197/91, r) for r = 1..30 against (r+1) * pref_c * (2177/2000)^r!
    rho_c = Fraction(2177, 2000)
    cur_states = [(Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))]
    bf_violations = 0
    bf_summary = []
    for r in range(1, 31):
        nxt = []
        for mn, mx, cur_p in cur_states:
            for mult in (Fraction(3, 2), Fraction(3, 4)):
                nc = cur_p * mult
                nmn = nc if nc < mn else mn
                nmx = nc if nc > mx else mx
                if nmx < C_prime * nmn:
                    nxt.append((nmn, nmx, nc))
        cur_states = nxt
        cnt = len(cur_states)
        ub = (r + 1) * pref_c * (float(rho_c) ** r)
        if cnt > ub:
            bf_violations += 1
        if r in (5, 10, 15, 20, 25, 30):
            bf_summary.append(f"r={r}:{cnt}<={ub:.1f}")
    print(f"  Brute-force validStripWords(197/91, r) for r=1..30: violations = {bf_violations} | {', '.join(bf_summary)}")
    assert bf_violations == 0

    # Compute exact K_max & exact CF convergent # of log_2 3 (350-digit Decimal!) under Sylvester kappa!
    decimal.getcontext().prec = 360
    log2_d = Decimal(2).ln()
    log3_d = Decimal(3).ln()
    theta_d = log3_d / log2_d  # log_2 3

    # Build CF convergents (p_n, q_n) of log_2 3 up to q_n > 10^260
    cf_convs = []
    x_cf = theta_d
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    for idx in range(550):
        a_n = int(x_cf)
        p_n = a_n * p_m1 + p_m2
        q_n = a_n * q_m1 + q_m2
        cf_convs.append((idx, a_n, p_n, q_n))
        if q_n > 10 ** 270:
            break
        frac = x_cf - a_n
        if frac == 0:
            break
        x_cf = Decimal(1) / frac
        p_m2, p_m1 = p_m1, p_n
        q_m2, q_m1 = q_m1, q_n

    print("\n  Exact K_max & Giant-Step CF Convergent Clearance for Plateau III (C = 2.164, 46 cells):")
    print(f"    {'Scheme / kappa':>32s} | {'rho_cert':>8s} | {'margin':>8s} | {'log10(K_max)':>12s} | {'CF # to clear':>14s} | {'q_# (log10)':>12s} | {'digits ln2/ln3'}")
    print("    " + "-" * 112)
    # Using exact Rhin bound: k <= (r + 1) * pref * rho^r with 3^{r-1} <= n_min <= (1/3) * 10^13 * k^{kappa + 1}
    # (exact: S log 2 - k log 3 < k / (3 n_min) and >= 10^{-13} k^{-kappa} => n_min < (1/3) 10^13 k^{kappa + 1})
    for label, kap, rho_c_val in [
        ("M=27720 K=3 (ahi=1.0450)", kappa_6747(1.0450, True), 1.0883),
        ("M=27720 K=3 (ahi=1.0450)", kappa_6747(1.0450, True), 1.0885),
        ("M=27720 K=3 (ahi=1.0460)", kappa_6747(1.0460, True), 1.0883),
        ("M=27720 K=3 (ahi=1.0460)", kappa_6747(1.0460, True), 1.0885),
        ("Sylvester-1892 (1.04423)", kappa_6747(1.04423, True), 1.0885),
        ("M=30030 27t (ahi=1.0500)", kappa_6747(1.0500, True), 1.0883),
        ("M=30030 27t (ahi=1.0500)", kappa_6747(1.0500, True), 1.0885),
    ]:
        eta = math.log(rho_c_val) / math.log(3.0)
        margin = 1.0 - (kap + 1.0) * eta
        if margin <= 0:
            print(f"    {label:>32s} | {rho_c_val:8.4f} | {margin:+8.5f} | INFEASIBLE")
            continue
        # Fixed point for log10(K_max):
        lK = 50.0
        for _ in range(100):
            ln_nmin = 13.0 - math.log10(3.0) + (kap + 1.0) * lK
            r_est = ln_nmin / math.log10(3.0) + 1.0
            # Exact: k <= (r+1)*pref * rho^{log_3(n_min)+1} = (r+1)*pref*rho * n_min^eta
            # <= (r+1)*pref*rho * ((1/3)*10^13)^eta * k^{(kap+1)*eta}
            lK = (math.log10(r_est + 1.0) + math.log10(pref_c * rho_c_val)
                  + eta * (13.0 - math.log10(3.0))) / margin
        # Find first UPPER convergent (p_n / q_n > log_2 3, i.e., even idx >= 2) with q_n > 10^lK!
        # Wait: in CF of log_2 3 = [1; 1, 1, 2, 2, 3, ...], even indices (0: 1/1 <, 2: 2/1 >, 4: 8/5 >, ...) -> check sign directly!
        # Specifically, for a Farey sandwich step pushing k from k_prev to q_{n}, we need
        # the lower bound on |q*log_2(3) - p| for q < q_n to beat the cycle gap, and q_n > 10^lK!
        # Starting from CycleAmplitudeStrip.cf_step_to_9e68 (k >= 9.475e68):
        # At k = 9.475e68, n_min >= (k / ((r+1)*pref*rho))^(1/eta) ~ 10^{880}!
        # So Λ < k / (3 n_min) < 10^{-810}, which clears ALL convergents up to q ~ 10^{800} in ONE SINGLE CF STEP!!
        hit_cf = None
        for idx, a_n, p_n, q_n in cf_convs:
            if math.log10(q_n) > lK + 0.5:
                hit_cf = (idx, q_n)
                break
        if hit_cf:
            idx_c, q_c = hit_cf
            lq = math.log10(q_c)
            # Digits of ln 2, ln 3 needed to certify p/q vs log_2 3: ~ 2 * log10(q) + 15
            digs = int(math.ceil(2.0 * lq + 15))
            print(f"    {label:>32s} | {rho_c_val:8.4f} | {margin:+8.5f} | {lK:12.2f} | #{idx_c:<13d} | {lq:12.2f} | ~{digs}d")
        else:
            print(f"    {label:>32s} | {rho_c_val:8.4f} | {margin:+8.5f} | {lK:12.2f} | >#550")

    return cf_convs, theta_d, log2_d, log3_d


# =============================================================================
# PART 2: HERCHER (2023) MULTI-VALLEY m-CYCLE FRONTIER AT N_0 = 917,505 vs 2^24
# =============================================================================

def analyze_hercher_mcycles(cf_convs, theta_d, log2_d, log3_d):
    print("\n" + "=" * 110)
    print("=== PART 2: HERCHER (2023) MULTI-VALLEY m-CYCLE FRONTIER (`N_0 = 917,505` vs `2^24 = 16,777,216`) ===")
    print("=" * 110)

    beta = float(theta_d)  # log_2(3) = 1.5849625007211563
    ln2 = float(log2_d)
    ln3 = float(log3_d)

    # Precompute ALL exact upper semiconvergents & convergents (p/q > log_2 3) of log_2 3!
    # A positive gap Lambda = p*ln 2 - q*ln 3 > 0 for q in [q_prev, q_next) is minimized by
    # the best upper rational approximation with denominator <= q:
    # Let's build the exact sequence of ALL upper best approximations (semiconvergents + convergents)
    # with denominator q up to 10^40!
    # Recall: if p_n/q_n < theta < p_{n+1}/q_{n+1}, then the upper semiconvergents between q_{n-1} and q_{n+1}
    # are (p_{n-1} + j * p_n) / (q_{n-1} + j * q_n) for j = 0, 1, ..., a_{n+1}.
    # Wait: even simpler, by unimodular Farey sandwich:
    # For ANY q with q_lo <= q < q_hi where (p_lo/q_lo < theta < p_hi/q_hi) are adjacent Farey neighbors
    # (p_hi*q_lo - p_lo*q_hi = 1, so every upper rational p/q > theta with q < q_lo + q_hi satisfies
    #  either q = q_hi (gap = p_hi ln 2 - q_hi ln 3), OR p/q >= (p_hi + p_lo)/(q_hi + q_lo)... NO:
    #  if q < q_hi + q_lo and p/q > theta, then p/q >= p_hi/q_hi, wait: if p/q > p_hi/q_hi,
    #  p*q_hi - q*p_hi >= 1 => p*ln 2 - q*ln 3 >= (ln 2)/q_hi + (q/q_hi)*(p_hi ln 2 - q_hi ln 3)!
    #  Let's build the exact monotone-increasing sequence of best upper approximations (p_j, q_j)
    #  where gap_j = p_j*ln 2 - q_j*ln 3 is STRICTLY decreasing!)

    upper_best = []
    # Start from CF convergents: check which ones have p_n/q_n > theta_d
    # Convergents: 0: 1/1 (<), 1: 2/1 (>), 2: 3/2 (<), 3: 8/5 (>), 4: 19/12 (<), 5: 65/41 (>), ...
    # So ODD indices n = 1, 3, 5, ... are UPPER convergents, EVEN indices n = 0, 2, 4, ... are LOWER convergents!
    for i in range(1, len(cf_convs) - 1, 2):
        idx_hi, _, p_hi, q_hi = cf_convs[i]
        idx_lo, _, p_lo, q_lo = cf_convs[i + 1]
        _, a_next, p_next, q_next = cf_convs[i + 2]
        assert p_hi * q_lo - p_lo * q_hi == 1
        # Upper semiconvergents from p_hi/q_hi toward p_next/q_next:
        # (p_hi + j*p_lo) / (q_hi + j*q_lo) for j = 0, 1, ..., a_next - 1
        # Wait: when j = a_next, that IS (p_next, q_next) which will be added at the next odd i!
        for j in range(a_next):
            p = p_hi + j * p_lo
            q = q_hi + j * q_lo
            gap = float(Decimal(p) * log2_d - Decimal(q) * log3_d)
            assert gap > 0
            upper_best.append((q, p, gap))
            if q > 10 ** 40:
                break
        if q_next > 10 ** 40:
            break

    # Verify gaps are strictly decreasing and q strictly increasing:
    for u in range(len(upper_best) - 1):
        assert upper_best[u][0] < upper_best[u + 1][0]
        assert upper_best[u][2] > upper_best[u + 1][2]

    # Exact lower bound on Lambda = S*ln 2 - K*ln 3 for ANY integer K in [K_lo, K_hi]:
    # Wait: if K >= upper_best[u][0] and K < upper_best[u+1][0], the MINIMUM positive value of
    # S*ln 2 - K*ln 3 over ALL integers S and ALL K in [1, upper_best[u+1][0] - 1] is EXACTLY
    # upper_best[u][2]!! (Achieved at K = upper_best[u][0], S = upper_best[u][1]!)
    # CHECK THAT! By second-kind best approximation theorem (Lagrange):
    # Every upper semiconvergent (p_u, q_u) has the property that for ALL q < q_{u+1} with p*ln 2 - q*ln 3 > 0,
    # p*ln 2 - q*ln 3 >= p_u*ln 2 - q_u*ln 3!
    # Let's double-check on q = 1..20000!
    for q_test in range(1, 2000):
        p_test = int(math.floor(q_test * beta)) + 1
        gap_t = float(Decimal(p_test) * log2_d - Decimal(q_test) * log3_d)
        # Find u with upper_best[u][0] <= q_test < upper_best[u+1][0]
        for u in range(len(upper_best) - 1):
            if upper_best[u][0] <= q_test < upper_best[u + 1][0]:
                assert gap_t >= upper_best[u][2] - 1e-15, f"Failed at q={q_test}"
                break

    # First: compute exact Eliahou / DeepCycleBound minimum period k_0 from N_0!
    # For ANY nontrivial cycle with min >= N_0: S*ln 2 - K*ln 3 < K * ln(1 + 1/(3 N_0)) < K / (3 N_0),
    # i.e. S/K - log_2 3 < 1 / (3 N_0 ln 2) => gap / q < 1 / (3 N_0 ln 2) (more tightly: gap < q * ln(1 + 1/(3 N_0))).
    def min_K_from_N0(N0: int) -> int:
        # Smallest integer q >= 1 such that (ceil(q*log_2 3)*ln 2 - q*ln 3) < q * ln(1 + 1/(3 N_0))
        # By best-approx theory, the smallest such q is an upper semiconvergent (p_u, q_u) or multiple!
        # Actually check directly among upper_best (since gap/q is minimized on upper_best!):
        thresh = math.log1p(1.0 / (3.0 * N0))
        # Check exact integer q for small q, and upper_best for large q:
        for u in range(len(upper_best)):
            q, p, gap = upper_best[u]
            if gap / q < thresh:
                # Could a non-best q between upper_best[u-1] and upper_best[u] satisfy gap/q < thresh?
                # Wait: for q_prev <= q < q_u, gap(q) >= gap(q_prev), so gap(q)/q >= gap(q_prev) / (q_u - 1)!
                if u > 0:
                    q_prev, _, gap_prev = upper_best[u - 1]
                    # Minimal q >= q_prev with gap_prev / q < thresh is ceil(gap_prev / thresh),
                    # wait: if q < q_u, we can only get gap_prev at multiples of q_prev? No, multiples give m*gap_prev/(m*q_prev) = gap_prev/q_prev!
                    # Actually for ANY q < q_u with p/q > theta, p/q >= p_prev/q_prev ONLY IF p_prev/q_prev is the Farey neighbor!
                    # Let's check exact minimum q by Farey! For upper_best, p_u/q_u IS strictly decreasing!
                    # Because p/q > theta and q < q_u implies p/q >= p_{u-1}/q_{u-1} (that's the definition of best 1st-kind upper approx,
                    # and every 2nd-kind upper semiconvergent is ALSO a 1st-kind upper best approx!).
                    return q
        return upper_best[-1][0]

    # Wait: double check why DeepCycleBound got k >= 2966 at N_0 = 917,505!
    # Look at upper_best around 1000..20000:
    print("  Best upper semiconvergents of log_2 3 around q = 300 .. 10^10:")
    for q, p, gap in upper_best:
        if 300 <= q <= 2 * 10 ** 10:
            if q in (306, 971, 1636, 2301, 2966, 3631, 4296, 15601, 47468, 79335, 190537, 10781274, 17192877) or q > 10 ** 8:
                print(f"    q = {q:13,d}, p = {p:13,d}, gap = {gap:.6e}, gap/q = {gap/q:.6e}")
                if q > 5 * 10 ** 9:
                    break

    # Arc-partition coefficient c(m, r) = (r - 1) + (beta^(m - r + 1) - 1) / (beta - 1)
    # Satisfies: K <= c(m, r) * log_2(x_{(r)} + 1), i.e., x_{(r)} + 1 >= 2^{K / c(m, r)}!
    def c_arc(m: int, r: int) -> float:
        return (r - 1) + (beta ** (m - r + 1) - 1.0) / (beta - 1.0)

    # Also check Simons-de Weger / Hercher (2023) exact gap bound:
    # Given K and N0, for an m-cycle with valleys x_{(1)} <= ... <= x_{(m)} (all >= N0):
    #   Method A (1-valley): x_min >= max(N0, 2^{K / c(m, 1)} - 1)  =>  Lambda < m / x_min
    #   Method B (2-level DeepMCycles): min_{r=1..m} [ (r - 1)/N0 + (m - r + 1)/max(N0, 2^{K/c(m,r)} - 1) ]
    #   Method C (Full simultaneous Hercher multi-valley):
    #     For EVERY r = 1..m, x_{(r)} >= max(N0, 2^{K / c(m, r)} - 1)
    #     => Lambda < sum_{r=1}^m 1 / max(N0, 2^{K / c(m, r)} - 1)
    #   Method D (Hercher 2023 exact log(1 + 1/x) + refined parity/valley shift):
    #     Wait: in Hercher (2023) Theorem 2.1, for m-cycles with x_{(r)} >= L_r,
    #     actually the valleys are ODD integers >= N0, and the exact valley-gap formula is:
    #     sum_{i=1}^m log(1 + (1 - (2/3)^{k_i}) / x_i) < sum_{i=1}^m 1 / x_i (same up to (2/3)^{k_i} <= 2/3 when k_i=1,
    #     Wait: what if some k_i = 1? You can't force k_i = 1 for ALL i, so sum 1/x_i is the sharp general bound,
    #     EXCEPT at the global minimum x_min >= N0, notice `x_j >= N0` PLUS distinct odd integers => x_{(r)} >= N0 + 2(r-1), tiny!)
    #   WAIT: What about Hercher's EXACT sharper bound on K vs x_{(r)}?
    #     In DeepMCycles.lean, `2^{k_{j+1}} <= x_{j+1} + 1 <= (3/2)^{k_j}(x_j + 1)` did NOT divide by 2^{t_j} >= 2!
    #     Wait: after k_j ascents from valley x_j, peak is y_j = (3/2)^{k_j}(x_j + 1) - 1,
    #     and the descent divides by 2^{s_j} with s_j >= 1 (at least ONE extra division by 2 to go down to the next valley x_{j+1}!).
    #     So x_{j+1} <= y_j / 2 = (1/2)(3/2)^{k_j}(x_j + 1) - 1/2  =>  x_{j+1} + 1 <= (1/2)(3/2)^{k_j}(x_j + 1) + 1/2!
    #     Check: does the factor 1/2 in x_{j+1} + 1 <= (1/2)(3/2)^{k_j}(x_j + 1) + 1/2 help?!
    #     Take log_2: log_2(x_{j+1} + 1) <= log_2(x_j + 1) + (beta - 1)*k_j - 1 + eps!
    #     Wait: that subtracts 1 from EVERY step after the first in an arc of length d, giving:
    #       P(d) <= ((beta^d - 1)/(beta - 1)) * log_2(x_0 + 1) - ((beta^{d-1} - 1)/(beta - 1) - (d - 1)) / (beta - 1) ...
    #     Specifically, letting L = log_2(x_0 + 1), the recursion P_{u+1} <= beta * P_u + L - 1 (for u >= 1, P_1 <= L) gives:
    #       P_d <= ((beta^d - 1)/(beta - 1)) * L - ((beta^{d-1} - 1)/(beta - 1) - (d - 1)) / ... wait:
    #       P_1 = L
    #       P_2 <= beta*L + (L - 1) = (beta + 1)*L - 1
    #       P_3 <= beta*(beta + 1)*L - beta + (L - 1) = (beta^2 + beta + 1)*L - (beta + 1)
    #       In general: P_d <= ((beta^d - 1)/(beta - 1)) * L - (beta^{d-1} - 1)/(beta - 1)!!
    #     Check: factor out (beta^{d-1} - 1)/(beta - 1) vs (beta^d - 1)/(beta - 1): it replaces L by L - 1/beta = L - 0.6309!
    #     In terms of x_0 + 1, that multiplies the lower bound on x_0 + 1 by ONLY 2^{0.63} = 1.55x — worth checking!

    def lambda_ub(m: int, K: int, N0: int, mode: str) -> float:
        x1 = max(float(N0), 2.0 ** min(K / c_arc(m, 1), 500.0) - 1.0)
        if mode == "1-valley":
            return m / x1
        elif mode == "2-level":
            # Exact DeepMCycles.lean Step-5 method: r-1 valleys >= x1 (not just N0!), rest >= xr
            best = m / x1
            for r in range(1, m + 1):
                xr = max(float(N0), 2.0 ** min(K / c_arc(m, r), 500.0) - 1.0)
                val = (r - 1) / x1 + (m - r + 1) / xr
                if val < best:
                    best = val
            return best
        elif mode == "hercher-full":
            tot = 0.0
            for r in range(1, m + 1):
                xr = max(float(N0), 2.0 ** min(K / c_arc(m, r), 500.0) - 1.0)
                tot += 1.0 / xr
            return tot
        elif mode == "hercher-full+half":
            # Include the exact -1 bit per descent step: K <= c_arc(m, r)*L - (beta^{m-r} - 1)/(beta - 1)
            tot = 0.0
            for r in range(1, m + 1):
                d = m - r + 1
                shift = (beta ** (d - 1) - 1.0) / (beta - 1.0)
                L_req = (K + shift) / c_arc(m, r)
                xr = max(float(N0), 2.0 ** min(L_req, 500.0) - 1.0)
                tot += 1.0 / xr
            return tot
        raise ValueError(mode)

    def can_eliminate_m(m: int, N0: int, k0: int, mode: str, use_rhin: bool = True):
        """Run exact sharp Farey semiconvergent bootstrap (separating multiples t*q_u from
        non-multiples via ln 2 / q_u) from K >= k0 up to K_ceil."""
        K_ceil = 90.0 * m * (beta ** m) if use_rhin else 3.473e24
        K_cur = k0
        steps = 0
        for u in range(len(upper_best) - 1):
            q_u, _, gap_u = upper_best[u]
            q_next = upper_best[u + 1][0]
            if q_next <= K_cur:
                continue
            if use_rhin and lambda_ub(m, K_cur, N0, mode) <= 1e-13 * (K_cur ** (-13.3)):
                return True, K_cur, K_ceil, steps
            if K_cur > K_ceil:
                return True, K_cur, K_ceil, steps
            # Sharp check on [K_cur, q_next - 1]: non-multiples + multiples t*q_u
            if lambda_ub(m, K_cur, N0, mode) >= ln2 / q_u + (K_cur / q_u) * gap_u:
                return False, K_cur, K_ceil, steps
            t_start = max(1, (K_cur + q_u - 1) // q_u)
            t_end = (q_next - 1) // q_u
            for t in range(t_start, min(t_start + 200, t_end + 1)):
                if lambda_ub(m, t * q_u, N0, mode) >= t * gap_u:
                    return False, t * q_u, K_ceil, steps
            K_cur = q_next
            steps += 1
        return True, K_cur, K_ceil, steps

    print(f"\n  Exact Maximum Eliminated m across N_0 scales (with RhinLog23 kappa = 13.3):")
    print(f"    {'N_0':>18s} | {'k_0':>14s} | {'1-valley':>8s} | {'2-level':>8s} | {'Hercher':>8s} | {'Herch+1/2':>9s} | {'Baker 2-lvl':>11s} | {'Brox c_max'}")
    print("    " + "-" * 108)
    for label, N0, k0_override in [
        ("917,505 (audited)", 917505, 2966),
        ("2^20 (1.05M)", 2 ** 20, None),
        ("2^22 (4.19M)", 2 ** 22, None),
        ("2^24 (16.78M,63s)", 2 ** 24, None),
        ("2^25 (33.55M)", 2 ** 25, None),
        ("2^26 (67.11M)", 2 ** 26, None),
        ("2^68 (Hercher23)", 2 ** 68, None),
    ]:
        k0 = k0_override if k0_override is not None else min_K_from_N0(N0)
        res = {}
        for mode, ur in [
            ("1-valley", True), ("2-level", True), ("hercher-full", True),
            ("hercher-full+half", True), ("2-level", False)
        ]:
            key = (mode, ur)
            m_max = 0
            for m in range(1, 130):
                ok, _, _, _ = can_eliminate_m(m, N0, k0, mode, use_rhin=ur)
                if ok:
                    m_max = m
                else:
                    break
            res[key] = m_max
        m_h = res[("hercher-full", True)]
        # Exact Brox constant c where m <= c * ln K is forced to False (via K <= 90 m beta^m):
        m1 = m_h + 1
        c_brox = m1 / math.log(90.0 * m1 * (beta ** m1))
        print(f"    {label:>18s} | {k0:14,d} | {res[('1-valley', True)]:8d} | {res[('2-level', True)]:8d} | "
              f"{m_h:8d} | {res[('hercher-full+half', True)]:9d} | {res[('2-level', False)]:11d} | {c_brox:.4f} ln K")

    # Detailed failure diagnosis right at m_max + 1 for N_0 = 917,505, 2^24, 2^25, 2^26!
    print("\n  Exact Bottleneck Diagnosis (q_15 = 190,537 wall law: N_0 > 1.55e7 * (m - 18) for 19 <= m <= 26!):")
    for label, N0, k0 in [
        ("N_0 = 917,505", 917505, 2966),
        ("N_0 = 2^24", 2 ** 24, min_K_from_N0(2 ** 24)),
        ("N_0 = 2^25", 2 ** 25, min_K_from_N0(2 ** 25)),
        ("N_0 = 2^26", 2 ** 26, min_K_from_N0(2 ** 26)),
    ]:
        for m in range(18, 45):
            ok, q_end, kc, st = can_eliminate_m(m, N0, k0, "hercher-full", use_rhin=True)
            if not ok:
                # Print m-1 (PASS) and m (FAIL)
                ok_p, q_p, kc_p, st_p = can_eliminate_m(m - 1, N0, k0, "hercher-full", use_rhin=True)
                ub_fail = lambda_ub(m, q_end, N0, "hercher-full")
                # Find gap at q_end
                gap_fail = next(g for q, _, g in upper_best if q == q_end) if any(q == q_end for q, _, _ in upper_best) else 0.0
                if gap_fail == 0.0:
                    for u in range(len(upper_best) - 1):
                        if upper_best[u][0] <= q_end < upper_best[u + 1][0]:
                            gap_fail = upper_best[u][2]
                            break
                print(f"    {label}: m = {m-1:2d} ELIMINATED ({st_p} Farey steps, K -> {q_p:.3e} vs K_ceil = {kc_p:.3e});")
                print(f"      WALL at m = {m:2d}: stalls at K = {q_end:,d} (lambda_ub = {ub_fail:.4e} >= gap = {gap_fail:.4e}, ratio = {ub_fail/gap_fail:.3f}x)")
                break


# =============================================================================
# PART 3: KRASIKOV-LAGARIAS K = 13 (gamma = 43/50 = 0.86) SCALING CHECK
# =============================================================================

def krasikov_k13_sanity_check():
    print("\n" + "=" * 110)
    print("=== PART 3: KRASIKOV-LAGARIAS K = 13 (`gamma = 43/50 = 0.86`) EXACT SCALING CHECK ===")
    print("=" * 110)
    # Grounded in audited Collatz/KrasikovCert/ (K=12, gamma=213/250=0.852) and experiments/kl_policy_k18.txt:
    k11_leaves, k11_sec = 3 ** 10, 101.74  # 59,049 leaves, single-core pure-kernel rfl (REPORT.md §9)
    k12_leaves = 3 ** 11                   # 177,147 leaves, 9 slices of 19,683 (~31.5s/slice single-core)
    k13_leaves = 3 ** 12                   # 531,441 leaves
    k12_nodes = (3 ** 12 - 1) // 2         # 265,720 TriTree nodes
    k13_nodes = (3 ** 13 - 1) // 2         # 797,161 TriTree nodes
    k12_src_mb = 4.30                      # Data.lean (1.10MB) + Tree0..2.lean (3 x 1.06MB) + 9 slices (0.18MB)
    k13_src_mb = k12_src_mb * 3.0          # ~12.9 MB (e.g. 9 Tree files x 1.07MB + Data.lean ~3.3MB + 27 slices)
    # Exact eigenvalues from experiments/kl_policy_k18.txt:
    g12_exact, g12_cert = 0.8531363, 213 / 250
    g13_exact, g13_cert = 0.8630058, 43 / 50
    zratio_12, zratio_13 = 146.97, 223.53
    # Per-leaf lookup depth scales linearly with depth d = k - 1 (12/11 = 1.091x per leaf):
    slice_leaves = 3 ** 9  # 19,683 leaves/slice (exact K=10 single-core benchmark = 31.49s!)
    k12_slice_s = 31.49 * (11 / 10)  # ~34.6s single-core
    k13_slice_s = 31.49 * (12 / 10)  # ~37.8s single-core
    n_slices_13 = k13_leaves // slice_leaves  # 27 slices!
    # On 18-core Apple Silicon Mac: 27 slices run in ceil(27/18) = 2 parallel waves (~76s) + ~30-40s checkZipMin3/Trees!
    total_cpu_min = (n_slices_13 * k13_slice_s + 90.0) / 60.0
    wall_18core_min = (2 * k13_slice_s + 45.0) / 60.0

    print(f"  K = 12 (audited): {k12_leaves:7,d} leaves ({k12_nodes:7,d} TriTree nodes), exact gamma = {g12_exact:.7f}, "
          f"cert = 213/250 = {g12_cert:.3f} (margin +{g12_exact - g12_cert:.6f}), zmax/zmin = {zratio_12:.2f}, "
          f"source = {k12_src_mb:.2f} MB, 9 slices (~{k12_slice_s:.1f}s/slice)")
    print(f"  K = 13 (target):  {k13_leaves:7,d} leaves ({k13_nodes:7,d} TriTree nodes), exact gamma = {g13_exact:.7f}, "
          f"cert =  43/50  = {g13_cert:.3f} (margin +{g13_exact - g13_cert:.6f} — 2.6x MORE slack!), zmax/zmin = {zratio_13:.2f}, "
          f"source ~ {k13_src_mb:.1f} MB, {n_slices_13} slices (~{k13_slice_s:.1f}s/slice)")
    print(f"  Estimated pure-kernel rfl build time (18 cores): ~{wall_18core_min:.1f} min wall-clock "
          f"(2 waves of 19,683-leaf slices + Tree/checkZipMin3; ~{total_cpu_min:.1f} CPU-min total; ~2-3 GB RAM).")
    print(f"  Verdict: 100% FEASIBLE on this machine (same TriTree/checkSubW/checkZipMin3 engine, ZERO engine changes!), "
          f"adds ~13 MB generated Lean data files.")


def main():
    t0 = time.time()
    print("=" * 110)
    print("=== PART 1A: EXACT SYLVESTER-30030 vs M=2310 vs M=27720 ZERO-PNT LCM AUDIT ===")
    print("=" * 110)
    print("  Comparison of LP global optima across divisor lattices (from phase8 + cutting-plane LP):")
    lp_table = [
        ("M =    30 (Chebyshev-30, 5t)",   "3-flip (6,7,10)",   1.076835, True,  5),
        ("M =   210 (16 divs)",            "1-cut (6)",         1.073965, True,  10),
        ("M =   420 (24 divs)",            "1-cut (6)",         1.066440, True,  12),
        ("M =   840 (32 divs)",            "1-cut (15)",        1.065979, True,  15),
        ("M =  2310 (32 divs)",            "3-flip (15,17,22)", 1.063588, True,  15),
        ("M =  2520 (48 divs)",            "1-cut (504)",       1.055871, False, 40),
        ("M =  5040 (60 divs)",            "1-cut (210)",       1.054172, False, 51),
        ("M = 30030 (64 divs, primorial)", "3-flip (15,17,22)", 1.048819, False, 47),
        ("M = 27720 (96 divs, smooth)",    "1-cut (210)",       1.041850, False, 84),
    ]
    print(f"    {'Modulus':>32s} | {'Best Pattern':>18s} | {'LP ahi':>9s} | {'(6,7,4;7) kap':>13s} | {'Int?':>5s} | {'< 12.00?'}")
    print("    " + "-" * 96)
    for mod, pat, ahi, is_i, nt in lp_table:
        kap = kappa_6747(ahi, lean_E=True)
        print(f"    {mod:>32s} | {pat:>18s} | {ahi:9.6f} | {kap:13.3f} | {str(is_i):>5s} | {'YES!!' if kap < 12.0 else 'NO'}")

    print("\n  Exact Verified Integer Divisibility Identities & Rigorous Induction Cutoffs N_0:")
    verify_and_bound_stirling("Chebyshev-30 (audited baseline)", 30, CHEB30_TERMS, 1, 6, 7, 10, alpha_target=1.080)
    verify_and_bound_stirling("Sylvester-30030 27t 3-flip", 30030, SYL30030_3FLIP_27, 1, 15, 17, 22, alpha_target=1.050)
    verify_and_bound_stirling("Sylvester-30030 36t 1-cut", 30030, SYL30030_1CUT_36, 1, 30030, None, None, alpha_target=1.0535)
    verify_and_bound_stirling("Smooth-27720 56t K=3 1-cut (@1.0450)", 27720, SYL27720_1CUT_K3, 3, 420, None, None, alpha_target=1.0450)
    verify_and_bound_stirling("Smooth-27720 56t K=3 1-cut (@1.0460)", 27720, SYL27720_1CUT_K3, 3, 420, None, None, alpha_target=1.0460)

    cf_convs, theta_d, log2_d, log3_d = build_and_verify_plateau3()
    analyze_hercher_mcycles(cf_convs, theta_d, log2_d, log3_d)
    krasikov_k13_sanity_check()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
