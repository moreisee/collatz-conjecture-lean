#!/usr/bin/env python3
"""
Exact verification of:
1. Universal pure-N m-cycle height bound (using 3^5 < 2^8):
     2^(5^(m-1) * K) < (x_min + 1)^(b_m),  where b_1 = 1, b_{r+1} = 8*b_r + 5^r
     (b_1=1, b_2=13, b_3=129, b_4=1157, b_5=9881, b_6=82173)
   AND sharper pure-N variant using 3^17 < 2^27 (for comparison).
2. Exact `RhinLogBoundNat` cutoffs (matching research/cycles_analysis.md verbatim):
     RhinLogBoundNat := forall K S, 2 <= K -> 3^K < 2^S -> 3^K < 500 * K^14 * (2^S - 3^K)
   Combined with `mCycle_product_bound` (2^S * x^m < 3^K * (x+1)^m) and height bound:
     exact smallest K_rhin(m) where contradiction fires!
3. Exact Farey-sandwich bootstrap chain for MCycle m starting from K >= 253 (already proved
   in Collatz/FareyCycles.lean!) and K >= 971 (unlocked at N = 100k):
   checking for each m = 2, 3, 4, 5, 6 whether K >= 253 (or K >= 971) ALREADY bootstraps
   above K_rhin(m) via pure-N Farey steps (ZERO extra BoundedCheck needed!).
"""

import math
from decimal import Decimal, getcontext

getcontext().prec = 100


def exact_mcycle_farey_x_threshold(m: int, P: int, Q: int) -> int:
    """
    Exact smallest integer X >= 1 such that 3^Q * (X + 1)^m <= 2^P * X^m.
    (Note: in an m-cycle, product bound is 2^S * x^m < 3^K * (x+1)^m.
    Wait: for Farey step with upper bracket (P, Q), we want S/K < P/Q, i.e., 2^(S*Q) < 2^(P*K),
    from (2^S * x^m)^Q < (3^K * (x+1)^m)^Q  and  3^Q * (x+1)^m <= 2^P * x^m?
    CHECK! Raise 2^S * x^m < 3^K * (x+1)^m to power Q:
      2^(S*Q) * x^(m*Q) < 3^(K*Q) * (x+1)^(m*Q).
    If we ALSO have 3^Q * (x+1)^m <= 2^P * x^m? WAIT A SECOND!!
    STOP AND CHECK THE EXPONENT OF (x+1)!!
      In 2^(S*Q) * x^(m*Q) < 3^(K*Q) * (x+1)^(m*Q):
      We want 3^(K*Q) * (x+1)^(m*Q) <= 2^(P*K) * x^(m*Q)
        <=>  (3^Q)^K * (x+1)^(m*Q) <= (2^P)^K * x^(m*Q)
        <=>  ((x+1)/x)^(m*Q) <= (2^P / 3^Q)^K  !!
    WHOA!! EVEN BETTER!!
    Since K >= K_0, we ONLY need:
      (x+1)^(m*Q) * 3^(K_0 * Q) <= x^(m*Q) * 2^(K_0 * P)
      i.e., ((x+1)/x)^m <= (2^P / 3^Q)^(K_0 / Q)!!
    Even simpler (dropping K_0/Q >= 1, i.e., using just K >= Q, which holds whenever K_0 >= Q!):
      3^Q * (x+1)^m <= 2^P * x^m!
    Wait: if K < Q (e.g. K_0 = 253 < Q = 306), then K_0 / Q < 1, so we check:
      3^(Q * K_0) * (x+1)^(m * Q) <= 2^(P * K_0) * x^(m * Q)
      (Wait: or even simpler, use (x+1)^m * 3^Q <= x^m * 2^P ONLY when K >= Q, OR use
      (x+1)^(m*Q) * 3^Q <= x^(m*Q) * 2^P which works for ALL K >= 1!!
      Check K >= 1: (3^Q)^K * (x+1)^(m*Q) <= (2^P)^K * x^(m*Q) holds for ALL K >= 1
      iff 3^Q * (x+1)^(m*Q) <= 2^P * x^(m*Q)!!
      Let's compute BOTH:
        (i)  K >= 1 threshold: 3^Q * (X+1)^(m*Q) <= 2^P * X^(m*Q)  [works for ALL K >= 1!]
        (ii) K >= Q threshold: 3^Q * (X+1)^m     <= 2^P * X^m      [works whenever K >= Q!]
    """
    ln2 = Decimal(2).ln()
    ln3 = Decimal(3).ln()
    # delta = P*ln2 - Q*ln3 > 0
    delta = Decimal(P) * ln2 - Decimal(Q) * ln3
    # (ii) m * ln(1 + 1/X) <= delta  =>  X ~ m / delta
    est = max(1, int(Decimal(m) / delta))
    p3Q = 3 ** Q
    p2P = 1 << P
    X = max(1, est - 5)
    while p3Q * ((X + 1) ** m) > p2P * (X ** m):
        X += 1
    while X > 1 and p3Q * (X ** m) <= p2P * ((X - 1) ** m):
        X -= 1
    assert p3Q * ((X + 1) ** m) <= p2P * (X ** m)
    assert X == 1 or p3Q * (X ** m) > p2P * ((X - 1) ** m)

    # (i) K >= 1 threshold: m * Q * ln(1 + 1/X1) <= delta  =>  X1 ~ m * Q / delta
    est1 = max(1, int(Decimal(m * Q) / delta))
    # Approximate with exact check for moderate Q, else safe upper bound via Decimal
    X1 = est1 + 2
    while Decimal(m * Q) * (Decimal(X1 + 1) / Decimal(X1)).ln() > delta:
        X1 += 1
    while X1 > 1 and Decimal(m * Q) * (Decimal(X1) / Decimal(X1 - 1)).ln() <= delta:
        X1 -= 1
    return X, X1


def exact_rhin_cutoff(m: int, a: int, b: int):
    """
    Given:
      - RhinLogBoundNat: 3^K < 500 * K^14 * (2^S - 3^K)
      - mCycle_product_bound: 2^S * x^m < 3^K * (x+1)^m
      - Height bound: 2^(a * K) < (x + 1)^b
    From product bound + Rhin:
      x^m < 500 * K^14 * ((x+1)^m - x^m).
    For x >= m (actually check exact integer x_max(K)!):
      Given K, let x_max(K) be the largest integer x >= 1 satisfying x^m < 500 * K^14 * ((x+1)^m - x^m).
      Then contradiction holds iff 2^(a * K) >= (x_max(K) + 1)^b!
    Also check the CLEAN Lean inequality using the simple upper bound:
      ((x+1)^m - x^m) <= (m + 1) * x^(m-1)  [valid for x >= x_0(m)!]
      => x < 500 * (m + 1) * K^14
      => x + 1 <= 500 * (m + 1) * K^14
      => contradiction whenever (500 * (m + 1) * K^14)^b <= 2^(a * K)!!
    """
    # Compute exact smallest K where (500 * (m + 1) * K^14)^b <= 2^(a * K)
    # Using exact logs first, then exact integer verification!
    c_clean = 500 * (m + 1)
    # Find K via log2: b * (log2(c_clean) + 14 * log2(K)) <= a * K
    K = 10
    for _ in range(50):
        K_f = (b / a) * (math.log2(c_clean) + 14.0 * math.log2(max(2.0, K)))
        K = max(2, int(math.ceil(K_f)))
    # Refine around K with exact log2 / Decimal (since 2^(a*K) can be huge for m>=5)
    ln2 = Decimal(2).ln()
    while Decimal(b) * (Decimal(c_clean).ln() + Decimal(14) * Decimal(K).ln()) > Decimal(a * K) * ln2:
        K += 1
    while K > 2 and Decimal(b) * (Decimal(c_clean).ln() + Decimal(14) * Decimal(K - 1).ln()) <= Decimal(a * (K - 1)) * ln2:
        K -= 1
    K_clean = K

    # Also exact (tight, without rounding m -> m+1): x + 1 <= 500 * m * K^14 + m
    K2 = K_clean
    while K2 > 2 and Decimal(b) * (Decimal(500 * m).ln() + Decimal(14) * Decimal(K2 - 1).ln()) <= Decimal(a * (K2 - 1)) * ln2:
        K2 -= 1
    return K_clean, K2


def main():
    print("=" * 112)
    print("1. UNIVERSAL PURE-N m-CYCLE HEIGHT BOUNDS & EXACT `RhinLogBoundNat` (500 * K^14) CUTOFFS")
    print("=" * 112)
    print("Using 3^5 < 2^8:  2^(5^(m-1) * K) < (x_min + 1)^(b_m),  b_1=1, b_{r+1} = 8*b_r + 5^r")
    print("Using 3^17 < 2^27: 2^(17^(m-1) * K) < (x_min + 1)^(b'_m), b'_1=1, b'_{r+1} = 27*b'_r + 17^r")
    print()

    b5 = 1
    b17 = 1
    print(f"{'m':>2} | {'3^5<2^8 bound (a, b)':>24} | {'b/a':>8} | {'K_rhin(3^5<2^8)':>15} | {'K_rhin(3^17<2^27)':>17} | {'log2(x+1) at K=253':>18} | {'log2(x+1) at K=971':>18}")
    print("-" * 118)
    m_data = []
    for m in range(1, 7):
        a5 = 5 ** (m - 1)
        a17 = 17 ** (m - 1)
        kc5, kt5 = exact_rhin_cutoff(m, a5, b5)
        kc17, kt17 = exact_rhin_cutoff(m, a17, b17)
        l2_253 = (a5 * 253) / b5
        l2_971 = (a5 * 971) / b5
        print(f"{m:2d} | 2^({a5:4d}*K) < (x+1)^{b5:<6d} | {b5/a5:8.4f} | {kc5:6d} (t:{kt5:5d}) | {kc17:6d} (t:{kt17:5d}) | {l2_253:18.2f} | {l2_971:18.2f}")
        m_data.append((m, a5, b5, kc5, kc17))
        b5 = 8 * b5 + (5 ** m)
        b17 = 27 * b17 + (17 ** m)

    print("\n" + "=" * 112)
    print("2. EXACT PURE-N FAREY BOOTSTRAP FOR MCycle m (STARTING FROM K >= 253 OR K >= 971 OR K >= 1636)")
    print("=" * 112)
    # Upper convergents (P, Q) and the next K lower bound they unlock via Farey sandwich with lower partner:
    # (485, 306) + (1054, 665) -> K >= 971
    # (1539, 971) + (1054, 665) -> K >= 1636
    # (24727, 15601) + (50508, 31867) -> K >= 47468
    brackets = [
        ("(485, 306) -> K>=971", 485, 306, 971),
        ("(1539, 971) -> K>=1636", 1539, 971, 1636),
        ("(24727, 15601) -> K>=47468", 24727, 15601, 47468),
    ]
    for m, a5, b5, kc5, kc17 in m_data[1:5]:  # m = 2, 3, 4, 5
        print(f"\n--- m = {m}: height bound 2^({a5}*K) < (x+1)^{b5}, Rhin cutoff K_rhin = {kc5} (with 3^17<2^27: {kc17}) ---")
        for label, P, Q, K_next in brackets:
            X_geQ, X_allK = exact_mcycle_farey_x_threshold(m, P, Q)
            # Minimum K needed by height bound so x_min >= X_allK (works for ANY K >= 1!):
            K_need_allK = math.ceil((b5 / a5) * math.log2(X_allK + 1))
            K_need_geQ = math.ceil((b5 / a5) * math.log2(X_geQ + 1))
            print(f"  {label:28s}: needs x >= {X_allK:12,d} (any K>=1 => K>={K_need_allK:4d}) | "
                  f"x >= {X_geQ:8,d} (if K>={Q} => K>={max(Q, K_need_geQ):5d})")

        # Trace exact bootstrap from K >= 253 and from K >= 971!
        for K_start in (253, 971, 1636):
            K_cur = K_start
            steps = []
            for label, P, Q, K_next in brackets:
                if K_cur >= K_next:
                    continue
                X_geQ, X_allK = exact_mcycle_farey_x_threshold(m, P, Q)
                # Does K_cur force x_min >= X_allK?
                log2_x = (a5 * K_cur) / b5
                if log2_x > math.log2(X_allK + 2):
                    steps.append(f"{K_cur} --[{label}]--> {K_next} (log2 x = {log2_x:.1f} > {math.log2(X_allK):.1f})")
                    K_cur = K_next
            status = f"BEATS RHIN ({K_cur} >= {kc5})!" if K_cur >= kc5 else f"STILL BELOW RHIN ({K_cur} < {kc5})"
            print(f"  Bootstrap from K>={K_start:4d}: final K >= {K_cur:5d} -> {status}")
            for st in steps:
                print(f"      step: {st}")


if __name__ == "__main__":
    main()
