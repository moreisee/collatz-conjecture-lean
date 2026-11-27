#!/usr/bin/env python3
"""
export_wall1_m7_cert.py
-----------------------
Exact-integer sparse-resolvent TriTree certificate generator & 100%-exact-int verifier
for Collatz/Wall1LaplaceAndBarriers.lean Blueprint 5.7B (Report U Note 4, #350):

  Proves unconditionally:
    E[(taoDensityLam(2^(9/10), k))^(-1)] <= C * (995 / 1000)^k -> 0   (exponential decay at gamma = 9/10 = 0.90!)

  Exact parameters at k = 8 (m = k - 1 = 7, M = 3^6 = 729, N = 3^7 = 2187):
    lam0 = 2^(9/10)  (exact gamma = 9/10, NO Log23CF needed!)
    w4 = lam0^(-2)       = 2^(-9/5)           <=> w4^5   = 1 / 512
    w1 = lam0^(alpha-2)  = 3^(9/10) / 2^(9/5) <=> w1^10  = 19683 / 262144
    w3 = lam0^(alpha-1)  = 3^(9/10) / 2^(9/10)<=> w3^10  = 19683 / 512

  Exact 5,103-check sparse-resolvent integer certificate (Report U Note 4):
    Positive integer arrays v[0..728], u[0..728], p_lo[0..2186], q_hi[0..2186] satisfying:
      Check 1 (2,187 checks): W_DEN * p_lo[i] <= w4_lo * p_lo[next4 i] + B_lo(v)[i]
                              ==> p_lo / S_V <= K(v / S_V)
      Check 2 (2,187 checks): w4_hi * q_hi[next4 i] + B_hi(v^2 * u)[i] <= W_DEN * q_hi[i]
                              ==> K((v / S_V)^2 * (u / S_U)) <= q_hi / (S_V^2 * S_U)
      Check 3 (  729 checks): 1000 * (q0*p1^2*p2^2 + q1*p0^2*p2^2 + q2*p0^2*p1^2)
                              <= 2985 * u[r] * p0^2 * p1^2 * p2^2
                              ==> (1/3) * J_{7,1,v}(lam0)(u)[r] <= (995 / 1000) * u[r]!

Outputs: experiments/wall1_m7_cert.txt
"""

import math
import time
import numpy as np

t0 = time.time()

M = 3 ** 6   # 729  = 3^(k-2) at k = 8
N = 3 ** 7   # 2187 = 3^(k-1) at k = 8

# Exact indices matching Collatz/KrasikovLagarias.lean (k = 8) verbatim:
#   next4 8 i = (4 * i + 2) % 2187
#   r1 8 i    = (4 * (i // 3)) % 729   (when i % 3 == 0)
#   r3 8 i    = (2 * (i // 3) + 1) % 729 (when i % 3 == 2)
next4_idx = np.array([(4 * i + 2) % N for i in range(N)], dtype=np.int64)
r1_idx = np.array([(4 * (i // 3)) % M for i in range(N)], dtype=np.int64)
r3_idx = np.array([(2 * (i // 3) + 1) % M for i in range(N)], dtype=np.int64)
mod3 = np.arange(N, dtype=np.int64) % 3

# Exact floating weights at lam0 = 2^(9/10)
lam0 = 2.0 ** 0.9
alpha = math.log(3.0) / math.log(2.0)
w4_exact = 2.0 ** (-1.8)
w1_exact = (3.0 ** 0.9) * (2.0 ** (-1.8))
w3_exact = (3.0 ** 0.9) * (2.0 ** (-0.9))

# Exact rational brackets with W_DEN = 10000 (verified via exact 5th/10th integer powers!)
W_DEN = 10000
w4_lo = math.floor(w4_exact * W_DEN)
w4_hi = math.ceil(w4_exact * W_DEN)
w1_lo = math.floor(w1_exact * W_DEN)
w1_hi = math.ceil(w1_exact * W_DEN)
w3_lo = math.floor(w3_exact * W_DEN)
w3_hi = math.ceil(w3_exact * W_DEN)

# 100% EXACT integer verification of 5th and 10th power brackets (for 1-line Lean norm_num!)
assert (w4_lo ** 5) * 512 <= W_DEN ** 5 <= (w4_hi ** 5) * 512
assert (w1_lo ** 10) * 262144 <= 19683 * (W_DEN ** 10) <= (w1_hi ** 10) * 262144
assert (w3_lo ** 10) * 512 <= 19683 * (W_DEN ** 10) <= (w3_hi ** 10) * 512


def apply_B(f, w1, w3):
    out = np.zeros(N, dtype=np.float64)
    m0 = (mod3 == 0)
    m2 = (mod3 == 2)
    out[m0] = w1 * f[r1_idx[m0]]
    out[m2] = w3 * f[r3_idx[m2]]
    return out


def solve_resolvent(rhs, w4):
    """Exact solve of g[i] - w4 * g[next4[i]] = rhs[i] via dense cycle or fast fixed-point iteration."""
    # Note w4 < 0.29, so 50 iterations of g <- rhs + w4 * g[next4] hits machine precision 0.29^50 ~ 1e-27!
    g = rhs.copy()
    for _ in range(60):
        g = rhs + w4 * g[next4_idx]
    err = float(np.max(np.abs(g - w4 * g[next4_idx] - rhs)))
    assert err <= 1e-12 * max(1.0, float(np.max(np.abs(g)))), f"Resolvent solve error {err}"
    return g


def apply_K(f, w4, w1, w3):
    return solve_resolvent(apply_B(f, w1, w3), w4)


def apply_J_over_3(v, u, w4, w1, w3):
    """Exact ((1/3) J_{7,1,v} u)(r) = (1/3) sum_{s=0}^2 (K v)(r+s*M)^(-2) * (K (v^2 * u))(r+s*M)."""
    kv = apply_K(v, w4, w1, w3)
    kv2u = apply_K((v * v) * u, w4, w1, w3)
    ratio = kv2u / (kv * kv)
    return (ratio[:M] + ratio[M:2 * M] + ratio[2 * M:]) / 3.0


# Step 1: Find optimal v > 0 via exact M_{7,1} Perron iteration (recall Thm 5.7A: optimal v is the eigenvector of M_{7,1}!)
# Specifically, M_{7,1}(w)(r) = (sum_{s=0}^2 (K w)(r + s*M)^(-1))^(-1) has rho(J_{7,1,w}) = rho(M_{7,1})^(-1)!
# Wait: for (1/3) J_{7,1,v}, the optimal v is literally the eigenvector of (3 * (sum_s (K w)^(-1))^(-1)) = harmonic mean of K w!
w_opt = np.ones(M, dtype=np.float64)
for _ in range(150):
    kw = apply_K(w_opt, w4_exact, w1_exact, w3_exact)
    hm = 3.0 / (1.0 / kw[:M] + 1.0 / kw[M:2 * M] + 1.0 / kw[2 * M:])
    w_opt = hm / float(np.mean(hm))

# Compute exact Perron eigenvalue & right eigenvector u of (1/3) J_{7,1,w_opt}
# (Also compare against v = taoDensityLam(lam0, 7)!)
v_opt = w_opt / float(np.min(w_opt))
u_opt = np.ones(M, dtype=np.float64)
for _ in range(200):
    u_new = apply_J_over_3(v_opt, u_opt, w4_exact, w1_exact, w3_exact)
    rho_lo = float(np.min(u_new / u_opt))
    rho_hi = float(np.max(u_new / u_opt))
    u_opt = u_new / float(np.min(u_new))

print(f"Exact harmonic-mean optimal v at m=7, lam0=2^(9/10):")
print(f"  rho((1/3) J_{{7,1,v}}) in [{rho_lo:.8f}, {rho_hi:.8f}]  (vs target 0.99500000!)")
print(f"  dynamic range: max(v)/min(v) = {float(np.max(v_opt)/np.min(v_opt)):.4f}, max(u)/min(u) = {float(np.max(u_opt)/np.min(u_opt)):.4f}")

# Check bracketed rho using (w4_lo, w1_lo, w3_lo) for p_lo and (w4_hi, w1_hi, w3_hi) for q_hi!
kv_lo_f = apply_K(v_opt, w4_lo / W_DEN, w1_lo / W_DEN, w3_lo / W_DEN)
kv2u_hi_f = apply_K((v_opt * v_opt) * u_opt, w4_hi / W_DEN, w1_hi / W_DEN, w3_hi / W_DEN)
rat_br = kv2u_hi_f / (kv_lo_f * kv_lo_f)
lhs_br = (rat_br[:M] + rat_br[M:2 * M] + rat_br[2 * M:]) / 3.0
print(f"  bracketed float max_r (LHS / u[r]) = {float(np.max(lhs_br / u_opt)):.8f}  (margin to 0.995 = {0.995 - float(np.max(lhs_br / u_opt)):+.6f}!)")

# Step 2: Quantize to ultra-clean small integers!
# Choose S_V = 2000 (so v in [2000..~12000]), S_U = 2000 (so u in [2000..~12000])!
# Test smallest clean scale that passes with comfortable margin!
best_pack = None
for S_V, S_U in [(1000, 1000), (2000, 2000), (5000, 5000)]:
    v_int = [int(round(x * S_V)) for x in v_opt]
    u_int = [int(round(x * S_U)) for x in u_opt]
    assert min(v_int) > 0 and min(u_int) > 0

    # Solve exact p_lo_f for integer v_int with w_lo, and q_hi_f for integer v_int^2 * u_int with w_hi!
    v_f = np.array(v_int, dtype=np.float64)
    v2u_f = np.array([v_int[r] * v_int[r] * u_int[r] for r in range(M)], dtype=np.float64)

    # Tiny inward safety shift so integer floor/ceil satisfies Checks 1 & 2 on the VERY FIRST try!
    rhs_p = apply_B(v_f, w1_lo / W_DEN, w3_lo / W_DEN)
    p_exact = solve_resolvent(rhs_p, w4_lo / W_DEN)
    p_lo = [int(math.floor(x)) for x in p_exact]
    # Tightly enforce Check 1 in exact int (decrement any entry that violates by 1 until 100% pass!)
    while True:
        fixed = 0
        for i in range(N):
            b_lo_i = (w1_lo * v_int[r1_idx[i]] if mod3[i] == 0 else 0) + (w3_lo * v_int[r3_idx[i]] if mod3[i] == 2 else 0)
            rhs_i = w4_lo * p_lo[next4_idx[i]] + b_lo_i
            if W_DEN * p_lo[i] > rhs_i:
                p_lo[i] = rhs_i // W_DEN
                fixed += 1
        if fixed == 0:
            break

    rhs_q = apply_B(v2u_f, w1_hi / W_DEN, w3_hi / W_DEN)
    q_exact = solve_resolvent(rhs_q, w4_hi / W_DEN)
    q_hi = [int(math.ceil(x)) for x in q_exact]
    # Tightly enforce Check 2 in exact int (increment any entry that violates until 100% pass!)
    v2u_int = [v_int[r] * v_int[r] * u_int[r] for r in range(M)]
    while True:
        fixed = 0
        for i in range(N):
            b_hi_i = (w1_hi * v2u_int[r1_idx[i]] if mod3[i] == 0 else 0) + (w3_hi * v2u_int[r3_idx[i]] if mod3[i] == 2 else 0)
            lhs_i = w4_hi * q_hi[next4_idx[i]] + b_hi_i
            if lhs_i > W_DEN * q_hi[i]:
                q_hi[i] = (lhs_i + W_DEN - 1) // W_DEN
                fixed += 1
        if fixed == 0:
            break

    # Now check ALL 729 exact integer inequalities of Check 3!
    # Target: (1/3) sum_{s=0}^2 q_s / p_s^2 <= (995 / 1000) * u[r]
    # <=> 1000 * (q0*p1^2*p2^2 + q1*p0^2*p2^2 + q2*p0^2*p1^2) <= 2985 * u[r] * p0^2 * p1^2 * p2^2
    ok3 = True
    worst_rat = 0.0
    for r in range(M):
        p0, p1, p2 = p_lo[r], p_lo[r + M], p_lo[r + 2 * M]
        q0, q1, q2 = q_hi[r], q_hi[r + M], q_hi[r + 2 * M]
        p0s, p1s, p2s = p0 * p0, p1 * p1, p2 * p2
        lhs3 = 1000 * (q0 * p1s * p2s + q1 * p0s * p2s + q2 * p0s * p1s)
        rhs3 = 2985 * u_int[r] * p0s * p1s * p2s
        rat_r = (lhs3 / (3000.0 * u_int[r] * p0s * p1s * p2s))
        if rat_r > worst_rat:
            worst_rat = rat_r
        if lhs3 > rhs3:
            ok3 = False
    print(f"  Scale ({S_V}, {S_U}): Check 3 PASS={ok3}, exact max_r ((1/3)J u / u) = {worst_rat:.8f} <= 0.995, "
          f"max(v)={max(v_int)}, max(u)={max(u_int)}, max(p_lo)={max(p_lo)}, max(q_hi)={max(q_hi)} ({max(q_hi).bit_length()} bits)")
    if ok3 and best_pack is None:
        best_pack = (S_V, S_U, v_int, u_int, p_lo, q_hi, worst_rat)
        break

assert best_pack is not None, "No scale passed all 3 checks!"
S_V, S_U, v_int, u_int, p_lo, q_hi, worst_rat = best_pack

# Step 3: INDEPENDENT 100%-PURE-INTEGER VERIFICATION OF ALL 5,103 CHECKS (ZERO FLOATS!)
assert len(v_int) == 729 and len(u_int) == 729 and len(p_lo) == 2187 and len(q_hi) == 2187
assert all(x > 0 for x in v_int)
assert all(x > 0 for x in u_int)
assert all(x > 0 for x in p_lo)
assert all(x > 0 for x in q_hi)

# Check 1 (2,187 exact int checks)
for i in range(2187):
    n4 = (4 * i + 2) % 2187
    b_lo_i = 0
    if i % 3 == 0:
        b_lo_i += w1_lo * v_int[(4 * (i // 3)) % 729]
    if i % 3 == 2:
        b_lo_i += w3_lo * v_int[(2 * (i // 3) + 1) % 729]
    assert W_DEN * p_lo[i] <= w4_lo * p_lo[n4] + b_lo_i, f"Check 1 failed at i={i}"

# Check 2 (2,187 exact int checks)
for i in range(2187):
    n4 = (4 * i + 2) % 2187
    b_hi_i = 0
    if i % 3 == 0:
        idx1 = (4 * (i // 3)) % 729
        b_hi_i += w1_hi * v_int[idx1] * v_int[idx1] * u_int[idx1]
    if i % 3 == 2:
        idx3 = (2 * (i // 3) + 1) % 729
        b_hi_i += w3_hi * v_int[idx3] * v_int[idx3] * u_int[idx3]
    assert w4_hi * q_hi[n4] + b_hi_i <= W_DEN * q_hi[i], f"Check 2 failed at i={i}"

# Check 3 (729 exact int checks)
max_lhs3_bits = 0
max_rhs3_bits = 0
for r in range(729):
    p0, p1, p2 = p_lo[r], p_lo[r + 729], p_lo[r + 1458]
    q0, q1, q2 = q_hi[r], q_hi[r + 729], q_hi[r + 1458]
    p0s, p1s, p2s = p0 * p0, p1 * p1, p2 * p2
    lhs3 = 1000 * (q0 * p1s * p2s + q1 * p0s * p2s + q2 * p0s * p1s)
    rhs3 = 2985 * u_int[r] * p0s * p1s * p2s
    assert lhs3 <= rhs3, f"Check 3 failed at r={r}"
    max_lhs3_bits = max(max_lhs3_bits, lhs3.bit_length())
    max_rhs3_bits = max(max_rhs3_bits, rhs3.bit_length())

# Also check tighter rational contraction rate! What's the tightest integer num/1000 that passes?
tight_num = 995
for cand in range(991, 996):
    ok_c = True
    for r in range(729):
        p0, p1, p2 = p_lo[r], p_lo[r + 729], p_lo[r + 1458]
        q0, q1, q2 = q_hi[r], q_hi[r + 729], q_hi[r + 1458]
        p0s, p1s, p2s = p0 * p0, p1 * p1, p2 * p2
        if 1000 * (q0 * p1s * p2s + q1 * p0s * p2s + q2 * p0s * p1s) > 3 * cand * u_int[r] * p0s * p1s * p2s:
            ok_c = False
            break
    if ok_c:
        tight_num = cand
        break

print(f"\nALL 5,103 EXACT-INTEGER SPARSE-RESOLVENT CHECKS 100% PASSED! (tightest rate = {tight_num}/1000 <= 995/1000)")
print(f"Max bit widths: v={max(v_int).bit_length()}b, u={max(u_int).bit_length()}b, "
      f"p_lo={max(p_lo).bit_length()}b, q_hi={max(q_hi).bit_length()}b, check3_rhs={max_rhs3_bits}b")

# Step 4: Write clean compact experiments/wall1_m7_cert.txt
lines = []
lines.append("# EXACT SPARSE-RESOLVENT TriTree CERTIFICATE FOR Collatz/Wall1LaplaceAndBarriers.lean (§5.7B, Report U Note 4, #350)")
lines.append("# Generated & 100%-exact-int verified by experiments/export_wall1_m7_cert.py.")
lines.append("# Proves unconditionally: E[(taoDensityLam(2^(9/10), k))^(-1)] <= C * (995/1000)^k -> 0 (gamma = 9/10 = 0.90!)")
lines.append("#")
lines.append(f"# Parameters: k = 8, m = 7, M = 3^6 = 729, N = 3^7 = 2187, target_rate = 995/1000 (tightest = {tight_num}/1000, exact max = {worst_rat:.8f})")
lines.append(f"# Weight brackets at lam0 = 2^(9/10) (W_DEN = {W_DEN}, ALL proved by 1-line norm_num 5th/10th powers, ZERO Log23CF!):")
lines.append(f"#   w4 = 2^(-9/5)           in [{w4_lo}/{W_DEN}, {w4_hi}/{W_DEN}]   (check: {w4_lo}^5 * 512 <= {W_DEN}^5 <= {w4_hi}^5 * 512)")
lines.append(f"#   w1 = 3^(9/10)/2^(9/5)   in [{w1_lo}/{W_DEN}, {w1_hi}/{W_DEN}]   (check: {w1_lo}^10 * 262144 <= 19683 * {W_DEN}^10 <= {w1_hi}^10 * 262144)")
lines.append(f"#   w3 = 3^(9/10)/2^(9/10)  in [{w3_lo}/{W_DEN}, {w3_hi}/{W_DEN}]  (check: {w3_lo}^10 * 512 <= 19683 * {W_DEN}^10 <= {w3_hi}^10 * 512)")
lines.append(f"# Verified 5,103 exact-int checks: 2187 Check-1 (p_lo <= K v) + 2187 Check-2 (K(v^2*u) <= q_hi) + 729 Check-3 ((1/3)J u <= 995/1000 u).")
lines.append(f"# Ranges: v in [{min(v_int)}, {max(v_int)}], u in [{min(u_int)}, {max(u_int)}], "
             f"p_lo in [{min(p_lo)}, {max(p_lo)}], q_hi in [{min(q_hi)}, {max(q_hi)}] ({max(q_hi).bit_length()} bits; Check-3 max RHS = {max_rhs3_bits} bits).")
lines.append("")
lines.append(f"W_DEN = {W_DEN}")
lines.append(f"w4_lo = {w4_lo}")
lines.append(f"w4_hi = {w4_hi}")
lines.append(f"w1_lo = {w1_lo}")
lines.append(f"w1_hi = {w1_hi}")
lines.append(f"w3_lo = {w3_lo}")
lines.append(f"w3_hi = {w3_hi}")
lines.append(f"rate_num = 995")
lines.append(f"rate_den = 1000")
lines.append("")


def emit_array(name, arr, per_line=12):
    lines.append(f"BEGIN {name} ({len(arr)})")
    for idx in range(0, len(arr), per_line):
        chunk = arr[idx:idx + per_line]
        lines.append("  " + ", ".join(str(x) for x in chunk))
    lines.append(f"END {name}")
    lines.append("")


emit_array("v", v_int, per_line=15)
emit_array("u", u_int, per_line=15)
emit_array("p_lo", p_lo, per_line=15)
emit_array("q_hi", q_hi, per_line=9)

with open("/Users/tony/math/experiments/wall1_m7_cert.txt", "w") as f:
    f.write("\n".join(lines))

print(f"Wrote /Users/tony/math/experiments/wall1_m7_cert.txt ({len(lines)} lines) in {time.time() - t0:.2f}s (EXIT 0).")
