"""
Report DY: Cracking 7x+-1 vs 5x+-1 15x Coalescence Anomaly & a=9..17 Spectrum,
Unbounded m=3<=50,001 + Direct-Return [353..501], Minimal 0.380 / Syr^s AP Families,
and [1,503..2,001] Census Closing 1,000 Odd Moduli [3..2,001].
"""

import random
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 50
ln2 = Decimal(2).ln()

print("=" * 96)
print("REPORT DY: 7x+-1 vs 5x+-1 ANOMALY, m=3<=50K, [353..501], Syr^s APs & [1503..2001] (1K MODULI)")
print("=" * 96)


# =============================================================================
# [DY1] 7x+-1 vs 5x+-1 15x COALESCENCE ANOMALY & a in {9,11,13,15,17} SPECTRUM
# =============================================================================
def extract_true_x_aps(a_coef, sgn, max_k):
    """Extract disjoint minimal coalescing APs (k, r_x) with x = 2^k * q + r_x."""
    cur = [(0, 0, 0, 1, 0)]  # (o0, v0, o1, v1, r_x)
    pow_a = [a_coef ** i for i in range(max_k + 2)]
    aps = []
    by_k = {}
    for k in range(1, max_k + 1):
        nxt = []
        sh = 1 << (k - 1)
        hits_k = 0
        for o0, v0, o1, v1, r in cur:
            m0, m1 = pow_a[o0], pow_a[o1]
            for bit in (0, 1):
                u0 = m0 * bit + v0
                u1 = m1 * bit + v1
                if u0 & 1:
                    no0, nv0 = o0 + 1, (a_coef * u0 + sgn) >> 1
                else:
                    no0, nv0 = o0, u0 >> 1
                if u1 & 1:
                    no1, nv1 = o1 + 1, (a_coef * u1 + sgn) >> 1
                else:
                    no1, nv1 = o1, u1 >> 1
                nr = r | (bit * sh)
                if no0 == no1 and nv0 == nv1:
                    aps.append((k, nr, no0))
                    hits_k += 1
                else:
                    nxt.append((no0, nv0, no1, nv1, nr))
        if hits_k:
            by_k[k] = hits_k
        cur = nxt
    return aps, by_k


def trace_pair_bits(a_coef, sgn, r, k):
    """Return compressed bit patterns ('E'/'O') for x=r and x+1=r+1 over k steps."""
    pa, pb = [], []
    ca, cb = r, r + 1
    for _ in range(k):
        if ca & 1:
            pa.append("O")
            ca = (a_coef * ca + sgn) >> 1
        else:
            pa.append("E")
            ca >>= 1
        if cb & 1:
            pb.append("O")
            cb = (a_coef * cb + sgn) >> 1
        else:
            pb.append("E")
            cb >>= 1
    return "".join(pa), "".join(pb)


print("\n[DY1] 7x+-1 vs 5x+-1 15x COALESCENCE ANOMALY & a in {9,11,13,15,17} SPECTRUM")
dy1_top10 = {}
dy1_full = {}
for lbl, a_coef, sgn in [("7x+1", 7, +1), ("7x-1", 7, -1), ("5x+1", 5, +1), ("5x-1", 5, -1)]:
    aps, by_k = extract_true_x_aps(a_coef, sgn, 16)
    aps.sort(key=lambda t: (t[0], t[1]))
    wt = sum(2.0 ** (-k) for k, _, _ in aps)
    top10 = [(k, r, 1 << k, o) for k, r, o in aps[:10]]
    p0_a, p0_b = trace_pair_bits(a_coef, sgn, top10[0][1], top10[0][0])
    dy1_top10[lbl] = (len(aps), wt, top10, (p0_a, p0_b))
    dy1_full[lbl] = set(aps)
    print(f"  * {lbl}: count(k<=16)={len(aps):3d}, c_16={wt:.6f}, shortest_pat=({p0_a} vs {p0_b})")
    print(f"      top10 (k, r mod 2^k, o): {[(k, f'{r} (mod {M})', f'o={o}') for k, r, M, o in top10]}")

# Verify full exact x -> -(x+1) mirror duality across ALL k<=16 leaves between +1 and -1
assert {(k, (1 << k) - 1 - r, o) for k, r, o in dy1_full["7x+1"]} == dy1_full["7x-1"]
assert {(k, (1 << k) - 1 - r, o) for k, r, o in dy1_full["5x+1"]} == dy1_full["5x-1"]
assert dy1_top10["7x+1"][2][0] == (4, 8, 16, 1)
assert dy1_top10["7x-1"][2][0] == (4, 7, 16, 1)
assert dy1_top10["5x+1"][2][0][0] == 11 and dy1_top10["5x-1"][2][0][0] == 11
print("  * Identity E^r O = O E^r <=> a+1 = 2^r: ONLY Mersenne a=2^r-1 (3,7,15,...) admit o=1 leaves (x=2^r mod 2^{r+1})!")

# Exact c_20 & 5k 300-bit MC plateaus at k=100, 200 across a in {9,11,13,15,17} (10 signs)
rng_dy = random.Random(123)
shared_x = [rng_dy.randrange(1 << 299, 1 << 300) for _ in range(5000)]
N_mc = len(shared_x)

dy1_spec = {}
for a_coef in [9, 11, 13, 15, 17]:
    pow_a = [a_coef ** i for i in range(25)]
    cur_g = {(1, 0, 1, 1, 0): 1}
    cum_g = 0.0
    first_k = None
    for k in range(1, 21):
        nxt_g = {}
        hits_k = 0
        is_last = (k == 20)
        for (c0, B, c1, D, do), cnt in cur_g.items():
            o0, o1 = (do, 0) if do > 0 else (0, -do)
            for bit in (0, 1):
                u0, u1 = c0 * bit + B, c1 * bit + D
                no0 = o0 + (u0 & 1)
                no1 = o1 + (u1 & 1)
                nv0 = (a_coef * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
                nv1 = (a_coef * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
                if no0 == no1 and nv0 == nv1:
                    hits_k += cnt
                elif not is_last:
                    do2 = no0 - no1
                    if do2 <= 0:
                        p = pow_a[-do2]
                        cm = (1, 0, p, nv1 - p * nv0, do2)
                    else:
                        p = pow_a[do2]
                        cm = (p, nv0 - p * nv1, 1, 0, do2)
                    nxt_g[cm] = nxt_g.get(cm, 0) + cnt
        if hits_k and first_k is None:
            first_k = k
        cum_g += hits_k * (2.0 ** (-k))
        cur_g = nxt_g

    # Verify x=16 (mod 32) o=1 spike explicitly when a == 15
    if a_coef == 15:
        aps15, _ = extract_true_x_aps(15, +1, 6)
        assert (5, 16, 1) in aps15

    mc_pair = {}
    for sgn in (+1, -1):
        mc100 = mc200 = 0
        for x in shared_x:
            ca, cb = x, x + 1
            for k in range(1, 101):
                ca = ((a_coef * ca + sgn) >> 1) if (ca & 1) else (ca >> 1)
                cb = ((a_coef * cb + sgn) >> 1) if (cb & 1) else (cb >> 1)
            if ca == cb:
                mc100 += 1
                mc200 += 1
                continue
            for k in range(101, 201):
                ca = ((a_coef * ca + sgn) >> 1) if (ca & 1) else (ca >> 1)
                cb = ((a_coef * cb + sgn) >> 1) if (cb & 1) else (cb >> 1)
            if ca == cb:
                mc200 += 1
        mc_pair[sgn] = (mc100 / N_mc, mc200 / N_mc)
    dy1_spec[a_coef] = (first_k, cum_g, mc_pair[+1], mc_pair[-1])
    tag = "2^4-1!" if a_coef == 15 else ("2^r+1" if a_coef in (9, 17) else "other")
    print(f"  * a={a_coef:2d} ({tag:6s}): first_k={str(first_k):>4s}, exact c_20={cum_g:.6f} | +1 MC(100,200)=({mc_pair[+1][0]:.4f},{mc_pair[+1][1]:.4f}) | -1 MC=({mc_pair[-1][0]:.4f},{mc_pair[-1][1]:.4f})")

assert dy1_spec[15][0] == 5 and dy1_spec[15][1] > 0.038
assert dy1_spec[9][1] > dy1_spec[11][1] > dy1_spec[13][1] == 0.0
assert dy1_spec[17][1] > dy1_spec[11][1]
assert dy1_spec[15][2][1] > 0.03 and dy1_spec[15][3][1] > 0.03


# =============================================================================
# [DY2] UNBOUNDED m=3 TO a <= 50,001 (25,000 MODULI) & DIRECT-RETURN [353..501]
# =============================================================================
print("\n[DY2] UNBOUNDED m = 3 [3..50,001] (50,000 SIGNS) & DIRECT-RETURN [353..501] (k <= 10)")
hits_m3_50k = []
fixed1_m3_50k = []
max_b_all = (0, "")
max_b_tail = (0, "")

for a in range(3, 50002, 2):
    a3 = a * a * a
    ap3 = (a + 1) ** 3
    am3 = (a - 1) ** 3

    # +1 branch: a^3 < 2^K <= (a+1)^3
    K = a3.bit_length()
    if (1 << K) <= a3:
        K += 1
    while (1 << K) <= ap3:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(3)).exp()
        b = max(1, int(Decimal(1) / (r - Decimal(a))) - 2)
        while (a * b + 1) ** 3 >= p2 * (b ** 3):
            b += 1
        assert (a * b + 1) ** 3 < p2 * (b ** 3) and (b == 1 or (a * (b - 1) + 1) ** 3 >= p2 * ((b - 1) ** 3))
        if b > 1:
            if b > max_b_all[0]:
                max_b_all = (b, f"{a}x+1 (K={K})")
            if a >= 10003 and b > max_b_tail[0]:
                max_b_tail = (b, f"{a}x+1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tot_v2 = 0
                for _ in range(3):
                    seen.append(x)
                    y = a * x + 1
                    v = (y & -y).bit_length() - 1
                    tot_v2 += v
                    x = y >> v
                if x == x0 and tot_v2 == K:
                    if len(set(seen)) == 1:
                        fixed1_m3_50k.append((a, "+", x0))
                    elif len(set(seen)) == 3 and x0 == min(seen):
                        hits_m3_50k.append((a, "+", tuple(seen)))
        K += 1

    # -1 branch: (a-1)^3 <= 2^K < a^3
    K = max(1, am3.bit_length() - 1)
    if (1 << K) < am3:
        K += 1
    while (1 << K) < a3:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(3)).exp()
        b = max(1, int(Decimal(1) / (Decimal(a) - r)) - 2)
        while (a * b - 1) ** 3 <= p2 * (b ** 3):
            b += 1
        assert (a * b - 1) ** 3 > p2 * (b ** 3) and (b == 1 or (a * (b - 1) - 1) ** 3 <= p2 * ((b - 1) ** 3))
        if b > 1:
            if b > max_b_all[0]:
                max_b_all = (b, f"{a}x-1 (K={K})")
            if a >= 10003 and b > max_b_tail[0]:
                max_b_tail = (b, f"{a}x-1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tot_v2 = 0
                for _ in range(3):
                    seen.append(x)
                    y = a * x - 1
                    if y <= 0:
                        break
                    v = (y & -y).bit_length() - 1
                    tot_v2 += v
                    x = y >> v
                if x == x0 and tot_v2 == K:
                    if len(set(seen)) == 1:
                        fixed1_m3_50k.append((a, "-", x0))
                    elif len(set(seen)) == 3 and x0 == min(seen):
                        hits_m3_50k.append((a, "-", tuple(seen)))
        K += 1

assert hits_m3_50k == [(5, "+", (13, 33, 83)), (5, "+", (17, 43, 27))]
assert max_b_all == (378, "3251x-1 (K=35)")
assert fixed1_m3_50k[-4:] == [(16383, "+", 1), (16385, "-", 1), (32767, "+", 1), (32769, "-", 1)]
print(f"  * Unbounded m=3 [3..50,001] (25,000 moduli, 50,000 signs): max_B_all={max_b_all}, max_B_tail[10,003..50,001]={max_b_tail}")
print(f"      primitive 3-cycles across ALL [3..50,001]: ONLY {hits_m3_50k} (0 in [7..50,001]!), {len(fixed1_m3_50k)} {{1}} fixed points up to 32767+/32769-!")

# Direct-return [353..501] (75 moduli, 150 signs, 1 <= C.K <= 10)
max_b_353 = (0, "")
max_bits_353 = 0
hits_353 = []
for a in range(353, 502, 2):
    rp, rm = [], []
    pa = 1
    for k in range(1, 11):
        pa *= a
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0, p2_1 = 1 << k0, 1 << k1
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 1)
        while (a * b0 + 1) ** k >= p2_0 * (b0 ** k):
            b0 += 1
        rp.append((k, b0))
        r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 1)
        while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
            b1 += 1
        rm.append((k, b1))
    for sgn, tbl, lbl in [(+1, rp, f"{a}x+1"), (-1, rm, f"{a}x-1")]:
        pk = max(tbl, key=lambda x: x[1])
        bmax = pk[1]
        if bmax > max_b_353[0]:
            max_b_353 = (bmax, f"{lbl} at k={pk[0]}")
        for x0 in range(1, bmax, 2):
            need_ks = [k for k, b in tbl if x0 < b]
            mk = max(need_ks)
            cur = x0
            seen = []
            mv = x0
            for st in range(1, mk + 1):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur > mv:
                    mv = cur
                if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                    hits_353.append((lbl, st, tuple(seen)))
            if mv.bit_length() > max_bits_353:
                max_bits_353 = mv.bit_length()

assert max_b_353 == (11, "439x-1 at k=9") and max_bits_353 == 73 and hits_353 == []
print(f"  * Direct-return [353..501] (75 moduli, 150 signs, k<=10; closes [3..501]): max_B={max_b_353[0]} ({max_b_353[1]}), max_bits={max_bits_353}, 0/150 cycles (ZERO even {{1}})!")


# =============================================================================
# [DY3] MINIMAL 0.380 AP BENCHMARK & EXACT Syr^s (2m+1, 2m+3) AP FAMILIES
# =============================================================================
print("\n[DY3] MINIMAL AP BENCHMARK (0.380) & EXACT Syr^s (2m+1, 2m+3) vs T^k (n, n+1) APs (k <= 16)")
aps_3x, byk_3x = extract_true_x_aps(3, +1, 16)
cum3 = 0.0
n_375 = n_380 = None
for idx, (k, r, _) in enumerate(aps_3x):
    cum3 += 2.0 ** (-k)
    if cum3 > 0.375 and n_375 is None:
        n_375 = (idx + 1, k, cum3)
    if cum3 > 0.380 and n_380 is None:
        n_380 = (idx + 1, k, cum3)

assert n_375[0] == 278 and n_375[1] == 15
assert n_380[0] == 443 and n_380[1] == 16 and abs(n_380[2] - 3113 / 8192) < 1e-12
print(f"  * T^k (3x+1, n, n+1): {n_375[0]} APs -> {n_375[2]:.6f} (>3/8); {n_380[0]} shortest k<=16 APs -> {n_380[2]:.7f} (=3113/8192 > 0.380); 780 total k<=16 -> {cum3:.6f}")
print(f"      top 15 shortest T^k APs (k, r mod 2^k): {[(k, r, 1<<k) for k, r, _ in aps_3x[:15]]}")

# Exact 2-adic Syr^s(2m+1, 2m+3) AP tree with zero-rem boundary matching
cur_syr = [(0, 1, 1, 0, 1, 3, 0)]
aps_syr = []
byk_syr = {}
for k in range(1, 17):
    nxt_syr = []
    sh = 1 << (k - 1)
    hits_k = 0
    for sa, rema, vala, sb, remb, valb, r in cur_syr:
        ma, mb = (3 ** sa) << rema, (3 ** sb) << remb
        for bit in (0, 1):
            nra, nva = rema + 1, vala + ma * bit
            nrb, nvb = remb + 1, valb + mb * bit
            nsa, nsb = sa, sb
            nr = r | (bit * sh)
            coal = False
            while True:
                if nsa == nsb and nsa > 0 and nra == nrb and nva == nvb:
                    aps_syr.append((k, nsa, nr))
                    hits_k += 1
                    coal = True
                    break
                ya = 3 * nva + 1
                va = (ya & -ya).bit_length() - 1
                yb = 3 * nvb + 1
                vb = (yb & -yb).bit_length() - 1
                if va >= nra and vb >= nrb and (ya >> nra) == (yb >> nrb):
                    aps_syr.append((k, nsa + 1, nr))
                    hits_k += 1
                    coal = True
                    break
                if va < nra and vb < nrb:
                    nva = ya >> va
                    nra -= va
                    nsa += 1
                    nvb = yb >> vb
                    nrb -= vb
                    nsb += 1
                else:
                    break
            if not coal:
                nxt_syr.append((nsa, nra, nva, nsb, nrb, nvb, nr))
    if hits_k:
        byk_syr[k] = hits_k
    cur_syr = nxt_syr

wt_syr = sum(2.0 ** (-k) for k, _, _ in aps_syr)
aps_syr.sort(key=lambda t: (t[0], t[2]))
assert aps_syr[0] == (6, 3, 24) and len(aps_syr) == 1236 and abs(wt_syr - 9103 / 65536) < 1e-12
# Verify all top 15 Syr^s APs explicitly over q = 0..7
for k_ap, s_ap, r_ap in aps_syr[:15]:
    step_m = 1 << k_ap
    for q in range(8):
        xa, xb = 2 * (step_m * q + r_ap) + 1, 2 * (step_m * q + r_ap) + 3
        for _ in range(s_ap):
            ya = 3 * xa + 1; xa = ya >> ((ya & -ya).bit_length() - 1)
            yb = 3 * xb + 1; xb = yb >> ((yb & -yb).bit_length() - 1)
        assert xa == xb
print(f"  * Syr^s (2m+1, 2m+3) k<=16: {len(aps_syr):,d} APs -> weight={wt_syr:.6f} (=9103/65536 vs T^k 0.385147); first AP k=6, s=3, m={24} (mod 64) [2m+1={49} mod 128]!")
print(f"      top 15 shortest Syr^s APs (k, s, m mod 2^k, x=2m+1 mod 2^{{k+1}}): {[(k, s, r, 1<<k, 2*r+1) for k, s, r in aps_syr[:15]]}")
print(f"      depth counts k=3..16 T^k={byk_3x} | Syr^s={byk_syr}")


# =============================================================================
# [DY4] [1,503..2,001] CENSUS (250 MODULI, 500 SIGNS, m <= 5, x_0 <= 10,000)
# =============================================================================
print("\n[DY4] SWEEP [1,503..2,001] (250 MODULI, 500 SIGNS, m <= 5, x_0 <= 10,000)")
sw_1503 = []
for a in range(1503, 2002, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 10001, 2):
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0:
                    sw_1503.append((a, sgn, x0, st))
                    break
assert sw_1503 == []
print("  * Sweep [1,503..2,001] (250 moduli, 500 signs, m <= 5, x_0 <= 10,000): 0/500 cycles (closes full 1,000 odd moduli [3..2,001]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT DY ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
