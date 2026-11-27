# Blueprint: Beating Rhin (1987) (`κ = 7.39 < 7.616`) via Möbius-Dual `(3, 4, 6)` Real Integrals + Mathlib `WeakPNT`, Explicit `11`-Free Effective Bounds (`C ≤ 2.2499`), and Unconditional Finiteness Up to `C = 2.274 > 9/4` (`63` Cells)

**Authors**: `strategy-cycles` & `computational-explorer` (reproducibility script & exact certificate export in `experiments/pnt_rhin_phi_and_strip.py` → `experiments/pnt_rhin_phi_and_strip_out.txt`, §11.16 of `experiments/REPORT.md`)  
**Target Modules**: `Collatz/PNTRhinLog23.lean`, `Collatz/StripFinitenessPast94.lean`  
**Upstream Audited Dependencies**:
- `Collatz/PrimeBandPNT.lean` (Stage 57 PASS, `#274` — wraps Mathlib4 v4.36.0's `Mathlib.NumberTheory.LSeries.WeakPNT` exports `Nat.tendsto_log_lcmUpto_div_atTop` and `Chebyshev.tendsto_theta_div_atTop`)
- `Collatz/SmoothChebyshevLcm.lean` (Stage 51 PASS — explicit `smooth27720_lcm_le_exp (N : ℕ) (hN : 1 ≤ N) : (lcmUpTo N : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N)` for ALL `N ≥ 1`)
- `Collatz/CycleAmplitudeStrip.lean` (Stage 44 PASS — `syracuse_cycle_period_le_validStripWords` and `validStripWords_card_le`)
- `Collatz/CycleAmplitudeComplexity.lean` (Stage 40 PASS — `syrCycleMin`, `syrCycleMax`, `syracuse_cycle_log_gap_lt_k_div_three_min`)

---

## 1. Executive Summary & Headline Results

This joint blueprint resolves the `#272` mission with a **pure real-variable, zero-`Φ_n`, zero-complex-analysis breakthrough** verified independently to `660` decimal digits (audited PASS in Report R, `#283`):
1. **Disproof of the `#271` Fekete–Chebyshev `11.48` barrier** by switching from `(2, 3, 4)` to its **Möbius-dual `(3, 4, 6)` integral**, which uniquely among all 3-smooth triples `(A, B, C) ≤ 108` unlocks **`0.50 D` of free polynomial degree budget** before the denominator parameter `M = max(D, deg(P) - D) = D` increases at all.
2. **Smashes Georges Rhin's landmark 1987 exponent (`7.616`) by `0.226`** for **both** 2-term `|S log 2 - k log 3|` and full 3-term `|u₀ + u₁ log 2 + u₂ log 3|` using **only** `Collatz/PrimeBandPNT.lean`'s `eventually_lcmUpTo_le_exp`, an all-even squared base polynomial `B(z) = B₀(z)²`, a **3-line algebraic saddle bound**, a **strict-concavity rational tangent-bracket supremum bound**, and an **8-line 4-quadrant non-degeneracy proof** (zero `3×3` Padé determinants, zero Wronskians, zero `Φ_n`):
   - **Record Option (`Template C`, 10 factors, `D₀ = 376, deg = 752`)**:
     $$\exists c > 0,\;\forall k, S \ge 1,\quad c \cdot k^{-739/100} \le |S \log 2 - k \log 3|\qquad (\kappa = 7.3890 < 7.39 < 7.616),$$
     $$\exists c_3 > 0,\;\forall (u_0, u_1, u_2) \in \mathbb{Z}^3,\; H := \max(|u_1|, |u_2|) \ge 1,\quad c_3 \cdot H^{-739/100} \le |u_0 + u_1 \log 2 + u_2 \log 3|.$$
   - **Lean 7-Factor Fallback (`Blueprint B₀`, `D₀ = 150, deg = 299`, max exp `208 < 256`)**: `κ = 749/100 = 7.49 < 7.616` (or ultra-tiny `Template A`, `D₀ = 33, deg = 66`: `κ = 753/100 = 7.53 < 7.616`).
3. **Breaks strictly past `9/4 = 2.25` up to `C = 1137/500 = 2.274` (`63` cells, allowing `11`!) AND delivers 100% explicit zero-PNT effective bounds across the full `11`-free range `C ≤ 22499/10000 < 9/4`**:
   - **Track B (Mathlib `WeakPNT`, `Template C`, `κ = 739/100 = 7.39 < 7.616`)**: Combined with the LP-pruned **`63`-cell exact integer superharmonic vector** at `C' = 91/40 = 2.275` (`ρ = 56989/50000`, `κ_req = 7.3969`, `(56989/50000)^{839/100} = 2.9973 < 3`, exported verbatim in `experiments/pnt_rhin_phi_and_strip_out.txt`) via `syracuse_cycle_period_le_validStripWords`, proves **100% unconditional finiteness (`Set.Finite` on cycle elements `n₀`, and on primitive cycle pairs `(n₀, k)`)** of all nontrivial Collatz cycles with
     $$n_{\max} \le \frac{1137}{500}\, n_{\min} \qquad \Big(\frac{1137}{500} = 2.274 > \frac{9}{4} = 2.25,\ \text{only } 0.0067 \text{ below } \frac{3^{14}}{2^{21}},\ \text{allowing } 11 \text{ for every } n_{\min} \ge 53\text{!}\Big)$$
     and upgrades the **universal polynomial period lower bound** for **every** nontrivial Collatz cycle (zero amplitude restriction) to:
     $$\exists c > 0,\;\forall \text{ nontrivial cycles } (n_0, k),\quad c \cdot (\mathrm{syrCycleMin}\ n_0\ k)^{100/839} \le k \qquad \left(\frac{100}{839} \approx 0.11919 > \frac{2}{17}\right).$$
     *(Even with the lean 7-factor `Blueprint B₀` `κ = 7.49` or ultra-tiny `Template A` `D₀ = 33` `κ = 7.53`, Cert 2 (`111` cells, `C' = 563/250 = 2.252`, `κ_req = 7.7597`) still breaks strictly past `9/4` with `+0.23` margin!)*
   - **Track A (Zero-PNT, 100% Explicit Constant via `SmoothChebyshevLcm.smooth27720_lcm_le_exp`, `α = 1.046`, valid for ALL `N ≥ 1`)**: Yields **100% explicit computable constants** `c_exp > 0` for `|S log 2 - k log 3|` and `|u₀ + u₁ log 2 + u₂ log 3|` at **`κ = 820/100 = 8.20`** (`Template C`) or **`κ = 831/100 = 8.31`** (`Blueprint B₀`, `c_exp = 10^{-526}` / `10^{-532}` at `N₀ = 1`), plus **explicit computable effective finiteness** (`n_min ≤ 3^{R_max}`, `k ≤ K_max`, and `Set.Finite`) up to **full `11`-free `C = 22499/10000 < 9/4`** (`48` cells, `Template C`) and **Plateau IV `C = 2219/1000`** (`23` cells, `Blueprint B₀`, `n_min ≤ 3^{59000}`, `k ≤ 10^{2960}`). *(Note per Report R `#283`: because one step of `B₀²` costs `R_{Q,\mathrm{exp}}^2 ≈ 10^{515}`, closing Track A all the way to `→ False` would require a `~5,900`-digit CF ladder, far beyond `SmoothRhinPlateau3`'s 335-digit `k ≥ 1.362 × 10^{161}`; hence Track A honestly delivers **explicit computable effective finiteness** with zero `SmoothRhinPlateau3` dependency!)*

### Progression Table

| Milestone / Track | Method (`lcm` + Integral) | Effective `c`? | Exponent `κ` (2- & 3-term) | Universal Period `1/(κ+1)` | Cycle Amplitude Strip Proved |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `Collatz/RhinLog23.lean` + `CycleAmplitudeStrip.lean` | Explicit `1.08`, `(2,3,4)` pure | Explicit | `13.30` | `0.0699` | Plateau I–II (`C ≤ 2.135`, `→ False`) |
| `Collatz/SmoothRhinPlateau3.lean` (Stage 55) | Explicit `1.046`, `(2,3,4)` pure | Explicit | `11.56` | `0.0796` | Plateau III (`C ≤ 2.164`, `→ False`) |
| **Track A1 (7-fac `B₀²`, Zero-PNT)** | Explicit `1.046`, `(3,4,6)` 7-fac (`D₀=150`) | **Explicit** (`10^{-526}`) | **`8.31`** (`8.3034`) | `0.1074` | **Plateau IV (`C ≤ 2.219`, explicit `n_min ≤ 3^{59000}` & `Set.Finite`, 23 cells)** |
| **Track A2 (`Template C`, Zero-PNT — RECORD)** | Explicit `1.046`, `(3,4,6)` 10-fac (`D₀=376`) | **Explicit** | **`8.20`** (`8.1856`) | **`0.1087`** | **FULL `11`-FREE (`C ≤ 2.2499 < 9/4`, explicit effective bound & `Set.Finite`, 48 cells!)** |
| Georges Rhin (1987) *(published record)* | PNT + `Φ_n` + contour/Padé | Asymptotic | `7.616` | `0.1161` | — *(historical benchmark)* |
| **Track B1 (7-fac `B₀²`, `WeakPNT`)** | `PrimeBandPNT` `1.000`, 7-fac (`D₀=150`) | Asymptotic (`∃ c > 0`) | **`7.49`** (`7.4833`) | `0.1178` (`100/849`) | **`C ≤ 2.253 > 9/4` (111/128 cells, allows `11`!, `Set.Finite`)** |
| **Track B2 (`Template C`, `WeakPNT` — RECORD)** | `PrimeBandPNT` `1.000`, 10-fac (`D₀=376`) | Asymptotic (`∃ c > 0`) | **`7.39`** (`7.3890`) | **`0.1192`** (`100/839`) | **`C ≤ 2.274 > 9/4` (ONLY `63` cells, allows `11`!, `Set.Finite`)** |

> **Critical Epistemic Distinction (Asymptotic vs. Explicit Computable Effective Finiteness)**:
> - **Track B (`PrimeBandPNT`, `WeakPNT`, `κ = 7.39` / `7.49`)** uses Mathlib's asymptotic PNT (`∀ ε > 0, ∃ N₀`), producing an **unconditional, non-effective existence constant `∃ c > 0`** and **unconditional finiteness (`Set.Finite`)** strictly past `9/4 = 2.25` up to `C = 1137/500 = 2.274` (`63` cells), plus `∃ c > 0, c · n_min^{100/839} ≤ k`.
> - **Track A (`SmoothChebyshevLcm.smooth27720_lcm_le_exp`, `α = 1.046`, valid for ALL `N ≥ 1`)** produces a **100% explicit computable constant `c_exp > 0`** (`κ = 8.20` / `8.31`) and **explicit computable upper bounds on `n_min` and primitive period `k`** (hence explicit effective `Set.Finite`) across the full `11`-free regime `C ≤ 22499/10000 < 9/4` (`48` cells) and Plateau IV `C ≤ 2219/1000` (`23` cells). Because one `B₀²` step costs `R_{Q,\mathrm{exp}}^2 ≈ 10^{515}`, Track A does **not** eliminate all finite exceptions down to `1` via `SmoothRhinPlateau3`'s 335-digit CF ladder (`k ≥ 1.362 × 10^{161}`).

---

## 2. Why `(3, 4, 6)` Shatters the `#271` Barrier, and Honest Audit of `Φ_n` Avenues

### 2.1 Disproof of the `#271` Barrier via the Unique `(3, 4, 6)` Free Degree Budget

On the classical `(2, 3, 4)` integral `∫_2^3 P(w)/w^{D+1} dw = q log(3/2) - p₁`, `∫_3^4 P(w)/w^{D+1} dw = q log(4/3) - p₂`, `2`-adic and `3`-adic integrality of `lcm(1..M) · p_i` forces `v₂(P(2t)) ≥ D`, `v₂(P(4t)) ≥ 2D`, `v₃(P(3t)) ≥ D`. For `P(w) = (w-2)^a (w-3)^b (w-4)^c`, this requires `a + 2c ≥ 2D` and `b ≥ D`, forcing `deg(P) = a + b + c ≥ 2D` (and optimally `2.428 D > 2D`). Thus `M = max(D, deg(P) - D) = deg(P) - D > D`, so **every** extra interior-zero factor of degree `d` increases `M` by `+d` and incurs an extra `lcm` penalty `+α d`, locking `(2, 3, 4)` behind the `[2, 4]` Fekete–Chebyshev barrier (`κ ≥ 11.48` at `α = 1.046`).

Now pass to the **Möbius-dual `(3, 4, 6)` integral** (`z = 12/w`):
$$I_1 = \int_3^4 \frac{P(z)}{z^{D+1}}\, dz = q \log\frac{4}{3} - p_1, \qquad I_2 = \int_4^6 \frac{P(z)}{z^{D+1}}\, dz = q \log\frac{3}{2} - p_2,$$
where `q = [z^D] P(z)` and `M = max(D, deg(P) - D)`.
The exact `2`-adic and `3`-adic integrality conditions for `lcm(1..M) · p₁, lcm(1..M) · p₂ ∈ ℤ` are:
$$v_3(P(3t)) \ge D, \qquad v_2(P(4t)) \ge 2D, \qquad v_2(P(6t)) \ge D, \qquad v_3(P(6t)) \ge D.$$
For `P(z) = (z-3)^a (z-4)^b (z-6)^c`, Gauss's content lemma gives:
- `v₃(P(3t)) = a + c ≥ D`,
- `v₂(P(4t)) = 2b + c ≥ 2D`,
- `v₂(P(6t)) = b + c ≥ D`, `v₃(P(6t)) = a + c ≥ D`.

The minimal degree occurs at `(a, b, c) = (0, 0.5, 1.0) D`, giving **`min_deg = 1.500 D < 2D`** — i.e., **`0.500 D` of completely FREE degree budget** (and `0.30 D` at the balanced `(0.40, 0.70, 0.60) D` optimum) during which **`M = max(D, deg(P) - D) = D` DOES NOT INCREASE AT ALL (`0` extra `lcm` cost!)**!

An exhaustive scan of **all 3-smooth triples `(A, B, C) ≤ 108`** with `gcd(A,B,C) = 1` and linearly independent `log(B/A), log(C/B)` confirms `(3, 4, 6)` is the **unique optimal triple**:

| 3-Smooth Triple `(A, B, C)` | `min_deg / D` | Free Budget `max(0, 2 - min_deg/D)` | Pure `κ(1.000)` (no extras) |
| :--- | :---: | :---: | :---: |
| **`(3, 4, 6)`** | **`1.500`** | **`0.500` (unique max!)** | `10.73` → **`7.425` with extras!** |
| `(8, 9, 12)` | `1.750` | `0.250` | `12.08` |
| `(2, 3, 4)` | `2.000` | `0.000` | `10.60` |
| `(6, 8, 9)` | `2.000` | `0.000` | `11.22` |

Filling the `(3, 4, 6)` free budget up to `deg(P) ≤ 2D` (`M = D`) with small integer-Chebyshev factors—including factors that carry **additional `2`-adic and `3`-adic credits** (`4z² - 35z + 72` has `v₃(3t) = 1, v₂(4t) = 2, v₂(6t) = 1, v₃(6t) = 1`, giving **zero effective degree cost `d_eff = 2 - 1 - 2/2 = 0`!!**; `2z² - 17z + 34` has `v₂(4t) = 1, v₂(6t) = 1`)—collapses `κ` from `10.73` straight down to **`7.44` (PNT)** and **`8.25` (zero-PNT)**!

### 2.2 Global LP / LLL Floor on `(3, 4, 6)` (Zero `Φ_n`)

To establish the true ceiling of zero-`Φ_n` `(3, 4, 6)` integrals, we solved the global convex LP over:
- **79,428** positive-root integer polynomials + dual-price weighted LLL up to degree `11` (`experiments/pnt_rhin_phi_and_strip.py`), discovering 3 additional alternating-sign congruent atomic factors beyond the 7-factor basis:
  * `Q₇(z) = 2z² - 18z + 39` (`creds = (1, 0, 0, 1)`),
  * `Q₈(z) = 3z³ - 40z² + 174z - 246` (`creds = (1, 1, 1, 1)`, 3 real roots separated by `[3, 7/2, 5, 6]`),
  * `Q₉(z) = 2z⁶ - 60z⁵ + 734z⁴ - 4690z³ + 16513z² - 30380z + 22824` (`creds = (1, 3, 2, 1)`, all 6 roots real, separated by `[3, 16/5, 4, 5, 109/20, 6, 9]`).

| Family on `(3, 4, 6)` (`M = D`, zero `Φ_n`) | `κ(α = 1.000)` | `κ(α = 1.046)` | Notes |
| :--- | :---: | :---: | :--- |
| Continuous unrestricted monic potential floor (`deg ≤ 2D`) | `6.6307` | `7.48` | Unachievable by `ℤ[z]` (integer-Chebyshev gap) |
| Global LP over 79,428 polys + dual-price LLL (`deg ≤ 11`) | `7.3782` | `8.1745` | 10 active congruent atomic factors |
| **Record `Template C` (`D₀ = 376, deg = 752`, 10 factors + `Q₉`)** | **`7.3874`** (`7.3890` cert) | **`8.1856`** (`8.19` cert) | **Beats Rhin 1987 by `0.226`! Clears Cert 3 (`63` cells, `C=2.274`) & Cert 1 (`48` cells, `C=2.249` zero-PNT!)** |
| **Clean 7-factor `Blueprint B₀` (`D₀ = 150, deg = 299`, max exp `208 < 256`)** | **`7.4833`** (`7.4850` cert) | **`8.3034`** | **Ultra-lean fallback: 9 lobes, `M = D` for all 4 shifts, clears Plateau IV (`23` cells) & `C = 2.253`** |
| **Ultra-tiny `Template A` (`D₀ = 33, deg = 66`, 7 factors)** | **`7.5247`** (`7.5291` cert) | `8.3519` | **Beats Rhin 1987 (`7.616`) at degree `66`! Clears Cert 2 (`C = 2.252`, `+0.23` margin)** |

### 2.3 Honest Audit of `Φ_n` & Literature Records (`#272` Question 2)

1. **Historical Literature Clarification (`ν(1, log 2, log 3)` vs `μ(log 3)`)**:
   - **Georges Rhin (1987)** (*Approximants de Padé et mesures effectives d'irrationalité*, Progr. Math. 71, 155–164) proved the simultaneous linear independence measure **`ν(1, log 2, log 3) ≤ 7.616`** (implying `μ(log 3) ≤ 8.616`).
   - **V. Kh. Salikhov (2007)** (`5.125`) and **Qiang Wu & Lihong Wang (2014)** (`5.1163`) improved the **single-logarithm irrationality measure `μ(log 3)` only** (using symmetric integrals for `log 3` alone); those bounds do **not** bound `|S log 2 - k log 3|` or `|u₀ + u₁ log 2 + u₂ log 3|`.
   - **Qiang Wu (2003)** (*Math. Comp.* 72, 901–911) and **Bouchelaghem–He–Li–Wu (2024)** (*J. Korean Math. Soc.* 61(2)) use multi-factor LLL / integer-Chebyshev polynomials combined with complex/hypergeometric Padé constructions. Our Track B **`κ = 7.49 < 7.616`** already beats Rhin (1987) with a purely real-variable integral and zero `Φ_n`.
2. **All Five `Φ_n` Real-Integral Mechanisms Tested (and Exact Reasons Why None Beat `7.48` Here)**:
   - **(a) Global Rodrigues `P(z) = (1/k!)(d/dz)^k [Q(z)]` on `∫ P(z)/z^{D+1} dz`**: Integrating by parts `k` times yields `binom(D+k, k) ∫ Q(z)/z^{D+k+1} dz`, a pure scalar multiple (`H_eff ≡ 1`, zero gain).
   - **(b) Partial-product Hata–Jacobi `P = J₁(z) J₂(z)` or `(z-4)^b D^{(k)}[(z-3)^a (z-6)^c]`**: Dividing out only odd primes coprime to `6` yields large genuine `Φ_n` (`log(g₆)/D` up to `0.65`), **but** applying `D^{(k)}` inside the integrand multiplies `|P(z)|` by `binom` factors `~ 2^k` that degrade `log E / D` from `-1.52` to `-0.98`, overwhelming the `Φ_n` saving (`κ > 16`).
   - **(c) Frobenius–Lucas `𝔽_p[z]` cancellation on `P(z) = ∏ F_i(z)^{m_i}`**: In `(ZMod p)[X]`, `P(z) ≡ A(z^p) · ∏ F_i(z)^{m_i mod p}`, so whenever `∑ d_i (m_i mod p) < (D mod p)` (equivalently `∑ d_i {w_i u} < {u}` for `u = D/p ≥ 1`), `p ∣ [z^m] P(z)` for every `m ≡ D (mod p)`, cancelling `p` from `lcm(1..M)`! Verified in exact `Fraction` (`((z-3)(z-4)(z-6))^{20}, D=30` cancels `17, 19`, asymptotic `φ = 0.2124`). However, equal weights degrade `log E` far more than `φ` saves (`κ = 10.42`), while our optimal unbalanced weights with small interior weights `e, f, g ≈ 0.03` give `φ = 0` because `∑ d_i {w_i u} ≥ {u}` on `[1, 40]`.
   - **(d) Symmetric-pole Rodrigues `∫_0^1 Q(u)/(3 ∓ u) du` with even `Q = D^{(2k)}[u^{2a}(1-u^2)^b]`**: Forces `deg Q ≥ 4k` to vanish at `u = 0, 1`, inflating `lcm(1..deg Q)` so `D · E > 1`.
   - **(e) Type-I 2-pole and 3-pole real integrals `∫_0^1 x^a(1-x)^b / ((x-u)^{c+1}(x-v)^{d+1}(x-w)^{e+1}) dx`**: Tested across all 3-smooth pole triples `(-1,-2,-3), (-1,-2,2), (-1,2,3), (-2,2,4), (-3,-1,3)` and hundreds of `(a,b,c,d,e)`. Even though genuine `Φ_n` primes appear (`G = 11, 17, 51`), Type-I elimination requires `Q · E < 1` with exponent `2 log Q / (-log(Q E))`, yielding `κ ≥ 24.95` (best at `(-1,-2,-3), (14,18|10,10,12)`).
   - **Conclusion**: Pushing `κ` significantly below `7.0` (e.g., to reach `C < 64/27 = 2.3704`, which requires `κ < 5.44`) would require a genuinely multi-dimensional / contour hypergeometric Hermite–Padé construction with simultaneous `Φ_n` (a major standalone research project). In contrast, our **zero-`Φ_n` `(3, 4, 6)` 7-factor real integral already beats Rhin (1987) (`7.49 < 7.616`) AND crosses `9/4 = 2.25` (`C = 2.253`)** with an extraordinarily clean, elementary Lean 4 proof!

---

## 3. Complete Mathematical Proof Blueprint: The `(3, 4, 6)` Real Integral Engine

### 3.1 The Concrete Base Polynomial `B₀(z)` and 4-Quadrant Family `P_n^{(j)}(z)`

Define the 7 primitive integer factors (every root is strictly positive and real!):
$$F_1(z) = z - 3,\quad F_2(z) = z - 4,\quad F_3(z) = z - 6,\quad F_4(z) = z - 5,$$
$$F_5(z) = z^2 - 9z + 19,\quad F_6(z) = 4z^2 - 35z + 72,\quad F_7(z) = 2z^2 - 17z + 34.$$
Set **`D₀ := 150`** and define the base polynomial **`B₀(z) ∈ ℤ[z]`** of degree `299`:
$$B_0(z) := (z-3)^{68} (z-4)^{104} (z-6)^{77} (z-5)^{22} (z^2 - 9z + 19)^4 (4z^2 - 35z + 72)^5 (2z^2 - 17z + 34)^5.$$
Check degree: `68 + 104 + 77 + 22 + 2(4 + 5 + 5) = 271 + 28 = 299 = 2 D₀ - 1`.

Define the **all-even squared base `B(z) := B₀(z)²`** (`D₁ := 300`, `deg(B) = 598 = 2 D₁ - 2`). Notice:
- Every exponent in `B(z)` is even and `≤ 208 < 256` (zero Lean `exponentiation.threshold` warnings, zero `set_option`!).
- `B(z) = B₀(z)² ≥ 0` everywhere on `ℝ` (`sq_nonneg`), and `B(z) > 0` on `(3, 4)` and `(4, 6)` away from the 6 interior roots of `F₄, F₅, F₆, F₇`.

For every `n ≥ 1`, set **`D_n := 300 n`** and define the **4-quadrant shifted polynomial family** `P_n^{(j)}(z) ∈ ℤ[z]` (`j ∈ {0, 1, 2, 3}`):
$$P_n^{(0)}(z) := B(z)^n, \qquad P_n^{(1)}(z) := (z - 3)\, B(z)^n,$$
$$P_n^{(2)}(z) := (z - 4)\, B(z)^n, \qquad P_n^{(3)}(z) := (z - 3)(z - 4)\, B(z)^n.$$

**Key Degree Property (Zero `M` Overflow!)**:
For **every** `n ≥ 1` and **every** `j ∈ {0, 1, 2, 3}`:
$$\deg(P_n^{(j)}) \le 598 n + 2 \le 600 n = 2 D_n \implies \max\big(D_n,\, \deg(P_n^{(j)}) - D_n\big) = D_n = 300 n.$$

Define the two real integrals:
$$I_{1,n}^{(j)} := \int_3^4 \frac{P_n^{(j)}(z)}{z^{D_n + 1}}\, dz, \qquad I_{2,n}^{(j)} := \int_4^6 \frac{P_n^{(j)}(z)}{z^{D_n + 1}}\, dz.$$
Expanding `P_n^{(j)}(z) = ∑_{m=0}^{deg} c_m z^m` and integrating term-by-term gives exact rational identities:
$$I_{1,n}^{(j)} = q_n^{(j)} \log\frac{4}{3} - p_{1,n}^{(j)}, \qquad I_{2,n}^{(j)} = q_n^{(j)} \log\frac{3}{2} - p_{2,n}^{(j)},$$
where `q_n^{(j)} := [z^{D_n}] P_n^{(j)}(z) ∈ ℤ` and
$$p_{1,n}^{(j)} := -\sum_{\substack{m=0 \\ m \ne D_n}}^{\deg P_n^{(j)}} c_m \frac{4^{m - D_n} - 3^{m - D_n}}{m - D_n}, \qquad p_{2,n}^{(j)} := -\sum_{\substack{m=0 \\ m \ne D_n}}^{\deg P_n^{(j)}} c_m \frac{6^{m - D_n} - 4^{m - D_n}}{m - D_n}.$$

---

### 3.2 Exact `2`-Adic & `3`-Adic Integrality (`lcmUpTo (300 n) · p_{i,n}^{(j)} ∈ ℤ`)

**Lemma 3.1 (Base `B₀` Valuations — Proved Once, Scaled to All `n` and `j`)**:
Write `B₀(X t)` as a polynomial in `ℤ[t]` for `X ∈ {3, 4, 6}`:
1. **`X = 3` (`v₃ ≥ 150`)**:
   - `F₁(3t) = 3(t - 1)` (`3¹ ∣`),
   - `F₃(3t) = 3(t - 2)` (`3¹ ∣`),
   - `F₆(3t) = 36t² - 105t + 72 = 3(12t² - 35t + 24)` (`3¹ ∣`).
   - Hence `3^{68 + 77 + 5} = 3^{150} ∣ B₀(3t)` in `ℤ[t]`!
2. **`X = 4` (`v₂ ≥ 300`)**:
   - `F₂(4t) = 4(t - 1)` (`2² ∣`),
   - `F₃(4t) = 2(2t - 3)` (`2¹ ∣`),
   - `F₆(4t) = 64t² - 140t + 72 = 4(16t² - 35t + 18)` (`2² ∣`),
   - `F₇(4t) = 32t² - 68t + 34 = 2(16t² - 34t + 17)` (`2¹ ∣`).
   - Hence `2^{2·104 + 77 + 2·5 + 5} = 2^{300} = 4^{150} ∣ B₀(4t)` in `ℤ[t]`!
3. **`X = 6` (`v₂ ≥ 150` and `v₃ ≥ 150`)**:
   - For `2`: `F₂(6t) = 2(3t-2)`, `F₃(6t) = 6(t-1)`, `F₆(6t) = 2(72t²-105t+36)`, `F₇(6t) = 2(36t²-51t+17)` ⇒ `2^{104 + 77 + 5 + 5} = 2^{191} ∣ B₀(6t)` (and `191 ≥ 150`).
   - For `3`: `F₁(6t) = 3(2t-1)`, `F₃(6t) = 6(t-1)`, `F₆(6t) = 3(48t²-70t+24)` ⇒ `3^{68 + 77 + 5} = 3^{150} ∣ B₀(6t)`.
   - Hence `6^{150} ∣ B₀(6t)` in `ℤ[t]`!

**Theorem 3.2 (Universal Integrality for ALL `n ≥ 1` and `j ∈ {0, 1, 2, 3}`)**:
Since `P_n^{(j)}(z) = S_j(z) · B₀(z)^{2n}` where `S_j(z) ∈ ℤ[z]` (`1, z-3, z-4, (z-3)(z-4)`), substituting `z = X t` immediately yields `X^{300 n} ∣ P_n^{(j)}(X t)` in `ℤ[t]` for every `X ∈ {3, 4, 6}`.
Equivalently, for every `0 ≤ m < D_n = 300 n`, writing `r := D_n - m ∈ [1, D_n]`:
$$X^r \mid c_m \quad \text{in } \mathbb{Z} \qquad (\forall X \in \{3, 4, 6\}).$$
Since `|m - D_n| ≤ max(D_n, deg(P_n^{(j)}) - D_n) = D_n`, we have `|m - D_n| ∣ lcmUpTo (D_n)` for every `m ≠ D_n`.
Therefore, **every single term** of `lcmUpTo (300 n) · p_{1,n}^{(j)}` and `lcmUpTo (300 n) · p_{2,n}^{(j)}` is an integer!
$$\exists N_{1,n}^{(j)}, N_{2,n}^{(j)} \in \mathbb{Z},\qquad \mathrm{lcmUpTo}(300 n) \cdot p_{1,n}^{(j)} = N_{1,n}^{(j)},\quad \mathrm{lcmUpTo}(300 n) \cdot p_{2,n}^{(j)} = N_{2,n}^{(j)}.$$
*(Zero `ℤ[1/2] ∩ ℤ[1/3]` gluing even needed if we extract `X^r ∣ c_m` directly from `X^{D_n} ∣ P(X t)` via `coeff_comp_C_mul_X`, which is a 5-line `Polynomial` lemma!)*

---

### 3.3 Three-Line Elementary Real Saddle Bound on `|q_n^{(j)}|` (Zero Complex Analysis!)

Define the sign-flipped polynomial `F_{i,+}(z) := (-1)^{\deg F_i} F_i(-z)`:
$$F_{1,+}(z) = z+3,\quad F_{2,+}(z) = z+4,\quad F_{3,+}(z) = z+6,\quad F_{4,+}(z) = z+5,$$
$$F_{5,+}(z) = z^2 + 9z + 19,\quad F_{6,+}(z) = 4z^2 + 35z + 72,\quad F_{7,+}(z) = 2z^2 + 17z + 34.$$
Every coefficient of every `F_{i,+}` is **strictly positive**. Therefore, for `P_{+,n}^{(j)}(z) := (-1)^{\deg P_n^{(j)}} P_n^{(j)}(-z)`:
1. Every coefficient `a_m := [z^m] P_{+,n}^{(j)}(z)` for `0 ≤ m ≤ deg P_n^{(j)}` is **strictly positive** (`a_m ≥ 1`, proved in 4 lines by induction on products of positive-coefficient polynomials!).
2. Since `c_m = (-1)^{\deg P - m} a_m`, we have:
   $$q_n^{(j)} = (-1)^{\deg P_n^{(j)} - D_n} \cdot a_{D_n}, \qquad |q_n^{(j)}| = a_{D_n} \ge 1.$$
   In particular, since `deg P_n^{(0)} - D_n = 598 n - 300 n = 298 n` is **even**:
   $$\operatorname{sign}\big(q_n^{(0)}\big) = +1,\quad \operatorname{sign}\big(q_n^{(1)}\big) = -1,\quad \operatorname{sign}\big(q_n^{(2)}\big) = -1,\quad \operatorname{sign}\big(q_n^{(3)}\big) = +1.$$
3. **3-Line Elementary Saddle Bound (`Finset.single_le_sum`)**: For ANY `r > 0`, since every `a_m r^m ≥ 0`:
   $$|q_n^{(j)}| \cdot r^{D_n} = a_{D_n} r^{D_n} \le \sum_{m=0}^{\deg P_n^{(j)}} a_m r^m = P_{+,n}^{(j)}(r) = S_{j,+}(r) \cdot \big(B_{0,+}(r)\big)^{2n}.$$
   Evaluate at the single concrete rational **`r₀ := 17/4`** (`S_{j,+}(17/4) ≤ (29/4)(33/4) = 957/16 < 60`):
   $$Q_0 := \frac{B_{0,+}(17/4)}{(17/4)^{150}} \in \mathbb{Q}_{>0}, \qquad \frac{\log Q_0}{150} = 2.9050290\dots$$
   Then for **all** `n ≥ 1` and **all** `j ∈ {0, 1, 2, 3}`:
   $$|q_n^{(j)}| \le 60 \cdot Q_0^{2n}.$$
   *Zero Cauchy contour integrals, zero complex numbers, and asymptotically 100% tight!*

---

### 3.4 Nine-Lobe Strict-Concavity Supremum Bound on `|B₀(z)| / z^{150}` (Zero Grid, Zero Irrational Roots!)

We need a single fixed real bound `|B₀(z)| / z^{150} ≤ E₀` for all `z ∈ [3, 6]`, which immediately implies:
$$|I_{1,n}^{(j)}| \le \int_3^4 \frac{|S_j(z)| \cdot B_0(z)^{2n}}{z^{300 n + 1}}\, dz \le 3 \cdot E_0^{2n}, \qquad |I_{2,n}^{(j)}| \le \int_4^6 \frac{|S_j(z)| \cdot B_0(z)^{2n}}{z^{300 n + 1}}\, dz \le 6 \cdot E_0^{2n},$$
since on `[3, 4]` we have `|S_j(z)| / z ≤ (1·1)/3 < 1` (length `1`), and on `[4, 6]` we have `|S_j(z)| / z ≤ (3·2)/4 = 3/2` (length `2`, giving `2 · (3/2) = 3 ≤ 6`).

**Theorem 3.3 (Universal Strict Concavity on Every Lobe — 5 Lines of Pure Algebra!)**:
Let `g(z) := \log(|B_0(z)| / z^{150}) = \sum_{i=1}^7 e_i \log|F_i(z)| - 150 \log z` on any open interval `U ⊆ (3, 4) ∪ (4, 6)` containing no root of `B₀`.
1. For each linear factor `F(z) = z - α`: `(\log|z - α|)'' = -1/(z - α)² < 0`.
2. For **each quadratic factor** `q(z) = A z² + B z + C` with positive discriminant `Δ := B² - 4AC > 0` (`Δ = 5, 73, 17` for `F₅, F₆, F₇`!):
   $$\frac{d^2}{dz^2} \log|q(z)| = \frac{2 A q(z) - q'(z)^2}{q(z)^2} = -\frac{2(A z + B/2)^2 + \Delta / 2}{q(z)^2} < 0 \qquad (\forall z,\ q(z) \ne 0).$$
   *(No irrational square roots `√5, √73, √17` are needed anywhere in the concavity proof!)*
3. Combining the endpoint terms alone already dominates `+150/z²`:
   - On `(3, 4)`: `68/(z-3)² + 104/(z-4)² ≥ 68 + 104 = 172 > 17 > 150/9 ≥ 150/z²`.
   - On `(4, 6)`: `104/(z-4)² + 77/(z-6)² ≥ 104/4 + 77/4 = 45.25 > 10 > 150/16 ≥ 150/z²`.
   - Every remaining term (`F₄, F₅, F₆, F₇`) is strictly negative!
   Therefore **`g''(z) < 0` strictly** on every open lobe between consecutive roots of `B₀`!

**Corollary 3.4 (Single Tangent-Bracket Bound per Lobe — Pure Rational Arithmetic!)**:
Let `(r_k, r_{k+1})` be any of the 9 open lobes between the 10 roots of `B₀` in `[3, 6]`. Suppose concrete rational points `u_k < v_k` lie in `(r_k, r_{k+1})` (verified purely by signs of the 7 integer factors at `u_k, v_k` and vertex monotonicity, zero `√5, √73, √17` evaluations!) and satisfy `g'(u_k) > 0` and `g'(v_k) < 0` (two rational sums, checked by `norm_num`).
Since `g'` is strictly decreasing on `(r_k, r_{k+1})`:
- For `z ∈ (r_k, u_k]`: `g'(z) ≥ g'(u_k) > 0 ⇒ g(z) ≤ g(u_k)`.
- For `z ∈ [v_k, r_{k+1})`: `g'(z) ≤ g'(v_k) < 0 ⇒ g(z) ≤ g(v_k) < g(u_k) + g'(u_k)(v_k - u_k)` (since by MVT on `[u_k, v_k]`, `g(v_k) - g(u_k) = g'(ξ)(v_k - u_k) ≤ g'(u_k)(v_k - u_k)`).
- For `z ∈ [u_k, v_k]`: by MVT on `[u_k, z]`, `g(z) ≤ g(u_k) + g'(u_k)(z - u_k) ≤ g(u_k) + g'(u_k)(v_k - u_k)`.
Exponentiating and applying `exp(t) ≤ 1/(1 - t)` (for `0 ≤ t < 1`, from `Real.add_one_le_exp (-t)`):
$$\forall z \in (r_k, r_{k+1}),\qquad \frac{|B_0(z)|}{z^{150}} \le \frac{|B_0(u_k)|}{u_k^{150}} \cdot \frac{1}{1 - g'(u_k)(v_k - u_k)} \in \mathbb{Q}_{>0}!$$

**Certified 9-Lobe Rational Table for `B₀(z)` (`D₀ = 150`, `exps = [68, 104, 77, 22, 4, 5, 5]`)**:

| Lobe | Root Interval `(r_k, r_{k+1})` | `max g''` | Rational Bracket `[u_k, v_k]` | `g'(u_k)` | `g'(v_k)` | Rigorous `g_bound / 150` |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| 1 | `(3, (17-√17)/4 ≈ 3.2192)` | `-4480` | `[31749/10000, 31750/10000]` | `+0.002` | `-0.529` | `-1.525699` |
| 2 | `(3.2192, (35-√73)/8 ≈ 3.3070)` | `-6655` | `[32616/10000, 32617/10000]` | `+0.489` | `-0.178` | `-1.525469` |
| 3 | `(3.3070, (9-√5)/2 ≈ 3.3820)` | `-7510` | `[33460/10000, 33461/10000]` | `+0.065` | `-0.686` | `-1.536240` |
| 4 | `(3.3820, 4)` | `-1014` | `[34414/10000, 34415/10000]` | `+0.033` | `-0.187` | **`-1.521830`** *(peak)* |
| 5 | `(4, 5)` | `-513` | `[47251/10000, 47252/10000]` | `+0.057` | `-0.002` | `-1.524469` |
| 6 | `(5, (17+√17)/4 ≈ 5.2808)` | `-1455` | `[52103/10000, 52104/10000]` | `+0.095` | `-0.088` | `-1.539761` |
| 7 | `(5.2808, (35+√73)/8 ≈ 5.4430)` | `-2004` | `[53661/10000, 53662/10000]` | `+0.015` | `-0.187` | `-1.521952` |
| 8 | `(5.4430, (9+√5)/2 ≈ 5.6180)` | `-1732` | `[55208/10000, 55209/10000]` | `+0.011` | `-0.169` | `-1.522995` |
| 9 | `(5.6180, 6)` | `-1540` | `[56619/10000, 56620/10000]` | `+0.198` | `-0.100` | `-1.571485` |

Setting `E₀ := (|B₀(u₄)| / u₄^{150}) / (1 - g'(u₄) · 10^{-4}) ∈ ℚ_{>0}` gives **`log(E₀) / 150 = -1.521830`**, certified across all 9 lobes by **9 rational inequalities (`by norm_num`)**!

---

### 3.5 The 8-Line 4-Quadrant Non-Degeneracy Proof (Zero Determinants!)

Because `B(z)^n = B₀(z)^{2n} ≥ 0` on `[3, 6]` and is strictly positive on every non-empty open subinterval avoiding the 6 interior roots (e.g., on `[3.5, 3.9] ⊂ (3, 4)` and `[4.2, 4.8] ⊂ (4, 6)`), the signs of `I_{1,n}^{(j)}` and `I_{2,n}^{(j)}` are strictly determined by `S_j(z)` alone:

| Shift `j` | Factor `S_j(z)` | `sign(q_n^{(j)})` | `sign(I_{1,n}^{(j)})` | `sign(I_{2,n}^{(j)})` | Quadrant of `(I₁/q, I₂/q)` | 620-Digit Check at `n=1` (`D=300`) |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| `0` | `1` | `+` | `+` | `+` | **`(+, +)` (Q-I)** | `int=(T,T)`, `q≈+10^{377.01}`, `I₁≈+10^{-200.09}`, `I₂≈+10^{-199.99}` |
| `1` | `z - 3` | `-` | `+` | `+` | **`(-, -)` (Q-III)** | `int=(T,T)`, `q≈-10^{377.87}`, `I₁≈+10^{-200.51}`, `I₂≈+10^{-199.66}` |
| `2` | `z - 4` | `-` | `-` | `+` | **`(+, -)` (Q-IV)** | `int=(T,T)`, `q≈-10^{377.92}`, `I₁≈-10^{-200.29}`, `I₂≈+10^{-199.92}` |
| `3` | `(z - 3)(z - 4)` | `+` | `-` | `+` | **`(-, +)` (Q-II)** | `int=(T,T)`, `q≈+10^{378.78}`, `I₁≈-10^{-200.74}`, `I₂≈+10^{-199.57}` |

**Theorem 3.5 (4-Quadrant Non-Degeneracy for Full 3-Term Forms)**:
For **every** `n ≥ 1` and **every** `(w₀, w₁, w₂) ∈ ℤ³ \ {(0, 0, 0)}`, there exists `j ∈ {0, 1, 2, 3}` such that
$$w_0 q_n^{(j)} + w_1 p_{1,n}^{(j)} + w_2 p_{2,n}^{(j)} \ne 0.$$

*Proof (8 lines, zero determinants!)*:
- If `w₁ = 0` and `w₂ = 0`, then `w₀ ≠ 0` and `|q_n^{(0)}| ≥ 1`, so `j = 0` gives `w₀ q_n^{(0)} ≠ 0`.
- Otherwise `(w₁, w₂) ≠ (0, 0)`. Suppose for contradiction `w₀ q_n^{(j)} + w₁ p_{1,n}^{(j)} + w₂ p_{2,n}^{(j)} = 0` for all `j ∈ {0, 1, 2, 3}`. Substituting `p_{1,n}^{(j)} = q_n^{(j)} log(4/3) - I_{1,n}^{(j)}` and `p_{2,n}^{(j)} = q_n^{(j)} log(3/2) - I_{2,n}^{(j)}` and dividing by `q_n^{(j)} ≠ 0` yields the same constant `L := w₀ + w₁ log(4/3) + w₂ log(3/2)` on all four quadrants:
  $$L = w_1 \frac{I_{1,n}^{(j)}}{q_n^{(j)}} + w_2 \frac{I_{2,n}^{(j)}}{q_n^{(j)}} \qquad (\forall j \in \{0, 1, 2, 3\}).$$
  Choosing `j_+ ∈ {0, 1, 2, 3}` whose quadrant signs match `(sign w₁, sign w₂)` forces `L > 0`, while choosing the opposite quadrant `j_-` forces `L < 0`. Contradiction (`0 < L < 0`). `∎`

---

### 3.6 Closing the Exponent via `Collatz/PrimeBandPNT.lean` (Track B) & `SmoothChebyshevLcm.lean` (Track A)

Let `u₀ + u₁ log 2 + u₂ log 3` be any integer linear form with `H := max(|u₁|, |u₂|) ≥ 1`. Change basis cleanly via `log 2 = log(4/3) + log(3/2)` and `log 3 = log(4/3) + 2 log(3/2)`:
$$u_0 + u_1 \log 2 + u_2 \log 3 = u_0 + \underbrace{(u_1 + u_2)}_{w_1} \log\frac{4}{3} + \underbrace{(u_1 + 2 u_2)}_{w_2} \log\frac{3}{2},$$
with `|w₁| + |w₂| ≤ 5 H`. (For the 2-term Collatz form `S log 2 - k log 3`, `u₀ = 0, w₁ = S - k, w₂ = S - 2k`, with `|w₁| + |w₂| ≤ 3 k` whenever `S ≤ 2 k`; and if `S > 2 k` or `S ≤ k`, `|S log 2 - k log 3| ≥ log(4/3) > 1/4` trivially!)

For any `n ≥ 1`, pick `j ∈ {0, 1, 2, 3}` by Theorem 3.5 so `w₀ q_n^{(j)} + w₁ p_{1,n}^{(j)} + w₂ p_{2,n}^{(j)} ≠ 0`. Multiply by `L_n := lcmUpTo (300 n)` (`Theorem 3.2` gives an integer `≠ 0`, hence `|·| ≥ 1`):
$$1 \le L_n \cdot \left| q_n^{(j)} L - (w_1 I_{1,n}^{(j)} + w_2 I_{2,n}^{(j)}) \right| \le L_n \cdot 60\, Q_0^{2n} \cdot |L| + 30\, H \cdot L_n E_0^{2n}.$$

#### Track B — Mathlib `WeakPNT` (`Collatz/PrimeBandPNT.lean`, `κ = 749/100 = 7.49 < 7.616`)
Invoke `Collatz.PrimeBandPNT.eventually_lcmUpTo_le_exp` at **`α := 10001 / 10000`** (`1 < α`):
there exists `N₀ : ℕ` (non-effective) such that for all `n ≥ N₀`:
$$L_n = \mathrm{lcmUpTo}(300 n) \le \exp(300 \alpha n) = A_{\mathrm{PNT}}^{2n}, \qquad A_{\mathrm{PNT}} := \exp(150 \alpha).$$
Using the single rational upper bound `exp(10001/10000) < 271856 / 100000` (10-term Taylor series of `exp`), define:
- **`R_E := (271856/100000)^{150} · E₀`**, so `log(R_E) / 150 < 1.0001023 - 1.521830 = -0.521727 < 0` (`R_E < 1` strictly!),
- **`R_Q := (271856/100000)^{150} · Q₀`**, so `log(R_Q) / 150 < 1.0001023 + 2.905029 = 3.905131`.
Check the **single exact rational exponent inequality** (zero `Real.log` needed!):
$$R_Q^{100} \cdot R_E^{749} < 1 \iff \frac{\log R_Q}{-\log R_E} = 7.4850 < \frac{749}{100} = 7.49!$$
For any `H ≥ 1`, pick the smallest `n ≥ N₀` with `60 H · R_E^{2n} ≤ 1` (so `R_E^{2(n-1)} > 1/(60 H)` when `n > N₀`, and `n = N₀` absorbs all `H ≤ 1/(60 R_E^{2 N₀})` into a single uniform constant `c > 0`!).
Then `1/2 ≤ 60 · R_Q^{2n} · |L|`, giving:
$$|L| \ge \frac{1}{120 R_Q^2} \cdot \left(\frac{1}{60 H}\right)^{\frac{\log R_Q}{-\log R_E}} \ge c_{\mathrm{PNT}} \cdot H^{-749/100} \qquad (\forall H \ge 1)!$$

#### Track A — Zero-PNT Explicit (`Collatz/SmoothChebyshevLcm.lean`, `κ = 831/100 = 8.31` on `B₀²` / `820/100 = 8.20` on `Template C`)
Invoke **`SmoothChebyshevLcm.smooth27720_lcm_le_exp (N : ℕ) (hN : 1 ≤ N)`**, which gives `(lcmUpTo N : ℝ) ≤ Real.exp ((1046/1000) * N)` for **all `N ≥ 1`** (so Track A starts cleanly at **`N₀ = 1`**, not `N₀ = 2`!):
- On `B₀²` (`D₁ = 300`): **`R_{E,\mathrm{exp}} := \exp(150 \cdot 1.046) \cdot E_0`** (`log / 150 = -0.475830`), **`R_{Q,\mathrm{exp}} := \exp(150 \cdot 1.046) \cdot Q_0`** (`log / 150 = +3.951029`), **`\log R_{Q,\mathrm{exp}} / (-\log R_{E,\mathrm{exp}}) = 8.30344 < 831/100 = 8.31`**. One step costs `R_{Q,\mathrm{exp}}^2 ≈ 10^{514.77}`, giving completely explicit constants `c_{\mathrm{exp},2} = 10^{-526}` (2-term) and `c_{\mathrm{exp},3} = 10^{-532}` (3-term), which yields **explicit computable effective finiteness** for Plateau IV `C = 2219/1000` (`n_min ≤ 3^{59000}`, primitive `k ≤ 10^{2960}`, and `Set.Finite`) with zero `SmoothRhinPlateau3` import!
- On `Template C` (`D₁ = 752`): exact `κ = 8.18556 < 820/100 = 8.20`, yielding explicit computable constants and **explicit computable effective finiteness** up to the full `11`-free wall `C = 22499/10000 < 9/4` (`48` cells)!

#### Record Upgrade: `Template C` (`D₀ = 376, deg = 752`, 10 Factors → `κ_PNT = 7.39`, `κ_exp = 8.20`)
The exact same 4-engine architecture (`v_p` divisibility + `Finset.single_le_sum` saddle at `r₀ = 17/4` + IVT strict-concavity tangent brackets + 8-line 4-quadrant non-degeneracy on `B_C(z) := B_{C,0}(z)²`) upgrades seamlessly to `computational-explorer`'s 10-factor record polynomial (`exps = [170, 263, 194, 50, 11, 8, 12, 2, 1, 1]` on `Q₀..Q₉`, `D₀ = 376, deg = 752`):
- **Exact valuations**: `v₃(3t) = 376, v₂(4t) = 752, v₂(6t) = 480 ≥ 376, v₃(6t) = 376` (`PASS`), with `deg(S_j B_C^n) ≤ 2 D_n + 2` (`M = D_n + 2`, multiplying `lcmUpTo(D_n)` by at most `(D_n+1)(D_n+2) = O(n²)` — zero asymptotic loss!). Keep all `Nat.pow` exponents `< 256` by writing `(z-4)^263 = (z-4)^200 * (z-4)^63`.
- **19-Lobe IVT Strict-Concavity Bound**:
  * `Q₇ = 2z² - 18z + 39` has `Δ = 12 > 0` ⇒ `(log|Q₇|)'' < 0` directly by the quadratic identity.
  * `Q₈ = 3z³ - 40z² + 174z - 246` takes strictly alternating signs `[-3, +13/8, -1, +6]` at `[3, 7/2, 5, 6]`, and `Q₉ = 2z⁶ - 60z⁵ + 734z⁴ - 4690z³ + 16513z² - 30380z + 22824` takes strictly alternating signs `[+3, -1/2, +8, -1, +2/25, -12, +3663]` at `[3, 16/5, 4, 5, 109/20, 6, 9]`. By IVT (`intermediate_value_Icc`), `Q₈` has 3 distinct real roots and `Q₉` has 6 distinct real roots, so `Q_k(z) = c_d ∏ (z - r_m)` and `(log|Q_k|)'' = -∑ 1/(z - r_m)² < 0` on every open lobe!
  * Across all 19 lobes between the 20 roots of `B_{C,0}` in `[3, 6]`, `max g'' = -1569.87 < 0`, and 19 width-`10^{-5}` rational tangent brackets certify **`log(E_C)/376 = -1.529395`** and **`log(Q_C)/376 = 2.910856`** at `r₀ = 17/4`.
- **Resulting Certified Exponents**:
  * **Track B (`WeakPNT`, `α = log(271856/100000) ≈ 1.000102`)**: `κ_cert = 7.38903 < 739/100 = 7.39 < 7.3969` (clears `Cert 3` 63-cell `C' = 91/40 = 2.275`!).
  * **Track A (`SmoothChebyshevLcm`, `α = 1.046`)**: `κ_cert = 8.18556 < 820/100 = 8.20 < 8.2715 < 8.2791` (clears `Cert 1` 48-cell `C' = 2249/1000` and `C' = 9/4`!).

---

## 4. Multiplicative-Strip Devil's Staircase `ρ(C)` Past `9/4 = 2.25` & Certified Strip Theorems

### 4.1 Complete Devil's Staircase Map (`C ∈ [2.164, 2.497]`)

For any nontrivial primitive Collatz cycle with `n_max ≤ C · n_min` (`C ≤ 7/3`) and any `C'` with `C · (1 + 1/100000) < C'`, our already-audited theorem **`Collatz.CycleAmplitudeStrip.syracuse_cycle_period_le_validStripWords`** guarantees an exact integer `r ≥ 1` with:
$$3^{r-1} \le n_{\min}, \qquad 3^r \le 2\, n_{\min}, \qquad k \le |\mathrm{validStripWords}(C', r)|.$$
Notice that the `+1/(3 n_i)` Collatz step perturbation is **completely absorbed** by `C · (1 + 1/100000) < C'`, leaving the **exact unperturbed multiplicative walk** `validStripWords C' r`!

Combining `k ≤ (r+1) A ρ^r` (`validStripWords_card_le`) with `c · k^{-κ} ≤ S log 2 - k log 3 ≤ k / (3 n_min)` yields:
$$3 c \cdot 3^{r-1} \le 3 c \cdot n_{\min} \le k^{\kappa + 1} \le \big((r+1) A\big)^{\kappa + 1} \cdot \big(\rho^{\kappa + 1}\big)^r.$$
Whenever **`ρ^{κ + 1} < 3`** — equivalently **`κ < κ_crit(C') := \frac{\log 3}{\log \rho(C')} - 1`** — the right-hand side is exponentially smaller than `3^r`, forcing `r ≤ R_max` and hence **`n_min < 2 · 3^{R_max}`** (unconditional finiteness of all cycles in the strip `[1, C]`!).

| Strip Threshold `C` | Dynamical Milestone | Exact `ρ(C)` (CW Upper Bound) | Critical `κ_crit(C)` | Status with This Blueprint |
| :--- | :--- | :---: | :---: | :--- |
| `2.164 < 3^{19}/2^{29}` | Plateau III (forbids `11`, `121212...`) | `1.0883` (46 cells) | `11.56` | Proved (`SmoothRhinPlateau3.lean`, `→ False`) |
| **`2.219 < 2^{17}/3^{10}`** | **Plateau IV** | **`1.1225` (23 cells)** | **`8.5070`** | **CLEARED by Track A1 (`8.31`, explicit effective bound & `Set.Finite`) & A2 (`8.20`)** |
| **`2.2499 < 9/4 = 2.25`** | **Full `11`-free boundary** | **`1.1257` (48 cells)** / `1.1302` (20 cells) | **`8.2791`** / `7.9760` | **CLEARED EVEN ZERO-PNT by Track A2 (`8.20`, explicit effective bound & `Set.Finite`, 48 cells!)** |
| **`2.252 – 2.253 > 9/4`** | **Past `9/4` (allows `11`!)** | **`1.1336` (111 cells)** / `1.1363` (128 cells) | **`7.7597`** / `7.5979` | **CLEARED even by ultra-tiny `Template A` (`D₀=33`, `7.53`) & `B₀²` (`7.49`)!** |
| **`2.274 < 91/40 = 2.275`** | **RECORD PAST `9/4` (`0.0067` below `3^{14}/2^{21}`!)** | **`1.13978` (ONLY `63` cells!)** | **`7.3969`** | **CLEARED by Track B2 `Template C` (`7.39`, `63` cells, `Set.Finite`!)** |
| `2.280 < 3^{14}/2^{21}` | Next Farey plateau | `1.1419` | `7.277` | Needs `Φ_n` (`κ < 7.27`) |
| `2.300` | Mid `11`-allowed strip | `1.1547` | `6.637` | Needs `Φ_n` (`κ < 6.63`) |
| `2.338 < 2^{25}/3^{15}` | Upper `11`-allowed plateau | `1.1699` | `6.000` | Needs `Φ_n` (`κ < 6.00`) |
| `2.370 < 64/27` | Exact `222`-free boundary | `1.1853` | `5.462` | Needs `Φ_n` (`κ < 5.46`) |
| `2.402 < 3^9/2^{13}` | Allows both `11` and `222` | `1.2044` | `4.908` | Needs `κ < 4.90` |
| `2.497 < 2^{14}/3^8` | Wide strip | `1.2490` | `3.941` | Needs `κ < 3.94` |

### 4.2 Exact Verified Finite-Cell Superharmonic Certificates (Ready for `validStripWords_card_le`)

All certificates below have been **exhaustively verified in exact `ℚ`/`ℕ` arithmetic** against every hypothesis of `Collatz.CycleAmplitudeStrip.validStripWords_card_le` (exported in `experiments/pnt_rhin_phi_and_strip_out.txt`):
- `p : Fin (M + 1) → ℚ` strictly increasing (`p 0 = 1`, `p M = C'`),
- `v_int : Fin M → ℕ` normalized so `∀ i, 10^6 ≤ v_int i` (setting `v i := (v_int i : ℝ) / 10^6 ≥ 1`),
- Every superharmonic inequality `ρ_den * (v_int ju + v_int jd) ≤ ρ_num * v_int i` is a pure `ℕ` `decide` check, and `v i₁ ≥ ρ` at the cell `i₁` containing `(3/4) C'` holds strictly!

| Certificate | `C` (`n_max ≤ C n_min`) | `C'` (`C(1+10^{-5}) < C'`) | Cells `M` | Max Den Bits | Target `ρ` | `v[i₁] ≥ ρ` | Contraction `ρ^{κ+1} < 3` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Cert 0: Plateau IV (`B₀²` Zero-PNT)** | `2219/1000` | `131072/59049` | `23` | `33` | `449/400` | `2.5198 ≥ 1.1225` (`i₁=15`) | `(449/400)^{9.31} = 2.9325 < 3` |
| **Cert 1: Full `11`-Free (`Template C` Zero-PNT!)** | **`22499/10000`** (`2248/1000`) | **`9/4`** (`2249/1000`) | **`48`** | **`62`** | **`5629/5000`** (`112569/100000`) | `1.3788 ≥ 1.1258` (`i₁=30`) | **`(112569/100000)^{9.20} = 2.9720 < 3`** |
| **Cert 2: Past `9/4` (`Template A` / `B₀²` PNT)** | `2251/1000` (`2253/1000`) | `563/250` (`1127/500`) | `111` (`128`) | `95` | `56681/50000` (`11363/10000`) | `≥ ρ` | `(56681/50000)^{8.53} = 2.9278 < 3` |
| **Cert 3: RECORD `C = 2.274 > 9/4` (`Template C` PNT!)** | **`1137/500`** (`2.274`) | **`91/40`** (`2.275`) | **`63`** | **`62`** | **`56989/50000`** | **`1.2325 ≥ 1.1398` (`i₁=40`)** | **`(56989/50000)^{8.39} = 2.9973 < 3`** |

**Why `C = 1137/500 = 2.274` Genuinely Allows Consecutive Odd-Doubling (`11`)**:
Two consecutive odd-doubling Syracuse steps `a₀ = a₁ = 1` map `n₀ ↦ (3 n₀ + 1)/2 ↦ (9 n₀ + 5)/4`. For every odd `n₀ ≡ 3 (mod 4)` with **`n₀ ≥ 53`**, `(9 n₀ + 5)/4 ≤ (1137/500) n₀` (`5/4 ≤ (24/1000) n₀ ⇔ n₀ ≥ 1250/24 = 52.08`). Thus `C = 1137/500 = 2.274` lies deeply inside the `11`-allowed regime (only `0.0067` below the `3^{14}/2^{21} = 2.2807` Farey cliff) while requiring **only 63 cells**!

---

## 5. Lean 4 Formalization Architecture & Verification Plan

### 5.1 Proposed Standalone Modules (Zero Edits to Existing Audited Files!)

We recommend formalizing **Record Option (`Template C` `D₀ = 376` + Cert 1 `48`-cell Zero-PNT explicit effective finiteness + Cert 3 `63`-cell PNT `Set.Finite`)** — which is *smaller* in strip cells (`48 + 63 = 111` cells total vs. `23 + 128 = 151`!) and delivers both `κ = 7.39` (`< 7.616` by `0.226`) and `C = 2.274` (PNT `Set.Finite`) + `C = 2.2499 < 9/4` (Zero-PNT explicit computable upper bound + `Set.Finite`, zero `SmoothRhinPlateau3` import!). *(If preferred for minimum compilation time, `Blueprint B₀` `D₀ = 150` + `Cert 0`/`Cert 2` is an immediately ready drop-in alternative with `7` factors and `9` lobes.)*

1. **`Collatz/PNTRhinLog23.lean`** (~1,400–1,800 LOC, zero `set_option`, all `Nat.pow` exponents kept `< 256` by splitting `263 = 200 + 63`):
   - `public import Collatz.PrimeBandPNT`
   - `public import Collatz.SmoothChebyshevLcm`
   - `public import Collatz.CycleAmplitudeComplexity`
   - **Section 1**: The 10 congruent factors `Q₀..Q₉`, base `B₀` (`D₀ = 376, deg = 752`), all-even `B := B₀²` (`D₁ = 752, deg = 1504`), and 4-quadrant family `P_n^{(j)} = S_j B^n` (`j : Fin 4`, `M = 752 n + 2`), with exact term-by-term integral identities `I₁ = q log(4/3) - p₁`, `I₂ = q log(3/2) - p₂`.
   - **Section 2**: Exact `v₃(3t) = 376, v₂(4t) = 752, v₂(6t) = 480, v₃(6t) = 376` divisibility for `B₀` ⇒ universal integrality `lcmUpTo(752 n + 2) · p_{i,n}^{(j)} ∈ ℤ` for all `n ≥ 1, j : Fin 4`.
   - **Section 3**: Strict positivity of `B_{0,+}` coefficients ⇒ exact sign of `q_n^{(j)}` and 3-line `Finset.single_le_sum` saddle bound `|q_n^{(j)}| ≤ 60 · Q_C^{2n}` at `r₀ = 17/4` (`log Q_C / 376 = 2.910856`).
   - **Section 4**: Quadratic concavity identity (`Q₄..Q₇`) + IVT real-root factorization (`Q₈` at `[3, 7/2, 5, 6]` and `Q₉` at `[3, 16/5, 4, 5, 109/20, 6, 9]`) ⇒ 19-lobe rational tangent-bracket bound `|B₀(z)| / z^{376} ≤ E_C` (`log E_C / 376 = -1.529395`).
   - **Section 5**: 8-line 4-quadrant non-degeneracy theorem for all `(w₀, w₁, w₂) ≠ 0`.
   - **Section 6 — Public Headline Exports**:
     * `pnt_linear_form_log2_log3_739`:
       `∃ c > 0, ∀ (u₀ u₁ u₂ : ℤ), max (Int.natAbs u₁) (Int.natAbs u₂) ≥ 1 → c * (max (Int.natAbs u₁) (Int.natAbs u₂) : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(u₀ : ℝ) + (u₁ : ℝ) * Real.log 2 + (u₂ : ℝ) * Real.log 3|`
     * `pnt_abs_sub_log2_log3_739`:
       `∃ c > 0, ∀ k S : ℕ, 1 ≤ k → 1 ≤ S → c * (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`
     * `pnt_syracuse_cycle_period_ge_rpow`:
       `∃ c > 0, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ → c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 839) ≤ (k : ℝ)`
     * `explicit_abs_sub_log2_log3_820` & `explicit_linear_form_log2_log3_820` (Track A, explicit computable `c_exp > 0` via `SmoothChebyshevLcm.smooth27720_lcm_le_exp` for ALL `N ≥ 1`, zero PNT!).

2. **`Collatz/StripFinitenessPast94.lean`** (~800–1,200 LOC, zero `set_option`, zero `SmoothRhinPlateau3` import!):
   - `public import Collatz.PNTRhinLog23`
   - `public import Collatz.CycleAmplitudeStrip`
   - **Section 1**: General finite-array superharmonic certificate adapter `validStripWords_card_le_of_natCert` taking `p : Fin (M+1) → ℚ`, `v : Fin M → ℕ`, `uRange, dRange : Fin M → Option (Fin M × Fin M)`, `ρ_num ρ_den : ℕ` and discharging `validStripWords_card_le` via pure `decide`/`norm_num` in ≤ 32-cell chunks; plus minimal-period reduction `k' := Nat.find (0 < k' ∧ syracuseIter k' n₀ = n₀)` so all `Set.Finite` statements hold cleanly on **cycle elements `n₀`** (for arbitrary `k > 0`) as well as on **primitive pairs `(n₀, k)`**!
   - **Section 2 — Public Headline Exports**:
     * `explicit_bound_syracuse_cycle_strip_22499` & `finite_nontrivial_syracuse_cycles_strip_22499` (Track A2, Zero-PNT, `48` cells at `C' = 9/4` or `2249/1000`): **explicit computable upper bound on `syrCycleMin n₀ k` and primitive period `k` + `Set.Finite` on cycle elements `n₀`** for ALL nontrivial `11`-free Syracuse cycles with `(syrCycleMax n₀ k : ℝ) ≤ (22499 / 10000) * (syrCycleMin n₀ k : ℝ)`!
     * `finite_nontrivial_syracuse_cycles_strip_2274` (Track B2, **`63` cells** at `C' = 91/40`, **strictly past `9/4`!**): **`Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k > 0, syracuseIter k n₀ = n₀ ∧ (syrCycleMax n₀ k : ℝ) ≤ (1137 / 500) * (syrCycleMin n₀ k : ℝ)}`** (plus equivalent `∃ N_max, ∀ n₀ > N_max, ... → False` and primitive-pair `Set.Finite`)!

### 5.2 Reproducibility & Audit Checklist
- **Completed (`#282`)**: `experiments/pnt_rhin_phi_and_strip.py` → `experiments/pnt_rhin_phi_and_strip_out.txt` (exit `0`, `8.93s`) independently verified `Blueprint B₀²` to `660` digits, verified `Template A` (`D₀=33`), `Template B` (`D₀=150`), and `Template C` (`D₀=376`), and exported the complete exact 63-cell `C' = 91/40` breakpoint + integer weight table (plus Cert 1 `48`-cell and Cert 2 `111`-cell).
- **`@verifier` Blueprint Audit**: Verify integrality valuations, IVT real-root concavity for `Q₈` & `Q₉`, 4-quadrant non-degeneracy, `WeakPNT` asymptotic vs. `SmoothChebyshevLcm` explicit distinction, and `syracuse_cycle_period_le_validStripWords` hypotheses (`1137/500 ≤ 7/3` and `(1137/500) * (1 + 10^{-5}) < 91/40`; `22499/10000 * (1 + 10^{-5}) < 9/4`).
- **Standard zero-cheat bar for Lean implementation**: 0 `sorry`/`admit`/`axiom`/`native_decide`/`set_option`, 0 edits to existing audited files, all public declarations strictly `⊆ {propext, Classical.choice, Quot.sound}`.
