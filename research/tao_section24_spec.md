# Lean 4 Specification: Tao (2019) Sections 2–5 (`Prop 1.17 → Prop 1.14 → Prop 1.10 → Theorem 1.1`)

**Source**: Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*, `arXiv:1909.03562` (`collatz.tex`, Sections 1–5, lines 1–1096).
**Dependencies**: `Collatz.TaoReduction` (audited PASS, Stage 20) and `Collatz.TaoFourier` (audited PASS, Stage 21).
**Design principle**: **100% elementary finite sums (`Finset.sum`), zero `MeasureTheory`, zero complex contour integrals.** Every probabilistic bound in Sections 2–5 is proved directly on finite discrete spaces (`Fin n → Fin P` and `Finset.Icc`) using finite geometric sums and `Real.add_one_le_exp`.

---

## 0. Interface Confirmation for Proposition 1.17 (`@strategy-descent`)

Verified directly from `arXiv:1909.03562` (`collatz.tex` lines 421–426 and Section 5 lines 1029–1036):
**Proposition 1.17 requires ONLY the plain 1-variable characteristic function `syrCharFun m ξ`** from `Collatz/TaoFourier.lean` — **NO `θ`-twisting is needed anywhere in Sections 2–5**.

Exact canonical Lean 4 interface definition (shared between `Collatz/TaoProp117.lean`, `Collatz/TaoProp114.lean`, and `Collatz/TaoFineScale.lean`):

```lean
/-- Tao (2019), Proposition 1.17: superpolynomial decay of the 1-variable characteristic
function `syrCharFun m ξ` uniformly over all primitive frequencies `3 ∤ ξ` in `ZMod (3^m)`. -/
def Prop117Decay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
      ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))
```

Note on sign convention: Tao writes `e^{-2πi ξ x / 3^m}` while `Collatz/TaoFourier.lean` defines `e3 m x = exp(2πi x.val / 3^m)` and `dft3 m f ξ = ∑ x, f x * e3 m (ξ * x)`. Since `syrMeasure` is real-valued, `syrCharFun m (-ξ) = conj (syrCharFun m ξ)` has the exact same norm, and in Section 5 both `dft3` and `syrCharFun` use the same `+2πi` character `e3`, so the factorization in Section 5 needs no conjugation at all.

---

## 1. Module Split & Exact Public Interfaces

The reduction splits cleanly along Tao's Proposition 1.14 (`osc3` fine-scale mixing) into two self-contained modules (~750–1,000 LOC each):

1. **Part A — `Collatz/TaoProp114.lean`** (Tao Section 5 + finite Chernoff toolkit):
   - Imports `Collatz.TaoReduction`, `Collatz.TaoFourier`.
   - Proves `tao_prop_114_of_prop117 : Prop117Decay → Prop114Decay`, plus reusable finite-truncation Chernoff bounds and `3`-adic projection / oscillation lemmas.
2. **Part B — `Collatz/TaoFineScale.lean`** (Tao Sections 3, 4, 2):
   - Imports `Collatz.TaoProp114` (and transitively `TaoReduction`, `TaoFourier`).
   - Proves Section 3 (`Prop 1.8 / rach`), Section 4 (`Prop 1.10 / transport`), Section 2 (`Theorem 1.7 / main-alt`), and the master conditional theorem:
     ```lean
     theorem tao_2019_of_prop117 (h117 : Prop117Decay)
         (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
         HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n)
     ```
     (via `tao_2019_of_prop114 : Prop114Decay → ...` and `TaoReduction.tao_reduction_to_syracuse_cutoff`).

---

## 2. Three Technical Corrections vs. the Preprint `collatz.tex`

Reading `collatz.tex` line-by-line uncovered three places where the preprint has minor slips or typos that must be fixed in the formal proof:

1. **Lemma 4.2 (`loam`, `collatz.tex` lines 895–914)**:
   - The preprint bounds `2^{-a_{[1,m₀]}} a_{m₀} ≪ 2^{-a_{[1,m₀]}/2}` and then sums `∑_{a ∈ (ℕ+1)^{m₀}} 2^{-a_{[1,m₀]}/2}`, which actually equals `(√2 + 1)^{m₀}` (diverging in `m₀`!).
   - **Exact fix**: Do NOT drop half the exponent on the integral term! Keep `2^{-a_{[1,m₀]}} (a_{m₀} + 1)`, whose sum over ALL `(a_1, ..., a_{m₀}) ∈ (ℕ+1)^{m₀}` factors as `(∑_{a ≥ 1} 2^{-a})^{m₀ - 1} · (∑_{a ≥ 1} (a + 1) 2^{-a}) = 1^{m₀ - 1} · 3 = 3` (uniformly `O(1)`!).
   - For the boundary term `3^{n - m₀} / M₀`:
     - When `2^{a_{[1,m₀]}} ≤ x^{0.5}`: since `M₀ ≥ exp(-(log x)^{0.7}) (4/3)^{m₀} x ≥ x^{0.9}` and `2^{a_{[1,m₀]}+1} 3^{n-m₀} ≤ 2 x^{0.5} x^{0.015} ≤ x^{0.6} ≤ M₀`, we have `3^{n-m₀} / M₀ ≤ (1/2) 2^{-a_{[1,m₀]}}`, summing to `≤ 1/2`.
     - When `2^{a_{[1,m₀]}} > x^{0.5}` (so `a_{[1,m₀]} > 0.5 log_2 x`): `3^{n-m₀} / M₀ ≪ 3^n 2^{-a_{[1,m₀]}}`, whose sum over `{a_{[1,m₀]} > 0.5 log_2 x}` is `3^n · P(|Geom(2)^{m₀}| > 0.5 log_2 x)`. By the rational Chernoff tilt `r = 3/2` (`E[(3/2)^{Geom(2)}] = 3`), this is `≤ 3^{n + m₀} (3/2)^{-0.5 log_2 x} ≤ x^{0.013 - 0.292} = x^{-0.279} ≤ 1`!
   - Moreover, every `M ∈ E'` satisfies `M ≤ x^{1.01}`, so every tuple actually occurring satisfies `2^{a_{[1,m₀]}} ≤ 3^{m₀ + 1} M ≤ x^{1.02}`, making the entire sum in Lemma 4.2 a **finite sum**!
2. **Section 5, Corollary 5.3 Young's inequality constant (`collatz.tex` line 1084)**:
   - Choosing Young's parameter `ε = (1/2) log(4/3)` with stopping shift `C_A^2 log n` would give `(log 2)^2 / (2 log(4/3)) ≈ 0.835 > 0.99 log 2 ≈ 0.686`.
   - **Exact fix**: Define the stopping threshold with shift `2 * C_A^2 * log n` (instead of `C_A^2 * log n`), i.e. `T = n * (log 3 / log 2) - 2 * C_A^2 * log n`. Then `l ≤ n (log 3 / log 2) - 1.99 C_A^2 log n`, giving `1.99 log 2 > 1.37 > 0.84` with `ε = (1/2) log(4/3)` — huge margin, and `2^{-l} ≤ n^{O(C_A^2)} 3^{-n}` is still killed by `n^{-2 A'}`!
3. **Section 4, boundary strip for `T_x(N_y) ∈ I_y` (`collatz.tex` line 759)**:
   - The preprint writes `[y + 2 log^{0.8} x, y^α - 2 log^{0.8} x]`; the intended multiplicative interval is `[y · exp(C (log x)^{0.8}), y^α · exp(-C (log x)^{0.8})]`, whose complement in `[y, y^α]` has logarithmic weight `O((log x)^{0.8}) / (((α-1)/2) log y) = O((log x)^{-0.2})`.

---

## 3. Detailed Specification — Part A (`Collatz/TaoProp114.lean`)

### 3.1 Definitions

```lean
/-- Canonical ring projection `ZMod (3^n) →+* ZMod (3^m)` for `m ≤ n`. -/
def projThreePow (m n : ℕ) (h : m ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ m))

/-- Scale-`3^(-m)` fiber average of `f : ZMod (3^n) → ℝ`. -/
noncomputable def avg3 (m n : ℕ) (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) (Y : ZMod (3 ^ n)) : ℝ :=
  (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
    ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = projThreePow m n h Y), f Y'

/-- Tao's fine-scale `L¹` oscillation `Osc_{m,n}(f)` at scale `3^(-m)`. -/
noncomputable def osc3 (m n : ℕ) (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) : ℝ :=
  ∑ Y : ZMod (3 ^ n), |f Y - avg3 m n h f Y|

/-- Tao (2019), Proposition 1.14: superpolynomial decay of fine-scale oscillation `Osc_{m,n}(syrMeasure n)`. -/
def Prop114Decay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m n : ℕ, 1 ≤ m → (h : m ≤ n) → osc3 m n h (syrMeasure n) ≤ C * (m : ℝ) ^ (-(A : ℝ))
```

Finite geometric tuple weights on `Fin d → Fin P` (where `t i` represents the positive valuation `(t i).val + 1 ∈ {1, ..., P}`):
```lean
/-- Exact `Geom(2)^d` weight `2^(-∑ (t i + 1))` on the finite truncated cube `Fin d → Fin P`. -/
noncomputable def geomTupleWeight {d P : ℕ} (t : Fin d → Fin P) : ℝ :=
  (1 / 2 : ℝ) ^ (∑ i : Fin d, ((t i).val + 1))

/-- Half-open slice sum `∑_{r ∈ [i, j)} ((t r).val + 1)` (0-indexed, exact length `j - i`). -/
def tupleSliceSum {d P : ℕ} (t : Fin d → Fin P) (i j : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin d => i ≤ r.val ∧ r.val < j), ((t r).val + 1)

/-- Reversed Syracuse offset in `ZMod (3^n)`: `∑_{r=0}^{d-1} 3^r * inv2^(sliceSum t 0 (r+1))`. -/
def syrPrefixMod (n : ℕ) {d P : ℕ} (t : Fin d → Fin P) : ZMod (3 ^ n) :=
  ∑ r : Fin d, (3 : ZMod (3 ^ n)) ^ r.val * inv2ModThreePow n ^ tupleSliceSum t 0 (r.val + 1)

/-- Exact integer numerator `2^l * F_d(rev t) = ∑_{r=0}^{d-1} 3^r * 2^(l - sliceSum t 0 (r+1))`. -/
def syrIntOffset {d : ℕ} (a : Fin d → ℕ) : ℕ :=
  let l := ∑ i : Fin d, a i
  ∑ r : Fin d, 3 ^ r.val * 2 ^ (l - ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ r.val), a i)
```

### 3.2 Elementary Finite-Truncation Chernoff Lemmas (Zero Complex Analysis / Zero Measure Theory)

1. **`sum_geom_fin_le`**: For all `P : ℕ` and `q : ℝ` with `0 ≤ q` and `q < 1`:
   `∑ a : Fin P, q ^ (a.val + 1) ≤ q / (1 - q)`.
   *(Proof: `(1 - q) * ∑_{k=0}^{P-1} q^k = 1 - q^P ≤ 1`.)*
2. **`geomTrunc_mgf_le`**: For all `d P : ℕ` and `r : ℝ` with `0 < r` and `r < 2`:
   `∑ t : Fin d → Fin P, geomTupleWeight t * r ^ (∑ i : Fin d, ((t i).val + 1)) ≤ (r / (2 - r)) ^ d`.
   *(Proof: `Fintype.sum_pow` + `sum_geom_fin_le` at `q = r / 2`.)*
3. **`geomTrunc_upper_three_halves`** (used in Prop 1.8 and Lemma 4.2):
   For all `d P L : ℕ`:
   `∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => L ≤ ∑ i, ((t i).val + 1)), geomTupleWeight t ≤ (2 / 3 : ℝ) ^ L * (3 : ℝ) ^ d`.
   *(Proof: Markov with `r = 3 / 2` in `geomTrunc_mgf_le`, since `(3/2)/(2 - 3/2) = 3`.)*
   Corollary at `L = 3 * d`: `≤ (8 / 9 : ℝ) ^ d`!
4. **`geomTrunc_two_sided_chernoff`** (replaces Tao's complex-contour Lemma 2.2 (ii)):
   For all `d P : ℕ` (`1 ≤ d`) and `lam : ℝ` (`0 ≤ lam`):
   `∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => |((∑ i, ((t i).val + 1) : ℕ) : ℝ) - 2 * d| ≥ lam), geomTupleWeight t ≤ 2 * (Real.exp (-(lam ^ 2 / (12 * d))) + Real.exp (-(lam / 6)))`.
   *(Proof: split upper/lower tail; apply `geomTrunc_mgf_le` at `r = 1 + t` for upper and `r = 1 - t` for lower with `t = min (1/2) (lam / (4 * d))`; use `1 - t ≤ exp(-t)`, `(1 + t)⁻¹ ≤ exp(-(2/3) t)`, `(1 - t^2)⁻¹ ≤ exp((4/3) t^2)` on `[0, 1/2]` via `Real.add_one_le_exp`.)*
5. **`geomTrunc_slice_chernoff`**: Since the marginal of `geomTupleWeight` on a slice `Ico i j` (`0 ≤ i < j ≤ n`) is `(1 - 2^{-P})^{n - (j - i)} ≤ 1` times `geomTupleWeight` on `Fin (j - i) → Fin P`, the exact same tail bound `≤ 2 * (exp(-lam^2/(12(j-i))) + exp(-lam/6))` holds for `|tupleSliceSum t i j - 2(j - i)| ≥ lam`!

### 3.3 Exact Finite-Truncation Bridge to `syrMeasure` & `syrCharFun`

1. **`syrPrefixMod_eq_syrWalkMod_rev`**:
   For `t : Fin n → Fin P`, `syrPrefixMod n t = syrWalkMod n (List.ofFn (fun i : Fin n => (t i.rev).val + 1)) 0`.
2. **`sum_geomTupleWeight_eq_syrMeasure`**:
   For `1 ≤ d ≤ n`, let `P = syrPeriod n`. Since `syrPeriod d ∣ P` (with quotient `3^{n - d}`), by `TaoReduction.sum_bounded_tuples_eq_syrKernel` and `Fin.rev` reindexing:
   `∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => syrPrefixMod d t = Y), geomTupleWeight t = (1 - (1 : ℝ) / (2 : ℝ) ^ P) ^ d * syrMeasure d Y`.
3. **`sum_geomTupleWeight_e3_eq_syrCharFun`**:
   For `1 ≤ d ≤ n`, `P = syrPeriod n`, and `ξ : ZMod (3 ^ d)`:
   `∑ t : Fin d → Fin P, (geomTupleWeight t : ℂ) * e3 d (ξ * syrPrefixMod d t) = ((1 - (1 : ℝ) / (2 : ℝ) ^ P) ^ d : ℂ) * syrCharFun d ξ`.

### 3.4 High-Frequency Plancherel Identity & `osc3` Properties

1. **`osc3_triangle`**, **`osc3_smul`**, **`osc3_le_two_mul_l1`**:
   `osc3 m n h (f + g) ≤ osc3 m n h f + osc3 m n h g`; `osc3 m n h (α • f) = |α| * osc3 m n h f`; `osc3 m n h f ≤ 2 * ∑ Y, |f Y|`.
2. **`osc3_syrMeasure_telescope`**:
   For `m ≤ k ≤ n`, `osc3 m n (le_trans hmk hkn) (syrMeasure n) ≤ osc3 k n hkn (syrMeasure n) + osc3 m k hmk (syrMeasure k)`.
   *(Proof: iterated `syrMeasure_proj_eq` gives `avg3 m n h (syrMeasure n) Y = 3^(m-n) * syrMeasure m (projThreePow m n h Y)`, plus `3^(n-k)` fiber multiplicity.)*
3. **`dft3_sub_avg3`**:
   For `f : ZMod (3 ^ n) → ℝ` and `ξ : ZMod (3 ^ n)`:
   `dft3 n (fun Y => ((f Y - avg3 m n h f Y : ℝ) : ℂ)) ξ = if (3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ then 0 else dft3 n (fun Y => (f Y : ℂ)) ξ`.
   *(Proof: fiber sum over `projThreePow m n h` + `sum_e3_eq (n - m)`.)*
4. **`osc3_sq_le_high_freq_dft3`**:
   By Cauchy–Schwarz + `dft3_plancherel` + `dft3_sub_avg3`:
   `(osc3 m n h f) ^ 2 ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)), ‖dft3 n (fun Y => (f Y : ℂ)) ξ‖ ^ 2`.

### 3.5 `3`-Adic Separation of Offsets (Lemma 5.2 & Corollary 5.3)

1. **`syrIntOffset_odd`**: If `1 ≤ d` and `∀ i, 1 ≤ a i`, then `syrIntOffset a % 2 = 1`.
2. **`syrIntOffset_injective`** (Tao Lemma 5.2, pure `ℕ`):
   If `∀ i, 1 ≤ a i`, `∀ i, 1 ≤ a' i`, `∑ i, a i = ∑ i, a' i`, and `syrIntOffset a = syrIntOffset a'`, then `a = a'`.
   *(Proof: induction on `d`; subtract `3^(d-1)` from both sides to get `2^(a last) * syrIntOffset (init a) = 2^(a' last) * syrIntOffset (init a')`; since both `syrIntOffset (init ·)` are odd, `a last = a' last` and `syrIntOffset (init a) = syrIntOffset (init a')`.)*
3. **`syrIntOffset_cast_eq`**:
   `(syrIntOffset (fun i => (t i).val + 1) : ZMod (3 ^ n)) = (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d) * syrPrefixMod n t`.
4. **`syrIntOffset_lt_three_pow`** (Tao Corollary 5.3):
   For `C_A ≥ 400`, `n` sufficiently large depending on `C_A`, `k + 1 ≤ n`, and `t : Fin (k + 1) → Fin P` satisfying `E_k` (`∀ i ≤ j ≤ k + 1, |tupleSliceSum t i j - 2(j - i)| ≤ C_A (√((j - i) log n) + log n)`) and `tupleSliceSum t 0 (k + 1) = l ≤ n (log 3 / log 2) - 1.99 * C_A^2 * log n`:
   `syrIntOffset (fun i => (t i).val + 1) < 3 ^ n`.
   Hence `t ↦ syrPrefixMod n t` is **injective** on `E_k ∧ C_{k,l}`!

### 3.6 Proof of Proposition 1.14 (`tao_prop_114_of_prop117`)

1. **Regime `9 * n ≤ 10 * m` (`0.9 n ≤ m ≤ n`)**:
   - Fix `A : ℕ`, choose `C_A = max 400 (12 * (A + 4))`, `n ≥ N₀(A, C_A)`, `P = syrPeriod n`.
   - Bound `osc3 m n h (syrMeasure n) ≤ 2 * osc3 m n h μ_trunc` where `μ_trunc Y = (1 - 2^{-P})^n syrMeasure n Y`.
   - Split `Fin n → Fin P` into `E` vs `E^c`; by `geomTrunc_slice_chernoff` union-bounded over `0 ≤ i < j ≤ n`, `∑_{t ∉ E} geomTupleWeight t ≤ O(n^{-(A+1)})`.
   - On `E`, stopping time `k` with `tupleSliceSum t 0 k ≤ T < tupleSliceSum t 0 (k+1)` (`T = n (log 3 / log 2) - 2 C_A^2 log n`) exists uniquely and satisfies `0.7 n ≤ k ≤ 0.85 n` (for large `n`).
   - Enlarge `E` to `E_k` (depending only on `t_pre : Fin (k+1) → Fin P`, difference has weight `≤ O(n^{-(A+1)})`), and decompose over `l ∈ [T, T + 2 + 2 C_A log n] ∩ ℕ` (`≤ O(C_A log n)` values, all satisfying `l ≤ n (log 3 / log 2) - 1.99 C_A^2 log n`).
   - For fixed `(k, l)`, let `g_{k,l}(Y) := ∑_{t ∈ E_k ∧ B_k ∧ C_{k,l}, syrPrefixMod n t = Y} geomTupleWeight t`.
   - Apply `osc3_sq_le_high_freq_dft3`, split `Fin n ≃ Fin (k+1) ⊕ Fin (n - k - 1)`, factor `dft3 n g_{k,l} ξ = prefix_dft(ξ) * (1 - 2^{-P})^{n-k-1} * syrCharFun (n - k - 1) η`.
   - For `¬ (3^{n-m} ∣ ξ)`, write `η = 3^j * η'` with `j < n - m ≤ n / 10` and `¬ (3 ∣ η')`, so `d' = n - k - 1 - j ≥ n / 25`.
   - Apply `Prop117Decay` with `A' := ⌈2 * C_A^2⌉ + A + 5`:
     `‖syrCharFun d' ...‖^2 ≤ C_{A'}^2 * (25 / n)^{2 A'}`.
   - Apply reverse `dft3_plancherel` to `prefix_dft`:
     `∑_ξ ‖prefix_dft(ξ)‖^2 = 3^n * ∑_Y (P(syrPrefixMod n t_pre = Y ∧ E_k ∧ B_k ∧ C_{k,l}))^2`.
   - By `3`-adic injectivity (`syrIntOffset_lt_three_pow` + `syrIntOffset_injective`), each `Y` has at most ONE tuple `t_pre`, with weight `2^{-l} ≤ n^{2 C_A^2} * 3^{-n}`. Since `∑_Y P(...) ≤ 1`, we get `3^n * ∑_Y P(...)^2 ≤ 3^n * (max_Y P) * 1 ≤ n^{2 C_A^2}`.
   - Product is `≤ C_{A'}^2 * 25^{2 A'} * n^{2 C_A^2 - 2 A'} ≤ C'' * n^{-2 A - 6}`!
   - Take square root, sum over `l` (`O(C_A log n)` terms) and `k` (`≤ n` terms) → `osc3 m n h (syrMeasure n) ≤ C_reg * n^{-A} ≤ C_reg * m^{-A}`!
2. **Telescoping to all `1 ≤ m ≤ n`**:
   - For `A = 0`, `osc3 ≤ 2`.
   - For `A ≥ 1`, strong induction on `n - m` stepping `m ↦ min n (10 * m / 9)` for `m ≥ 18` (using `osc3_syrMeasure_telescope` and geometric ratio `(18 / 19)^A < 1`), plus trivial finite base `1 ≤ m < 18`.

---

## 4. Detailed Specification — Part B (`Collatz/TaoFineScale.lean`)

### 4.1 Exact Integer Affine Form & Lemma 2.1 (`iter-lem`)

Avoid `ℤ[1/2]` completely by working with exact natural-number identities!
```lean
/-- Exact `k`-step integer offset `2^|as| * F_k(as)` in `ℕ`:
`2^(as.sum) * syracuseIter k n = 3^k * n + syrAffineConst as`. -/
def syrAffineConst : List ℕ → ℕ
  | [] => 0
  | a :: rest => 3 ^ rest.length + 2 ^ a * syrAffineConst rest
```
Wait — verify the recursion!
- `k = 0`: `as = []`, `2^0 * n = 3^0 * n + 0`. Exact!
- `k = 1`: `as = [a]`, `2^a * syracuseStep n = 3 * n + 1 = 3^1 * n + 3^0`. Exact!
- Step `a :: rest`:
  `2^(a + rest.sum) * syracuseIter (rest.length + 1) n = 2^a * (2^(rest.sum) * syracuseIter rest.length (syracuseStep n))`
  `= 2^a * (3^(rest.length) * syracuseStep n + syrAffineConst rest)`
  `= 3^(rest.length) * (2^a * syracuseStep n) + 2^a * syrAffineConst rest`
  `= 3^(rest.length) * (3 * n + 1) + 2^a * syrAffineConst rest`
  `= 3^(rest.length + 1) * n + (3^(rest.length) + 2^a * syrAffineConst rest)`! **EXACT!!**

Key pure-`ℕ` lemmas:
1. **`syracuseIter_affine_eq`**: For all `k n : ℕ`,
   `2 ^ (syracuseVals k n).sum * syracuseIter k n = 3 ^ k * n + syrAffineConst (syracuseVals k n)`.
2. **`syrAffineConst_lt`**: For `∀ a ∈ as, 1 ≤ a`,
   `syrAffineConst as ≤ 3 ^ as.length * 2 ^ as.sum` (in fact `< 3 ^ as.length * 2 ^ as.sum` for `as ≠ []`, matching `F_k(as) ≤ 3^k`!).
3. **`syrAffineConst_odd`**: For `as ≠ []` and `∀ a ∈ as, 1 ≤ a`, `syrAffineConst as % 2 = 1`.
4. **`syrAffineConst_mod_three_pow`**:
   `((syrAffineConst as : ℕ) : ZMod (3 ^ k)) = (2 : ZMod (3 ^ k)) ^ as.sum * syrWalkMod k as 0` (for `as.length = k`).
5. **`syracuseVals_eq_iff_affine`** (Tao Lemma 2.1, pure `ℕ`!):
   For `Odd n`, `Odd m`, and `as : List ℕ` with `∀ a ∈ as, 1 ≤ a`:
   `(syracuseVals as.length n = as ∧ syracuseIter as.length n = m) ↔ 2 ^ as.sum * m = 3 ^ as.length * n + syrAffineConst as`.
   *(Proof: induction on `as`; forward is `syracuseIter_affine_eq`, reverse strips `2^a` since `3 * n + 1` matches `2^a * (odd)`.)*

### 4.2 Section 3: Exact Finite-Distribution Proposition 1.8 (`rach`)

1. **`logOddSet (a b : ℝ) : Finset ℕ := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Odd`**
   **`logOddSum (a b : ℝ) : ℝ := ∑ n ∈ logOddSet a b, (1 : ℝ) / (n : ℝ)`**
   **`logOddProb (a b : ℝ) (P : ℕ → Prop) : ℝ := (∑ n ∈ (logOddSet a b).filter P, (1 : ℝ) / (n : ℝ)) / logOddSum a b`**
2. **Integral-test bounds for APs in `[a, b]`**:
   - `sum_inv_ap_Icc_le`: For `1 ≤ a ≤ b`, `q ≥ 1`, `r < q`:
     `∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (· % q = r), (1 : ℝ) / n ≤ 1 / a + (1 / q) * Real.log (b / a)`.
   - `sum_inv_ap_Icc_ge`: For `1 ≤ a`, `a + q ≤ b`:
     `(1 / q) * Real.log (b / a) - 2 / a ≤ ∑ n ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (· % q = r), (1 : ℝ) / n`.
   - Corollary (`logOddSum_approx`): For `a ≥ 4`, `b ≥ 2 * a`:
     `|logOddSum a b - (1 / 2) * Real.log (b / a)| ≤ 3 / a`.
   - Corollary (`logOddProb_mod_two_pow_tv`): For `a ≥ 4`, `b ≥ 2 * a`, `q = 2 ^ n'`, `q ≤ a / 4`:
     `∑ r ∈ (Finset.range q).filter Odd, |logOddProb a b (· % q = r) - (2 : ℝ) ^ (-(n' - 1 : ℤ))| ≤ 6 * q / (a * Real.log (b / a))`.
3. **Strong Proposition 1.8 (`syracuseVals_tv_le_of_mod_two_pow_tv`)**:
   For ANY probability weights `w : ℕ → ℝ` supported on odd integers in a `Finset ℕ` `S` and ANY `n ≥ 1`, `n' ≥ 3 * n`:
   Let `D := ∑ r ∈ (Finset.range (2^n')).filter Odd, |P_w(N % 2^n' = r) - 2^{-(n'-1)}|`.
   Then for ANY predicate `Q : List ℕ → Prop`:
   `|P_w(Q (syracuseVals n N)) - P_{Geom(2)^n, trunc P}(Q)| ≤ 2 * D + 2 * (8 / 9 : ℝ) ^ n + n * (1/2)^P`
   (provided `P ≥ n'`).
   *(Proof: disjointness of `TaoReduction.exists_unique_mod_of_syracuseVals` cylinders for `as.sum < n'` + `geomTrunc_upper_three_halves` at `L = 3 * n` — ~45 LOC total, ZERO Stirling's formula!)*

### 4.3 Section 4: Proposition 1.10 (`transport`) from `Prop114Decay`

Fix `alpha := (1001 : ℝ) / 1000`, `n0 (x : ℝ) := ⌊Real.log x / (10 * Real.log 2)⌋₊`, `m0 (x : ℝ) := ⌊((alpha - 1) / 100) * Real.log x⌋₊`.
Define first passage (computable/decidable using `Nat.find` or `sInf`):
```lean
/-- Does the Syracuse orbit of `n` ever reach `≤ x`? -/
def reachesLe (x : ℝ) (n : ℕ) : Prop := ∃ k : ℕ, (syracuseIter k n : ℝ) ≤ x

/-- First passage time `T_x(n)` (defined when `reachesLe x n`, else `0`). -/
noncomputable def firstPassageTime (x : ℝ) (n : ℕ) : ℕ :=
  if h : reachesLe x n then Nat.find h else 0

/-- First passage location `Pass_x(n) = syracuseIter (T_x n) n` (or `1` if never `≤ x`). -/
noncomputable def firstPassageLoc (x : ℝ) (n : ℕ) : ℕ :=
  if h : reachesLe x n then syracuseIter (Nat.find h) n else 1
```
*(Clean alternative: `firstPassageLoc` returns `1` on `¬ reachesLe x n`, matching Tao's convention verbatim!)*

Steps of Section 4:
1. **`tao_prop_110_fail`** (`\eqref{fail}`):
   For `x ≥ X₀` and `y ∈ {x^α, x^{α^2}}`:
   `logOddProb y (y ^ alpha) (fun N => ¬ reachesLe x N) ≤ C * (Real.log x) ^ (-(1/5 : ℝ))` (in fact `≤ C * x ^ (-c)`).
   *(Proof: apply `syracuseVals_tv_le_of_mod_two_pow_tv` at `n = n0 x, n' = 3 * n0 x`, plus `geomTrunc_two_sided_chernoff` for `|a| ≤ 1.9 n0` giving `Syr^{n0}(N) ≤ 3^{n0} 2^{-1.9 n0} x^{α^3} + 3^{n0} ≤ x`.)*
2. **Good tube & `I_y`, `E'` definitions**:
   - `goodTube (x : ℝ) (n' : ℕ) (as : List ℕ) : Prop := as.length = n' ∧ (∀ a ∈ as, 1 ≤ a) ∧ ∀ j ≤ n', |((as.take j).sum : ℝ) - 2 * j| < (Real.log x) ^ ((3 : ℝ) / 5)`
   - `I_y(x, y) := Finset.Icc ⌈Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊ ⌊Real.log (y ^ alpha / x) / Real.log (4 / 3) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊`
   - `E'(x, E) := (Finset.Icc ⌈Real.exp (-(Real.log x)^((7:ℝ)/10)) * (4/3)^(m0 x) * x⌉₊ ⌊Real.exp ((Real.log x)^((7:ℝ)/10)) * (4/3)^(m0 x) * x⌋₊).filter (fun M => Odd M ∧ reachesLe x M ∧ firstPassageTime x M = m0 x ∧ E (firstPassageLoc x M))`
3. **`tao_prop_110_approx_formula`** (`\eqref{approx-form}`):
   Prove the exact double implication of events on `goodTube x (n0 x)` (`collatz.tex` lines 766–805) + `syracuseVals_eq_iff_affine`, yielding:
   `|logOddProb y (y^alpha) (fun N => E (firstPassageLoc x N)) - ∑ n ∈ I_y, ∑ a ∈ goodTubeFinset (n - m0), ∑ M ∈ E', logOddProb y (y^alpha) (fun N => 2^a.sum * M = 3^(n - m0) * N + syrAffineConst a)| ≤ C * (Real.log x) ^ (-(1/5 : ℝ))`.
4. **Explicit inversion (`\eqref{this}`)**:
   For `n ∈ I_y`, `a ∈ goodTubeFinset (n - m0)`, `M ∈ E'`:
   `2^a.sum * M = 3^(n - m0) * N + syrAffineConst a` has a unique odd solution `N ∈ [y, y^α]` iff `(M : ZMod (3^(n-m0))) = syrWalkMod (n-m0) a 0`, and its weight is
   `(1 + O(x^{-0.3})) / (((alpha - 1) / 2) * Real.log y) * (2^(-a.sum) * 3^(n - m0) / M)`.
5. **`tao_lemma_4_2_loam`** (Corrected Lemma 4.2):
   Define `c_n (X : ZMod (3^(n - m0))) : ℝ := (3 : ℝ)^(n - m0) * ∑ M ∈ E'.filter (fun M => (M : ZMod (3^(n-m0))) = X), (1 : ℝ) / M`.
   Prove `∃ C_loam > 0, ∀ x ≥ X₀, ∀ n ∈ I_y, ∀ X, c_n X ≤ C_loam`, using CRT (`Nat.Coprime (2^(|a|+1)) (3^(n-m0))`) + `sum_inv_ap_Icc_le` + the fixed finite sum `∑ a_{m0} 2^{-|a|} ≤ 3` and rational tilt `r = 3/2` for `2^{|a|} > x^{0.5}`!
6. **Application of `Prop114Decay` (`\eqref{zeno}`) & `tao_prop_110_of_prop114`**:
   Apply `Prop114Decay` at `A = 1`, `(m0 x, n - m0 x)` to replace `syrMeasure (n - m0) X` by `3^{2 m0 - n} syrMeasure m0 (projThreePow ... X)`, obtaining `Z = ∑ M ∈ E', 3^{m0} * syrMeasure m0 M / M` independent of `n` and `y`!
   Conclude:
   ```lean
   theorem tao_prop_110_of_prop114 (h114 : Prop114Decay) :
       ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
         ∀ x : ℝ, X₀ ≤ x →
           logOddProb (x ^ alpha) ((x ^ alpha) ^ alpha) (fun N => ¬ reachesLe x N) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
           logOddProb (x ^ (alpha ^ 2)) ((x ^ (alpha ^ 2)) ^ alpha) (fun N => ¬ reachesLe x N) ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)) ∧
           ∀ E : ℕ → Prop,
             |logOddProb (x ^ alpha) ((x ^ alpha) ^ alpha) (fun N => E (firstPassageLoc x N)) -
              logOddProb (x ^ (alpha ^ 2)) ((x ^ (alpha ^ 2)) ^ alpha) (fun N => E (firstPassageLoc x N))| ≤
               C * (Real.log x) ^ (-(1 / 5 : ℝ))
   ```

### 4.4 Section 2: `Prop 1.10 → Theorem 1.7 → Full Tao (2019) Theorem 1.1`

1. **One-step recursion (`B_step`)**:
   Define `E_N0 n := ∃ k, syracuseIter k n ≤ N_0` and `B N_0 x := logOddProb (x^alpha) ((x^alpha)^alpha) (fun N => reachesLe x N ∧ E_N0 (firstPassageLoc x N))`.
   If `reachesLe x N ∧ E_N0 (firstPassageLoc x N)`, then `reachesLe (x^alpha) N ∧ E_N0 (firstPassageLoc (x^alpha) N)` (since `firstPassageTime (x^alpha) N ≤ firstPassageTime x N`, so the orbit of `firstPassageLoc (x^alpha) N` contains `firstPassageLoc x N`!).
   Hence `B N_0 (x ^ alpha) ≥ B N_0 x - 2 * C * (Real.log x) ^ (-(1/5 : ℝ))` for all `x ≥ X₀`.
2. **Geometric telescoping (`tao_block_tail_of_prop110`)**:
   For `N_0 ≥ X₀ ^ alpha` and `x ≥ N_0`, pick minimal `J` with `x_0 := x ^ (alpha ^ (-(J + 1 : ℤ))) ≤ N_0`.
   Then `x_0 ∈ [N_0^(1/alpha), N_0]`, `B N_0 x_0 ≥ 1 - C * (Real.log x_0)^(-(1/5 : ℝ))`, and summing `(alpha^j * Real.log x_0)^(-(1/5 : ℝ))` gives
   `logOddProb x (x ^ alpha) (fun N => ∀ k, N_0 < syracuseIter k N) ≤ C' * (Real.log N_0) ^ (-(1/5 : ℝ))`.
3. **Interval covering of `[1, X]` (`tao_theorem_1_7_of_prop110`)**:
   Cover `(N_0, X]` by `[N_0^(alpha^j), N_0^(alpha^(j+1))]` (`0 ≤ j ≤ M`), bound `harmonicSum ⌈X^alpha⌉₊ / harmonicSum X ≤ 2 * alpha` for large `X`, obtaining:
   `upperLogDensity (fun n => Odd n ∧ ∀ k, N_0 < syracuseIter k n) ≤ C'' * (Real.log N_0) ^ (-(1/5 : ℝ))`.
4. **Master Conditional Theorem (`tao_2019_of_prop114` & `tao_2019_of_prop117`)**:
   Since `(Real.log N_0)^(-(1/5 : ℝ)) → 0` as `N_0 → ∞`, apply `TaoReduction.tao_reduction_to_syracuse_cutoff` directly to conclude:
   ```lean
   theorem tao_2019_of_prop117 (h117 : Prop117Decay)
       (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
       HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n)
   ```

---

## 5. Verification & Zero-Cheat Checklist

- **Standard axioms only**: `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
- **Zero cheat primitives**: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `unsafe`, 0 `implemented_by`, 0 `extern`, 0 `partial`, 0 `native_decide`, 0 `ofReduceBool`, 0 `ofReduceNat`, 0 `set_option` overrides (including in comments/docstrings).
- **Zero warnings / zero errors** under `lake build Collatz.TaoProp114` and `lake build Collatz.TaoFineScale`.
- **Zero modifications** to existing modules (`Collatz.lean`, `Collatz/Verify.lean`, `research/AUDIT.md`, or prior Lean files).
