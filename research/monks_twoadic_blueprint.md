# Blueprint P: Monks (2006) Arithmetic-Progression Sufficiency, Sharp `X^{0.852}` AP Zero-One Dichotomies, and Deep Bernstein–Lagarias (1994/1996) `2`-Adic Conjugacy & Calculus

**Author**: `strategy-cycles`  
**Target Lean 4 Modules** (zero edits to any existing audited `.lean` file, strictly standard foundations `{propext, Classical.choice, Quot.sound}`, zero `MeasureTheory`, zero `tsum`, zero `sorry`/`axiom`/`native_decide`/`set_option` overrides):
1. **`Collatz/MonksSufficiency.lean`** (~950–1,150 LOC)
2. **`Collatz/BernsteinTwoAdic.lean`** (~900–1,100 LOC)

**Computational Verification**: Every algebraic identity, constructive Monks witness (20 tricky cases including `2 ∣ B`, `3 ∣ B`, `6 ∣ B`, `Q ∈ {5, 7, 19, 35}`, `A = 0`, `3 ∣ m`), exhaustive Bernstein mod-`2^L` inverse (`L ∈ {1, 2, 4, 8, 10}`, 1,302 residues), exhaustive rational `ℤ_{(2)}`-cycle bijection (all 510 nonempty binary words of length `1 ≤ L ≤ 8`), `mod 4`/`mod 8` nowhere-differentiability identities, and finite permutation statistics of `Φ_n` (`n = 1..20`) is independently verified in `experiments/monks_twoadic_verify.py` (exit 0).

---

## Executive Summary & Architecture

We establish two completely unconditional, zero-conflict pillars extending `Collatz/UniversalBasin.lean` and `Collatz/TwoAdic.lean`:

| Module | Landmark Theorems | Key Technique | Existing Audited Dependencies |
|---|---|---|---|
| `Collatz/MonksSufficiency.lean` | **Monks (2006)** strong sufficiency of EVERY AP `A + B ℕ` (`A ≥ 0, B ≥ 1`, zero coprimality); `2`-adic clopen-ball sufficiency; arbitrarily sparse odd strongly sufficient sets (`≤ g(X)` for any `g → ∞` + explicit `O(√(log X))` odd set); **NEW Sharp Pointwise `X^{213/250}` (`0.852`) Zero-One Dichotomy on EVERY AP `A + B ℕ`** | Pure-`ℕ` `3`-adic/CRT parity-word synthesis (`s = (v+1+Q) φ(Q)` decoupling `mod 3^{v+1}` from `mod Q`) + uniform affine injection `z ↦ A + B t(z)` + `piStarNoThree` reusing `cert12_checkSubW` | `Collatz.Core`, `Collatz.Terras`, `Collatz.KrasikovLagarias`, `Collatz.KrasikovCert`, `Collatz.UniversalBasin`, `Collatz.TaoDivergence`, `Collatz.TwoAdic` |
| `Collatz/BernsteinTwoAdic.lean` | **Bernstein (1994)** exact mod-`2^L` & `Tendsto` inverse `Ψ(y) = -∑ 2^{d_k}/3^{k+1}`; exact `ℤ_{(2)}`-cycle bijection `w^∞ ↔ c_w / (2^L - 3^k)`; `y ∈ ℤ_{(2)} ∩ ℚ ↔ shift2`-eventually-periodic; Lagarias–Bernstein Periodicity equivalences; **Exact Quantitative `2`-Adic Nowhere-Differentiability of BOTH `Φ` and `Ψ`** (`≥ (1/4) ‖h‖`); **Complete Local Permutation Structure of `Φ_n : Equiv.Perm (ZMod (2^n))`** (`order ∣ 2^{n-2}`, **Bernstein–Lagarias `sign(Φ_n) = -1` for all `n ≥ 3`**, even `#Fix(Φ_n) ≥ 2n - 1`, infinite fixed points `{0} ∪ {-2^k} ∪ {2^k/3}`, infinite `2`-cycles `{(2^k, -2^k/3)}`, finite-order barrier) | Exact `ℤ_[2]` Terras affine lift, `Φ_2 = id`, `Φ_3 = swap 1 5`, `α ∘ β` wreath-product factorization + `∑_{j<M} ⌊(3j+2)/M⌋ = M + 1` | `Collatz.TwoAdic`, `Collatz.Terras`, `Collatz.Core`, `Mathlib.GroupTheory.Perm.Sign`, `Mathlib.GroupTheory.OrderOfElement`, `Mathlib.Data.Nat.Totient` |

### Verified Public Interface Check (Zero Edits Needed to Existing Files)
All upstream declarations referenced below were verified `public` in the active Lean 4.36.0 workspace:
- `Collatz.Core`: `comp_affine`, `compOddCount_add_pow_two`, `compIter_add_pow_two`, `collatzIter_compIter`, `reachesOne_iff_compReachesOne`, `IsBoundedOrbit`, `IsPeriodic`, `IsEventuallyPeriodic`.
- `Collatz.Terras`: `compParityVec`, `compParityVec_bijective`, `compParityVec_mod`, `compParityVec_add_pow_two`.
- `Collatz.KrasikovLagarias`: `two_primitive_root_three_pow`, `piStarSet`, `piStar`, `next4`, `r1`, `r3`, `liftMin3`, `TriTree`, `KrasikovCert`, `checkIdx`, `checkSubW`, `checkIdx_forall_of_checkSubW`.
- `Collatz.KrasikovCert`: `cert12`, `t12_0`, `t12_1`, `t12_2`, `cTree12`, `wTree12`, `cert12_checkParams`, `cert12_checkZip`, `cert12_checkSubW`.
- `Collatz.UniversalBasin`: `CycleFree`, `cycleFreeClass`, `exists_cycleFree_seed_of_collatz_invariant`, `backwardTree_card_lower_bound_cycleFree_0852`, `piStar_lower_bound_cycleFree_0852`.
- `Collatz.TaoDivergence`: `DivergentOrbit`, `ReachesNontrivialCycle`, `OscillatingUnboundedOrbit`, `BackwardTree`, `reachesOne_collatzIter_iff`, `divergentOrbit_collatzIter_iff`, `reachesNontrivialCycle_iff_bounded_and_not_reachesOne`.
- `Collatz.TwoAdic`: `compStep2`, `shift2`, `Phi`, `Psi`, `Phi_Psi`, `Psi_Phi`, `Phi_bijective`, `Phi_dvd_iff`, `norm_Phi_sub`, `isometry_Phi`, `Phi_compStep2`, `Phi_compStep2_iter`, `two_mul_Phi_compStep2`, `toZModPow_Phi`, `toZModPow_appr`, `two_pow_dvd_iff_toZModPow`, `isUnit_three_padic`, `three_mul_Phi_one`, `reachesOne_iff_twoAdic`, `collatzConjecture_iff_twoAdic`.
- Mathlib v4.36.0: `Equiv.Perm.sign`, `orderOf`, `Nat.ModEq.pow_totient`, `Nat.totient_prime_pow`, `PadicInt.norm_natCast_eq_one_iff`.

---

## Part 1: `Collatz/MonksSufficiency.lean`

### 1.1 Fundamental `2^k`-Divisibility Characterization of `compIter k`

Given a length-`k` parity vector `v : Fin k → Bool` with `1`-positions `d_0 < d_1 < ... < d_{s-1} < k`, define its exact affine constant:
```lean
def wordConst (d : List ℕ) : ℕ := ... -- ∑_{i=0}^{s-1} 3^{s - 1 - i} * 2^{d_i}
```
Equivalently, for a strictly increasing function `d : Fin s → ℕ` with `∀ i, d i < k`:
$$c(d) := \sum_{i : \mathrm{Fin}\; s} 3^{s - 1 - i.1} \cdot 2^{d(i)}.$$

**Lemma 1.1 (`compConst_eq_wordConst`)**: For every `k, n : ℕ`, if `v = compParityVec k n` has `s = compOddCount k n` ones at strictly increasing positions `d_0 < ... < d_{s-1} < k`, then `compConst k n = ∑_{i < s} 3^{s - 1 - i} 2^{d_i}`.
*Proof*: Straightforward induction on `k` generalizing `n` matching the recursive definition of `compConst` in `Collatz/Core.lean:363` (`0` if even `↦ 2 * compConst`, odd `↦ 3^{s'} + 2 * compConst`). Each `d_i` shifts to `d_i + 1` on the recursive call (`2 * 2^{d_i} = 2^{d_i + 1}`), and an odd step at index `0` prepends `d_0 = 0` with weight `3^{s'} * 2^0 = 3^{s'}`.

**Lemma 1.2 (`compIter_eq_of_two_pow_mul_eq`)**: For every `k, s : ℕ`, strictly increasing `d : Fin s → ℕ` with `∀ i, d i < k`, and `x, y : ℕ`:
$$2^k \cdot y = 3^s \cdot x + \sum_{i : \mathrm{Fin}\; s} 3^{s - 1 - i.1} \cdot 2^{d(i)} \implies \operatorname{compIter}\; k\; x = y.$$
*Proof* (4 lines, 100% elementary):
1. Define `v : Fin k → Bool := fun j => decide (∃ i : Fin s, d i = j.1)`.
2. By `Terras.compParityVec_bijective k`, choose `r : Fin (2^k)` with `compParityVec k r.1 = v`.
3. By Lemma 1.1 & `Core.comp_affine k r.1`: `2^k * compIter k r.1 = 3^s * r.1 + c(d)`.
4. Thus `3^s * x + c(d) ≡ 0 ≡ 3^s * r.1 + c(d) [MOD 2^k]`. Since `Nat.Coprime (3^s) (2^k)`, cancel `3^s` to get `x ≡ r.1 [MOD 2^k]`.
5. By `compParityVec_mod`, `compParityVec k x = v`, hence `compOddCount k x = s` and `compConst k x = c(d)`. By `Core.comp_affine k x`, `2^k * compIter k x = 3^s * x + c(d) = 2^k * y`; cancel `2^k > 0`. ∎

---

### 1.2 Pure-`ℕ` Constructive Proof of Monks (2006) for Arbitrary `(A, B)` (`A ≥ 0, B ≥ 1`)

**Lemma 1.3 (`two_pow_totient_three_pow` & `two_pow_mod_three_pow_eq_one_dvd`)**: For every `k ≥ 1`:
1. `2 ^ (2 * 3 ^ (k - 1)) ≡ 1 [MOD 3 ^ k]`.
2. For all `r : ℕ`, `2 ^ r ≡ 1 [MOD 3 ^ k] → 2 * 3 ^ (k - 1) ∣ r`.
*Proof*:
1. `Nat.ModEq.pow_totient` applied to `Nat.Coprime 2 (3 ^ k)` with `Nat.totient_prime_pow Nat.prime_three (by omega : 0 < k)` (`(3^k).totient = 3^(k-1) * 2`).
2. Write `r = (2 * 3^(k-1)) * q + rem` (`rem < 2 * 3^(k-1)`). By (1), `2^rem ≡ 1 [MOD 3^k]`. If `0 < rem`, then `∀ j, 2^(j % rem) % 3^k = 2^j % 3^k`, so the image of `Finset.range (2 * 3^(k-1))` under `j ↦ 2^j % 3^k` has cardinality `≤ rem < 2 * 3^(k-1)`, contradicting surjectivity onto `U = {m < 3^k | m % 3 ≠ 0}` (`|U| = 2 * 3^(k-1)`) from `KrasikovLagarias.two_primitive_root_three_pow`. ∎

**Lemma 1.4 (`monks_odd_modulus_affine_family`) — The Core Uniform Affine Lifting Theorem**:
Let `A₁ : ℕ` and `M : ℕ` with `M % 2 = 1` (`M ≥ 1`). Write `M = 3^g * Q` with `Nat.Coprime Q 6` (`Q ≥ 1`). Set:
- `E_Q := Nat.totient Q` (`E_Q ≥ 1`),
- `v := E_Q.factorization 3` (so `E_Q = 3^v * E'` with `Nat.Coprime 3 E'`),
- `s := (v + 1 + Q) * E_Q` (note `s ≥ 2`, `s ≥ v + 1`, `E_Q ∣ s`),
- `M_tot := 3 ^ (s + g) * Q = 3 ^ s * M`.

Then for **EVERY** residue `z₀ : ℕ` with **`3 ∤ z₀`** (`z₀ % 3 ≠ 0`), there exist `N : ℕ`, `c_v : ℕ`, and strictly increasing `d : Fin s → ℕ` (all depending **ONLY** on `(A₁, M, z₀ % M_tot)`!) such that:
1. `∀ i : Fin s, d i < N`,
2. `c_v = ∑ i : Fin s, 3 ^ (s - 1 - i.1) * 2 ^ (d i)`,
3. `c_v + 3 ^ s * A₁ < 2 ^ N`,
4. `M_tot ∣ (2 ^ N * z₀ - (c_v + 3 ^ s * A₁))` (equivalently `2 ^ N * z₀ ≡ c_v + 3 ^ s * A₁ [MOD 3 ^ s * M]`),
5. Consequently, for **EVERY** `z ≥ 1` with `z ≡ z₀ [MOD M_tot]`, setting
   $$t(z) := \frac{2^N \cdot z - (c_v + 3^s \cdot A_1)}{3^s \cdot M} \in \mathbb{N}$$
   yields `1 ≤ t(z)`, exact division `3^s * (A₁ + M * t(z)) + c_v = 2^N * z`, and by Lemma 1.2:
   $$\mathbf{\operatorname{compIter}\; N\; (A_1 + M \cdot t(z)) = z}!!$$

*Exact Constructive Proof (100% pure `ℕ`, zero gaps — verified across all 20 cases in `experiments/monks_twoadic_verify.py`)*:
1. **Base exponents**: Set `d_base (i : Fin s) := 2 * i.1 * E_Q` for `i.1 < s - 1`.
2. **Pinning `mod 3^{v+1}` via `d_{s - 1}`**: Let `P_top := ∑ j ∈ Finset.Icc 1 v, 3^j * 2^(d_base ⟨s - 1 - j, _⟩)`. Since `3 ∣ P_top` and `3 ∤ z₀`, the residue `w := (z₀ % 3^(v+1) + 3^(v+1) - P_top % 3^(v+1)) % 3^(v+1)` satisfies `w < 3^(v+1)` and `w % 3 ≠ 0`. By `two_primitive_root_three_pow` at `k = v + 1 ≥ 1`, there exists `e₀ < 2 * 3^v` with `2^{e₀} ≡ w [MOD 3^(v+1)]`. Choose `d_last := e₀ + (2 * 3^v) * (2 * (s - 1) * E_Q + 2)`. Then:
   - `d_last > d_base(s - 2) + 1`,
   - `2^{d_last} ≡ w [MOD 3^(v+1)]` (by Lemma 1.3(1)),
   - hence `P_top + 2^{d_last} ≡ z₀ [MOD 3^(v+1)]`!
3. **Pinning `mod Q` without disturbing `mod 3^{v+1}`**:
   Let `C₀ := (∑_{i < s - 1} 3^{s-1-i} 2^{d_base i} + 2^{d_last}) % Q`. Pick `r := (z₀ % Q + 2 * Q - A₁ % Q - C₀) % Q < Q`.
   Define the `r` bumped indices `I_r := {s - 1 - (v + 1 + u) * E_Q | 0 ≤ u < r}` and set:
   $$d(i) := \begin{cases} d_{\mathrm{last}} & \text{if } i = s - 1, \\ 2 i E_Q + 1 & \text{if } i \in I_r, \\ 2 i E_Q & \text{otherwise.} \end{cases}$$
   Check every invariant:
   - *Index bounds*: For `0 ≤ u < r < Q`, `(v + 1 + u) * E_Q ≤ (v + Q) * E_Q = s - E_Q ≤ s - 1`, so `i_u ≥ 0`; and `(v + 1 + u) * E_Q ≥ (v + 1) * E_Q ≥ v + 1`, so **`i_u < s - 1 - v`**! Thus NO bumped index touches `{s - 1 - v, ..., s - 1}`!
   - *Strict monotonicity*: For `i < s - 2`, `d(i) ≤ 2 i E_Q + 1 < 2 (i + 1) E_Q ≤ d(i + 1)` (since `2 E_Q ≥ 2 > 1`); for `i = s - 2`, `d(s - 2) ≤ d_base(s - 2) + 1 < d_last = d(s - 1)`!
   - *Value `mod 3^{v+1}`*: Every term with `i < s - 1 - v` has `s - 1 - i ≥ v + 1`, so `3^{v+1} ∣ 3^{s-1-i}`. Hence **`c_v ≡ P_top + 2^{d_last} ≡ z₀ [MOD 3^(v+1)]`**!
   - *Value `mod Q`*: Each bumped index `i_u` shifts `2^{d(i_u)}` from `1` to `2 (mod Q)` and has `3^{s - 1 - i_u} = 3^{(v+1+u) E_Q} ≡ 1 (mod Q)` (since `E_Q = φ(Q)` and `Nat.Coprime 3 Q`). Thus `c_v ≡ C₀ + r ≡ z₀ - A₁ [MOD Q]` (i.e., `c_v + A₁ ≡ z₀ [MOD Q]`)!
4. **Solving for `N` via `two_primitive_root_three_pow` + CRT**:
   - Since `s ≥ 2`, `c_v ≡ 2^{d_last} ≢ 0 (mod 3)`, so `3 ∤ (c_v + 3^s A₁)`. Since `3 ∤ z₀`, let `z₀_inv` be the modular inverse of `z₀` mod `3^{s+g}`. By `two_primitive_root_three_pow` at `k = s + g ≥ 2`, there exists `N₀ < 2 * 3^{s+g-1}` such that:
     $$2^{N_0} \cdot z_0 \equiv c_v + 3^s \cdot A_1 \pmod{3^{s+g}}.$$
   - Reducing modulo `3^{v+1}` (using `v + 1 ≤ s ≤ s + g` and `c_v ≡ z₀ [MOD 3^{v+1}]`):
     $$2^{N_0} \cdot z_0 \equiv c_v \equiv z_0 \pmod{3^{v+1}} \implies 2^{N_0} \equiv 1 \pmod{3^{v+1}}.$$
     By Lemma 1.3(2), **`2 * 3^v ∣ N₀`**!
   - Let `m_A := 2 * 3^{s+g-1}` and `m_B := E_Q`, and `D := Nat.gcd m_A m_B`. Because `E_Q = 3^v * E'` with `Nat.Coprime 3 E'`, `Nat.gcd_mul_dvd_mul_gcd` gives `D ∣ gcd(E_Q, 2) * gcd(3^v * E', 3^{s+g-1}) ∣ 2 * 3^v ∣ N₀`!
   - Therefore `Nat.Coprime (m_B / D) (m_A / D)`, so choose `k_crt` with `(m_B / D) * k_crt ≡ (N₀ / D) [MOD m_A / D]`, and set `N_base := m_B * k_crt`. Then `N_base ≡ N₀ [MOD m_A]` AND `E_Q ∣ N_base`!
   - Let `L_step := (m_A / D) * m_B ≥ 1` (`m_A ∣ L_step` and `E_Q ∣ L_step`). Set `N := N_base + L_step * (d_last + c_v + 3^s * A₁ + 1)`.
     By `Nat.lt_two_pow_self`, `2^N > N > d_last` AND `2^N > c_v + 3^s * A₁`!
5. **Simultaneous divisibility**:
   - Modulo `3^{s+g}`: `2^N * z₀ ≡ 2^{N₀} * z₀ ≡ c_v + 3^s * A₁ [MOD 3^{s+g}]`.
   - Modulo `Q`: since `E_Q ∣ N` and `E_Q ∣ s`, `2^N ≡ 1` and `3^s ≡ 1 [MOD Q]`, so `2^N * z₀ ≡ z₀ ≡ c_v + A₁ ≡ c_v + 3^s * A₁ [MOD Q]`.
   - Since `Nat.Coprime (3^{s+g}) Q`, `3^{s+g} * Q = 3^s * M` divides `2^N * z₀ - (c_v + 3^s * A₁)`!
   - For any `z ≥ 1` with `z ≡ z₀ [MOD 3^s * M]`, `2^N * z ≥ 2^N > c_v + 3^s * A₁`, so `t(z) ≥ 1`, `3^s * (A₁ + M * t(z)) + c_v = 2^N * z`, and Lemma 1.2 gives `compIter N (A₁ + M * t(z)) = z`. ∎

**Theorem 1.5 (`monks_ap_hits_forward_orbit` — Exact Constructive Monks (2006) Theorem)**:
For **EVERY** `A : ℕ`, `B ≥ 1` (zero coprimality!), and **EVERY** `m ≥ 1`:
there exist `t : ℕ` (`x := A + B * t > 0`), `j : ℕ`, and `k : ℕ` such that
$$\operatorname{collatzIter}\; j\; (A + B \cdot t) = \operatorname{collatzIter}\; k\; m.$$
(More sharply, `compIter (e + N) (A + B * t) = compStep (stripTwos m)` where `e = twoVal B`!)
*Proof* (5 lines from Lemma 1.4):
1. Factor `B = 2^e * B_odd` (`e := twoVal B`, `B_odd := stripTwos B` odd).
2. By `Core.compIter_add_pow_two e A (B_odd * t)`: for all `t`, `compIter e (A + B * t) = A₁ + M * t` where `A₁ := compIter e A` and `M := 3^(compOddCount e A) * B_odd` is **ODD** (`M ≥ 1`).
3. Let `m₁ := compStep (stripTwos m)`. Since `stripTwos m` is odd, `m₁ = (3 * stripTwos m + 1) / 2 ≥ 2` satisfies `m₁ % 3 = 2` (so `3 ∤ m₁`) and `collatzIter (twoVal m + 2) m = m₁`.
4. Apply Lemma 1.4 to `(A₁, M, z₀ := m₁)` at `z := m₁`: we get `t ≥ 1` (`x = A + B * t ≥ 1`) and `N` with `compIter N (A₁ + M * t) = m₁`, so `compIter (e + N) (A + B * t) = m₁`.
5. Convert `compIter (e + N)` to `collatzIter` via `Core.collatzIter_compIter`. ∎

**Corollary 1.6 (Strong Sufficiency of Every AP `A + B ℕ` — 4 Headline Statements)**:
Define `IsCollatzInvariant (P : ℕ → Prop) : Prop := ∀ k n, P (collatzIter k n) ↔ P n`.
1. **`monks_ap_strongly_sufficient`**: For every `A : ℕ, B ≥ 1` and every `IsCollatzInvariant P`:
   `(∀ n : ℕ, 0 < A + B * n → P (A + B * n)) → ∀ m : ℕ, 0 < m → P m`.
2. **`monks_ap_sufficient_collatz`**: `(∀ n, 0 < A + B * n → ReachesOne (A + B * n)) → CollatzConjecture`.
3. **`monks_ap_sufficient_no_divergence`**: `(∀ n, 0 < A + B * n → ¬ DivergentOrbit (A + B * n)) → ∀ m > 0, ¬ DivergentOrbit m`.
4. **`monks_ap_sufficient_no_nontrivial_cycles`**: `(∀ n, 0 < A + B * n → ¬ ReachesNontrivialCycle (A + B * n)) → ∀ m > 0, ¬ ReachesNontrivialCycle m`.
5. **`twoAdic_ball_strongly_sufficient`**: For every `b : ℤ_[2]`, `k : ℕ`, and `IsCollatzInvariant P`:
   `(∀ n : ℕ, 0 < n → (2 : ℤ_[2]) ^ k ∣ ((n : ℤ_[2]) - b) → P n) → ∀ m > 0, P m` (and specifically for `CollatzConjecture`!).
   *Proof*: Apply Corollary 1.6(1) to `A := b.appr k`, `B := 2 ^ k`, noting `(2 : ℤ_[2]) ^ k ∣ ((A + B * n : ℕ) - b)` by `TwoAdic.two_dvd_sub_appr`.

---

### 1.3 Arbitrarily Sparse Odd Strongly Sufficient Sets

**Theorem 1.7 (`exists_odd_strongly_sufficient_le_bound`)**:
For **EVERY** diverging function `g : ℕ → ℝ` (`Filter.Tendsto g Filter.atTop Filter.atTop`), there exists a set `S : Set ℕ` of **odd** positive integers such that:
1. `∀ x ∈ S, 0 < x ∧ x % 2 = 1`,
2. **Strong sufficiency**: `∀ m > 0, ∃ x ∈ S, ∃ j k, collatzIter j x = collatzIter k m`,
3. **Arbitrarily thin counting bound**: `∃ X₀ : ℕ, ∀ X ≥ X₀, (((Finset.Icc 1 X).filter (· ∈ S)).card : ℝ) ≤ g X`.

*Corollary (`exists_odd_strongly_sufficient_div_f`)*: For any `f : ℕ → ℝ` with `Tendsto (fun X => (X : ℝ) / f X) atTop atTop` (i.e., `f(X) = o(X)` — necessary since `S` must be infinite), `∃ S` odd strongly sufficient with `|S ∩ [1, X]| ≤ X / f X` for all large `X`.
*Explicit Computable `O(√(log X))` Companion (`explicit_sublog_odd_strongly_sufficient`)*: Setting
$$x_m := \frac{2^{2 (m^2 + 1) + 1} \cdot \operatorname{compStep}(\operatorname{stripTwos}(m)) - 1}{3} \qquad (m \ge 1),$$
every `x_m` is odd (`3 * x_m + 1 = 2^{2 m^2 + 3} * m_1`), satisfies `collatzIter (2 m^2 + 4) x_m = collatzIter (twoVal m + 2) m`, and obeys `2^{2 m^2} ≤ x_m`, giving the completely computable bound `|S_exp ∩ [1, X]| ≤ Nat.sqrt (Nat.log 2 X) + 1`!

*Proof of Theorem 1.7*: For each `m ≥ 1`, let `N_m` satisfy `∀ X ≥ N_m, (m : ℝ) ≤ g X`. Recursively define `x_0 := 0` and `x_{m} := (2^{2 k_m + 1} * compStep (stripTwos m) - 1) / 3` choosing `k_m := max N_m x_{m-1} + 1` (since `2^{2k} > k`, `x_m > max N_m x_{m-1}`). Then `x_1 < x_2 < ...` is strictly increasing, every `x_m` is odd and hits `compStep (stripTwos m)`, and for any `X ≥ x_1`, if `r = |S ∩ [1, X]|` then `r ≥ 1` and `N_r < x_r ≤ X`, so `(r : ℝ) ≤ g X`. ∎

---

### 1.4 BRAND-NEW LANDMARK THEOREM: Sharp Pointwise `X^{213/250}` (`0.852`) Zero-One Power-Law Dichotomy on EVERY Single AP `A + B ℕ`!

We upgrade `UniversalBasin.lean`'s global `0.852` zero-one laws to **EVERY SINGLE ARITHMETIC PROGRESSION `A + B ℕ`** (`A ≥ 0, B ≥ 1`, zero coprimality!), with **ZERO `log X` loss**!

**Step 1 — `piStarNoThree` Uniform Basin Bound (Reusing Audited `cert12_checkSubW` with ZERO New Certificates!)**:
Define:
```lean
noncomputable def piStarNoThreeSet (a : ℕ) (x : ℝ) : Finset ℕ :=
  (piStarSet a x).filter (fun n => n % 3 ≠ 0)

noncomputable def piStarNoThree (a : ℕ) (x : ℝ) : ℕ :=
  (piStarNoThreeSet a x).card
```
**Theorem 1.8 (`piStarNoThree_lower_bound_cycleFree_0852`)**:
For EVERY `a ≥ 5` with `a % 3 = 2` and `CycleFree a`, and EVERY `X : ℝ` with `(a : ℝ) ≤ X`:
$$\frac{4000}{4 \cdot 582404} \cdot \left(\frac{X}{a}\right)^{213 / 250} \le \operatorname{piStarNoThree}\; a\; X.$$
*Proof* (~180 LOC mirroring `UniversalBasin.lean` §1, build time `< 0.5s` since `cert12_checkParams`/`cert12_checkZip`/`cert12_checkSubW` are already proved in `Collatz/KrasikovCert.lean`!):
- Define `phiKCycleFreeNoThree k i y := sInf ((fun a => piStarNoThree a (2^y * a)) '' cycleFreeClass k i)`.
- Every `a ∈ cycleFreeClass k i` has `a % 3 = 2 ≠ 0`, so `a ∈ piStarNoThreeSet a (2^y * a)` for `y ≥ 0` (`1 ≤ phiKCycleFreeNoThree k i y`).
- Monotonicity (`D2`: `b₀ = 4a`) and disjointness (`D1`: `b₀ = 4a, b₁ = (4a - 2)/3`; `D3`: `b₀ = 4a, b₂ = (2a - 1)/3`) are inherited in 1 line by `Finset.filter_subset_filter` and `Finset.disjoint_filter_filter` from `piStarSet`!
- The identical `Nat.strongRecOn` proof of `UniversalBasin.krasikov_lagarias_cycleFree_thm21` + `cert12_checkParams`/`cert12_checkZip`/`cert12_checkSubW` yields Theorem 1.8 directly!

**Step 2 — Uniform Affine Injection `z ↦ t(z)` into `A + B ℕ`**:
Given `A : ℕ, B ≥ 1`, let `e := twoVal B`, `B_odd := stripTwos B`, `A₁ := compIter e A`, `M := 3^(compOddCount e A) * B_odd` (odd), `M = 3^g * Q`, `s := (v + 1 + Q) * φ(Q)`, `M_tot := 3^s * M`.
For each `z₀ ∈ U := (Finset.range M_tot).filter (fun z => z % 3 ≠ 0)`, Lemma 1.4 gives a fixed `(N(z₀), c_v(z₀))`.
Set the finite uniform upper-scale constant (depending **ONLY** on `A, B`!):
$$C_{\max}(A, B) := \max_{z_0 \in U} 2^{N(z_0)} + 1 \ge 1.$$
Check the linear size bound for ANY `z ≥ 1` with `z % M_tot = z₀`:
$$t(z) = \frac{2^{N(z_0)} \cdot z - (c_v(z_0) + 3^s A_1)}{3^s M} \le 2^{N(z_0)} \cdot z \le C_{\max} \cdot z!$$
(Wait: since `t(z) ≤ 2^{N(z_0)} * z / (3^s M) ≤ 2^{N(z_0)} * z`, for `z ≤ ⌊X / C_max⌋` we get **`1 ≤ t(z) ≤ X`** immediately! Even better, `t(z)` is STRICTLY INCREASING in `z`, so `z ↦ t(z)` is **100% INJECTIVE** on `{z ∈ [1, ⌊X / C_max⌋] : z % M_tot = z₀}`!)

**Theorem 1.9 (`orbit_invariant_ap_zero_one_0852` — Master Sharp Zero-One Power-Law Dichotomy on EVERY AP `A + B ℕ`)**:
For **EVERY** `A : ℕ`, **EVERY** `B ≥ 1`, and **EVERY** `collatzIter`-invariant predicate `P : ℕ → Prop` with `¬ P 1`:
if `∃ m > 0, P m`, then there exist `c : ℝ` (`0 < c`) and `X₀ : ℕ` such that for **ALL** `X ≥ X₀`:
$$\mathbf{c \cdot X^{213 / 250} \le \#\big\{n \in [1, X] \;\big|\; P(A + B \cdot n)\big\}}!!$$
*Proof* (10 lines from Theorem 1.8 + Lemma 1.4):
1. By `UniversalBasin.exists_cycleFree_seed_of_collatz_invariant`, obtain `b ≥ 5` with `b % 3 = 2`, `CycleFree b`, and `P b`.
2. Let `X₀ := C_max * b + C_max`. For any `X ≥ X₀`, set `Y := X / C_max ≥ b`.
3. By Theorem 1.8, `piStarNoThree b Y ≥ c₀ * (Y / b)^{213/250}`. Every `z ∈ piStarNoThreeSet b Y` satisfies `1 ≤ z ≤ Y`, `z % 3 ≠ 0`, and `BackwardTree b z` (hence `P z`!).
4. Partition `piStarNoThreeSet b Y` by `z ↦ z % M_tot ∈ U` (`|U| ≤ M_tot`). By Finset pigeonhole (`Finset.exists_le_card_fiber_of_mul_le_card`), there exists `z₀ ∈ U` whose fiber `F` satisfies `M_tot * F.card ≥ piStarNoThree b Y`.
5. For every `z ∈ F`, Lemma 1.4 gives `t(z) ∈ [1, 2^{N(z₀)} * Y] ⊆ [1, X]` with `compIter (e + N(z₀)) (A + B * t(z)) = z`, hence `P (A + B * t(z))`!
6. Since `z ↦ t(z)` is injective on `F`, `#\{n ∈ [1, X] | P(A + B * n)\} ≥ F.card ≥ (1 / M_tot) * c₀ * (Y / b)^{213/250} ≥ c * X^{213/250}` (using `Y ≥ X / (2 * C_max)` for `X ≥ 2 * C_max`). ∎

**Corollary 1.10 (Four Headline AP Zero-One Contrapositive Reductions)**:
For **EVERY** `A : ℕ` and **EVERY** `B ≥ 1`:
1. **`collatzConjecture_of_ap_little_o_0852`**: If `∀ c > 0, ∀ X₀, ∃ X ≥ X₀, #{n ∈ [1, X] | ¬ ReachesOne (A + B * n)} < c * X^{213/250}`, then **`CollatzConjecture`**!
2. **`no_divergentOrbit_of_ap_little_o_0852`**: Same for `DivergentOrbit` → `∀ m > 0, ¬ DivergentOrbit m`!
3. **`no_nontrivialCycle_of_ap_little_o_0852`**: Same for `ReachesNontrivialCycle` → `∀ m > 0, ¬ ReachesNontrivialCycle m`!
4. **`no_oscillatingUnbounded_of_ap_little_o_0852`**: Same for `OscillatingUnboundedOrbit` → `∀ m > 0, ¬ OscillatingUnboundedOrbit m`!

*(Note: A 1-line `limsup` version can ALSO be deduced directly from `UniversalBasin.backwardTree_card_lower_bound_cycleFree_0852` without `piStarNoThree`, using `S_bad(Y) ≤ ∑_{a≥0} S_good(2Y/2^a)` and `∑ 2^{-0.852 a} < 4.05`, while Theorem 1.8 upgrades it to the strictly stronger pointwise `∀ X ≥ X₀` bound with ZERO `log X` loss!)*

---

## Part 2: `Collatz/BernsteinTwoAdic.lean`

### 2.1 Exact Bernstein (1994) Non-Archimedean Inverse Formula (Zero `tsum`, Zero `MeasureTheory`)

Define the unit inverse of `3` in `ℤ_[2]`, bit extraction, and Bernstein partial sums:
```lean
noncomputable def inv3Padic : ℤ_[2] := ((isUnit_three_padic.unit)⁻¹ : ℤ_[2]ˣ)

noncomputable def bit2 (y : ℤ_[2]) (j : ℕ) : ℕ := (y.appr (j + 1) / 2 ^ j) % 2

noncomputable def oddCount2 (y : ℤ_[2]) (L : ℕ) : ℕ := ∑ j ∈ Finset.range L, bit2 y j

noncomputable def bernsteinPartialSum (y : ℤ_[2]) (L : ℕ) : ℤ_[2] :=
  -(∑ j ∈ Finset.range L,
      if bit2 y j = 1 then (2 : ℤ_[2]) ^ j * inv3Padic ^ (oddCount2 y j + 1) else 0)
```
And for any `y : ℤ_[2]` with infinitely many `1`-bits enumerated by `d : ℕ → ℕ` (`StrictMono d`, `∀ j, bit2 y j = 1 ↔ ∃ k, d k = j`):
```lean
noncomputable def bernsteinSeqSum (d : ℕ → ℕ) (N : ℕ) : ℤ_[2] :=
  -(∑ k ∈ Finset.range N, (2 : ℤ_[2]) ^ (d k) * inv3Padic ^ (k + 1))
```

**Lemma 2.1 (`compStep2_iter_affine_padic` — Exact `ℤ_[2]` Affine Identity)**:
For every `x : ℤ_[2]` and `L : ℕ`, setting `y := Phi x`:
$$(2 : \mathbb{Z}_2)^L \cdot (\mathrm{compStep2}^{[L]}\; x) = 3^{\mathrm{oddCount2}\; y\; L} \cdot x + \sum_{j \in \mathrm{range}\; L} \text{if } \mathrm{bit2}\; y\; j = 1 \text{ then } 3^{\mathrm{oddCount2}\; y\; L - \mathrm{oddCount2}\; y\; j - 1} \cdot 2^j \text{ else } 0.$$
*Proof*: Clean 10-line induction on `L` using `TwoAdic.two_mul_compStep2_even` / `two_mul_compStep2_odd` and the identity `bit2 (Phi x) j = collatzBit2 x j` (proved in 5 lines from `toZModPow_Phi` + `phiNat_eq_packBits` + `packBits_unpack`).

**Theorem 2.2 (`bernstein_psi_mod_two_pow` — Exact Mod-`2^L` Truncation for ALL `y : ℤ_[2]`)**:
For **EVERY** `y : ℤ_[2]` and **EVERY** `L : ℕ`:
1. `(2 : ℤ_[2]) ^ L ∣ (Psi y - bernsteinPartialSum y L)`,
2. `‖Psi y - bernsteinPartialSum y L‖ ≤ (2 : ℝ) ^ (-L : ℤ)`,
3. **Universal Convergence (`tendsto_bernsteinPartialSum`)**:
   `Filter.Tendsto (bernsteinPartialSum y) Filter.atTop (nhds (Psi y))`.
*Proof*: Apply Lemma 2.1 at `x := Psi y` (so `Phi x = y`), multiply by `inv3Padic ^ (oddCount2 y L)`:
`x - bernsteinPartialSum y L = (2 : ℤ_[2])^L * (inv3Padic ^ (oddCount2 y L) * compStep2^[L] x)`!
Divisibility by `2^L` is immediate, norm `≤ 2^{-L}` follows from `PadicInt.norm_le_pow_iff_mem_span_pow`, and `Tendsto` follows from `2^{-L} → 0`! ∎

**Theorem 2.3 (`bernstein_psi_finite_exact` & `bernstein_psi_infinite_tendsto`)**:
1. **Finite `1`-bits (`y = ∑_{k < m} 2^{d_k} ∈ ℕ`)**: If `d : Fin m → ℕ` is `StrictMono` and `y = ∑ k : Fin m, (2 : ℤ_[2]) ^ (d k)`, then exact equality holds in `ℤ_[2]`:
   $$\Psi(y) = -\sum_{k : \mathrm{Fin}\; m} (2 : \mathbb{Z}_2)^{d(k)} \cdot \mathrm{inv3Padic}^{k + 1}.$$
   *(Proof: for all `L > max d`, `bernsteinPartialSum y L` is constant and equal to the RHS, so `2^L ∣ (Psi y - RHS)` for all `L`; conclude by `PadicInt.ext_of_toZModPow`!)*
2. **Infinite `1`-bits (`d : ℕ → ℕ`, `StrictMono d`, `∀ j, bit2 y j = 1 ↔ ∃ k, d k = j`)**:
   - For every `N ≥ 1`, `bernsteinSeqSum d N = bernsteinPartialSum y (d (N - 1) + 1)` and `‖Psi y - bernsteinSeqSum d N‖ ≤ 2^{-(d (N - 1) + 1)} ≤ 2^{-N}`.
   - Hence `Filter.Tendsto (bernsteinSeqSum d) Filter.atTop (nhds (Psi y))`!

---

### 2.2 Exact Rational `ℤ_{(2)}`-Cycle Bijection & Lagarias–Bernstein Periodicity Equivalences

Work directly on Mathlib's `ℚ` with odd denominator (zero Localization boilerplate!):
```lean
def IsTwoLocal (q : ℚ) : Prop := q.den % 2 = 1

noncomputable def ratToPadicInt (q : ℚ) : ℤ_[2] :=
  if h : q.den % 2 = 1 then
    (q.num : ℤ_[2]) * (((isUnit_odd_nat_padic h).unit)⁻¹ : ℤ_[2]ˣ)
  else 0

def compStepQ (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (3 * q + 1) / 2

def shiftQ (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (q - 1) / 2
```

**Lemma 2.4 (`ratToPadicInt` Algebra & Dynamical Compatibility)**:
1. `ratToPadicInt_injective`: `IsTwoLocal q₁ → IsTwoLocal q₂ → ratToPadicInt q₁ = ratToPadicInt q₂ → q₁ = q₂`.
2. `isTwoLocal_compStepQ` & `isTwoLocal_shiftQ`: Both `compStepQ` and `shiftQ` preserve `IsTwoLocal`.
3. `ratToPadicInt_compStepQ` & `ratToPadicInt_shiftQ`: On `IsTwoLocal q`, `ratToPadicInt (compStepQ q) = compStep2 (ratToPadicInt q)` and `ratToPadicInt (shiftQ q) = shift2 (ratToPadicInt q)` (and for `n : ℕ`, `compStepQ (n : ℚ) = (compStep n : ℚ)`).
4. `isTwoLocal_rat_from_int_odd`: For any `a : ℤ`, `b : ℤ` with `b % 2 ≠ 0` (`b` odd, so `b ≠ 0`), `IsTwoLocal ((a : ℚ) / b)` and `(b : ℤ_[2]) * ratToPadicInt ((a : ℚ) / b) = (a : ℤ_[2])`.

**Theorem 2.5 (`shift2_eventuallyPeriodic_iff_isTwoLocal` — Unconditional `2`-Adic Rationality Criterion)**:
For every `y : ℤ_[2]`:
$$(\exists m\; L : \mathbb{N},\; 0 < L \wedge (\mathrm{shift2}^{[m + L]})\; y = (\mathrm{shift2}^{[m]})\; y) \iff \exists q : \mathbb{Q},\; \mathrm{IsTwoLocal}\; q \wedge \mathrm{ratToPadicInt}\; q = y.$$
*Proof*:
- `(→)`: If `(shift2^[L]) y' = y'` (`y' = shift2^[m] y`), then `2^L * y' = y' - N_w` where `N_w = ∑_{j < L} bit2 y' j * 2^j`, so `(2^L - 1) * y' = -N_w`, giving `y' = ratToPadicInt (-N_w / (2^L - 1))` (denominator `2^L - 1` odd!). Then `y = N_pre + 2^m * y'` is a `2`-local rational!
- `(←)`: For `q = a / d` (`d = q.den` odd), check `|(shiftQ^[k] q).num| ≤ max |a| d` and `(shiftQ^[k] q).den ∣ d` by induction on `k` (`|a/2| ≤ |a|` and `|(a - d)/2| ≤ max |a| d`). Since there are finitely many rationals with denominator dividing `d` and numerator in `[-max |a| d, max |a| d]`, pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`) gives `m, L > 0` with `(shiftQ^[m + L]) q = (shiftQ^[m]) q`! ∎

**Theorem 2.6 (`rational_cycle_bijection` — Exact Bijection Between Periodic Binary Words & `ℤ_{(2)}`-Cycles)**:
For every `L ≥ 1` and every binary word `w : Fin L → Bool` (with `k := #{j | w j = true}`, `N_w := packBits L w`, and `c_w := wordConstOfVec w`):
1. The purely periodic `2`-adic integer `y_w := ratToPadicInt (-(N_w : ℚ) / (2^L - 1))` satisfies `(shift2^[L]) y_w = y_w` and `∀ j : Fin L, bit2 y_w j.1 = if w j then 1 else 0`.
2. Its Bernstein inverse `x_w := Psi y_w` is the exact `2`-local rational
   $$q_w := \frac{(c_w : \mathbb{Q})}{(2 : \mathbb{Q})^L - (3 : \mathbb{Q})^k}, \qquad \mathrm{IsTwoLocal}\; q_w, \qquad \mathrm{Psi}\; y_w = \mathrm{ratToPadicInt}\; q_w,$$
   which satisfies `(compStepQ^[L]) q_w = q_w`!
3. **Uniqueness / Bijectivity**: Conversely, EVERY `q : ℚ` with `IsTwoLocal q` and `(compStepQ^[L]) q = q` (`L ≥ 1`) equals `q_w` for the unique word `w j := decide ((compStepQ^[j.1] q).num % 2 ≠ 0)`, and `Phi (ratToPadicInt q) = y_w`!

**Theorem 2.7 (`Psi_maps_twoLocal_to_twoLocal` & Lagarias–Bernstein Equivalences)**:
1. **Unconditional Inclusion**: For every `y : ℤ_[2]`, if `y` is eventually periodic under `shift2` (equivalently `∃ q, IsTwoLocal q ∧ ratToPadicInt q = y`), then `∃ q' : ℚ, IsTwoLocal q' ∧ Psi y = ratToPadicInt q'` AND `q'` is eventually periodic under `compStepQ`!
   *(Proof: reduce via `2^m * x' = 3^{s_m} * x + c_pre`, so `q' = (2^m * q_w - c_pre) / 3^{s_m}` has odd denominator dividing `3^{s_m} * |2^L - 3^k|`!)*
2. **Lagarias–Bernstein Rational Periodicity Equivalence**:
   `(∀ q : ℚ, IsTwoLocal q → ∃ q' : ℚ, IsTwoLocal q' ∧ Phi (ratToPadicInt q) = ratToPadicInt q') ↔ (∀ q : ℚ, IsTwoLocal q → ∃ m L, 0 < L ∧ (compStepQ^[m + L]) q = (compStepQ^[m]) q)`.
3. **Bounded-Orbit Equivalence on `ℕ_{>0}`**:
   `(∀ n : ℕ, 0 < n → ∃ q : ℚ, IsTwoLocal q ∧ Phi (n : ℤ_[2]) = ratToPadicInt q) ↔ (∀ n : ℕ, 0 < n → IsBoundedOrbit n)`.
4. **No-Nontrivial-Cycles Rational Word Equivalence**:
   `(∀ n : ℕ, 0 < n → ¬ ReachesNontrivialCycle n) ↔ (∀ L ≥ 1, ∀ w : Fin L → Bool, ∀ n : ℕ, 0 < n → q_w = (n : ℚ) → n = 1 ∨ n = 2)`.

---

### 2.3 Exact Quantitative `2`-Adic Nowhere-Differentiability of `Phi` and `Psi` on `ℤ_[2]`

**Lemma 2.8 (`compStep2_iter_add_two_pow` & `Phi_add_two_pow_mul`)**:
For every `x : ℤ_[2]`, `n : ℕ`, and `m : ℤ_[2]`:
1. `(compStep2^[n]) (x + (2 : ℤ_[2]) ^ n * m) = (compStep2^[n]) x + 3 ^ (oddCount2 (Phi x) n) * m`.
2. `Phi (x + (2 : ℤ_[2]) ^ n * m) - Phi x = (2 : ℤ_[2]) ^ n * (Phi ((compStep2^[n]) x + 3 ^ (oddCount2 (Phi x) n) * m) - Phi ((compStep2^[n]) x))`.
*Proof*: Induction on `n` for (1) (identical to `Core.compIter_add_pow_two`), then `Phi_compStep2_iter n` + `Phi_dvd_iff n` for (2). ∎

**Lemma 2.9 (`Phi_mod_4_eq_id` & `Phi_mod_8_formula`)**:
1. For every `u : ℤ_[2]`, `(4 : ℤ_[2]) ∣ (Phi u - u)` (since `phiNat r 2 = r` for `r ∈ {0, 1, 2, 3}`!).
2. For every `u : ℤ_[2]`, `Phi u ≡ u + (if u.appr 2 = 1 then 4 else 0) [MOD 8]` (since `phiNat r 3` for `r = 0..7` is `[0, 5, 2, 3, 4, 1, 6, 7]`, literally the transposition `(1 5)`!).

**Lemma 2.10 (Exact Scale-`n` Difference-Quotient Jumps)**:
For every `x : ℤ_[2]` and every `n : ℕ`, let `u := (compStep2^[n]) x` and `s := oddCount2 (Phi x) n`:
1. **Universal `mod 4` identity**:
   `(4 : ℤ_[2]) ∣ (Phi (u + 3^s) - Phi u - 3^s)` (so `Q_n^{(1)}(x) ≡ (-1)^s (mod 4)`!).
2. **If `u` is ODD (`¬ (2 : ℤ_[2]) ∣ u`)**:
   Since `oddCount2 (Phi x) (n + 1) = s + 1`, `3^{s+1} - 3^s = 2 * 3^s` has norm `1/2`, so
   $$\left\|2 \cdot (\Phi(x + 2^n) - \Phi(x)) - (\Phi(x + 2^{n+1}) - \Phi(x))\right\| = 2^{-(n + 1)}.$$
3. **If `u` is EVEN (`(2 : ℤ_[2]) ∣ u`)**:
   Since `3^s` is odd and `u` is even, `{u + 3^s, u + 3 * 3^s} mod 4 = {1, 3}`, so EXACTLY ONE has `.appr 2 = 1`. By Lemma 2.9(2):
   `Phi(u + 3 * 3^s) - 3 * Phi(u + 3^s) + 2 * Phi u ≡ 4 (mod 8)`, hence:
   $$\left\|(\Phi(x + 3 \cdot 2^n) - \Phi(x)) - 3 \cdot (\Phi(x + 2^n) - \Phi(x))\right\| = 2^{-(n + 2)}.$$

**Theorem 2.11 (`Phi_nowhere_differentiable_quant` & `Psi_nowhere_differentiable_quant`)**:
1. **Quantitative Nowhere-Differentiability of `Phi`**: For **EVERY** `x : ℤ_[2]`, **EVERY** `L : ℤ_[2]` (and likewise `L : ℚ_[2]`!), and **EVERY** `n : ℕ`, there exists `h : ℤ_[2]` with `h ≠ 0`, `‖h‖ ≤ (2 : ℝ) ^ (-n : ℤ)`, and:
   $$\frac{1}{4} \cdot \|h\| \le \|\Phi(x + h) - \Phi(x) - L \cdot h\|.$$
   *Proof* (6 lines from Lemma 2.10 + ultrametric `norm_sub_le` / `IsUltrametricDist.norm_add_le_max`):
   - If `u = (compStep2^[n]) x` is even, set `E₁ := Phi(x + 2^n) - Phi x - L * 2^n` and `E₃ := Phi(x + 3·2^n) - Phi x - L * (3·2^n)`. Then `E₃ - 3 * E₁ = (Phi(x + 3·2^n) - Phi x) - 3 * (Phi(x + 2^n) - Phi x)` has norm `2^{-(n+2)} = (1/4) ‖2^n‖ = (1/4) ‖3·2^n‖`. By ultrametric `max ‖E₃‖ ‖3 * E₁‖ ≥ ‖E₃ - 3 * E₁‖` and `‖3‖ = 1`, either `h = 2^n` or `h = 3 * 2^n` satisfies `‖E_i‖ ≥ (1/4) ‖h_i‖`!
   - If `u` is odd, set `E₁ := Phi(x + 2^n) - Phi x - L * 2^n` and `E₂ := Phi(x + 2^{n+1}) - Phi x - L * 2^{n+1}`. Then `2 * E₁ - E₂` has norm `2^{-(n+1)}`, so either `‖2 * E₁‖ ≥ 2^{-(n+1)}` (`⇒ ‖E₁‖ ≥ 2^{-n} = ‖2^n‖`) or `‖E₂‖ ≥ 2^{-(n+1)} = ‖2^{n+1}‖`! ∎
2. **Quantitative Nowhere-Differentiability of `Psi`**: For **EVERY** `y : ℤ_[2]`, **EVERY** `M : ℤ_[2]`, and **EVERY** `n : ℕ`, there exists `k : ℤ_[2]` with `k ≠ 0`, `‖k‖ ≤ (2 : ℝ) ^ (-n : ℤ)`, and:
   $$\frac{1}{4} \cdot \|k\| \le \|\Psi(y + k) - \Psi(y) - M \cdot k\|.$$
   *Proof* (8 lines from (1) + `isometry_Phi`!):
   - If `‖M‖ < 1` (i.e., `2 ∣ M`): pick `k = 2^n`! Since `‖Psi(y + k) - Psi y‖ = ‖k‖` (`isometry_Phi`) and `‖M * k‖ ≤ (1/2) ‖k‖`, ultrametric equality gives `‖Psi(y + k) - Psi y - M * k‖ = ‖k‖ ≥ (1/4) ‖k‖`!
   - If `‖M‖ = 1` (`IsUnit M`, let `L := M⁻¹`, `‖L‖ = 1`): apply (1) at `x := Psi y` and `L := M⁻¹` to get `h ≠ 0`, `‖h‖ ≤ 2^{-n}`, with `‖Phi(x + h) - y - M⁻¹ * h‖ ≥ (1/4) ‖h‖`. Set `k := Phi(x + h) - y` (so `‖k‖ = ‖h‖ ≤ 2^{-n}`, `k ≠ 0`, `Psi(y + k) - Psi y = h`!). Multiply by `M` (`‖M‖ = 1`):
     `‖h - M * k‖ = ‖M * (M⁻¹ * h - k)‖ = ‖M‖ * ‖k - M⁻¹ * h‖ ≥ (1/4) ‖h‖ = (1/4) ‖k‖`! ∎
   *(Note: Also yields standard `¬ DifferentiableAt ℤ_[2]` / `¬ ∃ L, Tendsto ... (nhds L)` corollaries in 3 lines!)*

---

### 2.4 Complete Local Permutation Structure of `PhiPerm n : Equiv.Perm (ZMod (2 ^ n))`

Define the finite permutation `PhiPerm (n : ℕ) : Equiv.Perm (ZMod (2 ^ n))` directly from `Phi` and `Psi` via `PadicInt.toZModPow n`:
```lean
noncomputable def phiModFn (n : ℕ) (r : ZMod (2 ^ n)) : ZMod (2 ^ n) :=
  (phiNat (r.val : ℤ_[2]) n : ZMod (2 ^ n))

noncomputable def PhiPerm (n : ℕ) : Equiv.Perm (ZMod (2 ^ n)) := ...
```
(Well-defined inverse via `Psi`: `PhiPerm n (PadicInt.toZModPow n x) = PadicInt.toZModPow n (Phi x)`!)

**Theorem 2.12 (Exact Equivariant Lift Law & Sylow-`2` Power-of-`2` Order)**:
1. **Reduction Equivariance**: `ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _ (PhiPerm (n + 1) r) = PhiPerm n (ZMod.castHom _ _ r)`.
2. **Exact Translation Lift Law**: For every `n : ℕ` and every `r : ZMod (2 ^ (n + 1))`:
   $$\mathrm{PhiPerm}\; (n + 1)\; (r + (2 ^ n : \mathrm{ZMod}\; (2 ^ (n + 1)))) = \mathrm{PhiPerm}\; (n + 1)\; r + (2 ^ n : \mathrm{ZMod}\; (2 ^ (n + 1))).$$
   *(1-line consequence of Lemma 2.8(2) + `3^s` odd!)*
3. **Explicit Base Cases**: `PhiPerm 0 = 1`, `PhiPerm 1 = 1`, `PhiPerm 2 = 1`, `PhiPerm 3 = Equiv.swap 1 5`, `PhiPerm 4 ^ 2 = 1`.
4. **Power-of-`2` Order Theorem (`PhiPerm_pow_two_eq_one` & `orderOf_PhiPerm_eq_two_pow`)**:
   - For every `n ≥ 2`, `(PhiPerm n) ^ (2 ^ (n - 2)) = 1` (and for `n ≥ 4`, `(PhiPerm n) ^ (2 ^ (n - 3)) = 1`).
   - Consequently, for EVERY `n : ℕ`, `∃ e : ℕ, orderOf (PhiPerm n) = 2 ^ e`!
   *(3-line induction on `n`: if `PhiPerm n ^ M = 1`, then for every `r : ZMod (2^(n+1))`, `(PhiPerm (n+1) ^ M) r ∈ {r, r + 2^n}`; applying `PhiPerm (n+1) ^ M` a second time using the Translation Lift Law gives `(PhiPerm (n+1) ^ (2 * M)) r = r`!)*

**Theorem 2.13 (`sign_PhiPerm_eq_neg_one` — Bernstein–Lagarias (1996) Odd Permutation Theorem)**:
- `Equiv.Perm.sign (PhiPerm 1) = 1`, `Equiv.Perm.sign (PhiPerm 2) = 1`,
- **For EVERY `n ≥ 3`**:
  $$\mathbf{\operatorname{Equiv.Perm.sign}\; (\mathrm{PhiPerm}\; n) = -1}!!$$
*Complete 5-Line Proof Blueprint*:
1. **Wreath-Product Sign Factorization**: Identify `ZMod (2^(k+1)) ≃ ZMod (2^k) × Bool` via `r ↦ (r % 2^k, decide (2^k ≤ r.val))`. Under this equivalence `e`, the Translation Lift Law states `e (PhiPerm (k+1) (e⁻¹ (u, b))) = (PhiPerm k u, xor b (f_k u))` where `f_k u := decide (compIter k u.val % 2 = 1)`.
   Factor `e ∘ PhiPerm (k+1) ∘ e⁻¹ = α * β` where:
   - `α := Equiv.prodCongr (PhiPerm k) (Equiv.refl Bool)`: `sign α = (sign (PhiPerm k)) ^ 2 = 1` (two identical copies of `PhiPerm k`!).
   - `β (u, b) := (u, xor b (f_k u))`: product of disjoint transpositions `Equiv.swap (u, false) (u, true)` over `S_k := {u : ZMod (2^k) | f_k u = true}`, so `sign β = (-1) ^ S_k.card`!
   - By `Equiv.Perm.sign_conj` (`sign (e⁻¹ * σ * e) = sign σ`), **`Equiv.Perm.sign (PhiPerm (k + 1)) = (-1) ^ S(k + 1)`** where `S(k + 1) := ∑ r ∈ Finset.range (2^k), (compIter k r % 2)`!
2. **Exact Odd-Parity Sum Identity (`k ≥ 2`)**: Let `M := 2^(k - 1)` (even since `k ≥ 2`).
   Split `Finset.range (2 * M)` into even `2 * j` (`compIter k (2*j) = compIter (k-1) j`) and odd `2 * j + 1` (`compIter k (2*j + 1) = compIter (k-1) (3*j + 2)`):
   - Write `3 * j + 2 = (3 * j + 2) % M + M * ((3 * j + 2) / M)`.
   - By `Core.compIter_add_pow_two (k - 1)` and `3^s % 2 = 1`:
     `compIter (k - 1) (3 * j + 2) ≡ compIter (k - 1) ((3 * j + 2) % M) + (3 * j + 2) / M [MOD 2]`.
   - Since `Nat.Coprime 3 M`, `j ↦ (3 * j + 2) % M` is a bijection on `Finset.range M`!
   - Summing over `j ∈ Finset.range M`: the two copies of `∑_{r < M} compIter (k - 1) r` cancel modulo `2`, yielding:
     $$S(k + 1) \equiv \sum_{j \in \mathrm{range}\; M} \frac{3 j + 2}{M} \pmod 2.$$
3. **Exact Quotient Sum**: Multiply by `M`:
   $$M \cdot \sum_{j < M} \frac{3 j + 2}{M} = \sum_{j < M} (3 j + 2) - \sum_{j < M} ((3 j + 2) \bmod M) = \sum_{j < M} (3 j + 2) - \sum_{r < M} r = 2 \sum_{j < M} j + 2 M = M (M + 1).$$
   Cancel `M > 0`: `∑_{j < M} (3 j + 2) / M = M + 1 = 2^(k - 1) + 1`, which is **ODD** for every `k ≥ 2`!
4. Therefore `S(k + 1) % 2 = 1` and `Equiv.Perm.sign (PhiPerm (k + 1)) = (-1)^(S(k + 1)) = -1` for every `k ≥ 2` (`n = k + 1 ≥ 3`)! ∎

**Theorem 2.14 (Fixed Points, `2`-Cycles, & Finite-Order Barrier of `Phi` / `PhiPerm n`)**:
1. **`Phi_two_mul`**: `∀ x : ℤ_[2], Phi (2 * x) = 2 * Phi x` (exact `2`-homogeneity!).
2. **Explicit Infinite Fixed-Point Family on `ℤ_[2]`**:
   - `Phi 0 = 0`, `Phi (-1) = -1`, `Phi inv3Padic = inv3Padic` (`Phi (1/3) = 1/3`),
   - For all `k : ℕ`: `Phi (-(2 : ℤ_[2]) ^ k) = -(2 : ℤ_[2]) ^ k` AND `Phi ((2 : ℤ_[2]) ^ k * inv3Padic) = (2 : ℤ_[2]) ^ k * inv3Padic` (all pairwise distinct in `ℤ_[2]`!).
3. **Explicit Infinite `2`-Cycle Family on `ℤ_[2]`**:
   - `Phi 1 = -inv3Padic` and `Phi (-inv3Padic) = 1`,
   - For all `k : ℕ`: `Phi ((2 : ℤ_[2]) ^ k) = -(2 : ℤ_[2]) ^ k * inv3Padic` and `Phi (-(2 : ℤ_[2]) ^ k * inv3Padic) = (2 : ℤ_[2]) ^ k`.
4. **Fixed-Point Parity & Linear Growth on `ZMod (2^n)`**:
   - For every `n ≥ 1`, `Even (Fintype.card {r : ZMod (2 ^ n) // PhiPerm n r = r})` (because by the Translation Lift Law, `r` is fixed iff `r + 2^{n-1}` is fixed!).
   - For every `n ≥ 2`, `2 * n - 1 ≤ Fintype.card {r : ZMod (2 ^ n) // PhiPerm n r = r}` (counting `0`, `-2^k` for `0 ≤ k < n`, and `2^k / 3` for `0 ≤ k < n - 2`, all distinct mod `2^n`!).
5. **Finite-Order Barrier (`bounded_orbits_of_Phi_finite_order`)**:
   - If `∃ M ≥ 1, (Phi^[M]) = id`, then `Phi = Psi^[M - 1]`, hence `Phi (ℤ_{(2)} ∩ ℚ) = ℤ_{(2)} ∩ ℚ`, hence **`∀ n > 0, IsBoundedOrbit n`** (no divergent Collatz orbits!).
   - *Epistemic Note*: Determining whether `order(Phi) = ∞` (and the Bernstein–Lagarias 1996 conjecture `order(PhiPerm n) = 2^{n - 4}` for `n ≥ 6`, verified up to `n = 14` in `experiments/monks_twoadic_verify.py`) remains open; we prove `orderOf (PhiPerm n) ∣ 2^(n - 2)` and `2 ∣ orderOf (PhiPerm n)` for all `n ≥ 3` (plus concrete `orderOf (PhiPerm 5) = 4`, `orderOf (PhiPerm 7) = 8` if desired) cleanly and unconditionally.

---

## Implementation Plan & Risk Assessment

- **Estimated size & build time**:
  - `Collatz/MonksSufficiency.lean`: ~950–1,150 LOC (`< 15s` compile time; zero `Nat.pow` large-exponent `norm_num`, pure symbolic `Nat` inductions & `cert12_checkSubW` reuse).
  - `Collatz/BernsteinTwoAdic.lean`: ~900–1,100 LOC (`< 15s` compile time; pure `PadicInt`/`ZMod`/`Equiv.Perm` algebra).
- **Zero-risk Lean 4 safeguards**:
  1. Avoid `tsum` and `MeasureTheory` completely: formulate Bernstein's series via `Filter.Tendsto` of `Finset.range` partial sums in `ℤ_[2]`.
  2. Keep `IsTwoLocal q := q.den % 2 = 1` directly on `ℚ` (avoiding `Localization.AtPrime` typeclass diamonds).
  3. Prove `Equiv.Perm.sign (PhiPerm n) = -1` via the 3-line `α * β` wreath-product factorization on `ZMod (2^k) × Bool` (avoiding cycle-decomposition boilerplate).
  4. Verify zero declaration collisions under joint import with `Collatz`, `Collatz.Verify`, `Collatz.TwoAdic`, `Collatz.UniversalBasin`, and strictly `{propext, Classical.choice, Quot.sound}` via `Lean.collectAxioms`.
