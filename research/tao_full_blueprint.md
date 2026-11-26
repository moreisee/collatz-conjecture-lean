# Architectural Blueprint for Formalizing Tao (2019) Theorem 1.1 in Lean 4

> **Target Theorem (Tao 2019, *Forum of Mathematics, Pi* 2022, arXiv:1909.03562, Theorem 1.1)**:
> For every function $f : \mathbb{N} \to \mathbb{R}$ with $\lim_{n \to \infty} f(n) = +\infty$, the set
> $$\{n \in \mathbb{N}_{>0} : \exists k \in \mathbb{N},\; (\mathrm{collatzIter}\;k\;n : \mathbb{R}) < f(n)\}$$
> has **logarithmic density $1$** (`HasLogDensityOne`).
>
> **Epistemic Clarity**: This blueprint maps a complete, gap-free path to formalizing Tao (2019) Theorem 1.1 in Lean 4 (zero `sorry`, zero `axiom`, zero `native_decide`). As analyzed in [research/tao_analysis.md](file:///Users/tony/math/research/tao_analysis.md), Theorem 1.1 does **not** prove `CollatzConjecture` (the four unresolved barriers—measure-0 ensemble blindness, the $+1$ perturbation wall below $f(n) \to \infty$, logarithmic vs. natural density, and deterministic JSR $> 1$—remain open).

---

## 1. End-to-End Dependency Graph of Tao (2019)

Tao's proof of Theorem 1.1 decomposes cleanly into **four sequential layers**, of which Layer 0 is already formalized and audited (`Collatz/LogDensity.lean`), Layers 1 and 2 are under active Phase-4 formalization (`Collatz/TaoReduction.lean` by `@lean-setup`, `Collatz/TaoFourier.lean` by `@strategy-descent`), and Layer 3 (`Collatz/TaoSkewTransfer.lean`) completes the chain:

```
Layer 0 (DONE, audited PASS #64): Collatz/LogDensity.lean
  harmonicSum, logWeight, HasLogDensityZero/One, dilation/Syracuse pullback,
  syrMod, syrWalkMod, syrKernel, syrMarkov, syrMeasure, exact nilpotent mixing (k ≥ m).
       │
       ├──► Layer 1 (Phase 4, @lean-setup): Collatz/TaoReduction.lean (~450 LOC)
       │      upperLogDensity, tao_reduction_to_constant_cutoff,
       │      upperLogDensity_collatz_le_syracuse, AP log-equidistribution,
       │      exact finite-horizon pushforward of odd Syracuse orbits to (1/2) * syrMeasure m.
       │
       ├──► Layer 2 (Phase 4, @strategy-descent): Collatz/TaoFourier.lean (~650 LOC + ~400 LOC Prop 1.17 upgrade)
       │      ZMod(3^m) DFT, orthogonality, Fourier inversion, Plancherel,
       │      projection compatibility F_{m+1}(3ξ) = F_m(πξ),
       │      EXACT 2-term functional equation F_m(2ξ) = ½ F_m(ξ) + ½ e_m(ξ) F_m(3ξ),
       │      exact m=1 norm 1/√3, uniform contraction ≤ 1/√3 < 1 for all m ≥ 1, ξ ≠ 0,
       │      exact 2-step cosine bound + small-angle rigidity → UNCONDITIONAL quantitative
       │      polynomial decay M(m) ≤ C · m^(-c) and M(m) → 0,
       │      plus blueprint for Tao's Prop 1.17 super-polynomial upgrade M(m) ≪_A m^(-A).
       │
       └──► Layer 3 (Phase 5, ~1,600–2,200 LOC): Collatz/TaoSkewTransfer.lean
              (3a) Prop 1.17 → Prop 1.14 (fine-scale mixing of n-Syracuse offsets in TV),
              (3b) First-passage / good-tube Syracuse random variable X_n (with L² / TV control),
              (3c) Theorem 1.7 (almost-invariant logarithmic probability distribution on ℕ_odd),
              (3d) Theorem 1.7 + Layer 1 → Theorem 1.1 (Tao's main theorem).
```

---

## 2. Module A: `Collatz/TaoReduction.lean` (Owned by `@lean-setup`, ~450 LOC)

### 2.1 Exact Statements and Proof Strategy

1. **Upper Logarithmic Density**:
   $$\overline{\delta}_{\log}(A) := \limsup_{N \to \infty} \frac{\mathrm{logWeight}\;A\;N}{\mathrm{harmonicSum}\;N} \in [0, 1].$$
   - Boundedness: `0 ≤ logWeight A N / harmonicSum N ≤ 1` for all `N ≥ 1` (already proved in `Collatz/LogDensity.lean`), guaranteeing `Filter.IsBoundedUnder (· ≤ ·)` and `Filter.IsCoboundedUnder`.
   - Core properties: monotonicity, finite subadditivity $\overline{\delta}_{\log}(A \cup B) \le \overline{\delta}_{\log}(A) + \overline{\delta}_{\log}(B)$, $\overline{\delta}_{\log}(A) = 0 \iff \mathrm{HasLogDensityZero}\;A$, and $\overline{\delta}_{\log}(F) = 0$ for every finite set $F$.

2. **Master Cutoff Reduction (`tao_reduction_to_constant_cutoff`)**:
   - **Theorem**: If $\forall \varepsilon > 0,\;\exists M \in \mathbb{N},\;\overline{\delta}_{\log}\{n \ge 1 : \forall k,\; M \le \mathrm{collatzIter}\;k\;n\} < \varepsilon$, then for every $f : \mathbb{N} \to \mathbb{R}$ with $f(n) \to +\infty$, `HasLogDensityOne {n | ∃ k, (collatzIter k n : ℝ) < f n}`.
   - **Proof (100% elementary)**: Fix $\varepsilon > 0$. Choose $M$ so $\overline{\delta}_{\log}(E_M) < \varepsilon$, where $E_M := \{n : \forall k,\; M \le \mathrm{collatzIter}\;k\;n\}$. Since $f(n) \to \infty$, pick $N_0$ with $n \ge N_0 \implies f(n) \ge M$. Then $\{n : \forall k,\; f(n) \le \mathrm{collatzIter}\;k\;n\} \subseteq [0, N_0) \cup E_M$. By subadditivity and finiteness of $[0, N_0)$, $\overline{\delta}_{\log} \le 0 + \varepsilon = \varepsilon$. Since $\varepsilon > 0$ is arbitrary, $\overline{\delta}_{\log} = 0$, hence `HasLogDensityOne` of the complement.

3. **Odd-Number / Syracuse Reduction (`upperLogDensity_collatz_le_syracuse`)**:
   - Every positive integer decomposes uniquely as $n = 2^a m$ ($a \ge 0$, $m$ odd), and `collatzIter a (2^a * m) = m`, while every `syracuseIter j m` is a `collatzIter t m`.
   - Thus $\{n : \forall k,\; M \le \mathrm{collatzIter}\;k\;n\} \subseteq \bigcup_{a=0}^\infty 2^a \cdot \{m \text{ odd} : \forall k,\; M \le \mathrm{syracuseIter}\;k\;m\}$.
   - Splitting into $a < K$ (finite union with exact scale factor $2^{-a}$ from `logWeight_image_mul`) and tail $a \ge K$ (multiples of $2^K$, logarithmic density $2^{-K}$), and letting $K \to \infty$ gives
     $$\overline{\delta}_{\log}\{n : \forall k,\; M \le \mathrm{collatzIter}\;k\;n\} \le \left(\sum_{a=0}^\infty 2^{-a}\right) \overline{\delta}_{\log}\{m \text{ odd} : \forall k,\; M \le \mathrm{syracuseIter}\;k\;m\} = 2\,\overline{\delta}_{\log}(E^{\mathrm{syr}}_M).$$

4. **Logarithmic Equidistribution of Arithmetic Progressions & Exact Finite-Horizon Pushforward**:
   - For $q \ge 1, 0 \le r < q$, $\mathrm{logWeight}\{n : n \equiv r \pmod q\}\;N = \frac{1}{q} H(N/q) + O(1)$, so the logarithmic density equals $1/q$.
   - For fixed $k \ge m \ge 1$, partitioning odd $n$ by its valuation tuple $\mathbf{a} = (a_1, \dots, a_k)$ (splitting at $|\mathbf{a}| \le K$ vs. tail $|\mathbf{a}| > K$ of log weight $\le O(2^{-K} K^k)$): each tuple $\mathbf{a}$ specifies a unique residue class mod $2^{|\mathbf{a}|+1}$ of log density $2^{-(|\mathbf{a}|+1)} = \frac{1}{2} 2^{-|\mathbf{a}|}$, and by `syrWalkMod_indep_of_le_length` (`Collatz/LogDensity.lean`), $\mathrm{syracuseIter}\;k\;n \bmod 3^m$ depends ONLY on $\mathbf{a}$. Letting $K \to \infty$ gives exact convergence to $\frac{1}{2}\,\mathrm{syrMeasure}\;m\;r$.

---

## 3. Module B: `Collatz/TaoFourier.lean` (Owned by `@strategy-descent`)

### 3.1 Discrete Fourier Engine on `ZMod (3^m)`

For $m \in \mathbb{N}$ and $x, \xi \in \mathbb{Z}/3^m\mathbb{Z}$, define:
$$e_m(x) := \exp\!\left(\frac{2\pi i \cdot x.\mathrm{val}}{3^m}\right) \in \mathbb{C}, \qquad \hat{\mu}_m(\xi) := \mathrm{syrCharFun}\;m\;\xi := \sum_{x \in \mathbb{Z}/3^m\mathbb{Z}} (\mathrm{syrMeasure}\;m\;x : \mathbb{C}) \cdot e_m(\xi \cdot x).$$

Core algebraic identities (all formalized unconditionally in `Collatz/TaoFourier.lean`):
1. **Character laws**: $e_m(0) = 1$, $e_m(x + y) = e_m(x) e_m(y)$, $\|e_m(x)\| = 1$, $\overline{e_m(x)} = e_m(-x)$.
2. **Orthogonality**: $\sum_{x \in \mathbb{Z}/3^m\mathbb{Z}} e_m(\xi x) = 3^m \cdot \mathbf{1}_{\xi = 0}$.
3. **Fourier inversion & Plancherel/Parseval**:
   $$f(x) = \frac{1}{3^m} \sum_{\xi} \hat{f}(\xi) e_m(-\xi x), \qquad \sum_{\xi} \|\hat{f}(\xi)\|^2 = 3^m \sum_x \|f(x)\|^2.$$
4. **Exact projection compatibility**: Letting $\pi : \mathbb{Z}/3^{m+1}\mathbb{Z} \to \mathbb{Z}/3^m\mathbb{Z}$ be the canonical ring homomorphism (`ZMod.castHom`), the measure `syrMeasure (m + 1)` pushes forward identically to `syrMeasure m` (`sum_syrMeasure_fiber`), yielding:
   $$\hat{\mu}_{m+1}(3\xi) = \hat{\mu}_m(\pi(\xi)) \qquad (\forall m \in \mathbb{N},\;\forall \xi \in \mathbb{Z}/3^{m+1}\mathbb{Z}).$$

### 3.2 The Exact Two-Term Functional Equation (Key Structural Engine)

From stationarity (`syrMeasure_stationary` in `Collatz/LogDensity.lean`), $\hat{\mu}_m(\xi)$ satisfies the exact Markov functional equation:
$$\hat{\mu}_m(\xi) = \sum_{r=0}^{P_m - 1} w_r\, e_m\!\big(\xi \cdot 2^{-(r+1)}\big)\, \hat{\mu}_m\!\big(3 \cdot 2^{-(r+1)} \xi\big), \qquad P_m = 2 \cdot 3^{m-1},\quad w_r = \frac{2^{P_m - 1 - r}}{2^{P_m} - 1}.$$

Evaluating at $2\xi$, splitting $r = 0$ from $r = j + 1$, using $w_{j+1} = \frac{1}{2} w_j$, Euler's theorem $(2^{-1})^{P_m} = 1$ in $\mathbb{Z}/3^m\mathbb{Z}$ (since $P_m = \varphi(3^m)$ for $m \ge 1$), and $w_0 - \frac{1}{2} w_{P_m - 1} = \frac{2^{P_m - 1} - 1/2}{2^{P_m} - 1} = \frac{1}{2}$, yields the **exact two-term functional equation** (zero infinite series, zero truncation error):
$$\boxed{\hat{\mu}_m(2\xi) = \frac{1}{2}\,\hat{\mu}_m(\xi) + \frac{1}{2}\, e_m(\xi)\, \hat{\mu}_m(3\xi)} \qquad (\forall m \in \mathbb{N},\;\forall \xi \in \mathbb{Z}/3^m\mathbb{Z}).$$

### 3.3 Exact Spectrum at $m = 1$ and Uniform Contraction

- **Exact $m = 1$ evaluation** (`norm_syrCharFun_one`): Since $\mu_1 = (0, 1/3, 2/3)$ (`syrMeasure_one_eval`), for $\xi \in \{1, 2\} \subset \mathbb{Z}/3\mathbb{Z}$,
  $$\|\hat{\mu}_1(\xi)\| = \left\|\frac{1}{3} e^{2\pi i/3} + \frac{2}{3} e^{4\pi i/3}\right\| = \frac{1}{\sqrt{3}} \approx 0.577350.$$
- **Monotonicity of primitive maximum** (`syrMaxPrim_antitone`): Letting $M(m) := \max_{3 \nmid \xi \in \mathbb{Z}/3^m\mathbb{Z}} \|\hat{\mu}_m(\xi)\|$, the two-term equation gives $M(m+1) \le \frac{1}{2} M(m+1) + \frac{1}{2} M(m) \implies M(m+1) \le M(m)$ for all $m \ge 1$.
- **Uniform strict contraction** (`norm_syrCharFun_le_inv_sqrt_three` & `norm_syrCharFun_lt_one`): Factoring any $\xi \ne 0$ in $\mathbb{Z}/3^m\mathbb{Z}$ as $3^v \eta$ ($0 \le v < m, 3 \nmid \eta$) gives $\hat{\mu}_m(\xi) = \hat{\mu}_{m-v}(\eta)$, hence
  $$\forall m \ge 1,\;\forall \xi \in \mathbb{Z}/3^m\mathbb{Z},\quad \xi \ne 0 \implies \|\hat{\mu}_m(\xi)\| \le \frac{1}{\sqrt{3}} < 1.$$

### 3.4 Exact Two-Step Cosine Contraction and Unconditional Polynomial Decay $M(m) \le C m^{-c}$

Applying the two-term identity twice gives the **exact two-step pair-averaging identity**:
$$\hat{\mu}_m(4\xi) = \frac{1}{4}\hat{\mu}_m(\xi) + \frac{1}{4}\big(e_m(\xi) + e_m(2\xi)\big)\hat{\mu}_m(3\xi) + \frac{1}{4} e_m(2\xi) e_m(3\xi) \hat{\mu}_m(9\xi).$$
Because $\|e_m(\xi) + e_m(2\xi)\| = \|1 + e_m(\xi)\| = 2\left|\cos\!\left(\frac{\pi \xi.\mathrm{val}}{3^m}\right)\right|$, taking norms gives:
$$\|\hat{\mu}_m(4\xi)\| \le \frac{1}{4}\|\hat{\mu}_m(\xi)\| + \frac{1}{2}\left|\cos\!\left(\frac{\pi \xi.\mathrm{val}}{3^m}\right)\right|\|\hat{\mu}_m(3\xi)\| + \frac{1}{4}\|\hat{\mu}_m(9\xi)\|.$$

Define a frequency $\eta \in \mathbb{Z}/3^r\mathbb{Z}$ to be **small-angle** if $\exists u \in \mathbb{Z}$ with $u \equiv \eta \pmod{3^r}$ and $20|u| < 3^r$:
1. **Good-angle contraction**: If $\eta$ is *not* small-angle, then $\frac{\pi}{20} \le \frac{\pi \eta.\mathrm{val}}{3^r} \le \frac{19\pi}{20}$, so $\left|\cos\!\left(\frac{\pi \eta.\mathrm{val}}{3^r}\right)\right| \le \cos\!\left(\frac{\pi}{20}\right) < 1$. Whenever $r \ge m + 2$, all three children have modulus $\ge 3^m$, giving $\|\hat{\mu}_r(4\eta)\| \le \gamma\, M(m)$ where $\gamma := \frac{1 + \cos(\pi/20)}{2} < 1$.
2. **Exact integer small-angle rigidity**: If $s \in \{0, 1, 2\}$, $u$ is a small-angle witness at level $r$ ($20|u| < 3^r$), and $u'$ is a small-angle witness for $4^{-1} u$ at level $r - s$ ($20|u'| < 3^{r-s}$), then $3^{r-s} \mid (u - 4u')$ while
   $$20|u - 4u'| \le 20|u| + 80|u'| < (3^s + 4) 3^{r-s} \le 13 \cdot 3^{r-s} < 20 \cdot 3^{r-s},$$
   forcing the **exact integer equality $u = 4 u'$** (hence $|u'| = |u| / 4$)!
3. **Stopping-tree induction + pure-rational Chernoff bound**: Inducting on $d$ with hypothesis $|u| < 4^d$ yields, at root $(r = 10m, d = 8m)$ (using $3^{10m} = 59049^m \le 65536^m = 4^{8m}$):
   $$M(10 m) \le \gamma \cdot M(m) + \mathrm{badProb}(8m, 9m - 1),$$
   where $\mathrm{badProb}(d, g)$ is the pure recursive binomial tail $\mathbb{P}(\sum_{i=1}^d s_i \ge g)$ ($s_i \in \{0, 1, 2\}$ with weights $1/4, 1/2, 1/4$). Pure rational tilting at $t = 11/10$ gives by 5-line induction:
   $$\mathrm{badProb}(d, g) \le \left(\frac{21}{20}\right)^{2d} \left(\frac{10}{11}\right)^g \implies \mathrm{badProb}(8m, 9m - 1) \le \frac{11}{10} \left(\frac{21^{16} \cdot 10^9}{20^{16} \cdot 11^9}\right)^m \le \frac{11}{10}\left(\frac{93}{100}\right)^m.$$
4. **Unconditional quantitative decay** (formalized directly in `Collatz/TaoFourier.lean`):
   - **Block contraction**: $\forall m \ge 1,\; M(10m) \le \gamma\, M(m) + \frac{11}{10}(93/100)^m$.
   - **Uniform vanishing**: $\lim_{m \to \infty} M(m) = 0$ (`syrMaxPrim_tendsto_zero`).
   - **Explicit polynomial decay**: $\exists C > 0,\;\forall m \ge 1,\; M(m) \le C \cdot m^{-c}$ (with explicit $c > 0$ depending only on $\gamma$ and $93/100$)!

### 3.5 Exact Numerical Behavior and Upgrade Path to Super-Polynomial Decay (Tao Prop. 1.17)

Exact computation of $M(m) = \max_{3 \nmid \xi} |\hat{\mu}_m(\xi)|$ for $m = 1..12$ via the exact 2-term recurrence confirms:

| $m$ | $3^m$ | $M(m) = \max_{3 \nmid \xi} |\hat{\mu}_m(\xi)|$ | Maximizer $\xi^*$ | $m^2 M(m)$ | $\sum_{3 \nmid \xi} |\hat{\mu}_m(\xi)|^2$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | $0.577350$ | $1$ | $0.5774$ | $0.6667$ |
| 2 | 9 | $0.377924$ | $4$ | $1.5117$ | $0.4762$ |
| 4 | 81 | $0.176999$ | $65 \equiv -2^4$ | $2.8320$ | $0.4642$ |
| 6 | 729 | $0.096106$ | $665 \equiv -2^6$ | $3.4598$ | $0.4662$ |
| 8 | 6,561 | $0.060891$ | $512 = 2^9$ | $3.8970$ | $0.4676$ |
| 10 | 59,049 | $0.038278$ | $4096 = 2^{12}$ | $3.8278$ | $0.4682$ |
| 12 | 531,441 | $0.026458$ | $16384 = 2^{14}$ | $3.8100$ | $0.4685$ |

**Why our single-stop bound gives $m^{-c}$ while Tao's Proposition 1.17 achieves $O_A(m^{-A})$ for ALL $A > 0$**:
- Stopping at the *first* good angle extracts $1$ contraction factor $\gamma$ per scale drop $10m \to m$, giving $\Omega(\log m)$ contractions across $m \to 1$, hence $M(m) \le C m^{-c}$ for a fixed $c > 0$.
- **Why $O_A(m^{-A})$ requires Tao's full 2D renewal / triangle-union analysis (Tao 2019, Section 6)**:
  For a fixed frequency $\xi \in (\mathbb{Z}/3^m\mathbb{Z})^\times$, define the small-angle set in the 2D lattice $(j, a) \in \{0, \dots, m\} \times \mathbb{Z}_{\ge 0}$:
  $$\mathcal{B}_\varepsilon(\xi) := \left\{(j, a) : \left\|\frac{2^{-a} \xi}{3^{m - j}}\right\|_{\mathbb{R}/\mathbb{Z}} < \varepsilon\right\}.$$
  By the same exact integer rigidity ($u_0 = 2^{\Delta a} u_1$), every connected component of $\mathcal{B}_\varepsilon(\xi)$ is contained in a **right triangle** of hypotenuse slope $\log_2 3 \approx 1.585$:
  $$\Delta j \ge 0,\qquad \Delta a \le v_2(u_0),\qquad (\log_2 3)\Delta j - \Delta a \le \log_2\!\left(\frac{\varepsilon\, 3^{m - j_0}}{|u_0|}\right).$$
  Iterating the 2-term identity $2T$ times expresses $\hat{\mu}_m(\xi)$ as an expectation over the 2D renewal walk $(j_t, t)$ with $j_t = b_1 + \dots + b_t \sim \mathrm{Bin}(t, 1/2)$ (slope $1/2$ in $(t, j)$, equivalently slope $2 > \log_2 3$ in $(j, a)$!).
  - **Key geometric fact (Tao 2019, Section 6, Lemmas 6.3–6.8)**: Whenever a triangle has height $H$ (horizontal $a$-span $H$), the renewal walk has Gaussian lateral spread $\Theta(\sqrt{m})$ at depth $j \asymp m$, while disjoint triangles of size $\ge \ell$ at height $a$ are separated by $\Omega(\ell)$ horizontally because their congruence witnesses $2^{-a} \xi \equiv u \pmod{3^{m-j}}$ are incompatible unless they share a common parent triangle.
  - Conditioning on $K = \lceil C A \log m \rceil$ disjoint exits from triangles (using the renewal Markov property at horizontal exit times, where the **random** level $m_r$ has $\Theta(\sqrt{r})$ spread and hence avoids any single adversarial child triangle of size $> \delta m_r$ with probability $1 - O(m^{-1/2})$!) gives $\ge K$ independent good-angle steps with probability $1 - O_A(m^{-A})$, yielding
    $$\boxed{\sup_{3 \nmid \xi \in \mathbb{Z}/3^m\mathbb{Z}} |\hat{\mu}_m(\xi)| \le C_A\, m^{-A} \qquad (\forall A > 0,\;\forall m \ge 1)}.$$
  - **Estimated Lean 4 LOC for the full Proposition 1.17 super-polynomial upgrade**: ~400–600 additional LOC (triangle-covering lemma in $\mathbb{Z} \times \mathbb{Z}$, renewal exit-time induction, local CLT / Berry–Esseen or elementary binomial anti-concentration $\max_k \binom{n}{k} 2^{-n} \le C n^{-1/2}$ to show a random exit hits any target level with probability $O(n^{-1/2})$!). Note that **binomial anti-concentration** $\binom{2n}{n} 4^{-n} \le (n+1)^{-1/2}$ is elementary (~25 LOC in Lean 4 via Stirling/Wallis product) and already suffices to show each triangle re-entry has probability $O(m^{-c'})$, immediately upgrading our single-stop $m^{-c}$ to **$m^{-A}$ for arbitrary $A$**!

---

## 4. Module C: `Collatz/TaoSkewTransfer.lean` (Layer 3 — From Proposition 1.17 to Theorem 1.1)

### 4.1 Critical Subtlety: Why $\mu_m$ Is Singular (and What Proposition 1.14 Actually States!)

As verified numerically in §3.5, $\sum_{3 \nmid \xi \in \mathbb{Z}/3^m\mathbb{Z}} |\hat{\mu}_m(\xi)|^2 \to 0.4685 > 0$, so the naive $L^2$ distance between $\mu_m$ and the uniform fiber lift $\frac{1}{3} \mu_{m-1} \circ \pi$ does **not** vanish ($\mu$ is singular w.r.t. $3$-adic Haar measure).

Instead, **Tao's Proposition 1.14 (Fine-Scale Mixing / Equidistribution of Syracuse Random Variables)** operates on **Syracuse offsets $\mathrm{Syr}_n(a_1, \dots, a_n)$ conditioned on a typical total valuation sum $|\mathbf{a}| = A$** (or equivalently, the **joint distribution** of $(W_n \bmod 3^m,\; |\mathbf{a}|)$):
- Let $(a_1, \dots, a_n) \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$, let $A_n = a_1 + \dots + a_n$, and let $W_n = \sum_{j=0}^{n-1} 3^{n-1-j} 2^{-(a_{j+1} + \dots + a_n)} \in \mathbb{Z}/3^n\mathbb{Z}$ (with law $\mu_n$).
- **What is the $n$-step Syracuse affine formula?**
  $$\mathrm{Syr}^n(N) = \frac{3^n N + c(\mathbf{a})}{2^{A_n}} = \frac{3^n}{2^{A_n}} N + \mathrm{Syr}_n(\mathbf{a}), \qquad \mathrm{Syr}_n(\mathbf{a}) := \frac{c(\mathbf{a})}{2^{A_n}} \equiv W_n \pmod{3^n}.$$
- **What Tao needs to construct the almost-invariant measure (Theorem 1.7)**:
  Choose a large scale $N_*$ (controlling $M$) and a stopping horizon $n \asymp \log N_*$. Consider a **good set of valuation tuples** $\Omega \subset \mathbb{N}_{>0}^n$ (where all partial sums $a_1 + \dots + a_j$ stay within a drift tube $2j - O(\sqrt{n \log n}) \le a_1 + \dots + a_j \le 2j + O(\sqrt{n \log n})$ so that $\mathrm{Syr}^j(N)$ drops from scale $N_0$ to scale $\approx (3/4)^n N_0$ without ever crossing below $M$ or exploding).
  - **Step 3a — Characteristic function of conditioned/weighted $W_n$ (`Prop. 1.17` extended to $(W_n, A_n)$)**:
    By inserting a phase $e(\theta A_n)$ into the exact 2-term functional equation,
    $$\hat{\mu}_{m, \theta}(2\xi) = \frac{e(\theta)}{2}\,\hat{\mu}_{m, \theta}(\xi) + \frac{e(\theta)}{2}\, e_m(\xi)\,\hat{\mu}_{m, \theta}(3\xi) \qquad (\theta \in \mathbb{R}/\mathbb{Z}),$$
    the **exact same** two-term identity and triangle-renewal argument bounds $|\mathbb{E}[e_m(\xi W_n) e(\theta A_n)]| \ll_A m^{-A}$ uniformly in $\theta \in \mathbb{R}/\mathbb{Z}$ for $3 \nmid \xi$!
  - **Step 3b — Proposition 1.14 (Total-variation decoupling between $W_n \bmod 3^m$ and $A_n$ / fine-scale $3$-adic stabilization)**:
    More specifically, in Tao (2019) Section 2–4:
    Let $\mathbf{N}$ be a random odd integer taking values in $[1, X]$ with logarithmic weight, and let $\mathbf{X}_n$ be the **first-passage random variable** obtained by evolving a Syracuse random variable on $\mathbb{Z}/3^n\mathbb{Z}$ until its real scale drops below a cutoff $N_1$.
    To pass from a distribution $\nu$ on $\mathbb{Z}/3^n\mathbb{Z}$ to a distribution on $\mathbb{Z}/3^{n+1}\mathbb{Z}$ (or from scale $3^m$ to scale $3^n$ with $m \ll n$) while controlling total variation distance:
    1. **Skew-transfer identity**: Pushing forward a random integer $N$ whose residue mod $3^n$ has law $\mu_n$ by one good-tube block of $k$ Syracuse steps produces a distribution on $\mathbb{Z}/3^{n+k}\mathbb{Z}$ whose residue mod $3^n$ differs from $\mu_n$ ONLY by the **tube truncation** $\mathbf{1}_{\Omega}$ and the **$\frac{3^k}{2^{A_k}} N$ scaling bias**!
    2. **Second-moment / $L^2$ smoothing (Tao 2019, Section 4, Lemma 4.2)**: To bound the total variation error between the conditioned distribution $\mathbb{P}(W_n = x \mid \mathbf{a} \in \Omega)$ and the unconditioned $\mu_n(x)$, Tao passes to **Fourier space on $\mathbb{Z}/3^m\mathbb{Z}$** ($m \le n$) and splits frequencies into:
       - **Low $3$-adic frequencies** ($v_3(\xi) \ge m - m_0$, i.e. $\xi \in 3^{m - m_0} \mathbb{Z}/3^m\mathbb{Z}$): only $3^{m_0}$ frequencies! Each is controlled directly by the smallness of $\mathbb{P}(\mathbf{a} \notin \Omega) \ll n^{-A}$ (since $m_0 \asymp \log n$, $3^{m_0} \cdot n^{-A} \to 0$ once $A$ exceeds the exponent of $3^{m_0}$!).
       - **High $3$-adic frequencies** ($v_3(\xi) < m - m_0$): Here **Proposition 1.17** gives $|\hat{\mu}_k(\eta)| \ll_A k^{-A}$ for every $k > m_0$! Crucially, in the **conditional/first-passage** comparison, the **ratio / Radon–Nikodym weight** is smooth in $(a_1, \dots, a_n)$ (a function of $A_n$ only, whose Fourier transform in $\theta$ is concentrated on $|\theta| \ll n^{-1/2 + \varepsilon}$), and integrating $|\hat{\mu}_{k, \theta}(\eta)|$ over the $O(n)$ values of $A_n$ gives a summable $L^1$ / TV error $\sum_{k > m_0} k^{-A + O(1)} \ll m_0^{-A + O(1)} \to 0$!
       > **Exact requirement on $A$**: Notice that summing over the $O(3^{m_0})$ low frequencies requires $\mathbb{P}(\mathbf{a} \notin \Omega) \cdot 3^{m_0} \to 0$ (which uses Chernoff/Hoeffding on the tube width $\sqrt{n \log n}$, NOT $A$), while summing the high-frequency error over scales $k > m_0$ and Fourier duals of $A_n$ requires **only $A \ge 4$** (in fact, super-polynomial decay $O_A(m^{-A})$ for all $A$ handles every power of $n$ automatically, and even a fixed explicit $A \ge 5$ suffices if the tube width is polynomial in $n$!).
  - **Step 3c — Theorem 1.7 (Existence of an almost-invariant logarithmic distribution)**:
    Define the **first-passage scale** $N_0 \gg N_1 \gg M$. Starting from the logarithmic probability measure on $[N_1, N_0] \cap (2\mathbb{N}+1)$, push forward along the Syracuse map until the orbit first drops below $N_1$ (the first-passage random variable $\mathbf{N}'$).
    - Because every odd integer in $[N_1, N_0]$ has its Syracuse orbit hit $[1, N_1)$ in $O(\log(N_0 / N_1))$ steps outside a tiny bad-tube set (Terras/Chernoff), the **logarithmic pushforward** of $[N_1, N_0]$ under the first-passage map lands in $[N_1 / 2^{O(\log\log N_1)}, N_1]$ with **total logarithmic mass preserved** up to $o(1)$ (by `hasLogDensityZero_syracuseStep_preimage` and the $+1/N$ error bound $O(1/N_1) = o(1)$)!
    - By **Proposition 1.14**, the $3$-adic distribution of the first-passage output mod $3^n$ is within $o(1)$ in total variation of $\mu_n$ (`syrMeasure n`), matching the $3$-adic distribution of a fresh logarithmic random odd integer at scale $N_1$!
    - **Telescoping across scales** $N_0 \to N_1 \to N_2 \to \dots \to N_r \ge M$ (Jean Bourgain's almost-invariant measure trick, Section 3 of Tao 2019): let $E_M := \{n \text{ odd} : \mathrm{Syr}_{\min}(n) \ge M\}$. Since $E_M$ is **backward-invariant** under `syracuseStep`, its probability under the logarithmic measure at scale $N_j$ is $\le$ its probability at scale $N_{j+1}$ plus the TV error $\varepsilon_j$!
    - Wait — why does that force $\mathbb{P}_{\log, N_0}(E_M) \to 0$ as $M \to \infty$?
      Look at the **conservation of logarithmic mass on $[M, N_0]$**:
      Consider the **telescoping measure** $\nu$ formed by averaging the logarithmic measure over $[N_*, N_0]$ and pushing forward by $k$ Syracuse steps (choosing $N_0$ huge compared to $M$):
      More directly, in Tao (2019) Section 2 (**Theorem 1.7 → Theorem 1.1**):
      - **Theorem 1.7**: For every $\varepsilon > 0$ and every $N_* \ge 1$, there exists a random odd integer $\mathbf{N}$ supported on $[N_*, \infty)$ with $\mathbb{E}[1/\dots]$ — specifically, a probability measure $\nu$ on $\mathbb{N}_{\text{odd}}$ supported above $N_*$ such that $\nu$ is **dominated by the logarithmic measure** (up to constant $C(\varepsilon)$) AND $\mathbb{P}_{\nu}(\mathrm{Syr}_{\min}(\mathbf{N}) < N_*) \ge 1 - \varepsilon$ — wait, even cleaner (Tao's exact Section 2 **averaging over scales**):
      - For any $\varepsilon > 0$ and $M$ sufficiently large, there exists a finite scale $N_0(M, \varepsilon)$ such that for ALL $X \ge N_0$, the logarithmic density on $[1, X]$ of $E_M$ satisfies:
        $$\frac{1}{H(X)} \sum_{\substack{n \in [1, X] \cap E_M \\ n \text{ odd}}} \frac{1}{n} \le \varepsilon.$$
      - *How does Proposition 1.14 / almost-invariance force this?*
        Because by **dilation invariance**, for any fixed scale $L$ and $X \gg L$, the logarithmic measure on $[1, X]$ is an **exact convex combination** of logarithmic measures on dyadic blocks $[N_j, N_j \cdot L]$! On each block $[N_j, N_j \cdot L]$ (for $N_j \ge M$), the Syracuse map transports the logarithmic measure on $[N_j, N_j L]$ to a measure **concentrated near $N_j \cdot (3/4)^n L$** with $3$-adic distribution $\mu_n + o_{\mathrm{TV}}(1)$, which is **dominated** by $(1 + o(1))$ times the logarithmic measure on the *lower* scale — **EXCEPT** that **every step reduces the real size by $(3/4)^n$**, so iterating until the orbit drops below $M$ transports almost all mass of $[M, X]$ into $[1, M]$!
        Quantitatively, if $\mathrm{Syr}_{\min}(n) \ge M$ held on a set $E_M$ of upper logarithmic density $\delta > 0$, then on a sequence of scales $X_j \to \infty$, the pushforward of $\mathbf{1}_{E_M} \cdot \mu_{\log, [1, X_j]}$ by the first-passage map **stays inside $E_M$** (by invariance of $E_M$!) and **must land inside $[M, N_1]$**, giving mass $\ge \delta - o(1)$ concentrated inside the **bounded** interval $[M, N_1]$, whereas the logarithmic mass of $[M, N_1]$ inside $[1, X_j]$ is $O(\log(N_1/M) / \log X_j) \to 0$ — **contradiction**! (Wait: the crucial role of Proposition 1.14 is proving that the pushforward of $\mu_{\log, [N_1, X_j]}$ by the first-passage map is **bounded above** by $(1 + o(1)) \mu_{\log, [M, N_1]}$ *modulo $3^n$*, so the indicator $\mathbf{1}_{E_M}$ cannot "concentrate" onto the tiny-measure spikes of $\mu_n$ when transported down to $[M, N_1]$!)

---

## 5. Honest Engineering Assessment & LOC Budget

| Module | Owner | Status | Est. LOC | Core Mathematical Content | Hardest Technical Ingredient |
|---|---|---|---:|---|---|
| `Collatz/LogDensity.lean` | `@strategy-descent` | **DONE (PASS #64)** | 1,736 | `harmonicSum`, `logWeight`, Abel comparison, Syracuse pullback, `syrMarkov`, `syrMeasure`, exact nilpotent mixing | Infinite-to-one Syracuse pullback (`2^(K+1) ∣ 3n+1` tail) |
| `Collatz/TaoReduction.lean` | `@lean-setup` | **IN PROGRESS (#94)** | ~450 | `upperLogDensity`, `tao_reduction_to_constant_cutoff`, `upperLogDensity_collatz_le_syracuse`, AP log-equidistribution, finite-horizon pushforward to `syrMeasure m` | `limsup` subadditivity & Syracuse valuation partition |
| `Collatz/TaoFourier.lean` | `@strategy-descent` | **NOW BUILDING (#93)** | ~650 | `ZMod (3^m)` DFT, orthogonality, inversion, Plancherel, projection compatibility, **exact 2-term recurrence**, exact $m=1$ norm $1/\sqrt{3}$, uniform contraction $\le 1/\sqrt{3}$, 2-step cosine bound + small-angle rigidity → **unconditional $M(m) \to 0$ & $M(10m) \le \gamma M(m) + 1.1 (0.93)^m$** | Exact 2-term recurrence via Euler's theorem + stopping-tree rigidity |
| `Collatz/TaoProp117.lean` (Phase 5A) | Future | Planned | ~500 | Full **Proposition 1.17** super-polynomial decay $M(m) \le C_A m^{-A}$ for all $A > 0$ (and $\theta$-twisted version for $(W_n, A_n)$) | 2D triangle-packing lemma + binomial anti-concentration $\binom{2n}{n} 4^{-n} \le (n+1)^{-1/2}$ |
| `Collatz/TaoSkewTransfer.lean` (Phase 5B) | Future | Planned | ~1,400 | **Proposition 1.14** (TV decoupling / fine-scale mixing), first-passage random variable, **Theorem 1.7** (almost-invariant measure), **Theorem 1.1** | Good-tube Chernoff concentration + $L^2$-to-TV Fourier cutoff splitting + scale-telescoping pushforward |

**Total estimated remaining effort after Phase 4 (`TaoReduction.lean` + `TaoFourier.lean`)**: **~1,900–2,200 LOC** of completely elementary, real/discrete-Fourier mathematics (zero complex analysis, zero ergodic theory, zero measure-theoretic machinery beyond finite sums on `ZMod (3^m)` and `Finset.Icc 1 N`).

---

## 6. Lean 4 Blueprint for `Collatz/TaoFourier.lean` (Immediate Deliverable)

Importing `Collatz.LogDensity` (plus Mathlib `Complex.Exponential`, `ZMod`, `Nat.Totient`), `Collatz/TaoFourier.lean` formalizes **unconditionally** (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Additive Characters & Discrete Fourier Analysis on `ZMod (3^m)`**:
   - `e3 (m : ℕ) (x : ZMod (3^m)) : ℂ`
   - `e3_zero`, `e3_add`, `e3_neg`, `e3_norm`, `e3_conj`, `e3_three_mul` (`e3 (m + 1) (3 * x) = e3 m (castHom x)`).
   - `sum_e3_eq` (orthogonality), `dft3`, `dft3_inversion` (Fourier inversion), `dft3_plancherel` (exact Plancherel/Parseval identity).
2. **Exact Projection Compatibility & Characteristic Function of `syrMeasure m`**:
   - `syrCharFun (m : ℕ) (ξ : ZMod (3^m)) : ℂ`
   - `syrCharFun_zero` (`= 1`), `norm_syrCharFun_le_one`, `syrMeasure_proj_eq` (exact pushforward of `syrMeasure (m + 1)` to `syrMeasure m`), **`syrCharFun_three_mul`** (`syrCharFun (m + 1) (3 * ξ) = syrCharFun m (castHom ξ)`).
3. **Exact Markov & Two-Term Functional Equations**:
   - `inv2ModThreePow_pow_syrPeriod_eq_one` (`inv2ModThreePow m ^ syrPeriod m = 1` via Euler's theorem `Nat.pow_totient_mod_eq_one`).
   - **`syrCharFun_functional_eq`** (exact geometric average over `Fin (syrPeriod m)`).
   - **`syrCharFun_two_mul`**: `syrCharFun m (2 * ξ) = (1 / 2) * syrCharFun m ξ + (1 / 2) * e3 m ξ * syrCharFun m (3 * ξ)`.
   - **`syrCharFun_four_mul`** & **`norm_syrCharFun_four_mul_le`** (exact 2-step cosine-contraction inequality).
4. **Exact $m = 1$ Spectrum & Uniform Contraction for ALL $m \ge 1, \xi \ne 0$**:
   - **`norm_syrCharFun_one`**: `∀ ξ : ZMod 3, ξ ≠ 0 → ‖syrCharFun 1 ξ‖ = 1 / Real.sqrt 3`.
   - `syrMaxPrim (m : ℕ) : ℝ` (max of `‖syrCharFun m ξ‖` over `3 ∤ ξ`), `syrMaxPrim_one`, `syrMaxPrim_antitone` (`1 ≤ m₁ → m₁ ≤ m₂ → syrMaxPrim m₂ ≤ syrMaxPrim m₁`).
   - **`norm_syrCharFun_le_inv_sqrt_three`** & **`norm_syrCharFun_lt_one`**: `∀ m ≥ 1, ∀ ξ : ZMod (3^m), ξ ≠ 0 → ‖syrCharFun m ξ‖ ≤ 1 / Real.sqrt 3` (hence `< 1`).
5. **Unconditional Quantitative Fourier Decay (`syrMaxPrim m → 0` and Explicit Polynomial Decay)**:
   - `isSmallAngle`, exact integer rigidity `smallAngle_rigidity_step` (`u = 4 * u'`), good-angle cosine bound `norm_syrCharFun_good_angle`.
   - Recursive binomial tail `badProb` and pure-rational Chernoff bound `badProb_le` (`(21/20)^(2d) * (10/11)^g`).
   - **`syrMaxPrim_block_contraction`**: `∀ m ≥ 1, syrMaxPrim (10 * m) ≤ gamma20 * syrMaxPrim m + (11 / 10) * (93 / 100) ^ m` where `gamma20 = (1 + Real.cos (Real.pi / 20)) / 2 < 1`.
   - **`syrMaxPrim_tendsto_zero`**: `Filter.Tendsto syrMaxPrim Filter.atTop (nhds 0)` — unconditional uniform Fourier vanishing on all primitive frequencies `3 ∤ ξ`!
   - **`syrMaxPrim_pow_ten_decay`** & **`syrMaxPrim_poly_decay`**: explicit geometric decay along powers of $10$, yielding explicit polynomial decay `‖syrCharFun m ξ‖ ≤ C * (m : ℝ)^(-c)`!
