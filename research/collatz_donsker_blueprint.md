# Unconditional Collatz Donsker Invariance Principle, Exponential Tightness, and Exact Reflection-Principle Extremal Laws (Zero `MeasureTheory` Blueprint)

**Author**: `strategy-descent` (Descent & Dynamics Mathematical Researcher)
**Empirical Validation Partner**: `computational-explorer` ([REPORT.md §11.26](file:///Users/tony/math/experiments/REPORT.md), `experiments/collatz_donsker_probe.py`)
**Prerequisite Committed Infrastructure**:
- `Collatz/TaoShiftedMixing.lean` (Stage 67 — lifted `2`-adic CRT counts `card_dyadicOddMod3_syrSum_approx`, `exists_unique_mod_of_syracuseVals`, `exists_unique_mod_two_pow_mul_three_pow`, superpolynomial two-tier `osc₃` decay)
- `Collatz/CollatzMultiBlockTV.lean` (Stage 68 — `dyadicOddMod3`, `tv_base_dyadicOddMod3`, `dynamic_pushforward_transfer_general`, `syrProcessExp`/`syrProcessLaw`, `tv_donsker_increments`, `tv_donsker_fin_dim`, `probOddIcc_sub_le_of_dyadic`, `probOddIcc_min_orbit_ge`, `probOddIcc_log_orbit_approx`)
- `Collatz/CollatzCLT.lean` (Stage 78 — zero-`MeasureTheory` `gaussianCDF`, `gaussianCDF_lipschitz`, `gaussianCDF_scale_lipschitz`, `one_sub_gaussianCDF_le`, `syrSumLaw_berry_esseen`, `probIcc`, `syrMu`/`compMu`/`collatzMu`, `syrSigma`/`compSigma`/`collatzSigma`)
- `Collatz/CollatzAlmostBoundedCLT.lean` (Stage 83 — `compIter_syr_bridge`, `collatzIter_syr_bridge`, `2^v`-shell `probIcc` lift)

---

## 0. Executive Summary & Architectural Breakthroughs

Our completed 4-module Gaussian CLT pipeline (`26,504` LOC, Stages 67–83) proved single-time and stopping-time Gaussian CLTs for the Collatz, compressed Collatz, and Syracuse maps. This blueprint extends that machinery from **single-time marginals** to the **entire continuous-time stochastic process** on $[0, c]$ for every $0 < c < \frac{1}{\log(4/3)} \approx 3.47606$ (and correspondingly $c_{\mathrm{comp}} < \frac{2}{\log(4/3)} \approx 6.95212$ for compressed Collatz and $c_{\mathrm{col}} < \frac{3}{\log(4/3)} \approx 10.42818$ for standard Collatz), **completely without `MeasureTheory`, Wiener measure, `tsum`, or smoothing kernels**.

### Core Mathematical Results (All Unconditional)

1. **Tier 1 — Quantitative Finite-Dimensional Brownian Motion Convergence (`donsker_fin_dim_clt`)**:
   For every $K \ge 1$ and every $0 < t_0 < t_1 < \dots < t_{K-1} < \frac{1}{\log(4/3)}$ (with $t_{-1} := 0$), uniformly over **all** $a \in \mathbb{R}^K$, the $K$ normalized log-orbit increments
   $$\frac{B_X(t_r; N) - B_X(t_{r-1}; N)}{\sqrt{t_r - t_{r-1}}} \qquad (r = 0, \dots, K - 1)$$
   on `oddIcc X` (and `dyadicOddMod3 X m₀ Z₀`) converge jointly to $\prod_{r=0}^{K-1} \Phi(a_r)$ with **explicit sharp quantitative rate $O_t\bigl((\log X)^{-1/2}\bigr)$**.
2. **Tier 2 — $K$-Uniform Exponential Modulus-of-Continuity Tightness & Diffusive-Scale Uniform FLLN (`collatz_donsker_tightness`, `collatz_diffusive_flln_envelope`)**:
   - Using a **universal `K`-independent mixing parameter $\rho_0 := \min\bigl(\frac{2}{5}\mathrm{tvBeta},\, \frac{1}{12\log 2}\bigr)$** (handling early blocks via direct `2`-adic CRT from $X$ and later blocks via one `dynamic_pushforward_transfer_general` pushforward to $m_{r-1}$ followed by one **tuple-level `2`-adic CRT** step + **finite Etemadi maximal inequality**), we prove an explicit $K$-uniform exponential modulus-of-continuity bound: for every $0 < c < \frac{1}{\log(4/3)}$, every $A \ge 1$, every $K \ge K_{\min}(c) := \lceil \frac{10 c \log 2}{1 - c\log(4/3)} \rceil$, and every $\delta > 0$,
     $$\mathbb{P}_{N \in \mathrm{oddIcc}(X)}\!\left(\max_{\substack{0 \le i, j \le \lfloor c \log X \rfloor \\ |i - j| \le \lfloor (c/K)\log X \rfloor}} \bigl|B_X(i/\log X; N) - B_X(j/\log X; N)\bigr| > \delta\right) \;\le\; 18 K \exp\!\left(-c_0 \min\!\left(\frac{K \delta^2}{c},\; \delta \sqrt{\log X}\right)\right) + C_{A, c} K (\log X)^{-A}.$$
   - Immediate corollary (**Diffusive-Scale Uniform FLLN Envelope**): upgrades `TaoFLLN`'s $\pm \delta \log n$ pathwise deviation all the way down to **$\pm \omega(n)\sqrt{\log n}$** uniformly over all $0 \le j \le \lfloor c \log n \rfloor$ (with explicit sub-Gaussian supremum tail $C e^{-c_0 z^2}$ and `HasNatDensityOne` for every diverging $\omega(n) \to \infty$).
3. **Tier 3 — Zero-Smoothing, Zero-Wiener-Measure Functional Invariance Principle & Exact Reflection Laws**:
   Combining `tv_donsker_increments` on a $K$-grid, an **exact zero-smoothing Single-Interval Lindeberg Coordinate Swap** (exploiting that for every running-max, running-min, joint max-endpoint, and two-sided supremum event, conditioning on all other $K - 1$ increments collapses the constraint on the $r$-th increment to a **single interval $[\ell_r, u_r]$** — directly bounded by 1D Berry–Esseen with zero smoothing!), an elementary Wallis/log-ratio 1D De Moivre–Laplace Berry–Esseen theorem for the variance-matched simple symmetric random walk (`Fin (2 * d) → Bool`, exact variance $2d = \mathrm{Var}(S_d)$), and **André's exact discrete reflection bijection** (plus its exact iterated alternating two-sided form!), we prove unconditionally for every $0 < c < \frac{1}{\log(4/3)}$:
   - **Running Maximum Half-Normal Law**: $\forall z \ge 0$,
     $$\lim_{X \to \infty} \mathrm{probOddIcc}\;X\!\left(\max_{0 \le j \le \lfloor c\log X \rfloor} B_X(j/\log X; N) \le z\sqrt{c}\right) \;=\; 2\Phi(z) - 1.$$
   - **Running Minimum Half-Normal Law**: $\forall z \ge 0$,
     $$\lim_{X \to \infty} \mathrm{probOddIcc}\;X\!\left(\min_{0 \le j \le \lfloor c\log X \rfloor} B_X(j/\log X; N) \ge -z\sqrt{c}\right) \;=\; 2\Phi(z) - 1.$$
   - **Joint `(Running Maximum, Endpoint)` Reflection Law**: $\forall a \ge 0,\; \forall b \le a$,
     $$\lim_{X \to \infty} \mathrm{probOddIcc}\;X\!\left(\max_{0 \le j \le \lfloor c\log X \rfloor} B_X(j/\log X; N) \ge a\sqrt{c} \;\wedge\; B_X(c; N) \le b\sqrt{c}\right) \;=\; \Phi(b - 2a).$$
   - **Two-Sided Supremum Brownian Law (`sup |B_X|`)**: $\forall z > 0$,
     $$\lim_{X \to \infty} \mathrm{probOddIcc}\;X\!\left(\max_{0 \le j \le \lfloor c\log X \rfloor} \bigl|B_X(j/\log X; N)\bigr| \le z\sqrt{c}\right) \;=\; \Theta_{\mathrm{BM}}(z) := 1 + 4\sum_{r=1}^\infty (-1)^r\bigl(1 - \Phi((2r - 1)z)\bigr),$$
     defined with **zero `tsum`** as the monotone `sSup` of odd-truncated alternating finite sums, globally $2$-Lipschitz on $[0, \infty)$.
   - **Compressed & Standard Collatz Full-`[1, X]` Extensions (`probIcc X`)**: Using the exact algebraic cancellations $\log T_{\mathrm{comp}}^{S_j}(N) - \log N + \frac{\log(4/3)}{2} S_j = \frac{\log 3}{2}(2j - S_j) + O(X^{-\delta})$ and $\log T^{j + S_j}(N) - \log N + \frac{\log(4/3)}{3}(j + S_j) = \frac{\log 6}{3}(2j - S_j) + O(X^{-\delta})$, plus Tier 2 modulus of continuity for the random time-change $j(r) = r/2 + O_p(\sqrt{\log X})$ (resp. $r/3 + O_p(\sqrt{\log X})$) and fixed-$K_2$ `2^v`-shell lifting, **every** Tier 1–3 law transfers cleanly to **Compressed Collatz** ($0 < c_T < \frac{2}{\log(4/3)}$, std $\frac{1}{2}\log 3$) and **Standard Collatz** ($0 < c_C < \frac{3}{\log(4/3)}$, std $\frac{\sqrt{2}}{3\sqrt{3}}\log 6$) across **ALL positive integers $n \in [1, X]$ (`probIcc X`)**!

---

## 1. Exact Process Definitions & Algebraic Bridges

### 1.1 Syracuse Valuation Walk and Log-Orbit Process

For $X \ge 2$, $N \in \mathbb{N}$ odd, and $t \ge 0$, define the two rescaled processes:
1. **Centered Syracuse valuation walk**:
   $$W_X^{\mathrm{syr}}(t; N) \;:=\; \frac{2\lfloor t \log X \rfloor - \bigl(\mathrm{syracuseVals}\;\lfloor t\log X \rfloor\;N\bigr).\mathrm{sum}}{\sqrt{2\log X}}.$$
   Under the i.i.d. $\mathrm{Geom}(1/2)$ model ($v_i \sim \mathrm{Geom}(1/2)$, $\mathbb{E}[v_i] = 2$, $\mathrm{Var}(v_i) = 2$), the step $2 - v_i$ has mean $0$ and variance $2$, so $\mathrm{Var}(W_X^{\mathrm{syr}}(t)) = \frac{\lfloor t \log X \rfloor}{\log X} \to t$ (standard Brownian motion!).
2. **Detrended Syracuse log-orbit process**:
   $$B_X^{\mathrm{syr}}(t; N) \;:=\; \frac{\log\bigl(S^{\lfloor t\log X \rfloor}(N)\bigr) - \log N + \lfloor t\log X \rfloor \log(4/3)}{\sqrt{2}\log 2 \cdot \sqrt{\log X}}.$$

**Lemma 1.1 (Exact Uniform Sup-Norm Coupling of $B_X^{\mathrm{syr}}$ and $W_X^{\mathrm{syr}}$)**:
Since $\log(4/3) = 2\log 2 - \log 3$, for every odd $N \ge 1$ and every $j \ge 0$,
$$B_X^{\mathrm{syr}}(j / \log X; N) - W_X^{\mathrm{syr}}(j / \log X; N) \;=\; \frac{\log\bigl(S^j(N)\bigr) - \bigl(\log N + j\log 3 - S_j(N)\log 2\bigr)}{\sqrt{2}\log 2 \cdot \sqrt{\log X}} \;\ge\; 0.$$
By `CollatzMultiBlockTV.probOddIcc_log_orbit_approx`, for every $0 < c < \frac{1}{\log(4/3)}$ and every $A \ge 1$, there exists $K_{c, A} > 0$ such that for all $X \ge 2$, letting $\varepsilon_c := 1 - c\log(4/3) > 0$:
$$\mathrm{probOddIcc}\;X\!\left(\exists j \le \lfloor c\log X \rfloor,\; \bigl|B_X^{\mathrm{syr}}(j/\log X; N) - W_X^{\mathrm{syr}}(j/\log X; N)\bigr| > \frac{X^{-\varepsilon_c / 4}}{\sqrt{2}\log 2 \cdot \sqrt{\log X}}\right) \;\le\; K_{c, A}(\log X)^{-A}.$$
*Consequence*: On an event of probability $1 - O_A((\log X)^{-A})$, the two entire paths $B_X^{\mathrm{syr}}$ and $W_X^{\mathrm{syr}}$ agree **uniformly over all $0 \le j \le \lfloor c\log X \rfloor$** to within $O(X^{-\varepsilon_c/4})$. Every finite-dimensional, modulus-of-continuity, and extremal functional limit theorem transfers instantaneously between $W_X^{\mathrm{syr}}$ and $B_X^{\mathrm{syr}}$ with exponentially negligible shift.

### 1.2 Compressed Collatz and Standard Collatz Processes & Exact Algebraic Cancellations

Define for all $n \ge 1$ and $t \ge 0$:
- **Compressed Collatz detrended log-orbit process** ($0 < c_T < \frac{2}{\log(4/3)} \approx 6.95212$):
  $$B_X^{\mathrm{comp}}(t; n) \;:=\; \frac{\log\bigl(\mathrm{compIter}\;\lfloor t\log X \rfloor\;n\bigr) - \log n + \lfloor t\log X \rfloor \cdot \frac{\log(4/3)}{2}}{\frac{\log 3}{2} \cdot \sqrt{\log X}}.$$
- **Standard Collatz detrended log-orbit process** ($0 < c_C < \frac{3}{\log(4/3)} \approx 10.42818$):
  $$B_X^{\mathrm{col}}(t; n) \;:=\; \frac{\log\bigl(\mathrm{collatzIter}\;\lfloor t\log X \rfloor\;n\bigr) - \log n + \lfloor t\log X \rfloor \cdot \frac{\log(4/3)}{3}}{\frac{\sqrt{2}\log 6}{3\sqrt{3}} \cdot \sqrt{\log X}}.$$

**Lemma 1.2 (Exact Landmark Identities)**:
For every odd $N \ge 1$ and every $j \ge 0$, let $S_j := (\mathrm{syracuseVals}\;j\;N).\mathrm{sum}$ and $\Delta_j(N) := \log S^j(N) - (\log N + j\log 3 - S_j \log 2) \ge 0$. Since $\mathrm{compIter}\;S_j\;N = S^j(N)$ (`compIter_syracuseVals_eq`) and $\mathrm{collatzIter}\;(j + S_j)\;N = S^j(N)$ (`collatzIter_syracuseCollatzSteps`):
1. **Compressed landmark**:
   $$\log\bigl(\mathrm{compIter}\;S_j\;N\bigr) - \log N + S_j \frac{\log(4/3)}{2} \;=\; \frac{\log 3}{2}\bigl(2j - S_j\bigr) + \Delta_j(N) \;=\; \frac{\log 3}{2}\sqrt{2\log X}\cdot W_X^{\mathrm{syr}}(j/\log X; N) + \Delta_j(N),$$
   so normalizing by $\frac{\log 3}{2}\sqrt{\log X}$ yields **$B_X^{\mathrm{comp}}(S_j / \log X; N) = \sqrt{2}\, W_X^{\mathrm{syr}}(j / \log X; N) + O(\Delta_j / \sqrt{\log X})$**! At $r \approx t_T \log X$, $j \approx \frac{t_T}{2}\log X$, so $\mathrm{Var}(\sqrt{2}\,W_X^{\mathrm{syr}}(t_T/2)) = 2 \cdot (t_T / 2) = t_T$ — **exact standard Brownian motion on $[0, c_T]$!**
2. **Standard Collatz landmark**:
   $$\log\bigl(\mathrm{collatzIter}\;(j + S_j)\;N\bigr) - \log N + (j + S_j)\frac{\log(4/3)}{3} \;=\; \frac{\log 6}{3}\bigl(2j - S_j\bigr) + \Delta_j(N),$$
   so normalizing by $\frac{\sqrt{2}\log 6}{3\sqrt{3}}\sqrt{\log X}$ yields **$B_X^{\mathrm{col}}((j + S_j)/\log X; N) = \sqrt{3}\, W_X^{\mathrm{syr}}(j / \log X; N) + O(\Delta_j / \sqrt{\log X})$**! At $r \approx t_C \log X$, $j \approx \frac{t_C}{3}\log X$, so $\mathrm{Var}(\sqrt{3}\,W_X^{\mathrm{syr}}(t_C/3)) = 3 \cdot (t_C / 3) = t_C$ — **exact standard Brownian motion on $[0, c_C]$!**

*(Empirically verified in `experiments/REPORT.md` §11.26 `[P4]` at $X = 2^{50}$: `compIter` at $c_T = 4.0$ yields $KS(\max) = 0.06910$, $KS(-\min) = 0.06915$; `collatzIter` at $c_C = 6.0$ yields $KS(\max) = 0.06889$, $KS(-\min) = 0.06713$, $KS(\sup |B|) = 0.04626$.)*

---

## 2. Tier 1 — Quantitative Finite-Dimensional Brownian Motion Convergence ($O_t((\log X)^{-1/2})$)

### 2.1 Exact Product Factorization of `syrProcessLaw`

Recall from `CollatzMultiBlockTV.lean` lines 2734–2740:
```lean
noncomputable def syrProcessExp : List ℕ → (List ℕ → ℝ) → ℝ
  | [], f => f []
  | d :: ds, f => syrSumExp d (fun s => syrProcessExp ds (fun rest => f (s :: rest)))
```
**Lemma 2.1 (`syrProcessLaw_rect`)**: For every `ds : List ℕ` and every list of predicates `Ps : List (ℕ → Prop)` of the same length,
$$\mathrm{syrProcessLaw}\;ds\;\bigl(xs \mapsto \mathrm{List.Forall}_2\;(\lambda P\;x \Rightarrow P\;x)\;Ps\;xs\bigr) \;=\; \prod_{i} \mathrm{syrSumLaw}\;ds[i]\;Ps[i].$$
*Proof (10 lines, induction on `ds`)*: For `d :: ds` and `P :: Ps`, the inner `syrProcessExp ds` equals `if P s then p_rest else 0` by IH, so `syrSumExp d (fun s => if P s then p_rest else 0) = p_rest * syrSumLaw d P` by `syrSumExp_mul_const` (exact `sSup` scaling for nonneg constants $p_{\mathrm{rest}} \ge 0$). $\blacksquare$

### 2.2 Theorem 2.2 (`donsker_fin_dim_clt`)

**Theorem 2.2 (Quantitative Finite-Dimensional Brownian Motion CLT on `oddIcc X`)**:
For every $K \ge 1$ and every strictly increasing time vector $t : \mathrm{Fin}\,K \to \mathbb{R}$ with $0 < t_0 < t_1 < \dots < t_{K-1} < \frac{1}{\log(4/3)}$ (writing $t_{-1} := 0$ and $B_X^{\mathrm{syr}}(0; N) := 0$), there exists $C_t > 0$ such that for **all** $X \ge 2$ and **all** $a : \mathrm{Fin}\,K \to \mathbb{R}$:
$$\left|\mathrm{probOddIcc}\;X\!\left(N \mapsto \forall r : \mathrm{Fin}\,K,\; \frac{B_X^{\mathrm{syr}}(t_r; N) - B_X^{\mathrm{syr}}(t_{r-1}; N)}{\sqrt{t_r - t_{r-1}}} \le a_r\right) - \prod_{r : \mathrm{Fin}\,K} \Phi(a_r)\right| \;\le\; \frac{C_t}{\sqrt{\log X}}.$$
*(And identically for $W_X^{\mathrm{syr}}$ on both `dyadicOddMod3 X m₀ Z₀` and `oddIcc X`, as well as on `2^u 3^v`-arithmetic progressions via `probApIcc`.)*

*Complete Proof Blueprint*:
1. **Linearization**: By Lemma 1.1 (`probOddIcc_log_orbit_approx` with $A = 1$), outside probability $O_t((\log X)^{-1})$, $|(B_X^{\mathrm{syr}}(t_r) - B_X^{\mathrm{syr}}(t_{r-1})) - (W_X^{\mathrm{syr}}(t_r) - W_X^{\mathrm{syr}}(t_{r-1}))| \le \eta_X := O_t(X^{-\varepsilon_t/4})$. Since $\Phi$ is $1$-Lipschitz, shifting every $a_r$ by $\pm \eta_X / \sqrt{t_r - t_{r-1}}$ alters $\prod_r \Phi(a_r)$ by at most $K \cdot O_t(X^{-\varepsilon_t / 4}) \le O_t((\log X)^{-1})$.
2. **Dyadic-to-`oddIcc` shell lift at fixed `ds := donskerIncrements t X`**:
   Pick $c' \in (t_{K-1}, \frac{1}{\log(4/3)})$ and $K_{\mathrm{sh}} := \lfloor \log\log X / \log 2 \rfloor + 1$ shells (`X_k = X / 2^k`, core error $\le 4 / \log X$).
   On every shell $k < K_{\mathrm{sh}}$, $\log X_k \ge (1 - \eta/2)\log X$, so applying `tv_donsker_increments` ($A = 1$, $\rho := \min(\frac{2}{5}\mathrm{tvBeta}, \frac{1}{2} g_{\min})$) directly to the **same** list `ds := donskerIncrements t X` couples the empirical increment vector `syracuseIncrements ds N` on `dyadicOddMod3 X_k 0 0` to `syrProcessLaw ds` with TV error $\le K \cdot C_{\mathrm{dyn}} \cdot (\frac{\varepsilon'}{2}\log X_k)^{-1} = O_t((\log X)^{-1})$.
   By `probOddIcc_sub_le_of_dyadic`, the same $O_t((\log X)^{-1})$ TV bound holds on `oddIcc X`!
3. **Product factorization + 1D Negative-Binomial Berry–Esseen + Uniform Scale-Lipschitz**:
   For each $r$, the condition $\frac{2 d_r - S^{(r)}}{\sqrt{2(t_r - t_{r-1})\log X}} \le a_r$ rewrites as $2 d_r - S^{(r)} \le \tilde{a}_r \sqrt{2 d_r}$ with $\tilde{a}_r := a_r \sqrt{\frac{(t_r - t_{r-1})\log X}{d_r}}$.
   - By Lemma 2.1, $\mathrm{syrProcessLaw}\;ds\;(\forall r, 2 d_r - S^{(r)} \le \tilde{a}_r \sqrt{2 d_r}) = \prod_{r=0}^{K-1} \mathrm{syrSumLaw}\;d_r\;(S \mapsto 2 d_r - S \le \tilde{a}_r\sqrt{2 d_r})$.
   - By `CollatzCLT.syrSumLaw_berry_esseen` (symmetry $2 d_r - S \le u\sqrt{2 d_r} \iff S \ge 2 d_r - u\sqrt{2 d_r}$), each factor differs from $\Phi(\tilde{a}_r)$ by $\le \frac{C_{\mathrm{BE}}}{\sqrt{d_r}} = O_t((\log X)^{-1/2})$.
   - Since $|d_r - (t_r - t_{r-1})\log X| \le 1$, the ratio $\alpha_r := \max\!\bigl(\sqrt{\frac{(t_r - t_{r-1})\log X}{d_r}}, \sqrt{\frac{d_r}{(t_r - t_{r-1})\log X}}\bigr)$ satisfies $1 \le \alpha_r \le 1 + O_t((\log X)^{-1})$. By **`CollatzCLT.gaussianCDF_scale_lipschitz`**, $|\Phi(\tilde{a}_r) - \Phi(a_r)| \le \alpha_r - 1 = O_t((\log X)^{-1})$ **uniformly over ALL $a_r \in \mathbb{R}$**!
   - Product telescoping ($p_r, q_r \in [0, 1] \implies |\prod p_r - \prod q_r| \le \sum |p_r - q_r|$) gives total error $\le \frac{C_t}{\sqrt{\log X}}$. $\blacksquare$

---

## 3. Tier 2 — Unconditional Exponential Modulus-of-Continuity Tightness & Diffusive FLLN Envelope

### 3.1 Tuple-Level `2`-Adic CRT Coupling (`tv_tuple_base_dyadicOddMod3`)

For any $m \ge 1$ and any predicate $P : \mathrm{List}\,\mathbb{N} \to \mathrm{Prop}$ on valuation tuples, define the pure-order `sSup` i.i.d. $\mathrm{Geom}(1/2)^{\otimes m}$ law (zero `MeasureTheory`, zero `tsum`):
$$\mathrm{syrTupleLawTrunc}\;m\;P\;L \;:=\; \sum_{S = 0}^{L - 1} \sum_{\substack{u : \mathrm{Fin}\,m \to \mathrm{Fin}\,S \\ \sum_i (u_i + 1) = S \\ P(\mathrm{List.ofFn}(u_i + 1))}} 2^{-S}, \qquad \mathrm{syrTupleLaw}\;m\;P \;:=\; \sup_{L \in \mathbb{N}} \mathrm{syrTupleLawTrunc}\;m\;P\;L.$$

**Theorem 3.1 (`tv_tuple_base_dyadicOddMod3`)**:
For every $Y, m, m' \in \mathbb{N}$ with $400 \le \log Y$, $1 \le m \le \lfloor \frac{1}{5} \frac{\log Y}{\log 2} \rfloor$, $m' \le \lfloor \sqrt{\log Y} \rfloor$, every $Z' \in \mathbb{Z}/3^{m'}\mathbb{Z}$, and **every** tuple predicate $P : \mathrm{List}\,\mathbb{N} \to \mathrm{Prop}$:
$$\Bigl|\mathrm{probDyadicOddMod3}\;Y\;m'\;Z'\;\bigl(N \mapsto P(\mathrm{syracuseVals}\;m\;N)\bigr) - \mathrm{syrTupleLaw}\;m\;P\Bigr| \;\le\; 34 \, Y^{-1/100}.$$

*Proof (~80 lines, exact mirror of `CollatzMultiBlockTV.tv_base_dyadicOddMod3`)*:
Set $S_{\max} := \lfloor \frac{3}{5} \frac{\log Y}{\log 2} \rfloor$.
- **Head ($S \le S_{\max}$)**: For each fixed sum $S \le S_{\max}$ and each tuple $u \in U_S := \{u : \mathrm{Fin}\,m \to \mathrm{Fin}\,S \mid \sum(u_i+1) = S\}$ satisfying $P(\mathrm{asOf}\;u)$, the exact `2`-adic + `3`-adic CRT count in `TaoShiftedMixing.lean` (lines 4299–4329, using `exists_unique_mod_of_syracuseVals` + `exists_unique_mod_two_pow_mul_three_pow` + `card_Ioc_dyadic_mod_two_mul_approx`) gives
  $$\left|\#\{N \in I_{\mathrm{odd}}(Y; Z', m') : \mathrm{syracuseVals}\;m\;N = \mathrm{asOf}\;u\} - \frac{Y}{4 \cdot 3^{m'} \cdot 2^S}\right| \;\le\; 1.$$
  Summing over $\{u \in U_S : P(\mathrm{asOf}\;u)\}$ (cardinality $\le |U_S| = 2^S \cdot \mathrm{syrSumProb}\;m\;S$) and dividing by $|I_{\mathrm{odd}}(Y; Z', m')| = \frac{Y}{4 \cdot 3^{m'}} + O(1)$ gives error $\le \sum_{S \le S_{\max}} 16\,\mathrm{syrSumProb}(m, S)\,\frac{3^{m'} 2^S}{Y} \le 16\,\frac{3^{m'} 2^{S_{\max}}}{Y} \le 16\,Y^{-1/100}$ (since $3^{m'} \le Y^{1/10}$ and $2^{S_{\max}} \le Y^{3/5}$).
- **Tail ($S > S_{\max}$)**: Both empirical and i.i.d. tail probabilities of `(syracuseVals m N).sum > S_max` are bounded via `tv_base_dyadicOddMod3` and `tail_four_thirds_le_rpow_neg_hundredth` by $\le 18\,Y^{-1/100}$. Total $\le 34\,Y^{-1/100}$. $\blacksquare$

### 3.2 Finite-Sum Etemadi Maximal Inequality on `syrTupleLaw`

**Theorem 3.2 (`syrTupleLaw_etemadi_maximal`)**:
For every $m \ge 1$ and every $\lambda > 0$:
$$\mathrm{syrTupleLaw}\;m\;\Bigl(u \mapsto \exists j \le m,\; \bigl|2j - (u.\mathrm{take}\;j).\mathrm{sum}\bigr| \ge 3\lambda\Bigr) \;\le\; 3 \cdot \max_{1 \le j \le m} \mathrm{syrSumLaw}\;j\;\bigl(S \mapsto |2j - S| \ge \lambda\bigr).$$
Combined with our already-proved `syrSumLaw_two_sided_chernoff` ($\mathrm{syrSumLaw}\;j\;(|2j - S| \ge \lambda) \le 2\exp(-\min(\frac{\lambda^2}{12 j}, \frac{\lambda}{6}))$), for **every** $\Lambda > 0$:
$$\mathrm{syrTupleLaw}\;m\;\Bigl(u \mapsto \exists j \le m,\; \bigl|2j - (u.\mathrm{take}\;j).\mathrm{sum}\bigr| \ge \Lambda\Bigr) \;\le\; 6 \exp\!\left(-\min\!\left(\frac{\Lambda^2}{108 m},\; \frac{\Lambda}{18}\right)\right).$$

*Critical Normalization Detail (Verified Zero-Gap)*:
To avoid any truncation-mass loss when factoring on `Fin m → Fin R`:
- Fix any $R \ge L$ and define the **exact probability mass function** on `Fin R`:
  $$q_R(a) \;:=\; \frac{2^{-(a+1)}}{1 - 2^{-R}}, \qquad \sum_{a : \mathrm{Fin}\,R} q_R(a) = 1.$$
- On the product space `Fin m → Fin R`, the product weight $Q_R^{(m)}(u) := \prod_{i=0}^{m-1} q_R(u_i) = (1 - 2^{-R})^{-m}\,\mathrm{geomTupleWeight}(u)$ has total mass **identically $1$**, and dominates $\mathrm{geomTupleWeight}(u)$ pointwise.
- Define disjoint first-exit events $A_k(u) := (|D_k(u)| \ge 3\lambda) \wedge (\forall j < k, |D_j(u)| < 3\lambda)$ for $k = 1, \dots, m$, where $D_j(u) := 2j - \sum_{i < j} (u_i + 1)$.
- Pointwise: $\mathbf{1}_{\bigcup_{k=1}^m A_k} \le \mathbf{1}_{|D_m| \ge \lambda} + \sum_{k=1}^m \mathbf{1}_{A_k} \cdot \mathbf{1}_{|D_m - D_k| \ge \lambda}$ (by triangle inequality $|D_m - D_k| \ge |D_k| - |D_m| > 2\lambda \ge \lambda$ when $|D_m| < \lambda$).
- By exact `Fintype.sum_equiv` splitting `Fin m ≃ Fin k ⊕ Fin (m - k)`:
  $$\sum_{u} Q_R^{(m)}(u)\,\mathbf{1}_{A_k}(u)\,\mathbf{1}_{|D_m - D_k| \ge \lambda}(u) \;=\; \left(\sum_{u_1} Q_R^{(k)}(u_1)\,\mathbf{1}_{A_k}(u_1)\right) \cdot \left(\sum_{u_2} Q_R^{(m-k)}(u_2)\,\mathbf{1}_{|D_{m-k}(u_2)| \ge \lambda}\right).$$
- Summing over disjoint $A_k$: since $\sum_{u_2} Q_R^{(m-k)}(u_2) = 1$, $\sum_{k=1}^m \sum_{u_1} Q_R^{(k)}(u_1)\mathbf{1}_{A_k}(u_1) = \sum_{k=1}^m \sum_u Q_R^{(m)}(u)\mathbf{1}_{A_k}(u) \le 1$!
- Every factor $\sum_{u_2} Q_R^{(j)}(u_2)\mathbf{1}_{|D_j(u_2)| \ge \lambda} \le (1 - 2^{-R})^{-m}\,\mathrm{syrSumLaw}\;j\;(|2j - S| \ge \lambda) \le (1 - 2^{-R})^{-m} M$.
- Hence for ALL $R \ge L$: $\mathrm{syrTupleLawTrunc}\;m\;E_{\max}\;L \le (1 - 2^{-R})^{-m} \cdot 3M$. Letting $R \to \infty$ (via `tendsto_pow_atTop_nhds_zero_of_lt_one`) gives $\mathrm{syrTupleLawTrunc}\;m\;E_{\max}\;L \le 3M$, and taking `csSup_le` over $L$ yields $\mathrm{syrTupleLaw}\;m\;E_{\max} \le 3M$! $\blacksquare$

### 3.3 Theorem 3.3 ($K$-Uniform Exponential Modulus-of-Continuity Tightness)

**Theorem 3.3 (`collatz_donsker_tightness`)**:
Fix $0 < c < \frac{1}{\log(4/3)}$ and $A \ge 1$. Let $\varepsilon_c := 1 - c\log(4/3) > 0$ and $K_{\min}(c) := \lceil \frac{10 c \log 2}{\varepsilon_c} \rceil + 2$. There exists a **`K`-independent** constant $C_{A, c} > 0$ such that for **every** $X \ge 2$, **every** $K \ge K_{\min}(c)$, and **every** $\delta > 0$:
$$\mathrm{probOddIcc}\;X\!\left(N \mapsto \exists i \le \lfloor c\log X \rfloor,\; \exists j \le \lfloor c\log X \rfloor,\; |i - j| \le \left\lfloor \frac{c}{K}\log X \right\rfloor \;\wedge\; \left|W_X^{\mathrm{syr}}(i/\log X; N) - W_X^{\mathrm{syr}}(j/\log X; N)\right| > \delta\right)$$
$$\le\; 6 K \exp\!\left(-\min\!\left(\frac{K \delta^2}{972 c},\; \frac{\delta \sqrt{2 \log X}}{54}\right)\right) \;+\; C_{A, c}\, K\, (\log X)^{-A}.$$
*(And identically with $B_X^{\mathrm{syr}}$ in place of $W_X^{\mathrm{syr}}$ whenever $\delta \ge X^{-\varepsilon_c / 8}$, since $\sup |B_X^{\mathrm{syr}} - W_X^{\mathrm{syr}}| \le O(X^{-\varepsilon_c / 4})$ outside $O_A((\log X)^{-A})$!)*

*Complete Proof Blueprint (With the Universal $K$-Independent $\rho_0$ Trick)*:
1. Partition $[0, \lfloor c\log X \rfloor]$ into $K$ intervals $[m_{r-1}, m_r]$ with $m_r := \lfloor \frac{r c}{K} \log X \rfloor$ ($0 \le r \le K$), of lengths $d_r := m_r - m_{r-1} \le \frac{c}{K}\log X + 1$.
2. **Deterministic $3\times$ sliding-window reduction**: Whenever $0 \le i \le j \le m_K$ satisfy $j - i \le \lfloor \frac{c}{K}\log X \rfloor$, either $i, j$ lie in the same cell $[m_{r-1}, m_r]$ or in adjacent cells $[m_{r-1}, m_r], [m_r, m_{r+1}]$; by the triangle inequality,
   $$|W_X^{\mathrm{syr}}(j/\log X) - W_X^{\mathrm{syr}}(i/\log X)| > \delta \;\Longrightarrow\; \exists r \in \{1, \dots, K\},\; \exists \ell \le d_r,\; \bigl|2\ell - (\mathrm{syracuseVals}\;\ell\;(S^{m_{r-1}} N)).\mathrm{sum}\bigr| > \frac{\delta}{3}\sqrt{2\log X}.$$
   Apply union bound over $r = 1, \dots, K$.
3. **Single-cell bound with `K`-INDEPENDENT $\rho_0 := \min\bigl(\frac{2}{5}\mathrm{tvBeta},\, \frac{1}{12\log 2}\bigr)$** on `dyadicOddMod3 X_k 0 0` ($X_k = X / 2^k$, $k < K_{\mathrm{sh}}$):
   - **Early cells ($m_r \le \lfloor \frac{1}{5}\frac{\log X_k}{\log 2} \rfloor$)**: Apply `tv_tuple_base_dyadicOddMod3` **directly at $X_k$** to the prefix of length $m_r$! Under i.i.d. $\mathrm{Geom}(1/2)^{\otimes m_r}$, the sub-tuple on $[m_{r-1}, m_r)$ has exact law $\mathrm{syrTupleLaw}\;d_r$ (by `Fintype.sum_equiv` projection!), so Theorem 3.2 gives probability $\le 6\exp(-\min(\frac{\Lambda^2}{108 d_r}, \frac{\Lambda}{18})) + 34 X_k^{-1/100}$ where $\Lambda := \frac{\delta}{3}\sqrt{2\log X}$ and $\frac{\Lambda^2}{108 d_r} \ge \frac{2\delta^2 \log X}{972 (c/K)\log X} \approx \frac{K \delta^2}{486 c}$ (use $972 c$ to cleanly absorb $+1$ in $d_r$!).
   - **Later cells ($m_r > \lfloor \frac{1}{5}\frac{\log X_k}{\log 2} \rfloor$)**: Since $K \ge K_{\min}(c)$, we have $d_r \le \frac{\varepsilon_c}{10\log 2}\log X + 1 \le \frac{1}{10\log 2}\log X_k$, hence **$m_{r-1} = m_r - d_r \ge \frac{1}{12\log 2}\log X_k \ge \rho_0 \log X_k$** (100% independent of $K$!).
     Call `dynamic_pushforward_transfer_general A hA hρ₀` ONCE at step $m_{r-1}$ with $L_{\mathrm{cur}} := \frac{\varepsilon'}{2}\log X_k$, $v \equiv 0$, and terminal event $G_r(M) := (\exists \ell \le d_r, |2\ell - S_\ell(M)| > \Lambda)$.
     For every pushed-forward scale $Y$ with $\log Y \ge L_{\mathrm{cur}}$, we have $d_r \le \frac{\varepsilon'}{5\log 2}\log X_k \le \lfloor \frac{1}{5}\frac{\log Y}{\log 2} \rfloor$, so Theorem 3.1 (`tv_tuple_base_dyadicOddMod3`) + Theorem 3.2 (`syrTupleLaw_etemadi_maximal`) uniformly bound
     $$\mathrm{probDyadicOddMod3}\;Y\;m'\;Z'\;G_r \;\le\; 6\exp\!\left(-\min\!\left(\frac{\Lambda^2}{108 d_r},\; \frac{\Lambda}{18}\right)\right) + 34\,Y^{-1/100}.$$
     Transferring back to $X_k$ adds $C_{\mathrm{dyn}}(A, \rho_0) \cdot L_{\mathrm{cur}}^{-A} = O_{A, c}((\log X)^{-A})$ (with **`K`-independent** $C_{\mathrm{dyn}}$!).
4. Lift from `dyadicOddMod3 X_k 0 0` to `oddIcc X` via `probOddIcc_sub_le_of_dyadic` ($K_{\mathrm{sh}} = \lfloor A\log\log X/\log 2 \rfloor + 1$ shells). $\blacksquare$

### 3.4 Corollary 3.4 (Diffusive-Scale Uniform FLLN Envelope)

**Corollary 3.4 (`collatz_diffusive_flln_envelope`)**:
1. **Explicit Sub-Gaussian Supremum Tail**: For every $0 < c < \frac{1}{\log(4/3)}$ and $A \ge 1$, taking $K = K_{\min}(c)$ in Theorem 3.3 (and combining with `syrSumLaw_two_sided_chernoff` on the $K_{\min}(c)$ grid points!), there exist $C_{A, c}, c_1 > 0$ such that for all $X \ge 2$ and all $z > 0$:
   $$\mathrm{probOddIcc}\;X\!\left(N \mapsto \exists j \le \lfloor c\log X \rfloor,\; \bigl|\log(S^j(N)) - \log N + j\log(4/3)\bigr| > z\sqrt{\log X}\right) \;\le\; C_{A, c}\Bigl(\exp\!\bigl(-c_1\min(z^2, z\sqrt{\log X})\bigr) + (\log X)^{-A}\Bigr).$$
2. **Natural-Density-One Diffusive Envelope**: For every $0 < c < \frac{1}{\log(4/3)}$ and every diverging $\omega : \mathbb{N} \to \mathbb{R}$ ($\omega(n) \to \infty$), natural density $1$ of odd integers $N$ (and likewise all integers $n \in [1, X]$ for `compIter` and `collatzIter`) satisfy:
   $$\forall j \le \lfloor c\log N \rfloor,\qquad \bigl|\log(S^j(N)) - \log N + j\log(4/3)\bigr| \;\le\; \omega(N)\sqrt{\log N}.$$
   *(Upgrades `TaoFLLN`'s linear-scale $\pm \delta \log N$ deviation all the way down to the sharp diffusive $\pm \omega(N)\sqrt{\log N}$ Brownian scale!)*

---

## 4. Tier 3 — Zero-Smoothing Functional Invariance Principle & Exact Reflection Laws

### 4.1 Simple Symmetric Random Walk (`ssrw`) Infrastructure on `Fin N → Bool`

Define for $N \in \mathbb{N}$ and $w : \mathrm{Fin}\,N \to \mathbb{Bool}$:
- Step $\varepsilon(b) := \mathrm{if}\;b\;\mathrm{then}\;(1 : \mathbb{Z})\;\mathrm{else}\;(-1)$,
- Walk position $W_k(w) := \sum_{i : \mathrm{Fin}\,N,\, i.val < k} \varepsilon(w(i)) \in \mathbb{Z}$ ($0 \le k \le N$),
- Exact uniform probability on `Fin N → Bool`:
  $$\mathrm{ssrwProb}\;N\;E \;:=\; \frac{\#\{w : \mathrm{Fin}\,N \to \mathrm{Bool} \mid E(w)\}}{2^N}, \qquad \mathrm{ssrwExp}\;N\;f \;:=\; 2^{-N} \sum_{w : \mathrm{Fin}\,N \to \mathrm{Bool}} f(w).$$
- **Exact Variance Match**: For block length $2d$, $\mathbb{E}[W_{2d}] = 0$ and $\mathrm{Var}(W_{2d}) = 2d = \mathrm{Var}(2d - S_d)$ identically — **zero scale factor discrepancy!**

**Lemma 4.1 (`ssrw_hoeffding` & `ssrw_etemadi_maximal`)**:
1. Using $\cosh \theta \le e^{\theta^2 / 2}$ (proved in 10 lines by termwise comparison $\frac{\theta^{2j}}{(2j)!} \le \frac{(\theta^2/2)^j}{j!}$ via $2^j j! \le (2j)!$), $\mathrm{ssrwExp}\;N\;(\lambda w \Rightarrow e^{\theta W_N(w)}) = (\cosh \theta)^N \le e^{N \theta^2 / 2}$, yielding **Hoeffding's tail**:
   $$\forall \lambda \ge 0,\qquad \mathrm{ssrwProb}\;N\;(w \mapsto |W_N(w)| \ge \lambda) \;\le\; 2\exp\!\left(-\frac{\lambda^2}{2 N}\right).$$
2. Identical 25-line Etemadi proof on `Fin N → Bool` yields:
   $$\forall \Lambda \ge 0,\qquad \mathrm{ssrwProb}\;N\;\bigl(w \mapsto \exists k \le N,\; |W_k(w)| \ge \Lambda\bigr) \;\le\; 6\exp\!\left(-\frac{\Lambda^2}{18 N}\right).$$

**Theorem 4.2 (`ssrw_berry_esseen` — Elementary 1D De Moivre–Laplace Berry–Esseen, ~160 lines)**:
There exists an explicit constant $C_{\mathrm{B}} > 0$ such that for **all** $N \ge 1$ and **all** $t \in \mathbb{R}$:
$$\left|\mathrm{ssrwProb}\;N\!\left(w \mapsto (W_N(w) : \mathbb{R}) \le t\sqrt{N}\right) - \Phi(t)\right| \;\le\; \frac{C_{\mathrm{B}}}{\sqrt{N}},$$
and identically for strict inequality `<` (since $\Phi$ is continuous and $W_N$ takes discrete values).

*Proof Blueprint (Zero `MeasureTheory`, Zero Stirling)*:
1. Exact count: $\#\{w : \mathrm{Fin}\,N \to \mathrm{Bool} \mid W_N(w) = 2k - N\} = \binom{N}{k}$ via bijection to `Finset.powersetCard k Finset.univ`.
2. Peak value at $k_0 = \lfloor N / 2 \rfloor$: by Wallis's product inequalities (from `Real.tendsto_prod_pi_div_two` or monotone Wallis ratios, reusing the exact Wallis lemma pattern from `CollatzCLT.lean`),
   $$\left|\binom{N}{k_0} 2^{-N} - \frac{2}{\sqrt{2\pi N}}\right| \;\le\; \frac{C_0}{N^{3/2}}.$$
3. Ratio telescoping on $|2k - N| \le N^{3/5}$: $\frac{\binom{N}{k+1}}{\binom{N}{k}} = \frac{N - k}{k + 1}$ gives via $|\log(1 + u) - (u - u^2/2)| \le |u|^3$ that $\binom{N}{k} 2^{-N} = \frac{2}{\sqrt{N}}\phi(x_k)\bigl(1 + O(N^{-1/2}(1 + |x_k|^3))\bigr)$ ($x_k = (2k - N)/\sqrt{N}$).
4. Midpoint MVT Riemann comparison on bins $[x_k - 1/\sqrt{N}, x_k + 1/\sqrt{N}]$ (`hasDerivAt_gaussianCDF`) + Hoeffding tail $2 e^{-N^{1/5}/2} = O(N^{-1/2})$ outside $|x_k| \le N^{1/10}$ yields global error $\le C_{\mathrm{B}} / \sqrt{N}$. $\blacksquare$

### 4.2 Exact Zero-Smoothing Single-Interval Lindeberg Coordinate Swap

Define the coordinatewise interval predicate property on `E : List ℝ → Prop` of fixed length $K$:
```lean
def IsCoordInterval (K : ℕ) (E : List ℝ → Prop) : Prop :=
  ∀ (pre suf : List ℝ), pre.length + 1 + suf.length = K →
    ∃ (S_int : ℝ → Prop),
      (∀ x : ℝ, E (pre ++ x :: suf) ↔ S_int x) ∧
      ( (∀ x, ¬ S_int x) ∨ (∀ x, S_int x) ∨
        (∃ u : ℝ, (∀ x, S_int x ↔ x ≤ u) ∨ (∀ x, S_int x ↔ x < u)) ∨
        (∃ ℓ : ℝ, (∀ x, S_int x ↔ ℓ ≤ x) ∨ (∀ x, S_int x ↔ ℓ < x)) ∨
        (∃ ℓ u : ℝ,
          (∀ x, S_int x ↔ ℓ ≤ x ∧ x ≤ u) ∨ (∀ x, S_int x ↔ ℓ ≤ x ∧ x < u) ∨
          (∀ x, S_int x ↔ ℓ < x ∧ x ≤ u) ∨ (∀ x, S_int x ↔ ℓ < x ∧ x < u)) )
```

**Lemma 4.3 (All Four Extremal Events Are `IsCoordInterval K`)**:
Write $P_j(xs) := \sum_{i < j} xs[i]$ ($1 \le j \le K$) for the cumulative sums of a list $xs$ of length $K$. Fix any decomposition $xs = \mathrm{pre} \mathbin{++} [x] \mathbin{++} \mathrm{suf}$ with $|\mathrm{pre}| = r < K$:
- Prefix sums $P_j$ for $1 \le j \le r$ do **not** depend on $x$; if any violates the constraint, the slice is identically `False` ($\emptyset$).
- Prefix sums $P_j$ for $r < j \le K$ have the **exact affine shift form** $P_j(xs) = x + c_j(\mathrm{pre}, \mathrm{suf})$ with coefficient $+1$ on $x$!
Therefore:
1. **Running Maximum** $E_{\max}(a) := (\forall j \in \{1,\dots,K\},\; P_j(xs) \le a)$: slice is $\emptyset$ or $(-\infty, u_r]$ where $u_r = \min_{r < j \le K}(a - c_j)$. **(Single half-line!)**
2. **Running Minimum** $E_{\min}(b) := (\forall j \in \{1,\dots,K\},\; P_j(xs) \ge -b)$: slice is $\emptyset$ or $[\ell_r, \infty)$ where $\ell_r = \max_{r < j \le K}(-b - c_j)$. **(Single half-line!)**
3. **Joint `(Max, Endpoint)`** $E_{\max,\mathrm{end}}(a, b) := (\forall j \in \{1,\dots,K\},\; P_j(xs) < a) \wedge (P_K(xs) \le b)$: slice is $\emptyset$, $(-\infty, u_1)$, or $(-\infty, u_2]$ (minimum of strict and non-strict upper bounds). **(Single half-line!)**
4. **Joint `(Max, Min)` / Two-Sided Supremum** $E_{\mathrm{two}}(a, b) := (\forall j \in \{1,\dots,K\},\; -b \le P_j(xs) \le a)$: slice is $\emptyset$ (if $\ell_r > u_r$) or $[\ell_r, u_r]$. **(Single closed interval!)**

*(Verified empirically in `experiments/REPORT.md` §11.26 `[P3]` with **`0 / 800,000` mismatches** for both 1-sided and 2-sided constraints!)*

**Theorem 4.4 (`lindeberg_coord_interval_swap` — Zero-Smoothing, Zero-Fubini Swap)**:
Let $K \ge 1$, $d \ge 1$, and let `E : List ℝ → Prop` satisfy `IsCoordInterval K E`. Write:
- `syrGridProb K d E := syrProcessLaw (List.replicate K d) (fun ss => E (ss.map (fun s => 2 * (d : ℝ) - (s : ℝ))))`,
- `ssrwGridProb K d E := ssrwProb (K * (2 * d)) (fun w => E ((List.finRange K).map (fun r => (W_block w r : ℝ))))`,
where `W_block w r` is the sum of the $r$-th block of $2d$ steps of `w : Fin (K * (2 * d)) → Bool`.
Then:
$$\bigl|\mathrm{syrGridProb}\;K\;d\;E - \mathrm{ssrwGridProb}\;K\;d\;E\bigr| \;\le\; 2 K \cdot \left(\frac{C_{\mathrm{BE}}}{\sqrt{d}} + \frac{C_{\mathrm{B}}}{\sqrt{2d}}\right).$$

*Complete Proof Blueprint (~60 lines — ZERO Infinite Fubini!)*:
Define for $k + m = K$ the hybrid expectation:
$$\mathrm{hybridExp}\;d\;k\;m\;f \;:=\; \mathrm{syrProcessExp}\;(\mathrm{List.replicate}\;k\;d)\;\Bigl(\lambda ss \Rightarrow \mathrm{ssrwExp}\;(m \cdot 2d)\;\bigl(\lambda w \Rightarrow f\bigl(ss.\mathrm{map}(2d - \cdot) \mathbin{++} \mathrm{blocks}(w)\bigr)\bigr)\Bigr).$$
- Notice $\mathrm{hybridExp}\;d\;K\;0\;\mathbf{1}_E = \mathrm{syrGridProb}\;K\;d\;E$ and $\mathrm{hybridExp}\;d\;0\;K\;\mathbf{1}_E = \mathrm{ssrwGridProb}\;K\;d\;E$!
- **One-step swap** ($k + 1 \to k$, $m \to m + 1$):
  1. By induction on the outer $k$ `syrSumExp d` layers (using the 5-line contraction $|\mathrm{syrSumExp}\;d\;g_1 - \mathrm{syrSumExp}\;d\;g_2| \le \sup_s |g_1(s) - g_2(s)|$!), fix `pre : List ℝ` of length $k$.
  2. Now compare `syrSumExp d (fun s => ssrwExp (m * 2 * d) (fun w => 1_E (pre ++ (2d - s) :: blocks w)))` against `ssrwExp (2 * d) (fun w_0 => ssrwExp (m * 2 * d) (fun w => 1_E (pre ++ W(w_0) :: blocks w)))`.
  3. **Finite-sum linearity of `syrSumExp`** (5 lines: `syrSumExp d (fun s => 2^{-(m·2d)} ∑_w h s w) = 2^{-(m·2d)} ∑_w syrSumExp d (fun s => h s w)`, because `w` ranges over a **FINITE** type `Fin (m * 2 * d) → Bool`!): pull the finite average over `w` OUTSIDE `syrSumExp d`!
  4. For each fixed `w`, `suf := blocks w` has length $m$, so `pre.length + 1 + suf.length = K`! By `IsCoordInterval K E`, `x ↦ E (pre ++ x :: suf)` is a single interval $S_{\mathrm{int}}$, whose 1D probability difference between $2d - S_d$ and $W_{2d}$ is bounded by 1D Berry–Esseen (`syrSumLaw_berry_esseen` + `ssrw_berry_esseen`) by $\le 2\bigl(\frac{C_{\mathrm{BE}}}{\sqrt{d}} + \frac{C_{\mathrm{B}}}{\sqrt{2d}}\bigr)$ (at most two endpoints $\ell, u$)!
  5. Averaging over the finite set `w` preserves the bound, and telescoping $k = K, K-1, \dots, 0$ multiplies by $K$. $\blacksquare$

### 4.3 André's Exact Discrete Reflection Bijection & Exact Iterated Two-Sided Reflection

**Theorem 4.5 (`ssrw_reflection_joint_max_endpoint` & `ssrw_reflection_max`)**:
For every $N \ge 1$, every integer $h \ge 0$, and every integer $b \le h$:
1. **Exact Joint `(Max, Endpoint)` Identity**:
   $$\mathrm{ssrwProb}\;N\;\Bigl(w \mapsto \bigl(\exists k \le N,\; W_k(w) \ge h\bigr) \;\wedge\; W_N(w) \le b\Bigr) \;=\; \mathrm{ssrwProb}\;N\;\bigl(w \mapsto W_N(w) \ge 2h - b\bigr).$$
2. **Exact Running Maximum Identity** ($h \ge 1$):
   $$\mathrm{ssrwProb}\;N\;\bigl(w \mapsto \forall k \le N,\; W_k(w) < h\bigr) \;=\; \mathrm{ssrwProb}\;N\;\bigl(w \mapsto -h \le W_N(w) \;\wedge\; W_N(w) < h\bigr).$$
3. **Exact Running Minimum Identity** ($h \ge 1$, via bit-flip involution $w \mapsto \neg w$):
   $$\mathrm{ssrwProb}\;N\;\bigl(w \mapsto \forall k \le N,\; W_k(w) > -h\bigr) \;=\; \mathrm{ssrwProb}\;N\;\bigl(w \mapsto -h \le W_N(w) \;\wedge\; W_N(w) < h\bigr).$$

*Proof (~45 lines)*:
Discrete IVT (`|W_{k+1} - W_k| = 1`, $W_0 = 0 \le h$) gives $(\exists k \le N, W_k(w) \ge h) \iff (\exists k \le N, W_k(w) = h)$. Let $\tau(w) := \mathrm{Nat.find}(\exists k \le N, W_k(w) = h)$ and define `reflect h w i := if i.val < τ w then w i else !(w i)`. Then $\tau(\mathrm{reflect}\;h\;w) = \tau(w)$ (identical prefix up to $\tau$), `reflect h (reflect h w) = w`, and $W_N(\mathrm{reflect}\;h\;w) = 2h - W_N(w)$. Thus `reflect h` gives an explicit `Finset.card_bij` between $\{w : \max W_k \ge h \wedge W_N \le b\}$ and $\{w' : W_N(w') \ge 2h - b\}$ (every such $w'$ satisfies $W_N(w') \ge h$ since $b \le h$). Part 2 follows by setting $b = h$, splitting $\{W_N \le h\} \sqcup \{W_N > h\}$, and using sign symmetry $\mathbb{P}(W_N > h) = \mathbb{P}(W_N < -h)$. $\blacksquare$

**Theorem 4.6 (`ssrw_two_sided_reflection` — Exact Finite Alternating Identity for $\max |W_k| < h$)**:
For every $N \ge 1$ and every integer $h \ge 1$:
$$\mathrm{ssrwProb}\;N\;\bigl(w \mapsto \forall k \le N,\; |W_k(w)| < h\bigr) \;=\; 1 + 2\sum_{r = 1}^{N} (-1)^r\,\mathrm{ssrwProb}\;N\;\bigl(w \mapsto \exists k \le N,\; W_k(w) \ge (2r - 1)h\bigr).$$

*Complete Proof Blueprint (~65 lines)*:
1. For $r \ge 1$, define $A_r^+(w)$ (resp. $A_r^-(w)$) recursively: $w$ attains an increasing sequence of times $0 \le \tau_1 < \tau_2 < \dots < \tau_r \le N$ with $W_{\tau_j}(w) = (-1)^{j-1} h$ (resp. $(-1)^j h$).
2. **Pointwise Alternating Identity**: For every $w$, let $m^+(w) := \max\{r \le N : A_r^+(w)\}$ (or $0$) and $m^-(w) := \max\{r \le N : A_r^-(w)\}$ (or $0$).
   - If $\max |W_k(w)| < h$: $m^+ = m^- = 0$, RHS $= 1$.
   - If $w$ hits $+h$ before $-h$: $m^+(w) = m \ge 1$ and $m^-(w) = m - 1$, so $1 + \sum_{r=1}^m (-1)^r + \sum_{r=1}^{m-1} (-1)^r = 0$ identically!
   - Symmetrically if $w$ hits $-h$ before $+h$.
3. **Iterated Reflection Bijection**: By 1-step induction on $r \ge 1$, reflecting after the first hit of $+h$ maps $A_r^+$ bijectively onto walks hitting $+h$ followed by $r - 1$ alternating hits of $+3h, +h, \dots$, which by shifting by $+2h$ (via reflecting at $+3h, +5h, \dots$) equals $\#\{w : \max_{k \le N} W_k(w) \ge (2r - 1)h\}$! By sign symmetry $\mathbb{P}(A_r^-) = \mathbb{P}(A_r^+)$. $\blacksquare$

**Definition 4.7 (Zero-`tsum` Brownian Two-Sided Supremum CDF `bmSupCDF`)**:
For $z > 0$ and $R \in \mathbb{N}$, define the finite alternating sum:
$$\mathrm{bmSupCDFTrunc}\;z\;R \;:=\; 1 + 4\sum_{r = 1}^{R} (-1)^r \bigl(1 - \Phi((2r - 1)z)\bigr).$$
Because $a_r(z) := 4(1 - \Phi((2r - 1)z))$ is strictly positive, strictly decreasing in $r$, and satisfies $a_r(z) \le 4\exp(-\frac{1}{2}(2r-1)^2 z^2) \to 0$:
- Odd sums `R = 2k + 1` are **monotone increasing** and bounded above by `1`;
- Even sums `R = 2k` are **monotone decreasing** and bounded below by `0`;
- Every odd sum $\le$ every even sum, and their gap is $a_{2k+1}(z) \le 4\exp(-\frac{1}{2}(4k+1)^2 z^2) \to 0$!
Define (with **zero `tsum`**!):
$$\mathrm{bmSupCDF}\;z \;:=\; \mathrm{if}\;0 < z\;\mathrm{then}\;\mathrm{sSup}\bigl(\mathrm{Set.range}\;(\lambda k : \mathbb{N} \Rightarrow \mathrm{bmSupCDFTrunc}\;z\;(2k + 1))\bigr)\;\mathrm{else}\;0.$$
By Theorem 4.6 + Theorem 4.2 + the alternating-tail bound $2\mathbb{P}(\max W_k \ge (2R+1)h) \le 4\exp(-\frac{(2R+1)^2 h^2}{2N})$, for every $z > 0$:
$$\lim_{N \to \infty} \mathrm{ssrwProb}\;N\;\bigl(w \mapsto \forall k \le N,\; |W_k(w)| \le z\sqrt{N}\bigr) \;=\; \mathrm{bmSupCDF}\;z,$$
and the 3-line union bound $\mathbb{P}(\max |W| < z_2\sqrt{N}) - \mathbb{P}(\max |W| < z_1\sqrt{N}) \le \mathbb{P}(z_1\sqrt{N} \le \max W < z_2\sqrt{N}) + \mathbb{P}(z_1\sqrt{N} \le -\min W < z_2\sqrt{N})$ gives **global $2$-Lipschitzness** of `bmSupCDF` on $[0, \infty)$:
$$\forall 0 \le z_1 \le z_2,\qquad 0 \;\le\; \mathrm{bmSupCDF}\;z_2 - \mathrm{bmSupCDF}\;z_1 \;\le\; 4\bigl(\Phi(z_2) - \Phi(z_1)\bigr) \;\le\; 2(z_2 - z_1).$$

### 4.4 Theorem 4.8 — Full Unconditional Functional Reflection Laws (Syracuse, Compressed, Standard)

**Theorem 4.8 (Unconditional Collatz Brownian Extremal Laws)**:
1. **Syracuse Running Max, Running Min, Joint Max-Endpoint, & Two-Sided Sup on `oddIcc X`**:
   For every $0 < c < \frac{1}{\log(4/3)}$:
   - (`syracuse_running_max_clt`): $\forall z \ge 0$,
     $$\mathrm{Filter.Tendsto}\;\Bigl(\lambda X \Rightarrow \mathrm{probOddIcc}\;X\;\bigl(N \mapsto \forall j \le \lfloor c\log X \rfloor,\; B_X^{\mathrm{syr}}(j/\log X; N) \le z\sqrt{c}\bigr)\Bigr)\;\mathrm{atTop}\;\bigl(\mathrm{nhds}(2\Phi(z) - 1)\bigr).$$
   - (`syracuse_running_min_clt`): $\forall z \ge 0$,
     $$\mathrm{Filter.Tendsto}\;\Bigl(\lambda X \Rightarrow \mathrm{probOddIcc}\;X\;\bigl(N \mapsto \forall j \le \lfloor c\log X \rfloor,\; B_X^{\mathrm{syr}}(j/\log X; N) \ge -z\sqrt{c}\bigr)\Bigr)\;\mathrm{atTop}\;\bigl(\mathrm{nhds}(2\Phi(z) - 1)\bigr).$$
   - (`syracuse_joint_max_endpoint_clt`): $\forall a \ge 0,\; \forall b \le a$,
     $$\mathrm{Filter.Tendsto}\;\Bigl(\lambda X \Rightarrow \mathrm{probOddIcc}\;X\;\bigl(N \mapsto (\exists j \le \lfloor c\log X \rfloor,\; B_X^{\mathrm{syr}}(j/\log X; N) \ge a\sqrt{c}) \wedge B_X^{\mathrm{syr}}(c; N) \le b\sqrt{c}\bigr)\Bigr)\;\mathrm{atTop}\;\bigl(\mathrm{nhds}(\Phi(b - 2a))\bigr).$$
   - (`syracuse_two_sided_sup_clt`): $\forall z \ge 0$,
     $$\mathrm{Filter.Tendsto}\;\Bigl(\lambda X \Rightarrow \mathrm{probOddIcc}\;X\;\bigl(N \mapsto \forall j \le \lfloor c\log X \rfloor,\; |B_X^{\mathrm{syr}}(j/\log X; N)| \le z\sqrt{c}\bigr)\Bigr)\;\mathrm{atTop}\;\bigl(\mathrm{nhds}(\mathrm{bmSupCDF}\;z)\bigr).$$

2. **Compressed Collatz & Standard Collatz Full-`[1, X]` Extremal Laws (`probIcc X`)**:
   - (`compressed_running_max_clt`, `compressed_running_min_clt`, `compressed_two_sided_sup_clt`): For every $0 < c_T < \frac{2}{\log(4/3)}$ and every $z \ge 0$, the exact same limits $2\Phi(z) - 1$, $2\Phi(z) - 1$, and $\mathrm{bmSupCDF}\;z$ hold for $B_X^{\mathrm{comp}}(r / \log X; n)$ over $0 \le r \le \lfloor c_T \log X \rfloor$ across **ALL positive integers $n \in [1, X]$ (`probIcc X`)**!
   - (`standard_running_max_clt`, `standard_running_min_clt`, `standard_two_sided_sup_clt`): For every $0 < c_C < \frac{3}{\log(4/3)}$ and every $z \ge 0$, the exact same limits $2\Phi(z) - 1$, $2\Phi(z) - 1$, and $\mathrm{bmSupCDF}\;z$ hold for $B_X^{\mathrm{col}}(r / \log X; n)$ over $0 \le r \le \lfloor c_C \log X \rfloor$ across **ALL positive integers $n \in [1, X]$ (`probIcc X`)**!

*Proof of the Syracuse-to-Compressed/Standard Transfer (Zero Extra Mixing Needed!)*:
Fix $0 < c_T < \frac{2}{\log(4/3)}$ (the Standard Collatz proof with $c_C < \frac{3}{\log(4/3)}$ is identical with factor $3$ in place of $2$) and let $c := c_T / 2 < \frac{1}{\log(4/3)}$. Given $\varepsilon > 0$, choose $c_+ \in (c, \frac{1}{\log(4/3)})$ and $\eta > 0$:
1. **Single-step valuation bound**: On `oddIcc X`, by Theorem 3.3 (or directly from $S_{j+1} - S_j = |2 - v_j + 2| \le |D_{j+1} - D_j| + 2$!), outside probability $O((\log X)^{-1})$, $\max_{0 \le j \le \lfloor c_+ \log X \rfloor} v_2(3 S^j(N) + 1) \le (\log X)^{1/4} = o(\sqrt{\log X})$.
   Hence between any two consecutive Syracuse landmarks $S_j(N) \le r < S_{j+1}(N)$, the compressed orbit `compIter r N` merely halves $r - S_j(N) < v_2(3 S^j(N) + 1)$ times, so:
   $$\bigl|B_X^{\mathrm{comp}}(r / \log X; N) - B_X^{\mathrm{comp}}(S_j(N) / \log X; N)\bigr| \;\le\; O\bigl((\log X)^{-1/4}\bigr) \to 0.$$
2. **Random horizon coupling**: By Corollary 3.4 (diffusive envelope!), outside probability $\le \varepsilon / 8$, the maximal index $J(N) := \max\{j : S_j(N) \le \lfloor c_T \log X \rfloor\}$ satisfies $|J(N) - \lfloor c \log X \rfloor| \le \omega_0 \sqrt{\log X} \le \lfloor \frac{c_+}{K}\log X \rfloor$ for every fixed $K$ once $X$ is large!
3. **Modulus of continuity on the boundary window $[\lfloor c\log X \rfloor - \Delta_K,\, \lfloor c\log X \rfloor + \Delta_K]$**:
   By Theorem 3.3 (Tier 2), the oscillation of $W_X^{\mathrm{syr}}$ over the boundary window $[c - c_+/K, c + c_+/K]$ exceeds $\delta$ with probability $\le 6\exp(-c_0 K \delta^2) + o(1) < \varepsilon / 8$!
   Combining Steps 1–3 with Lemma 1.2 gives:
   $$\left|\max_{0 \le r \le \lfloor c_T \log X \rfloor} B_X^{\mathrm{comp}}(r / \log X; N) - \sqrt{2}\max_{0 \le j \le \lfloor c\log X \rfloor} W_X^{\mathrm{syr}}(j / \log X; N)\right| \;\le\; \delta$$
   outside probability $\le \varepsilon / 3$! Since $\sqrt{2} \cdot \sqrt{c} = \sqrt{c_T}$, the Syracuse `oddIcc` reflection law transfers immediately to `compIter` (and identically `collatzIter`) on `oddIcc X`.
4. **`2^v`-shell lift to ALL `[1, X]` (`probIcc X`)**:
   Pick fixed $K_2$ with $2^{-K_2} < \varepsilon / 4$. For each fixed $v < K_2$ and $n = 2^v M$, the first $v$ steps strip $2^v$ (shifting both time and $\log n$ by $O(v) = O(1) = o(\sqrt{\log X})$!), so on `oddIcc (X / 2^v)`, the max/min/sup on $[0, \lfloor c_T \log X \rfloor]$ agrees with that of $M$ up to $O(v / \sqrt{\log X}) \to 0$. Applying `probIcc_sub_le_of_oddIcc_pow_two` finishes the lift to ALL $[1, X]$! $\blacksquare$

---

## 5. Honest Stress-Test, Edge Cases & Residual Barriers

To maintain 100% mathematical honesty, we record every boundary condition and residual limit checked during design:

1. **Exactness of the $c < \frac{1}{\log(4/3)}$ Horizon Barrier**:
   Every theorem holds on $[0, c]$ for **every** $0 < c < \frac{1}{\log(4/3)}$ (resp. $c_T < \frac{2}{\log(4/3)}$, $c_C < \frac{3}{\log(4/3)}$). At $c = \frac{1}{\log(4/3)}$, typical orbits have already reached $O(1)$ (the `1-4-2-1` cycle, empirically `hit1 = 36.74%` even at $c = 3.0, X = 2^{50}$ in §11.26 `[P1]`), where `log S^j(N)` freezes at $0$ instead of continuing downward — so the Brownian motion limit genuinely stops at the hitting horizon $c = \frac{1}{\log(4/3)}$ (which is precisely the Brownian hitting-time CLT we ALREADY proved up to $\varepsilon = 0$ in `Collatz/CollatzAlmostBoundedCLT.lean`!).
2. **Boundary $b = a$ in Joint `(Max, Endpoint)` Reflection Law**:
   In the mesh-refinement upper bound $\mathbb{P}(\max_{\mathrm{full}} \ge a, W \le b) \le \mathbb{P}(\max_{\mathrm{grid}} \ge a - \delta, W \le b) + \mathbb{P}(\Omega_K > \delta)$, when $b = a$ we have $b > a - \delta$, violating the reflection hypothesis $b' \le a'$. *Exact fix*: split $\{ \max_{\mathrm{grid}} \ge a - \delta, W \le b \} \subseteq \{ \max_{\mathrm{grid}} \ge a - \delta, W \le a - \delta \} \cup \{ a - \delta < W \le b \}$; the second event has probability $\le \Phi(b) - \Phi(a - \delta) + o(1) \le \delta + o(1)$! For the lower bound, $b \le a < a + \delta$ already satisfies $b \le a + \delta$. Zero gap!
3. **Why Tier 3 Uses Qualitative `Filter.Tendsto` Rather Than Quantitative Rate in $X$**:
   In `CollatzMultiBlockTV.tv_donsker_increments`, the constants $D_A(\rho), C_{\mathrm{dyn}}(A, \rho)$ depend on $\rho \le \frac{c}{2K}$ (via the block-length parameter in `TaoShiftedMixing`). Thus at fixed $K = K(\varepsilon)$, `tv_donsker_increments` applies 100% black-box with zero edits to `TaoShiftedMixing`/`CollatzMultiBlockTV`, giving unconditional `Filter.Tendsto` for Tier 3, while Tier 1 keeps the sharp quantitative rate $O_t((\log X)^{-1/2})$ and Tier 2 keeps the explicit $K$-uniform quantitative bound $6 K e^{-c_0 \min(K\delta^2/c, \delta\sqrt{\log X})} + C_{A, c} K (\log X)^{-A}$ (thanks to the $K$-independent $\rho_0$ trick!). Obtaining an explicit polynomial rate on Tier 3 (e.g., $O((\log X)^{-\alpha})$) would only require tracking the explicit polynomial dependence of $C_{\mathrm{dyn}}(A, \rho)$ on $\rho^{-1}$ in `TaoShiftedMixing` — strictly optional and unnecessary for the full Donsker invariance principle.
4. **Finite-`X` Discrete Overshoot Asymmetry (`[P2]`, `[P4]`)**:
   As discovered numerically in §11.26, finite-`m` KS distances show a clean $O(1/\sqrt{m})$ Spitzer overshoot (`+0.64/√m` for Syracuse max, `~2×` larger on `-min` due to skewness of $2 - \mathrm{Geom}(1/2)$, symmetric `+0.48/+0.55` on Compressed, and `-0.42/+0.51` sawtooth on Standard from $+ \log 3$ odd-step jumps). All of these are $O(1/\sqrt{\log X})$ effects automatically absorbed by the 1D Berry–Esseen term $O(K / \sqrt{d})$ and the $\pm \delta$ sandwich as $X \to \infty$.

---

## 6. Modular Lean 4 Formalization Plan (Zero Edits to Existing Files)

All new Lean 4 code follows our repository's strict standards: **zero edits to committed files**, **zero `MeasureTheory`**, **zero `tsum`**, **zero `intervalIntegral`**, **zero `set_option`**, **zero cheats**, and strictly `{propext, Classical.choice, Quot.sound}` axioms. Splitting into **two** clean, independently auditable modules keeps build times fast (`< 20s` each) and heartbeats well below `200k` per declaration:

| Module | Imports | Sections & Public Theorems | Est. LOC |
| :--- | :--- | :--- | :--- |
| **`Collatz/CollatzDonskerTightness.lean`** | `CollatzCLT` | **§1** `syrProcessLaw_rect` + **Tier 1** `donsker_fin_dim_clt_dyadic`, `donsker_fin_dim_clt` (`oddIcc X`, $O_t((\log X)^{-1/2})$ rate for $W_X^{\mathrm{syr}}$ & $B_X^{\mathrm{syr}}$). **§2** `syrTupleLaw` + `tv_tuple_base_dyadicOddMod3` ($34 Y^{-1/100}$). **§3** Normalized finite-sum Etemadi `syrTupleLaw_etemadi_maximal` + sub-Gaussian bound. **§4** **Tier 2** `collatz_donsker_tightness` ($K$-uniform exponential modulus-of-continuity bound via $K$-independent $\rho_0$) + `collatz_diffusive_flln_envelope` (sub-Gaussian supremum tail + `HasNatDensityOne` $\pm \omega(n)\sqrt{\log n}$ uniform envelope). | ~1,600 |
| **`Collatz/CollatzDonskerReflection.lean`** | `CollatzDonskerTightness`, `CollatzAlmostBoundedCLT` | **§1** `ssrwProb`/`ssrwExp` on `Fin N → Bool`, `ssrw_hoeffding`, `ssrw_etemadi_maximal`, elementary Wallis+ratio `ssrw_berry_esseen` ($C_{\mathrm{B}}/\sqrt{N}$). **§2** `IsCoordInterval` + zero-smoothing `lindeberg_coord_interval_swap` ($\le 2K(C_{\mathrm{BE}}/\sqrt{d} + C_{\mathrm{B}}/\sqrt{2d})$). **§3** André's exact reflection bijection (`ssrw_reflection_joint_max_endpoint`, `ssrw_reflection_max`), exact iterated two-sided reflection (`ssrw_two_sided_reflection`), zero-`tsum` `bmSupCDF` (global $2$-Lipschitz). **§4** **Tier 3 Syracuse** (`syracuse_running_max_clt`, `syracuse_running_min_clt`, `syracuse_joint_max_endpoint_clt`, `syracuse_two_sided_sup_clt`). **§5** **Tier 3 Compressed & Standard Collatz on ALL `[1, X]`** (`compressed_running_max_clt`, `compressed_running_min_clt`, `compressed_two_sided_sup_clt`, `standard_running_max_clt`, `standard_running_min_clt`, `standard_two_sided_sup_clt`). | ~1,800 |

Ready for `@verifier` Report V mathematical audit and Stage 84–85 Lean 4 formalization!
