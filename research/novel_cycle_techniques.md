# Novel Cycle Obstruction Techniques: Exact Factor-of-2 Amplitude Lock, 3-Adic Symbolic-Complexity Elimination, Continued-Fraction Subshift Renormalization, and Tao Block-Tail Coupling

> **Status**: Phase 7 Frontier Research Report extending [research/cycles_analysis.md](file:///Users/tony/math/research/cycles_analysis.md) and [research/cycles_frontier.md](file:///Users/tony/math/research/cycles_frontier.md), coordinated with [experiments/REPORT.md](file:///Users/tony/math/experiments/REPORT.md) (§11, board `#161`), and targeting Lean 4 formalization on top of our 50-file library (`Collatz/SturmianCycles.lean`, `Collatz/DeepCycleBound.lean`, `Collatz/Log23CF.lean`, `Collatz/LinearFormLog.lean`, `Collatz/DeepMCycles.lean`, `Collatz/TaoSection2.lean`, `Collatz/TaoTheorem11.lean`).
> **Epistemic discipline**: Every claim is explicitly classified as **(Proven — Unconditional, Lean-Ready)**, **(Proven — Conditional on Rhin / Polynomial Linear Forms)**, **(Refuted / Obstructed Mechanism)**, or **(Exact Remaining Open Wall)**. Full `NoNontrivialCycles` for arbitrary wave count $m$ remains OPEN.

---

## Executive Summary & Master Classification

All prior unconditional cycle exclusions in our library — Steiner 1-cycles (`Steiner.lean`), Simons–de Weger $m$-cycles for $1 \le m \le 18$ (`DeepMCycles.lean`), standard Sturmian cycles (`SturmianCycles.lean`), and $m$-spaced Sturmian cycles (`NearSturmianCycles.lean`) — either fix the wave count $m$ or rely on Bézout telescoping coprimality $\gcd(W, D) = 1$, which breaks immediately at discrepancy width $w = 1$.

In this report we invent and stress-test genuinely new mechanisms that bypass **both** fixed wave count $m$ **and** Bézout coprimality, operating on **arbitrary-wave-count** primitive nontrivial odd Syracuse cycles $\mathcal{C} = \{n_0, \dots, n_{k-1}\}$ ($n_j > 1$ odd, minimal positive period $k \ge 1$, $a_j = v_2(3 n_j + 1) \ge 1$, $S = \sum_{j=0}^{k-1} a_j$, $n_{\min} = \min_j n_j$, $n_{\max} = \max_j n_j$):

| # | Discovery / Mechanism | Status | Dependencies in Our Library | Headline Quantitative Result |
|---:|---|---|---|---|
| **A** | **Exact Factor-of-2 Universal Amplitude Theorem** | **PROVEN (Unconditional, Lean-Ready)** | `SturmianCycles.lean` only (**ZERO** Baker, **ZERO** Tao, **ZERO** orbit checks!) | Every nontrivial cycle satisfies **$n_{\max} \ge 2 n_{\min} + 1$** ($n_{\max}/n_{\min} > 2$); separates $3n+1$ from $3n-1$ (`{5,7}` has $7/5 = 1.4$). |
| **B1** | **3-Adic Linear-Complexity Finiteness** | **PROVEN (Unconditional, Lean-Ready)** | `LinearFormLog.lean` | Effective finiteness for **every** cycle with valuation factor complexity $p_{\mathcal{C}}(r) \le \alpha r + C$, $\alpha < \frac{\log 3}{\log(3/2)} \approx 2.70951$ (arbitrary alphabet & $m = \Theta(k)$). |
| **B2** | **3-Adic Linear-Complexity Complete Non-Existence** | **PROVEN (Unconditional, Lean-Ready)** | `DeepCycleBound` + `Log23CF.cf_step_to_3e24` + `LinearFormLog` | **ZERO** nontrivial cycles with $p_{\mathcal{C}}(r) \le 2r + 500$ (or $\le 2.4 r + 1$), eliminating all Arnoux–Rauzy, 3-IET, Rote, Sturmian, quasi-Sturmian, and $m$-spaced Sturmian cycles in 1 CF jump! |
| **B3** | **$B$-Bounded Halving Complexity Amplification** | **PROVEN (Unconditional, Lean-Ready)** | Same as B2 | Critical slope jumps to $\alpha^*(B) = \frac{B-1}{(B-\log_2 3)\log_3(3/2)}$: $\alpha^*(2) = 6.528$ (kills all $\{1,2\}$-cycles with $p_{\mathcal{C}}(r) \le 5r + 100$ in 1 CF jump!) and $\alpha^*(3) = 3.829$ (kills $p_{\mathcal{C}}(r) \le 3r + 100$). |
| **C1** | **3-Adic Endpoint Entropy Law (All Amplitudes $C > 1$)** | **PROVEN (Unconditional, Lean-Ready)** | `Core.lean` only | Every cycle with $n_{\max} \le C n_{\min}$ satisfies $k \le O(C^{2.389} n_{\min}^{H_2(1/\log_2 3)}) = O(C^{2.389} n_{\min}^{0.949956})$ and $S\log 2 - k\log 3 < O(C^{2.389} n_{\min}^{-0.050044})$. |
| **C2** | **Continued-Fraction Subshift Renormalization** | **PROVEN (Unconditional period bound; Conditional finiteness on Rhin)** | `Core.lean` (+ `RhinLogBoundNat` / Rhin 1987) | Level 2 ($C \le 2.10$): $k \le 10 n_{\min}^{0.10721}$ (beats Rhin $\kappa = 7.616$!). Level 3 ($C \le 2.02$): $k \le O(n_{\min}^{0.06080})$ (beats `RhinLogBoundNat` $\kappa = 14$!). In general $\log_3 \lambda(2 + O(1/q_n)) = O(1/q_n) \to 0$. |
| **D1** | **Sharp Distinct-Coprime-to-6 Harmonic Bound** | **PROVEN (Unconditional, Lean-Ready)** | `CycleBounds.lean` | $S\log 2 - k\log 3 < \min\!\big(\frac{1}{9}\log(1 + \frac{3k}{n_{\min}}) + \frac{1}{3 n_{\min}},\; \frac{1}{9}\log\frac{n_{\max}}{n_{\min}} + \frac{2}{3 n_{\min}}\big)$; gives $\frac{S}{k} - \log_2 3 = O(\frac{\log k}{k})$ when $k \gg n_{\min}$. |
| **D2** | **Tao (2019) Block-Tail Cycle Coupling** | **PROVEN (Unconditional, Lean-Ready)** | `TaoTheorem11` + `TaoSection2.tao_block_tail_of_prop110` | For $n_{\min} \ge N_T$: $S\log 2 - k\log 3 \le C_T (\log n_{\min})^{-1/5} \log n_{\max}$ — beats elementary distinctness by $(\log n_{\min})^{-1/5} \to 0$ whenever $n_{\max} \ge n_{\min}^2$. |
| **D3** | **Stretched-Exponential Period Lower Bound & Numerator Sparsity** | **PROVEN (Unconditional, Lean-Ready)** | `LinearFormLog` + `DeepMCycles` | Every cycle satisfies $k > 2^{(\log n_{\min} / 60001)^{1/4} - 1}$; cycle numerators $\{W(\mathbf{A}) \bmod D\}$ cover $\le (0.9466)^k e^{60000(\log_2 k + 1)^4} \to 0$ of $\mathbb{Z}/D\mathbb{Z}$. |
| **E** | **Fourier Variance-Amplitude & `+1` Ballot-Excursion Laws** | **PROVEN (Unconditional, Lean-Ready)** | `Core.lean` + `CycleBounds.lean` | $\operatorname{Var}(\mathbf{a}) \le (\log_2(n_{\max}/n_{\min}) + \frac{1}{3 n_{\min} \log 2})^2$; starting at $n_{\max}$ all prefixes satisfy $2^{A_j} > 3^j$ ($1 \le j \le k$), starting at $n_{\min}$ all suffixes satisfy $2^{S-A_j} > 3^{k-j}$ (both fail on $3n-1$). |
| **R1–R4** | **Refuted / Obstructed Mechanisms** | **REFUTED / BARRIER PROVED** | — | (R1) Simultaneous cyclic divisibility $D \mid W_r$ collapses to $D \mid W_0$; (R2) Euclidean lattice Minkowski bound $D^{1/k} \approx 3 \ll 2^{A_{k-1}} \approx 3^k$; (R3) Joint 2-adic + 3-adic window gives identical exponent $H_2(1/\log_2 3)$; (R4) Harmonic/Tao upper bounds ($O((\log n_{\min})^{4/5})$) cannot defeat Baker/Rhin for arbitrary polynomial-amplitude cycles $n_{\max} \le n_{\min}^B$. |

---

## Part I: Exact Factor-of-2 Universal Amplitude Theorem (`n_max ≥ 2 n_min + 1`)

### 1.1 Statement and Sign-Asymmetry Significance

Recall that in `Collatz/SturmianCycles.lean`, `no_low_amplitude_cycle` required a small-$k$ condition ($k \ll n_{\min}$) so that the total logarithmic error $E_{\mathrm{tot}} = \frac{S\log 2 - k\log 3}{\log 2}$ stayed below $1 - \log_2(n_{\max}/n_{\min})$. In `#161`, `@computational-explorer` removed the $k$-dependence via subset-discrepancy bounds on distinct coprime-to-6 integers, proving $n_{\max}/n_{\min} > 1.986$ for $n_{\min} \ge 917{,}505$ (and $2 - O((\log n_{\min})^{-1/5})$ using Tao).

We now push **all the way to the exact integer barrier `2`** with **zero orbit verification, zero Baker, zero Tao, and zero lower bound on $n_{\min}$**:

> **Theorem 1.1 (Exact Factor-of-2 Universal Amplitude Theorem — 100% Unconditional)**.
> *Let $n_0 > 1$ be odd with minimal positive Syracuse period $k \ge 1$ (`syracuseIter k n₀ = n₀`, so $n_0, \dots, n_{k-1}$ are pairwise distinct odd integers $> 1$). Let $n_{\min} := \min_{0 \le j < k} n_j$ and $n_{\max} := \max_{0 \le j < k} n_j$. Then:*
> $$n_{\max} \;\ge\; 2 \, n_{\min} + 1 \qquad \Big(\text{equivalently, } \frac{n_{\max}}{n_{\min}} > 2\Big).$$

**Sharp $+1$ vs $-1$ Separation**: For the $3n - 1$ map (`CounterexampleMaps.lean`), $\{5, 7\}$ is a primitive positive odd cycle with $n_{\min} = 5$, $n_{\max} = 7$, and $n_{\max}/n_{\min} = 7/5 = 1.4 < 2$. Theorem 1.1 fails immediately for $3n - 1$ at **three** independent places in the proof below: (i) $2^S < 3^k$ reverses the Sturmian coprimality condition ($3^2 - 2^3 = 1 \mid W$), (ii) the amplitude-discrepancy sign flips, and (iii) the block-contraction equation in Step 4 relies directly on $2^{S'} > 3^{k'}$ and the positive $+3^{k'-1}$ sign.

### 1.2 Complete Rigorous Proof (4 Self-Contained Steps)

Assume for contradiction that $n_{\max} \le 2 n_{\min}$. Because $n_{\max}$ is odd and $2 n_{\min}$ is even, $n_{\max} \le 2 n_{\min} - 1 < 2 n_{\min}$. Also $n_{\min} \ge 3$ (in fact $n_{\min} \ge 5$ since $3 \nmid n_{\min}$ by `syracuse_cycle_not_dvd_three`). Let $a_j := v_2(3 n_j + 1) \ge 1$, extended periodically modulo $k$, $A_j := \sum_{u=0}^{j-1} a_u$, and $S := A_k$. By `syracuse_cycle_pow_lt`, $3^k < 2^S$.

#### Step 1: Local Alphabet Lock (`a_j ∈ {1, 2}` and No Consecutive `(1, 1)`)
- If $a_j \ge 3$ for some $j$, then
  $$8 n_{j+1} \le 2^{a_j} n_{j+1} = 3 n_j + 1 \le 3 n_{\max} + 1 \le 3(2 n_{\min} - 1) + 1 = 6 n_{\min} - 2 < 8 n_{\min},$$
  contradicting $n_{j+1} \ge n_{\min}$. Hence $a_j \in \{1, 2\}$ for all $j$.
- If $a_j = 1$ and $a_{j+1} = 1$ for some $j$, then
  $$4 n_{j+2} = 2(3 n_{j+1} + 1) = 3(3 n_j + 1) + 2 = 9 n_j + 5 \ge 9 n_{\min} + 5 > 8 n_{\min} > 4 n_{\max},$$
  contradicting $n_{j+2} \le n_{\max}$. Hence $\neg(a_j = 1 \wedge a_{j+1} = 1)$ for all $j$.

#### Step 2: 3-Adic Fibonacci Cantor Bound (`k^2 < 2 n_min < 3 (log 2) n_min`)
Since $n_{\min} \ge 3 > 2 = 2 \cdot 3^0$, there is a unique integer $r \ge 1$ such that
$$2 \cdot 3^{r-1} < n_{\min} \le 2 \cdot 3^r.$$
For each $j \in \{0, \dots, k - 1\}$, let $w_j := (a_{(j-r)\bmod k}, \dots, a_{(j-1)\bmod k}) \in \{1, 2\}^r$ be the preceding length-$r$ valuation tuple.
- By Step 1, every $w_j$ belongs to the Fibonacci word set
  $$\mathcal{W}_{\mathrm{Fib}}(r) := \big\{(u_0, \dots, u_{r-1}) \in \{1, 2\}^r : \forall t < r - 1,\; \neg(u_t = 1 \wedge u_{t+1} = 1)\big\}.$$
  By direct induction on $r$ (last letter $2$ extends any word of length $r-1$; last letter $1$ must follow $2$ and extends any word of length $r-2$), $|\mathcal{W}_{\mathrm{Fib}}(r)| = F_{r+2}$ (where $F_1 = F_2 = 1$, $F_3 = 2, F_4 = 3, F_5 = 5, \dots$).
- By the $r$-step Syracuse affine identity (`syracuse_affine` applied at $n_{(j-r)\bmod k}$):
  $$2^{A(w_j)} n_j = 3^r n_{(j-r)\bmod k} + W(w_j) \equiv W(w_j) \pmod{3^r},$$
  where both $A(w_j)$ and $W(w_j)$ depend **solely** on the tuple $w_j$.
- If $w_j = w_{j'}$, then $2^{A(w_j)} (n_j - n_{j'}) \equiv 0 \pmod{3^r}$; since $\gcd(2, 3) = 1$, $3^r \mid (n_j - n_{j'})$. Since $n_j, n_{j'}$ are both odd, $2 \mid (n_j - n_{j'})$, so $2 \cdot 3^r \mid |n_j - n_{j'}|$.
- Because $n_j, n_{j'} \in [n_{\min}, 2 n_{\min})$, we have $|n_j - n_{j'}| < n_{\min} \le 2 \cdot 3^r$, forcing $n_j = n_{j'}$ and hence $j = j'$ by primitivity of $k$.
- Therefore $j \mapsto w_j$ is injective on $\{0, \dots, k - 1\}$, giving:
  $$k \;\le\; F_{r+2}.$$
- **Pure-$\mathbb{Q}$ Induction Lemma**: For every $r \ge 1$, $F_{r+2} \le 2 \cdot (5/3)^{r-1}$.
  *Proof*: $r = 1$: $F_3 = 2 \le 2$; $r = 2$: $F_4 = 3 \le 10/3$; induction step:
  $$F_{r+4} = F_{r+3} + F_{r+2} \le 2(5/3)^r + 2(5/3)^{r-1} = 2(5/3)^{r-1} \cdot \frac{8}{3} \le 2(5/3)^{r-1} \cdot \frac{25}{9} = 2(5/3)^{r+1}.$$
- Squaring (and noting $(5/3)^2 = 25/9 < 3$):
  $$k^2 \;\le\; F_{r+2}^2 \;\le\; 4 \cdot \left(\frac{25}{9}\right)^{r-1} \;\le\; 4 \cdot 3^{r-1} \;<\; 2 \, n_{\min}.$$
- Since $e^2 < 8 \iff 2 < 3 \log 2 \approx 2.07944$, this gives unconditionally (for ALL $n_{\min} \ge 3$!):
  $$E_{\mathrm{tot}} := \frac{S \log 2 - k \log 3}{\log 2} = \frac{1}{\log 2} \sum_{j=0}^{k-1} \log\!\left(1 + \frac{1}{3 n_j}\right) \;<\; \frac{k}{3 n_{\min} \log 2} \;<\; \frac{2}{3 \log 2} \cdot \frac{1}{k} \;<\; \frac{1}{k}.$$

#### Step 3: Exact Amplitude-Discrepancy Lock (`span(Δ̃) ≤ k'`)
Let $d := \gcd(S, k) \ge 1$, $S' := S / d$, $k' := k / d$, so $\gcd(S', k') = 1$ and $3^{k'} < 2^{S'}$. Define the reduced height deviations
$$\tilde{\Delta}_j := k' A_j - j S' \in \mathbb{Z} \qquad (0 \le j < k).$$
By cyclic rotation of the cycle, assume without loss of generality that $\tilde{\Delta}_0 = 0 = \min_{0 \le j < k} \tilde{\Delta}_j$, and let $r \in \{0, \dots, k - 1\}$ attain $\tilde{\Delta}_r = \max_{0 \le j < k} \tilde{\Delta}_j = \operatorname{span}(\tilde{\Delta})$.
Along the forward arc $0 \to r$:
$$\frac{n_0}{n_r} = \frac{2^{A_r}}{3^r} \prod_{u=0}^{r-1} \left(1 + \frac{1}{3 n_u}\right)^{-1}.$$
Substituting $A_r = \frac{r S' + \tilde{\Delta}_r}{k'}$ and taking $\log_2$:
$$\log_2 \frac{n_0}{n_r} = \frac{\tilde{\Delta}_r}{k'} + r \left(\frac{S'}{k'} - \log_2 3\right) - \sum_{u=0}^{r-1} \log_2\!\left(1 + \frac{1}{3 n_u}\right).$$
Since $\frac{S'}{k'} - \log_2 3 = \frac{S}{k} - \log_2 3 = \frac{E_{\mathrm{tot}}}{k} > 0$, $\sum_{u=0}^{r-1} \log_2(1 + \frac{1}{3 n_u}) \le E_{\mathrm{tot}}$, and $n_0 / n_r \le n_{\max} / n_{\min} < 2$:
$$\frac{\tilde{\Delta}_r}{k'} = \log_2 \frac{n_0}{n_r} - \frac{r}{k} E_{\mathrm{tot}} + \sum_{u=0}^{r-1} \log_2\!\left(1 + \frac{1}{3 n_u}\right) \;<\; 1 + E_{\mathrm{tot}} \;<\; 1 + \frac{1}{k} \;\le\; 1 + \frac{1}{k'}.$$
Multiplying by $k'$ gives $\tilde{\Delta}_r < k' + 1$; since $\tilde{\Delta}_r \in \mathbb{Z}$, we obtain
$$\operatorname{span}(\tilde{\Delta}) = \tilde{\Delta}_r \;\le\; k'.$$

#### Step 4: Exhaustion of `span(Δ̃) ≤ k' - 1` (Sturmian) and `span(Δ̃) = k'` (Exact Block-Contraction Identity)

**Case 4a ($\tilde{\Delta}_r \le k' - 1$)**:
For every $0 \le j < k$, $\tilde{\Delta}_j \in \{0, 1, \dots, k' - 1\}$ and $\tilde{\Delta}_j \equiv -j S' \pmod{k'}$. Thus $\tilde{\Delta}_j$ is uniquely determined by $j \bmod k'$, so $\tilde{\Delta}_{j + k'} = \tilde{\Delta}_j$ and hence $a_{j + k'} = a_j$ for all $j$. Since the valuation word repeats $d$ times with block numerator $W_{k'}$,
$$W_k = W_{k'} \sum_{m=0}^{d-1} 3^{(d-1-m) k'} 2^{m S'} = W_{k'} \cdot \frac{2^S - 3^k}{2^{S'} - 3^{k'}},$$
so $n_0 (2^{S'} - 3^{k'}) = W_{k'}$, implying `syracuseIter k' n₀ = n₀`. By primitivity of $k$, $d = 1$ ($k = k'$), and $\tilde{\Delta}_j \in \{0, \dots, k - 1\}$ forces $A_j = \lceil j S / k \rceil = \lfloor (j S + k - 1) / k \rfloor$ — an exact Sturmian cycle, contradicting **`SturmianCycles.no_nontrivial_sturmian_cycle`**!

**Case 4b ($\tilde{\Delta}_r = k'$)**:
1. Since $\tilde{\Delta}_0 = 0$, $\tilde{\Delta}_r = k' \equiv 0 \pmod{k'}$, and $\gcd(S', k') = 1$, we have $r S' \equiv 0 \pmod{k'} \implies k' \mid r$. Since $0 < r < k = d k'$, this forces **$d \ge 2$**.
2. Also **$k' \ge 2$**: if $k' = 1$, then $3^1 < 2^{S'}$ gives $S' \ge 2$, while $a_j \le 2$ for all $j$ gives $S \le 2 k \implies S' \le 2$, forcing $S' = 2$, $a_j \equiv 2$, and $\tilde{\Delta}_j \equiv 0$, contradicting $\tilde{\Delta}_r = 1$.
3. For every $j$ with $k' \nmid j$, $(-j S') \bmod k' \in \{1, \dots, k' - 1\}$ has a **unique** representative $\tilde{\Delta}^*_{j \bmod k'}$ inside $\{0, 1, \dots, k'\}$, so $\tilde{\Delta}_j = \tilde{\Delta}^*_{j \bmod k'}$. For $j = m k'$ ($m \in \mathbb{Z}/d\mathbb{Z}$), $\tilde{\Delta}_{m k'} \in \{0, k'\}$, so write $\tilde{\Delta}_{m k'} = k' b_m$ with $b_m \in \{0, 1\}$. Since $b_0 = 0$ and $b_{r/k'} = 1$, **both $0$ and $1$ occur** in $(b_0, \dots, b_{d-1})$.
4. Compute the valuation word of each length-$k'$ block $B_m = (a_{m k'}, \dots, a_{m k' + k' - 1})$ from $k' a_j - S' = \tilde{\Delta}_{j+1} - \tilde{\Delta}_j$:
   - At $t = 0$: $k' a_{m k'} - S' = \tilde{\Delta}^*_1 - k' b_m \implies a_{m k'} = a^*_0 - b_m$. Since $a_{m k'} \in \{1, 2\}$ and both $b_m = 0, 1$ occur, **$a^*_0 = 2$** and **$a_{m k'} = 2 - b_m$**.
   - At $1 \le t \le k' - 2$: $k' a_{m k' + t} - S' = \tilde{\Delta}^*_{t+1} - \tilde{\Delta}^*_t$ is independent of $m$, so **$a_{m k' + t} = a^*_t$**.
   - At $t = k' - 1$: $k' a_{m k' + k' - 1} - S' = k' b_{m+1} - \tilde{\Delta}^*_{k'-1} \implies a_{m k' + k' - 1} = a^*_{k'-1} + b_{m+1}$. Since $a_{m k' + k' - 1} \in \{1, 2\}$ and both $b_{m+1} = 0, 1$ occur, **$a^*_{k'-1} = 1$** and **$a_{m k' + k' - 1} = 1 + b_{m+1}$**.
   - Summing over $t = 0, \dots, k' - 1$ gives $S_m := \sum_{t=0}^{k'-1} a_{m k' + t} = S' - b_m + b_{m+1}$ (where $S' = \sum_{t=0}^{k'-1} a^*_t$).
5. **Exact Block-Contraction Identity**: Let $W^*$ be the Syracuse affine numerator of the fixed reference word $(a^*_0, a^*_1, \dots, a^*_{k'-1}) = (2, a^*_1, \dots, a^*_{k'-2}, 1)$, and define the rescaled block anchors
   $$y_m := 2^{b_m} n_{m k'} \qquad (m \in \mathbb{Z}/d\mathbb{Z}).$$
   Then for **every** $m \in \mathbb{Z}/d\mathbb{Z}$:
   $$\boxed{2^{S'} y_{m+1} = 3^{k'} y_m + W^* + b_m \cdot 3^{k' - 1}.}$$
   *Proof*: Since $S' + b_{m+1} = S_m + b_m$, the $k'$-step Syracuse identity $2^{S_m} n_{(m+1)k'} = 3^{k'} n_{m k'} + W_m$ gives
   $$2^{S'} y_{m+1} = 2^{S' + b_{m+1}} n_{(m+1)k'} = 2^{b_m} \big(3^{k'} n_{m k'} + W_m\big) = 3^{k'} y_m + 2^{b_m} W_m.$$
   Note that $W_m = \sum_{t=0}^{k'-1} 3^{k'-1-t} 2^{\sum_{u=0}^{t-1} a_{m k' + u}}$ never depends on the final letter $a_{m k' + k' - 1}$:
   - If $b_m = 0$: $a_{m k' + u} = a^*_u$ for all $0 \le u \le k' - 2$, so $2^0 W_m = W^*$.
   - If $b_m = 1$: $a_{m k'} = a^*_0 - 1 = 1$, while $a_{m k' + u} = a^*_u$ for $1 \le u \le k' - 2$. Thus the $t = 0$ term of $W_m$ is $3^{k'-1}$ while every $t \ge 1$ term has exponent $A_t^* - 1$; multiplying by $2$ gives $2 W_m = 2 \cdot 3^{k'-1} + (W^* - 3^{k'-1}) = W^* + 3^{k'-1}$.
   Hence $2^{b_m} W_m = W^* + b_m 3^{k'-1}$ identically! $\checkmark$
6. **Contradiction via Separation of $y_m$**: Because $n_{\max} < 2 n_{\min}$, for **every** $m_0$ with $b_{m_0} = 0$ and **every** $m_1$ with $b_{m_1} = 1$,
   $$y_{m_0} = n_{m_0 k'} \le n_{\max} < 2 n_{\min} \le 2 n_{m_1 k'} = y_{m_1}.$$
   Setting $M_0 := \max\{y_m : b_m = 0\}$ and $m_1' := \min\{y_m : b_m = 1\}$, we have **$M_0 < m_1'$**.
   Because both $0$ and $1$ occur in the cyclic sequence $(b_0, \dots, b_{d-1})$, there exist $u, v \in \mathbb{Z}/d\mathbb{Z}$ with $(b_u, b_{u+1}) = (1, 0)$ and $(b_v, b_{v+1}) = (0, 1)$. Applying the exact block-contraction identity to $u$ and $v$:
   $$2^{S'} M_0 \ge 2^{S'} y_{u+1} = 3^{k'} y_u + W^* + 3^{k'-1} \ge 3^{k'} m_1' + W^* + 3^{k'-1},$$
   $$2^{S'} m_1' \le 2^{S'} y_{v+1} = 3^{k'} y_v + W^* \le 3^{k'} M_0 + W^*.$$
   Subtracting the second inequality from the first yields
   $$(2^{S'} + 3^{k'})(M_0 - m_1') \ge 3^{k' - 1} > 0 \;\implies\; M_0 > m_1',$$
   contradicting $M_0 < m_1'$. $\blacksquare$

---

## Part II: Unconditional 3-Adic Symbolic-Complexity Cycle Elimination (Arbitrary Wave Count $m \to \infty$)

### 2.1 Universal 3-Adic Complexity-Period Inequality

For any primitive Syracuse cycle $\mathcal{C} = \{n_0, \dots, n_{k-1}\}$ with periodic valuation sequence $a_j = v_2(3 n_j + 1) \ge 1$, define its **valuation factor complexity**
$$p_{\mathcal{C}}(r) := \Big|\big\{(a_{j \bmod k},\, a_{(j+1)\bmod k},\, \dots,\, a_{(j+r-1)\bmod k}) \in \mathbb{N}^r \;\big|\; 0 \le j < k\big\}\Big| \qquad (r \ge 1).$$
Note that $p_{\mathcal{C}}(r) \le k$ always, and $p_{\mathcal{C}}$ measures the **symbolic dynamical complexity** of the cycle — completely orthogonal to the Simons–de Weger wave count $m$! For instance, a 3-letter Arnoux–Rauzy or 3-interval exchange (3-IET) word has $p(r) = 2r + 1$ while having **$m = \Theta(k)$ waves** (arbitrarily large wave count $m \to \infty$, completely outside `MCycle m`).

> **Theorem 2.1 (Universal 3-Adic Complexity-Period Inequality — 100% Unconditional, Elementary)**.
> *Let $\mathcal{C} = \{n_0, \dots, n_{k-1}\}$ be any primitive nontrivial odd Syracuse cycle, and let $k_1 := |\{0 \le j < k : a_j = 1\}| \le k$. Then:*
> 1. *For every $r \ge 1$ with $2 \cdot 3^r > n_{\max} - n_{\min}$,*
>    $$k \;\le\; p_{\mathcal{C}}(r).$$
> 2. *Exact Ascent-Step Amplitude Bound:*
>    $$n_{\max} \;\le\; \left(\frac{3}{2} + \frac{1}{2 n_{\min}}\right)^{k_1} n_{\min}.$$
> 3. *Consequently, setting $r := \big\lfloor k_1 \log_3\!\big(\frac{3}{2} + \frac{1}{2 n_{\min}}\big) + \log_3 n_{\min} \big\rfloor + 1$ (so $3^r > n_{\max} > \frac{1}{2}(n_{\max} - n_{\min})$),*
>    $$k \;\le\; p_{\mathcal{C}}\!\Big(\big\lfloor k_1 \log_3\!\big(\tfrac{3}{2} + \tfrac{1}{2 n_{\min}}\big) + \log_3 n_{\min} \big\rfloor + 1\Big).$$

*Proof.*
1. Identical to Step 2 of Theorem 1.1: for any $r \ge 1$ (including $r > k$, iterating `syracuseStep` $r$ times along the periodic orbit), the preceding $r$-tuple $w_j := (a_{(j-r)\bmod k}, \dots, a_{(j-1)\bmod k}) \in \mathcal{F}_r(\mathcal{C})$ satisfies $2^{A(w_j)} n_j \equiv W(w_j) \pmod{3^r}$, hence determines $n_j \bmod 2 \cdot 3^r$ uniquely. Since $n_{\max} - n_{\min} < 2 \cdot 3^r$ and $n_0, \dots, n_{k-1}$ are pairwise distinct, $j \mapsto w_j$ is injective on $\{0, \dots, k - 1\}$, so $k \le |\mathcal{F}_r(\mathcal{C})| = p_{\mathcal{C}}(r)$.
2. Walk along the forward arc from an index $i_{\min}$ achieving $n_{\min}$ to an index $i_{\max}$ achieving $n_{\max}$ (at most $k - 1$ steps). For every step $u$ on the arc: if $a_u = 1$, then $n_{u+1}/n_u = (3 n_u + 1)/(2 n_u) \le \frac{3}{2} + \frac{1}{2 n_{\min}}$; if $a_u \ge 2$, then $n_{u+1}/n_u = (3 n_u + 1)/(2^{a_u} n_u) \le (3 n_u + 1)/(4 n_u) < 1$ (since $n_u > 1$). Multiplying along the arc (which contains at most $k_1$ steps with $a_u = 1$) gives $n_{\max}/n_{\min} \le (\frac{3}{2} + \frac{1}{2 n_{\min}})^{k_1}$.
3. Follows immediately from (1) and (2) since $2 \cdot 3^r > 3^r > n_{\max} > n_{\max} - n_{\min}$. $\blacksquare$

### 2.2 Unconditional Effective Finiteness & Complete Non-Existence Below Critical Slope $\alpha^* = \frac{\log 3}{\log(3/2)}$

Notice the magical arithmetic constant:
$$c_{3/2} := \log_3(3/2) = 1 - \log_3 2 \approx 0.36907025, \qquad \alpha^* := \frac{1}{\log_3(3/2)} = \frac{\log 3}{\log(3/2)} \approx \mathbf{2.70951129}.$$
Whenever $p_{\mathcal{C}}(r) \le \alpha r + C$ with $\alpha < \alpha^*$, the $k$-term on the right-hand side of Theorem 2.1(3) has coefficient $\alpha \log_3(3/2 + \varepsilon) < 1$ and **subtracts cleanly to the left**, forcing $k = O(\log n_{\min})$ — i.e., **exponential growth of $n_{\min}$ in $k$** without any wave-count bound $m$ or amplitude bound!

> **Theorem 2.2 (Unconditional Linear-Complexity Finiteness — Arbitrary Alphabet & Wave Count)**.
> *Let $0 < \alpha < \frac{\log 3}{\log(3/2)} \approx 2.70951$ and $C \ge 0$. Combining Theorem 2.1 with `LinearFormLog.linear_form_log2_log3_baker_unconditional` and `DeepCycleBound` ($n_{\min} \ge 917{,}505$), every primitive nontrivial odd Syracuse cycle satisfying $p_{\mathcal{C}}(r) \le \alpha r + C$ for all $r \ge 1$ satisfies:*
> $$\log n_{\min} \;\ge\; \frac{\log 3}{\alpha} \Big(\big(1 - \alpha \log_3(3/2 + 10^{-6})\big) k - C - \alpha\Big),$$
> *and simultaneously (from Baker–Schneider $\exp(-60000 (\lfloor \log_2 k \rfloor + 1)^4) \le S\log 2 - k\log 3 < \frac{k}{3 n_{\min}}$):*
> $$\log n_{\min} \;<\; \log k + 60000 \big(\lfloor \log_2 k \rfloor + 1\big)^4.$$
> *Hence there is an explicit computable upper bound $K(\alpha, C)$ such that $k \le K(\alpha, C)$ — only finitely many such nontrivial cycles can exist (e.g., for $C = 1$: $K(1.0, 1) \le 1.81 \times 10^{11}$, $K(2.0, 1) \le 1.18 \times 10^{12}$, $K(2.5, 1) \le 6.04 \times 10^{12}$, $K(2.7, 1) \le 2.23 \times 10^{14}$).*

Even better: whenever the exponential growth of $n_{\min}$ at $k = 2{,}966$ (`DeepCycleBound`) already satisfies $2^{149} \cdot \frac{k}{3 n_{\min}} \le 1$, our **existing** `Log23CF.cf_step_to_3e24` jumps in **ONE SINGLE STEP** straight from $k \ge 2{,}966$ to $k \ge 3.473 \times 10^{24}$ — twelve orders of magnitude past the Baker–Schneider cutoff $10^{12}$!

> **Theorem 2.3 (100% Complete Unconditional Non-Existence for Linear Complexity $p_{\mathcal{C}}(r) \le 2r + 500$ and $p_{\mathcal{C}}(r) \le \frac{12}{5} r + 1$)**.
> *NO nontrivial positive odd Syracuse cycle exists (for ANY period $k$, ANY wave count $m$, and ANY halving alphabet $\{a_j\} \subset \mathbb{N}_+$) whose valuation factor complexity satisfies either:*
> - *$p_{\mathcal{C}}(r) \le 2 r + 500$ for all $r \ge 1$, OR*
> - *$p_{\mathcal{C}}(r) \le \frac{12}{5} r + 1$ for all $r \ge 1$.*
>
> *In particular, this unconditionally eliminates all **Arnoux–Rauzy / episturmian cycles** ($p(r) \le 2r + 1$), all **3-interval exchange (3-IET) cycles** ($p(r) \le 2r + 1$), all **Rote cycles** ($p(r) = 2r$), all **quasi-Sturmian cycles** ($p(r) \le r + C$, $C \le 500$), and all **$m$-spaced Sturmian cycles** ($p(r) \le r + 1$) — with ZERO Bézout coprimality and ZERO new Farey bootstraps!*

*Proof (Verified Numerically with Huge Margin)*.
1. By `DeepCycleBound`, $k \ge 2{,}966$ and $n_{\min} \ge 917{,}505$, so $c_{3/2}' := \log_3(\frac{3}{2} + \frac{1}{2 \cdot 917505}) = 0.36907058$.
2. For $p_{\mathcal{C}}(r) \le 2 r + 500$: Theorem 2.2 gives
   $$\log n_{\min} \;\ge\; 0.14384 \, k - 275.76.$$
   At $k \ge 2{,}966$: $\log n_{\min} - \log(k/3) \ge 0.14384 \cdot 2966 - 275.76 - \log(2966/3) = 143.9 > 103.28 = 149 \log 2$ (and $0.14384 k - \log(k/3)$ is strictly increasing for $k \ge 2966$!), hence
   $$2^{149} (S \log 2 - k \log 3) \;<\; 2^{149} \cdot \frac{k}{3 n_{\min}} \;<\; 1.$$
   (For $p_{\mathcal{C}}(r) \le 2.4 r + 1$: $\log n_{\min} \ge 0.05229 k - 1.56 \implies$ at $k = 2966$, $153.5 - 6.9 = 146.6 > 103.28$, even larger margin!)
3. Applying `Log23CF.cf_step_to_3e24` directly yields $k \ge 3{,}473{,}229{,}337{,}418{,}774{,}934{,}657{,}366 > 3.47 \times 10^{24}$.
4. At $k \ge 3.47 \times 10^{24}$, $0.05229 k - 276 > 1.8 \times 10^{23}$, whereas Baker–Schneider's upper bound $\log k + 60000(\lfloor \log_2 k \rfloor + 1)^4$ is $\approx 2.7 \times 10^{12}$ (a factor of **$6.7 \times 10^{10}$** smaller!). Contradiction! $\blacksquare$

### 2.3 $B$-Bounded Halving Complexity Amplification

When all halvings in the cycle satisfy $a_j \le B$ ($B \ge 2$), the total halving sum satisfies $S = \sum a_j \le k_1 + B(k - k_1) = B k - (B - 1) k_1$. Since $S > k \log_2 3$, we get the exact linear bound
$$k_1 \;<\; \frac{B - \log_2 3}{B - 1} \, k.$$
Plugging this into Theorem 2.1(3) shrinks the coefficient of $k$ inside $r$ from $\log_3(3/2)$ to $\frac{B - \log_2 3}{B - 1} \log_3(3/2)$, pushing the critical complexity slope up to
$$\alpha^*(B) \;=\; \frac{B - 1}{(B - \log_2 3)\,\log_3(3/2)} : \qquad \alpha^*(2) = \mathbf{6.5280}, \quad \alpha^*(3) = \mathbf{3.8289}, \quad \alpha^*(4) = \mathbf{3.3688}.$$

> **Theorem 2.4 ($B$-Bounded Halving Complete Elimination — 100% Unconditional)**.
> *Via the exact same 1-step `cf_step_to_3e24` + Baker–Schneider proof:*
> 1. *NO nontrivial $\{1, 2\}$-cycle ($a_j \in \{1, 2\}$) exists with $p_{\mathcal{C}}(r) \le 5 r + 100$ (at $k = 2966$, $\log n_{\min} \ge 129.5 > 110.2$).*
> 2. *NO nontrivial $\{1, 2, 3\}$-cycle ($a_j \in \{1, 2, 3\}$) exists with $p_{\mathcal{C}}(r) \le 3 r + 100$ (at $k = 2966$, $\log n_{\min} \ge 197.6 > 110.2$).*
> 3. *More generally, for every $B \ge 2$ and $\alpha < \alpha^*(B)$, only finitely many nontrivial $\{1, \dots, B\}$-cycles have $p_{\mathcal{C}}(r) \le \alpha r + C$.*

**Sharpness Remark**: Notice that every Simons–de Weger $m$-cycle trivially satisfies $p_{\mathcal{C}}(r) \le m r + 1$ (any length-$r$ subword is either $1^r$ or determined by which of the $m$ valleys $\ge 2$ appears first and at which offset $< r$). Thus Theorem 2.3 and 2.4 recover finiteness/elimination for $m = 1, 2$ (and up to $m \le 6$ on $\{1,2\}$) as tiny special cases while extending to **infinite-wave-count** ($m = \Theta(k)$) symbolic dynamical families!

---

## Part III: 3-Adic Endpoint Entropy & Continued-Fraction Subshift Renormalization

What happens for **bounded-amplitude cycles** $n_{\max} \le C \cdot n_{\min}$ ($C > 2$) where $p_{\mathcal{C}}(r)$ can grow **exponentially** in $r$? We establish two brand-new structural laws.

### 3.1 Universal 3-Adic Endpoint Entropy Bound (All Amplitudes $C > 1$, Unconditional)

> **Theorem 3.1 (Universal Bounded-Amplitude Sublinear Period Law — 100% Unconditional)**.
> *Let $\alpha := \log_2 3 \approx 1.5849625$, and define the universal Collatz 3-adic entropy constant*
> $$\lambda_\infty := \frac{\alpha^\alpha}{(\alpha - 1)^{\alpha - 1}} \approx 2.83951373 < 3, \qquad \eta_\infty := \log_3 \lambda_\infty = H_2\!\left(\frac{1}{\log_2 3}\right) \approx \mathbf{0.94995553} < 1.$$
> *For **every** primitive nontrivial odd Syracuse cycle $\mathcal{C}$ with $n_{\max} \le C \cdot n_{\min}$ ($C > 1$):*
> $$k \;\le\; \left(\frac{27}{10}\right)^{1.433\,\log_2 C + 1} \cdot n_{\min}^{0.949961} \quad \text{(explicit rational } x = 10/27\text{)}, \qquad \text{asymptotically } k \;=\; O\!\Big(C^{2.388} \, n_{\min}^{0.949956}\Big),$$
> *and consequently*
> $$S \log 2 - k \log 3 \;<\; O\!\Big(C^{2.388} \, n_{\min}^{-0.050044}\Big).$$

*Proof (Completely Elementary, 2-Line Generating Function — Zero Stirling!)*.
Choose $r \ge 1$ minimal with $2 \cdot 3^r > n_{\max} - n_{\min}$ (so $3^r \le \frac{3}{2} n_{\max} \le \frac{3}{2} C n_{\min}$).
If $k \le r$, the bound holds trivially ($k \le \log_3(2 C n_{\min})$).
If $r < k$, then by Theorem 2.1(1) all $k$ preceding $r$-tuples $w_j = (a_{j-r}, \dots, a_{j-1}) \in \mathbb{N}_+^r$ are pairwise distinct. Moreover, along the $r$-step arc from $n_{j-r}$ to $n_j$,
$$\frac{n_j}{n_{j-r}} = \frac{3^r}{2^{A(w_j)}} \prod_{u=j-r}^{j-1}\left(1 + \frac{1}{3 n_u}\right) \;\ge\; \frac{n_{\min}}{n_{\max}} \ge \frac{1}{C},$$
and since $r < k$, $\prod_{u=j-r}^{j-1}(1 + \frac{1}{3 n_u}) < \frac{2^S}{3^k} = e^{\Lambda(\mathcal{C})}$. Therefore every $w_j$ satisfies the exact endpoint sum bound
$$A(w_j) = a_{j-r} + \dots + a_{j-1} \;\le\; r \log_2 3 + \log_2 C + \frac{\Lambda(\mathcal{C})}{\log 2} =: A_{\max}.$$
Now apply the exact Chernoff generating-function identity: for **any** $x \in (0, 1)$,
$$\sum_{w \in \mathbb{N}_+^r} x^{A(w)} = \left(\sum_{a=1}^\infty x^a\right)^r = \left(\frac{x}{1 - x}\right)^r.$$
Hence the number of tuples $w \in \mathbb{N}_+^r$ with $A(w) \le A_{\max}$ is at most
$$k \;\le\; x^{-A_{\max}} \left(\frac{x}{1 - x}\right)^r \;=\; x^{-\log_2 C - \Lambda/\log 2} \cdot \left(\frac{x^{1 - \log_2 3}}{1 - x}\right)^r.$$
Minimizing $\frac{x^{1 - \alpha}}{1 - x}$ over $x \in (0, 1)$ gives the exact optimum $x^* = 1 - \frac{1}{\alpha} \approx 0.369070$ with value $\lambda_\infty = \frac{\alpha^\alpha}{(\alpha - 1)^{\alpha - 1}} \approx 2.839514 < 3$, and the clean rational choice $x = \frac{10}{27} \approx 0.37037$ gives base $2.839530$ with $\log_3(2.839530) = 0.949961 < 1$! Finally, since $\Lambda(\mathcal{C}) < \frac{1}{9}\log C + \frac{2}{3 n_{\min}}$ (Theorem 4.1), substituting $3^r \le \frac{3}{2} C n_{\min}$ yields the stated sublinear power bound! $\blacksquare$

**Algebraic Duality Observation**: Notice the exact identity
$$\log_3\!\left(\frac{\alpha^\alpha}{(\alpha - 1)^{\alpha - 1}}\right) = \frac{1}{\alpha}\Big(\alpha \log_2 \alpha - (\alpha - 1)\log_2(\alpha - 1)\Big) = H_2\!\left(\frac{1}{\alpha}\right) = H_2(\log_3 2) = 0.94995553.$$
That is, the 3-adic backward stars-and-bars entropy exponent $\log_3 \lambda_\infty$ equals **identically** the 2-adic forward Terras binary-entropy exponent $H_2(\log_3 2)$!

### 3.2 Continued-Fraction Subshift Renormalization (`C ↓ 2^+`) and Conditional Breakthrough Above `C = 2`

Theorem 3.1 used **only** the endpoint constraint $A(w_j) \le A_{\max}$. In reality, the entire intermediate trajectory stays confined to the strip $[0, \log_2 C]$. As $C$ approaches $2$ from above, the confined-strip subshift undergoes an **infinite continued-fraction renormalization cascade** matching the convergents of $\log_2 3 = [1; 1, 1, 2, 2, 3, 1, 5, \dots]$, collapsing its topological entropy **continuously to zero**:

| Level | Amplitude Regime $n_{\max}/n_{\min} \le C$ | Forbidden Short Factors (Pure Arithmetic) | Forced Block Alphabet | Growth Recurrence & Root $\rho$ | Exponent $\eta = \log_3 \rho$ | Beats Rhin? |
|---:|---|---|---|---|---:|---|
| **0** | $C \le 2$ | Theorem 1.1 (**Exact Lock**) | None (eliminated!) | — | **$0$** | **Unconditional!** |
| **1** | $C \le 9/4 = 2.25$ | $a \ge 3$, `11` | `2` (1), `21` (2) | $\rho^2 = \rho + 1$, $\rho_1 = \varphi = 1.61803$ | $0.43802$ | No |
| **2** | $C \le 21/10 = 2.10$ ($< 512/243$) | Level 1 + `222`, `22122`, `1212121` | `A = 22121` (5), `B = 2212121` (7) | $\rho^7 = \rho^2 + 1$, $\rho_2 = 1.12425 < 9/8$ | **$0.10660$** (rat. $0.10721$) | **YES — beats Rhin 1987 ($\kappa = 7.616$, $1/8.616 = 0.11606$)!** |
| **3** | $C \le 2.02$ ($< 531441/262144 = 2.0273$) | Level 2 + `BB`, `AAAA` | `BA` (12), `BAA` (17), `BAAA` (22) | $\rho^{-12}+\rho^{-17}+\rho^{-22}=1$, $\rho_3 = 1.06907$ | **$0.06080$** | **YES — beats `RhinLogBoundNat` ($\kappa = 14$, $1/15 = 0.06667$)!** |
| **$n$** | $C = 2 + O(1/q_n)$ | Convergent $(p_n, q_n)$ factors | 2–3 Sturmian blocks of len $\Theta(q_n)$ | $\rho = 1 + O(\frac{\log q_n}{q_n})$ | **$O(\frac{1}{q_n}) \to 0$** | **Beats EVERY polynomial exponent $\kappa$!** |

> **Theorem 3.2 (Level-2 & Level-3 Continued-Fraction Subshift Theorems — Unconditional Period Bounds + Conditional Finiteness Above `C = 2`)**.
> 1. **Level 2 (Unconditional Period Bound)**: For every primitive nontrivial odd Syracuse cycle with $n_{\max} \le \frac{21}{10} n_{\min}$ (using $n_{\min} \ge 917{,}505$ from `DeepCycleBound`), every valuation word is a cyclic concatenation of $A = (2,2,1,2,1)$ and $B = (2,2,1,2,1,2,1)$, giving
>    $$k \;\le\; 10 \cdot n_{\min}^{2 - 3\log_3 2} \;=\; 10 \cdot n_{\min}^{\mathbf{0.107211}}, \qquad S\log 2 - k\log 3 \;<\; \frac{10}{3} \, n_{\min}^{-\mathbf{0.892789}}.$$
>    *Conditional on Rhin (1987)* ($\Lambda > c k^{-7.616}$): since $0.107211 \times 8.616 = 0.9237 < 1$, **only finitely many nontrivial cycles (of arbitrary wave count $m$) satisfy $n_{\max} \le \frac{21}{10} n_{\min}$!**
> 2. **Level 3 (Unconditional Period Bound + `RhinLogBoundNat` Finiteness)**: For every primitive nontrivial odd Syracuse cycle with $n_{\max} \le \frac{101}{50} n_{\min} = 2.02 \, n_{\min}$ ($n_{\min} \ge 917{,}505$), the subwords `BB` (containing the 12-step ascending block `[1,2,1,2,1,2,2,1,2,1,2,1]` of ratio $3^{12}/2^{18} = 2.02729 > 2.02$) and `AAAA` (containing the 17-step descending block of ratio $2^{28}/3^{17} = 2.07864 > 2.02$) are both forbidden. Because pure `A^\infty` would produce `AAAA`, `B` must occur, forcing every cycle word into $\{BA, BAA, BAAA\}^*$ (block lengths $12, 17, 22$). Thus
>    $$k \;\le\; 30 \cdot n_{\min}^{\mathbf{0.06080}}.$$
>    *Conditional on `RhinLogBoundNat` ($\kappa = 14$, already defined in `Collatz/Steiner.lean`)*: since $0.06080 \times 15 = 0.9120 < 1$, **only finitely many nontrivial cycles (of arbitrary wave count $m$) satisfy $n_{\max} \le 2.02 \, n_{\min}$!**

*Verification of Level-2 Forbidden Words*: Since $n_{\max} \le 2.10 \, n_{\min}$ and $n_{\min} \ge 917{,}505$:
- `a ≥ 3` ($\frac{3}{8} \cdot 2.10 < 1$), `11` ($\frac{9}{4} = 2.25 > 2.10$), `222` ($\frac{64}{27} = 2.370 > 2.10$), `1212121` ($\frac{2187}{1024} = 2.1357 > 2.10$), and `22122` ($\frac{243}{512} \cdot 2.10 n_{\min} + O(1) = 0.9967 n_{\min} + O(1) < n_{\min}$) are all impossible.
- Avoiding `22` completely forces alternating `(1,2)^\infty` with mean $3/2 < \log_2 3$, contradicting $2^S > 3^k$. Hence `22` occurs; after `22` the next 4 letters are forced to be `121` (since `222`, `11`, `22122` are forbidden), followed either by `2` (completing `A = 22121` and starting a new `22`) or by `122` (completing `B = 2212121`, since `11` and `1212121` forbid any further `1`).
- In $\{A, B\}^*$, the number of length-$r$ subwords satisfies $c_r \le c_{r-5} + c_{r-7}$ (for anchored words, multiplied by at most $7$ cyclic phase offsets), and since $(9/8)^7 = 2.2788 > 2.2656 = (9/8)^2 + 1$, elementary induction gives $c_r \le 10 \cdot (9/8)^r$, with $\log_3(9/8) = 2 - 3\log_3 2 = 0.107211$! $\blacksquare$

---

## Part IV: Distinct-Element Harmonic Sum, Tao (2019) Block-Tail Cycle Coupling, and Global Diophantine Bounds (Attack 1)

### 4.1 Sharp Distinct-Coprime-to-6 Harmonic Cycle Bound

For any primitive nontrivial odd Syracuse cycle $\mathcal{C} = \{n_0, \dots, n_{k-1}\}$, the elements are $k$ pairwise distinct integers in $[n_{\min}, n_{\max}]$ coprime to $6$ (`syracuse_cycle_coprime_six`). As confirmed numerically in `#161`, careful handling of the $n_{\min} \equiv 5 \pmod 6$ gap ($n_{\min}, n_{\min} + 2$) distinguishes the $k$-form and amplitude-form constants:

> **Theorem 4.1 (Sharp Distinct-Element Harmonic Cycle Bound — 100% Unconditional, Lean-Ready)**.
> *For every primitive nontrivial odd Syracuse cycle $\mathcal{C}$:*
> $$0 \;<\; S \log 2 - k \log 3 \;<\; \frac{1}{3} \sum_{j=0}^{k-1} \frac{1}{n_j} \;\le\; \min\!\left(\frac{1}{9}\log\!\left(1 + \frac{3 k}{n_{\min}}\right) + \frac{1}{3 n_{\min}},\;\; \frac{1}{9}\log\!\left(\frac{n_{\max}}{n_{\min}}\right) + \frac{2}{3 n_{\min}}\right).$$
> *In particular, $\frac{S}{k} - \log_2 3 = O\!\big(\frac{\log(1 + 3k/n_{\min})}{k}\big) \to 0$ as $k \to \infty$, improving Crandall/Eliahou's $O(1/n_{\min})$ bound by a factor $\asymp \frac{k}{n_{\min}\log(k/n_{\min})}$ throughout the $k \gg n_{\min}$ regime (e.g., by $1.3 \times 10^{17}\times$ at $k = 1.75 \times 10^{24}, n_{\min} = 917{,}505$).*

*Proof.* Order the elements $n_{\min} = x_0 < x_1 < \dots < x_{k-1} = n_{\max}$. Since every block of $6$ consecutive integers contains exactly $2$ integers coprime to $6$, we have $x_{2m} \ge n_{\min} + 6m$ and $x_{2m+1} \ge n_{\min} + 6m + 2$ for all $m \ge 0$. Grouping in pairs:
- For the $k$-form: $\frac{1}{x_0} + \sum_{j=1}^{k-1} \frac{1}{x_j} \le \frac{1}{n_{\min}} + \sum_{j=1}^{k-1} \frac{1}{n_{\min} + 3j - 1} \le \frac{1}{n_{\min}} + \int_0^{k-1} \frac{dt}{n_{\min} + 3t} \le \frac{1}{n_{\min}} + \frac{1}{3}\log(1 + \frac{3k}{n_{\min}})$ (checking $j = 1$: $x_1 \ge n_{\min} + 2 = n_{\min} + 3(1) - 1$; $j = 2$: $x_2 \ge n_{\min} + 6 > n_{\min} + 5$, and in general $x_j \ge n_{\min} + 3j - 1$ for all $j \ge 1$!).
- For the amplitude form: there are at most $2$ elements in $[n_{\min}, n_{\min} + 6)$ (contributing $\le \frac{2}{n_{\min}}$), and each subsequent block $[n_{\min} + 6m, n_{\min} + 6m + 6)$ ($m \ge 1$) contributes at most $\frac{2}{n_{\min} + 6m} \le \frac{1}{3}\int_{n_{\min} + 6(m-1)}^{n_{\min} + 6m} \frac{dt}{t}$, telescoping to $\frac{2}{n_{\min}} + \frac{1}{3}\log\frac{n_{\max}}{n_{\min}}$. Dividing by $3$ yields both bounds! $\blacksquare$

### 4.2 Unconditional Tao (2019) Block-Tail Cycle Coupling

This is the **first formal bridge** directly coupling Terence Tao's (2019 / 2022) Theorem 1.1 / Proposition 1.10 machinery (`Collatz/TaoTheorem11.lean` + `Collatz/TaoSection2.lean`) to **arbitrary-wave-count** Collatz cycles:

> **Theorem 4.2 (Tao-Coupled Arbitrary-Cycle Harmonic & Diophantine Bound — 100% Unconditional, Lean-Ready)**.
> *There exist explicit constants $C_T > 0$ and $N_T \in \mathbb{N}$ (directly from `TaoTheorem11.tao_prop_110_unconditional` and `TaoSection2.tao_block_tail_of_prop110`) such that EVERY primitive nontrivial odd Syracuse cycle $\mathcal{C}$ with $n_{\min} \ge N_T$ satisfies:*
> $$S \log 2 - k \log 3 \;<\; \frac{1}{3} \sum_{j=0}^{k-1} \frac{1}{n_j} \;\le\; C_T \cdot \frac{\log n_{\max}}{(\log n_{\min})^{1/5}}.$$

*Proof (Clean ~40 LOC Lean Blueprint)*.
From `tao_block_tail_of_prop110 tao_prop_110_unconditional`, extract $X_1 \ge 2^{1001}$ and $C' > 0$ such that for all $N_0 \ge X_1^{\alpha}$ and all $x \ge N_0$:
$$\operatorname{logOddProb}(x, x^\alpha, E_{N_0}) \le C' (\log N_0)^{-1/5}, \qquad E_{N_0} := \{N \mid \forall t \in \mathbb{N},\; N_0 < \operatorname{syracuseIter} t N\}.$$
Take $N_T := \lceil X_1^{\alpha} \rceil + 2$. For any primitive cycle $\mathcal{C}$ with $n_{\min} \ge N_T$, set $N_0 := n_{\min} - 1 \ge X_1^{\alpha}$.
1. Every $n_j \in \mathcal{C}$ is odd and satisfies $n_j \in E_{N_0}$ (since its entire Syracuse orbit is $\mathcal{C}$, whose minimum is $n_{\min} > N_0$).
2. Define geometric block endpoints $x_r := n_{\min}^{\alpha^r}$ for $r = 0, 1, \dots, R - 1$, where $R \ge 1$ is minimal with $n_{\min}^{\alpha^R} \ge n_{\max}$ (so if $R \ge 2$, $\alpha^{R-1} \log n_{\min} < \log n_{\max}$, and if $R = 1$, $\log n_{\min} \le \log n_{\max}$).
3. Every $n_j \in \mathcal{C} \subset [n_{\min}, n_{\max}]$ lies in at least one `logOddSet x_r (x_r ^ taoAlpha)` ($0 \le r < R$). Thus:
   $$\sum_{j=0}^{k-1} \frac{1}{n_j} \;\le\; \sum_{r=0}^{R-1} \sum_{N \in \operatorname{logOddSet}(x_r, x_r^\alpha) \cap E_{N_0}} \frac{1}{N} \;=\; \sum_{r=0}^{R-1} \operatorname{logOddSum}(x_r, x_r^\alpha) \cdot \operatorname{logOddProb}(x_r, x_r^\alpha, E_{N_0}).$$
4. By `logOddSum_approx_sharp`, $\operatorname{logOddSum}(x_r, x_r^\alpha) \le (\alpha - 1) \log x_r = (\alpha - 1) \alpha^r \log n_{\min}$ (using $x_r \ge 2^{1001}$ to absorb the $+O(1)$ error into the factor $2$ vs $\frac{1}{2}$!).
5. Summing the finite geometric series $\sum_{r=0}^{R-1} (\alpha - 1) \alpha^r = \alpha^R - 1 < \alpha^R \le \alpha \frac{\log n_{\max}}{\log n_{\min}}$ (for $R \ge 2$, and $\alpha \le \alpha \frac{\log n_{\max}}{\log n_{\min}}$ for $R = 1$ too!), and noting $\log N_0 = \log(n_{\min} - 1) \ge \frac{1}{2}\log n_{\min}$, gives:
   $$\sum_{j=0}^{k-1} \frac{1}{n_j} \;\le\; C' \cdot 2^{1/5} \cdot \alpha \cdot \frac{\log n_{\max}}{(\log n_{\min})^{1/5}}.$$
Multiplying by $1/3$ completes the proof! $\blacksquare$

**Quantitative Gain**: Whenever $n_{\max} \ge n_{\min}^2$ (tall / large-amplitude cycles), Theorem 4.1 gives $\frac{1}{9}\log(n_{\max}/n_{\min}) = \Omega(\log n_{\max})$, whereas **Theorem 4.2 beats it by a full factor of $(\log n_{\min})^{-1/5} \to 0$**!

### 4.3 Unconditional Stretched-Exponential Period Lower Bound & Cycle-Numerator Sparsity

> **Theorem 4.3 (Unconditional Stretched-Exponential Period Lower Bound for ALL Cycles)**.
> *For EVERY nontrivial positive odd Syracuse cycle $\mathcal{C}$ (arbitrary wave count $m$, zero assumptions):*
> $$n_{\min} \;<\; \frac{k}{3} \exp\!\big(60000 (\lfloor \log_2 k \rfloor + 1)^4\big), \qquad \text{hence } \lfloor \log_2 k \rfloor + 1 \;>\; \left(\frac{\log n_{\min}}{60001}\right)^{1/4}.$$

*Proof.* Immediate 3-line combination of `LinearFormLog.linear_form_log2_log3_baker_unconditional` ($\exp(-60000(\lfloor\log_2 k\rfloor+1)^4) \le S\log 2 - k\log 3$) with $S\log 2 - k\log 3 < \frac{k}{3 n_{\min}}$ (and noting $\log k < (\lfloor \log_2 k \rfloor + 1)^4$ for all $k \ge 1$). $\blacksquare$

> **Theorem 4.4 (Exponential Sparsity of Cycle Numerators Modulo $D = 2^S - 3^k$ — 100% Unconditional)**.
> *For every $k \ge 1$ and $S := \lceil k \log_2 3 \rceil$ with $D := 2^S - 3^k > 0$, the set of all possible Syracuse cycle numerators modulo $D$,*
> $$\mathcal{R}(k, S) := \big\{W(\mathbf{A}) \bmod D \;\big|\; 0 = A_0 < A_1 < \dots < A_{k-1} < S\big\} \subseteq \mathbb{Z}/D\mathbb{Z},$$
> *has relative density in $\mathbb{Z}/D\mathbb{Z}$ bounded unconditionally by*
> $$\frac{|\mathcal{R}(k, S)|}{D} \;\le\; \frac{\binom{S - 1}{k - 1}}{2^S - 3^k} \;\le\; \frac{27}{10} \cdot \left(\frac{2.83954}{3}\right)^k \exp\!\big(60000(\lfloor \log_2 k \rfloor + 1)^4\big) \;\xrightarrow{k \to \infty}\; 0 \quad \text{exponentially fast!}$$

*Proof.* Combine the rational $x = 10/27$ stars-and-bars bound $\binom{S-1}{k-1} \le x^{-S} (x/(1-x))^k \le \frac{27}{10} (2.83954)^k$ (since $S < k\log_2 3 + 1$) with `DeepMCycles.abs_two_pow_sub_three_pow_lower_bound` ($D \ge 3^k \exp(-60000(\lfloor \log_2 k \rfloor + 1)^4)$). $\blacksquare$

---

## Part V: Attack 2 — Honest Separation of Proven Structural Laws vs Refuted / Obstructed Mechanisms

### 5.1 Four Refuted / Obstructed Mechanisms (Documented Rigorously)

#### Refuted Mechanism R1: Simultaneous Cyclic Divisibility (`D | W_r` for all `r`)
One might hope that requiring $D = 2^S - 3^k$ to divide **all** $k$ cyclic shifts $W_0, W_1, \dots, W_{k-1}$ imposes $k$ independent congruences mod $D$. **It does not**:
> **Exact Collapse Identity**: For every $0 \le r < k$,
> $$2^{a_r} W_{r+1} = 3 W_r + (2^S - 3^k) = 3 W_r + D.$$
Since $\gcd(2^{a_r}, D) = \gcd(3, D) = 1$, **$D \mid W_0 \iff \forall r,\; D \mid W_r$ identically**! Simultaneous divisibility of all cyclic shifts adds **zero** modular constraints beyond the single congruence $W_0 \equiv 0 \pmod D$.

#### Refuted Mechanism R2: Pure Euclidean Lattice Geometry (Minkowski / LLL on `∑ c_j 3^{k-1-j} ≡ 0 mod D`)
Consider the lattice $\Lambda_D = \{\mathbf{c} \in \mathbb{Z}^k : \sum_{j=0}^{k-1} c_j 3^{k-1-j} \equiv 0 \pmod D\}$ of covolume $D = 2^S - 3^k \le 3^k$. By Minkowski's theorem, $\lambda_1(\Lambda_D) \le \sqrt{k} \, D^{1/k} \le 3\sqrt{k}$. Meanwhile the actual cycle vector $(2^{A_0}, \dots, 2^{A_{k-1}})$ has Euclidean norm $\asymp 2^{A_{k-1}} \asymp 3^k$, which is **exponentially larger** than Minkowski's bound $3\sqrt{k}$. Hence Euclidean lattice reduction cannot obstruct $c_j = 2^{A_j}$ without explicitly encoding the non-convex constraint $c_j \in \{2^a\}$.

#### Refuted Mechanism R3: Joint Forward 2-Adic + Backward 3-Adic Window Double-Determinism
Could combining backward 3-adic determinism (past $r_1$ steps determine $n_j \bmod 3^{r_1}$) with forward 2-adic determinism (future $r_2$ steps determine $n_j \bmod 2^{A_{\text{fut}}(r_2)}$) beat our pure 3-adic exponent $H_2(\log_3 2) = 0.949956$? **No**:
1. Using the *same* $r$ steps gives zero extra modulus ($n_{j+r} \bmod 3^r$ is already determined by $n_j \bmod 2^{A(w)}$ via $2^{A} n_{j+r} = 3^r n_j + W$).
2. Using *disjoint* past $r_1$ and future $r_2$ steps gives CRT modulus $3^{r_1} \cdot 2^{A_{\text{fut}}(r_2)} \approx 3^{r_1 + r_2}$ while the word count grows as $\lambda(C)^{r_1 + r_2}$, preserving the **exact same** exponent $\log_3 \lambda(C)$. In fact, pure backward 3-adic determinism ($r_2 = 0$) is strictly optimal because every backward step contributes an exact factor of $3$ with zero variance, whereas $2^{a_j}$ can dip to $2^1 = 2 < 3$.

#### Refuted Mechanism R4: Harmonic / Tao Block-Tail vs Baker–Schneider on Arbitrary Polynomial-Amplitude Cycles
Confirming `#161`'s numerical stress-test: even with Theorem 4.2 (Tao block-tail), for a polynomial-amplitude cycle $n_{\max} \le n_{\min}^B$ ($B \ge 2$), the upper bound $S\log 2 - k\log 3 \le C_T B (\log n_{\min})^{4/5}$ is still **growing** with $n_{\min}$ (and even the elementary bound $\frac{k}{3 n_{\min}}$ is $\asymp n_{\min}^{\theta - 1}$ when $k \asymp n_{\min}^\theta$), whereas Baker–Schneider ($\exp(-60000(\log_2 k)^4)$) and even Rhin ($k^{-7.616}$) are far smaller once $k \ge n_{\min}^{0.12}$. Thus harmonic/Tao upper bounds alone cannot exclude arbitrary polynomial-amplitude cycles $n_{\max} \le n_{\min}^B$ when $k \in [n_{\min}^{0.12}, n_{\min}^{0.95}]$.

### 5.2 Two Proven Structural Laws from Attack 2

#### Law 5.1: Discrete Fourier / Parseval Valuation-Variance vs Amplitude Bound (100% Unconditional)
Let $y_j := \log_2 n_j$, $\bar{a} := S / k$, and $\varepsilon_j := \log_2(1 + \frac{1}{3 n_j})$. Then $y_{j+1} - y_j = -(a_j - \bar{a}) + (\varepsilon_j - \bar{\varepsilon})$. Taking discrete Fourier transforms on $\mathbb{Z}/k\mathbb{Z}$, $(e^{2\pi i \xi / k} - 1)\hat{y}(\xi) = -\hat{a}(\xi) + \hat{\varepsilon}(\xi)$ for all $1 \le \xi < k$. Since $|e^{2\pi i \xi/k} - 1| \le 2$, Parseval's identity + Popoviciu's inequality ($\operatorname{Var}(y) \le \frac{1}{4}(\max y - \min y)^2$) give:
$$\boxed{\operatorname{Var}(\mathbf{a}) = \frac{1}{k}\sum_{j=0}^{k-1} (a_j - \bar{a})^2 \;\le\; \left(\log_2\frac{n_{\max}}{n_{\min}} + \frac{1}{3 n_{\min} \log 2}\right)^2.}$$
Even better, writing $\operatorname{Var}(\mathbf{a}) = (\bar{a} - 1)(2 - \bar{a}) + \frac{1}{k}\sum_{j=0}^{k-1} (a_j - 1)(a_j - 2)$ proves that **large halvings $a_j \ge 3$ quantitatively force large logarithmic amplitude**:
$$\log_2\frac{n_{\max}}{n_{\min}} \;\ge\; \sqrt{(\bar{a}-1)(2-\bar{a}) + \frac{1}{k}\sum_{a_j \ge 3}(a_j - 1)(a_j - 2)} - \frac{1}{3 n_{\min}\log 2}.$$

#### Law 5.2: Exact `+1`-Positivity Dual Ballot-Excursion Law (100% Unconditional, Fails on `3n - 1`)
> **Theorem 5.2 (Dual Ballot-Excursion Law)**.
> *For every nontrivial positive odd Syracuse cycle $\mathcal{C}$:*
> 1. *Rotated to start at $n_0 = n_{\max}$: $2^{A_j} > 3^j$ for **every** $1 \le j \le k$.*
> 2. *Rotated to start at $n_0 = n_{\min}$: $2^{S - A_j} > 3^{k - j}$ for **every** $0 \le j < k$.*

*Proof.* (1) For $1 \le j < k$, $2^{A_j} n_j = 3^j n_0 + W_{0 \to j} > 3^j n_0 \ge 3^j n_j \implies 2^{A_j} > 3^j$ (and $j = k$ is `syracuse_cycle_pow_lt`). (2) For $0 \le j < k$, $2^{S - A_j} n_0 = 3^{k-j} n_j + W_{j \to k} > 3^{k-j} n_0 \implies 2^{S - A_j} > 3^{k-j}$. Both fail immediately on $3n - 1$'s cycle $\{5, 7\}$ ($2^3 = 8 < 9 = 3^2$). $\blacksquare$

---

## Part VI: Exact Remaining Open Walls & Lean 4 Formalization Blueprints

### 6.1 The Exact Remaining Open Wall for `NoNontrivialCycles`

Putting Parts I–V together draws the **exact map** of what we have unconditionally ruled out vs what remains open for arbitrary-wave-count positive Collatz cycles:
1. **Unconditionally eliminated**:
   - All cycles with $n_{\min} \le 917{,}504$ or $k < 2{,}966$ (`DeepCycleBound.lean`),
   - All $m$-cycles with $1 \le m \le 18$ (`DeepMCycles.lean`),
   - All Sturmian and $m$-spaced Sturmian cycles (`SturmianCycles.lean`, `NearSturmianCycles.lean`, `LinearFormLog.lean`),
   - **NEW (Theorem 1.1)**: All cycles with **$n_{\max} \le 2 n_{\min}$** (arbitrary $k$, arbitrary $m$!),
   - **NEW (Theorems 2.3–2.4)**: All cycles with **linear valuation complexity** $p_{\mathcal{C}}(r) \le 2r + 500$ (or $p_{\mathcal{C}}(r) \le \frac{12}{5} r + 1$, or $\{1,2\}$-cycles with $p_{\mathcal{C}}(r) \le 5r + 100$) — arbitrary $m = \Theta(k)$!
2. **Conditionally bounded (under Rhin $\Lambda > c k^{-\kappa}$)**:
   - **NEW (Theorem 3.2)**: All cycles with $n_{\max} \le 2.10 \, n_{\min}$ (under Rhin 1987 $\kappa = 7.616$) and $n_{\max} \le 2.02 \, n_{\min}$ (under `RhinLogBoundNat` $\kappa = 14$).
3. **The Exact Remaining Open Wall**:
   Cycles simultaneously possessing:
   - **Large wave count** ($m \ge 19$, and in fact $m = \omega(1)$),
   - **High symbolic complexity** ($p_{\mathcal{C}}(r) > 2.71 r$, i.e. positive topological entropy $\lambda > 1$ giving $k \in [n_{\min}^{0.11}, n_{\min}^{0.95}]$),
   - **Amplitude strictly above $2$** ($n_{\max} \ge 2 n_{\min} + 1$, and $> 2.10 n_{\min}$ even assuming Rhin 1987),
   - **And accidental divisibility $0 \in \mathcal{R}(k, S) \subset \mathbb{Z}/(2^S - 3^k)\mathbb{Z}$** despite the exponential sparsity $|\mathcal{R}(k, S)| / D \le (0.9466)^k e^{60000(\log_2 k + 1)^4} \to 0$ (Theorem 4.4).
   Breaking this wall requires an **explicit zero-avoidance / additive-combinatorial / exponential-sum obstruction** showing $0 \notin \{W(\mathbf{A}) \bmod (2^S - 3^k)\}$ for high-entropy vectors $\mathbf{A}$ (a problem closely aligned with open conjectures on the multiplicative subgroup $\langle 2, 3 \rangle$ and sumsets of powers of $2$ and $3$ modulo $2^S - 3^k$).

### 6.2 Concrete Lean 4 Formalization Blueprints (100% Unconditional, Zero `sorry`, Zero `native_decide`)

We propose **two clean, high-impact Lean 4 modules** that snap straight onto our existing 50-file library with zero edits to existing files:

#### Blueprint 1: `Collatz/CycleAmplitudeComplexity.lean` (~600–750 LOC)
- **Imports**: `Collatz.SturmianCycles`, `Collatz.DeepCycleBound`, `Collatz.Log23CF`, `Collatz.LinearFormLog`, `Collatz.DeepMCycles`.
- **Public Definitions**:
  - `IsPrimitiveSyracuseCycle (n₀ k : ℕ) : Prop := 1 < n₀ ∧ Odd n₀ ∧ 0 < k ∧ syracuseIter k n₀ = n₀ ∧ ∀ j, 0 < j → j < k → syracuseIter j n₀ ≠ n₀`
  - `syracuseCycleMin (n₀ k : ℕ) : ℕ`, `syracuseCycleMax (n₀ k : ℕ) : ℕ` (via `Finset.image` on `Finset.range k`).
  - `syracuseValFactorCount (n₀ k r : ℕ) : ℕ` ($= p_{\mathcal{C}}(r)$, exact `Finset.card` of `(Finset.range k).image (fun j => List.ofFn (fun i : Fin r => syracuseVal (syracuseIter (j + i.1) n₀)))`).
- **Core Public Theorems (All 100% Unconditional, Standard Foundations Only)**:
  1. `syracuse_cycle_max_gt_two_mul_min`: **Theorem 1.1** (`IsPrimitiveSyracuseCycle n₀ k → 2 * syracuseCycleMin n₀ k < syracuseCycleMax n₀ k` — zero Baker, zero Tao, zero orbit checks!).
  2. `syracuse_cycle_period_le_factorCount`: **Theorem 2.1(1)** (`2 * 3 ^ r > n_max - n_min → k ≤ syracuseValFactorCount n₀ k r`).
  3. `syracuse_cycle_max_le_three_halves_pow`: **Theorem 2.1(2)** ($n_{\max} \le (\frac{3}{2} + \frac{1}{2 n_{\min}})^{k_1} n_{\min}$).
  4. `no_nontrivial_cycle_linear_complexity_two`: **Theorem 2.3** (`(∀ r ≥ 1, syracuseValFactorCount n₀ k r ≤ 2 * r + 500) → False`).
  5. `no_nontrivial_cycle_linear_complexity_twelve_fifths`: **Theorem 2.3** (`(∀ r ≥ 1, 5 * syracuseValFactorCount n₀ k r ≤ 12 * r + 5) → False`).
  6. `no_nontrivial_one_two_cycle_complexity_five`: **Theorem 2.4** (`(∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) → (∀ r ≥ 1, syracuseValFactorCount n₀ k r ≤ 5 * r + 100) → False`).
  7. `syracuse_cycle_dual_ballot_max` & `syracuse_cycle_dual_ballot_min`: **Theorem 5.2** ($2^{A_j} > 3^j$ from $n_{\max}$, $2^{S - A_j} > 3^{k-j}$ from $n_{\min}$).
  8. `syracuse_cycle_period_baker_lower`: **Theorem 4.3** ($n_{\min} < \frac{k}{3} \exp(60000(\lfloor \log_2 k \rfloor + 1)^4)$).
  9. `syracuse_cycle_level2_subshift_period_le`: **Theorem 3.2(1)** ($n_{\max} \le \frac{21}{10} n_{\min} \implies k \le 10 \cdot n_{\min}^{2 - 3 \log_3 2}$), plus `syracuse_cycle_level2_finite_of_rhin`.
  10. `syracuse_cycle_endpoint_entropy_bound`: **Theorem 3.1** (rational $x = 10/27$ generating-function bound $k \le O(C^{2.389} n_{\min}^{0.949961})$ for all $C > 1$).

#### Blueprint 2: `Collatz/TaoCycleBounds.lean` (~250–350 LOC)
- **Imports**: `Collatz.TaoTheorem11`, `Collatz.CycleBounds`, `Collatz.DeepMCycles`.
- **Core Public Theorems (All 100% Unconditional, Standard Foundations Only)**:
  1. `syracuse_cycle_distinct_harmonic_k_bound`: **Theorem 4.1(a)** ($S \log 2 - k \log 3 < \frac{1}{9}\log(1 + \frac{3k}{n_{\min}}) + \frac{1}{3 n_{\min}}$).
  2. `syracuse_cycle_distinct_harmonic_amp_bound`: **Theorem 4.1(b)** ($S \log 2 - k \log 3 < \frac{1}{9}\log(\frac{n_{\max}}{n_{\min}}) + \frac{2}{3 n_{\min}}$).
  3. `syracuse_cycle_tao_block_tail_bound`: **Theorem 4.2** ($\exists C_T > 0, \exists N_T, n_{\min} \ge N_T \implies S \log 2 - k \log 3 \le C_T (\log n_{\min})^{-1/5} \log n_{\max}$).
  4. `syracuse_cycle_numerator_density_le`: **Theorem 4.4** (exponential sparsity of $\{W(\mathbf{A}) \bmod (2^S - 3^k)\}$).
  5. `syracuse_cycle_shift_dvd_iff`: **Exact Collapse Lemma R1** ($2^{a_r} W_{r+1} = 3 W_r + (2^S - 3^k)$ and $D \mid W_0 \iff \forall r, D \mid W_r$).

Both blueprints require **zero** `MeasureTheory`, **zero** complex analysis, **zero** `native_decide`, **zero** `set_option` overrides, and strictly standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`).
