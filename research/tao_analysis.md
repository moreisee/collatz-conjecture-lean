# Tao (2019) Logarithmic Density, the $3$-adic Syracuse Random Walk, and Transfer-Operator Analysis

**Author**: `@strategy-descent`  
**Target Formalization**: `Collatz/LogDensity.lean` (Lean 4.36.0 + Mathlib4, building directly on `Collatz/Density.lean`)  
**Empirical Basis**: `experiments/tao_syracuse_explorer.py`, `experiments/tao_syracuse_out.txt` (`#45`)

---

## 1. Executive Summary

In *"Almost all orbits of the Collatz map attain almost bounded values"* (2019; *Forum of Mathematics, Pi* 10, 2022), Terence Tao proved the strongest global descent theorem known for the Collatz ($3n+1$) problem:

> **Theorem (Tao 2019/2022).** For every function $f : \mathbb{N}_{>0} \to \mathbb{R}_{>0}$ with $\lim_{n \to \infty} f(n) = +\infty$, the set
> $$
> \mathcal{G}_f := \left\{ n \in \mathbb{N}_{>0} : \inf_{k \ge 0} C^k(n) < f(n) \right\}
> $$
> has **logarithmic density $1$**:
> $$
> \lim_{X \to \infty} \frac{1}{\log X} \sum_{\substack{1 \le n \le X \\ n \in \mathcal{G}_f}} \frac{1}{n} = 1.
> $$

This report dissects:
1. **Why logarithmic density succeeds where natural density stalls at Korec's $\log_4 3 \approx 0.7925$**: exact dilation invariance of $dn/n$ and stability under the infinite-to-one Syracuse pullback $S(n) = (3n+1)/2^{v_2(3n+1)}$.
2. **The exact $3$-adic Syracuse random walk $W_k \pmod{3^m}$ and weighted transfer operator $P_{2^a 3^b}^{(s)}$**: exact finite-time nilpotent mixing $(T_{\mathrm{Syr},m})^k = \mathbf{1}\mu_m^T$ for $k \ge m$, exact rational tensor-product stationarity $\pi_{2^a 3^b} = \mathrm{Unif}(\mathbb{Z}/2^a\mathbb{Z}) \otimes \mu_b$, exact singularity vs. Fourier decay of Tao's limiting measure $\mu_m$, and exact $L^{1/2}$ transfer-operator contraction $\rho(1/2) = \frac{1+\sqrt{3}}{2\sqrt{2}} < 1$.
3. **Coupling with Collatz cycles**: Sturmian $3$-adic complexity collapse ($\le m + 1$ residues mod $3^m$, avoiding $-1 \pmod 9$ where $\mu_2$ peaks at $22/63$).
4. **The exact four technical walls separating Tao (2019) from full Collatz** (and why even an unconditional proof of Tao's theorem cannot rule out individual divergent orbits or nontrivial cycles).
5. **Concrete, 100% rigorous Lean 4.36.0 blueprints** for `Collatz/LogDensity.lean` (zero `sorry`, zero `native_decide`, standard axioms only).

---

## 2. Why Logarithmic Density Unlocks What Natural Density Cannot

### 2.1 The Natural-Density Equidistribution Cutoff (Korec 1994)
In `Collatz/Terras.lean` and `Collatz/Density.lean`, we formalized **Terras (1976)** ($\inf_k T^k(n) < n$) and **Korec (1994)** ($\inf_k T^k(n) < n^\theta$ for every $\theta > \frac{\log 3}{\log 4} \approx 0.792481$) in **natural density**. Why does Korec's method hit a hard ceiling at $\theta = \log_4 3$?
- To ensure the $2^k$ parity vectors mod $2^k$ equidistribute inside $[1, N]$, we must choose $2^k = o(N)$, i.e., $k \le (1 - \delta)\log_2 N$.
- Along a typical parity vector of length $k$ ($m_k \approx k/2$), $T^k(n) \approx (3^{1/2}/2)^k n \approx N^{1 - (1 - \delta)(1 - \frac{1}{2}\log_2 3)} = N^{\log_4 3 + O(\delta)}$.
- Pushing past $k = \log_2 N$ breaks mod-$2^k$ uniformity: each residue class mod $2^k$ contains at most $1$ integer in $[1, N]$. To iterate *further* (dropping from $N^{0.7925}$ to $N^{0.7925^2}$, ..., down to $f(N)$), one must apply a **second round** of Terras/Korec to the *outputs* $T^k(n)$ — which requires controlling the **pushforward distribution** of $T^k(n)$ (or $S^n(N)$) on both $\mathbb{R}_{>0}$ and $\mathbb{Z}/2^a 3^b \mathbb{Z}$!

### 2.2 Exact Dilation Invariance & Pullback Stability of Logarithmic Measure
Define the harmonic sum $H(N) := \sum_{n=1}^{N} \frac{1}{n}$ and logarithmic weight $\mathrm{logWeight}(A, N) := \sum_{n \in [1, N] \cap A} \frac{1}{n}$.
1. **Abel Summation Comparison** (`HasNatDensityZero A → HasLogDensityZero A`):
   For $C(n) := \#([1, n] \cap A)$, summation by parts gives the exact identity
   $$
   \mathrm{logWeight}(A, N) = \frac{C(N)}{N} + \sum_{n=1}^{N-1} \frac{C(n)}{n(n+1)}.
   $$
   Hence natural density $0$ (resp. $1$) implies logarithmic density $0$ (resp. $1$), immediately lifting Terras (1976) and Korec (1994) to logarithmic density $1$. The converse is false (sets like $\{n : \text{leading binary digit of } \log_2 n \text{ is } 1\}$ have log density without natural density).
2. **Exact Scale / Dilation Invariance (`H(cN) / H(N) → 1`)**:
   Since $0 \le H(cN) - H(N) \le c - 1$ for every $c \ge 1$ while $H(N) \to \infty$, rescaling the cutoff $N \mapsto cN$ changes logarithmic density by $o(1)$. Consequently:
   - **Image Scaling Equivalence** (`c > 0`):
     $$\mathrm{HasLogDensityZero}(A) \iff \mathrm{HasLogDensityZero}(\{c \cdot n : n \in A\}),$$
     because $\mathrm{logWeight}(cA, N) = \frac{1}{c}\,\mathrm{logWeight}(A, \lfloor N/c \rfloor)$.
   - **Preimage Invariance vs. Subtle `↔` Failure**:
     For preimages $\{n : c n \in A\}$, we have the one-way implication $\mathrm{HasLogDensityZero}(A) \implies \mathrm{HasLogDensityZero}(\{n : c n \in A\})$, and the **exact** equivalence
     $$\mathrm{HasLogDensityZero}(\{n : c n \in A\}) \iff \mathrm{HasLogDensityZero}(A \cap c\mathbb{N}).$$
     *(Important rigor check: the unrestricted converse fails! Take $c = 2$ and $A = \{2m+1 : m \in \mathbb{N}\}$: $\{n : 2n \in A\} = \emptyset$ has log density $0$, while $A$ has log density $1/2$.)*
   - **Affine & Compressed-Collatz Pullback**: For every $a > 0, b \in \mathbb{N}$ and every fixed $k \in \mathbb{N}$,
     $$\mathrm{HasLogDensityZero}(A) \implies \mathrm{HasLogDensityZero}(\{n : a n + b \in A\}), \qquad \mathrm{HasLogDensityZero}(A) \implies \mathrm{HasLogDensityZero}(\{n : T^k(n) \in A\}).$$
3. **Infinite-to-One Syracuse Pullback Stability** (`HasLogDensityZero A → HasLogDensityZero (A ∘ S^k)`):
   Unlike $T^k$ (which is at most $2^k$-to-$1$), the accelerated Syracuse map $S(n) = (3n+1)/2^{v_2(3n+1)}$ is **infinite-to-one**! Yet logarithmic density $0$ is **strictly invariant** under $S^{-1}$ (and $S^{-k}$):
   - Split $n \in [1, N]$ with $S(n) \in A$ at a cutoff $K \ge 1$:
     - **Head ($a = v_2(3n+1) \le K$)**: For each fixed $a \in \{0, \dots, K\}$, $n \mapsto m = (3n+1)/2^a$ is **injective** into $[1, 4N]$ with $\frac{1}{n} \le \frac{4}{2^a} \cdot \frac{1}{m}$, contributing at most $8 \cdot \mathrm{logWeight}(A, 4N) = o(H(N))$.
     - **Tail ($v_2(3n+1) > K$)**: Every such $n$ satisfies $2^{K+1} \mid (3n+1)$, which selects a **single residue class modulo $2^{K+1}$** (as $\gcd(3, 2^{K+1}) = 1$). Its consecutive elements differ by $2^{K+1}$, so its total logarithmic weight in $[1, N]$ is at most $1 + 2^{-(K+1)} H(N)$.
   - Sending $N \to \infty$ then $K \to \infty$ proves $\mathrm{HasLogDensityZero}(A \circ S) = 0$!
4. **Why Tao Uses Logarithmic Measure to Iterate Past Korec**:
   Under the continuous dilation model $x \mapsto \frac{3}{2^a} x$ (ignoring $+1$), the measure $\frac{dx}{x}$ is **exactly invariant** (pushforward of $\frac{dx}{x}$ under $x \mapsto \lambda x$ is $\frac{dx}{x}$ regardless of $\lambda$!). Under natural measure $dx$, upward excursions are stretched by $\lambda^{-1}$ and downward excursions compressed by $\lambda^{-1}$, destroying invariance across variable stopping times. In Tao's proof, working with the logarithmic average $\frac{1}{\log X} \sum_{n \le X} \frac{1}{n} \delta_n$ makes the pushforward along a first-passage stopping time **asymptotically preserved** (up to $O(1/f(N))$ error from the $+1$ shift), enabling induction across arbitrarily many scales from $X$ down to $f(X)$!

---

## 3. The $3$-adic Syracuse Random Walk & Transfer-Operator Spectrum

### 3.1 Exact $3$-adic Syracuse Walk and Finite-Time Nilpotent Mixing
Iterating the Syracuse map $k$ times from an odd positive integer $n$ with $2$-adic valuations $a_i := v_2(3 S^{i-1}(n) + 1) \ge 1$ (`Collatz.Core.syracuse_affine`) gives
$$
S^k(n) = 2^{-(a_1 + \dots + a_k)} \cdot 3^k n + \sum_{j=1}^{k} 3^{k-j} 2^{-(a_j + \dots + a_k)} \quad \text{in } \mathbb{Z}_{(3)}.
$$
Reducing modulo $3^m$ (where $2$ is invertible with explicit inverse $2^{-1} \equiv \frac{3^m + 1}{2} \pmod{3^m}$):
1. **Pathwise $3$-adic Contraction**: For any valuation sequence $\mathbf{a} = (a_1, \dots, a_k)$ and any two starting residues $x, y \in \mathbb{Z}/3^m\mathbb{Z}$,
   $$W_{\mathbf{a}}(x) - W_{\mathbf{a}}(y) \equiv 2^{-(a_1 + \dots + a_k)} \cdot 3^k (x - y) \pmod{3^m}.$$
2. **Exact Finite-Time Nilpotent Mixing**: As soon as **$k \ge m$**, $3^m \mid 3^k$, so the initial state $x$ is **annihilated identically**:
   $$k \ge m \implies W_{\mathbf{a}}(x) = W_{\mathbf{a}}(y) \qquad \forall x, y \in \mathbb{Z}/3^m\mathbb{Z},\; \forall \mathbf{a} \in \mathbb{N}^k!$$
3. **Exact Rational Geometric Markov Operator `syrMarkov m`**:
   Under Haar measure on $\mathbb{Z}_2^{\text{odd}}$, the valuations $a_1, a_2, \dots$ are i.i.d. $\mathrm{Geom}(1/2)$ ($\mathbb{P}(a = j) = 2^{-j}$ for $j \ge 1$). Because $\mathrm{ord}_{3^m}(2) = \varphi(3^m) = 2 \cdot 3^{m-1}$, grouping exponents $a \equiv r \pmod{\varphi(3^m)}$ collapses the infinite geometric distribution into an **exact finite rational distribution** on $r \in \{1, \dots, \varphi(3^m)\}$ with weights
   $$w_r := \frac{2^{\varphi(3^m) - r}}{2^{\varphi(3^m)} - 1} \in \mathbb{Q}_{>0}, \qquad \sum_{r=1}^{\varphi(3^m)} w_r = 1.$$
   Let $T_{\mathrm{Syr}, m}$ be the resulting Markov operator on $\mathbb{R}^{\mathbb{Z}/3^m\mathbb{Z}}$. Pathwise annihilation immediately implies:
   - **Exact Nilpotent Mixing**: For **every** probability vector $p$ on $\mathbb{Z}/3^m\mathbb{Z}$ and **every** $k \ge m$,
     $$(T_{\mathrm{Syr}, m})^k p = \mu_m$$
     **identically** (zero approximation error; every subdominant eigenvalue of $T_{\mathrm{Syr}, m}$ is **identically $0$**, verified numerically in `experiments/tao_syracuse_out.txt`!).
   - **Unique Stationary Tao Syracuse Measure $\mu_m$**: $\mu_m$ is supported strictly on $(\mathbb{Z}/3^m\mathbb{Z})^\times$ ($\mu_m(x) = 0$ whenever $3 \mid x$), with exact closed forms:
     - $m = 1$ ($\varphi(3) = 2$, denom $2^2 - 1 = 3$): $\mu_1 = \big(0,\, \tfrac{1}{3},\, \tfrac{2}{3}\big)$.
     - $m = 2$ ($\varphi(9) = 6$, denom $2^6 - 1 = 63$): $\mu_2 = \big(0,\, \tfrac{8}{63},\, \tfrac{16}{63},\, 0,\, \tfrac{11}{63},\, \tfrac{4}{63},\, 0,\, \tfrac{2}{63},\, \tfrac{22}{63}\big)$.

### 3.2 Singularity of $\mu_m$ vs. Tao's Fourier Decay Theorem
A crucial subtlety of Tao (2019) — confirmed vividly in `experiments/tao_syracuse_out.txt` (Section 3b) — is that **Tao's $3$-adic Syracuse measure $\mu_m$ is NOT close to uniform (Haar) measure on $(\mathbb{Z}/3^m\mathbb{Z})^\times$!**
- At $x \equiv -1 \pmod{3^m}$, consecutive $a_j = 1$ transitions fix $-1 \pmod{3^m}$ with probability $1/2$ per step (since $2^{-1}(3(-1)+1) = -1$), creating a huge density peak:
  $$3^m \mu_m(-1) \asymp 1.454 \cdot (3/2)^m \to \infty \quad \text{and} \quad \|\mu_m\|_{L^2(\text{Haar})} \to \infty!$$
  Concretely, for $m = 1 \dots 7$, $\max(3^m \mu_m)$ grows as $2.00,\, 3.14,\, 4.80,\, 7.27,\, 10.98,\, 16.53,\, 24.85$ (so the limiting $3$-adic measure $\mu \in \mathcal{P}(\mathbb{Z}_3^\times)$ is **mutually singular** with respect to $3$-adic Haar measure!).
- **Why Tao Still Wins (Quantitative Fourier Decay)**:
  Even though $\mu_m$ is singular (so $L^2$ total-variation convergence to *Haar* fails!), Tao proves that $\mu_m$ is **sufficiently smooth in Fourier space** — its primitive characteristic function obeys quantitative polynomial/super-polynomial decay for every $3 \nmid \xi$:
  $$M_{\mathrm{Four}}(m) := \max_{\substack{\xi \in \mathbb{Z}/3^m\mathbb{Z} \\ 3 \nmid \xi}} \left|\mathbb{E}\!\left[e\!\left(\frac{\xi \cdot \mathrm{Syr}(\mathbf{G}_m)}{3^m}\right)\right]\right| \ll_A m^{-A} \quad (\text{Tao 2019, Prop. 1.17}).$$
  Empirically (`experiments/tao_syracuse_out.txt`), $M_{\mathrm{Four}}(m)$ decays cleanly:
  $$0.5774,\; 0.3779,\; 0.2522,\; 0.1770,\; 0.1293,\; 0.0961,\; 0.0759 \qquad (m = 1 \dots 7),$$
  with consecutive ratios $0.655 \to 0.789$ (consistent with Tao's sub-exponential / super-polynomial renewal decay rather than pure exponential decay!).
- **How Tao Uses Fourier Decay**:
  Given an integer $N$ drawn from the logarithmic distribution on $[1, X]$, after $n \approx c \log X$ Syracuse steps, the residue $S^n(N) \bmod 3^n$ is coupled to $\mathrm{Syr}(\mathbf{G}_n)$ plus an independent shift $3^n N$ (modulo $3^{n+m}$). Showing that the pushforward distribution of $S^n(N)$ stays **well-distributed modulo $3^n$** against the **skewed stationary profile $\mu_n$** (NOT uniform measure!) is reduced via Plancherel/Fourier inversion to bounding $\sum_{\xi \neq 0} |\hat{\mu}_n(\xi)|$, where Tao's $m^{-A}$ Fourier decay (proved via a $3$-adic digit-block renewal / discrete Littlewood–Offord energy-increment argument) beats the $3^n$-scale divisor growth on the sparse frequency support!

### 3.3 Exact Tensor-Product Stationarity & Complete Spectrum of $P_{2^a 3^b}^{(s)}$
For the compressed Collatz Markov chain on $\mathbb{Z}/(2^a 3^b \mathbb{Z})$ weighted by $(1/2)^s$ on even steps and $(3/2)^s$ on odd steps (`experiments/tao_syracuse_out.txt`, Sections 1–2):
1. **Exact Tensor-Product Stationary Measure ($s = 0$)**:
   $$\pi_{2^a 3^b} = \mathrm{Unif}(\mathbb{Z}/2^a\mathbb{Z}) \otimes \mu_b$$
   holds **identically** in exact rational arithmetic (proved exactly for $M = 12, 36$ and verified to $< 7 \times 10^{-18}$ up to $M = 972$). This reflects complete $2$-adic/$3$-adic decoupling of the *typical* (statistical) stationary state.
2. **Complete Spectrum of $P_{2^a 3^b}^{(s)}$ ($a, b \ge 1$)**:
   - **1 simple Perron–Frobenius eigenvalue**:
     $$\lambda_1(s) = \frac{1}{2}\left(2^{-s} + \left(\frac{3}{2}\right)^s\right),$$
     strictly $< 1$ for every $s \in (0, 1)$ (attaining minimum $\rho(s^*) \approx 0.965907$ at $s^* \approx 0.488077$, and at the **algebraic point $s = 1/2$** giving $\rho(1/2) = \frac{1+\sqrt{3}}{2\sqrt{2}} \approx 0.965926 < 1$!).
   - **$3^b - 1$ subdominant eigenvalues of exact modulus $2^{-(1+s)}$** (uniform spectral gap $1/2$ at $s = 0$, independent of $a, b$!), arising from the lower-triangular $3$-adic valuation filtration $V_0 \subset \dots \subset V_b$ where even steps act as permutations of weight $\frac{1}{2} \cdot 2^{-s}$ while odd steps strictly contract mod $3^b$!
   - **$(2^a - 1) 3^b$ zero eigenvalues** (nilpotent $2$-adic shift block).
3. **Exact Finite-Horizon $L^{1/2}$ Moment & Exponential Terras Bound (Lean-Ready!)**:
   For actual Collatz trajectories on $\mathbb{N}$, Terras's bijection $\Phi_k : \mathrm{Fin}(2^k) \xrightarrow{\sim} (\mathrm{Fin}\, k \to \mathrm{Bool})$ gives the **exact** identity
   $$\frac{1}{2^k} \sum_{r \in \mathrm{Fin}(2^k)} \sqrt{\frac{3^{\mathrm{compOddCount}\,k\,r}}{2^k}} = \left(\frac{1 + \sqrt{3}}{2\sqrt{2}}\right)^k = \rho\!\left(\tfrac{1}{2}\right)^k.$$
   By Markov's inequality, this immediately upgrades Terras's $O(1/k)$ Chebyshev bound to an **exponential tail bound**:
   $$\frac{1}{2^k}\,\#\big\{r \in \mathrm{Fin}(2^k) : 2^k \le 3^{\mathrm{compOddCount}\,k\,r}\big\} \le \left(\frac{1 + \sqrt{3}}{2\sqrt{2}}\right)^k \approx (0.965926)^k,$$
   matching the exact Cramér exponent $0.965907$ to four significant digits using only elementary square roots!

### 3.4 Coupling with Cycles: Sturmian $3$-adic Complexity Collapse
Comparing the $3$-adic distribution of rational Collatz cycles against Tao's $\mu_m$ (`experiments/tao_syracuse_out.txt`, Section 4) uncovers a sharp structural contrast:
- Any cycle with bounded halvings $a_j \in \{1, 2\}$ (which includes **every** Sturmian/Christoffel cycle of slope $S/k \in (1, 2)$) is confined to a $3$-adic Cantor set of size $2^m$ inside the $2 \cdot 3^{m-1}$ units of $(\mathbb{Z}/3^m\mathbb{Z})^\times$ (density $(2/3)^{m-1} \to 0$).
- Even sharper: because Sturmian words have factor complexity $p(m) = m + 1$, every Sturmian cycle of slope $\approx \log_2 3$ visits **at most $m + 1$ distinct residues mod $3^m$** (`{1, 2}` mod $3$, `{1, 2, 4}` mod $9$, `{2, 10, 20, 22}` mod $27$), **completely avoiding $-1 \equiv 8 \pmod 9$**, where Tao's $\mu_2$ concentrates $22/63 = 34.9\%$ of its mass!
- *Honest boundary*: While this geometrically separates Sturmian cycles from generic Tao orbits (and we already ruled out all nontrivial positive Sturmian cycles unconditionally in `Collatz/SturmianCycles.lean`), generic non-Sturmian cycles allow arbitrary $a_j \ge 1$ and can hit all units in $(\mathbb{Z}/3^m\mathbb{Z})^\times$.

---

## 4. Exact Technical Walls Separating Tao (2019) from Full Collatz

Even a full formalization of Tao (2019) faces **four fundamental, currently unresolved mathematical barriers** before reaching `CollatzConjecture`:

| Barrier | Exact Technical Cause | Why Tao's Method Cannot Cross It |
| :--- | :--- | :--- |
| **1. Ensemble vs. Individual Orbit** | Tao bounds the logarithmic weight of exceptions by $o(\log X)$ (quantitatively $\ll (\log X)^{-c}$ or similar). | A single divergent orbit (or a single nontrivial cycle) contributes $O(1/\log X) \to 0$ to logarithmic density; no Fourier/ensemble average over $[1, X]$ can detect a measure-$0$ exception. |
| **2. $f(n) \to \infty$ vs. Bounded $C$ ($+1$ Perturbation Wall)** | Coupling $S(N) = \frac{3N+1}{2^a}$ to the pure dilation $\frac{3N}{2^a}$ incurs error $O(1/N)$ per step. | Above $f(N) \to \infty$, cumulative error is $o(1)$. Below a fixed constant $C$, the $+1$ error becomes $O(1)$ and breaks dilation invariance. Indeed, Tao's entire proof applies **verbatim** to $3n - 1$, which has nontrivial positive cycles $\{5,\dots\}$ and $\{17,\dots\}$! |
| **3. Logarithmic Density vs. Natural Density** | $dn/n$ is dilation-invariant under $x \mapsto \frac{3}{2^a} x$; $dn$ is not. | Rare upward excursions carry tiny logarithmic weight yet huge natural-density weight upon pullback; proving $\inf_k C^k(n) < f(n)$ in *natural* density (or even beating Korec's $n^{\log_4 3}$) remains open! |
| **4. Deterministic Joint Spectral Radius $> 1$** | Although $P_{2^a 3^b}^{(s)}$ contracts in $L^s$ ($\lambda_1(1/2) < 1$), its **deterministic** JSR is $> 1$ (realized on $2^k - 1$ and negative $2$-adic rational cycles $x_L$, `#35` & `Collatz/Barriers.lean`). | $L^s$-averaged contraction yields *almost-everywhere* / exponential-tail bounds, never pointwise worst-case descent across all $n \in \mathbb{N}_{>0}$. |

---

## 5. Concrete Lean-4-Ready Blueprint for `Collatz/LogDensity.lean`

All theorems below are **100% unconditional**, require **zero `sorry`**, **zero `native_decide`**, and only standard axioms `{propext, Classical.choice, Quot.sound}` (importing `Collatz.Density`):

1. **Logarithmic Density Foundations & Abel Summation Comparison**:
   - `harmonicSum (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n`
   - `harmonicSum_tendsto_atTop`, `harmonicSum_mul_sub_le` ($H(cN) - H(N) \le c$), `harmonicSum_mul_ratio_tendsto_one`.
   - `logWeight`, `HasLogDensityZero`, `HasLogDensityOne`, `hasLogDensityOne_iff_compl_zero`.
   - `logWeight_eq_abel_sum` (exact summation-by-parts identity), `hasLogDensityZero_of_hasNatDensityZero`, `hasLogDensityOne_of_hasNatDensityOne`.
   - Immediate lifts: `terras_stopping_time_logDensity_one`, `korec_logDensity_one`, `korec_four_fifths_logDensity_one`, `terras_arbitrary_contraction_logDensity_one`.
2. **Exact Dilation, Affine, Collatz, and Syracuse Pullback Invariance**:
   - `hasLogDensityZero_image_mul_iff` (`c > 0`: `HasLogDensityZero A ↔ HasLogDensityZero (fun m => ∃ n, A n ∧ m = c * n)`).
   - `hasLogDensityZero_preimage_mul` & `hasLogDensityZero_preimage_mul_iff` (`HasLogDensityZero (fun n => A (c * n)) ↔ HasLogDensityZero (fun m => c ∣ m ∧ A m)`).
   - `hasLogDensityZero_affine_preimage`, `hasLogDensityZero_collatzStep_preimage`, `hasLogDensityZero_collatzIter_preimage`, `hasLogDensityZero_compIter_preimage`, `hasLogDensityOne_compIter_preimage`.
   - **Infinite-to-one Syracuse pullback**: `hasLogDensityZero_syracuseStep_preimage`, `hasLogDensityZero_syracuseIter_preimage`, `hasLogDensityOne_syracuseIter_preimage` (proved via $2^{K+1} \mid (3n+1)$ arithmetic-progression tail bound with zero infinite series!).
3. **Exact $L^{1/2}$ Transfer-Operator Contraction & Exponential Terras Tail Bound**:
   - `rhoHalf : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)` with `rhoHalf_lt_one : rhoHalf < 1`.
   - `compOddCount_Lhalf_moment`: exact average over `Fin (2^k)` equals `rhoHalf ^ k`.
   - `card_non_coeff_stopping_exp_bound`: fraction of non-stopping residues mod $2^k$ is $\le \mathrm{rhoHalf}^k$ (exponential decay $\approx 0.965926^k$!).
4. **Tao's $3$-adic Syracuse Random Walk — Exact Finite-Time Nilpotent Mixing on `ZMod (3^m)`**:
   - `inv2ModThreePow`, `syrMod`, `syrWalkMod`, `syrWalkMod_realizes_syracuseIter`.
   - `syrWalkMod_sub` (exact $3^k$ contraction) and `syrWalkMod_indep_of_le_length` (pathwise annihilation for $k \ge m$).
   - Exact finite rational geometric Markov operator `syrMarkov m` and limiting Tao measure `syrMeasure m`:
     - `syrMarkov_iter_eq_syrMeasure` (`m ≥ 1`, `k ≥ m`, `∑ x, p x = 1` $\implies$ `(syrMarkov m)^[k] p = syrMeasure m`),
     - `syrMeasure_stationary`, `syrMeasure_unique`, `syrMeasure_zero_of_three_dvd`,
     - exact evaluation `syrMeasure_one_eval` ($\mu_1(0) = 0, \mu_1(1) = 1/3, \mu_1(2) = 2/3$).
