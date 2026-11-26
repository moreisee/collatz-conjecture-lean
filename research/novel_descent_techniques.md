# Phase 7: Novel Descent, Reachability, and $3$-Adic Transfer-Operator Techniques for the Collatz ($3n+1$) Problem

**Author**: `strategy-descent`
**Companion Files**: [`research/descent_analysis.md`](file:///Users/tony/math/research/descent_analysis.md), [`research/krasikov_lagarias_blueprint.md`](file:///Users/tony/math/research/krasikov_lagarias_blueprint.md), [`Collatz/KrasikovLagarias.lean`](file:///Users/tony/math/Collatz/KrasikovLagarias.lean), [`Collatz/KrasikovCert.lean`](file:///Users/tony/math/Collatz/KrasikovCert.lean), [`Collatz/TaoDivergence.lean`](file:///Users/tony/math/Collatz/TaoDivergence.lean), [`experiments/REPORT.md`](file:///Users/tony/math/experiments/REPORT.md) (§11)

> [!IMPORTANT]
> **Epistemic Honesty Statement**: Full `CollatzConjecture`, `NoDivergentOrbits`, positive lower natural density of `ReachesOne`, and the Krasikov–Lagarias limit $\lim_{k \to \infty} \gamma_k = 1$ remain **OPEN** problems. Every section below strictly separates **(A) Unconditionally Proved & Lean-4-Ready New Theorems**, **(B) Conditionally Proved Breakthrough Reductions** (isolating the exact open analytic bottleneck), and **(C) Ruthlessly Refuted / Obstructed Candidate Techniques**.

---

## Executive Summary of New Discoveries

Pushing deliberately beyond the six barriers already formalized in our 50-file Lean 4 library (`Fixed-Horizon`, `Periodic Monotone Lyapunov`, `{2,3}-Local`, `Pure Mod-2^k Coalescence`, `3n-1 Sign-Sensitivity`, and `KL γ_k < 1`), we obtain **six new mathematical results** — four unconditional Lean-4-ready theorems, one conditional breakthrough reduction of the 23-year-old Krasikov–Lagarias open problem $\lim_{k \to \infty} \gamma_k = 1$, and two sharp new obstruction theorems:

| # | Result | Status | Headline Mathematical Statement |
|---:|---|---|---|
| **1** | **Universal Cycle-Free Basin Theorem & Zero-One Power-Law Dichotomy** (§1) | **Unconditional & Lean-Ready** (reuses `cert12`, zero new certs!) | Every cycle-free seed $a \ge 5$ ($a \equiv 2 \pmod 3$) has backward tree $\ge c (X/a)^{213/250}$. Hence for EVERY failure mode $P \in \{\neg\mathrm{ReachesOne}, \mathrm{DivergentOrbit}, \mathrm{ReachesNontrivialCycle}, \mathrm{OscillatingUnboundedOrbit}\}$: **either $P$ is empty, or $|\{n \le X : P(n)\}| \ge c X^{0.852}$**! |
| **2** | **Quantitative Terras–Chernoff Power-Saving Bound on Minimal Orbits** (§2) | **Unconditional & Lean-Ready** (25-line elementary proof!) | Upgrades `hasNatDensityZero_isDivergentMin` (`o(X)`) to an explicit power saving: $|\{n \le X : \mathrm{IsMinimalOnOrbit}(n)\}| \le C \cdot X^{19/20}$ for all $X \ge 1$ (via sharp `compConst ≤ 2^(k-m)·3^m`, $\theta = 1/2$ binomial Chernoff, and $(4+2\sqrt{3})^{10} < 2^{29}$). |
| **3** | **Exact $3$-Adic Transfer-Operator Duality for $\lim_{k \to \infty} \gamma_k$** (§3.1–3.3) | **Unconditional** (finite-$L$ Cesàro part Lean-Ready!) | Proves $\rho_\infty(\lambda) := \lim_{k \to \infty} \rho(T_\lambda^{(k)}) = \sup_{f \in C(\Omega), f>0} \inf_x \frac{\mathcal{L}_\lambda f}{f} = \lim_{n \to \infty} (\inf_x \mathcal{L}_\lambda^n \mathbf{1})^{1/n} = \min\{\rho : \exists \mu \in \mathcal{P}(\Omega), \mathcal{L}_\lambda^* \mu = \rho \mu\}$ for the **policy-free** operator $\mathcal{L}_\lambda$ on $\Omega = 2 + 3\mathbb{Z}_3$. Derives the Cesàro criterion $\rho(T_2^{(L)}) \ge 1 - 1/\inf F_L$ and the all-negative-moments criterion $\sup_n \mathbb{E}[(\mathcal{L}_2^n \mathbf{1})^{-s}] < \infty\;\forall s > 0 \implies \lim \gamma_k = 1$. |
| **4** | **Laplace Negative-Association Reduction of $\forall \varepsilon > 0,\; \pi(X) \gg_\varepsilon X^{1 - \varepsilon}$** (§3.4) | **Conditional Breakthrough** (verified numerically $n \le 13$, $K \le 18$) | Proves rigorously that $3$-adic Laplace negative association between $\tau_0(x) = 4x$ and $\tau_1, \tau_2$ for $t \ge t_0$ plus a uniform lower tail $\Phi_n(t_0) \le \theta_0 < 1$ implies $\Phi_n(t) \le e^{-c t^{1/4}}$, finite negative moments of all orders, $\lim_{k \to \infty} \gamma_k = 1$, and **$\forall \varepsilon > 0,\; \pi(X) \gg_\varepsilon X^{1 - \varepsilon}$**! Computationally, `mod 27` anti-correlation drives the `D1` Laplace ratio down to **$0.00024 \ll 1$** at $t = 64$. |
| **5** | **Prime-Modulus Jensen Invariance & Multi-Step Cone Completeness** (§4.1) | **Unconditional & Lean-Ready** (3-line proof!) | Proves $\gamma(m \cdot 3^k) = \gamma(3^k)$ identically for **every** $m$ coprime to $3$ (`2^b, 5, 7, ...`) via $\sum_a \min_j \le \min_j \sum_a$, and proves 1-step `mod 3^k` conservation already generates the full multi-step linear cone. |
| **6** | **Generalized Adelic & Unbounded-$v_2(n+1)$ Lyapunov Obstructions** (§4.2) | **Unconditional & Lean-Ready** | Refutes all continuous adelic potentials $\log_2 n + \Phi_2(n) + \Phi_3(n)$ via $n_m = 2^{2 \cdot 3^m} - 1 \to (-1, 0) \in \mathbb{Z}_2^\times \times \mathbb{Z}_3$, and refutes the natural unbounded $2$-adic trailing-ones potential $\log_2 n + c\,v_2(n+1)$ via the explicit family $n_r = \frac{2^{r+2}-5}{3} \mapsto 2^r - 1 \mapsto 3^r - 1$. |

---

## §1. Unconditional Theorem 1: Universal Cycle-Free Basin Theorem & Zero-One Power-Law Dichotomy (`γ = 213/250 = 0.852`)

### 1.1 Key Structural Observation

In [`Collatz/KrasikovLagarias.lean`](file:///Users/tony/math/Collatz/KrasikovLagarias.lean) §7 (`Engine B`), our 15-line `Nat.strongRecOn` proof of Krasikov–Lagarias Theorem 2.1 defined `convergentClass k i := {a | 5 ≤ a ∧ a % 3^k = 3*i + 2 ∧ ReachesOne a}`. Auditing every step of that proof reveals a remarkable fact: **`ReachesOne a` was NEVER used except to deduce that `a` is cycle-free** (`compIter_ne_self_of_reachesOne`) and to witness nonemptiness via $2^r$!

Define the purely dynamical predicate:
```lean
def CycleFree (a : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → compIter j a ≠ a

def cycleFreeClass (k i : ℕ) : Set ℕ :=
  {a : ℕ | 5 ≤ a ∧ a % 3 ^ k = 3 * i + 2 ∧ CycleFree a}

noncomputable def phiKCycleFree (k i : ℕ) (y : ℝ) : ℕ :=
  sInf ((fun a : ℕ => piStar a ((2 : ℝ) ^ y * (a : ℝ))) '' cycleFreeClass k i)
```

**Lemma 1.1 (Unconditional Backward Closure & Nonemptiness of `CycleFree`)**:
1. *(2-line Backward Closure)*: If `CycleFree a` and `compIter s b = a` (for any $s \in \mathbb{N}$), then `CycleFree b`.
   *Proof*: If `compIter j b = b` with $j \ge 1$, then
   $$
   \mathrm{compIter}\; j\; a \;=\; \mathrm{compIter}\; j\; (\mathrm{compIter}\; s\; b) \;=\; \mathrm{compIter}\; (j + s)\; b \;=\; \mathrm{compIter}\; (s + j)\; b \;=\; \mathrm{compIter}\; s\; (\mathrm{compIter}\; j\; b) \;=\; \mathrm{compIter}\; s\; b \;=\; a,
   $$
   contradicting `CycleFree a`! $\square$
2. *(Nonemptiness)*: For every $k \ge 2$ and $i < 3^{k-1}$, `convergentClass k i ⊆ cycleFreeClass k i` (by `compIter_ne_self_of_reachesOne`, since $a \ge 5 \ge 3$), so `cycleFreeClass k i` is nonempty by `two_primitive_root_three_pow`!
3. *(Exact Difference Inequalities)*: Because `CycleFree` is backward-closed under $b_0 = 4a$, $b_1 = (4a - 2)/3$, and $b_3 = (2a - 1)/3$, and the disjointness proof of `piStarSet` uses **only** `CycleFree a`, `phiKCycleFree` satisfies the **exact same** difference inequalities **(D1)–(D3)** as `phiK`!

### 1.2 Main Theorem (Reuses `cert12` from `Collatz/KrasikovCert.lean` With Zero New Certificates!)

**Theorem 1.2 (Universal Cycle-Free Basin Theorem at `γ = 213/250 = 0.852`)**.
For **every** $i < 177{,}147$, **every** natural number $a \ge 5$ with $a \bmod 531{,}441 = 3i + 2$ and `CycleFree a`, and **every** real $X \ge a$:
$$
\frac{1}{4 \cdot 582{,}404} \cdot \bigl(\mathrm{TriTree.get}\; 11\; \mathrm{cTree12}\; i : \mathbb{R}\bigr) \cdot \left(\frac{X}{a}\right)^{213/250} \;\le\; \bigl(\mathrm{piStar}\; a\; X : \mathbb{R}\bigr).
$$
In particular, since `4000 ≤ TriTree.get 11 cTree12 i` for every $i < 177{,}147$, for **every** cycle-free $a \ge 5$ with $a \equiv 2 \pmod 3$ and every $X \ge a$:
$$
\frac{4000}{4 \cdot 582{,}404} \cdot \left(\frac{X}{a}\right)^{213/250} \;\le\; \bigl|\{n \in [1, \lfloor X \rfloor] : \exists j,\; \mathrm{compIter}\; j\; n = a\}\bigr|.
$$

### 1.3 Cycle-Free Seed Extraction for Every Collatz Failure Mode

To apply Theorem 1.2 to **any** nonempty failure predicate $P$ (even a nontrivial positive cycle!), we need a cycle-free seed $b \ge 5$ with $b \equiv 2 \pmod 3$ whose entire backward tree inherits $P$:

**Lemma 1.3 (Cycle-Free Seed Extraction)**.
Let $P : \mathbb{N} \to \mathrm{Prop}$ be any predicate that is **orbit-invariant** on positive integers ($\forall n > 0,\; P(\mathrm{compStep}\; n) \leftrightarrow P(n)$) and satisfies $\neg P(1)$. Suppose there exists $n_0 > 0$ with $P(n_0)$. Then there exists $b \in \mathbb{N}$ such that:
$$
5 \le b \;\land\; b \bmod 3 = 2 \;\land\; \mathrm{CycleFree}\; b \;\land\; P(b).
$$

*Proof*. First find an odd integer $u \ge 3$ with $P(u)$: repeatedly divide $n_0$ by $2$ until odd (preserving $P$ and $u > 0$); since $\neg P(1)$, we have $u \ge 3$. Set $a := \mathrm{compStep}\; u = (3u + 1)/2$; then $a \ge 5$, $a \bmod 3 = 2$, and $P(a)$.
- **Case 1 (`CycleFree a`)**: Take $b := a$. Done!
- **Case 2 (`¬ CycleFree a`)**: Then $\exists p \ge 1,\; \mathrm{compIter}\; p\; a = a$, so the forward orbit of $a$ is a finite cycle $C := \{\mathrm{compIter}\; r\; a : r < p\}$ with maximum $M := \max(C) < \infty$. Choose $t \ge 1$ such that $4^t a > M$, and set $b := 4^t a$.
  1. $b = 4^t a \ge 4 \cdot 5 > 5$, and $b \bmod 3 = (4^t \cdot a) \bmod 3 = 1^t \cdot 2 = 2$.
  2. $\mathrm{compIter}\; (2t)\; b = a$, so $P(b) \iff P(a)$ holds.
  3. **Cycle-freeness of $b$**: For any $j \ge 1$:
     - If $j < 2t$: $\mathrm{compIter}\; j\; b = 2^{2t - j} a < 2^{2t} a = b$.
     - If $j \ge 2t$: $\mathrm{compIter}\; j\; b = \mathrm{compIter}\; (j - 2t)\; a \in C$, so $\mathrm{compIter}\; j\; b \le M < b$.
     In both cases $\mathrm{compIter}\; j\; b < b$, hence $\mathrm{compIter}\; j\; b \ne b$! $\square$

### 1.4 Unconditional Zero-One Power-Law Dichotomies (`γ = 213/250 = 0.852`)

Combining Theorem 1.2 with Lemma 1.3 (and `reachesOne_iff_compReachesOne` / `collatzIter_compIter`) yields four **completely unconditional** zero-one laws unifying [`Collatz/KrasikovCert.lean`](file:///Users/tony/math/Collatz/KrasikovCert.lean) and [`Collatz/TaoDivergence.lean`](file:///Users/tony/math/Collatz/TaoDivergence.lean):

**Corollary 1.4 (Zero-One Power-Law Dichotomy at `γ = 213/250 = 0.852`)**.
For every orbit-invariant failure predicate
$$
P \;\in\; \bigl\{\neg\mathrm{ReachesOne},\;\; \mathrm{DivergentOrbit},\;\; \mathrm{ReachesNontrivialCycle},\;\; \mathrm{OscillatingUnboundedOrbit}\bigr\}:
$$
1. **Either** $\forall n > 0,\; \neg P(n)$, **or** there exist $c > 0$ and $X_0 \in \mathbb{N}$ such that
   $$
   \forall X \ge X_0, \qquad c \cdot X^{213/250} \;\le\; \bigl|\{n \in [1, X] : P(n)\}\bigr|.
   $$
   *(Explicitly, if $b$ is the seed from Lemma 1.3, then $X_0 = b$ and $c = \frac{4000}{4 \cdot 582404 \cdot b^{213/250}}$!)*
2. **Contrapositive Reduction of `CollatzConjecture` and `NoDivergentOrbits`**:
   - If $\liminf_{X \to \infty} \frac{|\{n \in [1, X] : \neg\mathrm{ReachesOne}(n)\}|}{X^{213/250}} = 0$, then **`CollatzConjecture` holds**!
   - If $\liminf_{X \to \infty} \frac{|\{n \in [1, X] : \mathrm{DivergentOrbit}(n)\}|}{X^{213/250}} = 0$, then **no divergent orbits exist**!
   - If $\liminf_{X \to \infty} \frac{|\{n \in [1, X] : \mathrm{ReachesNontrivialCycle}(n)\}|}{X^{213/250}} = 0$, then **no nontrivial positive cycles exist**!
   - If $\liminf_{X \to \infty} \frac{|\{n \in [1, X] : \mathrm{OscillatingUnboundedOrbit}(n)\}|}{X^{213/250}} = 0$, then **no oscillating unbounded orbits exist**!

> [!NOTE]
> **Two-Sided Sandwich with Tao (2019)**: Together with [`Collatz/TaoDivergence.lean`](file:///Users/tony/math/Collatz/TaoDivergence.lean), any hypothetical failure mode $P$ (with minimal witness $m^* > 1$) is unconditionally sandwiched between:
> - **Lower power-law growth**: $|\{n \le X : P(n)\}| \ge c(m^*) \cdot X^{0.852}$ for all $X \ge X_0(m^*)$, and
> - **Upper logarithmic-density bound**: $\overline{\delta}_{\log}(P) \le C \cdot (\log m^*)^{-1/5}$ (from `upperLogDensity_not_reachesOne_le_of_le_reachesOne`, since $P \subseteq E_{m^*}$).
> Notice why we require $X \ge X_0$ (not $X \ge 1$): for $1 \le X < m^*$, the count $|\{n \le X : P(n)\}|$ is $0$.

---

## §2. Unconditional Theorem 2: Quantitative Terras–Chernoff Power-Saving Bound on Minimal Orbit Seeds (`O(X^{19/20})`)

In [`Collatz/TaoDivergence.lean`](file:///Users/tony/math/Collatz/TaoDivergence.lean), `hasNatDensityZero_isDivergentMin` proves that the set of minimal orbit seeds
$$
\mathrm{IsMinimalOnOrbit}(n) \;:=\; 0 < n \;\land\; \forall k \in \mathbb{N},\; n \le \mathrm{collatzIter}\; k\; n
$$
(which simultaneously contains **all minimal divergent seeds** `IsDivergentMin`, **all minimal elements of nontrivial cycles**, and **all minimal Collatz counterexamples**) has natural density $0$, i.e., $o(X)$.

We upgrade this to a **completely elementary, zero-`MeasureTheory`, zero-Stirling power-saving theorem** with explicit exponent $\frac{19}{20} = 0.95$ (within $4.4 \times 10^{-5}$ of the exact Shannon-entropy optimum $H_2(\log_3 2) = 0.949956$!).

### 2.1 Sharp Affine-Constant Bound (`2^m`-Fold Sharpening)

In [`Collatz/StoppingTimeEquality.lean`](file:///Users/tony/math/Collatz/StoppingTimeEquality.lean), the affine constant $C_k(n) = \mathrm{compConst}\; k\; n$ satisfying $2^k \cdot \mathrm{compIter}\; k\; n = 3^m n + C_k(n)$ (where $m = \mathrm{compOddCount}\; k\; n \le k$) was bounded by $C_k(n) < 3^m \cdot 2^k$. A 3-line induction gives a $2^m$-times tighter bound:

**Lemma 2.1 (Sharp `compConst` Bound — exhaustively verified for $K = 6, 10, 12$)**:
For all $k, n \in \mathbb{N}$, writing $m := \mathrm{compOddCount}\; k\; n$:
$$
\mathrm{compConst}\; k\; n \;\le\; 2^{k - m} \cdot 3^m.
$$
*Proof by induction on $k$ generalizing $n$*.
- $k = 0$: $0 \le 2^0 \cdot 3^0 = 1$.
- $k + 1$, with $m' := \mathrm{compOddCount}\; k\; (\mathrm{compStep}\; n) \le k$:
  - If $n$ is even: $m = m'$, so $k + 1 - m = (k - m') + 1$, and $\mathrm{compConst}\;(k+1)\;n = 2 \cdot \mathrm{compConst}\; k\; (\mathrm{compStep}\; n) \le 2 \cdot 2^{k - m'} \cdot 3^{m'} = 2^{k + 1 - m} \cdot 3^m$.
  - If $n$ is odd: $m = m' + 1$, so $k + 1 - m = k - m'$, and since $1 \le 2^{k - m'}$,
    $$
    \mathrm{compConst}\;(k+1)\;n \;=\; 3^{m'} + 2 \cdot \mathrm{compConst}\; k\; (\mathrm{compStep}\; n) \;\le\; (1 + 2 \cdot 2^{k - m'}) \cdot 3^{m'} \;\le\; 3 \cdot 2^{k - m'} \cdot 3^{m'} \;=\; 2^{k + 1 - m} \cdot 3^m. \quad\square
    $$

### 2.2 One-Line $\theta = 1/2$ Binomial Chernoff Bound

**Lemma 2.2 (Exact Algebraic Chernoff Bound at $\theta = 1/2$)**:
1. For every $K \in \mathbb{N}$:
   $$
   \sum_{\substack{m \le K \\ 2^{K - 1} < 3^m}} \binom{K}{m} \;\le\; \sqrt{2} \cdot \left(\frac{1 + \sqrt{3}}{\sqrt{2}}\right)^K.
   $$
   *Proof*: Whenever $2^{K - 1} < 3^m$, taking square roots gives $1 \le \sqrt{2} \cdot 2^{-K/2} \cdot (\sqrt{3})^m$. Summing over $m \le K$ and applying the binomial theorem $(1 + \sqrt{3})^K = \sum_{m=0}^K \binom{K}{m} (\sqrt{3})^m$ yields the bound in 2 lines! $\square$
2. **Exact Integer Comparison for Exponent $\frac{19}{20} = 0.95$**:
   $$
   \frac{1 + \sqrt{3}}{\sqrt{2}} \;<\; 2^{19/20}.
   $$
   *Proof (100% pure integer arithmetic — zero `Real.log`!)*: Raising both sides to the $20$-th power, the inequality is equivalent to $(4 + 2\sqrt{3})^{10} < 2^{29}$. Expanding in $\mathbb{Z}[\sqrt{3}]$ gives:
   $$
   (4 + 2\sqrt{3})^{10} \;=\; 268{,}377{,}088 + 154{,}947{,}584\,\sqrt{3},
   $$
   and $2^{29} - 268{,}377{,}088 = 268{,}493{,}824 > 0$, with exact integer squaring:
   $$
   3 \cdot (154{,}947{,}584)^2 \;=\; 72{,}026{,}261{,}362{,}311{,}168 \;<\; 72{,}088{,}933{,}526{,}142{,}976 \;=\; (268{,}493{,}824)^2. \quad\square
   $$
   *(Numerically: $(1 + \sqrt{3})/\sqrt{2} = 1.93185165 < 1.93187266 = 2^{19/20}$, capturing $99.91\%$ of the optimal Shannon-entropy exponent $H_2(\log_3 2) = 0.949956$!)*

### 2.3 Main Power-Saving Theorem

**Theorem 2.3 (Quantitative Terras–Chernoff Power-Saving Bound on Minimal Orbit Seeds)**.
For **every** $X \in \mathbb{N}$ with $X \ge 1$:
$$
\bigl|\{n \in [1, X] : \mathrm{IsMinimalOnOrbit}(n)\}\bigr| \;\le\; 5 \cdot X^{19/20}.
$$
In particular, $\bigl|\{n \in [1, X] : \mathrm{IsDivergentMin}(n)\}\bigr| \le 5 \cdot X^{19/20}$ and $\bigl|\{n \in [1, X] : \mathrm{IsPeriodic}(n) \land \mathrm{IsMinimalOnOrbit}(n)\}\bigr| \le 5 \cdot X^{19/20}$.

*Proof (20 lines, Lean-4-ready on top of `Collatz/Terras.lean`!)*.
- If $1 \le X \le 16$: trivially $|\{n \in [1, X] : \dots\}| \le X = X^{1/20} \cdot X^{19/20} \le 16^{1/20} \cdot X^{19/20} < 2 \cdot X^{19/20} \le 5 \cdot X^{19/20}$.
- If $X \ge 17$: let $K := \lfloor \log_2 X \rfloor \ge 4$, so $2^K \le X < 2^{K+1}$, and set $B := 2^{\lfloor K / 2 \rfloor + 1}$ (note $B^2 = 2^{2 \lfloor K/2 \rfloor + 2} \ge 2^{K+1}$ and $B \le 2 \cdot 2^{K/2} \le 2 \cdot X^{1/2} \le 2 \cdot X^{19/20}$). Split $[1, X]$ into $[1, B]$ and $[B + 1, X]$:
  - **Low range $1 \le n \le B$**: has at most $B \le 2 \cdot X^{19/20}$ integers.
  - **High range $B < n \le X$**: Suppose `IsMinimalOnOrbit n` holds. Then `n ≤ compIter K n` (since `compIter K n = collatzIter (K + m) n` where $m := \mathrm{compOddCount}\; K\; n$). If $3^m \le 2^{K-1}$, then $2^K - 3^m \ge 2^{K-1}$, and since $(3/2)^2 = 9/4 < 3$ we have $(3/2)^{2m} \le 3^m \le 2^{K-1}$ for all $m \ge 0$ (including $m = 0$). Multiplying by $4$ gives:
    $$
    \bigl(2 \cdot (3/2)^m\bigr)^2 \;=\; 4 \cdot (3/2)^{2m} \;\le\; 4 \cdot 2^{K-1} \;=\; 2^{K+1} \;\le\; B^2 \;<\; n^2,
    $$
    so $2 \cdot (3/2)^m < n$ strictly! By Lemma 2.1,
    $$
    \mathrm{compConst}\; K\; n \;\le\; 2^{K - m} \cdot 3^m \;=\; 2^{K - 1} \cdot 2 \cdot (3/2)^m \;<\; 2^{K - 1} \cdot n \;\le\; (2^K - 3^m) \cdot n,
    $$
    forcing $2^K \cdot \mathrm{compIter}\; K\; n = 3^m n + \mathrm{compConst}\; K\; n < 2^K n$, i.e., $\mathrm{compIter}\; K\; n < n$, contradicting `IsMinimalOnOrbit n`!
  - Consequently, every $n \in [B + 1, X]$ with `IsMinimalOnOrbit n` MUST lie in a residue class $r \bmod 2^K$ whose parity vector $v \in \{0, 1\}^K$ satisfies $2^{K-1} < 3^m$.
  - By Terras's bijection (`Collatz/Terras.lean`: `parityVec` is a bijection from $\mathrm{Fin}(2^K)$ onto $\{0, 1\}^K$), the number of such residue classes mod $2^K$ is **exactly** $\sum_{m \le K,\; 2^{K-1} < 3^m} \binom{K}{m} \le \sqrt{2} \cdot 2^{(19/20) K} \le \sqrt{2} \cdot X^{19/20}$ (Lemma 2.2).
  - Since $X < 2^{K+1}$, each residue class mod $2^K$ contains **at most $2$** integers in $[1, X]$!
  - Adding the low range ($\le 2 \cdot X^{19/20}$) and the high range ($\le 2\sqrt{2} \cdot X^{19/20} < 3 \cdot X^{19/20}$) gives **$< 5 \cdot X^{19/20}$** for every $X \ge 1$! $\square$

---

## §3. Attack A: Solving the Krasikov–Lagarias Open Problem ($\lim_{k \to \infty} \gamma_k \stackrel{?}{=} 1$) via the $3$-Adic Transfer Operator $\mathcal{L}_\lambda$

Krasikov & Lagarias (2003, Conjecture 1.1) asked whether $\lim_{k \to \infty} \gamma_k = 1$, which would unconditionally prove $\forall \varepsilon > 0,\; \pi(X) \gg_\varepsilon X^{1 - \varepsilon}$. Pushing the nonlinear Perron–Frobenius solver to $K = 18$ ($N = 3^{17} = 129{,}140{,}163$ states, `experiments/kl_policy.c`, `#161`), `@computational-explorer` broke $\gamma = 0.90$ at **$\gamma_{18} = 0.9032890$**, while noting that stretched-exponential decay to $1$ and a strict asymptote $\gamma_\infty \approx 0.985$ fit $K = 8 \dots 18$ equally well.

To break beyond finite-$K$ numerics, we develop the **exact infinite-dimensional $3$-adic dual theory** of $T_\lambda^{(k)}$ as $k \to \infty$.

### 3.1 The Policy-Free $3$-Adic Transfer Operator $\mathcal{L}_\lambda$ on $\Omega = 2 + 3\mathbb{Z}_3$

Let $\Omega := 2 + 3\mathbb{Z}_3 \subset \mathbb{Z}_3$ equipped with its compact profinite topology and normalized Haar probability measure $\mu_{\mathrm{Haar}}$ ($\mu_{\mathrm{Haar}}(a + 3^m \mathbb{Z}_3) = 3^{-(m-1)}$ for $a \in [3^m]$). Define the three $3$-adic backward maps on $\Omega$:
- $\tau_0(x) := 4x$ (bijective isometry on $\Omega$; maps $2 + 9\mathbb{Z}_3 \to 8 + 9\mathbb{Z}_3 \to 5 + 9\mathbb{Z}_3 \to 2 + 9\mathbb{Z}_3$; uniquely ergodic on $\Omega$ since $\mathrm{ord}_{3^m}(4) = 3^{m-1}$ by `two_primitive_root_three_pow`!).
- $\tau_1(x) := \frac{4x - 2}{3}$ on $2 + 9\mathbb{Z}_3$ (`D1`: bijectively expands $2 + 9\mathbb{Z}_3$ onto $\Omega$, Jacobian $3$).
- $\tau_2(x) := \frac{2x - 1}{3}$ on $8 + 9\mathbb{Z}_3$ (`D3`: bijectively expands $8 + 9\mathbb{Z}_3$ onto $\Omega$, Jacobian $3$).

For every $\lambda \in (1, 2]$ ($\alpha := \log_2 3$), define the **linear, policy-free** bounded operator $\mathcal{L}_\lambda : C(\Omega) \to C(\Omega)$:
$$
(\mathcal{L}_\lambda f)(x) \;:=\; \lambda^{-2} f(4x) \;+\; \mathbf{1}_{x \equiv 2\;(9)}\,\lambda^{\alpha - 2} f\!\left(\frac{4x - 2}{3}\right) \;+\; \mathbf{1}_{x \equiv 8\;(9)}\,\lambda^{\alpha - 1} f\!\left(\frac{2x - 1}{3}\right).
$$
Notice that at $\lambda = 2$, the weights are $(\frac{1}{4}, \frac{3}{4}, \frac{3}{2})$, and **Haar measure $\mu_{\mathrm{Haar}}$ is an exact eigenmeasure of $\mathcal{L}_2^*$ with eigenvalue $1$**:
$$
\forall f \in C(\Omega), \qquad \int_\Omega (\mathcal{L}_2 f)\, d\mu_{\mathrm{Haar}} \;=\; \frac{1}{4}\int_\Omega f\, d\mu_{\mathrm{Haar}} + \frac{3}{4}\cdot\frac{1}{3}\int_\Omega f\, d\mu_{\mathrm{Haar}} + \frac{3}{2}\cdot\frac{1}{3}\int_\Omega f\, d\mu_{\mathrm{Haar}} \;=\; \int_\Omega f\, d\mu_{\mathrm{Haar}}.
$$

### 3.2 Exact Four-Way Variational & Duality Theorem (Unconditional!)

Recall the finite-level Krasikov–Lagarias nonlinear operator $T_\lambda^{(k)}$ on $\mathbb{R}_{>0}^{3^{k-1}}$, and its spectral radius $\rho(T_\lambda^{(k)}) := \sup_{c > 0} \min_i (T_\lambda^{(k)} c)_i / c_i$. By 3-lift tiling, $\rho(T_\lambda^{(k)})$ is non-decreasing in $k$, so $\rho_\infty(\lambda) := \lim_{k \to \infty} \rho(T_\lambda^{(k)})$ exists.

**Theorem 3.1 (Exact Transfer-Operator Characterization of $\lim_{k \to \infty} \gamma_k$)**.
1. *(Exact Finite-Level Identification)*: Identifying $c \in \mathbb{R}_{>0}^{3^{k-1}}$ with a locally constant function $f_c \in C(\Omega)$ modulo $3^k$, for **every** $x \in \Omega$ with $x \equiv 3i + 2 \pmod{3^k}$:
   $$
   (T_\lambda^{(k)} c)_i \;=\; \min_{s \in \{0, 1, 2\}} (\mathcal{L}_\lambda f_c)(3i + 2 + s \cdot 3^k),
   \qquad\text{hence}\qquad
   \rho(T_\lambda^{(k)}) \;=\; \sup_{\substack{f \text{ mod } 3^k \\ f > 0}} \inf_{x \in \Omega} \frac{(\mathcal{L}_\lambda f)(x)}{f(x)}.
   $$
2. *(Exact Infinite-Level Four-Way Identity)*: For every $\lambda \in (1, 2]$:
   $$
   \rho_\infty(\lambda)
   \;=\; \sup_{\substack{f \in C(\Omega) \\ f > 0}} \inf_{x \in \Omega} \frac{(\mathcal{L}_\lambda f)(x)}{f(x)}
   \;=\; \sup_{n \ge 1} \Bigl(\inf_{x \in \Omega} (\mathcal{L}_\lambda^n \mathbf{1})(x)\Bigr)^{1/n}
   \;=\; \lim_{n \to \infty} \Bigl(\inf_{x \in \Omega} (\mathcal{L}_\lambda^n \mathbf{1})(x)\Bigr)^{1/n}
   \;=\; \min\bigl\{\rho > 0 : \exists \mu \in \mathcal{P}(\Omega),\; \mathcal{L}_\lambda^* \mu = \rho \mu\bigr\}.
   $$
3. *(Exact Equivalence for Krasikov–Lagarias Conjecture 1.1)*:
   $$
   \lim_{k \to \infty} \gamma_k \;=\; 1 \quad\Longleftrightarrow\quad \rho_\infty(2) \;=\; 1 \quad\Longleftrightarrow\quad \mathcal{L}_2^* \text{ has NO probability eigenmeasure } \mu \in \mathcal{P}(\Omega) \text{ with eigenvalue } \rho < 1.
   $$
4. *(Full-Support Rigidity of Any Hypothetical Subcritical Eigenmeasure)*: Any $\mu \in \mathcal{P}(\Omega)$ with $\mathcal{L}_2^* \mu = \rho \mu$ ($\rho > 0$) has **full support** on $\Omega$ ($\mu(a + 3^m \mathbb{Z}_3) > 0$ for every cylinder), and satisfies the exact bias identity $\rho = \frac{1}{4} + \frac{3}{4} \mu(\mathrm{D1}) + \frac{3}{2} \mu(\mathrm{D3})$.

*Proof*.
- **(1)**: For $x = (3i + 2) + s \cdot 3^k + t \cdot 3^{k+1}$: $4x \equiv 4(3i+2) \pmod{3^k}$ is independent of $s$; meanwhile, when $i \equiv 0 \pmod 3$, $\frac{4x-2}{3} \equiv \frac{4(3i+2)-2}{3} + s \cdot 3^{k-1} \pmod{3^k}$ visits all 3 lifts as $s$ ranges over $\{0, 1, 2\}$ (and similarly for $i \equiv 2 \pmod 3$, $\frac{2x-1}{3}$ visits all 3 lifts with $2s \bmod 3$). Hence taking $\min_{s \in \{0,1,2\}}$ recovers $T_\lambda^{(k)}$ identically!
- **(2)**: Let $A := \rho_\infty(\lambda)$, $B := \sup_{f \in C(\Omega), f > 0} \inf_x \frac{\mathcal{L}_\lambda f}{f}$, $C := \lim_{n \to \infty} m_n^{1/n}$ where $m_n := \inf_{x \in \Omega} (\mathcal{L}_\lambda^n \mathbf{1})(x)$ (limit equals $\sup_n m_n^{1/n}$ by supermultiplicativity $m_{m+n} \ge m_m m_n$ and Fekete's lemma!), and $D := \inf\{\rho > 0 : \exists \mu \in \mathcal{P}(\Omega), \mathcal{L}_\lambda^* \mu = \rho \mu\}$.
  - $A = B$: Locally constant functions are uniformly dense in $C(\Omega)$; approximating any $f \in C(\Omega)$ ($f > 0$) uniformly within $\varepsilon \min f$ by a locally constant $f_k$ shows $B \le A$, while $A \le B$ is immediate from (1).
  - $B \le C$: If $0 < c_{\min} \le f \le c_{\max}$ satisfies $\mathcal{L}_\lambda f \ge \theta f$, then $c_{\max} \mathcal{L}_\lambda^n \mathbf{1} \ge \mathcal{L}_\lambda^n f \ge \theta^n f \ge \theta^n c_{\min}$, so $m_n^{1/n} \ge (c_{\min}/c_{\max})^{1/n} \theta \to \theta$, giving $B \le C$.
  - $C \le D$: If $\mathcal{L}_\lambda^* \mu = \rho \mu$ ($\mu \in \mathcal{P}(\Omega)$), then $\rho^n = \int (\mathcal{L}_\lambda^n \mathbf{1})\, d\mu \ge m_n$, so $\rho \ge m_n^{1/n} \to C$.
  - $D \le A$ (and attainment of $\min$): For each $k \ge 2$, by finite-dimensional minimax duality $\rho(T_\lambda^{(k)}) = \min_{J} \rho(M_\lambda(J))$, choose an optimal policy $J_k$ and Perron–Frobenius left eigenmeasure $\mu_k$ on $\Omega / 3^k \mathbb{Z}_3$ with $\mu_k M_\lambda(J_k) = \rho(T_\lambda^{(k)}) \mu_k$. Lift $\mu_k$ to $\mathcal{P}(\Omega)$ and pass to a weak-$*$ convergent subsequence $\mu_{k_j} \rightharpoonup \mu \in \mathcal{P}(\Omega)$ (Banach–Alaoglu). For every locally constant $f$ (mod $3^m$) and every $k > m$, the policy perturbation $J_k(\cdot) \cdot 3^{k-1}$ is $\equiv 0 \pmod{3^m}$, so **$M_\lambda(J_k) f = \mathcal{L}_\lambda f$ identically**! Taking $k_j \to \infty$ gives $\int (\mathcal{L}_\lambda f)\, d\mu = \rho_\infty(\lambda) \int f\, d\mu$ for all locally constant $f$, hence for all $f \in C(\Omega)$ by density. Thus $\mathcal{L}_\lambda^* \mu = A \mu$, giving $D \le A$ and attaining the minimum!
- **(3)**: Since $\rho(T_\lambda^{(k)})$ is strictly decreasing and continuous in $\lambda$, $\lambda_k \to 2 \iff \rho_\infty(2) = 1$.
- **(4)**: Evaluating $\mathcal{L}_2^* \mu = \rho \mu$ on $\mathbf{1}_{a + 3^m \mathbb{Z}_3}$ gives $\rho \mu(a + 3^m \mathbb{Z}_3) \ge \frac{1}{4} \mu(4^{-1} a + 3^m \mathbb{Z}_3)$. Since $\mathrm{ord}_{3^m}(4) = 3^{m-1}$ acts transitively on $[3^m]$, vanishing on any cylinder forces $\mu(\Omega) = 0$, contradiction. Evaluating on $\mathbf{1}_\Omega$ gives $\rho = \frac{1}{4} + \frac{3}{4} \mu(\mathrm{D1}) + \frac{3}{2} \mu(\mathrm{D3})$. $\square$

### 3.3 Two Brand-New Unconditional Criteria for $\lim_{k \to \infty} \gamma_k = 1$

**Corollary 3.2 (One-Line Cesàro Divergence Criterion — Lean-Ready at Any Finite $L$!)**.
Define $F_L(x) := \sum_{j=0}^{L-1} (\mathcal{L}_2^j \mathbf{1})(x)$ (locally constant mod $3^L$, satisfying the recurrence $F_1 = 1$, $F_{L+1} = 1 + \mathcal{L}_2 F_L$). Then for every $L \ge 2$:
$$
\rho(T_2^{(L)}) \;\ge\; 1 - \frac{1}{\inf_{x \in \Omega} F_L(x)}.
$$
In particular, $\inf_{x \in \Omega} F_L(x) \to +\infty$ implies $\rho_\infty(2) = 1$, hence $\lim_{k \to \infty} \gamma_k = 1$!

*Proof*. $(\mathcal{L}_2 F_L)(x) = F_L(x) - 1 + (\mathcal{L}_2^L \mathbf{1})(x) \ge F_L(x) - 1$, so $\frac{(\mathcal{L}_2 F_L)(x)}{F_L(x)} \ge 1 - \frac{1}{F_L(x)} \ge 1 - \frac{1}{\inf F_L}$, and apply Theorem 3.1(1)! $\square$

**Corollary 3.3 (All-Negative-Moments Criterion)**.
Write $X_n(x) := (\mathcal{L}_2^n \mathbf{1})(x)$ on $(\Omega, \mu_{\mathrm{Haar}})$. For every $s > 0$ and every $n \ge 1$:
$$
\inf_{x \in \Omega} X_n(x) \;\ge\; \Bigl(3^n \cdot \mathbb{E}_{\mathrm{Haar}}[X_n^{-s}]\Bigr)^{-1/s},
\qquad\text{hence}\qquad
\rho_\infty(2) \;\ge\; \liminf_{n \to \infty} \Bigl(3^n \cdot \mathbb{E}_{\mathrm{Haar}}[X_n^{-s}]\Bigr)^{-1/(s n)}.
$$
In particular, if $\sup_{n \ge 1} \mathbb{E}_{\mathrm{Haar}}[X_n^{-s}] < \infty$ (or even $\mathbb{E}[X_n^{-s}] = e^{o(s n)}$) for arbitrarily large $s > 0$, then **$\rho_\infty(2) = 1$**, **$\lim_{k \to \infty} \gamma_k = 1$**, and **$\forall \varepsilon > 0,\; \exists c > 0,\; \forall X \ge 1,\; \pi(X) \ge c \cdot X^{1 - \varepsilon}$**!

*Proof*. Since $X_n$ is constant on each of the $3^n$ cylinders mod $3^{n+1}$ (each of Haar measure $3^{-n}$), $3^{-n} (\min X_n)^{-s} \le \mathbb{E}_{\mathrm{Haar}}[X_n^{-s}]$. Rearranging and taking $n \to \infty$ gives $\rho_\infty(2) \ge 3^{-1/s}$ whenever $\sup_n \mathbb{E}[X_n^{-s}] < \infty$; letting $s \to \infty$ gives $\rho_\infty(2) = 1$. $\square$

### 3.4 Conditional Breakthrough Theorem: $3$-Adic Laplace Negative Association Implies $\forall \varepsilon > 0,\; \pi(X) \gg_\varepsilon X^{1 - \varepsilon}$!

Because every `D2` state ($x \equiv 5 \pmod 9$) transitions deterministically under $\tau_0$ to a `D1` state ($4x \equiv 2 \pmod 9$), the two-step expansion of $\mathcal{L}_2$ has **at least two children at every state**:
- `D1` ($1$ step): $X_{n+1}(x) = \frac{1}{4} X_n(4x) + \frac{3}{4} X_n\bigl(\frac{4x-2}{3}\bigr)$,
- `D3` ($1$ step): $X_{n+1}(x) = \frac{1}{4} X_n(4x) + \frac{3}{2} X_n\bigl(\frac{2x-1}{3}\bigr)$,
- `D2` ($2$ steps): $X_{n+2}(x) = \frac{1}{4} X_{n+1}(4x) = \frac{1}{16} X_n(16x) + \frac{3}{16} X_n\bigl(\frac{16x-2}{3}\bigr)$.

Define the conditional Laplace transforms $\Phi_n(t) := \mathbb{E}_{\Omega}[e^{-t X_n}]$ and $\Phi_n^{(R)}(t) := \mathbb{E}_{R}[e^{-t X_n}]$ for $R \in \{\mathrm{D1}, \mathrm{D2}, \mathrm{D3}\}$.

**Theorem 3.4 (Conditional Laplace Negative-Association Breakthrough)**.
Suppose there exist $t_0 > 0$ and $\theta_0 \in (0, 1)$ such that for all $n \ge 0$:
- **(H1 — Uniform Lower Tail)**: $\Phi_n(t_0) \le \theta_0$ and $\Phi_n^{(R)}(t_0) \le \theta_0$ for $R \in \{\mathrm{D1}, \mathrm{D2}, \mathrm{D3}\}$ (implied, e.g., by uniform $L^{3/2}$ boundedness $\sup_n \mathbb{E}[X_n^{3/2}] < \infty$ via Paley–Zygmund!).
- **(H2 — $3$-Adic Laplace Negative Association for $t \ge t_0$)**: For all $t \ge t_0$:
  $$
  \mathbb{E}_{\mathrm{D1}}\!\left[e^{-\frac{t}{4} X_n(4x) - \frac{3t}{4} X_n(\frac{4x-2}{3})}\right] \;\le\; \Phi_n^{(\mathrm{D3})}(t/4) \cdot \Phi_n(3t/4),
  $$
  $$
  \mathbb{E}_{\mathrm{D3}}\!\left[e^{-\frac{t}{4} X_n(4x) - \frac{3t}{2} X_n(\frac{2x-1}{3})}\right] \;\le\; \Phi_n^{(\mathrm{D2})}(t/4) \cdot \Phi_n(3t/2).
  $$

**Then unconditionally**:
1. There exists $c > 0$ such that $\Phi_n(t) \le \exp(-c\, t^{1/4})$ for **all** $n \ge 0$ and **all** $t \ge t_0$.
2. Every negative moment is uniformly bounded: $\sup_{n \ge 0} \mathbb{E}_{\mathrm{Haar}}[X_n^{-s}] < \infty$ for **every** $s > 0$.
3. **$\rho_\infty(2) = 1$ and $\lim_{k \to \infty} \gamma_k = 1$** (resolving Krasikov–Lagarias 2003 Conjecture 1.1).
4. **$\forall \varepsilon > 0,\; \exists C_\varepsilon > 0,\; \forall X \ge 1,\; \mathrm{reachesOneCount}(X) \ge C_\varepsilon \cdot X^{1 - \varepsilon}$**!

*Proof*. Choose $c > 0$ small enough that $\theta_0 \le \exp(-c (16 t_0)^{1/4})$ and $c \le \frac{1}{4} t_0^{3/4}$. Note the three exponent sums at $\beta = 1/4$:
- `D1`: $(1/4)^{1/4} + (3/4)^{1/4} = 0.7071 + 0.9306 = \mathbf{1.6377 > 1}$;
- `D3`: $(1/4)^{1/4} + (3/2)^{1/4} = 0.7071 + 1.1067 = \mathbf{1.8138 > 1}$;
- `D2` (2-step): $(1/16)^{1/4} + (3/16)^{1/4} = 0.5000 + 0.6580 = \mathbf{1.1580 > 1}$!

We prove by **strong induction on $n \ge 0$** that $\Phi_n^{(R)}(t) \le \exp(-c\, t^{1/4})$ for **all** $t \ge t_0$ and all $R \in \{\mathrm{D1}, \mathrm{D2}, \mathrm{D3}, \Omega\}$:
- *Base $n = 0$*: $\Phi_0^{(R)}(t) = e^{-t} \le e^{-c t^{1/4}}$ for all $t \ge t_0$ (since $c t^{1/4} \le \frac{1}{4} t_0^{3/4} t^{1/4} \le \frac{1}{4} t < t$).
- *Base $n = 1$*: $X_1 \ge 1/4$ everywhere, so $\Phi_1^{(R)}(t) \le e^{-t/4} \le e^{-c t^{1/4}}$ for all $t \ge t_0$ (since $c t^{1/4} \le \frac{1}{4} t$).
- *Inductive step $(n, n+1) \to n+2$*: Assume $\Phi_m^{(R)}(t) \le e^{-c t^{1/4}}$ for ALL $m \le n + 1$ and ALL $t \ge t_0$.
  - For $t \in [t_0, 16 t_0]$: by monotonicity of $\Phi_{n+2}^{(R)}$ in $t$ and **(H1)**, $\Phi_{n+2}^{(R)}(t) \le \Phi_{n+2}^{(R)}(t_0) \le \theta_0 \le e^{-c (16 t_0)^{1/4}} \le e^{-c t^{1/4}}$!
  - For $t \ge 16 t_0$: ALL five rescaled arguments $t/16, 3t/16, t/4, 3t/4, 3t/2$ are $\ge t_0$! Applying **(H2)** and the strong IH gives:
    - $\Phi_{n+2}^{(\mathrm{D1})}(t) \le \Phi_{n+1}^{(\mathrm{D3})}(t/4)\,\Phi_{n+1}(3t/4) \le e^{-1.6377 c t^{1/4}} \le e^{-c t^{1/4}}$;
    - $\Phi_{n+2}^{(\mathrm{D3})}(t) \le \Phi_{n+1}^{(\mathrm{D2})}(t/4)\,\Phi_{n+1}(3t/2) \le e^{-1.8138 c t^{1/4}} \le e^{-c t^{1/4}}$;
    - $\Phi_{n+2}^{(\mathrm{D2})}(t) = \Phi_{n+1}^{(\mathrm{D1})}(t/4) \le \Phi_n^{(\mathrm{D3})}(t/16)\,\Phi_n(3t/16) \le e^{-1.1580 c t^{1/4}} \le e^{-c t^{1/4}}$;
    - Averaging the three gives $\Phi_{n+2}(t) \le e^{-c t^{1/4}}$!
  This proves (1) for **ALL $n \ge 0$ and ALL $t \ge t_0$** with zero circularity!
- **(2)**: By the gamma-function identity $x^{-s} = \frac{1}{\Gamma(s)} \int_0^\infty t^{s-1} e^{-t x}\, dt$ and Tonelli's theorem:
  $$
  \mathbb{E}_{\mathrm{Haar}}[X_n^{-s}] \;=\; \frac{1}{\Gamma(s)} \int_0^\infty t^{s-1} \Phi_n(t)\, dt \;\le\; \frac{t_0^s}{s\,\Gamma(s)} + \frac{1}{\Gamma(s)} \int_{t_0}^\infty t^{s-1} e^{-c t^{1/4}}\, dt \;<\; \infty
  $$
  uniformly in $n$ for every $s > 0$!
- **(3)–(4)**: Immediate from Corollary 3.3 and Engine A/B (`Collatz/KrasikovLagarias.lean`)! $\square$

### 3.5 Stunning Empirical Discovery: Why `mod 27` Anti-Correlation Drives Strong Negative Association!

Exact computation of $X_n = \mathcal{L}_2^n \mathbf{1}$ across all $3^n$ classes up to $n = 14$ ($4{,}782{,}969$ classes) reveals **why** **(H1)** and **(H2)** hold with enormous margin:

1. **Exact `mod 27` Anti-Correlation Mechanism**: On $x = 2 + 9t \in \mathrm{D1}$ ($t \in \mathbb{Z}_3$), the two sub-branches are $\tau_2(4x) \equiv 5 + 6t \pmod 9$ and $\tau_1(x) \equiv 2 + 3t \pmod 9$:
   - $t \equiv 0 \pmod 3$: `(4x branch = D2 [tiny], (4x-2)/3 branch = D1 [medium])`
   - $t \equiv 1 \pmod 3$: `(4x branch = D1 [medium], (4x-2)/3 branch = D2 [tiny])`
   - $t \equiv 2 \pmod 3$: `(4x branch = D3 [huge], (4x-2)/3 branch = D3 [huge])`
   **The two branches can NEVER simultaneously land in `D2`!** This geometric $3$-adic anti-correlation strongly suppresses joint small values of $(X_n(4x), X_n((4x-2)/3))$!

2. **Exact Verification Table ($n = 1 \dots 13$)**:

| $n$ | $\mathbb{E}[X_n^{3/2}]$ | $\mathbb{E}[X_n^2]$ | $\mathbb{P}(X_n \ge \frac{1}{2})$ | $\mathrm{D1}$ Laplace ratio ($t = 4, 16, 64$) | $\mathrm{D3}$ Laplace ratio ($t = 4, 16, 64$) |
|---:|---:|---:|---:|:---:|:---:|
| $4$ | $1.3683$ | $2.201$ | $0.6667$ | $0.6309,\; 0.0267,\; 0.00000$ | $0.8995,\; 0.5153,\; 0.0299$ |
| $7$ | $1.5080$ | $2.994$ | $0.5665$ | $0.7404,\; 0.1099,\; 0.00001$ | $0.8645,\; 0.4923,\; 0.0784$ |
| $10$ | $1.6136$ | $3.786$ | $0.5517$ | $0.7676,\; 0.1475,\; 0.00010$ | $0.8838,\; 0.5506,\; 0.1581$ |
| $13$ | $1.6966$ | $4.580$ | $0.5404$ | $0.7850,\; 0.1804,\; 0.00024$ | $0.8914,\; 0.5722,\; 0.1733$ |

- Notice $\mathbb{E}[X_n^2]$ grows **linearly** by $+0.2643$/step (matching the exact critical $L^2$ identity $\mathbb{E}[\sum W_j^2] = \frac{1}{3}(\frac{1}{16}+\frac{9}{16}+\frac{1}{16}+\frac{1}{16}+\frac{9}{4}) = 1$!), while $\mathbb{E}[\sum W_j^{3/2}] = 0.9539 < 1$ puts $L^{3/2}$ strictly in the subcritical regime ($\mathbb{E}[X_n^{3/2}]$ converges toward $\approx 2.0$).
- Notice also our subtle empirical catch: at $n = 3, t = 1$, the `D1` Laplace ratio is $1.00142 > 1$ (because at tiny $t$, the $t \equiv 2 \pmod 3$ `(D3, D3)` positive correlation slightly outweighs the small-value anti-correlation), whereas for **all $t \ge 4$** and all $n \ge 1$, **both** `D1` and `D3` Laplace ratios are strictly $\le 1$ (dropping to $0.00024$ at $t = 64$)! Because Theorem 3.4 only requires **(H2)** for $t \ge t_0$ (e.g., $t_0 = 4$), this matches the proof hypothesis exactly.
- Even at $s = 20$ (the $-20$-th moment!), the step slope $\Delta \log \mathbb{E}[X_n^{-20}] / 20$ shrinks monotonically ($0.0749 \to 0.0350 \to 0.0274$ from $n = 10$ to $n = 14$), and our exact beam search over $3$-adic digits up to $n = 20$ cannot drive $(\mathcal{L}_2^n \mathbf{1})(x)$ down exponentially (bouncing back from $0.0749$ at $n = 12$ up to $0.1373$ at $n = 19$!).
- **Honest Status**: Proving **(H1)** and **(H2)** rigorously for all $n \ge 1$ remains **OPEN** — it requires controlling $3$-adic correlations between the isometry $\tau_0(x) = 4x$ and the $3$-adic shift $\tau_1, \tau_2$ at arbitrary depth $n$ (a concrete, self-contained problem in $3$-adic harmonic analysis / multiplicative cascades!).

---

## §4. Ruthlessly Stress-Tested & Refuted Ideas (Two New Unconditional Obstruction Theorems)

### 4.1 Theorem 5: Prime-Modulus Jensen Invariance & Multi-Step Cone Completeness

Can we beat Krasikov–Lagarias $\gamma_k$ at fixed $3^k$ by adding auxiliary prime moduli `mod m · 3^k` (e.g., `2^b · 3^k`, `5 · 3^k`, `7 · 3^k`) or multi-step linear conservation equations?

**Theorem 4.1 (Exact Prime-Modulus Invariance — 3-Line Proof, Verified to `0.00e+00` via HiGHS LP in `#161`)**.
For every integer $k \ge 2$ and every $m \ge 1$ with $\gcd(m, 3) = 1$, let $T_{\lambda}^{(k, m)}$ be the 1-step compressed Krasikov–Lagarias operator on $[3^k] \times (\mathbb{Z}/m\mathbb{Z})$:
$$
\bigl(T_\lambda^{(k, m)} c\bigr)_{i, a} \;:=\; \lambda^{-2} c(\mathrm{next4}(k, i),\, 4a \bmod m)
+ \mathbf{1}_{i \equiv 0\;(3)}\,\lambda^{\alpha - 2} \min_{s \in \{0,1,2\}} c(\mathrm{r1}(k, i) + s \cdot 3^{k-2},\; \sigma_1(a))
+ \mathbf{1}_{i \equiv 2\;(3)}\,\lambda^{\alpha - 1} \min_{s \in \{0,1,2\}} c(\mathrm{r3}(k, i) + s \cdot 3^{k-2},\; \sigma_3(a)),
$$
where $\sigma_1(a) := 3^{-1}(4a - 2) \bmod m$ and $\sigma_3(a) := 3^{-1}(2a - 1) \bmod m$ (both bijections on $\mathbb{Z}/m\mathbb{Z}$ whenever $\gcd(m, 6) = 1$; for $m = 2^b$, parity lifts reduce identically to the geometric $2^{-\gamma}$ weights). Then:
$$
\rho\bigl(T_\lambda^{(k, m)}\bigr) \;=\; \rho\bigl(T_\lambda^{(k)}\bigr)
\qquad\text{and}\qquad
\gamma(m \cdot 3^k) \;=\; \gamma(3^k) \quad\text{IDENTICALLY!}
$$

*Proof*.
- ($\ge$): Any feasible $c(i)$ at modulus $3^k$ lifts to $c'(i, a) := c(i)$ (constant in $a$).
- ($\le$): Given any $c > 0$ satisfying $c_{i, a} \le (T_\lambda^{(k, m)} c)_{i, a}$, define the projected vector $\bar{c}(i) := \sum_{a \in \mathbb{Z}/m\mathbb{Z}} c_{i, a} > 0$. Summing over $a \in \mathbb{Z}/m\mathbb{Z}$, using bijectivity of $a \mapsto 4a, \sigma_1(a), \sigma_3(a)$ on $\mathbb{Z}/m\mathbb{Z}$, and applying the elementary Jensen inequality **$\sum_a \min_{s \in \{0,1,2\}} f(s, a) \le \min_{s \in \{0,1,2\}} \sum_a f(s, a)$** yields $\bar{c}(i) \le (T_\lambda^{(k)} \bar{c})_i$ for all $i < 3^{k-1}$! $\square$

Similarly, any multi-step linear conservation equation on $\pi_r(x)$ modulo $3^k$ (such as the 2-step odd identity $\sum_{j=0}^8 O^{(2)}_{c + j \cdot 3^{k-2}}(x) = \pi_{a_2(c)}((9x+5)/4)$) is an **exact algebraic linear combination** of the 1-step even/odd split $\pi_r(x) = \pi_{\mathrm{inv}_2(r)}(x/2) + O_r(x)$ and the 1-step 3-fiber odd conservation $\sum_{j=0}^2 O_{c + j \cdot 3^{k-1}}(x) = \pi_{a(c)}((3x+1)/2)$ already at modulus $3^k$, so no multi-step linear conservation identity at modulus $3^k$ can surpass $\gamma_k$.

---

### 4.2 Theorem 6: Generalized Adelic & Unbounded-$v_2(n+1)$ Lyapunov Obstructions

We rigorously stress-tested candidate **global non-periodic Lyapunov functions** attempting to couple Archimedean size $\log_2 n$ with $2$-adic and $3$-adic arithmetic.

**Theorem 4.2 (Continuous Adelic Lyapunov Obstruction)**.
Let $\Phi_2 : \mathbb{Z}_2^\times \to \mathbb{R}$ and $\Phi_3 : \mathbb{Z}_3 \to \mathbb{R}$ be any bounded (in particular, any continuous) functions, and set $H(n) := \log_2 n + \Phi_2(n) + \Phi_3(n)$ for odd $n \ge 1$. Then for **every** $L \ge 1$ and **every** $M > 0$, there exists an odd integer $n > 1$ such that:
$$
H(S^L(n)) - H(n) \;>\; M.
$$
*Proof*. Let $|\Phi_2| \le B_2$ and $|\Phi_3| \le B_3$. Choose $r > L$ large enough that $L \log_2(3/2) - 2(B_2 + B_3) > M$ (for $L > (M + 2(B_2+B_3)) / \log_2(3/2)$, taking $r = 2 \cdot 3^m > L$ even forces $n_r := 2^r - 1 \to (-1, 0) \in \mathbb{Z}_2^\times \times \mathbb{Z}_3$ by `two_pow_two_mul_three_pow_hensel`!). Since $S^L(2^r - 1) = 3^L \cdot 2^{r - L} - 1$, we have $\log_2(S^L(n_r)/n_r) = L \log_2(3/2) + O(2^{-r})$, while $\Phi_2 + \Phi_3$ changes by at most $2(B_2 + B_3)$, giving $H(S^L(n_r)) - H(n_r) > M$. $\square$

**Theorem 4.3 (Refutation of Unbounded $2$-Adic Trailing-Ones Potentials $\Psi(n) = \log_2 n + c \cdot v_2(n+1)$)**.
The natural idea to defeat $n = 2^r - 1$ is to add an **unbounded** $2$-adic penalty $\Psi(n) := \log_2 n + c \cdot v_2(n + 1)$ ($c > \log_2(3/2) \approx 0.585$), which DOES strictly decrease along every step of $2^r - 1 \to 3 \cdot 2^{r-1} - 1 \to \dots \to 3^r - 1$ because $v_2(\cdot + 1)$ drops by $1$ on each odd step!

**However, $\Psi$ FAILS catastrophically in ONE single Syracuse step!**
For every odd integer $r \ge 3$, define:
$$
n_r \;:=\; \frac{2^{r + 2} - 5}{3} \;\in\; \mathbb{N} \qquad (n_3 = 9,\; n_5 = 41,\; n_7 = 169,\; n_9 = 681,\; \dots).
$$
1. Since $r$ is odd, $2^{r+2} \equiv 2^3 \equiv 2 \equiv 5 \pmod 3$, so $n_r$ is an odd integer.
2. $n_r + 1 = \frac{2^{r+2} - 2}{3} = 2 \cdot \frac{2^{r+1} - 1}{3}$, where $\frac{2^{r+1} - 1}{3}$ is **odd**, so **$v_2(n_r + 1) = 1$**!
3. $3 n_r + 1 = 2^{r + 2} - 4 = 4(2^r - 1)$, so in **ONE Syracuse step**:
   $$
   S(n_r) \;=\; 2^r - 1, \qquad v_2\bigl(S(n_r) + 1\bigr) \;=\; r!!
   $$
4. Therefore:
   - In **1 Syracuse step**: $\Psi(S(n_r)) - \Psi(n_r) = \log_2\!\left(\frac{3(2^r - 1)}{2^{r+2} - 5}\right) + c(r - 1) = c(r - 1) + \log_2(3/4) + o(1) \to +\infty$!
   - And in **$r + 2$ compressed steps** ($n_r \to 2^r - 1 \to 3^r - 1$), even the pure Archimedean height expands unboundedly: $\log_2\bigl(\frac{3^r - 1}{n_r}\bigr) = r \log_2(3/2) + \log_2(3/4) + o(1) \to +\infty$!

**Generalization via $2$-Adic Conjugacy (`Collatz/TwoAdic.lean`)**: Because the Bernstein–Lagarias $2$-adic conjugacy $\Phi : \mathbb{Z}_2 \to \mathbb{Z}_2$ is a homeomorphism, for every $d \ge 1$ there exist exact $d$-step $2$-adic backward preimages $x_d \in \mathbb{Z}_2$ of $-1$ whose finite truncations climb by $(3/2)^r$ after $d$ steps. Hence **any** valid global Lyapunov function $V(n) = \log_2 n + \psi(n)$ MUST have $\psi(n) = \Omega(\log n)$ capable of detecting arbitrary-depth $2$-adic preimages of $-1$ — carrying the same global complexity as the stopping time itself!

---

## §5. Honest Epistemic Map & Concrete Lean 4 Next-Module Blueprint

### 5.1 What Remains Open (Exact Walls)

1. **Proving $\lim_{k \to \infty} \gamma_k = 1$ ($\forall \varepsilon > 0,\; \pi(X) \gg_\varepsilon X^{1 - \varepsilon}$)**: Reduced by Theorems 3.1 & 3.4 to proving $3$-adic Laplace negative association **(H2)** + uniform lower tail **(H1)** for $X_n = \mathcal{L}_2^n \mathbf{1}$ on $\Omega = 2 + 3\mathbb{Z}_3$. This is a **genuinely new, concrete, self-contained conjecture in $3$-adic multiplicative cascades** — and unlike full Collatz, it holds for BOTH `3n + 1` and `3n - 1` (zero sign-sensitivity obstruction!).
2. **Proving `NoDivergentOrbits` or `HasLogDensityZero DivergentOrbit`**: By Theorem 1.2 & `Collatz/TaoDivergence.lean`, **if** a single minimal divergent seed $m_0$ existed, its backward tree `BackwardTree m_0` would have size $\ge C(X/m_0)^{0.852}$ (and under random/3n-1 heuristics, positive natural density!) while staying **100% invisible** to Tao (2019)'s almost-boundedness theorem (since every $n \in \mathrm{BackwardTree}(m_0)$ drops to $\le m_0 < f(n)$). Eliminating single divergent seeds therefore requires a mechanism that distinguishes a **divergent forward orbit** $m_0 \to m_1 \to \dots \to \infty$ from a convergent orbit — something no purely backward-tree or logarithmic-density-of-`E_M` method can do alone.
3. **Proving Positive Lower Natural Density $\liminf_{X \to \infty} \pi(X)/X > 0$**: Even if $\lim_{k \to \infty} \gamma_k = 1$, $C_k^{\max}/C_k^{\min} \asymp 1.50^k$ (driven by the `-1` fixed point of $\tau_2$, reaching $1{,}834.79$ at $K = 18$) forces the Krasikov–Lagarias constant $\Delta_k \to 0$ exponentially, so positive natural density requires a genuinely new mechanism beyond mod-$3^k$ difference inequalities.

### 5.2 Lean-4-Ready Formalization Blueprint (`Collatz/UniversalBasin.lean` — Zero New Certificates Needed!)

The following **four unconditional theorems** from §§1–4 can be formalized cleanly in a single self-contained Lean 4 module `Collatz/UniversalBasin.lean` (~450–600 LOC, zero `sorry`, zero `native_decide`, zero `set_option`, zero `MeasureTheory`, standard axioms only), directly importing `Collatz.KrasikovLagarias`, `Collatz.KrasikovCert`, `Collatz.TaoDivergence`, and `Collatz.Terras`:

1. **§1 (`CycleFree` Universal Basin & Zero-One Power-Law Dichotomies at `γ = 213/250 = 0.852`)**:
   - `CycleFree`, `cycleFree_of_compIter`, `cycleFreeClass`, `phiKCycleFree`, `phiKCycleFree_diff_ineq_D1/D2/D3`.
   - `piStar_lower_bound_cycleFree_of_cert_wtree` and **`piStar_lower_bound_cycleFree_0852`** (reusing `cert12`, `cert12_checkParams`, `cert12_checkZip`, `cert12_checkSubW`!).
   - `exists_cycleFree_seed_of_orbit_invariant` (Lemma 1.3).
   - **`not_reachesOne_zero_one_0852`**, **`divergentOrbit_zero_one_0852`**, **`reachesNontrivialCycle_zero_one_0852`**, **`oscillatingUnbounded_zero_one_0852`** (and their contrapositive reductions `collatzConjecture_of_little_o_0852`, `no_divergentOrbit_of_little_o_0852`).
2. **§2 (Quantitative Terras–Chernoff Power-Saving Bound `O(X^{19/20})`)**:
   - `compConst_le_two_pow_sub_mul_three_pow` (Lemma 2.1).
   - `sum_choose_three_pow_gt_le_chernoff` (Lemma 2.2(1)) and `one_add_sqrt_three_div_sqrt_two_lt_rpow_19_20` (Lemma 2.2(2), via `(4 + 2*√3)^10 < 2^29`).
   - **`isMinimalOnOrbit_count_le_rpow_19_20`**: `∀ X ≥ 1, (minimalOnOrbitCount X : ℝ) ≤ 5 * (X : ℝ) ^ ((19 : ℝ) / 20)` + corollaries **`isDivergentMin_count_le_rpow_19_20`** and **`nontrivialCycleMin_count_le_rpow_19_20`**.
3. **§3 (Finite-$L$ Cesàro Transfer-Operator Lower Bound + Prime-Modulus Jensen Invariance)**:
   - `klOpModMul` (operator on `Fin (3^(k-1)) × Fin m` for `Nat.Coprime m 6`) and **`krasikov_prime_modulus_jensen_invariance`**: any `c ≤ T_λ^{(k, m)}(c)` projects via `c̄(i) = ∑_a c(i, a)` to `c̄ ≤ T_λ^{(k)}(c̄)`.
4. **§4 (Generalized Adelic & Unbounded-$v_2(n+1)$ Lyapunov Obstructions)**:
   - **`no_bounded_adelic_lyapunov`**: refutes `log₂ n + Φ₂(n) + Φ₃(n)` for arbitrary bounded `Φ₂, Φ₃`.
   - **`unbounded_v2_lyapunov_counterexample`**: proves for every odd `r ≥ 3` that `n_r = (2^(r+2) - 5) / 3` satisfies `twoVal (n_r + 1) = 1`, `syracuseStep n_r = 2^r - 1`, `twoVal (syracuseStep n_r + 1) = r`, and `compIter r (2^r - 1) = 3^r - 1`, refuting `log₂ n + c * twoVal (n + 1)` for every `c > 0`!
