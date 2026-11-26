# Collatz (3n + 1) Cycles & Diophantine Analysis

**Author:** `strategy-cycles` (Cycles & Diophantine Mathematical Researcher)  
**Target workspace:** `/Users/tony/math` (aligned with `Collatz/Basic.lean`, `Collatz/Core.lean`, and `Collatz/CycleBounds.lean`)  
**Epistemic contract:** Every claim below is tagged explicitly as **(Unconditional)**, **(Conditional on explicit hypothesis)**, or **(Open Barrier / Heuristic)**. No `sorry`, no custom Lean `axiom`, and no hand-waved gaps.

---

## Executive Summary

1. **Exact Cycle Algebra (Section 1):** Every positive Collatz cycle corresponds bijectively to a strictly increasing exponent sequence $0 = A_0 < A_1 < \dots < A_{k-1} < S$ satisfying $2^S > 3^k$ and $(2^S - 3^k) \mid W(\mathbf{A}) := \sum_{j=0}^{k-1} 3^{k-1-j} 2^{A_j}$ (Böhm–Sontacchi). Both the affine cycle equation and the exact integer product identity $2^S \prod_{j=0}^{k-1} n_j = \prod_{j=0}^{k-1} (3 n_j + 1)$ require zero fractions and directly yield pure-$\mathbb{N}$ lower bounds on $k, S, L = S + k$.
2. **Known Results & Pure-$\mathbb{N}$ Farey-Sandwich Mechanism (Section 2):** We reduce the Crandall–Eliahou–Hercher cycle-length lower bound machinery to a **15-line pure-$\mathbb{N}$ unimodular Farey-sandwich theorem** needing zero real analysis, zero logarithms, and zero continued-fraction theory in Lean 4. Combined with verified orbit bounds $n_{\min} \ge N$, it immediately yields:
   - $N = 32 \implies k = 5a + 12b \ge 17$, $S \ge 27$, $L \ge 44$;
   - $N = 1{,}193 \implies k = 41a + 53b \ge 94$, $S \ge 149$, $L \ge 243$;
   - **$N = 12{,}825 \le 25{,}001$ (already audited in `Collatz/BoundedCheck.lean`!) $\implies k = 200a + 53b \ge 253$, $S \ge 401$, $L \ge 654$** (using the upper semiconvergent $(317, 200)$ paired with $(84, 53)$);
   - $N = 27{,}114 \implies k = 253a + 53b \ge 306$, $S \ge 485$, $L \ge 791$;
   - $N = 99{,}781 \implies k = 306a + 665b \ge 971$, $S \ge 1{,}539$, $L \ge 2{,}510$;
   - (and reproduces Eliahou 1993's $S \ge 17{,}087{,}915$ at $N = 2^{40}$ and Hercher 2023's $k \ge 72{,}057{,}431{,}991$, $S \ge 114{,}208{,}327{,}604$, $L \ge 186{,}265{,}759{,}595$ at $N = 2^{68}$).
   We also give the complete quantitative anatomy of Steiner's 1-cycle theorem (1977), Simons & de Weger's $m$-cycle theorem (2005, $m \le 68$), and Hercher's extension (2023, $m \le 91$), and pinpoint **why** linear forms in logarithms cannot eliminate cycles with arbitrary wave count $m \asymp cK$.
3. **Novel Obstructions & Honest Stress-Tests (Section 3):**
   - **Proven No-Go Theorems:** Purely $2$-adic or $3$-adic congruences can eliminate *zero* parity vectors (every $\mathbf{A}$ is realized in $\mathbb{Z}_2^\times \cap \mathbb{Z}_3^\times$). Single-prime / Zsigmondy prime-factor divisibility $p \mid (2^S - 3^k)$ is empirically and structurally refuted on primitive necklaces (`experiments/cycles_requests.py`: primitive prime factors like $1753$ and $45641$ divide $W(\mathbf{A})$ at the pseudorandom $\sim 1/p$ rate once necklace count reaches $p$).
   - **Unconditional Infinite Families Eliminated Without Baker's Theorem:**
     1. **Sturmian / Christoffel Cycle Coprimality Theorem:** Using $g = 3^x 2^y \in \mathbb{F}_p^\times$ ($g^k = 2$, $g^S = 3$) for $\gcd(S, k) = 1$, we prove $\gcd(W(\mathbf{A}), |2^S - 3^k|) = 1$ for *every* maximally balanced (Sturmian/Beatty) parity vector — ruling out all nontrivial positive (and negative) Sturmian cycles for **all** $k, S$ with zero Baker's theorem.
     2. **Low-Amplitude Dynamical Theorem:** As a pure-$\mathbb{N}$ corollary, any nontrivial positive Syracuse cycle with $n_{\max}^k ((3 n_{\min}+1) n_{\max})^{\lfloor k^2/4 \rfloor} < 2^k n_{\min}^k ((3 n_{\max}+1) n_{\min})^{\lfloor k^2/4 \rfloor}$ is impossible; in particular every nontrivial cycle with $k = o(n_{\min})$ must have odd-element ratio $n_{\max}/n_{\min} \ge 2 - o(1)$.
     3. **Three Infinite Zero-Baker Families of Steiner 1-Cycles:** Every positive Steiner 1-cycle satisfies $\gcd(m, \ell) = 1$; no nontrivial 1-cycle has multiplier $h = 3^c$ (in particular no pure Mersenne 1-cycle $n_0 = 2^m - 1$, proved via elementary 2-adic LTE); and no 1-cycle has Mersenne-prime falling length ($2^\ell - 1$ prime).
     4. **Zero-Orbit Pure-$\mathbb{N}$ Bootstrap for 1-Cycles and 2-Cycles:** Using only two Farey pairs and zero orbit checks, every nontrivial Steiner 1-cycle has $m \ge 971$ (and combined with an explicit Rhin 1987 hypothesis as a theorem parameter, zero nontrivial 1-cycles or 2-cycles exist).
4. **Lean-4-Ready Formalization Blueprints (Section 4):** Four modular files (`Collatz/FareyCycles.lean`, `Collatz/SturmianCycles.lean`, `Collatz/Steiner.lean`, `Collatz/MCycles.lean`) ready for direct implementation on top of `Collatz/Core.lean` and `Collatz/CycleBounds.lean`.

---

## 1. Exact Cycle Equations and Structural Characterizations

### 1.1 Three Equivalent Formulations and Period Conversions

In `/Users/tony/math/Collatz/Basic.lean` and `/Users/tony/math/Collatz/Core.lean`, three maps are defined on $\mathbb{N}$:

| Map | Lean Name | Rule (even $n$ / odd $n$) | Cycle length | Trivial cycle |
|---|---|---|---|---|
| Standard Collatz $T$ | `collatzStep` | $n/2$ / $3n+1$ | $L = S + k$ | $\{1, 4, 2\}$ ($L=3$) |
| Compressed Collatz $C$ | `compStep` | $n/2$ / $(3n+1)/2$ | $S$ | $\{1, 2\}$ ($S=2$) |
| Accelerated Syracuse $U$ | `syracuseStep` | on odd $n$: $(3n+1)/2^{v_2(3n+1)}$ | $k$ | $\{1\}$ ($k=1$) |

Here, for any cycle of $T$ on $\mathbb{N}_{>0}$:
- $k \ge 1$ is the number of odd elements $n_0, n_1, \dots, n_{k-1}$ traversed in one period;
- $a_j := v_2(3 n_j + 1) \ge 1$ (`syracuseVal n_j`) is the number of divisions by $2$ following $n_j$;
- $A_0 := 0$, $A_m := \sum_{i=0}^{m-1} a_i$ (`syracuseExpSum m n_0`), and $S := A_k = \sum_{i=0}^{k-1} a_i$ is the total number of halvings (which equals the period of the corresponding $C$-cycle);
- $L = S + k$ (`syracuseCollatzSteps k n_0`) is the total period of the corresponding $T$-cycle.

### 1.2 Elementary Structural Invariants of Positive Cycles (Unconditional)

Let $x_0, \dots, x_{L-1}$ be a cycle of $T$ in $\mathbb{N}_{>0}$ ($T(x_i) = x_{i+1 \bmod L}$).

1. **Existence of odd elements:** If all $x_i$ were even, $x_{i+1} = x_i / 2 < x_i$ for all $i$, contradicting $x_L = x_0$. Thus $k \ge 1$.
2. **Minimum element is odd:** Let $m = \min_i x_i$. If $m$ were even, $T(m) = m/2$ would lie in the cycle with $m/2 < m$ (as $m \ge 2$), contradiction. Thus $n_{\min} := \min_j n_j = \min_i x_i$ is odd.
3. **No element is divisible by $3$:** Suppose $3 \mid x_i$ for some $i$. Its predecessor $x_{i-1}$ cannot be odd (else $x_i = 3 x_{i-1} + 1 \equiv 1 \pmod 3$), so $x_{i-1} = 2 x_i$ is even and $3 \mid x_{i-1}$. Walking backwards around the cycle forces all $x_r$ to be even, contradicting (1). Thus every odd cycle element satisfies $n_j \equiv 1 \text{ or } 5 \pmod 6$.
4. **Local extrema force 2-adic valuations:** If $n_{\min} > 1$, then at $n_0 = n_{\min}$ we must have $a_0 = 1$ (since $a_0 \ge 2 \implies n_1 = (3n_0+1)/2^{a_0} \le (3n_0+1)/4 < n_0$), hence $n_{\min} \equiv 3 \pmod 4$. Combined with $3 \nmid n_{\min}$, every nontrivial cycle minimum satisfies $n_{\min} \equiv 7 \text{ or } 11 \pmod{12}$ (in particular $n_{\min} \ge 7$ if we note $n_{\min} \equiv 3 \pmod 4$ eliminates $5$! Check: $5 \equiv 1 \pmod 4$, so $U(5) = 1 < 5$; indeed $n_{\min} \ge 7$ immediately without computing any orbit!). At $n_{\max} = \max_j n_j$, $a_{\max} \ge 2$ (else $(3 n_{\max}+1)/2 > n_{\max}$), so $n_{\max} \equiv 1 \pmod 4$, hence $n_{\max} \equiv 1 \text{ or } 5 \pmod{12}$.
5. **Congruence mod $3$ of every odd element:** From $2^{a_{j-1}} n_j = 3 n_{j-1} + 1 \equiv 1 \pmod 3$, we have $n_j \equiv 2^{-a_{j-1}} \equiv (-1)^{a_{j-1}} \pmod 3$.
6. **Trivial cycle characterization:** If $n_{\min} = 1$, then since $U(1) = 1$ and $v_2(3\cdot 1 + 1) = 2$, every odd element is $1$, every $a_j = 2$, $S = 2k$, $A_j = 2j$, and the $T$-cycle is $\{1, 4, 2\}$ repeated $k$ times.

### 1.3 Master Syracuse Cycle Equation and Exact Realizability Bijection (Unconditional)

For any odd $n_0 > 0$ and $m \ge 0$, induction on $m$ using $2^{a_m} n_{m+1} = 3 n_m + 1$ yields (`syracuse_affine` in `Collatz/Core.lean`):
$$2^{A_m} n_m = 3^m n_0 + \sum_{j=0}^{m-1} 3^{m-1-j} 2^{A_j}.$$
Setting $m = k$ with $n_k = n_0$ and $A_k = S$, and defining the **cycle numerator**
$$W(\mathbf{A}) := \sum_{j=0}^{k-1} 3^{k-1-j} 2^{A_j} \quad (\text{\texttt{syracuseNum k n\_0}}),$$
gives the **Master Syracuse Cycle Equation** (`syracuse_cycle_equation`):
$$3^k < 2^S \qquad \text{and} \qquad n_0 (2^S - 3^k) = W(\mathbf{A}).$$

#### Exact Cyclic-Shift Identity and Converse (Böhm–Sontacchi Bijection)

Let $\mathbf{A} = (A_0, \dots, A_{k-1})$ be *any* integer tuple with $0 = A_0 < A_1 < \dots < A_{k-1} < S$, let $a_j := A_{j+1} - A_j$ ($A_k := S$), and let $\mathbf{A}^{(1)}$ be the cyclic shift with increments $(a_1, \dots, a_{k-1}, a_0)$, i.e. $A^{(1)}_j = A_{j+1} - a_0$ for $j < k-1$ and $A^{(1)}_{k-1} = S - a_0$. Direct algebraic expansion gives the **exact shift identity**:
$$3 W(\mathbf{A}) + (2^S - 3^k) = 3^k + \sum_{j=1}^{k-1} 3^{k-j} 2^{A_j} + 2^S - 3^k = 2^{a_0} \left(\sum_{i=0}^{k-2} 3^{k-1-i} 2^{A_{i+1} - a_0} + 2^{S - a_0}\right) = 2^{a_0} W(\mathbf{A}^{(1)}).$$

**Theorem 1.1 (Böhm–Sontacchi Exact Realizability Bijection, Unconditional).**  
*For $k \ge 1$ and $S > k \log_2 3$ (i.e. $2^S > 3^k$), there is a bijection between:*
1. *Odd positive integers $n_0$ satisfying $U^k(n_0) = n_0$ with total 2-adic valuation $S$; and*
2. *Strictly increasing sequences $0 = A_0 < A_1 < \dots < A_{k-1} < S$ such that $(2^S - 3^k) \mid W(\mathbf{A})$.*

*Proof.* Forward direction is `syracuse_cycle_equation`. Conversely, assume $(2^S - 3^k) \mid W(\mathbf{A})$ and set $n_0 := W(\mathbf{A}) / (2^S - 3^k) \in \mathbb{N}_{>0}$. Since $A_j \ge 1$ for $j \ge 1$, $W(\mathbf{A}) \equiv 3^{k-1} \equiv 1 \pmod 2$; since $S \ge 2$, $2^S - 3^k$ is odd, so $n_0$ is automatically odd. By the shift identity,
$$2^{a_0} W(\mathbf{A}^{(1)}) = (2^S - 3^k)(3 n_0 + 1).$$
Because $\gcd(2^{a_0}, 2^S - 3^k) = 1$, $(2^S - 3^k) \mid W(\mathbf{A}^{(1)})$ as well, and $n_1 := W(\mathbf{A}^{(1)}) / (2^S - 3^k)$ is an odd positive integer satisfying $2^{a_0} n_1 = 3 n_0 + 1$. Since $n_1$ is odd, $v_2(3 n_0 + 1) = a_0$ and $U(n_0) = n_1$ automatically. Iterating $k$ times returns to $\mathbf{A}^{(k)} = \mathbf{A}$, hence $U^k(n_0) = n_0$ with valuation sequence $(a_0, \dots, a_{k-1})$. Moreover, $n_0 = 1 \iff A_j = 2j$ and $S = 2k$. $\square$

> **Negative-Cycle Sanity Principle:** If $2^S < 3^k$ and $(3^k - 2^S) \mid W(\mathbf{A})$, the exact same proof produces a *negative* odd cycle of $T$ (equivalently a positive cycle of $3n - 1$). The three known negative cycles are:
> - $n_0 = -1$: $k=1, S=1, A=(0)$, $D = 2^1 - 3^1 = -1$, $W = 1$;
> - $n_0 = -5$: $k=2, S=3, A=(0,1)$, $D = 2^3 - 3^2 = -1$, $W = 5$ (orbit $\{-5, -7\}$);
> - $n_0 = -17$: $k=7, S=11, A=(0,1,2,3,5,6,7)$, $D = 2^{11} - 3^7 = -139$ (prime!), $W = 2363 = 17 \cdot 139$ (orbit $\{-17, -25, -37, -55, -41, -61, -91\}$).
>
> **Consequence:** Any candidate proof that $(2^S - 3^k) \nmid W(\mathbf{A})$ which does *not* distinguish the sign $2^S > 3^k$ from $2^S < 3^k$ (nor exclude $D = \pm 1$) **must fail** on $(k, S) = (7, 11)$ (where $D = -139$ is prime!).

### 1.4 Exact Product Identity and Size Bounds (Crandall, Eliahou)

Multiplying $2^{a_j} n_{j+1} = 3 n_j + 1$ over $j = 0, \dots, k-1$ and telescoping $\prod_{j=0}^{k-1} n_{j+1} = \prod_{j=0}^{k-1} n_j$ gives the **Exact Syracuse Product Identity** (pure $\mathbb{N}$):
$$2^S \prod_{j=0}^{k-1} n_j = \prod_{j=0}^{k-1} (3 n_j + 1), \qquad \text{equivalently} \qquad \frac{2^S}{3^k} = \prod_{j=0}^{k-1} \left(1 + \frac{1}{3 n_j}\right).$$

From this single identity, four increasingly sharp bounds follow immediately in pure $\mathbb{N}$:

1. **Uniform Minimum-Element Bound (Crandall 1978):** Since $n_j \ge n_{\min}$ implies $(3 n_j + 1) n_{\min} \le (3 n_{\min} + 1) n_j$, multiplying over $j < k$ and cancelling $\prod n_j > 0$ gives:
   $$2^S n_{\min}^k \le (3 n_{\min} + 1)^k \qquad \text{(strict if $n_{\min} > 1$, since $U(n_{\min}) \ne n_{\min}$)}.$$
   Equivalently:
   $$\log_2 3 < \frac{S}{k} \le \log_2\!\left(3 + \frac{1}{n_{\min}}\right) < \log_2 3 + \frac{1}{3 n_{\min} \ln 2}, \qquad n_{\min} \le \left\lfloor \frac{1}{2^{S/k} - 3} \right\rfloor.$$
   Monotonicity contrapositive (pure $\mathbb{N}$): for *any* $N \ge 1$, if $(3N + 1)^k < 2^S N^k$, then $n_{\min} < N$.
2. **Pure-$\mathbb{N}$ Integer Bernoulli Bound:** Using the elementary integer Bernoulli inequality $(m - 1)^k \cdot m + k \cdot m^k \ge m^{k+1}$ with $m = 3 n_{\min} + 1$ (proved in 5 lines by induction on $k$), combined with $2^S n_{\min}^k \le (3 n_{\min} + 1)^k$, yields directly in $\mathbb{N}$:
   $$(3 n_{\min} + 1)(2^S - 3^k) \le k \cdot 2^S.$$
   *Proof check:* If $k \ge 3 n_{\min} + 1$, trivial since $2^S - 3^k \le 2^S$. If $k < 3 n_{\min} + 1$, then $(3 n_{\min} + 1 - k) 2^S n_{\min}^k \le (3 n_{\min} + 1 - k)(3 n_{\min} + 1)^k \le (3 n_{\min} + 1) 3^k n_{\min}^k$; cancel $n_{\min}^k > 0$ and rearrange. $\square$
3. **Distinct Coprime-to-6 Product Bound:** In a *primitive* cycle ($n_0, \dots, n_{k-1}$ pairwise distinct), all $n_j$ are distinct integers $\ge n_{\min}$ coprime to $6$. Sorting them as $n'_0 < \dots < n'_{k-1}$ and letting $m_0 < \dots < m_{k-1}$ be the $k$ smallest integers $\ge N$ with $m_j \equiv 1, 5 \pmod 6$, if $n_{\min} \ge N$ then $n'_j \ge m_j$ for all $j$, so:
   $$2^S \prod_{j=0}^{k-1} m_j \le \prod_{j=0}^{k-1} (3 m_j + 1).$$
4. **Numerator Extremal Bounds:** Since $j \le A_j \le S - k + j$ (with $A_0 = 0$),
   $$3^k - 2^k \le W(\mathbf{A}) \le 3^{k-1} + 2^{S-k}(2 \cdot 3^{k-1} - 2^k) < 2^{S-k}(3^k - 2^k),$$
   with equality on the left iff $A_j = j$ for all $j$ (Steiner 1-cycle).
5. **Maximum-Element Lower Bound on $2^S / 3^k$:** Since $n_j \le n_{\max}$,
   $$(3 n_{\max} + 1)^k \le 2^S n_{\max}^k \implies \frac{2^S}{3^k} \ge \left(1 + \frac{1}{3 n_{\max}}\right)^k.$$
6. **Scaling Invariance of the Ratio $S/k$:** If $\gcd(S, k) = d$ with $S = ds, k = dr$, then $2^S n_{\min}^k \le (3 n_{\min} + 1)^k \iff 2^s n_{\min}^r \le (3 n_{\min} + 1)^r$. Thus any ratio $s/r$ eliminated for $n_{\min} \ge N$ automatically eliminates all multiples $(dr, ds)$.

---

## 2. Map of Known Partial Results, Dependencies, and Open Barriers

### 2.1 Unconditional Elementary Small-$k$ Elimination

Without computing a *single* Collatz orbit (using only $n_{\min} \ge 7$ for nontrivial cycles, since $n_{\min} \equiv 7, 11 \pmod{12}$):
- **$k = 1$:** $n_0 (2^S - 3) = 1 \implies n_0 = 1, S = 2$.
- **$k = 2$:** At $n_0 = n_{\min} > 1$, $a_0 = 1 \implies A_1 = 1 \implies W = 3 + 2 = 5$, so $n_0(2^S - 9) = 5$, impossible since $S \ge 4 \implies 2^S - 9 \ge 7 > 5$. (Also instant from Bernoulli: $(3 n_{\min} + 1) \cdot 7 \le 32 \implies n_{\min} \le 1$!)
- **$k = 3$:** $S \ge 5$, and the 3 smallest coprime-to-6 integers $\ge 5$ are $5, 7, 11$ (or $\ge 7$: $7, 11, 13$): $2^5 \cdot 5 \cdot 7 \cdot 11 = 12{,}320 > 11{,}968 = 16 \cdot 22 \cdot 34$, contradiction!
- **$k = 4$:** $S \ge 7$, $(3 \cdot 5 + 1)^4 = 65{,}536 < 128 \cdot 625 = 80{,}000$, contradiction!
- **$k = 5$:** $S \ge 9$ fails uniformly ($16^5 = 1{,}048{,}576 < 512 \cdot 3125 = 1{,}600{,}000$). Only $S = 8$ ($D = 2^8 - 3^5 = 13$) survives, where the distinct bound forces $n_{\min} \le 25$, and $n_{\min} \equiv 7, 11 \pmod{12}$ leaves **only 4 values**: $n_{\min} \in \{7, 11, 19, 23\}$ (each reaches $1$ in $\le 17$ steps; alternatively, direct check of the $7$ necklaces of $(k=5, S=8)$ shows $13 \nmid W(\mathbf{A})$ for all $35$ vectors).
- **Zero-orbit exclusion:** Even with just $n_{\min} \ge 5$, the distinct coprime-to-6 bound eliminates $k \in \{1, 2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 18, 19, 21, 23, 24, 26, 28, 31, 33, \dots\}$ (26 of the first 49 values of $k$!).

### 2.2 The Pure-$\mathbb{N}$ Farey-Sandwich Theorem (Crandall 1978, Eliahou 1993, Hercher 2023)

Classical lower bounds on nontrivial cycle lengths (Crandall 1978, Eliahou 1993, Hercher 2023) rely on continued fractions of $\log_2 3 = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9, 2, 5, \dots]$. However, **no continued-fraction library or real logarithm is needed** to formalize them!

**Theorem 2.1 (Pure-$\mathbb{N}$ Unimodular Farey-Sandwich Theorem, Unconditional).**  
*Let $(p_0, q_0), (p_1, q_1) \in \mathbb{N}_{>0}^2$ satisfy:*
1. $2^{p_0} < 3^{q_0}$ *(lower bracket)*,
2. $3^{q_1} < 2^{p_1}$ *(upper bracket)*,
3. $p_1 q_0 = p_0 q_1 + 1$ *(unimodular / Farey neighbors)*.

*Let $m, k, S \in \mathbb{N}_{>0}$ satisfy $3^k < 2^S$ and $2^S m^k \le (3m + 1)^k$. If there exists $N \in \mathbb{N}_{>0}$ with $N \le m$ and $(3N + 1)^{q_1} < 2^{p_1} N^{q_1}$, then there exist integers $a, b \ge 1$ such that*
$$k = a q_1 + b q_0, \qquad S = a p_1 + b p_0,$$
*and consequently $k \ge q_1 + q_0$, $S \ge p_1 + p_0$, and $L = S + k \ge (p_1 + q_1) + (p_0 + q_0)$.*

*Proof (100% pure $\mathbb{N}$ arithmetic).*
1. Since $2^{p_0} < 3^{q_0}$ and $3^k < 2^S$, we have $2^{p_0 k} < 3^{q_0 k} = 3^{k q_0} < 2^{S q_0}$, so $k p_0 < S q_0$, giving $a := S q_0 - k p_0 \ge 1$.
2. Suppose for contradiction that $k p_1 \le S q_1$. Then $(2^{p_1})^k \le (2^S)^{q_1}$, so from $(2^S m^k)^{q_1} \le (3m+1)^{k q_1}$ we get $(2^{p_1} m^{q_1})^k \le ((3m+1)^{q_1})^k$, hence $2^{p_1} m^{q_1} \le (3m+1)^{q_1}$. By $N \le m$, $(3m+1) N \le (3N+1) m$, so $(3m+1)^{q_1} N^{q_1} \le (3N+1)^{q_1} m^{q_1} < 2^{p_1} N^{q_1} m^{q_1}$, contradicting $2^{p_1} m^{q_1} \le (3m+1)^{q_1}$. Thus $S q_1 < k p_1$, giving $b := k p_1 - S q_1 \ge 1$.
3. By $p_1 q_0 - p_0 q_1 = 1$:
   $$a q_1 + b q_0 = (S q_0 - k p_0) q_1 + (k p_1 - S q_1) q_0 = k(p_1 q_0 - p_0 q_1) = k,$$
   $$a p_1 + b p_0 = (S q_0 - k p_0) p_1 + (k p_1 - S q_1) p_0 = S(p_1 q_0 - p_0 q_1) = S. \quad \square$$

#### Concrete Threshold Table (Exact Big-Integer Verification via `experiments/cycles_requests.py`)

| Upper Conv. $(p_1, q_1)$ | Lower Neighbor $(p_0, q_0)$ | Uniform Threshold $N$ (`(3N+1)^q₁ < 2^p₁ N^q₁`) | Distinct Coprime-to-6 Threshold $N$ | Resulting Cycle Lower Bound $(k, S, L)$ | Historical Milestone |
|---|---|---|---|---|---|
| $(8, 5)$ | $(19, 12)$ | $N \ge \mathbf{32}$ | $N \ge \mathbf{26}$ | $k \ge 17,\ S \ge 27,\ L \ge 44$ | Instant in Lean 4 (<1 ms) |
| $(65, 41)$ | $(84, 53)$ | $N \ge \mathbf{1{,}193}$ | $N \ge \mathbf{1{,}134}$ | $k \ge 94,\ S \ge 149,\ L \ge 243$ | Trivial in Lean 4 (<0.1 s) |
| $(317, 200)$ *(semiconv.)* | $(84, 53)$ | $N \ge \mathbf{12{,}825}$ | — | $k \ge 253,\ S \ge 401,\ L \ge 654$ | **Immediate from `reachesOne_le_25000`!** |
| $(401, 253)$ *(semiconv.)* | $(84, 53)$ | $N \ge \mathbf{27{,}114}$ | — | $k \ge 306,\ S \ge 485,\ L \ge 791$ | Tiny bump past `25000` |
| $(485, 306)$ | $(1054, 665)$ | $N \ge \mathbf{99{,}781}$ | $N \ge \mathbf{99{,}324}$ | $k \ge 971,\ S \ge 1{,}539,\ L \ge 2{,}510$ | Feasible in Lean 4 via sieve |
| $(24727, 15601)$ | $(50508, 31867)$ | $N \approx 2^{28.09}$ | — | $k \ge 47{,}468,\ S \ge 75{,}235$ | Crandall-era |
| $(301994, 190537)$ | $(16785921, 10590737)$ | $N \approx 2^{39.84} < 2^{40}$ | — | $k \ge 10{,}781{,}274,\ S \ge 17{,}087{,}915,\ L \ge 27{,}869{,}189$ | **Eliahou (1993)** ($N = 2^{40}$) |
| $(10439860591, 6586818670)$ | $(103768467013, 65470613321)$ | $N \approx 2^{67.56} < 2^{68}$ | — | $k \ge 72{,}057{,}431{,}991,\ S \ge 114{,}208{,}327{,}604,\ L \ge 186{,}265{,}759{,}595$ | **Hercher (2023)** ($N = 2^{68}$) |

*(Note: Using Barina's 2025 verification $N = 2^{71}$ still lies below the next convergent threshold $2^{75.43}$ at $(p_{23}, q_{23}) = (217976794617, 137528045312)$; pushing $k$ past $q_{23} \approx 1.375 \times 10^{11}$ requires $N$ past $2^{75.43}$, or refined semiconvergent / $m$-cycle inequalities as in Hercher 2023.)*

---

### 2.3 Steiner's 1-Cycle Theorem (1977) and Linear Forms in Logarithms

A **1-cycle (circuit)** is a cycle where all rising compressed steps precede all falling steps: $m \ge 1$ consecutive odd $C$-steps followed by $\ell \ge 1$ consecutive halvings. Equivalently, in the Syracuse map $U$, $a_0 = \dots = a_{m-2} = 1$ and $a_{m-1} = \ell + 1$, so $A_j = j$ for $0 \le j \le m - 1$ and $S = m + \ell$.

#### Exact Algebraic Reduction (Unconditional)
1. $W(\mathbf{A}) = \sum_{j=0}^{m-1} 3^{m-1-j} 2^j = 3^m - 2^m$, so the Syracuse cycle equation becomes:
   $$n_0 (2^{m+\ell} - 3^m) = 3^m - 2^m \qquad (3^m < 2^{m+\ell}).$$
2. Adding $2^{m+\ell} - 3^m$ to both sides yields the **Mersenne Multiplier Identity**:
   $$(n_0 + 1)(2^{m+\ell} - 3^m) = 2^{m+\ell} - 2^m = 2^m (2^\ell - 1).$$
3. Since $2^{m+\ell} - 3^m$ is odd, $2^m \mid (n_0 + 1)$. Writing $n_0 = h \cdot 2^m - 1$ with $h \ge 1$ odd, cancelling $2^m$ gives:
   $$h (2^{m+\ell} - 3^m) = 2^\ell - 1 \qquad \Longleftrightarrow \qquad 2^\ell (h \cdot 2^m - 1) = h \cdot 3^m - 1.$$
4. Since $h \ge 1$, we obtain the **exponentially tight Diophantine sandwich** (independent of $h$!):
   $$0 < 2^{m+\ell} - 3^m \le 2^\ell - 1 < 2^\ell \iff 2^\ell (2^m - 1) < 3^m < 2^{m+\ell} \iff (2^m - 1)(2^{m+\ell} - 3^m) < 3^m.$$
   In logarithmic form, with $\Lambda := (m+\ell)\ln 2 - m \ln 3 > 0$ and $x := 1 - 3^m / 2^{m+\ell} \in (0, 2^{-m})$:
   $$0 < \Lambda = -\ln(1 - x) < \frac{x}{1 - x} < \frac{1}{2^m - 1}.$$
   Moreover, for every $m \ge 2$, the ratio of endpoints $\frac{3^m/(2^m-1)}{3^m/2^m} = 1 + \frac{1}{2^m - 1} < 2$, so *at most one* integer $\ell$ can exist per $m$ (and for $m \ge 2$, $2^\ell(2^m - 1) < 3^m \implies \ell < m$). Exact integer search (`experiments/cycles_requests.py`) confirms **0 solutions** for $2 \le m \le 50{,}000$.

#### Exact Dependence on Transcendence Theory (Baker / Rhin / Laurent–Mignotte–Nesterenko)

To eliminate *all* $m \ge 2$, Steiner's exponential upper bound $\Lambda < 1/(2^m - 1)$ must be contradicted by an effective lower bound on the linear form $\Lambda = |S \ln 2 - m \ln 3|$:

- **Baker (1966) / Steiner (1977):** $\Lambda > \exp(-C \ln m)$ (later refined), reducing to $m \lesssim 10^8$, then eliminated via continued fractions of $\log_2 3$.
- **Rhin (1987, Padé approximants):** For all integers $m \ge 1, S \ge 1$ with $S \ln 2 - m \ln 3 \ne 0$:
  $$|S \ln 2 - m \ln 3| > \exp\big(-13.3(0.46057 + \ln m)\big) \approx \frac{1}{457.42 \, m^{13.3}}.$$
  In particular, the strictly weaker integer-exponent bound
  $$\Lambda > \frac{1}{500 \, m^{14}} \quad \Longrightarrow \quad 3^m < 500 \, m^{14} (2^S - 3^m) \quad (\text{via } e^\Lambda > 1 + \Lambda)$$
  is directly implied by Rhin (1987) and beats $1/(2^m - 1)$ for all $m \ge 110$!
- **Laurent–Mignotte–Nesterenko (1995, Theorem 2):** For two logarithms over $\mathbb{Q}$ ($D = 1$, $\alpha_1 = 2, \alpha_2 = 3$),
  $$\ln |\Lambda| > -24.34 \left(\max\{\ln b' + 0.14,\, 21\}\right)^2 \ln A_1 \ln A_2,$$
  which gives $\Lambda > \exp(-8200)$ up to $m \sim e^{21}$, beating $1/(2^m - 1)$ for all $m \ge 12{,}000$ (asymptotically $\exp(-O((\ln m)^2))$ vs $2^{-m}$).

**Key Honesty Point:** Even the *much weaker* inequality $2^{m+\ell} - 3^m \ge 2^\ell$ for all $m \ge 2$ (equivalently $a_{n+1} < 2^{q_n}/q_n$ for the continued fraction of $\log_2 3$) is **not known to have an elementary proof** bypassing transcendence theory / linear forms in two logarithms. Thus any Lean 4 proof of *full* Steiner's theorem must either (a) formalize Baker/Rhin/LMN (a multi-thousand-line transcendence project), or (b) state the Rhin/LMN lower bound explicitly as a hypothesis parameter (NEVER an `axiom`) combined with our **unconditional zero-orbit bootstrap** $m \ge 971$ (Section 3.4 & 4.3).

---

### 2.4 Simons & de Weger (2005, $m \le 68$) and Hercher (2023, $m \le 91$)

An **$m$-cycle** ($m \ge 1$) is a cycle of the compressed map $C$ alternating between $m$ rising runs of lengths $k_0, \dots, k_{m-1} \ge 1$ and $m$ falling runs of lengths $\ell_0, \dots, \ell_{m-1} \ge 1$ (equivalently, $m$ local minima $x_0, \dots, x_{m-1}$, or $m$ indices $j$ with $a_j \ge 2$). Let $K = \sum_{i=0}^{m-1} k_i$ and $S = K + \sum_{i=0}^{m-1} \ell_i$.

#### Exact Chain Equations and Pure-$\mathbb{N}$ Inequalities (Unconditional)
1. **Chain system:** Each local minimum $x_i$ undergoes $k_i$ consecutive $(3x+1)/2$ steps to reach an even peak $y_i$, followed by $\ell_i$ halvings to reach $x_{i+1 \bmod m}$:
   $$x_i = h_i 2^{k_i} - 1, \qquad y_i = h_i 3^{k_i} - 1 = 2^{\ell_i} x_{i+1 \bmod m} \qquad (h_i \ge 1 \text{ odd}).$$
2. **Exact $m$-factor Product Identity (pure $\mathbb{N}$):** Since $2^{k_i} y_i = 2^{k_i}(h_i 3^{k_i} - 1) = 3^{k_i}(x_i + 1) - 2^{k_i} < 3^{k_i}(x_i + 1)$, multiplying over $i = 0, \dots, m-1$ gives:
   $$2^S \prod_{i=0}^{m-1} x_i = \prod_{i=0}^{m-1} \big(3^{k_i}(x_i + 1) - 2^{k_i}\big) < 3^K \prod_{i=0}^{m-1} (x_i + 1).$$
   Letting $x_{\min} = \min_i x_i$, monotonicity of $(x+1)/x$ yields the **3-line Simons–de Weger Product Bound**:
   $$2^S x_{\min}^m < 3^K (x_{\min} + 1)^m \implies 0 < \Lambda = S \ln 2 - K \ln 3 < \frac{m}{x_{\min}}.$$
   *(Crucial contrast with general cycles: the RHS is $m/x_{\min}$ — independent of $K$ — rather than $K/(3 x_{\min})$!)*
3. **Chaining Recurrence & Exponential Height Lower Bound:** Since $x_{i+1} \ge 1$ and $\ell_i \ge 1$,
   $$x_{i+1} + 1 \le 2 x_{i+1} \le y_i < h_i 3^{k_i} \implies 2^{k_i}(x_{i+1} + 1) < 3^{k_i}(x_i + 1).$$
   WLOG re-index so $x_0 = x_{\min}$. Chaining from $0$ to $j$ and using $2^{k_j} \le x_j + 1$ gives, for every $0 \le j < m$:
   $$2^{k_j + P_j} < 3^{P_j}(x_0 + 1), \qquad P_j := \sum_{r=0}^{j-1} k_r.$$
   Taking $\log_2$ yields $P_{j+1} < (\log_2 3) P_j + \log_2(x_0 + 1)$, which telescopes to $K = P_m < \log_2(x_0 + 1) \cdot \frac{(\log_2 3)^m - 1}{\log_2 3 - 1}$, i.e.:
   $$\log_2(x_{\min} + 1) > \theta_m K, \qquad \theta_m := \frac{\log_2 3 - 1}{(\log_2 3)^m - 1}.$$
   - For $m = 1$: $\theta_1 = 1 \implies x_{\min} + 1 \ge 2^K$ (recovering Steiner exactly!).
   - For $m = 2$: $\theta_2 = \frac{\ln 2}{\ln 6} \approx 0.38685$; and in **pure $\mathbb{N}$** (using only $3^5 < 2^8$):
     $$2^{5K} = 2^{5(k_0+k_1)} < 3^{5k_0}(x_0+1)^5 < 2^{8 k_0}(x_0+1)^5 \le (x_0+1)^{13} \implies x_0 + 1 > 2^{5K/13} \approx 2^{0.3846 K}.$$

#### The Two-Jaw Pincher Mechanism
For fixed $m$ and computational verification $x_{\min} \ge X_0$:
- **Left Jaw (Continued Fractions of $\log_2 3$):** $\Lambda < m / X_0$ forces $K \ge K_{\min}(m, X_0)$ (roughly $K_{\min} \sim X_0 / m$).
- **Right Jaw (Baker / Rhin / LMN):** $\Lambda < m / x_{\min} < m / (2^{\theta_m K} - 1)$ contradicts Rhin's $\Lambda > (457.42 \, K^{13.3})^{-1}$ for all $K > K_{\max}(m)$ (roughly $K_{\max}(m) \sim \frac{13.3 \log_2 K_{\max}}{\theta_m}$).
- Whenever $K_{\max}(m) < K_{\min}(m, X_0)$, $m$-cycles are eliminated outright! (Direct calculation with just this crude $\theta_m$ bound gives $m \le 63$ at $X_0 = 2^{60}$, $m \le 72$ at $X_0 = 2^{68}$, and $m \le 77$ at $X_0 = 2^{71}$. Checking the discrete convergents in $[K_{\min}, K_{\max}]$ using their *actual* $\Lambda \approx 1/K$ instead of Rhin's $K^{-13.3}$, plus sharper harmonic-sum bounds on $\sum 1/x_i$, extends this to $m \le 68$ in Simons & de Weger 2005 and $m \le 91$ in Hercher 2023.)

---

### 2.5 Why Eliminating ALL Cycles for Arbitrary $k$ Remains Open (Exact Barrier Analysis)

We isolate **three mutually reinforcing barriers** that explain why no refinement of Baker / Crandall / Eliahou / Steiner / Simons–de Weger / Hercher can prove no-nontrivial-cycles for arbitrary $k$:

1. **Exponential Collapse of $\theta_m$ for Generic $m \asymp c K$:**  
   In a typical parity vector (where $a_j \sim \mathrm{Geom}(1/2)$), roughly half of all odd steps have $a_j \ge 2$, so $m \approx K/2$. Then $(\log_2 3)^m \approx 1.259^K$, so $\theta_m K \approx 0.585 K \cdot 1.259^{-K} \to 0$ exponentially! The lower bound $x_{\min} \ge 2^{\theta_m K} - 1$ collapses completely to $x_{\min} \ge 0$. Even tightening the Simons–de Weger linear program cannot prevent a cycle with $m \asymp K$ from having all $k_i = O(1)$, in which case $x_i = h_i 2^{k_i} - 1$ imposes *no* exponential lower bound on $x_{\min}$ at all.

2. **The Dirichlet-Convergent Archimedean Barrier (Even Assuming Roth's Conjecture!):**  
   Suppose we assumed the strongest conceivable Diophantine bound on $\log_2 3$ (irrationality measure $2$, i.e. $|S \ln 2 - K \ln 3| > c / K^{1+\varepsilon}$). By Dirichlet's theorem, there are still *infinitely many* upper convergents $(S, K)$ with
   $$0 < S \ln 2 - K \ln 3 < \frac{\ln 2}{K}, \qquad \text{hence } D = 2^S - 3^K \asymp \frac{3^K}{a_{n+1} K}.$$
   For a balanced parity vector ($A_j \approx j \log_2 3$), each term $3^{K-1-j} 2^{A_j} \asymp 3^K$, so $W(\mathbf{A}) \asymp K \cdot 3^K$. Therefore the rational quotient
   $$n_0 = \frac{W(\mathbf{A})}{2^S - 3^K} \asymp a_{n+1} K^2$$
   is **completely consistent** with the product identity $\Lambda \approx \frac{1}{3} \sum_{j=0}^{K-1} \frac{1}{n_j} \approx \frac{K}{3 K^2} = \frac{1}{3K}$! In other words, **real-analytic size inequalities and linear forms in logarithms are fundamentally blind** to cycles with $n_j \asymp K^2$ on convergents of $\log_2 3$.

3. **The Exponential Subset-Sum Congruence Barrier ($2.839^K$ vs $3^K$):**  
   For a fixed upper convergent $(K, S)$ with $S \approx K \log_2 3$, the number of valid exponent vectors $\mathbf{A}$ is
   $$\binom{S - 1}{K - 1} \approx 2^{S \, H_2(K/S)} \approx 2^{1.5056 K} \approx 2.839^K,$$
   grouped into $\approx 2.839^K / K$ cyclic necklaces, while the modulus is $D = 2^S - 3^K \approx 3^K / (a_{n+1} K)$. Heuristically (Lagarias–Crandall), if $W(\mathbf{A}) \bmod D$ is equidistributed, the expected number of nontrivial cycles of length $K$ is
   $$\frac{\#\{\text{necklaces}\}}{D} \approx a_{n+1} \left(\frac{2.839}{3}\right)^K \approx a_{n+1} \cdot (0.9465)^K \xrightarrow{K \to \infty} 0.$$
   While this explains *why* no nontrivial cycles should exist (and why even $5n+1$, with base $4.889^K / 5^K = 0.978^K$, should have only finitely many), *proving* $(2^S - 3^K) \nmid W(\mathbf{A})$ simultaneously across all $\sim 2.839^K$ exponent vectors is a structured exponential subset-sum avoidance problem modulo a giant integer $D \approx 3^K/K$ of unknown factorization. No current method in analytic number theory, additive combinatorics, or Diophantine geometry can rule out a single accidental zero mod $D$ among $2.839^K$ sums when $2.839^K$ is merely $0.9465^K \cdot D$.

---

## 3. Pushing for Novel Obstructions: Stress-Tests and New Unconditional Infinite Families

### 3.1 Rigorous No-Go Theorem: 2-adic and 3-adic Completeness (Unconditional)

**Theorem 3.1 (Local $\{2, 3\}$-Completeness).**  
*For every $k \ge 1$, every $S \ge k+1$ with $2^S \ne 3^k$, and every strictly increasing $0 = A_0 < A_1 < \dots < A_{k-1} < S$, the rational number $n_0 = W(\mathbf{A}) / (2^S - 3^k)$ lies in $\mathbb{Z}_{(2)}^\times \cap \mathbb{Z}_{(3)}^\times \subset \mathbb{Z}_2^\times \cap \mathbb{Z}_3^\times$ and defines a genuine periodic orbit of the 2-adic and 3-adic Collatz maps with exact parity vector $\mathbf{A}$.*

*Proof.* Since $S \ge 2$ and $k \ge 1$, $\gcd(2^S - 3^k, 6) = 1$, so $(2^S - 3^k)^{-1} \in \mathbb{Z}_2^\times \cap \mathbb{Z}_3^\times$. Also $W(\mathbf{A}) \equiv 3^{k-1} \equiv 1 \pmod 2$ and $W(\mathbf{A}) \equiv 2^{A_{k-1}} \not\equiv 0 \pmod 3$. By the exact shift identity $3 W(\mathbf{A}) + (2^S - 3^k) = 2^{a_0} W(\mathbf{A}^{(1)})$, the orbit closes in $\mathbb{Z}_{(2)}^\times \cap \mathbb{Z}_{(3)}^\times$ with exact valuations $v_2(3 n_j + 1) = a_j$. $\square$

**Consequence:** *No purely $2$-adic, purely $3$-adic, or purely $\{2, 3\}$-local congruence can eliminate even a single parity vector $\mathbf{A}$.* Every genuine obstruction must either:
- couple $2$-adic structure with **Archimedean positivity/size** (as in Steiner's $n_0 = h 2^m - 1 \ge 2^m - 1$, or the observation that for $n_0 < 2^S$, the unique $S$-bit residue $R = (-3^{-k} W(\mathbf{A})) \bmod 2^S$ must have all its top $S - O(\log k)$ bits equal to zero — an exact reformulation of $(2^S - 3^k) \mid W(\mathbf{A})$), OR
- exploit **primes $p \ge 5$ dividing $2^S - 3^k$**.

### 3.2 Honest Stress-Test of Prime-Factor, Zsigmondy, Cyclotomic, and Norm Obstructions

We tested four algebraic candidates and report both failures and successes honestly:

1. **Single-Prime & Zsigmondy Divisibility $p \mid (2^S - 3^k)$ (REFUTED for general primitive necklaces):**  
   When $\gcd(S, k) = d \ge 2$ ($S = ds, k = dr$), $2^S - 3^k = \prod_{e \mid d} \Phi_e(2^s, 3^r)$ always admits a Zsigmondy primitive prime divisor $p \mid \Phi_d(2^s, 3^r)$ (since $2^s + 3^r$ is odd, never a power of $2$). However:
   - On *non-primitive* ($r$-periodic) necklaces, $W(\mathbf{A}) = W_r \cdot \frac{2^{ds}-3^{dr}}{2^s-3^r}$, so every Zsigmondy prime $p \mid \Phi_d(2^s, 3^r)$ **automatically divides** $W(\mathbf{A})$.
   - On *primitive* (aperiodic) necklaces, exact enumeration by `@computational-explorer` (`experiments/cycles_requests.py`, board #15) across $k = 5 \dots 14$ proves that once the primitive necklace count $N_{\text{prim}}$ approaches or exceeds $p$, even large prime factors divide $W(\mathbf{A})$ at the pseudorandom $\sim 1/p$ rate:
     - $k = 12, S = 20, D = 5 \cdot 59 \cdot 1753$ ($N_{\text{prim}} = 6288$): $p = 5$ hit `1332/6288` ($1.06\times$), $p = 59$ hit `109/6288` ($1.02\times$), **$p = 1753$ hit `2/6288` ($0.56\times$)**;
     - $k = 14, S = 23, D = 79 \cdot 45641$ ($N_{\text{prim}} = 35530$): $p = 79$ hit `453/35530` ($1.01\times$), **$p = 45641$ hit `2/35530` ($2.57\times$)**.
   - *Verdict:* No general single-prime or Zsigmondy modular obstruction exists on primitive necklaces.

2. **Midpoint Cyclotomic Splitting $2^{2s} - 3^{2r} = (2^s - 3^r)(2^s + 3^r)$ (PARTIAL ONLY, fails for $r \ge 3$):**  
   Writing $W(\mathbf{A}) = 3^r W_1 + 2^{A_r} W_2$, when $A_r = s$ the coprime factor $(2^s + 3^r)$ forces $(2^s + 3^r) \mid (W_2 - W_1)$. For $r \le 2$, $|W_2 - W_1| < 2^s + 3^r$ forces $W_2 = W_1$ (non-primitive). However, for $r \ge 3$, $W_1$ can reach $\sim (3/2)^r 2^s > 2^s + 3^r$, so size alone no longer forces $W_2 = W_1$.

3. **Quadratic Field Norm in $\mathbb{Z}[\sqrt{2}]$ for Even $m = 2r$, Odd $\ell$ in Steiner 1-Cycles (CIRCULAR):**  
   Factoring $2^{2u+1} - 3^{2r} = (2^u \sqrt{2} - 3^r)(2^u \sqrt{2} + 3^r)$ gives $2^u \sqrt{2} + 3^r \gg 2^\ell$, *but* because $2^u \sqrt{2} - 3^r$ is irrational, its lower bound via its conjugate is merely $\ge 1/(2^u\sqrt{2} + 3^r)$, which recovers the trivial bound $2^{2u+1} - 3^{2r} \ge 1$ with zero gain.

4. **The Single-Generator Reformulation in $(\mathbb{Z}/D\mathbb{Z})^\times$ (BREAKTHROUGH FOR STRUCTURED FAMILIES!):**  
   When $\gcd(S, k) = 1$, choose Bézout integers $x, y \in \mathbb{Z}$ with $x S + y k = 1$, and for any prime $p \mid |2^S - 3^k|$ (automatically $p \ge 5$) define $g := 3^x 2^y \in \mathbb{F}_p^\times$. Because $2^S = 3^k$ in $\mathbb{F}_p^\times$:
   $$g^k = 3^{xk} 2^{1 - xS} = 2 (3^k 2^{-S})^x = 2, \qquad g^S = 3^{1 - yk} 2^{yS} = 3 (2^S 3^{-k})^y = 3.$$
   Substituting $2 = g^k$ and $3 = g^S$ into $W(\mathbf{A}) \in \mathbb{F}_p$ collapses the two-base sum into a **single-base Laurent polynomial** in $g$:
   $$W(\mathbf{A}) = \sum_{j=0}^{k-1} g^{(k-1-j)S + k A_j} = g^{(k-1)S} \sum_{j=0}^{k-1} g^{\Delta_j} \in \mathbb{F}_p, \qquad \text{where } \Delta_j := k A_j - j S \in \mathbb{Z}.$$
   Notice the dynamical meaning of $\Delta_j$: along a cycle, $-\Delta_j / k = j(S/k) - A_j \approx \log_2(n_j / n_0)$ is the **exact log-height profile** of the cycle! Moreover, $\Delta_j \equiv -j S \pmod k$ runs over a **complete residue system modulo $k$**. This yields our strongest unconditional algebraic theorem!

---

### 3.3 Unconditional Infinite Family I: Sturmian Coprimality & Low-Amplitude Exclusion (Zero Baker!)

Halbeisen & Hungerbühler (1997) showed that among all parity vectors of a given $(k, S)$, the **Sturmian / Christoffel / maximally balanced** vectors $A_j = \lfloor (j S + c)/k \rfloor - \lfloor c/k \rfloor$ are extremal (maximizing the minimum rational cycle element $\min_r n_r$, i.e. minimizing cycle amplitude — the exact antipode of Steiner's maximally unbalanced 1-cycles). Using our $\mathbb{F}_p^\times$ single-generator reformulation, we eliminate **every** Sturmian cycle completely elementarily:

**Theorem 3.2 (Sturmian / Balanced Cycle Coprimality Theorem, Unconditional — Zero Baker).**  
*Let $k \ge 1, S \ge 1$ with $\gcd(S, k) = 1$ and $2^S \ne 3^k$. Let $0 = A_0 < A_1 < \dots < A_{k-1} < S$ satisfy $\max_{i < k} \Delta_i - \min_{j < k} \Delta_j \le k - 1$ where $\Delta_j := k A_j - j S$ (equivalently, $A_j = \lfloor (j S + c)/k \rfloor - \lfloor c/k \rfloor$ for some $c \in \mathbb{Z}$). Then:*
$$\gcd\!\big(W(\mathbf{A}),\, |2^S - 3^k|\big) = 1.$$

*Proof.* Take any prime $p \mid |2^S - 3^k|$. Since $p \ge 5$, $g = 3^x 2^y \in \mathbb{F}_p^\times$ satisfies $g^k = 2$ and $g^S = 3$. Since $\gcd(S, k) = 1$, the $k$ integers $\Delta_0, \dots, \Delta_{k-1}$ are pairwise distinct mod $k$, hence pairwise distinct. Since $\max \Delta_i - \min \Delta_j \le k - 1$, setting $c := \min_j \Delta_j$, the pigeonhole principle forces $\{\Delta_0, \dots, \Delta_{k-1}\} = \{c, c+1, \dots, c+k-1\}$. Therefore in $\mathbb{F}_p$:
$$W(\mathbf{A}) = g^{(k-1)S} \sum_{r=0}^{k-1} g^{c+r} = g^{(k-1)S + c} \sum_{r=0}^{k-1} g^r.$$
Multiplying by $(g - 1)$ in $\mathbb{F}_p$:
$$(g - 1) W(\mathbf{A}) = g^{(k-1)S + c} (g^k - 1) = g^{(k-1)S + c} (2 - 1) = g^{(k-1)S + c} \ne 0.$$
Hence $W(\mathbf{A}) \ne 0$ in $\mathbb{F}_p$, i.e., $p \nmid W(\mathbf{A})$. Since $p$ was arbitrary, $\gcd(W(\mathbf{A}), |2^S - 3^k|) = 1$. $\square$

*(Computationally cross-checked on all 5,208 Sturmian vectors for $2 \le k \le 39$, all coprime $S \in (\lceil k \log_2 3\rceil, 2k]$, all shifts $0 \le c < k$: 0 failures!)*

**Corollary 3.3 (No Nontrivial Sturmian Positive Cycles — Arbitrary $\gcd(S, k)$, Zero Baker).**  
*If a positive Syracuse cycle of length $k \ge 1$ and valuation sum $S$ satisfies $\max_{i < k} \Delta_i - \min_{j < k} \Delta_j \le k - 1$ (no coprimality assumption on $(S, k)$!), then $n_0 = 1$ (the trivial cycle $\{1, 4, 2\}$ repeated $k$ times).*

*Proof.* Let $d = \gcd(S, k)$, $S = d s$, $k = d r$ with $\gcd(s, r) = 1$. Setting $\tilde{\Delta}_j := r A_j - j s = \Delta_j / d$, we have $\tilde{\Delta}_i - \tilde{\Delta}_j \le (dr - 1)/d \implies \tilde{\Delta}_i - \tilde{\Delta}_j \le r - 1$. For any $j < k - r$, $\tilde{\Delta}_{j+r} - \tilde{\Delta}_j = r(A_{j+r} - A_j - s)$ is a multiple of $r$ of absolute value $\le r - 1$, hence equals $0$, so $A_{j+r} = A_j + s$. Thus $\mathbf{A}$ is $r$-periodic, so $W(\mathbf{A}) = G \cdot W_r$ and $2^S - 3^k = G \cdot (2^s - 3^r)$ with $G = \sum_{q=0}^{d-1} (3^r)^{d-1-q}(2^s)^q > 0$. Cancelling $G$ gives $n_0(2^s - 3^r) = W_r$ with $3^r < 2^s$. By Theorem 3.2, $\gcd(W_r, 2^s - 3^r) = 1$, forcing $2^s - 3^r = 1$. Modulo $8$, $2^s - 3^r = 1$ forces $s = 2, r = 1$ (since $s \ge 3 \implies 3^r \equiv 7 \pmod 8$, impossible as $3^r \bmod 8 \in \{1, 3\}$). Thus $r = 1, s = 2, W_r = 1$, hence $n_0 = 1$. $\square$

*(Remark on negative cycles: For $2^S < 3^k$, the same proof forces $3^r - 2^s = 1$, whose only solutions are $(r, s) = (1, 1)$ ($n_0 = -1$) and $(r, s) = (2, 3)$ ($n_0 = -5$; proved elementarily via mod $3$ and mod $8$: $s \ge 4 \implies 3^r \equiv 1 \pmod{16} \implies 4 \mid r \implies 5 \mid (3^r - 1) = 2^s$, impossible!). That explains algebraically why $\{-17, \dots, -91\}$ cannot be Sturmian!)*

*(Honest sharpness check on 1-defect perturbations: Perturbing a single entry $A_{j_0} \mapsto A_{j_0} + 1$ in a Sturmian vector replaces $1$ by $1 + g^{t}(g - 1)$ in $\mathbb{F}_p$. Testing 953 valid 1-defect vectors for $3 \le k \le 24$ yields 66 cases with $\gcd(W, D) > 1$ (e.g. $5, 7, 11, 29, 31$), though 0 full divisions $D \mid W$. Thus exact coprimality $\gcd(W, D) = 1$ is sharp at 0 defects.)*

**Theorem 3.4 (No Low-Amplitude Nontrivial Cycles — Pure Dynamical Consequence, Unconditional).**  
*Let $n_0, \dots, n_{k-1}$ be a positive Syracuse cycle with $n_{\min} \le n_j \le n_{\max}$ for all $j < k$. If*
$$n_{\max}^k \big((3 n_{\min} + 1) n_{\max}\big)^{\lfloor k^2 / 4 \rfloor} < 2^k n_{\min}^k \big((3 n_{\max} + 1) n_{\min}\big)^{\lfloor k^2 / 4 \rfloor},$$
*then $n_0 = 1$ (the trivial cycle). In particular, every nontrivial positive cycle with $k = o(n_{\min})$ must satisfy $\frac{n_{\max}}{n_{\min}} \ge 2 - o(1)$ (and every nontrivial cycle with $k \le n_{\min}$ satisfies $n_{\max} / n_{\min} \ge 2 e^{-1/12} > 1.84$).*

*Proof.* For any $0 \le a \le b \le k$, let $I = [a, b)$ ($|I| = d = b - a$), $J = [0, k) \setminus I$ ($|J| = k - d$), $P(X) = \prod_{t \in X} n_t$, $Q(X) = \prod_{t \in X} (3 n_t + 1)$. Telescoping $2^{a_t} n_{t+1} = 3 n_t + 1$ yields $2^{A_b - A_a} n_b P(I) = n_a Q(I)$ and $2^S P(I) P(J) = Q(I) Q(J)$. Raising the first to the $k$-th power and eliminating $Q(I)^d Q(J)^d = 2^{dS} P(I)^d P(J)^d$ yields the exact integer identity:
$$2^{k(A_b - A_a)} n_b^k P(I)^{k-d} Q(J)^d = 2^{dS} n_a^k Q(I)^{k-d} P(J)^d.$$
Both $Q(I)^{k-d} / P(I)^{k-d}$ and $Q(J)^d / P(J)^d$ are products of $d(k-d) \le \lfloor k^2/4 \rfloor$ factors $(3 + 1/n_t) \in [3 + 1/n_{\max}, 3 + 1/n_{\min}]$. Since $(3 n_{\min} + 1) n_{\max} \ge (3 n_{\max} + 1) n_{\min}$, both $2^{\Delta_b - \Delta_a}$ and $2^{\Delta_a - \Delta_b}$ are bounded above by
$$\left(\frac{n_{\max}}{n_{\min}}\right)^k \left(\frac{(3 n_{\min} + 1) n_{\max}}{(3 n_{\max} + 1) n_{\min}}\right)^{d(k-d)} \le \left(\frac{n_{\max}}{n_{\min}}\right)^k \left(\frac{(3 n_{\min} + 1) n_{\max}}{(3 n_{\max} + 1) n_{\min}}\right)^{\lfloor k^2 / 4 \rfloor} < 2^k.$$
Hence $\Delta_i - \Delta_j \le k - 1$ for all $i, j < k$. Corollary 3.3 immediately concludes $n_0 = 1$. $\square$

---

### 3.4 Three Infinite Zero-Baker Families & Zero-Orbit Bootstrap for Steiner 1-Cycles (Unconditional)

Even *without* Baker's theorem, the Mersenne multiplier equation $h (2^{m+\ell} - 3^m) = 2^\ell - 1$ ($n_0 = h \cdot 2^m - 1$, $2^\ell(2^m - 1) < 3^m < 2^{m+\ell}$) yields three completely elementary infinite-family exclusions plus a dramatic zero-orbit lower bound:

1. **Theorem 3.5 (Parameter Coprimality, Zero Baker):** *Every positive Steiner 1-cycle satisfies $\gcd(m, \ell) = 1$.*  
   *Proof (6 lines).* Let $d = \gcd(m, \ell) \ge 2$, $m = dr$, $\ell = dt$ ($r, t \ge 1$). From $2^{d(r+t)} > 3^{dr}$, we get $2^{r+t} - 3^r \ge 1$, so
   $$2^{dt} > 2^{d(r+t)} - 3^{dr} = (2^{r+t} - 3^r) \sum_{j=0}^{d-1} (2^{r+t})^j (3^r)^{d-1-j} \ge 2^{(d-1)(r+t)}.$$
   Hence $(d-1)(r+t) < dt \implies (d-1)r < t \implies t \ge r + 1$. Then $2^{dt}(2^{dr} - 1) \ge (2^d \cdot 2^{dr}) \cdot 2^{dr - 1} = 2^{d-1} \cdot 4^{dr} > 3^{dr}$, contradicting $2^\ell(2^m - 1) < 3^m$. $\square$

2. **Theorem 3.6 (No Nontrivial Power-of-3 Multiplier 1-Cycles, Zero Baker):** *No nontrivial Steiner 1-cycle has $h = 3^c$ for any $c \ge 0$ (in particular no pure Mersenne 1-cycle $n_0 = 2^m - 1$, $h = 1$).*  
   *Proof.* Rewrite the 1-cycle equation as $2^\ell (3^c 2^m - 1) = 3^{m+c} - 1$. By elementary 2-adic Lifting the Exponent (proved by induction on $v_2(M)$ using $3^{2r} - 1 = (3^r - 1)(3^r + 1)$ and $v_2(3^{2s} + 1) = 1$):
   - If $m + c$ is odd, $v_2(3^{m+c} - 1) = 1 \implies \ell = 1$, forcing $h(2^{m+1} - 3^m) = 1 \implies m = 1$ (trivial).
   - If $m + c$ is even ($m \ge 2$), $v_2(3^{m+c} - 1) = 2 + v_2(m+c)$, so $2^\ell \le 4(m+c)$. Meanwhile $3 \cdot 3^c \le (2^m - 1) h < (2^m - 1) 2^\ell < 3^m$, so $c < m$. Thus $2^\ell < 8m$, giving $3^m < 2^m \cdot 2^\ell < 8m \cdot 2^m$. By induction $8m \cdot 2^m \le 3^m$ for all $m \ge 12$ (base $m=12$: $393{,}216 < 531{,}441$; step: $16(m+1) \le 24 m$). The remaining cases $2 \le m \le 11$ have no integer $\ell$ satisfying $2^\ell(2^m-1) < 3^m < 2^{m+\ell}$. $\square$

3. **Theorem 3.7 (No Mersenne-Prime Falling Length 1-Cycles, Zero Baker):** *For every $\ell \ge 2$ such that $2^\ell - 1$ is prime, no Steiner 1-cycle exists with falling length $\ell$.*  
   *Proof.* In $h (2^{m+\ell} - 3^m) = 2^\ell - 1$, primality forces either $2^{m+\ell} - 3^m = 1$ (impossible for $m+\ell \ge 3$ mod $8$) or $h = 1$ (impossible for $m \ge 2$ by Theorem 3.6; and $m=1 \implies \ell=1$, not prime). $\square$

4. **Theorem 3.8 (Zero-Orbit Pure-$\mathbb{N}$ Farey Bootstrap for Steiner 1-Cycles, Unconditional):**  
   *Every nontrivial Steiner 1-cycle ($m \ge 2$) satisfies $m \ge 971$.*  
   *Proof.* Direct finite check eliminates $m \in \{2, 3, 4\}$, so $m \ge 5$. For any Farey pair $(p_0, q_0), (p_1, q_1)$ with $2^{p_0} < 3^{q_0}$, $3^{q_1} < 2^{p_1}$, $p_1 q_0 = p_0 q_1 + 1$, if $S q_1 \ge m p_1$ ($S = m + \ell$) then raising $2^S(2^m - 1) < 3^m 2^m$ to $q_1$ gives $(2^{p_1})^m (2^m - 1)^{q_1} < (3^{q_1})^m (2^m)^{q_1}$. By monotonicity in $m$, checking $(2^{p_1})^M (2^M - 1)^{q_1} \ge (3^{q_1})^M (2^M)^{q_1}$ at a lower bound $m \ge M$ eliminates Case 1 and forces $m = a q_1 + b q_0 \ge q_1 + q_0$:
   - Step 1 ($M = 5$, $(p_0, q_0) = (19, 12)$, $(p_1, q_1) = (8, 5)$): $(2^8)^5 \cdot 31^5 > (3^5)^5 \cdot 32^5$ (since $256 \cdot 31 = 7936 > 7776 = 243 \cdot 32$) $\implies m \ge 5 + 12 = 17$.
   - Step 2 ($M = 17$, $(p_0, q_0) = (1054, 665)$, $(p_1, q_1) = (485, 306)$): $(2^{485})^{17} (2^{17} - 1)^{306} \ge (3^{306})^{17} (2^{17})^{306}$ (verified in exact arithmetic; alternatively split into two tiny exponent-1 checks via $(65, 41) \to m \ge 94$ then $(485, 306) \to m \ge 971$: $2^{65}(2^{17}-1)^{41} \ge 3^{41}(2^{17})^{41}$ and $2^{485}(2^{94}-1)^{306} \ge 3^{306}(2^{94})^{306}$!) $\implies m \ge 306 + 665 = 971$. $\square$

---

## 4. Lean-4-Ready Formalization Blueprints

All blueprints below build directly on `Collatz/Basic.lean`, `Collatz/Core.lean`, `Collatz/CycleBounds.lean`, and `Collatz/BoundedCheck.lean`. They use **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`**.

### Blueprint 1: `Collatz/FareyCycles.lean` (Unconditional)

Imports: `Collatz.CycleBounds`, `Collatz.BoundedCheck`.

```lean
/-- Pure-ℕ integer Bernoulli inequality: `(m - 1)^k * m + k * m^k ≥ m^(k + 1)` for `1 ≤ m`. -/
theorem nat_bernoulli_sub {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    m ^ (k + 1) ≤ m * (m - 1) ^ k + k * m ^ k

/-- Pure-ℕ Crandall–Bernoulli cycle bound: `(3 * m + 1) * (2^S - 3^k) ≤ k * 2^S`. -/
theorem syracuse_cycle_bernoulli_bound {m k S : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hpow : 3 ^ k < 2 ^ S)
    (hprod : 2 ^ S * m ^ k ≤ (3 * m + 1) ^ k) :
    (3 * m + 1) * (2 ^ S - 3 ^ k) ≤ k * 2 ^ S

/-- Master Pure-ℕ Unimodular Farey-Sandwich Theorem (Eliahou mechanism). -/
theorem farey_sandwich_cycle_bound {m k S p₀ q₀ p₁ q₁ N : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hN : 0 < N) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hpow : 3 ^ k < 2 ^ S) (hprod : 2 ^ S * m ^ k ≤ (3 * m + 1) ^ k)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hhigh : 3 ^ q₁ < 2 ^ p₁) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hge : N ≤ m) (hthresh : (3 * N + 1) ^ q₁ < 2 ^ p₁ * N ^ q₁) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀

/-- Concrete unconditional corollary directly from already-audited `syracuse_no_nontrivial_cycle_le_25000`
via the upper semiconvergent Farey pair `(p₀, q₀) = (84, 53)`, `(p₁, q₁) = (317, 200)` (`N = 12825 ≤ 25001`). -/
theorem nontrivial_cycle_length_ge_253 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    253 ≤ k ∧ 401 ≤ syracuseExpSum k n ∧ 654 ≤ syracuseCollatzSteps k n

/-- Parameterized Eliahou (1993) / Hercher (2023) corollary given any verified threshold `N`. -/
theorem nontrivial_cycle_ge_971_of_verified
    (hver : ∀ m, 0 < m → m < 99781 → ReachesOne m)
    {n k : ℕ} (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    971 ≤ k ∧ 1539 ≤ syracuseExpSum k n ∧ 2510 ≤ syracuseCollatzSteps k n
```

**Proof notes:**
- `nat_bernoulli_sub`: 8-line induction on `k`; step multiplies IH by `m - 1` and uses `k * m^(k-1) * (m - 1) ≤ k * m^k`.
- `farey_sandwich_cycle_bound`: exact 3-step proof from Theorem 2.1; `zify` + `nlinarith` closes the unimodular linear combination `k = a * q₁ + b * q₀` and `S = a * p₁ + b * p₀`.
- Concrete inequalities `2 ^ 84 < 3 ^ 53`, `3 ^ 200 < 2 ^ 317`, `317 * 53 = 84 * 200 + 1`, and `(3 * 12825 + 1) ^ 200 < 2 ^ 317 * 12825 ^ 200` close directly via `norm_num` (all $< 1{,}000$ digits), immediately giving `k ≥ 253, S ≥ 401, L ≥ 654` on top of the already-audited `syracuse_no_nontrivial_cycle_le_25000`! (And `(3 * 99781 + 1) ^ 306 < 2 ^ 485 * 99781 ^ 306` gives `k ≥ 971, S ≥ 1539, L ≥ 2510` whenever `BoundedCheck` is extended to `99781`.)

---

### Blueprint 2: `Collatz/SturmianCycles.lean` (Unconditional — Zero Baker)

Imports: `Collatz.CycleBounds`, `Mathlib.Data.ZMod.Basic`, `Mathlib.FieldTheory.Finite.Basic`, `Mathlib.Algebra.GeomSum`.

```lean
/-- Elementary mod-8 lemma: `2^s - 3^r = 1` with `r ≥ 1` forces `s = 2, r = 1`. -/
theorem two_pow_sub_three_pow_eq_one {s r : ℕ} (hr : 0 < r) (h : 2 ^ s = 3 ^ r + 1) :
    s = 2 ∧ r = 1

/-- Cycle height-profile deviation `Δ_j = k * A_j - j * S`. -/
def cycleDelta (k S : ℕ) (A : ℕ → ℕ) (j : ℕ) : ℤ :=
  (k : ℤ) * (A j : ℤ) - (j : ℤ) * (S : ℤ)

/-- Abstract cycle numerator `W(A) = ∑_{j < k} 3^(k - 1 - j) * 2^(A j)`. -/
def cycleSum (k : ℕ) (A : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (A j)

/-- **Sturmian Coprimality Theorem**: if `gcd S k = 1`, `3^k < 2^S`, and
`∀ i < k, ∀ j < k, Δ_i - Δ_j ≤ k - 1`, then `Nat.Coprime (cycleSum k A) (2^S - 3^k)`. -/
theorem sturmian_coprime {k S : ℕ} {A : ℕ → ℕ}
    (hk : 0 < k) (hpow : 3 ^ k < 2 ^ S) (hcop : Nat.Coprime S k)
    (hbal : ∀ i < k, ∀ j < k, cycleDelta k S A i - cycleDelta k S A j ≤ (k : ℤ) - 1) :
    Nat.Coprime (cycleSum k A) (2 ^ S - 3 ^ k)

/-- **No Nontrivial Sturmian Cycles** (arbitrary `gcd S k`, unconditional, zero Baker). -/
theorem no_nontrivial_sturmian_cycle {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n)
    (hbal : ∀ i < k, ∀ j < k,
      cycleDelta k (syracuseExpSum k n) (fun j => syracuseExpSum j n) i -
      cycleDelta k (syracuseExpSum k n) (fun j => syracuseExpSum j n) j ≤ (k : ℤ) - 1) :
    n = 1

/-- **No Low-Amplitude Nontrivial Cycles** (pure-ℕ dynamical exclusion, unconditional). -/
theorem no_low_amplitude_cycle {n k nmin nmax : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n)
    (hmin_pos : 0 < nmin) (hle : nmin ≤ nmax)
    (hbounds : ∀ j < k, nmin ≤ syracuseIter j n ∧ syracuseIter j n ≤ nmax)
    (hamp : nmax ^ k * ((3 * nmin + 1) * nmax) ^ (k ^ 2 / 4) <
            2 ^ k * nmin ^ k * ((3 * nmax + 1) * nmin) ^ (k ^ 2 / 4)) :
    n = 1
```

**Proof notes:**
- `two_pow_sub_three_pow_eq_one`: Split `s = 0, 1, 2` (`omega`/`norm_num`); for `s ≥ 3`, `8 ∣ 2^s`, while induction on `r` gives `3^r % 8 = 1 ∨ 3^r % 8 = 3`, so `(3^r + 1) % 8 ∈ {2, 4}`, contradiction!
- `sturmian_coprime`: Show `¬ (p ∣ cycleSum k A)` for every prime `p ∣ (2^S - 3^k)` via `Nat.coprime_iff_gcd_eq_one` + `Nat.Prime.dvd_iff_not_coprime` (or `Nat.not_coprime_iff_exists_prime_dvd`). Note `p ≠ 2` (since `2^S - 3^k` is odd) and `p ≠ 3` (since `3 ∣ 3^k, ¬ 3 ∣ 2^S`). In `ZMod p` (with `Fact (Nat.Prime p)`), form units `u₂, u₃ : (ZMod p)ˣ`, take Bézout coefficients `x = Nat.gcdA S k`, `y = Nat.gcdB S k` (`(S : ℤ) * x + (k : ℤ) * y = 1`), define `g := u₃ ^ x * u₂ ^ y`, prove `g ^ (k : ℤ) = u₂` and `g ^ (S : ℤ) = u₃`, establish `((Finset.range k).image Δ) = Finset.Ico c (c + k)` via `Finset.eq_of_subset_of_card_le`, rewrite sum via `Finset.sum_image`, apply `geom_sum_mul`, and obtain `((g : ZMod p) - 1) * (cycleSum k A : ZMod p) = (g ^ ((k - 1) * S + c) : ZMod p) ≠ 0`.
- `no_nontrivial_sturmian_cycle`: Set `d = Nat.gcd S k`, `s = S / d`, `r = k / d`. Prove `A (j + r) = A j + s` for `j + r < k` because `Δ̃ (j + r) - Δ̃ j = r * (A (j + r) - A j - s)` has absolute value `≤ r - 1`. Factor `cycleSum (d * r) A = G * cycleSum r A` and `2 ^ (d * s) - 3 ^ (d * r) = G * (2 ^ s - 3 ^ r)`, cancel `G > 0`, apply `sturmian_coprime` to `(r, s)` and `two_pow_sub_three_pow_eq_one`.
- `no_low_amplitude_cycle`: Prove the exact segment product identity `2 ^ (A b - A a) * n_b * P(I) = n_a * Q(I)` by induction on `b - a`, derive the exact cross-multiplied integer identity from Theorem 3.4, use `d * (k - d) ≤ k ^ 2 / 4` (`by nlinarith` / `omega` on `4 * d * (k - d) ≤ k ^ 2`), deduce `2 ^ (Δ i - Δ j) < 2 ^ k`, hence `Δ i - Δ j ≤ k - 1`, and invoke `no_nontrivial_sturmian_cycle`.

---

### Blueprint 3: `Collatz/Steiner.lean` (Unconditional Infinite Families + Bootstrap; Conditional Full Steiner)

Imports: `Collatz.Core`, `Collatz.SturmianCycles` (for `two_pow_sub_three_pow_eq_one`), `Mathlib.Analysis.SpecialFunctions.Log.Basic` (only for the optional real-to-nat Rhin bridge).

```lean
/-- Canonical definition of a Steiner 1-cycle (circuit): `m ≥ 1` consecutive rising steps
(`syracuseVal = 1` for the first `m - 1` steps) followed by a drop of `ℓ + 1` halvings (`ℓ ≥ 1`). -/
def IsSteinerOneCycle (n₀ m ℓ : ℕ) : Prop :=
  0 < n₀ ∧ Odd n₀ ∧ 0 < m ∧ 0 < ℓ ∧
  syracuseIter m n₀ = n₀ ∧
  (∀ j < m - 1, syracuseVal (syracuseIter j n₀) = 1) ∧
  syracuseVal (syracuseIter (m - 1) n₀) = ℓ + 1

/-- Equivalence with the compressed-map block definition (`m` odd `compStep`s then `ℓ` even `compStep`s). -/
theorem isSteinerOneCycle_iff_comp {n₀ m ℓ : ℕ} (hn : 0 < n₀) (hm : 0 < m) (hℓ : 0 < ℓ) :
    IsSteinerOneCycle n₀ m ℓ ↔
      compIter (m + ℓ) n₀ = n₀ ∧
      (∀ j < m, compIter j n₀ % 2 = 1) ∧
      (∀ j < ℓ, compIter (m + j) n₀ % 2 = 0)

/-- Exact Steiner equations & Mersenne multiplier `h`. -/
theorem steiner_equations {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    3 ^ m < 2 ^ (m + ℓ) ∧
    n₀ * (2 ^ (m + ℓ) - 3 ^ m) = 3 ^ m - 2 ^ m ∧
    ∃ h : ℕ, 0 < h ∧ Odd h ∧ n₀ + 1 = h * 2 ^ m ∧
      h * (2 ^ (m + ℓ) - 3 ^ m) = 2 ^ ℓ - 1 ∧
      2 ^ ℓ * (2 ^ m - 1) < 3 ^ m ∧
      (2 ^ m - 1) * (2 ^ (m + ℓ) - 3 ^ m) < 3 ^ m

/-- **Unconditional Infinite Family 1 (Zero Baker):** `gcd m ℓ = 1` for every Steiner 1-cycle. -/
theorem steiner_coprime {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    Nat.Coprime m ℓ

/-- Elementary 2-adic Lifting the Exponent lemma for `3^M - 1`. -/
theorem twoVal_three_pow_sub_one_le {M : ℕ} (hM : 0 < M) :
    (Odd M → twoVal (3 ^ M - 1) = 1) ∧
    (Even M → twoVal (3 ^ M - 1) = 2 + twoVal M)

/-- **Unconditional Infinite Family 2 (Zero Baker):** No nontrivial 1-cycle with `h = 3^c`
(in particular `c = 0`, pure Mersenne `n₀ = 2^m - 1`). -/
theorem no_nontrivial_steiner_pow_three {n₀ m ℓ c : ℕ}
    (hcyc : IsSteinerOneCycle n₀ m ℓ) (hmult : n₀ + 1 = 3 ^ c * 2 ^ m) :
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1

/-- **Unconditional Infinite Family 3 (Zero Baker):** No 1-cycle when `2^ℓ - 1` is prime. -/
theorem no_steiner_mersenne_prime {n₀ m ℓ : ℕ}
    (hcyc : IsSteinerOneCycle n₀ m ℓ) (hprime : Nat.Prime (2 ^ ℓ - 1)) : False

/-- **Unconditional Zero-Orbit Bootstrap (Zero Baker):** Every nontrivial 1-cycle has `m ≥ 971`. -/
theorem steiner_m_ge_971 {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) (hm : 2 ≤ m) :
    971 ≤ m

/-- Pure-ℕ linear-form-in-logarithms hypothesis (strictly implied by Rhin 1987). -/
def RhinLogBoundNat : Prop :=
  ∀ m S : ℕ, 2 ≤ m → 3 ^ m < 2 ^ S → 3 ^ m < 500 * m ^ 14 * (2 ^ S - 3 ^ m)

/-- Real-to-ℕ bridge proving Rhin's published inequality implies `RhinLogBoundNat`. -/
theorem rhinLogBoundNat_of_real
    (hRhin : ∀ m S : ℕ, 2 ≤ m → 3 ^ m < 2 ^ S →
      (1 : ℝ) / (500 * (m : ℝ) ^ 14) < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) :
    RhinLogBoundNat

/-- **Conditional Full Steiner Theorem (parameterized, NO `axiom`):**
Assuming `RhinLogBoundNat`, the only Steiner 1-cycle is `(n₀, m, ℓ) = (1, 1, 1)`. -/
theorem steiner_theorem_of_rhin (hRhin : RhinLogBoundNat)
    {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1
```

**Proof notes:**
- `steiner_m_ge_971`: Uses a 10-line `steiner_farey_step` helper for `2^S * (2^m - 1) < 3^m * 2^m`, checking `m ∈ {2, 3, 4}` directly, then `(p₁, q₁) = (8, 5)` (`M = 5 → m ≥ 17`), then exponent-1 `(65, 41)` (`M = 17 → m ≥ 94`), then exponent-1 `(485, 306)` (`M = 94 → m ≥ 971`). Every check is a single `norm_num`!
- `steiner_theorem_of_rhin`: Combine `steiner_m_ge_971` (`971 ≤ m`), `(2^m - 1) * (2^(m+ℓ) - 3^m) < 3^m`, `hRhin` (`3^m < 500 * m^14 * (2^(m+ℓ) - 3^m)`), cancel `2^(m+ℓ) - 3^m > 0` to get `2^m - 1 < 500 * m^14`, contradicting `500 * m^14 ≤ 2^m - 1` for `m ≥ 971` (5-line induction on `m` using `971 * (m + 1) ≤ 972 * m` and `972^14 ≤ 2 * 971^14`!).
- `rhinLogBoundNat_of_real`: Uses `Real.add_one_le_exp` applied to `x = S * Real.log 2 - m * Real.log 3 > 1 / (500 * m^14)` to deduce `1 + 1 / (500 * m^14) < Real.exp x = (2 : ℝ)^S / (3 : ℝ)^m`, then clears denominators and casts back to `ℕ`.

---

### Blueprint 4: `Collatz/MCycles.lean` (Simons–de Weger $m$-Cycle System & Pure-$\mathbb{N}$ 2-Cycle Exclusion)

Imports: `Collatz.FareyCycles`, `Collatz.Steiner`.

```lean
/-- An abstract Simons–de Weger `m`-cycle of positive integers (`m ≥ 1`). -/
structure MCycle (m : ℕ) where
  hm : 0 < m
  k : Fin m → ℕ
  ℓ : Fin m → ℕ
  h : Fin m → ℕ
  x : Fin m → ℕ
  hk : ∀ i, 0 < k i
  hℓ : ∀ i, 0 < ℓ i
  hh_pos : ∀ i, 0 < h i
  hh_odd : ∀ i, Odd (h i)
  hx_eq : ∀ i, x i + 1 = h i * 2 ^ (k i)
  hstep : ∀ i : Fin m,
    2 ^ (ℓ i) * x ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = h i * 3 ^ (k i) - 1

def MCycle.K {m : ℕ} (C : MCycle m) : ℕ := ∑ i : Fin m, C.k i
def MCycle.S {m : ℕ} (C : MCycle m) : ℕ := C.K + ∑ i : Fin m, C.ℓ i

/-- **3-Line Pure-ℕ Simons–de Weger Product Bound**: `2^S * xmin^m < 3^K * (xmin + 1)^m`. -/
theorem mCycle_product_bound {m : ℕ} (C : MCycle m) {xmin : ℕ}
    (hmin_pos : 0 < xmin) (hmin : ∀ i, xmin ≤ C.x i) :
    2 ^ C.S * xmin ^ m < 3 ^ C.K * (xmin + 1) ^ m

/-- **Pure-ℕ Chaining Inequality**: `2^(k i) * (x (i+1) + 1) < 3^(k i) * (x i + 1)`. -/
theorem mCycle_chain_step {m : ℕ} (C : MCycle m) (i : Fin m) :
    2 ^ (C.k i) * (C.x ⟨(i.val + 1) % m, Nat.mod_lt _ C.hm⟩ + 1) <
    3 ^ (C.k i) * (C.x i + 1)

/-- **Pure-ℕ 2-Cycle Exponential Height Bound**: `2^(5 * K) < (xmin + 1)^13` (using `3^5 < 2^8`). -/
theorem twoCycle_height_bound (C : MCycle 2) {xmin : ℕ}
    (hmin : xmin = min (C.x 0) (C.x 1)) :
    2 ^ (5 * C.K) < (xmin + 1) ^ 13

/-- **Unconditional 2-Cycle Lower Bound**: Assuming `94 ≤ C.K` (from `FareyCycles` with `N = 1193`),
every 2-cycle satisfies `971 ≤ C.K`. -/
theorem twoCycle_K_ge_971 (C : MCycle 2) (hK : 94 ≤ C.K) : 971 ≤ C.K

/-- **Conditional Full No-2-Cycles Theorem (Simons 2005, NO `axiom`)**:
Combining `RhinLogBoundNat` with `94 ≤ C.K` (verified unconditionally from `N = 1193`),
no 2-cycle exists! -/
theorem no_twoCycle_of_rhin (hRhin : RhinLogBoundNat) (C : MCycle 2) (hK : 94 ≤ C.K) : False
```

**Proof notes:**
- `twoCycle_height_bound`: WLOG `C.x 0 ≤ C.x 1` (by symmetry of `Fin 2`). Then `2 ^ (C.k 0) ≤ C.x 0 + 1`, `2 ^ (C.k 1) ≤ C.x 1 + 1`, and `mCycle_chain_step C 0` gives `2 ^ (C.k 0) * (C.x 1 + 1) < 3 ^ (C.k 0) * (C.x 0 + 1)`. Thus `2 ^ (C.k 0 + C.k 1) < 3 ^ (C.k 0) * (C.x 0 + 1)`. Raising to the 5th power and applying `3 ^ 5 < 2 ^ 8` yields `2 ^ (5 * C.K) < (2 ^ (C.k 0)) ^ 8 * (C.x 0 + 1) ^ 5 ≤ (C.x 0 + 1) ^ 13`.
- `no_twoCycle_of_rhin`: From `twoCycle_K_ge_971`, `971 ≤ C.K`. From `mCycle_product_bound`, `(2 ^ C.S - 3 ^ C.K) * xmin ^ 2 < 3 ^ C.K * (2 * xmin + 1)`. Combining with `hRhin` gives `xmin ^ 2 < 500 * C.K ^ 14 * (2 * xmin + 1)`, hence `xmin + 1 ≤ 1000 * C.K ^ 14 + 2`. Combined with `twoCycle_height_bound`, `2 ^ (5 * C.K) < (1000 * C.K ^ 14 + 2) ^ 13`, contradicting `2 ^ (5 * K) ≥ (1000 * K ^ 14 + 2) ^ 13` for all `K ≥ 971` (proved by 6-line induction using `971 * (K + 1) ≤ 972 * K` and `972 ^ 182 ≤ 32 * 971 ^ 182`).
- Linking `MCycle m` to an actual `syracuseStep` / `compStep` cycle with $m$ local minima (`m` indices where `syracuseVal ≥ 2`) also ensures `C.K = k ≥ 94` directly from `FareyCycles.lean` (so `no_twoCycle_of_rhin` applies directly to `syracuseStep` 2-cycles!).

---

## 5. Summary of Formalization Priorities & Honesty Checklist

| Theorem / Module | Status | Requires Baker/Rhin? | Requires Orbit Check? | Ready for Lean 4? |
|---|---|---|---|---|
| `Collatz/Core.lean`: Exact Syracuse & Terras cycle equations | **Proven & Audited** | No | No | Done |
| `Collatz/CycleBounds.lean`: Product identity, `k ≤ 5` exclusion | **Proven & Audited** (`lean-setup`) | No | No | Done |
| `Collatz/FareyCycles.lean`: Pure-$\mathbb{N}$ Farey-sandwich (`k ≥ 253`, `S ≥ 401`, `L ≥ 654` immediately from `reachesOne_le_25000`; parameterized `k ≥ 971`) | **Unconditional** | No | $N = 12{,}825$ (already $\le 25{,}000$!) | Ready (Blueprint 1) |
| `Collatz/SturmianCycles.lean`: Sturmian coprimality $\gcd(W, 2^S-3^k)=1$ + Low-Amplitude exclusion ($n_{\max}/n_{\min} \ge 2 - o(1)$) | **Unconditional** | No | No | Ready (Blueprint 2) |
| `Collatz/Steiner.lean`: 1-cycle coprimality, $h = 3^c$ (incl. pure Mersenne), Mersenne-prime $\ell$, bootstrap $m \ge 971$ | **Unconditional** | No | No | Ready (Blueprint 3) |
| `Collatz/Steiner.lean`: Full Steiner 1-cycle theorem | **Conditional** (`RhinLogBoundNat` param) | Yes (explicit param) | No | Ready (Blueprint 3) |
| `Collatz/MCycles.lean`: Simons–de Weger $m$-cycle product & chaining bounds, 2-cycle $2^{5K} < (x_{\min}+1)^{13}$, $K \ge 971$ | **Unconditional** | No | $N = 1193$ (for $K \ge 94$) | Ready (Blueprint 4) |
| `Collatz/MCycles.lean`: Full No-2-Cycles theorem (Simons 2005) | **Conditional** (`RhinLogBoundNat` param) | Yes (explicit param) | $N = 1193$ | Ready (Blueprint 4) |
| Full No-Nontrivial-Cycles for arbitrary $k$ and $m \asymp cK$ | **Open Problem** | Insufficient (even Roth fails!) | Insufficient | Blocked by exponential subset-sum barrier ($2.839^K$ vs $3^K$) |
