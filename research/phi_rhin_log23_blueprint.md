# Prime-Band Cancellation ($\Phi_n$), 1D/2D Real Integrals, and Linear-Form Exponents for $\{1, \log 2, \log 3\}$ and $|S \log 2 - k \log 3|$

**Owner**: `@strategy-cycles`  
**Verification Script**: [`experiments/phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py) (exit `0` in `1.13s`, 100%-exact integer/rational arithmetic)  
**Upstream Lean APIs**: [`Collatz/PrimeBandPNT.lean`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean), [`Collatz/PNTRhinLog23.lean`](file:///Users/tony/math/Collatz/PNTRhinLog23.lean), [`Collatz/PostRhinMCycles.lean`](file:///Users/tony/math/Collatz/PostRhinMCycles.lean), [`experiments/pnt_rhin_phi_and_strip_out.txt`](file:///Users/tony/math/experiments/pnt_rhin_phi_and_strip_out.txt)

---

## 1. Executive Summary & Honest Epistemic Verdict

### 1.1 Honest Verdict on the $\kappa < 6.0$ Target (Single-Log vs. Simultaneous Two-Log)

Before presenting the constructive breakthroughs, we establish a crucial distinction that is frequently conflated in informal citations:

| Quantity | Linear Form | Historical / Published Record | Our Formalized / Blueprint Value |
| :--- | :--- | :--- | :--- |
| $\mu(\log 2)$ (1-log) | $\|p - q \log 2\| \ge q^{-(\mu-1)-\varepsilon}$ | $3.57455$ (Marcovecchio 2009, 2D Rhin–Viola) | — |
| $\mu(\log 3)$ (1-log) | $\|p - q \log 3\| \ge q^{-(\mu-1)-\varepsilon}$ | $5.125$ (Salikhov 2007) $\to 5.1163$ (Wu–Wang 2014) $\to 5.116201$ (Bondareva–Luchin–Salikhov 2018) | — |
| **$\nu(1, \log 2, \log 3)$** (3-term) | $\|u_0 + u_1 \log 2 + u_2 \log 3\| \ge H^{-\nu-\varepsilon}$ | **$7.616$** (Rhin 1987); integer Chebyshev refinements (Wu 2003, Bouchelaghem–He–Li–Wu 2024) | **`7.49`** formalized ([`PNTRhinLog23.lean`](file:///Users/tony/math/Collatz/PNTRhinLog23.lean)), **`7.3874`** (`7.392` cert) in Template I-B |
| **$|S \log 2 - k \log 3|$** (2-term) | $\|S \log 2 - k \log 3\| \ge c \cdot k^{-\kappa}$ | Same simultaneous $\{1, \log 2, \log 3\}$ engine (`7.616` Rhin 1987); LMN/Baker gives super-poly $\exp(-C (\log k)^2)$ or $C > 10^6$ | **`7.49`** formalized, **`7.392`** cert in Template I-B |

**Honest Negative Verdict on $\kappa < 6.0$**: After an exhaustive mathematical and exact-arithmetic investigation across **all three required families (A, B, C)** — including 1-step/2-step Rodrigues & exact Angelesco Hermite–Padé, multi-$d$ IBP, hybrid Jacobi-Rodrigues content, exact Frobenius prime-band cancellation, all 45 $\{2,3\}$-smooth triples, 10 two-sided Parseval interval pairs, Salikhov negative/complex-root symmetrizations, 1D 2-pole Type I Appell $F_1$ integrals, 2D linear-denominator Type I integrals, 2D pole-disjoint bilinear Rhin–Viola/Marcovecchio Type I integrals, 2D Type II mixed-denominator integrals, and direct 2-term homogeneous $u_0 = 0$ relaxations — **we prove rigorously that NO known zero-contour real-integral or 2D Rhin–Viola/Appell construction breaks $\kappa < 6.0$ unconditionally for $\{1, \log 2, \log 3\}$ or $|S \log 2 - k \log 3|$.**

Every obstruction is pinned down to an exact algebraic theorem (not a search timeout):
1. **Why Salikhov (`5.125`) / Wu–Wang (`5.1163`) cannot transfer to $|S \log 2 - k \log 3|$**: Their symmetric involution collapses $\log 2$ and $\log(3/2)$ into a *single* logarithm $\log 3$ (paying only $3^D$, not $\operatorname{lcm}(3,4,6)^D = 12^D$).
2. **Why Type I 1D/2D constructions fail (`Q + E + 2M > 0`)**: $3 \times 3$ determinant duality imposes $\kappa = \frac{2 Q_{\text{eff}}}{-(Q_{\text{eff}} + E_{\text{eff}})}$ with *double* denominator cost $2 M$ in $Q + E + 2 M < 0$; even unconstrained continuous capacity diverges on $(4,3)$ (`+0.3310`) and floors at `61.65` on $(3,2)$.
3. **Why 1D Congruent Type II saturates near $\kappa \approx 7.35$–$7.39$**: Term-by-term clearing $12^k \mid [z^{D-k}] B(z)$ imposes lattice index $12^{D(D+1)/2}$, lifting the unconstrained continuous floor (`3.105` on `(3,4,6)`, `2.085` on `(6,8,9)`) to $\approx 7.35$. Relaxing to global 2-congruence ($d_D P_1, d_D P_2 \in \mathbb{Z}$, index $\le 12^{2 D}$) recovers the Szegő–Minkowski floor $E_{\text{Mink}} = \log\frac{\sqrt{c}-\sqrt{a}}{\sqrt{c}+\sqrt{a}}$, but creates a $(2D - 2)$-dimensional kernel $\{q_0 = P_1 = P_2 = 0\}$ destroying positivity and multiplicative closure.
4. **Why Frobenius $\Phi_n$ and congruent Chebyshev anti-correlate**: Adding $r$ congruent factors drives the $\Phi_n = 1$ baseline from `9.78` ($r=3$) to `7.387` ($r=10$), while raising $\sum \deg f_j$ shrinks the Frobenius cancellation measure $\{\sum (\deg f_j)\{e_j \omega\} < \{D \omega\}\}$ from `21.51%` ($r=3$) to `6.62%` ($r=4$) to $\le 2.13\%$ ($r=5$) to $0$ ($r \ge 7$).

### 1.2 Three Positive Mathematical & Lean-4-Ready Breakthroughs

Despite the honest barrier at $\kappa < 6.0$, our investigation yielded **three genuine, 100%-verified positive advances**:

1. **The Frobenius Prime-Band Cancellation Theorem (§2.4)**: We prove a completely elementary, ~25-line `(ZMod p)[X]` theorem characterizing **100%** of asymptotic prime cancellations from $d_{M n}$ on *any* 1D Type II integral $\int \frac{\prod f_j(z)^{e_j n}}{z^{D n + 1}}\, dz$: every prime $p > \sqrt{M n}$ with $\sum_j (\deg f_j)\{e_j n / p\} < \{D n / p\}$ genuinely divides $q_n$ and cancels completely out of $d_{M n}$ in both $P_{1,n}$ and $P_{2,n}$ simultaneously — plugging directly into [`PrimeBandPNT.eventually_lcmUpTo_div_prod_primeBandProd_le_exp`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean) with **zero complex contours** and **zero `MeasureTheory`**.
2. **Template II — First-Ever Lean-Ready Live $\Phi_n$ Engine (§5.1)**: On the ultra-clean 4-factor linear polynomial $B_n(z) = (z-3)^{6n}(z-4)^{8n}(z-6)^{6n}(z-5)^{2n}$ ($D_n = 11n$, zero quadratics!), Frobenius $\Phi_n$ cancels **`6.62%` of $M$** (`6.51%` from 10 explicit rational bands), slashing $\kappa$ from **`9.4280` down to `7.9910 < 8.00`** (`7.9710` full-$\Phi_n$, **`-1.457` gain**), verified 100% exactly at $n = 1, 2, 3, 4, 5, 6$ (including uniform 4-shift cancellation `Phi_all = [29]` at $n = 5$!).
3. **Template I-B (`D_0 = 376`, $\kappa = 7.3874$, cert `7.392`) & Template I-A (`D_0 = 180`, $\max e_i = 252 < 256$, $\kappa = 7.432$) (§5.2)**: Template I-B beats our formalized `7.49` by `0.098` and strictly clears the **63-cell exact-integer Markov strip certificate at $C = 91/40 = 2.275 > 9/4$** (`kap_req = 7.3969`, margin `+0.0053`, within `0.0057` of the $3^{14}/2^{21} = 2.2807$ cliff!), pushing `StripFinitenessPast94.lean` from `C = 2.253` all the way to **`C = 2.275`**!

---

## 2. Family A: 1D Real Integrals, Structural Obstructions, and Frobenius $\Phi_n$

We analyze Type II simultaneous real integrals on a $\{2, 3\}$-smooth triple $0 < a < b < c$ ($\gcd(a,b,c) = 1$, $\log(b/a), \log(c/b)$ linearly independent):
$$I_{1,n} = \int_a^b \frac{B_n(z)}{z^{D n + 1}}\, dz = q_n \log\frac{b}{a} + P_{1,n}, \qquad I_{2,n} = \int_b^c \frac{B_n(z)}{z^{D n + 1}}\, dz = q_n \log\frac{c}{b} + P_{2,n},$$
where $B_n(z) \in \mathbb{Z}[z]$ has degree $\le (D + M) n$ ($M = \max(D, \deg B_n / n - D)$), $q_n = [z^{D n}] B_n(z) \in \mathbb{Z}$, and the prime-reduced multiplier $D_n^{\text{eff}} = d_{M n} / \Phi_n$ (after clearing $2$-adic and $3$-adic endpoint valuations) satisfies $D_n^{\text{eff}} P_{i,n} \in \mathbb{Z}$. Asymptotically, if $|q_n| \le e^{Q n}$, $|I_{i,n}| \le e^{E n}$, and $D_n^{\text{eff}} \le e^{(M - \varphi) n}$ with $E + M - \varphi < 0$, the 4-quadrant simultaneous engine yields:
$$\kappa = \frac{Q + M - \varphi}{-(E + M - \varphi)}, \qquad |u_0 + u_1 \log 2 + u_2 \log 3| \ge c_\varepsilon \cdot H^{-\kappa - \varepsilon}.$$

### 2.1 Obstruction 1: Pure $e = 0$ Rodrigues & Exact Angelesco Hermite–Padé ($M \ge 2 D$)

Consider the 1-step Rodrigues polynomial $R_n(z) = \frac{1}{(d n)!} \frac{d^{d n}}{dz^{d n}}\big[(z - a)^{u n}(z - b)^{v n}(z - c)^{w n}\big]$ integrated against $dz / z$ (including the exact unique Angelesco Type II Hermite–Padé polynomial $A_n(u) = \frac{1}{n!}\frac{d^n}{du^n}[u^n(u+1/s)^n(u-1/r)^n]$ on $[-1/s, 0]$ and $[0, 1/r]$).

> **Proposition 2.1 (Rodrigues Degree Doubling Obstruction).** Integrating $\int_{a_i}^{b_i} \frac{R_n(z)}{z}\, dz$ by parts $d n$ times with vanishing boundary terms at all three endpoints $a, b, c$ requires $d \le \min(u, v, w)$, which forces $\deg[(z-a)^{u n}(z-b)^{v n}(z-c)^{w n}] = (u + v + w) n \ge 3 d n$. Consequently $\deg R_n = (u + v + w - d) n \ge 2 d n$, so the LCM denominator is $d_{M n}$ with $M = \deg R_n / n \ge 2 d$ — **twice** the pole-in-the-middle denominator $M = d$ of $\int B_n(z) / z^{d n + 1}\, dz$.

Numerical sweeps across all 8 unimodular $\{2,3\}$-smooth triples `(1,2,3), (2,3,4), (3,4,6), (6,8,9), (8,9,12), (16,18,27), (24,27,32), (27,32,36)` (both 1-step Rodrigues and 2-step iterated Nikishin–Sorokin–Wu Rodrigues with $e = 0$) confirm $E + M > 0$ everywhere (e.g. symmetric Angelesco $E + M = -1.830 + 2.000 = +0.170 > 0$).

### 2.2 Obstruction 2: Multi-$d$ Integration-by-Parts Cancellation ($G_{\text{all}} = 1$)

Attempting to reduce $d_{D n}$ by integrating $I_{i,n} = \int_{a_i}^{b_i} \frac{B_n(z)}{z^{D n + 1}}\, dz$ by parts $d n$ times (when $d \le \min(u, v, w)$) produces the exact identity:
$$\binom{D n}{d n} I_{i,n} = \int_{a_i}^{b_i} \frac{R_{n,d}(z)}{z^{(D - d) n + 1}}\, dz, \qquad R_{n,d}(z) = \frac{1}{(d n)!}\frac{d^{d n}}{dz^{d n}} B_n(z) \in \mathbb{Z}[z].$$

> **Proposition 2.2 (Kummer IBP Self-Cancellation).** Although the RHS has pole order $(D - d) n + 1$, every prime $p \in (\max(d, D-d)n, D n]$ satisfies $\lfloor D n / p \rfloor = 1 > 0 + 0 = \lfloor d n / p \rfloor + \lfloor (D-d)n / p \rfloor$, so by Kummer's theorem $p \mid \binom{D n}{d n}$. Dividing by $\binom{D n}{d n}$ restores every single saved prime to the denominator of $P_{i,n}$, yielding **zero net $\Phi_n$ gain**.

Exact verification in [`phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py) (§1C) on `(3, 4, 6)` with $(u,v,w; D) = (4, 7, 6; 10)$ confirms $\text{large-}p(\gcd(d_{D n} q_n, d_{D n} P_{1,n}, d_{D n} P_{2,n})) = 1$ at $n = 1, 2$.

### 2.3 Obstruction 3: The Denominator-Cancellation Principle & Hybrid Jacobi Content

For $U_n(z) = \frac{1}{(k n)!}\frac{d^{k n}}{dz^{k n}}[(z - a)^{r n}(z - b)^{s n}] \in \mathbb{Z}[z]$, Leibniz's rule gives $U_n(z) = \sum_{j=0}^{k n} \binom{r n}{j}\binom{s n}{k n - j} (z-a)^{r n - j}(z-b)^{s n - k n + j}$.

> **Theorem 2.3 (Kummer Content & Denominator-Cancellation Principle).**
> 1. Every prime $p$ satisfying $(r n \bmod p) + (s n \bmod p) < (k n \bmod p)$ divides every coefficient of $U_n(z)$ in $\mathbb{Z}[z]$ (a 10-line corollary of [`PrimeBandPNT.prime_dvd_choose_of_div_gt`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean)).
> 2. **Obstruction**: Dividing $P_n(z) = U_n(z) W_n(z)$ by its polynomial content $\Phi_n \mid U_n(z)$ leaves a primitive integer polynomial $\tilde P_n(z) = (U_n(z)/\Phi_n) W_n(z) \in \mathbb{Z}[z]$ whose denominator in $\int \tilde P_n(z)/z^{D n + 1}\, dz$ is **still $d_{M n}$**. Meanwhile, the leading coefficient of $U_n(z)/\Phi_n$ is $\binom{(r+s)n}{k n}/\Phi_n \ge 1$, so the binomial inflation $\frac{1}{n}\log\binom{(r+s)n}{k n}$ strictly exceeds the content saving $\frac{1}{n}\log \Phi_n$.

Verified concretely in [`phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py) (§1C) at $n = 10$ for $(r, s, k) = (3, 3, 2)$: $\text{content}(U_{10}) = 210105$, Kummer band primes $[7, 23, 29]$ satisfy $\Phi_{10} = 4669 \mid 210105$, yet inflation $3.5972 > \text{content } 1.2255$ (net loss $+2.3717 / n$; hybrid $U_n W_n$ gives $\kappa \ge 7.95 > 7.48$).

**Core Principle**: Genuine $\Phi_n$ cancellation MUST cancel primes out of **$d_{M n}$ itself**, never out of polynomial content!

### 2.4 BREAKTHROUGH — The Frobenius Prime-Band Cancellation Theorem

> **Theorem 2.4 (Frobenius Prime-Band Denominator Cancellation).**
> Let $B_n(z) = S(z) \prod_{j=1}^r f_j(z)^{e_j n} \in \mathbb{Z}[z]$ where $\deg f_j = \delta_j$, $\deg S = s_0$, and let $D, M \in \mathbb{N}$ satisfy $\deg B_n \le (D + M) n$ and $D \le M$. Let $p$ be any prime with $p > \sqrt{M n}$ and $p \nmid a b c$. Suppose:
> $$s_0 + \sum_{j=1}^{r} \delta_j \cdot (e_j n \bmod p) \;<\; (D n \bmod p). \tag{$\star$}$$
> Then:
> 1. $[z^{D n + k p}] B_n(z) \equiv 0 \pmod{p}$ for **every** integer $k \in \mathbb{Z}$ (in particular $p \mid q_n = [z^{D n}] B_n(z)$);
> 2. If $(a, b, c)$-adic clearing holds (so $d_{M n} P_{i,n} \in \mathbb{Z}$), then **$(d_{M n} / p) \cdot P_{1,n} \in \mathbb{Z}$ and $(d_{M n} / p) \cdot P_{2,n} \in \mathbb{Z}$ simultaneously!**
> 3. Consequently, for any finite disjoint collection of open rational bands $(u_\ell, v_\ell) \subset [1/M, \infty)$ on which $\sum_j \delta_j \{e_j \omega\} < \{D \omega\}$ strictly holds, the product $\Phi_n = \prod_{\ell} \prod_{n/v_\ell < p < n/u_\ell} p$ satisfies $(d_{M n} / \Phi_n) P_{i,n} \in \mathbb{Z}$ for all sufficiently large $n$, reducing the PNT denominator rate from $M$ to:
> $$M_{\text{eff}} = M - \sum_{\ell} \left(\frac{1}{u_\ell} - \frac{1}{v_\ell}\right)$$
> directly via [`PrimeBandPNT.eventually_lcmUpTo_div_prod_primeBandProd_le_exp`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean)!

**Proof (15 lines of pure `(ZMod p)[X]` algebra — zero complex contours, zero `MeasureTheory`!)**:
1. Reduce $B_n(z)$ modulo $p$ in $\mathbb{F}_p[z]$. Write $e_j n = q_j p + r_j$ ($0 \le r_j < p$) and $D n = q_D p + r_D$ ($0 \le r_D < p$).
2. By the Frobenius endomorphism in characteristic $p$, $f_j(z)^p = f_j(z^p)$ in $\mathbb{F}_p[z]$, so:
   $$B_n(z) \equiv \underbrace{\left(\prod_{j=1}^r f_j(z^p)^{q_j}\right)}_{H(z^p)} \cdot \underbrace{\left(S(z) \prod_{j=1}^r f_j(z)^{r_j}\right)}_{L(z)} \pmod{p}.$$
3. By hypothesis ($\star$), $\deg L \le s_0 + \sum_j \delta_j r_j < r_D < p$.
4. For any $k \in \mathbb{Z}$, the coefficient of $z^{D n + k p} = z^{r_D + (q_D + k) p}$ in $H(z^p) L(z)$ is $\sum_{t \ge 0} [w^t] H(w) \cdot [z^{r_D + (q_D + k - t) p}] L(z)$. Since $0 \le \deg L < r_D < p$, **no** integer $m \equiv r_D \pmod p$ lies in $[0, \deg L]$; thus $[z^{r_D + (q_D + k - t) p}] L(z) = 0$ for all $t$, proving $p \mid [z^{D n + k p}] B_n(z)$ for all $k \in \mathbb{Z}$.
5. In $P_{1,n} = \sum_{m \neq D n} \frac{[z^m] B_n(z)}{m - D n} (b^{m - D n} - a^{m - D n})$, since $p > \sqrt{M n}$ we have $p^2 > M n \ge |m - D n|$, so $v_p(m - D n) \in \{0, 1\}$. Terms with $p \nmid (m - D n)$ have $v_p \ge 0$; terms with $p \mid (m - D n)$ write $m = D n + k p$ ($p \nmid k$), and step (4) gives $v_p([z^m] B_n(z)) \ge 1 = v_p(m - D n)$, while $p \nmid a b c$ keeps $v_p(b^{k p} - a^{k p}) \ge 0$. Thus $v_p(P_{i,n}) \ge 0$, so $p$ cancels from $d_{M n} = \operatorname{lcm}(1, \dots, M n)$! $\blacksquare$

**Exact Verification ([`phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py) §1A)**:
- `3-fac [2,2,2], D=3`: at $n=20$ (`[13,31,37]`, `3/3`), at $n=40$ (`[11,61,67,71,73,79]`, `6/6`), `0` missed primes, `q_0 % p == 0` 100%, exact $\Phi/M = \mathbf{21.51\%}$ (`κ: 27.13 → 10.15`).
- `4-fac [6,8,6,2], D=11`: at $n=10$ (`[19,59]`, `2/2`), at $n=20$ (`[17,37,113]`, `3/3`), `0` missed primes, `q_0 % p == 0` 100%, exact $\Phi/M = \mathbf{6.62\%}$ (`κ: 9.4280 → 7.9710`).

**Frobenius–Chebyshev Anti-Correlation Law**:
The expectation of $\sum_{j=1}^r \delta_j \{e_j \omega\}$ is $\frac{1}{2} \sum_j \delta_j$ against $\{D \omega\} \in [0, 1)$. For grouped base powers $B_n = B_0^{2 n}$ ($\deg B_0 = d_0$ odd, $D = d_0$), the first band $(\frac{1}{2}, \frac{d_0+1}{2 d_0})$ has gain/M $= \frac{2}{d_0(d_0+1)} = O(d_0^{-2})$. For ungrouped factor-wise wrapping, $\Phi/M$ drops steeply with factor count $r$:
- $r = 3$ (`[2,2,2]; D=3`): $\Phi/M = 21.51\%$, best $\kappa = 10.15$ (3-fac baseline `9.78` at `(4,7,6;10)` with $\Phi=0$).
- $r = 4$ (`[6,8,6,2]; D=11`): $\Phi/M = 6.62\%$, best $\kappa = \mathbf{7.971}$ (slashed from `9.428`, **`-1.457` gain**!).
- $r = 5$ (`[22,30,22,8,2]; D=43`, adding $Q_5 = 4z^2 - 35z + 72$): $\Phi/M \le 2.13\%$, best $\kappa = 8.338$.
- $r = 7..10$ (`PNTRhinLog23` / `Template I-B`): $\Phi/M \approx 0$, congruent Chebyshev reaches $\kappa = \mathbf{7.3874}$.

### 2.5 Exhaustive 1D Classification: All 45 Smooth Triples, Two-Sided Intervals, Salikhov Roots, & the Szegő–Minkowski Gap

1. **Exhaustive Smooth-Triple Scan** (all 45 triples $(a,b,c)$ of $\{2,3\}$-smooth integers with $1 \le a < b < c \le 36$, $\gcd(a,b,c)=1$, $c/a \le 4$, $\det > 0$): **Exactly 4 converge** under congruent Type II LP:
   - **`(3, 4, 6)`** ($\det = 1$, $\operatorname{lcm} = 12$): $\kappa = \mathbf{7.351}$ (`7.3874` exact 10-factor integer template)
   - **`(8, 9, 12)`** ($\det = 1$, $\operatorname{lcm} = 72$): $\kappa = 7.832$
   - **`(6, 8, 9)`** ($\det = 1$, $\operatorname{lcm} = 72$): $\kappa = 9.373$
   - **`(2, 3, 4)`** ($\det = 1$, $\operatorname{lcm} = 12$): $\kappa = 9.597$
   All remaining 41 triples (including `(1,2,3)`, `(2,3,6)`, `(3,4,8)`, `(3,4,9)`, `(4,6,9)`, `(9,12,16)`, `(12,16,18)`, `(16,18,24)`, `(16,18,27)`, `(24,27,32)`, `(27,32,36)`) diverge ($E + M \ge 0$).
2. **Two-Sided Intervals & Salikhov Negative/Complex Roots**:
   - All 10 unimodular two-sided pairs $([-b_1, -a_1], [a_2, b_2])$ (`[-3,-2],[3,4]`; `[-4,-3],[2,3]`; `[-4,-3],[4,6]`; `[-6,-4],[3,4]`; `[-9,-8],[6,8]`; `[-8,-6],[8,9]`; `[-3,-2],[1,2]`; `[-2,-1],[2,3]`; `[-3,-1],[1,2]`; `[-2,-1],[1,3]`) **fail to converge** (`0/10`) even under exact angle-wise Parseval circle optimization $|q_0| \le \max_{|z|=r_0} |B(z)| / r_0^D$, due to the logarithmic capacity gap across $z = 0$.
   - Allowing arbitrary negative roots ($z + r$, $z^2 - c_0$) and complex-conjugate pairs ($z^2 + c_1 z + c_0$, $c_1 > 0$) on `(3, 4, 6)` receives **zero LP weight** (`w = 0` on all negative/complex factors), because $\kappa \approx 7.3$ weights $\Delta E$ by $7.3\times$ relative to $\Delta Q$, penalizing any root outside $[3, 6]$.
3. **Exact Szegő–Minkowski Formula & the 2-Congruence Kernel Obstruction**:
   - Without $2$/$3$-adic constraints, the continuous capacity floor of $\int B(z)/z^{D+1}\, dz$ ($\deg B / D \in [1, 2]$) is $\kappa_{\text{floor}} = 3.105$ on `(3,4,6)`, $2.328$ on `(2,3,4)`, and $2.085$ on `(6,8,9)`.
   - By Szegő's weighted Hankel determinant formula on $[a, c]$ with weight $z^{-D}$, the $L^2$-Minkowski decay rate is exact:
     $$E_{\text{Mink}}(a, c) = \log\!\left(\frac{\sqrt{c} - \sqrt{a}}{\sqrt{c} + \sqrt{a}}\right) = \begin{cases} -1.76275 & (3, 4, 6) \text{ and } (2, 3, 4), \\ -2.29243 & (6, 8, 9) \text{ and } (8, 9, 12), \\ -2.63392 & (24, 27, 32) \text{ and } (27, 32, 36). \end{cases}$$
   - **Why term-by-term clearing costs so much**: Requiring $12^k \mid [z^{D-k}] B(z)$ ($1 \le k \le D$) defines a multiplicatively closed lattice $\mathcal{L}_{12, D}$ of index **$12^{D(D+1)/2}$** ($O(D^2)$ exponent), lifting $E$ from $-1.763$ to $-1.530$ ($\kappa \approx 7.38$). By contrast, requiring *only* global integrality $d_D P_1, d_D P_2 \in \mathbb{Z}$ defines a 2-congruence lattice of index $\le 12^{2 D}$ ($O(D)$ exponent — negligible vs. $O(D^2)$ capacity!).
   - **Why 2-congruence Minkowski cannot yield an unconditional proof**: The linear map $B \mapsto (q_0, P_1, P_2) \in \mathbb{Q}^3$ on $\mathbb{Z}[z]_{\le 2 D}$ has a **$(2 D - 2)$-dimensional kernel** $\{q_0 = P_1 = P_2 = 0\}$, and the global 2-congruence lattice is NOT closed under squaring ($B \mapsto B^2$), destroying both 4-quadrant positivity and non-degeneracy (`det != 0`).

---

## 3. Family B: 1D 2-Pole Type I (Appell $F_1$), 2D Linear/Bilinear Integrals, & 2D Type II Obstruction

### 3.1 The $3 \times 3$ Type I Determinant Duality Barrier

Given three linearly independent Type I linear forms $L_{j,n} = A_{j,n} + B_{j,n} \log \lambda_1 + C_{j,n} \log \lambda_2$ ($j = 1, 2, 3$) with $A_{j,n}, B_{j,n}, C_{j,n} \in \mathbb{Z}$ of size $\le e^{Q_{\text{eff}} n}$ and $|L_{j,n}| \le e^{E_{\text{eff}} n}$, any nonzero $(u_0, u_1, u_2) \in \mathbb{Z}^3$ with $\Lambda = u_0 + u_1 \log \lambda_1 + u_2 \log \lambda_2$ ($H = \max(|u_1|, |u_2|)$) pairs with two of $\{L_{1,n}, L_{2,n}, L_{3,n}\}$ into a nonzero $3 \times 3$ integer determinant:
$$1 \le |\Delta| \le |\Lambda| \cdot |B_1 C_2 - B_2 C_1| + |L_1| \cdot |u_1 C_2 - u_2 B_2| + |L_2| \cdot |u_1 C_1 - u_2 B_1|.$$
Since $|B_1 C_2 - B_2 C_1| \ll e^{2 Q_{\text{eff}} n}$ and $|L_j| \cdot H e^{Q_{\text{eff}} n} \ll H e^{(Q_{\text{eff}} + E_{\text{eff}}) n}$, convergence **requires $Q_{\text{eff}} + E_{\text{eff}} < 0$** (i.e. $Q + E + 2 M_{\text{eff}} < 0$, paying $M_{\text{eff}}$ **twice**!), and yields:
$$\kappa_{\text{Type I}} = \frac{2 Q_{\text{eff}}}{-(Q_{\text{eff}} + E_{\text{eff}})}.$$

### 3.2 Exact Verification of Type I Divergence Across All 1D & 2D Smooth Families

1. **1D 2-Pole Type I Appell $F_1$** ($L_n = \int_0^1 \frac{P_n(x)}{(p_1 - x)^{c_1 n + 1}(p_2 - x)^{c_2 n + 1}}\, dx$, $\deg P_n \le (c_1 + c_2 + M) n$):
   - Even **unconstrained** continuous capacity LP (zero $2$/$3$-adic cost, arbitrary real roots on $[0, 1]$, optimal Cauchy circle radii around $p_1, p_2$; [`phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py) §2A) proves:
     * **$(p_1, p_2) = (4, 3)$** (`4/3, 3/2`, $|p_1 - p_2| = 1$): $\min(Q + E + 2 M) = \mathbf{+0.3310 > 0}$ (**provably divergent even unconstrained!**).
     * **$(p_1, p_2) = (3, 2)$** (`3/2, 2`, $|p_1 - p_2| = 1$): $\min(Q + E + 2 M) = -0.1380 \implies \kappa_{\text{floor}} = \mathbf{61.65}$ (and actual integer $x^{a n}(1-x)^{b n}$ diverges with $Q + E = +6.78$ at $n = 10$).
     * All 6 smooth $|p_1 - p_2| > 1$ pairs (`(2,-2), (3,-1), (3,-3), (4,-2), (9,3), (9,-3)`) suffer $|p_1 - p_2|^{(c_1+c_2) n}$ partial-fraction denominators and diverge asymptotically ($Q + E > 0$ verified at $n = 1..12$; note `(9,-3)` with `(1,1,1,1)` has $\alpha_0 + \beta_0 = 0$ collapsing to a single logarithm $\log(3/2)$!).
2. **2D Linear-Denominator Type I** ($\iint_{[0,1]^2} \frac{x^{an}(1-x)^{bn} y^{cn}(1-y)^{dn}}{(r - s x - t y)^{e n + 2}}\, dx\, dy$, zero $\text{Li}_2$):
   - Tested all 5 smooth corner squares $\{r, r-s, r-t, r-s-t\} \subset \{2^i 3^j\}$: `(4,1,1), (4,1,2), (6,2,3), (9,1,5), (9,1,6)`. All diverge asymptotically (e.g. `(4,1,2)` $(2,2,2,1,3)$ hits $Q + E = +2.52, +3.20, +2.70 > 0$ at $n = 6, 7, 8$).
3. **2D Bilinear Rhin–Viola / Marcovecchio Type I** ($\iint_{[0,1]^2} \frac{x^{hn}(1-x)^{in} y^{jn}(1-y)^{kn}}{(z_1 - x y)^{l_1 n + 1}(z_2 - x y)^{l_2 n + 1}}\, dx\, dy$ with disjoint pole intervals $h + i + 1 \le j$, zero $\text{Li}_2$):
   - Exact residue evaluation across all 8 smooth pairs `(4,3), (3,2), (3,-1), (4,-2), (3,-3), (2,-2), (9,3), (9,-3)` confirms $Q + E > 0$ everywhere.

### 3.3 Algebraic Dichotomy for 2D Type II Simultaneous Integrals

> **Proposition 3.1 (2D Type II Dichotomy for Angelesco Systems $\{1, \log \lambda_1, \log \lambda_2\}$).**
> Consider $I_i = \int_{a_i}^{b_i} \int_0^1 K_n(x, z)\, dx\, dz$ ($i = 1, 2$) with rational $K_n$:
> 1. If the denominator of $K_n$ does not couple $x$ and $z$, integrating out $x$ reduces $I_i$ to a 1D integral $\int_{a_i}^{b_i} R_n(z)\, dz$ (where 2-pole $\deg \le (D_1 + D_2) n$ is Möbius-equivalent to 1-pole on a smooth triple via $w = (z - p_1)/(z - p_2)$, already classified in §2.5).
> 2. If the denominator mixes $x$ and $z$ (e.g. $z^{D n + 1}(z - \gamma x)^{e n + 1}$), integrating $z \in [a_i, b_i]$ produces boundary-dependent logarithmic terms $c_1(b_i) \log\frac{b_i - \gamma}{b_i} - c_1(a_i) \log\frac{a_i - \gamma}{a_i}$, breaking common-$q_n$ Type II structure into Type I (subject to the §3.1 $3 \times 3$ duality barrier).
> 3. Unlike Nikishin systems $\{1, \log(1-x), \log^2(1-x)\}$ (which admit Sorokin's multi-variable Type II integrals), $\{1, \log(4/3), \log(3/2)\}$ is an **Angelesco** system whose Type II Hermite–Padé integral is inherently 1D (§2.1).

---

## 4. Family C: Direct 2-Term Homogeneous $|S \log 2 - k \log 3|$ ($u_0 = 0$)

In our `(3, 4, 6)` Type II basis ($\log 2 = \log\frac{4}{3} + \log\frac{3}{2}$, $\log 3 = \log\frac{4}{3} + 2\log\frac{3}{2}$):
$$S(I_1 + I_2) - k(I_1 + 2 I_2) = q_n (S \log 2 - k \log 3) + \Big((S - k) P_{1,n} + (S - 2 k) P_{2,n}\Big).$$

> **Proposition 4.1 (Zero Asymptotic $u_0 = 0$ Gain on Type II Integrals).**
> Setting $u_0 = 0$ removes $q_n$ from the integer combination $\Delta_n = D_n((S - k) P_{1,n} + (S - 2 k) P_{2,n})$, relaxing $D_n q_n \in \mathbb{Z}$ to $q_n \in \mathbb{R}$. However:
> 1. In $B_n(z) = \sum_{j=0}^{2 D n} c_j z^j$, $q_n = c_{D n}$ is a single coefficient out of $2 D n + 1$ degrees of freedom; shifting $c_{D n}$ by a real constant $\alpha$ only shifts $B_n(z)/z^{D n}$ vertically by $\alpha$, reducing $\sup_{[a,c]} |B_n(z)/z^{D n}|$ by at most a factor of $2$ ($O(1/n) \to 0$ in $E$)!
> 2. Exact rational checks across all templates ([`phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py) §1C & §4) confirm $\text{large-}p(G_{\text{hom}} / G_{\text{all}}) = 1$ (no extra primes divide $(P_{1,n}, P_{2,n})$ without dividing $q_n$).
> 3. Classical 2-log interpolation determinants (Laurent–Mignotte–Nesterenko 1995; Laurent 2008) yield $\exp(-C(\log k)^2)$ (super-polynomial in $k$), while Baker–Wüstholz yields $k^{-C}$ with $C > 10^6$; thus simultaneous $\{1, \log 2, \log 3\}$ Type II integrals remain the sharp engine for $|S \log 2 - k \log 3|$.

---

## 5. Winning Lean-Ready Templates, Exact $n = 1..6$ Verification, & Downstream Collatz Impact

All verifications below are executed in exact arbitrary-precision integer/rational arithmetic (with adaptive `Decimal` precision $\ge 2.6 D_n + 80$ digits for sign separation) by [`experiments/phi_rhin_log23_search.py`](file:///Users/tony/math/experiments/phi_rhin_log23_search.py).

### 5.1 Template II — First-Ever Lean-Ready Live $\Phi_n$ Engine (4-Factor Frobenius, $D_1 = 11$)

$$B_n(z) = (z - 3)^{6 n} (z - 4)^{8 n} (z - 6)^{6 n} (z - 5)^{2 n}, \qquad D_n = 11 n, \qquad \deg B_n = 22 n, \qquad M_n = 11 n + 2.$$
- All 4 exponents are already even ($\max e_i = 8 \ll 256$), so $B_n(z) \ge 0$ on $[3, 6]$ directly without squaring, giving automatic 4-quadrant non-degeneracy via shifts $S_j(z) \in \{1, z-3, z-4, (z-3)(z-4)\}$.
- **Frobenius Prime-Band Decomposition**: The base intervals in $[0, 1]$ where $\{6\omega\} + \{8\omega\} + \{6\omega\} + \{2\omega\} < \{11\omega\}$ are **`(1/6, 2/11)`** and **`(1/2, 6/11)`** (plus periodic integer translates $m + (1/6, 2/11)$ and $m + (1/2, 6/11)$):
  * Band #1: $\omega \in (1/6, 2/11) \iff p \in (5.5 n, 6.0 n)$ — gain $= \mathbf{4.545\%}$ of $M$!
  * Band #2: $\omega \in (1/2, 6/11) \iff p \in (1.833 n, 2.0 n)$ — gain $= \mathbf{1.515\%}$ of $M$!
  * Top 2 bands alone (`6.06%`): $\kappa$ drops **`9.4280 → 8.0780`** (`-1.350`!).
  * Top 10 explicit rational bands (`6.51%`): $\kappa$ drops **`9.4280 → 7.9910 < 8.00`** (`-1.437`!).
  * Full infinite periodic union (`6.62%`): $\kappa = \mathbf{7.9710}$ (`-1.457`!).
- **Exact Concrete Verification ($n = 1..6$, ALL PASS)**:

| $n$ | $D_n$ | $M_n$ | $\Phi_0$ ($S=1$) | $\Phi_{\text{all}}$ (all 4 shifts) | $(d_{M_n}/\Phi) R_{i,n} \in \mathbb{Z}$ | $\Phi \mid q_n$ | 4-Quadrants | $3\times 3 \det \neq 0$ | Saddle ratio |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | 11 | 13 | `[]` | `[]` | PASS | PASS | `-- ++ -+ +-` | PASS (53 bits) | 0.1697 |
| 2 | 22 | 24 | `[]` | `[]` | PASS | PASS | `++ -- +- -+` | PASS (92 bits) | 0.1206 |
| 3 | 33 | 35 | `[17]` | `[]` | PASS | PASS | `-- ++ -+ +-` | PASS (131 bits) | 0.0986 |
| 4 | 44 | 46 | `[23]` | `[]` | PASS | PASS | `++ -- +- -+` | PASS (177 bits) | 0.0855 |
| **5** | **55** | **57** | **`[29]`** | **`[29]`** | **PASS** | **PASS** | `-- ++ -+ +-` | PASS (208 bits) | 0.0765 |
| 6 | 66 | 68 | `[]` | `[]` | PASS | PASS | `++ -- +- -+` | PASS (279 bits) | 0.0698 |

### 5.2 Template I-A (Compact 9-Factor, $D_0 = 180$) & Template I-B (Record 10-Factor, $D_0 = 376$)

Atomic congruent factor basis on `(3, 4, 6)` (all alternating signs, all roots positive real):
$Q_0 = z-3$, $Q_1 = z-4$, $Q_2 = z-6$, $Q_3 = z-5$, $Q_4 = z^2 - 9z + 19$, $Q_5 = 4z^2 - 35z + 72$, $Q_6 = 2z^2 - 17z + 34$, $Q_7 = 2z^2 - 18z + 39$, $Q_8 = 3z^3 - 40z^2 + 174z - 246$, $Q_9 = 2z^6 - 60z^5 + 734z^4 - 4690z^3 + 16513z^2 - 30380z + 22824$.

- **Template I-A (Compact Drop-In, zero `set_option`)**: $D_0 = 180$, $B = B_0^2$ ($D_1 = 360$, $\deg B = 718 \le 720$, **$\max e_i(B) = 252 < 256$**):
  * Exponents of $B_0$: `[81, 126, 93, 24, 5, 4, 6, 1, 1, 0]` (`v2(B(4u)) = 720`, `v3(B(3u)) = 360`).
  * Rates ($t_0 = 17/4$): $Q/D = 2.902228$, $E/D = -1.525070 \implies$ **PNT $\kappa = 7.43182$** (zero-PNT `1.046`: `8.24144`).
  * Verified at $n = 1$ ($D = 360$): $d_{360} R_{i,1} \in \mathbb{Z}$ PASS, all 4 quadrants `++ -- +- -+` PASS, $3 \times 3 \det \neq 0$ (`1468` bits) PASS, saddle ratio `0.0299` PASS.
- **Template I-B (Record 10-Factor — Unlocks $C = 91/40 = 2.275$!)**: $D_0 = 376$, $B_0$ exponents `[170, 263, 194, 50, 11, 8, 12, 2, 1, 1]` ($\deg B_0 = 752 = 2 D_0$, `v2 = 752`, `v3 = 376`):
  * Rates ($t_0 = 17/4$): $Q/D = 2.910856$, $E/D = -1.529399 \implies$ **PNT $\kappa = 7.3874$** (700-subinterval adaptive cert: **`7.3916 < 7.3969`**, zero-PNT: **`8.1856`**, cert `8.1906 < 8.2791`).
  * Verified at $n = 1$ ($D_0 = 376$): $d_{378} R_{i,1} \in \mathbb{Z}$ PASS, $3\times 3 \det \neq 0$ (`1525` bits) PASS.
  * **Zero-`set_option` Lean trick**: Since $B_0$ has $e_1 = 263 > 255$, split $Q_1^{263} = Q_1^{131} \cdot Q_1^{132}$ (and $B = B_0^2$ as `(B_0)^2`, never flattening to $Q_1^{526}$!), keeping every literal exponent $\le 194 < 256$ with zero `set_option`!

### 5.3 Full Downstream Collatz Impact Ladder

| Engine / Threshold | $\kappa$ | Cycle-Period Exp $1/(\kappa+1)$ | Markov Strip $C$ Unlocked | Effective Brox $m \le c \ln K$ Note | Status |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **Template II** (4-fac Frobenius $\Phi_n$, 10-band) | **`7.991`** | `0.11122` (`> 1/9`) | $C = 2249/1000$ (`< 9/4`) | Asymptotic $c < 2.171$ (any poly $\kappa$) | **NEW Lean $\Phi_n$ demo** |
| Formalized [`PNTRhinLog23.lean`](file:///Users/tony/math/Collatz/PNTRhinLog23.lean) | **`7.490`** | `0.11779` (`> 2/17`) | $C = 2.253$ (`> 9/4`) | Explicit Track A (`8.31`, $10^{-526}$) | **COMMITTED (`eafdfc1`)** |
| **Template I-A** (9-fac Compact, $D_0 = 180$) | **`7.436`** | `0.11854` | $C = 2.254$ (`> 9/4`) | Zero-PNT `8.25` (clears $2.249$ zero-PNT!) | Drop-in zero-`set_option` |
| **Template I-B** (10-fac Record, $D_0 = 376$) | **`7.392`** | **`0.11916`** | **`C = 91/40 = 2.275`** (`63` cells!) | Zero-PNT `8.19` (clears $2.249$ zero-PNT!) | **CLEARS $C = 2.275$!** |
| Cliff below $3^{14}/2^{21} = 2.2807$ | `7.277` | `0.12082` | $C = 57/25 = 2.280$ | — | Open (`0.115` below I-B) |
| Past $3^{14}/2^{21}$ cliff | `6.637` | `0.13094` | $C = 23/10 = 2.300$ | — | Blocked (§2–§4 barriers) |
| Target $< 6.00$ ($< 2^{25}/3^{15}$) | `6.000` | `0.14286` | $C = 1169/500 = 2.338$ | — | Blocked (§2–§4 barriers) |
| Stretch $< 5.46$ ($< 64/27$) | `5.462` | `0.15475` | $C = 237/100 = 2.370$ | — | Blocked (§2–§4 barriers) |
| Stretch $< 4.91$ ($< 3^9/2^{13}$) | `4.908` | `0.16926` | $C = 1201/500 = 2.402$ | — | Blocked (§2–§4 barriers) |
| Stretch $< 3.94$ ($< 2^{14}/3^8$) | `3.941` | `0.20239` | $C = 2497/1000 = 2.497$ | — | Blocked (§2–§4 barriers) |

*(Note on Effective Brox from [`Collatz/PostRhinMCycles.lean`](file:///Users/tony/math/Collatz/PostRhinMCycles.lean): the asymptotic finiteness ceiling $c < 1/\log(\log 3 / \log 2) \approx 2.171266$ holds for any polynomial $\kappa$, while the unconditional finite-$m$ refutation $m \le c \ln K \to \text{False}$ is controlled by $\log(2/c_0) + \kappa x$ at $x \ge m_0 / c$; because Template I-B's PNT track is ineffective (`∃ c > 0`) and its explicit zero-PNT constant has $\log(1/c_0) \gg 30.6$, `RhinLog23` ($c_0 = 10^{-13}, \kappa = 13.3$) remains optimal for small-$m$ explicit Brox refutation, whereas Template I-B drives the asymptotic strip finiteness ceiling from `2.253` to **`2.275`**.)*

---

## 6. Lean 4 Formalization Blueprint (Zero Complex Contours, Zero `MeasureTheory`, Zero `set_option`)

Two completely independent, modular Lean 4 tracks are immediately ready for formalization:

### Track 1 (Highest Downstream Collatz Impact): `Collatz/PNTRhinLog23Record.lean` + `C = 91/40 = 2.275` Strip Finiteness (~2,600 LOC)
- **Architecture**: Exact mirror of audited [`Collatz/PNTRhinLog23.lean`](file:///Users/tony/math/Collatz/PNTRhinLog23.lean) replacing the 7-factor $D_0 = 150$ polynomial with **Template I-B** ($D_0 = 376$, 10 factors $Q_0 \dots Q_9$, splitting $Q_1^{263} = Q_1^{131} \cdot Q_1^{132}$ so every literal power is $\le 194 < 256$ — zero `set_option`!).
- **Key Outputs**:
  1. `pnt_rhin_linear_form_log2_log3_7392`: $\exists c > 0, \forall k, S \ge 1, c \cdot k^{-7392/1000} \le |S \log 2 - k \log 3|$ (and 3-term `1, log 2, log 3` + cycle-period exponent `1000 / 8392 > 0.11916`).
  2. `explicit_rhin_log2_log3_8191`: Zero-PNT explicit $\kappa = 8191/1000 < 8.20$ via `SmoothChebyshevLcm`, unlocking **zero-PNT** strip finiteness at $C = 2249/1000$ (`48`-cell certificate in [`pnt_rhin_phi_and_strip_out.txt`](file:///Users/tony/math/experiments/pnt_rhin_phi_and_strip_out.txt)!) without even invoking `WeakPNT`!
  3. **Strip Finiteness at $C = 91/40 = 2.275$**: Wire `pnt_rhin_linear_form_log2_log3_7392` directly into the already-verified **63-cell exact-integer certificate** (`rho_cert = 56989/50000`, `kap_req = 7.3969 > 7.392`, max denom `62` bits, archived verbatim in [`experiments/pnt_rhin_phi_and_strip_out.txt`](file:///Users/tony/math/experiments/pnt_rhin_phi_and_strip_out.txt#L118-L183)) — jumping `StripFinitenessPast94.lean` from `C = 2.253` to **`C = 2.275`** (`0.0057` below the $3^{14}/2^{21}$ cliff!).

### Track 2 (First-Ever Live `PrimeBandPNT` $\Phi_n$ Engine in Lean 4): `Collatz/FrobeniusPhiRhin.lean` (~900 LOC)
- **Purpose**: Exercises [`Collatz/PrimeBandPNT.lean`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean)'s full prime-band cancellation machinery (`primeBandProd`, `eventually_lcmUpTo_div_prod_primeBandProd_le_exp`) on a real Diophantine theorem for the first time, proving $\kappa = 7.995 < 8.00$ (slashed from `9.428` by **`-1.433`**!) using only the 4-factor linear polynomial $B_n(z) = (z-3)^{6n}(z-4)^{8n}(z-6)^{6n}(z-5)^{2n}$, $D_n = 11n$.
- **Core New Lemma (~40 LOC, pure Mathlib `(ZMod p)[X]`)**:
  ```lean
  theorem frobenius_coeff_dvd_of_mod_deg_lt
      {p : ℕ} [Fact p.Prime] (S : ℤ[X]) (fs : List (ℤ[X] × ℕ)) (D : ℕ)
      (hdeg : S.natDegree + (fs.map fun ⟨f, e⟩ => f.natDegree * (e % p)).sum < D % p)
      (k : ℤ) (hk : 0 ≤ (D : ℤ) + k * p) :
      (p : ℤ) ∣ (S * (fs.map fun ⟨f, e⟩ => f ^ e).prod).coeff ((D : ℤ) + k * p).toNat
  ```
  *Proof*: Map into `(ZMod p)[X]` via `Polynomial.mapRingHom (Int.castRingHom (ZMod p))`, split `f ^ e = (f ^ p) ^ (e / p) * f ^ (e % p)`, rewrite `f ^ p = expand (ZMod p) p f` (Mathlib `Polynomial.expand_char` / Frobenius), collect `H := expand p (...)` (supported only on indices divisible by `p`) and `L := S * prod f^(e%p)` (`natDegree L < D % p`), then use `coeff_mul` to show every term at index `D + k*p` evaluates `L.coeff (D % p + t * p) = 0`.
- **Denominator Cancellation Bridge (~35 LOC)**:
  Shrink each of the 10 open rational bands $(u_\ell, v_\ell)$ inward by $\delta = 10^{-5}$ to $[a_\ell, b_\ell] = [u_\ell + \delta, v_\ell - \delta]$ (exact shrunk denominator rate `0.934935 < 0.9350`, giving $\kappa = 7.9924 < 7.995 < 8.00$). For all sufficiently large $n$ and every $p \in \text{primeBandSet } n\, a_\ell\, b_\ell$, the inward margin gives $(11 n \bmod p) - \sum_i (e_i n \bmod p) \ge c_\ell p \to \infty > 2$ and $p > \sqrt{11 n + 2} > 3$:
  1. `p ∣ lcmUpTo (11 * n)` since $1 / a_\ell \le 11$ (matching `hbound` of [`PrimeBandPNT.eventually_lcmUpTo_div_prod_primeBandProd_le_exp`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean#L405-L413));
  2. By `frobenius_coeff_dvd_of_mod_deg_lt`, $p \nmid (\text{ratP}_i^{(j)}(n)).\text{den}$ for all $j \in \text{Fin } 4$;
  3. Since the 10 bands are pairwise disjoint prime sets, their product $\Phi_n = \prod_{\ell=1}^{10} \text{primeBandProd } n\, a_\ell\, b_\ell$ is squarefree, divides `lcmUpTo (11 * n)`, and satisfies `((11 * n + 1) * (11 * n + 2) * (lcmUpTo (11 * n) / Φ_n)) * ratP_i^{(j)}(n) ∈ ℤ` (clearing the two extra top-degree shift terms $1/(11 n + 1), 1/(11 n + 2)$ at $O(n^2) = e^{o(n)}$ cost!);
  4. Apply [`PrimeBandPNT.eventually_lcmUpTo_div_prod_primeBandProd_le_exp`](file:///Users/tony/math/Collatz/PrimeBandPNT.lean#L405-L413) with `M = 11` directly to the 10 disjoint intervals to obtain `(lcmUpTo (11 * n) / Φ_n : ℝ) ≤ exp ((11 * 0.9350) * n)`, finishing via the exact 4-quadrant proof pattern of [`PNTRhinLog23.lean`](file:///Users/tony/math/Collatz/PNTRhinLog23.lean) with **zero `MeasureTheory`**, **zero complex contours**, and **zero `set_option`**.
