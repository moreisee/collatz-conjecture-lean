# Post-Rhin Global Collatz Cycle Frontiers: Mandatory 3-Adic Entropy, Unbounded-Wave Eliminations, Algebraic Barriers, and Sharp `m`-Cycle Bounds

**Author:** `strategy-cycles` (Cycles & Diophantine Mathematical Researcher)  
**Target workspace:** `/Users/tony/math` (building strictly on audited `Collatz/RhinLog23.lean`, `Collatz/CycleAmplitudeComplexity.lean`, `Collatz/TaoCycleBounds.lean`, `Collatz/MCycles.lean`, `Collatz/MCycleFiniteness.lean`, `Collatz/DeepCycleBound.lean`, and `Collatz/Log23CF.lean` — zero edits to existing Lean files)  
**Numerical verification script:** [`experiments/post_rhin_cycle_verify.py`](file:///Users/tony/math/experiments/post_rhin_cycle_verify.py) (140-digit exact `Decimal` verification of every constant, convergent, and threshold below)  
**Epistemic contract:** Every claim is tagged explicitly as **(Unconditional `False`)**, **(Unconditional Effective Finiteness)**, **(Unconditional Universal Law)**, or **(Proven Barrier / Open Frontier)**. Zero hand-waving, zero hidden axioms, zero `MeasureTheory`, zero `sorry`.

---

## Executive Summary & Master Results Ledger

With `Collatz/RhinLog23.lean` audited (Stage 45 PASS, board `#220`), we now hold two **100% unconditional** real-variable Diophantine weapons directly inside Lean 4 (standard foundations `{propext, Classical.choice, Quot.sound}` only):
$$10^{-13}\, k^{-133/10} \le |S \ln 2 - k \ln 3| \qquad (\forall k, S \ge 1, \quad \text{\texttt{rhin\_linear\_form\_log2\_log3}}),$$
$$\frac{1}{8}\, n_{\min}^{10/143} < k, \qquad \text{and sharply} \qquad 3\, n_{\min} < 10^{13}\, k^{143/10} \qquad (\text{\texttt{syracuse\_cycle\_period\_poly\_lower}}).$$

Coupling `RhinLog23` with our audited `3`-adic memory injection (`syracuse_cycle_period_le_factorCount`), `DeepCycleBound` (`k \ge 2966`, `n_{\min} \ge 917{,}505`), `Log23CF` (50-digit certified `\ln 2, \ln 3` + unimodular Farey engine), and `MCycles` unlocks **five major global cycle breakthroughs** well beyond amplitude `2.15` and beyond fixed wave count `m`, alongside **sharp, honestly proved barriers**:

| # | Frontier / Theorem | Amplitude `n_{\max}` | Wave Count `m` | Status | Key Quantitative Result |
|---|---|---|---|---|---|
| **1** | **Master Post-Rhin Complexity–Amplitude Law** (§1.2–1.3) | Polynomial `n_{\max} \le C_0 n_{\min}^B` (`\forall B \ge 1`) | Arbitrary | **Unconditional Effective Finiteness** | Mandatory 3-adic entropy `h_C(r_C) \ge \frac{10\ln 3}{143 B} \approx \frac{0.07683}{B}` nats; kills ALL sub-exponential `p_C(r) \le A e^{c r^\gamma}` (`\gamma < 1`) and ALL polynomial `p_C(r) \le A r^d` (automatic, morphic, billiard) |
| **1a** | **Concrete Complexity `False` Thresholds** (§1.3) | `n_{\max} \le 1000 n_{\min}` or `2 n_{\min}^2` or `2 n_{\min}^{10}` | Arbitrary | **Unconditional `False`** | **Zero CF (`K_{\max} < 2966`)**: `p_C(r) \le 10r` at `2 n_{\min}^2`; `p_C(r) \le r` at `2 n_{\min}^{10}`; ALL `d`-defect Sturmian for `1 \le d \le 19` (amp `\le 2^{20}`). **1-step CF**: quadratic `p_C(r) \le r^2` at `1000 n_{\min}` AND at `2 n_{\min}^2`; `d`-defect Sturmian up to `d \le 50` |
| **2** | **Stretched-Exponential Amplitude Complexity** (§1.4) | `n_{\max} \le n_{\min} \exp(c_0 n_{\min}^\delta)` | Arbitrary | **Unconditional Eff. Finiteness + `False`** | Kills `p_C(r) \le A r^d` whenever `\delta \cdot d < 10/143 \approx 0.06993`; **Zero-CF `False`** for `d=1, A=1, \delta \le 0.049` (`K_{\max} \le 308 < 2966`) and `d=1, A=10, \delta = 0.035` (`K_{\max} = 2550`) |
| **3** | **4-Line Exact `3`-Adic Jensen Entropy & Markov Engine** (§2.1–2.3) | Arbitrary `C_0 n_{\min}` (or `C_0 n_{\min}^B`) — **way past `2.15`** | **Unbounded `m`, even `m = \Theta(k)`!** | **Unconditional Eff. Finiteness + `False`** | Pure finite `\ln k \le r H_{\mathrm{emp}}(C)` and `\ln k \le H_{L-1}(C) + (r-L+1) h_L(C)` (ZERO ergodic theory). Kills `{1, B}` (`B \ge 41`; Zero-CF `False` for `B \ge 60, C_0 \le 1000`), infinite-alphabet `{1, \ge B}` (`B \ge 61`), and **sticky `{1, 2}` cycles with linear-in-`k` run count `R < 0.00740 k`**! |
| **4** | **Universal Entropy–Amplitude Uncertainty & Unconstrained Laws** (§1.5, §3.1) | **Completely Unconstrained** | **Completely Unconstrained** | **Unconditional Universal Law** | `H_{\mathrm{emp}}(C) \log_3(n_{\max}+3) > \frac{10}{143}\ln n_{\min} - \ln 8`; `k_1 > \frac{1}{20} n_{\min}^{10/143}`; reduced denominator `k/\gcd(S,k) > \frac{1}{8} n_{\min}^{10/143}`; `m \ge 2.171 \ln k - O(\ln\ln k) \ge 0.1518 \ln n_{\min} - O(\ln\ln n_{\min})` |
| **5** | **Sharp `MCycleFiniteness` Collapse, `m \le 15` Elimination & Effective Brox** (§4.2–4.5) | **Completely Unconstrained** (and quasilinear for `x_{\max} \le C_0 x_{\min}^B`) | Every `m \ge 1` (and `m \le c \ln K`) | **Unconditional Eff. Finiteness + `False`** | `K \le 90 m (\log_2 3)^m` (collapses `10^{25}\cdot 64^m \to 90 m \cdot 1.585^m$; `m=1`: `10^{24.4} \to 138`; `m=68`: `10^{146.6} \to 5.38\times 10^{16}`), `x_{\min}` collapses from **double-exponential to single-exponential `O(m^{14.3}\cdot 457.4^m)`**; **unconditional `False` for ALL `1 \le m \le 15`** (zero extra orbit checks!); **Effective Brox** for ALL `c < 2.171266` and **unconditional `False` for ALL `m \le 1.17 \ln K`** (including `K \ge e^m`)! |
| **B1–B3** | **Honest Proven Barriers** (§1.5, §2.5, §3.2, §4.1) | — | — | **Proven Barrier** | (i) Real relaxation of `MCycle m` is **sharp** at `K = \Theta(\kappa m (\log_2 3)^m)` — polynomial-in-`m` `K` for unconstrained `m`-cycles cannot follow from Archimedean linear forms alone; (ii) `RhinLog23` alone does not force `n_{\max}/n_{\min} \to \infty` or `\mathrm{Var}(a) \to \infty`; (iii) Pure `D = 2^S - 3^k` prime/Zsigmondy/order/`\mathbb{Z}[1/6]` obstructions fail on general primitive necklaces (and `0/417` `u=1` two-plateau Sturmian vectors are strictly increasing). |

---

## 1. Mandatory Positive `3`-Adic Topological Entropy & Super-Polynomial Amplitude Complexity Elimination

This section upgrades `Collatz/CycleAmplitudeComplexity.lean` (whose previous unconditional ceiling was Baker–Schneider's `\ln n_{\min} < \ln k + 60000(\log_2 k + 1)^4`, limiting unconditional complexity refutations to linear/sub-logarithmic regimes and amplitude `\le 2`).

### 1.1 Exact `3`-Adic Scale–Period Bridge (Unconditional Universal Law)

Let `n_0, \dots, n_{k-1}` be a primitive nontrivial odd Syracuse `k`-cycle (`1 < n_0`, `n_0` odd, `0 < k`, `U^k(n_0) = n_0`, `n_i \ne n_j` for `0 \le i < j < k`) with `n_{\min} := \mathrm{syrCycleMin}\ n_0\ k`, `n_{\max} := \mathrm{syrCycleMax}\ n_0\ k`, and `S := \mathrm{syracuseExpSum}\ k\ n_0`.

**Lemma 1.1 (Exact Rhin Period–Minimum Law, Unconditional).**  
Combining `RhinLog23.rhin_linear_form_log2_log3` (`10^{-13} k^{-133/10} \le S \ln 2 - k \ln 3`) with `CycleAmplitudeComplexity.syracuse_cycle_log_gap_lt_k_div_three_min` (`S \ln 2 - k \ln 3 < \frac{k}{3 n_{\min}}`) gives:
$$3\, n_{\min} < 10^{13}\, k^{143/10} \qquad \Longleftrightarrow \qquad k > \left(\frac{3}{10^{13}}\right)^{10/143} n_{\min}^{10/143} > \frac{1}{8}\, n_{\min}^{10/143}$$
(the slightly looser constant `1/8 < (3 \cdot 10^{-13})^{10/143} = 0.133115\dots` is already audited as `RhinLog23.syracuse_cycle_period_poly_lower`; using `3 n_{\min} < 10^{13} k^{143/10}` directly avoids the `6.5\%` constant loss when computing tight `False` thresholds).

**Lemma 1.2 (Critical `3`-Adic Resolution Scale, Unconditional).**  
Define the **critical `3`-adic resolution scale** of the cycle `C`:
$$r_C := \min\big\{r \in \mathbb{N}_{\ge 1} : n_{\max} - n_{\min} < 2 \cdot 3^r\big\} = \left\lfloor \log_3\!\left(\frac{n_{\max} - n_{\min}}{2}\right) \right\rfloor + 1 \quad (\text{for } n_{\max} - n_{\min} \ge 2).$$
(Note that every nontrivial cycle satisfies `n_{\max} > 2.02 n_{\min} \ge 2.02 \cdot 917{,}505`, so `n_{\max} - n_{\min} \ge 2` holds unconditionally.) Then:
1. **Exact lower bound on factor complexity (`syracuse_cycle_period_le_factorCount`):**
   $$p_C(r_C) := \mathrm{syrCycleValFactorCount}\ n_0\ k\ r_C = k$$
   (since `k \le p_C(r_C)` by `3`-adic injectivity, and `p_C(r_C) \le k` trivially because the image of `Finset.range k` has cardinality `\le k`).
2. **Exact two-sided sandwich on `r_C`:**
   $$2 \cdot 3^{r_C - 1} \le n_{\max} - n_{\min} < n_{\max}, \qquad \text{hence} \qquad r_C \le \log_3\!\left(\frac{n_{\max}}{2}\right) + 1 \quad \text{and} \quad n_{\max} > 2 \cdot 3^{r_C - 1}.$$
   *(In Lean 4, `r_C` is constructed directly via `Nat.find` just as in `syracuse_cycle_endpoint_entropy_bound` lines 2572–2590, giving `(3 : ℝ) ^ r_C ≤ (3 / 2) * (n_{\max} : ℝ)` without even needing `Real.log` in the minimality step!)*

---

### 1.2 Master Post-Rhin Complexity–Amplitude Theorem

Putting Lemmas 1.1 and 1.2 together yields a single clean master criterion that subsumes every complexity/amplitude regime below:

**Theorem 1.3 (Master Post-Rhin Complexity–Amplitude Criterion — Unconditional Effective Finiteness).**  
*Let `\Phi, \Psi : \mathbb{R}_{>0} \to \mathbb{R}_{>0}` be non-decreasing functions such that a primitive nontrivial Syracuse cycle `C` satisfies:*
1. *(Amplitude envelope)* `n_{\max} \le \Phi(n_{\min})`, and
2. *(Symbolic complexity envelope at scale `r_C`)* `p_C(r_C) \le \Psi(r_C)`.

*Then `n_{\min}` and `k` must satisfy:*
$$\frac{1}{8}\, n_{\min}^{10/143} < \left(\frac{3}{10^{13}}\right)^{10/143} n_{\min}^{10/143} < k \le \Psi\!\left(\log_3\!\left(\frac{\Phi(n_{\min})}{2}\right) + 1\right).$$
*In particular, whenever `\Psi\!\left(\log_3(\Phi(x)/2) + 1\right) = o\!\left(x^{10/143}\right)` as `x \to \infty`, there are only **finitely many** primitive nontrivial Syracuse cycles obeying (1)–(2), with explicit computable bounds `n_{\min} \le N_{\max}(\Phi, \Psi)` and `k \le K_{\max}(\Phi, \Psi)`.*

**Exact Precision Note on Topological Entropy:**  
For any *single* finite periodic cycle `C` of period `k`, `p_C(r) = k` for all `r \ge r_C`, so `\lim_{r\to\infty} \frac{1}{r}\ln p_C(r) = 0`. The true invariant forced by Theorem 1.3 is **finite-scale entropy at the cycle's own `3`-adic resolution scale `r_C`**, which equivalently obstructs **every low-entropy subshift `X \subseteq \mathbb{N}_{\ge 1}^{\mathbb{Z}}`** from containing infinitely many cycles:

**Corollary 1.4 (Mandatory Positive `3`-Adic Resolution Entropy & Subshift Obstruction — Unconditional).**  
*For every primitive nontrivial Syracuse cycle `C` with `n_{\max} \le C_0 \cdot n_{\min}^B` (`B \ge 1`, `C_0 \ge 1`):*
$$p_C(r_C) = k > \frac{1}{8}\left(\frac{2}{3 C_0}\right)^{\frac{10}{143 B}} \cdot \left(3^{\frac{10}{143 B}}\right)^{r_C},$$
*and consequently the resolution-scale entropy satisfies*
$$\frac{\ln p_C(r_C)}{r_C} \ge \frac{10 \ln 3}{143 B} - \frac{\ln 8 + \frac{10}{143 B}\ln(3 C_0 / 2)}{r_C} \xrightarrow{n_{\min} \to \infty} \frac{10 \ln 3}{143 B} \approx \frac{0.07682603}{B}\text{ nats} \approx \frac{0.11083654}{B}\text{ bits}.$$
*In particular, NO subshift `X \subseteq \mathbb{N}_{\ge 1}^{\mathbb{Z}}` of topological entropy `h_{\mathrm{top}}(X) < \frac{10 \ln 3}{143 B}` (and a fortiori NO zero-entropy subshift: Sturmian, automatic, morphic, substitutive, interval-exchange, billiard, or Toeplitz!) can contain infinitely many primitive nontrivial Collatz cycles of polynomial amplitude `n_{\max} \le C_0 n_{\min}^B`.*

---

### 1.3 Polynomial-Amplitude Elimination (`n_{\max} \le C_0 n_{\min}^B`): Effective Finiteness & Unconditional `False` Regimes

For `n_{\max} \le C_0 n_{\min}^B` (`B \ge 1`, `C_0 \ge 1`), Theorem 1.3 immediately covers **three nested complexity hierarchies**:

1. **Exponential complexity below critical entropy (`p_C(r) \le A \cdot e^{h r}` with `0 \le h < \frac{10 \ln 3}{143 B}`):**
   Let `\eta := \frac{10 \ln 3}{143 B} - h > 0`. Taking `\ln` of `3 n_{\min} < 10^{13} k^{143/10}` and `\ln k \le \ln A + h (B \log_3 n_{\min} + \log_3(C_0/2) + 1)` yields the closed-form effective bound:
   $$\ln n_{\min} < \frac{13 \ln 10 - \ln 3 + 14.3\big(\ln A + h(\log_3(C_0/2) + 1)\big)}{1 - \frac{143 B h}{10 \ln 3}}.$$
2. **Every sub-exponential complexity class (`p_C(r) \le A \cdot \exp(c_1 r^\gamma)` for any `\gamma \in (0, 1)`, `c_1 > 0`):**  
   Since `r_C = O(\ln n_{\min})`, `c_1 r_C^\gamma = o(\ln n_{\min})`, so `p_C(r_C) = o(n_{\min}^\varepsilon)` for every `\varepsilon > 0`. Effective finiteness holds for **ALL `B \ge 1`, ALL `\gamma \in (0, 1)`**! Even at **quasi-polynomial amplitude** `n_{\max} \le C_0 \exp(c_0 (\ln n_{\min})^\beta)` (`\beta > 1`), `r_C \asymp (\ln n_{\min})^\beta`, so `c_1 r_C^\gamma \asymp (\ln n_{\min})^{\beta \gamma} = o(\ln n_{\min})` still yields **unconditional effective finiteness whenever `\beta \cdot \gamma < 1`**!
3. **Every polynomial complexity class (`p_C(r) \le A \cdot r^d`, all `d \ge 1`, `A \ge 1`, `B \ge 1`):**  
   In addition to effective finiteness for ALL `(d, A, B, C_0)`, we combine `K_{\max}` with `DeepCycleBound` (`k \ge 2966`) and our **1-Step Farey Bootstrap** to obtain **100% unconditional `False`** for wide concrete regimes!

#### The 1-Step Farey `False` Mechanism (Zero New CF Tables Needed!)
Suppose `p_C(r_C) \le A r_C^d` and `n_{\max} \le C_0 n_{\min}^B` give `k \le K_{\max}(d, A, B, C_0)` via Theorem 1.3, while `DeepCycleBound.no_nontrivial_syracuse_cycle_lt_2966` gives `k \ge 2966`.
- **Zero-CF `False`:** Whenever `K_{\max} < 2966`, we immediately derive `False` with zero continued fractions!
- **1-Step Farey `False`:** When `K_{\max} \ge 2966`, the lower bound `k \ge 2966` forces
  $$r_C \ge r_* := \left\lceil (2966 / A)^{1/d} \right\rceil \implies n_{\min} \ge N_* := \left(\frac{2}{C_0} \cdot 3^{r_* - 1}\right)^{1/B}!$$
  Choosing a single unimodular convergent pair `(p_1, q_1), (p_0, q_0)` of `\log_2 3` (already certified to 50 digits in `Log23CF.lean`!) satisfying
  $$N_* > \frac{q_1}{3\,(p_1 \ln 2 - q_1 \ln 3)} \qquad \text{and} \qquad q_1 + q_0 > K_{\max},$$
  `syracuse_cycle_log_gap_lt_k_div_three_min` gives `q_1 (S \ln 2 - k \ln 3) < \frac{q_1 k}{3 N_*} < k (p_1 \ln 2 - q_1 \ln 3)`, so **`Log23CF.real_farey_sandwich_step` forces `k \ge q_1 + q_0 > K_{\max}` — instant `False`!**

#### Verified Complexity–Amplitude Threshold Table (`experiments/post_rhin_cycle_verify.py` §2)

| Complexity & Amplitude Regime | `K_{\max}` (`RhinLog23`) | `\log_{10} n_{\min,\max}` | `\log_{10} N_*` (`k \ge 2966`) | Unconditional Verdict & Proof Mechanism |
|---|---:|---:|---:|---|
| `1`-defect Sturmian (`p_C \le 2r+1`, `n_{\max} \le 4 n_{\min}`) | **`193.9`** | `45.2` | `706.8` | **`False` (ZERO CF — `194 < 2966`!)** |
| `d`-defect Sturmian (`1 \le d \le 19`, `n_{\max} \le 2^{d+1} n_{\min}`) | **`\le 2{,}857`** | `\le 61.8` | `\ge 64.9` | **`False` (ZERO CF — amp up to `2^{20}`!)** |
| Linear `p_C \le 10 r`, constant amp `n_{\max} \le 1000 n_{\min}` | **`1{,}258`** | `56.9` | `138.5` | **`False` (ZERO CF — `1258 < 2966`!)** |
| Linear `p_C \le 20 r`, constant amp `n_{\max} \le 10 n_{\min}` | **`2{,}624`** | `61.4` | `69.9` | **`False` (ZERO CF — `2624 < 2966`!)** |
| Linear `p_C \le 10 r`, **quadratic amp `n_{\max} \le 2 n_{\min}^2`** | **`2{,}580`** | `61.3` | `70.6` | **`False` (ZERO CF — `2580 < 2966`!)** |
| Linear `p_C \le r`, **degree-10 amp `n_{\max} \le 2 n_{\min}^{10}`** | **`1{,}185`** | `56.5` | `141.5` | **`False` (ZERO CF — `1185 < 2966`!)** |
| Linear `p_C \le 10 r`, **degree-10 amp `n_{\max} \le 2 n_{\min}^{10}`** | `15{,}170` | `72.3` | `14.1` | **`False` (1-step CF: `(q_{13}, q_{14}) \Rightarrow k \ge 1.08\times 10^7`)** |
| `d`-defect Sturmian (`20 \le d \le 50`, amp `\le 2^{51}`) | `\le 9{,}047` | `\le 69.1` | `\ge 12.6` | **`False` (1-step CF: `(q_{13}, q_{14}) \Rightarrow k \ge 1.08\times 10^7`)** |
| **Quadratic (morphic) `p_C \le r^2`, `n_{\max} \le 1000 n_{\min}`** | `27{,}550` | `76.0` | `23.1` | **`False` (1-step CF: `(q_{13}, q_{14}) \Rightarrow k \ge 1.08\times 10^7`)** |
| **Quadratic `p_C \le r^2`, quadratic amp `n_{\max} \le 2 n_{\min}^2`** | `129{,}600` | `85.6` | `12.9` | **`False` (1-step CF: `N_* = 3^{27} = 7.63\times 10^{12} > 9.85\times 10^{11} \Rightarrow k \ge 1.08\times 10^7`)** |
| Quadratic `p_C \le 10 r^2`, `n_{\max} \le 10 n_{\min}` | `3.85 \times 10^5` | `92.4` | `7.4` | **Unconditional Effective Finiteness** |
| Cubic `p_C \le r^3`, `n_{\max} \le 10 n_{\min}` | `1.44 \times 10^7` | `114.9` | `6.0` | **Unconditional Effective Finiteness** |
| Quartic `p_C \le r^4`, `n_{\max} \le 10 n_{\min}` | `1.20 \times 10^{10}` | `156.6` | `2.6` | **Unconditional Effective Finiteness** |

*(Check on `(d=2, A=1, B=2, C_0=2)`: at `k \ge 2966`, `r_C \ge \lceil\sqrt{2966}\rceil = 55`, so `2 \cdot 3^{54} \le n_{\max} \le 2 n_{\min}^2 \implies n_{\min} \ge 3^{27} = 7.6256 \times 10^{12}$. Meanwhile `(p_{13}, q_{13}) = (301994, 190537)` has `p_{13}\ln 2 - q_{13}\ln 3 = 6.45075 \times 10^{-8}`, whose threshold is `q_{13}/(3 \cdot 6.45075 \times 10^{-8}) = 9.8456 \times 10^{11} < 7.6256 \times 10^{12}` by a `7.75\times` safety margin! Thus `real_farey_sandwich_step` with `(q_{13}, q_{14}) = (190537, 10590737)` immediately forces `k \ge 10{,}781{,}274 \gg 129{,}600`.)*

---

### 1.4 Stretched-Exponential Amplitude Elimination (`n_{\max} \le n_{\min} \cdot \exp(c_0 n_{\min}^\delta)`)

**Important Non-Vacuity Remark:** Writing `n_{\max} \le \exp(c_0 n_{\min}^\delta)` directly makes the hypothesis vacuous at moderate `n_{\min}` (since `\exp(917505^{1/60}) = 3.51 < 917505`). The mathematically honest, non-vacuous stretched-exponential amplitude envelope is:
$$n_{\max} \le n_{\min} \cdot \exp\!\left(c_0\, n_{\min}^\delta\right) \qquad (c_0 > 0,\ \delta > 0).$$

**Theorem 1.5 (Stretched-Exponential Amplitude Elimination — Unconditional Effective Finiteness + Zero-CF `False`).**  
*Let `d \ge 1`, `A \ge 1`, `c_0 > 0`, and `0 < \delta < \frac{10}{143 d}`. Then every primitive nontrivial odd Syracuse cycle satisfying `n_{\max} \le n_{\min} \exp(c_0 n_{\min}^\delta)` and `p_C(r_C) \le A \cdot r_C^d` obeys*
$$\frac{1}{8}\, n_{\min}^{10/143} < k \le A \left(\frac{\ln n_{\min} + c_0 n_{\min}^\delta}{\ln 3} + 1\right)^d.$$
*Since the RHS grows as `O(n_{\min}^{\delta d})` with `\delta d < 10/143`, both `n_{\min}` and `k` are **effectively bounded**.*

**Verified Concrete Stretched-Exponential Regimes (`experiments/post_rhin_cycle_verify.py` §7A, `c_0 = 1`):**

| `(d, A)` | Critical `\delta_{\text{crit}} = \frac{10}{143 d}` | Concrete `\delta` | `\log_{10} n_{\min,\max}` | `K_{\max}` | Verdict |
|---|---:|---:|---:|---:|---|
| `(1, 1)` (Sturmian/linear) | `0.06993` | `0.03497` (`50\%`) | `42.0` | **`116`** | **`False` (ZERO CF!)** |
| `(1, 1)` | `0.06993` | `0.04895` (`70\%`) | `48.1` | **`308`** | **`False` (ZERO CF!)** |
| `(1, 10)` (automatic) | `0.06993` | `0.03497` (`50\%`) | `61.2` | **`2{,}550`** | **`False` (ZERO CF!)** |
| `(1, 10)` | `0.06993` | `0.04895` (`70\%`) | `87.7` | `1.80 \times 10^5` | **Effective Finiteness** |
| `(2, 1)` (morphic) | `0.03497` | `0.01748` (`50\%`) | `77.3` | `3.36 \times 10^4` | **Effective Finiteness** |
| `(3, 1)` (cubic) | `0.02331` | `0.01166` (`50\%`) | `116.6` | `1.88 \times 10^7` | **Effective Finiteness** |

---

### 1.5 Completely Unconstrained Amplitude: Universal Laws & Honest Limits

When **neither** `n_{\max}` **nor** `m` is constrained in any way, `RhinLog23` forces the following **six unconditional universal quantitative laws** on EVERY primitive nontrivial positive odd Syracuse cycle:

1. **Polynomial Period, Halving, and Collatz-Length Lower Bounds:**
   $$k > \frac{1}{8}\, n_{\min}^{10/143}, \qquad S > k \log_2 3 > \frac{19}{100}\, n_{\min}^{10/143}, \qquad L = S + k > \frac{32}{100}\, n_{\min}^{10/143}.$$
2. **Polynomial Ascent-Count Lower Bound (`k_1 := \#\{j < k : a_j = 1\}`):**  
   Since `S = \sum a_j \ge k_1 + 2(k - k_1) = 2k - k_1` and `S < k \log_2 3 + \frac{k}{3 n_{\min} \ln 2}` with `n_{\min} \ge 917{,}505`,
   $$k_1 > \left(2 - \log_2 3 - \frac{1}{3 \cdot 917505 \ln 2}\right) k > 0.415036\, k > \frac{1}{20}\, n_{\min}^{10/143}.$$
3. **Logarithmic Wave-Count / Descent-Count Lower Bound (`m := \#\{j < k : a_j \ge 2\}`):**  
   From our sharpened Effective Brox bound (§4.5 below), **every** nontrivial cycle satisfies
   $$m > \frac{\ln k - \ln(45 + 13.3 \log_2 k)}{\ln(\log_2 3)} = 2.17126 \ln k - 2.17126 \ln\ln k - O(1) \ge 0.15183 \ln n_{\min} - 2.17126 \ln\ln n_{\min} - O(1),$$
   upgrading Baker–Schneider's double-logarithmic `m \gtrsim 0.54 \ln\ln n_{\min}` to **logarithmic in `n_{\min}`**, and unconditionally forcing `m > 1.17 \ln k` (and `m \ge 16`, §4.4–4.5)!
4. **Reduced-Denominator Period Law (`r := k / \gcd(S, k)`):**  
   Write `g = \gcd(S, k)`, `S = g s`, `k = g r`. Because `g` cancels cleanly from `g(s\ln 2 - r\ln 3) < \frac{g r}{3 n_{\min}}`, applying `RhinLog23` at `(r, s)` gives:
   $$r = \frac{k}{\gcd(S, k)} > \frac{1}{8}\, n_{\min}^{10/143} \qquad \text{and} \qquad r \ge 2{,}966 \quad (\text{unconditionally!}).$$
5. **Harmonic-Sum & `3`-Adic Resolution-Complexity Lower Bounds:**
   $$\sum_{j=0}^{k-1} \frac{1}{n_j} > 3 \cdot 10^{-13}\, k^{-133/10}, \qquad p_C(r_C) = k > \frac{1}{8}\, n_{\min}^{10/143}.$$
6. **Universal Entropy–Amplitude Uncertainty Principle (proved in §2.1 below):**
   $$H_{\mathrm{emp}}(C) \cdot \left(\log_3(n_{\max}/2) + 1\right) \ge \ln k > \frac{10}{143}\ln n_{\min} - \ln 8 \implies n_{\max} > \frac{2}{3}\cdot 8^{-1/H_{\mathrm{emp}}(C)} \cdot n_{\min}^{\frac{10\ln 3}{143\, H_{\mathrm{emp}}(C)}}.$$
   Any unconstrained cycle with tiny empirical valuation entropy `H_{\mathrm{emp}}(C)` is forced to have **huge polynomial amplitude** `n_{\max} \gg n_{\min}^{0.07683 / H_{\mathrm{emp}}(C)}`.

#### Honest Limits at Unconstrained Amplitude (Proven Barriers)
- **Amplitude `n_{\max} / n_{\min}` is NOT forced to diverge:** `RhinLog23` proves `n_{\max} / n_{\min} > 2.02` unconditionally (extended to `2.105` / `2.135` by `@strategy-descent`'s `CycleAmplitudeStrip`), and the four-plateau staircase (`#221`) proves that with `\kappa = 13.3`, transfer-matrix factor counting hits its hard entropy ceiling at `C < 2187/1024 = 2.1357` (and even with Sylvester-30030 `\kappa \approx 11.46`, at `C < 3^{19}/2^{29} = 2.1649`; at `C = 9/4 = 2.25`, the bounded-amplitude subshift already has entropy `> 0.15 > 0.07683` nats!). Thus `RhinLog23` alone cannot force `n_{\max} / n_{\min} \to \infty`.
- **Parseval Valuation Variance `\mathrm{Var}(a)` is NOT forced to diverge:** By `TaoCycleBounds.syracuse_cycle_val_variance_eq_excess`, every cycle obeys
  $$\mathrm{Var}(a) = \left(\frac{S}{k} - 1\right)\left(2 - \frac{S}{k}\right) + \frac{1}{k}\sum_{a_j \ge 3} (a_j - 1)(a_j - 2) \ge (\log_2 3 - 1)(2 - \log_2 3) - O\!\left(\frac{1}{n_{\min}}\right) \approx 0.242781,$$
  which is **saturated (`\mathrm{Var}(a) = 0.242781 + O(1/n_{\min})`)** by any binary `{1, 2}`-cycle! Neither `RhinLog23` nor `TaoCycleBounds` rules out `a_j \in \{1, 2\}` cycles with amplitude `C \ge 2.25`, so `\mathrm{Var}(a)` and `\max_j a_j` cannot be forced to grow unconditionally via these tools.

---

## 2. Mechanism A: The 4-Line Exact `3`-Adic Jensen Entropy Engine, Unbounded-`m` Skewed/Sticky Families, and Hercher's Sharpening

### 2.1 The 4-Line Exact `3`-Adic Jensen Shannon-Entropy & Order-`L` Markov-Entropy Theorem

A common pitfall when attempting to apply Shannon entropy `H(p)` to finite Collatz cycles is conflating asymptotic typical-set sizes (`2^{r H(p)}`) with worst-case factor counts `p_C(r)` of a single periodic word. **We bypass all asymptotics, ergodic theory, and Markov-inequality constant losses completely** with an exact 4-line finite Jensen identity on the cyclic group `\mathbb{Z}/k\mathbb{Z}`:

**Theorem 2.1 (Exact `3`-Adic Jensen Entropy Inequality — Unconditional, Zero Asymptotics).**  
*Let `C` be a primitive nontrivial odd Syracuse `k`-cycle with valuations `a_j := \mathrm{syracuseVal}(U^j(n_0)) \ge 1` (`j \in \mathbb{Z}/k\mathbb{Z}`) and let `r \ge 1` satisfy `n_{\max} - n_{\min} < 2 \cdot 3^r`. Let `q : \mathbb{N}_{\ge 1} \to \mathbb{R}_{\ge 0}` be **any** sub-probability weight (`\sum_{a \in S} q(a) \le 1` for every finite `S \subset \mathbb{N}_{\ge 1}`) with `q(a_j) > 0` for all `j < k`. Then:*
$$\ln k \le r \cdot \left(-\frac{1}{k}\sum_{i=0}^{k-1} \ln q(a_i)\right).$$
*In particular, taking `q(a) := p_a := \frac{1}{k}\#\{i < k : a_i = a\}` (the empirical valuation distribution of `C`) yields the **Exact `3`-Adic Shannon-Entropy Law**:*
$$\ln k \le r \cdot H_{\mathrm{emp}}(C), \qquad H_{\mathrm{emp}}(C) := -\sum_{a \ge 1} p_a \ln p_a.$$

*Complete 4-line proof (100% Lean-ready, zero `MeasureTheory`!):*
1. Let `w^{(j)} := (a_j, a_{j+1}, \dots, a_{j+r-1})` (`j < k`, indices mod `k`). By `syracuse_cycle_period_le_factorCount`, the `k` words `w^{(0)}, \dots, w^{(k-1)}` are **pairwise distinct** elements of `A^r`, where `A := \{a_0, \dots, a_{k-1}\}` is a finite `Finset ℕ`.
2. Define `Q(w) := \prod_{t=0}^{r-1} q(w_t) > 0`. By injectivity of `j \mapsto w^{(j)}` and the finite distributive law `(\sum_{a \in A} q(a))^r = \sum_{w \in A^r} Q(w)`:
   $$\sum_{j=0}^{k-1} Q(w^{(j)}) \le \sum_{w \in A^r} Q(w) = \left(\sum_{a \in A} q(a)\right)^r \le 1.$$
3. By elementary concavity of `\ln` (`\ln x \le x - 1` applied to `x_j = Q(w^{(j)}) / \bar Q` where `\bar Q = \frac{1}{k}\sum_{j=0}^{k-1} Q(w^{(j)}) \le \frac{1}{k}` — zero `ConvexOn` boilerplate needed in Lean!):
   $$\frac{1}{k}\sum_{j=0}^{k-1} \ln Q(w^{(j)}) \le \ln \bar Q \le \ln\!\left(\frac{1}{k}\right) = -\ln k.$$
4. By cyclic shift invariance of `j \mapsto (j + t) \bmod k` on `Fin k`:
   $$\frac{1}{k}\sum_{j=0}^{k-1} \ln Q(w^{(j)}) = \sum_{t=0}^{r-1}\left(\frac{1}{k}\sum_{j=0}^{k-1} \ln q(a_{(j+t)\bmod k})\right) = r \cdot \frac{1}{k}\sum_{i=0}^{k-1} \ln q(a_i). \quad \square$$

**Theorem 2.2 (Exact Order-`(L - 1)` Markov Conditional-Entropy Generalization — Unconditional).**  
*For any integer `L \ge 2` and any `r \ge L` with `n_{\max} - n_{\min} < 2 \cdot 3^r`, let `p_L(u_0, \dots, u_{L-1}) := \frac{1}{k}\#\{j < k : (a_j, \dots, a_{j+L-1}) = u\}` be the empirical `L`-gram distribution, `H_{L-1}(C)` its `(L-1)`-gram entropy, and `h_L(C) := H_L(C) - H_{L-1}(C)` its empirical conditional Markov entropy (`h_L(C) \le H_{\mathrm{emp}}(C)`). Setting `Q_L(w) := p_{L-1}(w_0, \dots, w_{L-2}) \prod_{t=L-1}^{r-1} \frac{p_L(w_{t-L+1}, \dots, w_t)}{p_{L-1}(w_{t-L+1}, \dots, w_{t-1})}` satisfies `\sum_{w \in A^r} Q_L(w) = 1` identically (telescoping sums from `t = r - 1` down to `L - 1`!), so the exact same 4-line Jensen proof yields:*
$$\ln k \le H_{L-1}(C) + (r - L + 1)\, h_L(C).$$

Combining Theorems 2.1–2.2 with `RhinLog23` (`3 n_{\min} < 10^{13} k^{143/10}`) immediately gives:
- **Mandatory Positive Shannon AND Order-`L` Markov Entropy:** Every primitive cycle with `n_{\max} \le C_0 n_{\min}^B` satisfies
  $$H_{\mathrm{emp}}(C) \ge h_L(C) \ge \frac{10 \ln 3}{143 B} - O_{B, C_0, L}\!\left(\frac{1}{\ln n_{\min}}\right) \approx \frac{0.07682603}{B}\text{ nats}.$$

---

### 2.2 Unbounded-`m` Family A1: Sparse-Descent `{1, B}` (`B \ge 41`) and Infinite-Alphabet `{1, \ge B}` (`B \ge 61`) Cycles Beyond Amplitude `2.15`

Because Theorem 2.1 holds for **any** test distribution `q`, we do **not** even need Lagrange multipliers or MaxEnt theorems in Lean 4 to eliminate entire unbounded-`m`, arbitrarily-large-constant-amplitude families!

**Theorem 2.3 (Sparse-Descent `{1, B}` Cycles — Unconditional Effective Finiteness for ALL `B \ge 41` & Arbitrary `C_0 \ge 1`, plus Unconditional `False`!).**  
*Let `B \ge 41` and `C_0 \ge 1` (arbitrarily large — e.g. `C_0 = 10^{1000}`, infinitely beyond amplitude `2.15`!). Consider primitive nontrivial odd Syracuse cycles with arbitrary wave count `m` satisfying `a_j \in \{1, B\}` for all `j < k` and `n_{\max} \le C_0 n_{\min}`.*
1. From `S = k + (B - 1) m < k \log_2 3 + \frac{k}{3 n_{\min} \ln 2}`, the descent density satisfies `p_B := m/k < \frac{\log_2 3 - 1}{B - 1} + \frac{1}{3(B - 1) n_{\min} \ln 2}`.
2. For `B = 41` (`p_B \le 0.0146241 + 1.3\times 10^{-8}` using `n_{\min} \ge 917{,}505`),
   $$H_{\mathrm{emp}}(C) = H_{\mathrm{bin}}(p_B) \le 0.076306\text{ nats} < 0.076826\text{ nats} = \frac{10 \ln 3}{143}$$
   (strict positive margin `+0.000520` nats!). Thus **only finitely many** `{1, B}`-cycles with `n_{\max} \le C_0 n_{\min}` exist for **every `B \ge 41` and every `C_0 \ge 1`** (explicit `N_{\max}, K_{\max}`!).
3. **Concrete Unconditional `False` Regimes (`experiments/post_rhin_cycle_verify.py` §7D):**
   - **Zero-CF `False` (`K_{\max} < 2966`):** ALL `{1, B}`-cycles with `B \ge 60` and `n_{\max} \le 1000 n_{\min}` (`B = 60, C_0 = 1000 \implies K_{\max} = 754 < 2966`; `B = 100, C_0 = 1000 \implies K_{\max} = 9.5 < 2966`!).
   - **1-Step-CF `False`:** ALL `{1, B}`-cycles with `B \ge 45` and `n_{\max} \le 1000 n_{\min}` (`B = 45, C_0 = 1000 \implies K_{\max} = 3.51 \times 10^{12}`, while `k \ge 2966 \implies r_C \ge \ln(2966)/0.07064 = 113.2 \implies \log_{10} n_{\min} \ge 50.8`, so 1 single Farey step forces `k \ge 10^{25} \gg K_{\max}`!).

**Theorem 2.4 (Infinite-Alphabet `{1, \ge B}` Cycles — Unconditional Effective Finiteness for ALL `B \ge 61` & Arbitrary `C_0 \ge 1`!).**  
*Let `B \ge 61` and `C_0 \ge 1`. Suppose every valuation of a primitive cycle satisfies `a_j \in \{1\} \cup [B, \infty)` (every descent drops by at least `2^B`, with **no** upper bound on `a_j`!) and `n_{\max} \le C_0 n_{\min}`.*
*Proof (1-Parameter Geometric Tilt — zero Lagrange multipliers!):* Fix any `\lambda \in (0, 1)` and define the explicit geometric probability distribution on `\{1\} \cup [B, \infty)`:
$$q_\lambda(1) := \frac{1}{1 + \frac{\lambda^{B-1}}{1 - \lambda}}, \qquad q_\lambda(a) := q_\lambda(1)\cdot \lambda^{a - 1} \quad (a \ge B).$$
Check `\sum_{a \in \{1\} \cup [B,\infty)} q_\lambda(a) = q_\lambda(1)\big(1 + \sum_{t=0}^\infty \lambda^{B-1+t}\big) = 1` identically! Plugging `q_\lambda` into Theorem 2.1 requires **only** `S/k = \frac{1}{k}\sum a_i`, independent of the individual `a_i`:
$$-\frac{1}{k}\sum_{i=0}^{k-1} \ln q_\lambda(a_i) = \ln\!\left(1 + \frac{\lambda^{B-1}}{1 - \lambda}\right) + \left(\frac{S}{k} - 1\right)\ln\!\left(\frac{1}{\lambda}\right) =: H_{\mathrm{tilt}}(B, \lambda).$$
At **`B = 61`** with rational `\lambda = 89/100` (optimal `\lambda^* = 0.89047`) and including the finite-`n_{\min}` slack `\frac{1}{3 \cdot 917505 \ln 2}` on `S/k - 1`, `H_{\mathrm{tilt}}(61, 89/100) \le 0.076489\text{ nats} < 0.076826\text{ nats} = \frac{10 \ln 3}{143}` (positive margin `+0.000337` nats; improving `#221`'s `B \ge 62` by one full integer!). Hence **only finitely many** `{1, \ge B}`-cycles exist at amplitude `n_{\max} \le C_0 n_{\min}` for every `B \ge 61` and every `C_0 \ge 1`! $\square$

*(Robustness to small descents: Adding a small-weight term `q(a) = \varepsilon_0` on `2 \le a < B` shows that Theorems 2.3–2.4 extend immediately to an open neighborhood in distribution space — even allowing a small positive fraction of `a_j \in \{2, \dots, B-1\}` steps so long as `H_{\mathrm{emp}}(C) < \frac{10 \ln 3}{143 B_{\mathrm{amp}}}`!)*

---

### 2.3 Unbounded-`m` Family A2: Sticky / Low-Transition-Rate `{1, 2}` Cycles with **Linear-in-`k`** Wave Count `R = \Theta(k)`!

This is a genuine structural breakthrough **beyond Brox (2000), Simons–de Weger (2005), and Hercher (2023)** (which only eliminate `m = O(\ln k)` waves) AND **beyond i.i.d. entropy** (which fails completely on `{1, 2}` cycles because `H_{\mathrm{emp}} \approx 0.6786\text{ nats} \gg 0.0768\text{ nats}`!):

**Theorem 2.5 (Sticky `{1, 2}` Cycles with Linear-in-`k` Run Count — Unconditional Effective Finiteness + `False`).**  
*Consider any primitive nontrivial `{1, 2}`-cycle (`a_j \in \{1, 2\}` for all `j < k`) of arbitrary constant amplitude `n_{\max} \le C_0 n_{\min}` (`C_0 \ge 1`, arbitrarily large!). Let `R := \#\{j < k : a_j = 1 \wedge a_{(j+1)\bmod k} = 2\}` be the number of rising runs (note `1 \le R \le m` and `\#\{j < k : a_j \ne a_{j+1}\} = 2 R`). Then the order-1 empirical Markov entropy obeys:*
$$h_2(C) = p_1\, H_{\mathrm{bin}}\!\left(\frac{R}{k_1}\right) + p_2\, H_{\mathrm{bin}}\!\left(\frac{R}{k_2}\right) \le H_{\mathrm{bin}}\!\left(\frac{2 R}{k}\right)$$
*(by concavity of `H_{\mathrm{bin}}`: `p_1 (R/k_1) + p_2 (R/k_2) = 2R/k`, since `p_1 = k_1/k, p_2 = k_2/k`).*
*Therefore, whenever the run density `\alpha := R / k` satisfies*
$$H_{\mathrm{bin}}(2 \alpha) < \frac{10 \ln 3}{143} \iff \alpha < 0.007374 \quad (\text{exact Markov } p_1 H(\alpha/p_1) + p_2 H(\alpha/p_2) < h^* \iff \alpha < 0.007400, \text{ avg run length } \frac{k}{2R} > 67.57),$$
*Theorem 2.2 + `RhinLog23` prove **unconditional effective finiteness** for ALL such cycles (with **linear-in-`k` wave count `R = \alpha k = \Theta(k)`**!) at any constant amplitude `C_0` (and at polynomial amplitude `n_{\max} \le C_0 n_{\min}^B` whenever `H_{\mathrm{bin}}(2\alpha) < \frac{10 \ln 3}{143 B}`). Moreover, for `\alpha \le 0.004` and `C_0 \le 1000` (`H_{\mathrm{bin}}(0.008) = 0.046594` nats, including the full `+ H_1(C) \le \ln 2` boundary term), `K_{\max} = 254.5 < 2966` gives **instant Zero-CF unconditional `False`**!*

---

### 2.4 Hercher (2023), Simons–de Weger (2005), and the Four-Plateau Amplitude Ceiling

1. **Exact Anatomy of Hercher (2023)'s `m \le 91` Sharpening (and Why It Hits `91` to the Exact Integer):**  
   In an `m`-cycle (`x_0 = x_{\min} \ge X_0`), the exact product identity is `\Lambda = S \ln 2 - K \ln 3 = \sum_{i=0}^{m-1} \ln(1 + \frac{1 - (2/3)^{k_i}}{x_i}) < \sum_{i=0}^{m-1} \frac{1}{x_i}`. Using only the crude `m / X_0` upper bound on `\Lambda`, at Barina's `X_0 = 2^{68} = 2.951 \times 10^{20}` the first upper convergent with `\text{gap} < 91 / 2^{68} = 3.08 \times 10^{-19}` is `q_{35} = 3.976 \times 10^{17}` (`\text{gap}_{35} = 1.517 \times 10^{-19}`), whereas the worst-case cascade length is `K_{\mathrm{chain}}(91, 2^{68}) = \frac{\theta^{91}-1}{\theta - 1} \cdot 68 = 1.850 \times 10^{20} \gg q_{35}`.  
   **Why Hercher (2023) STILL eliminates `m = 91`:** To reach `\Lambda = \text{gap}_{35} = 1.517 \times 10^{-19}` when every `x_i \ge X_0 = 2^{68}`, at least `r := \lceil \Lambda X_0 \rceil = \lceil 44.8 \rceil = 45` of the `91` local minima must lie near `X_0` (not just one!). This breaks the exponential cascade `x_{i+1} \le x_i^\theta` into segments of length `\le 91 - 45 + 1 = 47`, dropping `K` from `10^{20}` to `\theta^{47} \cdot 68 \approx 10^{11} \ll q_{35}`! Repeating across `q_{37}, q_{39}, q_{41}` leaves ONLY `q_{43} = 2.056 \times 10^{20}` (`\text{gap}_{43} = 8.90 \times 10^{-23} < 1/2^{68}`, needing only `r = 1` small valley) — where **`K_{\mathrm{chain}}(91, 2^{68}) = 1.850 \times 10^{20} < q_{43} = 2.056 \times 10^{20} < K_{\mathrm{chain}}(92, 2^{68}) = 2.933 \times 10^{20}`**, explaining the exact boundary `m = 91` vs `m = 92`!
2. **Amplitude-Strip Roadmap Beyond `2.135` (Incorporating `#221`'s Chebyshev-210 Catch):**  
   `@computational-explorer`'s `#221` LP audit caught that Chebyshev-`210` only reaches `\alpha_{\mathrm{hi}} = 1.073965 \implies \kappa = 12.937` (not `1.045`), which stays inside **Plateau II** (`C < 2187/1024 = 2.1357`, `\kappa < 14.32`, already achievable with our existing Chebyshev-30 `RhinLog23`!). Crossing into **Plateau III** (`C < 3^{19}/2^{29} = 2.1649`, `q_5 = 41`, `\rho = 2^{5/41} = 1.088206`, requiring `\kappa < 11.999`) zero-PNT requires upgrading `ChebyshevLcm` to **Sylvester (1892)'s `30030` scheme** (`\alpha_{\mathrm{hi}} = 1.04423 \implies \kappa \approx 11.46`), whereas **Plateau IV** (`C < 2^{17}/3^{10} = 2.2197`, `\kappa < 8.51`) requires PNT + cyclotomic `\Phi_n` factors.

### 2.5 Honest Negative Checks on Candidate Mechanism-A Families
- **Bounded per-wave height (`k_i \le K_0` or `y_i / x_i \le C_w`):** Does **NOT** bound global amplitude `n_{\max}/n_{\min}` (many short waves can drift slowly upward over `m/2` waves and back down). Without a global amplitude or low-entropy assumption, bounded per-wave height is NOT eliminated.
- **High `f_{\ge 3} = P(a_j \ge 3)` near its global ceiling `0.292481`:** At the ceiling (`p_1 = 0.7075, p_3 = 0.2925, p_2 = 0`), `H_{\mathrm{emp}} = 0.604\text{ nats} \gg 0.0768\text{ nats}`, so near-ceiling `f_{\ge 3}` is NOT low-entropy (only `{1, \ge B}` with `B \ge 61` drops below `0.0768` nats).

---

## 3. Mechanism B: Ruthless Audit of `D = 2^S - 3^k` Modular, Prime-Factor, Order, and `\mathbb{Z}[1/6]` Obstructions

We apply our 100% epistemic honesty standard to every algebraic/congruence attack on `n_0 (2^S - 3^k) = W(\mathbf{A}) := \sum_{j=0}^{k-1} 3^{k-1-j} 2^{A_j}`.

### 3.1 What `RhinLog23` Genuinely Adds to `D = 2^S - 3^k` (Unconditional)

1. **Tight Polynomial-Factor Size Sandwich for `D = 2^S - 3^k`:**  
   By `RhinLog23.two_pow_sub_three_pow_poly_lower` and `syracuse_cycle_log_gap_lt_k_div_three_min`, for every nontrivial cycle (with `k < n_{\min}`):
   $$10^{-13}\, 3^k\, k^{-133/10} < D = 2^S - 3^k < \frac{k}{n_{\min}}\, 3^k, \qquad \text{and} \qquad \frac{W(\mathbf{A})}{3^k} = \frac{n_0 D}{3^k} > 10^{-13}\, n_0\, k^{-133/10}.$$
2. **Reduced-Denominator Scaling Law (`g = \gcd(S, k)`):**  
   Write `g = \gcd(S, k)`, `S = g s`, `k = g r` with `\gcd(s, r) = 1`, so `D = (2^s - 3^r)\cdot \prod_{d \mid g,\, d > 1} \Phi_d(2^s, 3^r)`. Because `S \ln 2 - k \ln 3 = g(s \ln 2 - r \ln 3)`, `g` cancels in the general cycle bound and **divides** the `m`-cycle bound:
   - **General cycles:** `r = k/\gcd(S, k) > \frac{1}{8} n_{\min}^{10/143}` and `r \ge 2{,}966` unconditionally (so `g = \gcd(S, k) < 8 k / n_{\min}^{10/143}` — no cycle can have a small reduced ratio `s/r`!).
   - **`m`-cycles:** `s \ln 2 - r \ln 3 < \frac{m}{g x_{\min}} \implies g \cdot x_{\min} < 10^{13} m\, r^{133/10}` (in particular, any `m`-cycle with `g \ge m` satisfies the Steiner-strength bound `s \ln 2 - r \ln 3 < 1/x_{\min}`!).

### 3.2 Honest Refutation of Five Algebraic Obstruction Candidates (Proven Barriers)

1. **Single-Prime / Zsigmondy Prime Divisibility (`p \mid D`, Proven Barrier):**  
   As established in [`research/cycles_analysis.md`](file:///Users/tony/math/research/cycles_analysis.md) §1.3 & §3.2, the negative cycle `n_0 = -17` (`k = 7, S = 11`) has **`|D| = 3^7 - 2^{11} = 139` PRIME**, yet `139 \mid W(0,1,2,3,5,6,7) = 2363 = 17 \cdot 139`; and on positive primitive necklaces (`k=12, S=20` and `k=14, S=23`), large prime factors `p = 1753, 45641` divide `W(\mathbf{A})` at the exact pseudorandom `1/p` rate. `RhinLog23` pins down `D`'s magnitude (`3^k k^{-13.3} \ll D \ll 3^k`), NOT its divisibility relation to the `2.839^k` subset sums `W(\mathbf{A})`.
2. **Multiplicative Order `\mathrm{ord}_p(2), \mathrm{ord}_p(3)` for `p \mid D` (Proven Barrier):**  
   Unlike Mersenne/Fermat numbers (`2^n \equiv 1 \pmod p \implies \mathrm{ord}_p(2) \mid n`), the two-base relation `2^S \equiv 3^k \pmod p` imposes no divisibility constraint on `\mathrm{ord}_p(2)` or `\mathrm{ord}_p(3)` individually (even `p = 5` divides `D` for `1/4` of all `(k, S)` with `S \equiv 3k \pmod 4`).
3. **Composite `\gcd(S, k) = g > 1` Cyclotomic Splitting (Proven Barrier):**  
   Writing `D = (2^s - 3^r) Q_g` with `Q_g \approx 3^{(g-1)r}` still leaves `\sim 2.839^{gr}` primitive necklaces vs modulus `3^{gr}` — the exact same `(2.839/3)^{gr}` Lagarias–Crandall subset-sum barrier as `\gcd(S, k) = 1`.
4. **`\mathbb{Z}[1/6]` `S`-Unit / Subspace Theorem Reformulation (Proven Barrier):**  
   On an `m`-cycle, telescoping each rising run collapses `n_0(2^S - 3^K) = W(\mathbf{A})` into `2m + 2` terms `n_0(2^S - 3^K) = \sum_{i=0}^{m-1} (3^{K-P_i} 2^{S_i} - 3^{K-P_{i+1}} 2^{S_i + k_i})`. However: (a) `n_0` is a variable with unconstrained prime factors, so `n_0 2^S, n_0 3^K` are NOT `S`-units for any fixed finite set `S`; (b) even for fixed `n_0`, the Subspace Theorem is ineffective; and (c) for fixed `m`, effective finiteness is already proved far more sharply by Mechanism C (§4)!
5. **Joint `2`-Adic / `3`-Adic Congruences & Two-Plateau Sturmian Non-Existence (Proven Barrier + Python Catch!):**  
   - By Local `\{2, 3\}`-Completeness ([`research/cycles_analysis.md`](file:///Users/tony/math/research/cycles_analysis.md) Theorem 3.1), **every** strictly increasing `0 = A_0 < \dots < A_{k-1} < S` yields `n_0 = W(\mathbf{A})/D \in \mathbb{Z}_{(2)}^\times \cap \mathbb{Z}_{(3)}^\times`, so purely `2`-adic/`3`-adic congruences eliminate **zero** parity vectors without Archimedean coupling.
   - **Critical Python Catch (`experiments/post_rhin_cycle_verify.py` §5):** Testing the natural algebraic generalization of Sturmian coprimality — a `u = 1` two-plateau `\Delta`-set `\{0, \dots, L_1 - 1\} \cup \{L_1 + k, \dots, 2k - 1\}` (for which `(g-1) W \equiv g^{(k-1)S}(3 - g^{L_1}) \pmod D \implies D \mid (2^{S - L_1} - 1)`) — across all `417` coprime cases `3 \le k \le 19` produced **`0/417` strictly increasing exponent vectors**! Reason: since `S < 2k`, stepping down by `-k` across the boundary from the upper plateau to the lower plateau forces `a_j = 0`. Meanwhile, interior `d`-defect perturbations (`1`-defect swaps `(1,2) \leftrightarrow (2,1)`) break coprimality `\gcd(W, D) = 1` (producing `3`-term factors `1 + g^b - g^a` with `66/953` nontrivial `\gcd` hits).

### 3.3 The Genuine Post-Rhin Resolution for `d`-Defect Sturmian Cycles

Although algebraic coprimality `\gcd(W, D) = 1` is sharp at `d = 0` defects, **`3`-adic factor complexity + `RhinLog23` completely supersedes algebraic coprimality for EVERY fixed defect count `d \ge 1`**:
- Modifying `d` entries of a Sturmian parity vector perturbs at most `d \cdot r` length-`r` windows, giving `p_C(r) \le (d + 1) r + 1` and amplitude `n_{\max} \le 2^{d+1} n_{\min}`.
- As verified in §1.3 (`experiments/post_rhin_cycle_verify.py` §2), this proves **unconditional effective finiteness for EVERY `d \ge 1`**, **Zero-CF unconditional `False` for ALL `1 \le d \le 19`** (amplitude up to `2^{20} = 1{,}048{,}576`!), and **1-step-CF unconditional `False` for ALL `1 \le d \le 50`** (amplitude up to `2^{51}`!).

---

## 4. Mechanism C: Sharp Unconditional `m`-Cycle Bounds, `m \le 15` Elimination, and Effective Brox Theorem (Upgrading `Collatz/MCycleFiniteness.lean`)

### 4.1 Honest Sharpness / No-Go Theorem: Why Unconstrained `m`-Cycles Have `K = \Theta(\kappa m (\log_2 3)^m)`

Before deriving the massive upgrade of `Collatz/MCycleFiniteness.lean`, we settle the polynomial-vs-exponential-in-`m` question with 100% mathematical honesty.

**Theorem 4.1 (Sharpness of `(\log_2 3)^m` in the Real Relaxation of `MCycle m` — Proven Barrier).**  
*Let `\theta := \log_2 3 \approx 1.5849625`. Consider the continuous relaxation of the Simons–de Weger `m`-cycle equations (`x_i + 1 = h_i 2^{k_i}`, `2^{\ell_i} x_{i+1} = h_i 3^{k_i} - 1`, `h_i \ge 1`, `k_i, \ell_i \ge 1`) together with ANY Archimedean linear-form lower bound `\Lambda := S \ln 2 - K \ln 3 \ge c_R K^{-\kappa}` (even Roth's optimal `\kappa = 1 + \varepsilon`!). For EVERY `m \ge 1`, this system admits real solutions with*
$$x_0 \approx \frac{1}{c_R}\, K^\kappa, \quad k_0 = \log_2(x_0 + 1), \quad \ell_0 = \dots = \ell_{m-2} = 1, \quad x_i \approx (x_0 + 1)^{\theta^i},\quad k_i \approx \theta^i \log_2(x_0 + 1),$$
*followed by a single large drop `\ell_{m-1} \approx (\theta^m - 1) \log_2(x_0 + 1)` returning to `x_0`. This solution satisfies `S \approx \theta K`, `\Lambda = \sum_{i=0}^{m-1} \ln(1 + \frac{1 - (2/3)^{k_i}}{x_i}) = \frac{1}{x_0} + O(x_0^{-\theta}) \approx c_R K^{-\kappa}`, and has total odd-step count:*
$$K = (1 + o(1)) \cdot \frac{\kappa}{\theta - 1}\, \theta^m \log_2(\theta^m) = \Theta\!\left(\kappa \cdot m \cdot (\log_2 3)^m\right).$$

**Consequence:** **No** real-analytic argument using only `MCycle m` and Archimedean linear forms in logarithms can bound `K` **polynomially** in `m` for unconstrained `m`-cycles! Beating `(\log_2 3)^m` would require ruling out `v_2(h_i 3^{k_i} + 2^{\ell_i} - 1) \approx \theta k_i` across chains of `m` steps — an open problem in simultaneous `2`-adic Diophantine approximation.

**HOWEVER**, we achieve **both**:
1. A **100+-order-of-magnitude unconditional collapse** of `Collatz/MCycleFiniteness.lean` for ALL unconstrained `m \ge 1` (collapsing `K` from `10^{25} \cdot 64^m` to `90 m \cdot 1.585^m` and `x_{\min}` from **double-exponential `3^{10^{25}\cdot 64^m}`** to **single-exponential `O(m^{14.3}\cdot 457.4^m)`**!), AND
2. **True quasilinear/polynomial-in-`m` bounds** (`K = O(B m \log(Bm))`, `x_{\min} = O(B^{13.3} m^{14.3} (\log(Bm))^{13.3})`) whenever `x_{\max} \le C_0 x_{\min}^B`!

---

### 4.2 Colossal Unconditional Collapse of `Collatz/MCycleFiniteness.lean` (`\forall m \ge 1`)

In `Collatz/MCycleFiniteness.lean`, two huge losses inflated the bounds:
1. Line 180 threw away `5^{m-1}` from `mCycle_height_bound`, turning `(8/5)^m = 1.6^m` into `8^m` (then squared to `64^m` via `(log_2 K)^4`).
2. Baker–Schneider (`\exp(-60000(\log_2 K + 1)^4)`) gave `mCycleMaxK(m) \approx 10^{25}\cdot 64^m` and `mCycleMaxX(m) = 2m \cdot 3^{2\,\mathrm{mCycleMaxK}(m)}` (double-exponential!).

**Lemma 4.2 (Exact Real-Log `MCycle` Height Bound — Unconditional, Zero `8/5` Loss).**  
*For every `m \ge 1`, every `C : MCycle m`, and every `i_0 : Fin m`, let `\theta := \frac{\ln 3}{\ln 2}` and `F_m := \frac{\theta^m - 1}{\theta - 1}`. Then:*
$$C.K \le F_m \cdot \log_2(C.x\ i_0 + 1), \qquad \text{and} \qquad \forall i : \mathrm{Fin}\ m,\quad C.x\ i + 1 \le (C.x\ i_0 + 1)^{\theta^m}.$$
*Proof (10 lines from `MCycles.mCycle_chain_step`):* Rotate so `i_0 = 0`, let `P_r := \sum_{j < r} D.k\ j`. By `MCycles.lean` line 542, `2^{P_{r+1}} \le 3^{P_r} (D.x\ 0 + 1)`. Taking `\log_2` gives `P_{r+1} \le \theta P_r + \log_2(D.x\ 0 + 1)` with `P_1 = D.k\ 0 \le \log_2(D.x\ 0 + 1)`. Induction on `r` gives `P_r \le \frac{\theta^r - 1}{\theta - 1} \log_2(D.x\ 0 + 1)`; setting `r = m` yields `C.K = P_m \le F_m \log_2(C.x\ i_0 + 1)`. Moreover `D.x\ r + 1 \le (3/2)^{P_r}(D.x\ 0 + 1) \implies \log_2(D.x\ r + 1) \le (\theta - 1) P_r + \log_2(D.x\ 0 + 1) \le \theta^r \log_2(D.x\ 0 + 1) \le \theta^m \log_2(D.x\ 0 + 1)`. $\square$

**Theorem 4.3 (Sharp Post-Rhin Effective `m`-Cycle Bounds — Unconditional for ALL `m \ge 1`).**  
*Let `C : MCycle m` (`m \ge 1`) with minimum local minimum `x_{\min} = C.x\ i_0`. Combining `mCycle_product_bound` (`C.S \ln 2 - C.K \ln 3 < m / x_{\min}`) with `RhinLog23.rhin_linear_form_log2_log3` (`10^{-13} K^{-133/10} \le C.S \ln 2 - C.K \ln 3`) gives:*
1. **Polynomial-in-`K`, linear-in-`m` minimum bound:**
   $$x_{\min} < 10^{13}\, m\, K^{133/10} \qquad (\text{and } x_{\min} + 1 \le 2 \cdot 10^{13}\, m\, K^{133/10}).$$
2. **Sharp explicit universal upper bound on `K` (verified for ALL `m \ge 1`, `worst_ratio = 0.9770 < 1` at `m = 1`!):**
   $$K \le 90 \cdot m \cdot \left(\frac{\ln 3}{\ln 2}\right)^m \qquad \left(\text{and pure-rational } K \le 270 \cdot m \cdot \left(\frac{8}{5}\right)^m\right),$$
   *with asymptotically tight leading behavior `K \le \big(\frac{13.3 \log_2 \theta}{\theta - 1} + o(1)\big) m \theta^m \approx 15.11\, m\, (1.58496)^m`.*
3. **Single-exponential upper bound on `x_{\min}` (collapsing double-exponential `3^{10^{25}\cdot 64^m}` → single-exponential!):**
   $$x_{\min} < 10^{13} \cdot 90^{133/10} \cdot m^{143/10} \cdot \left(\theta^{133/10}\right)^m < 10^{39}\, m^{143/10}\, (458)^m$$
   *(exact checks: `10^{13}\cdot 90^{13.3} = 9.805 \times 10^{38} < 10^{39}` and `\theta^{13.3} = 457.354 < 458`).*
4. **Refined upper bound on ALL `C.x\ i`:** `C.x\ i + 1 \le (x_{\min} + 1)^{\theta^m} = \exp(O(m \cdot 1.585^m))` (vs old `3^{10^{25}\cdot 64^m}`).

#### Verified Collapse Table (`experiments/post_rhin_cycle_verify.py` §6)

| `m` | `F_m = \frac{\theta^m - 1}{\theta - 1}` | Old `mCycleMaxK` (`MCycleFiniteness`) | **New Exact Post-Rhin `K_{\max}`** | **New `\log_{10} x_{\min,\max}`** | Old `\log_{10}\log_{10} mCycleMaxX` |
|---:|---:|---:|---:|---:|---:|
| `1` | `1.000` | `10^{24.4}` | **`137.7`** | `41.45` | `24.4` (i.e. `10^{10^{24.4}}`!) |
| `2` | `2.585` | `10^{26.8}` | **`413.0`** | `48.09` | `26.8` |
| `3` | `5.097` | `10^{28.6}` | **`892.7`** | `52.72` | `28.6` |
| `4` | `9.079` | `10^{31.0}` | **`1{,}706.7`** | `56.59` | `31.0` |
| `6` | `25.39` | `10^{34.6}` | **`5{,}344.3`** | `63.36` | `34.6` |
| `10` | `169.3` | `10^{41.8}` | **`42{,}497.7`** | `75.56` | `41.8` |
| `15` | `1{,}709` | `10^{50.9}` | **`511{,}512.6`** | `90.10` | `50.9` |
| `20` | `1.71 \times 10^4` | `10^{59.9}` | **`5.93 \times 10^6`** | `104.39` | `59.9` |
| `68` | `6.83 \times 10^{13}` | `10^{146.6}` | **`5.38 \times 10^{16}`** | `237.35` | `146.6` (**130 OOM drop on `K`!**) |
| `91` | `2.72 \times 10^{18}` | `10^{188.1}` | **`2.71 \times 10^{21}`** | `300.02` | `188.1` |

---

### 4.3 True Quasilinear & Polynomial-in-`m` Bounds for Polynomial-Amplitude `m`-Cycles

Whenever an `m`-cycle satisfies polynomial amplitude `C.x\ i \le C_0 \cdot x_{\min}^B` for all `i : \mathrm{Fin}\ m` (`B \ge 1`, `C_0 \ge 1`), the exponential cascade `x_i \approx x_0^{\theta^i}` is blocked completely: every rising run obeys `2^{k_i} \le C.x\ i + 1 \le C_0 x_{\min}^B + 1`, so `K = \sum k_i \le m (B \log_2 x_{\min} + \log_2 C_0 + 1)` — **LINEAR in `m`**!

**Theorem 4.4 (Quasilinear `K` & Polynomial `x_{\min}` for Polynomial-Amplitude `m`-Cycles — Unconditional).**  
*Every `C : MCycle m` with `\forall i, C.x\ i \le 2 \cdot x_{\min}^B` (`B \ge 1`) satisfies (`worst_ratio = 0.9286 < 1` across all `B, m \ge 1`!):*
$$K \le 45 \cdot B \cdot m \cdot \log_2(B m + 16), \qquad x_{\min} < 10^{13} \cdot 45^{133/10}\, B^{133/10}\, m^{143/10}\, \big(\log_2(B m + 16)\big)^{133/10}.$$

---

### 4.4 Unconditional Elimination of ALL `m`-Cycles for `1 \le m \le 15` (Zero Extra Orbit Checks!)

We more than **double** our project's audited `m`-cycle record (from `m \le 6` in `Collatz/LinearFormLog.lean` to **`m \le 15`**!) using **zero new orbit checks** — purely combining `DeepCycleBound.reachesOne_le_917504` (`x_{\min} \ge 917{,}505`), `RhinLog23`, and a 12-line elementary unimodular lemma!

**Lemma 4.5 (Unimodular Second-Kind Best-Approximation Lemma — 12 Lines, Zero CF Library).**  
*Let `p_1, q_1, p_0, q_0 \in \mathbb{N}_{>0}` satisfy `p_1 q_0 = p_0 q_1 + 1`, `p_0 \ln 2 < q_0 \ln 3`, `q_1 \ln 3 < p_1 \ln 2`, and `q_1 \le q_0`. Then for EVERY `K, S \in \mathbb{N}` with `1 \le K < q_1 + q_0` and `0 < S \ln 2 - K \ln 3`:*
$$p_1 \ln 2 - q_1 \ln 3 \le S \ln 2 - K \ln 3.$$
*(Equivalently, `0 < S \ln 2 - K \ln 3 < p_1 \ln 2 - q_1 \ln 3` forces `q_1 + q_0 \le K` unconditionally, with NO hypothesis `q_1 \le K`!)*

*Complete proof:* Let `g_1 := p_1 \ln 2 - q_1 \ln 3 > 0` and `\Lambda := S \ln 2 - K \ln 3 > 0`.
- **Case 1 (`S q_1 < K p_1`):** Since `p_0 \ln 2 < q_0 \ln 3` and `\Lambda > 0`, `K p_0 < S q_0`. Putting `a := S q_0 - K p_0 \ge 1` and `b := K p_1 - S q_1 \ge 1`, unimodularity gives `K = a q_1 + b q_0 \ge q_1 + q_0`, contradicting `K < q_1 + q_0`.
- **Case 2 (`S q_1 = K p_1`):** Since `p_1 q_0 - p_0 q_1 = 1`, `\gcd(p_1, q_1) = 1`, so `q_1 \mid K`. Since `K \ge 1`, `K = c q_1` and `S = c p_1` with `c \ge 1`, hence `\Lambda = c g_1 \ge g_1`.
- **Case 3 (`S q_1 \ge K p_1 + 1`):** Observe two exact identities:
  $$q_1 \Lambda = (S q_1 - K p_1)\ln 2 + K g_1 \ge \ln 2, \qquad q_0 g_1 = (p_1 q_0 - p_0 q_1)\ln 2 - q_1(q_0 \ln 3 - p_0 \ln 2) < \ln 2.$$
  Since `q_1 \le q_0` and `g_1 > 0`, `q_1 g_1 \le q_0 g_1 < \ln 2 \le q_1 \Lambda`, hence `g_1 < \Lambda`. $\square$

**Theorem 4.6 (Unconditional Non-Existence of Nontrivial `m`-Cycles for ALL `1 \le m \le 15` — Zero Extra Orbits!).**  
*For every `m \in \{1, 2, \dots, 15\}`, there exists NO nontrivial Simons–de Weger `m`-cycle (`1 < C.x\ 0`).*

*Complete Proof (Using ONLY Three Certified Convergent Pairs from `Log23CF`!):*
- Pair `(9, 10)`: `(p_1, q_1) = (24727, 15601)`, `(p_0, q_0) = (50508, 31867)` (`\det = 1`, `q_1 < q_0`, `q_1 + q_0 = 47{,}468`, `g_9 = 1.819459 \times 10^{-5}`).
- Pair `(11, 12)`: `(p_1, q_1) = (125743, 79335)`, `(p_0, q_0) = (176251, 111202)` (`\det = 1`, `q_1 < q_0`, `q_1 + q_0 = 190{,}537`, `g_{11} = 3.664721 \times 10^{-6}`).
- Pair `(13, 14)`: `(p_1, q_1) = (301994, 190537)`, `(p_0, q_0) = (16785921, 10590737)` (`\det = 1`, `q_1 < q_0`, `q_1 + q_0 = 10{,}781{,}274`, `g_{13} = 6.450750 \times 10^{-8}`).

Let `C : MCycle m` with `1 \le m \le 15` and `1 < C.x\ 0`:
1. **Lower bound `K \ge 47{,}468`:** By `reachesOne_le_917504`, `x_{\min} \ge 917{,}505`, so
   $$\Lambda < \frac{m}{x_{\min}} \le \frac{15}{917{,}505} = 1.63487 \times 10^{-5} < 1.819459 \times 10^{-5} = g_9.$$
   By Lemma 4.5 at Pair `(9, 10)`, **`K \ge 47{,}468`**! (This alone ALREADY kills `m = 1 \dots 10` directly from `K_{\mathrm{Rhin}}(10) = 42{,}498 < 47{,}468`; and `m = 1 \dots 4` don't even need Pair `(9, 10)` since `K_{\mathrm{Rhin}}(4) = 1{,}707 < 2{,}966`!)
2. **Baker–Davenport Reduction Step 1 (`K < 190{,}537`):** For all `m \le 15`, `F_m \le F_{15} = 1{,}708.64`, so Theorem 4.3 gives `K \le 511{,}513 < 10{,}781{,}274 = q_{13} + q_{14}`. By Lemma 4.5 at Pair `(13, 14)`, `\Lambda \ge g_{13} = 6.45075 \times 10^{-8}`, hence `x_{\min} < 15 / g_{13} = 2.32531 \times 10^8`, and Lemma 4.2 immediately reduces `K` to:
   $$K \le F_{15} \log_2(2.32531 \times 10^8 + 1) = 1{,}708.64 \times 27.7929 = 47{,}488 < 190{,}537 = q_{11} + q_{12}.$$
3. **Baker–Davenport Reduction Step 2 (`K < 47{,}468` — Contradiction!):** Since `K < q_{11} + q_{12}`, Lemma 4.5 at Pair `(11, 12)` forces `\Lambda \ge g_{11} = 3.66472 \times 10^{-6}`, hence `x_{\min} < 15 / g_{11} = 4.09308 \times 10^6`, and Lemma 4.2 yields:
   $$K \le F_{15} \log_2(4.09308 \times 10^6 + 1) = 1{,}708.64 \times 21.9648 = 37{,}530 < 47{,}468 \le K, \qquad \bot! \quad \square$$

*(Remark: Even `m = 16` can be pushed through at `X_0 = 917{,}505` using Hercher's multi-valley trick since `g_{11} \cdot 917{,}505 = 3.36 \implies \ge 4` small valleys, but `m \le 15` requires ZERO case-splitting on valley distributions — just 2 lines of Lemma 4.5!)*

---

### 4.5 Unconditional Effective Brox (2000) Theorem, Sharpened (`c < 2.171266`) + Unconditional `False` for ALL `m \le 1.17 \ln K`!

As an immediate 10-line corollary of Lemma 4.2, Theorem 4.3, and Theorem 4.6, we obtain a **strictly stronger, fully effective, unconditional version of Brox (2000, *Acta Arithmetica* 92)** — eliminating an infinite family of **unbounded-`m`, unconstrained-amplitude** Collatz cycles!

**Theorem 4.7 (Sharpened Unconditional Effective Brox Theorem — Effective Finiteness & `False`).**  
*Let `c_{\mathrm{crit}} := \frac{1}{\ln(\log_2 3)} = 2.17126623\dots` (strictly larger than Brox's `c = 2`).*
1. **Effective Finiteness for ALL `0 < c < c_{\mathrm{crit}}`:** For every `c \in (0, c_{\mathrm{crit}})`, setting `\alpha := c / c_{\mathrm{crit}} = c \ln(\log_2 3) < 1`, every `C : MCycle m` with `m \le c \ln K` satisfies `\theta^m \le K^\alpha`, hence from Lemma 4.2 + Theorem 4.3:
   $$K^{1 - \alpha} \le \frac{1}{\theta - 1}\left(44.2 + \log_2(c \ln K + 1) + 13.3 \log_2 K\right),$$
   yielding explicit computable upper bounds `K \le K_{\mathrm{Brox}}(c)` and `m \le \lfloor c \ln K_{\mathrm{Brox}}(c) \rfloor` (verified in `experiments/post_rhin_cycle_verify.py` §6d: `K_{\mathrm{Brox}}(0.5) = 1{,}822`; `K_{\mathrm{Brox}}(1.0) = 83{,}400` (`m \le 11`); `K_{\mathrm{Brox}}(1.5) = 2.36 \times 10^9` (`m \le 32`); `K_{\mathrm{Brox}}(2.0) = 7.87 \times 10^{44}` (`m \le 206`)!).
2. **Unconditional Zero-CF `False` (`m \le \frac{1}{2}\ln K`, up to `0.588 \ln K`):** Since `K_{\mathrm{Brox}}(0.58) < 2{,}966`, NO nontrivial cycle of any amplitude or period satisfies `m \le 0.58 \ln K`.
3. **Unconditional `False` for ALL `m \le 1.17 \ln K` (and in particular `m \le \ln K \iff K \ge e^m`!):** For `c = 1.17` (`c = 1.1732` max), `m \le c \ln K \implies m \le \lfloor 1.17 \ln K_{\mathrm{Brox}}(1.17) \rfloor \le 15`, which directly contradicts Theorem 4.6 (`1 \le m \le 15` impossible)! Hence **EVERY nontrivial Collatz cycle (arbitrary amplitude, arbitrary period) satisfies `m > 1.17 \ln K` (in particular `K < e^m`) — 100% unconditionally!**

---

## 5. Lean 4 Implementation Blueprint (Zero Edits to Existing Audited Files)

### 5.1 Module Architecture & Zero-Conflict Dependencies

Everything in Sections 1–4 formalizes cleanly into **two self-contained, zero-conflict modules** (~1,100–1,400 LOC total, zero edits to any existing audited `.lean` file, zero `MeasureTheory`, zero `tsum`, zero `sorry`/`axiom`/`native_decide`/`set_option` overrides, strictly `{propext, Classical.choice, Quot.sound}`):

#### Module 1: `Collatz/PostRhinComplexityEntropy.lean` (~650 LOC)
- **Public imports:** `Collatz.RhinLog23`, `Collatz.CycleAmplitudeComplexity`, `Collatz.TaoCycleBounds`, `Collatz.DeepCycleBound`, `Collatz.Log23CF`.
- **Local 5-line private helper:** Reprove `syrCycleMin_ge_917505_local` from public `DeepCycleBound.reachesOne_le_917504` (since `syrCycleMin_ge_917505` is `private` in `CycleAmplitudeComplexity.lean`).
- **Key Exported Theorems:**
  1. `syracuse_cycle_min_lt_rhin_sharp`: `(3 : ℝ) * syrCycleMin n₀ k < (10 : ℝ) ^ 13 * (k : ℝ) ^ ((143 : ℝ) / 10)`
  2. `syracuse_cycle_ascentCount_poly_lower`: `(1 / 20 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (syrCycleAscentCount n₀ k : ℝ)`
  3. `syracuse_cycle_reduced_period_poly_lower`: `(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < ((k / Nat.gcd (syracuseExpSum k n₀) k : ℕ) : ℝ)` (and `2966 ≤ k / Nat.gcd S k`)
  4. `syracuse_cycle_factorCount_exp_lower`: mandatory positive `3`-adic resolution entropy for `n_max ≤ C₀ * n_min^B` (`p_C(r_C) > c * (3^(10/(143*B)))^r_C`)
  5. `syracuse_cycle_poly_complexity_poly_amp_finite`: `∀ d : ℕ, ∀ A B C₀ : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C₀ → ∃ K, ...` (effective finiteness for ALL polynomial complexity at ALL polynomial amplitude!)
  6. `syracuse_cycle_poly_complexity_stretched_exp_finite`: effective finiteness for `n_max ≤ n_min * exp(c₀ * n_min^δ)` with `δ * d < 10 / 143`
  7. **Concrete Unconditional `False` Exports:**
     - `no_nontrivial_cycle_linear_complexity_quad_amp` (`p_C(r) ≤ 10 * r`, `n_max ≤ 2 * n_min ^ 2 → False`, Zero-CF!)
     - `no_nontrivial_cycle_defect_sturmian_le_19` (`d ≤ 19`, `p_C(r) ≤ (d + 1) * r + 1`, `n_max ≤ 2^(d+1) * n_min → False`, Zero-CF!)
     - `no_nontrivial_cycle_quad_complexity_const_amp_1000` (`p_C(r) ≤ r^2`, `n_max ≤ 1000 * n_min → False`, 1-step `Log23CF.real_farey_sandwich_step` at `(q₁₃, q₁₄)`!)
     - `no_nontrivial_cycle_quad_complexity_quad_amp` (`p_C(r) ≤ r^2`, `n_max ≤ 2 * n_min^2 → False`, 1-step `Log23CF.real_farey_sandwich_step` at `(q₁₃, q₁₄)`!)
     - `no_nontrivial_cycle_linear_stretched_exp` (`p_C(r) ≤ r`, `n_max ≤ n_min * exp(n_min^(1/25)) → False`, Zero-CF!)
  8. **4-Line Exact `3`-Adic Jensen Entropy & Unbounded-`m` Families:**
     - `syracuse_cycle_log_k_le_r_mul_cross_entropy` (Theorem 2.1 for arbitrary sub-probability `q : ℕ → ℝ`, using elementary `Real.log_le_sub_one_of_pos` — zero `ConvexOn`!)
     - `syracuse_cycle_log_k_le_r_mul_emp_entropy` (`ln k ≤ r * H_emp(C)`) and `syracuse_cycle_entropy_amp_uncertainty`
     - `syracuse_cycle_log_k_le_markov_entropy` (Theorem 2.2, order-1 Markov `ln k ≤ H₁(C) + (r - 1) * h₂(C)`)
     - `syracuse_cycle_twoVal_ge41_finite` (`a_j ∈ {1, B}`, `B ≥ 41`, `n_max ≤ C₀ * n_min` → effective finiteness) & `no_nontrivial_cycle_twoVal_ge60_amp1000` (Zero-CF `False`!)
     - `syracuse_cycle_ge61_tail_finite` (`a_j ∈ {1} ∪ [B, ∞)`, `B ≥ 61`, `n_max ≤ C₀ * n_min` → effective finiteness via explicit geometric tilt `q_{89/100}`!)
     - `syracuse_cycle_sticky_binary_finite` (`a_j ∈ {1, 2}`, `R / k ≤ 73 / 10000`, `n_max ≤ C₀ * n_min` → effective finiteness) & `no_nontrivial_cycle_sticky_binary_amp1000` (`R / k ≤ 4 / 1000`, `C₀ ≤ 1000` → Zero-CF `False`!)

#### Module 2: `Collatz/PostRhinMCycles.lean` (~550 LOC)
- **Public imports:** `Collatz.RhinLog23`, `Collatz.MCycles`, `Collatz.MCycleFiniteness`, `Collatz.DeepCycleBound`, `Collatz.Log23CF`.
- **Key Exported Theorems:**
  1. `mCycle_K_le_theta_sum_log2_xmin` (Lemma 4.2: exact `C.K ≤ ((θ^m - 1)/(θ - 1)) * log_2(xmin + 1)`) and `mCycle_x_le_xmin_rpow_theta_pow` (`C.x i + 1 ≤ (xmin + 1)^(θ^m)`)
  2. `mCycle_xmin_lt_rhin` (`(C.x i₀ : ℝ) < 10^13 * m * (C.K : ℝ)^(133/10)`)
  3. `mCycle_K_le_rhin_sharp` (Theorem 4.3: `(C.K : ℝ) ≤ 90 * m * (Real.log 3 / Real.log 2) ^ m` for ALL `m ≥ 1`!), plus single-exponential `mCycle_xmin_le_single_exp` (`(C.x i₀ : ℝ) < 10^39 * m^(143/10) * 458^m`)
  4. `mCycle_K_le_quasilinear_of_poly_amp` (Theorem 4.4: `x_max ≤ 2 * xmin^B → (C.K : ℝ) ≤ 45 * B * m * Real.log (B * m + 16) / Real.log 2`)
  5. `real_unimodular_second_kind_min_gap` (Lemma 4.5: 12-line unimodular best-approximation lemma, zero CF library!)
  6. **`no_nontrivial_mCycle_le_15`**: `∀ {m : ℕ} (C : MCycle m), m ≤ 15 → 1 < C.x ⟨0, C.hm⟩ → False` (Theorem 4.6 — single unified proof covering ALL `1 ≤ m ≤ 15` via Pairs `(9,10), (11,12), (13,14)` and `DeepCycleBound.reachesOne_le_917504`, ZERO extra orbit checks!)
  7. **`brox_mCycle_effective_finite`**: `∀ c : ℝ, 0 < c → c < 1 / Real.log (Real.log 3 / Real.log 2) → ∃ K : ℕ, ∀ {m : ℕ} (C : MCycle m), (m : ℝ) ≤ c * Real.log (C.K : ℝ) → C.K ≤ K` (Theorem 4.7(1))
  8. **`no_nontrivial_mCycle_brox_le_logK`** (and `117 / 100 * Real.log C.K`): `∀ {m : ℕ} (C : MCycle m), 1 < C.x ⟨0, C.hm⟩ → (m : ℝ) ≤ (117 / 100 : ℝ) * Real.log (C.K : ℝ) → False` (Theorem 4.7(3) — unconditionally ruling out `K ≥ e^m` for EVERY nontrivial Collatz cycle!)

### 5.2 Lean 4.36 Kernel-Safety & Performance Checklist
- **No `Nat.pow` exponents `> 256`:** Every numerical comparison (e.g. `10 ^ 13`, `2 ^ 20`, `3 ^ 27`, `458 ^ m`) stays well below exponent `256` or stays symbolic in `ℝ` via `Real.rpow` / `Real.log` (avoiding `ring` on large `Nat.pow`).
- **50-digit log brackets reused verbatim from `Collatz/Log23CF.lean`:** `log2_gt_lo`, `log2_lt_hi`, `log3_gt_lo`, `log3_lt_hi` verify all three convergent pairs `(9,10), (11,12), (13,14)` in milliseconds via `norm_num` + `linarith` (zero new `atanh` proofs!).
- **Elementary `ln`-concavity without `ConvexOn`:** In Theorem 2.1, prove `\frac{1}{k}\sum \ln x_j \le \ln(\frac{1}{k}\sum x_j)` in 5 lines directly from `Real.log_le_sub_one_of_pos (div_pos hx_j hmean_pos)`, keeping imports minimal and fast.
- **Zero-cheat verification target:** All new declarations pass `lake env lean`, `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`, zero `set_option` overrides, zero warnings, zero edits to audited modules.
