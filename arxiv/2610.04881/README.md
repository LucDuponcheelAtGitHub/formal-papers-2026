# Energy-Performance Tradeoffs in Server Farms with Batch Services and Setup Times

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, quasi-skip-free (QSF) generator matrices,
homogeneous and non-homogeneous rate-matrix equations, Rouché zero-count and fixed-point
convergence proofs, matrix-geometric stationary distributions, and steady-state performance and
energy-tradeoff metrics from **arXiv:2610.04881v1**.

## Formalization Notes

The notes below record five minor typesetting and boundary-case discrepancies identified in the
compiled TeX source of Thu Le-Anh and Tuan Phung-Duc, *"Energy-performance tradeoffs in server
farms with batch services and setup times"* (`arXiv:2610.04881v1`,
`main.tex`), together with the corresponding Lean 4 counterexamples
(all proved under standard Lean axioms) and amended statements.

---

### 1. Off-Diagonal Denominator Subscript for $r_{i, j}$ ($j > i + 1$) (Section 4.1.1, line 325)

- **Source location (`arXiv:2610.04881v1`):** Section 4.1.1, unnumbered display on line 325.
- **Printed formula:** For $j > i + 1$, the recursive formula for the $(i, j)$ entry of the
  homogeneous rate matrix $R$ is printed as
  $$r_{i, j} = \frac{(c - j + 1)\alpha r_{i, j-1} + j\mu A_r}{\lambda + (c - j)\alpha + j\mu - j\mu \sum_{k=0}^b r_{i, i}^{b-k} r_{i+1, i+1}^k},$$
  carrying over $r_{i+1, i+1}^k$ in the denominator from the $j = i + 1$ formula on line 320.
- **Mathematical note:** In the $(i, j)$ entry of $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$ (line 311),
  separating the terms of $(R^{b+1})_{i, j}$ that contain $r_{i, j}$ from the strict-intermediate
  path sum $A_r$ (line 329) yields the coefficient
  $j\mu r_{i, j} \sum_{k=0}^b r_{i, i}^{b-k} r_{j, j}^k$, where $k$ steps occur at $(j, j)$ and
  $b - k$ steps occur at $(i, i)$. Consequently, the denominator for general $j > i$ uses
  $r_{j, j}^k$ rather than $r_{i+1, i+1}^k$. Since the diagonal roots $r_{0, 0}, r_{1, 1}, \ldots,
  r_{c, c}$ are distinct, substituting $r_{i+1, i+1}^k$ when $j > i + 1$ does not satisfy the
  matrix equation $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$ at entry $(i, j)$.
- **Lean counterexample and amended statement (`Papers.arxiv_2610_04881.HomogeneousRate`):**
  - Counterexample on genuine multi-server parameters
    ($c = 2, b = 1, \lambda = 1, \mu = 2, \alpha = 1$, satisfying $\lambda = 1 < c b \mu = 4$):
    `Papers.arxiv_2610_04881.setBatch_line325_literal_denom_counterexample` proves that
    `Papers.arxiv_2610_04881.setBatchLiteralLine325Matrix` has a nonzero $(0, 2)$ residual in
    $Q_1 + R Q_0 + R^2 Q_{-1}$ and does not satisfy
    `Papers.arxiv_2610_04881.IsSetBatchRateMatrix`.
  - Repaired general formula and constructive minimal nonnegative solution:
    `Papers.arxiv_2610_04881.offDiag_apply_of_isSetBatchRateMatrix`,
    `Papers.arxiv_2610_04881.setBatchRateMatrix_offDiag_apply`,
    `Papers.arxiv_2610_04881.isSetBatchRateMatrix_setBatchRateMatrix`, and
    `Papers.arxiv_2610_04881.setBatchRateMatrix_le_of_nonneg`.

---

### 2. Boundary Case $i = c$ in the Unit-Circle Rouché Argument for Lemma 1 (Section 4.1.1, line 290; Appendix A.1, line 1032)

- **Source location (`arXiv:2610.04881v1`):** Section 4.1.1, Lemma 1 (line 290)
  and Appendix A.1 (lines 1025–1035).
- **Printed argument:** Appendix A.1 sets $f(z) = \lambda + i\mu z^{b+1}$ and
  $g(z) = (\lambda + i\mu + (c - i)\alpha) z$ and states that $|f(z)| < |g(z)|$ on the unit circle
  $|z| = 1$ for all $i = 0, 1, \ldots, c$.
- **Mathematical note:** For $0 \le i < c$, $(c - i)\alpha > 0$ ensures the strict inequality
  $|f(z)| \le \lambda + i\mu < \lambda + i\mu + (c - i)\alpha = |g(z)|$ at every point of
  $|z| = 1$, so Rouché's theorem yields a unique complex zero in the open unit disk $|z| < 1$.
  At the boundary index $i = c$, the setup term $(c - c)\alpha$ vanishes, so
  $f(1) = \lambda + c\mu = g(1)$ on the unit circle ($z = 1$ is a root of $f(z) - g(z) = 0$) and
  the existence of a root of Eq. (2) in $(0, 1)$ holds if and only if the paper's standing system
  stability condition $\lambda < c b \mu$ (Section 4.1, line 160) holds: factoring out $1 - r$ at
  $i = c$ gives $\lambda - (\lambda + c\mu) r + c\mu r^{b+1} = (1 - r)(\lambda - c\mu \sum_{k=1}^b r^k)$.
- **Lean formalization (`Papers.arxiv_2610_04881.HomogeneousCharPoly`):**
  - Boundary counterexample and stability necessity:
    `Papers.arxiv_2610_04881.rouche_eq_at_one_of_eq_c` proves $f(1) = g(1)$ and
    $\neg (|f(1)| < |g(1)|)$ at $i = c$, and
    `Papers.arxiv_2610_04881.no_root_setBatchCharPoly_Ioo_of_ge_stability` proves that no root
    exists in $(0, 1)$ at $i = c$ when $\lambda \ge c b \mu$.
  - Complex-analytic Rouché theorem application for $i < c$:
    `Papers.arxiv_2610_04881.rouche_norm_lt_on_unit_circle`,
    `Papers.arxiv_2610_04881.zeroCount_setBatchCharPolyComplex_unitBall_eq_one`,
    `Papers.arxiv_2610_04881.existsUnique_root_setBatchCharPolyComplex_unitBall`, and
    `Papers.arxiv_2610_04881.existsUnique_root_setBatchCharPoly_Ioo_of_lt`.
  - Complete Lemma 1 across all $0 \le i \le c$ under $\lambda < c b \mu$:
    `Papers.arxiv_2610_04881.existsUnique_root_setBatchCharPoly_Ioo`.

---

### 3. Bottom-Row Index Labels in $Q_{-b}^{(i)}$ for $b \le i \le cb - 1$ (Section 4.1, lines 192–198)

- **Source location (`arXiv:2610.04881v1`):** Section 4.1, display of $Q_{-b}^{(i)}$
  ($b \le i \le cb - 1$) on lines 192–198.
- **Printed display:** For $b \le i \le cb - 1$, $Q_{-b}^{(i)}$ has dimension
  $(\lfloor i / b \rfloor + 1) \times \lfloor i / b \rfloor$ (rows $j = 0, 1, \ldots,
  \lfloor i / b \rfloor$ and columns $k = 0, 1, \ldots, \lfloor i / b \rfloor - 1$), and the bottom
  two entries in the last column $k = \lfloor i / b \rfloor - 1$ are printed as
  $\lfloor i / b \rfloor \mu$ and $(\lfloor i / b \rfloor + 1)\mu$.
- **Mathematical note:** At row $j \in \{0, 1, \ldots, \lfloor i / b \rfloor\}$, there are $j$
  busy servers, so the batch service completion rate is $j\mu$, matching the diagonal loss rate
  $q_j^{(i)} = \lambda + j\mu + (\lfloor i / b \rfloor - j)\alpha$ on line 190, the analogous
  $(c + 1) \times c$ matrix display for $cb \le i < cb + b$ on lines 202–208 (whose last two rows
  carry $(c - 1)\mu$ and $c\mu$), and Figure 1 ($b = 2$). Accordingly, the last two rows
  $j = \lfloor i / b \rfloor - 1$ and $j = \lfloor i / b \rfloor$ of $Q_{-b}^{(i)}$ carry rates
  $(\lfloor i / b \rfloor - 1)\mu$ and $\lfloor i / b \rfloor \mu$ in column
  $k = \lfloor i / b \rfloor - 1$.
- **Lean discrepancy check and amended statement (`Papers.arxiv_2610_04881.SetBatchQSF`):**
  - Discrepancy check:
    `Papers.arxiv_2610_04881.setBatchLevelQDown_line197_literal_row_sum_ne_zero` proves that the
    literal $(\lfloor i / b \rfloor + 1)\mu$ bottom entry leaves a residual of $\mu \ne 0$ in the
    generator row sum at $j = \lfloor i / b \rfloor$.
  - Repaired generator block and row-sum conservativity:
    `Papers.arxiv_2610_04881.setBatchLevelQDown` and
    `Papers.arxiv_2610_04881.setBatchLevelGenerator_row_sum_eq_zero`.

---

### 4. Finite-Buffer Level-$K$ Arrival Blocking in $Q_0^{(K)}$ (Section 4.1, lines 254–276)

- **Source location (`arXiv:2610.04881v1`):** Section 4.1, finite-buffer generator display on
  lines 254–264 and boundary balance equations on lines 270–276.
- **Printed display:** Line 261 prints a trailing $Q_1^{(K)}$ entry in the last row of the
  finite-buffer generator $Q$ (which has levels $0, 1, \ldots, K$), and line 264 states that
  $Q_0^{(i)}$ ($i \le K$) are similar to the infinite-buffer blocks.
- **Mathematical note:** At full buffer capacity $i = K$, incoming arrivals are blocked, so there
  is no upward block $Q_1^{(K)}$ in the balance equation $\boldsymbol{\pi}_{K-1} Q_1^{(K-1)} +
  \boldsymbol{\pi}_K Q_0^{(K)} = \mathbf{0}$ (line 274). For the finite-buffer generator to have
  zero row sums and admit a normalized stationary distribution $\sum_{i=0}^K \boldsymbol{\pi}_i
  \mathbf{e} = 1$, the diagonal exit rates in $Q_0^{(K)}$ must omit the arrival rate $\lambda$
  (i.e. $q_j^{(K)} = j\mu + (\min(\lfloor K/b \rfloor, c) - j)\alpha$). Retaining $-\lambda$ in
  $Q_0^{(K)}$ causes the sum of all balance equations to equal $-\lambda \boldsymbol{\pi}_K
  \mathbf{e} = 0$, leaving no solution to the normalized stationary system.
- **Lean discrepancy check and amended statement (`Papers.arxiv_2610_04881.SetBatchQSF`):**
  - Discrepancy check: `Papers.arxiv_2610_04881.finSetBatch_unblocked_Q0_inconsistent` proves
    that retaining $-\lambda$ in $Q_0^{(K)}$ makes the finite-buffer balance + normalization system
    unsatisfiable (demonstrated on $c = 1, b = 1, K = 1, \lambda = 1, \mu = 2, \alpha = 1$).
  - Repaired finite-buffer block, conservativity, and positive witness:
    `Papers.arxiv_2610_04881.setBatchFinLevelQ0`,
    `Papers.arxiv_2610_04881.setBatchFinGenerator_row_sum_eq_zero`,
    `Papers.arxiv_2610_04881.IsFinSetBatchStationary`, and
    `Papers.arxiv_2610_04881.exists_pos_isFinSetBatchStationary_witness`.

---

### 5. Server-Capacity Cap on $m_j^{(i)}$ in `M/M/c/SET--BATCH/Delayoff` (Section 4.2, line 378)

- **Source location (`arXiv:2610.04881v1`):** Section 4.2, definition of $Q_0^{(i)}$ ($i \ge b$)
  on line 378.
- **Printed formula:** Line 378 prints the setup transition rate out of phase $j$ at level $i \ge b$
  as $m_j^{(i)} = \max(\lfloor i / b \rfloor - j, 0)\alpha$ without an explicit upper cap at
  $c - j$.
- **Mathematical note:** As stated in Section 3.2, when $j$ servers are busy or idle, at most
  $c - j$ off servers can simultaneously be in setup mode, so the number of setup servers is
  $\max(\min(\lfloor (i - jb) / b \rfloor, c - j), 0) = \min(\max(\lfloor i / b \rfloor - j, 0), c - j)$.
  For $b \le i \le cb$, $\lfloor i / b \rfloor \le c$ so the uncapped formula coincides with the
  capped formula, while for $i \ge cb$ the homogeneous block $Q_0^{(i)} = Q_0$ in Section 4.2
  uses the capped superdiagonal rate $(c - j)\alpha$.
- **Lean formalization (`Papers.arxiv_2610_04881.VariantQSF`):**
  `Papers.arxiv_2610_04881.delayoffLevelSetupRate` applies the explicit `min(..., c - j)` cap
  for all levels $i \ge 0$, matching Section 3.2 and ensuring uniform agreement with the
  homogeneous block $Q_0$ for $i \ge cb$.

## Source & Attribution

- **Title:** Energy-performance tradeoffs in server farms with batch services and setup times
- **Authors:** Thu Le-Anh, Tuan Phung-Duc
- **Copyright:** Copyright © 2026 Thu Le-Anh, Tuan Phung-Duc (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2610.04881 (`arXiv:2610.04881v1`); published in *Performance Evaluation*, Vol. 168, Article no. 102468, 2025, DOI: `10.1016/j.peva.2025.102468`
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original work is provided on an "as-is" and "as-available" basis without representations or warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_2610_04881/`, `Papers/arxiv_2610_04881.lean`, and the companion documentation `README.md` constitute an AI-generated formalization adapted from `arXiv:2610.04881v1`, translating the mathematical definitions, rate-matrix equations, lemmas, theorems, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, generator matrices, homogeneous and non-homogeneous rate-matrix
recursions, Rouché unit-disk zero counts, lemmas, matrix-geometric stationary balance and
normalization theorems, and steady-state performance formulas across Sections 3–5 and Appendix A
of `arXiv:2610.04881v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorems, and zero conditional
or open-conjecture hypotheses. All paper declarations reside strictly inside
`namespace Papers.arxiv_2610_04881`, building on canonical `Mathlib`, `TauCeti`
(`TauCeti.Analysis.Complex.Conformal.Rouche`), and `PaperLib`
(`PaperLib.Probability.Queueing.HypoexponentialRate`) infrastructure.

Section 6 of the paper presents empirical CPU runtime comparisons and discrete-event simulation
plots; the analytical traffic-intensity ratios defined in Section 6 ($\rho = \lambda / (c b \mu)$,
$\rho_w = \lambda / (c \mu)$, and $\rho = \lambda / (c b_2 \mu)$) are formalized in `Model.lean`.
Minor typesetting and boundary-case discrepancies in the source preprint are documented with
compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 3, Figures 1–3, Sections 6.2–6.3 | `Papers.arxiv_2610_04881.Model` | Stability condition $\lambda < c b \mu$, traffic intensities $\rho$ and $\rho_w$, state spaces and server partitions (busy/active, idle, setup, and off servers) for `M/M/c/SET--BATCH`, finite-buffer `M/M/c/K/SET--BATCH`, `M/M/c/SET--BATCH/Delayoff` (three regimes $j \ge (i+1)b$, $j < ib$, $ib \le j < (i+1)b$), and `M/M/c/SET--BATCH/Dynamic` (setup stabilization above $b_1 + (c - 1)b_2$ and batch size $\min(j, b_2) \in [b_1, b_2]$), plus concrete state-transition benchmarks for Figures 1–3. |
| Section 4.1.1 (Eqs. (1)–(4), Lemmas 1–2), Appendices A.1–A.2 | `Papers.arxiv_2610_04881.HomogeneousCharPoly` | Level-independent generator blocks $Q_1, Q_0, Q_{-b}$ and conservativity, rate-matrix equation Eq. (1), real and complex diagonal characteristic polynomials Eq. (2), Appendix A.1 application of Rouché's theorem via `TauCeti.rouche` giving unique unit-disk root for $i < c$, formalization note at $i = c$ showing $|f(1)| = |g(1)|$ and necessity of $\lambda < cb\mu$, complete Lemma 1 across all $0 \le i \le c$, and Lemma 2 monotone convergence of $x_0 = 0, x_{n+1} = p + q x_n^{b+1}$ to $r_{i, i}$. |
| Section 4.1.1 (lines 279–331) | `Papers.arxiv_2610_04881.HomogeneousRate` | Strict-intermediate path sum $A_r$, off-diagonal recursion, constructive upper-triangular rate matrix $R$ with strictly positive upper-triangular entries solving Eq. (1), entrywise minimality of $R$ among all nonnegative solutions, spectral contraction $\rho(R) < 1$ and geometric series convergence $\sum_{k=0}^\infty R^k = (I - R)^{-1}$, probabilistic flow-balance identity $(\sum_{k=1}^b R^k) Q_{-b}\mathbf{e} = \lambda\mathbf{e}$, and line-325 off-diagonal denominator counterexample. |
| Sections 4.1 & 4.1.2 (Eq. (5)) | `Papers.arxiv_2610_04881.SetBatchQSF` | Level-dependent QSF blocks $Q_1^{(i)}, Q_0^{(i)}, Q_{-b}^{(i)}$, row-sum conservativity, line-197 discrepancy check, repaired finite-buffer `M/M/c/K/SET--BATCH` system with level-$K$ arrival blocking (plus inconsistency proof of unblocked $Q_0^{(K)}$ and explicit positive stationary witness), Eq. (5) upper-trapezoidal forward-substitution solver and uniqueness theorem, full backward construction of non-homogeneous rate matrices $R^{(cb)}, \ldots, R^{(1)}$, level-0 boundary operator identity, and strictly positive normalized global stationary distribution solving $\boldsymbol{\pi} Q = \mathbf{0}$ and $\boldsymbol{\pi}\mathbf{e} = 1$. |
| Sections 4.2 & 4.3 (Eqs. (6)–(7)) | `Papers.arxiv_2610_04881.VariantQSF` | QSF generator blocks, row-sum conservativity, boundary and normalization equations, global matrix-geometric balance, `HasSum` normalization, and positive rational witness for `M/M/c/SET--BATCH/Delayoff`; QSF generator blocks with all-level conservativity, constructive homogeneous rate matrix `dynamicRateMatrix` with strict positivity, entrywise minimality, and spectral contraction $\rho(R) < 1$, plus full Eqs. (6)–(7) global balance, `HasSum` normalization, and positive rational witness for `M/M/c/SET--BATCH/Dynamic`. |
| Sections 5.1 & 5.2 (lines 545–617) | `Papers.arxiv_2610_04881.PerformanceSetBatch` | Steady-state server marginals $\pi_i$, mean busy servers $\mathrm{E}[B]$, mean idle servers $\mathrm{E}[I]$, mean setup servers $\mathrm{E}[S]$, mean switching rate $\mathrm{E}[Sr] = \alpha \mathrm{E}[S]$, mean jobs $\mathrm{E}[N]$, Little's-law mean response time $\mathrm{E}[W]$, Tesla V100 batch energy cost $C_b$, idle cost $C_i = 0.6 C_b$, mean power $\mathit{Cost}$, $\mathrm{ERP}$, capacity bounds $\mathrm{E}[B] + \mathrm{E}[S] \le c$ and $\mathrm{E}[B] + \mathrm{E}[I] + \mathrm{E}[S] \le c$, and immediate-turnoff reductions from `Delayoff` to `SET--BATCH`. |
| Section 5.3 (lines 618–690) | `Papers.arxiv_2610_04881.PerformanceDynamic` | Steady-state $\mathrm{E}[B]$, $\mathrm{E}[S]$, $\mathrm{E}[Sr] = \alpha \mathrm{E}[S]$, capacity bound $\mathrm{E}[B] + \mathrm{E}[S] \le c$, mean queue length $\mathrm{E}[L]$, mean response time $\mathrm{E}[W] = \mathrm{E}[L]/\lambda + 1/\mu$, batch initiation rate $w(i, j)$, initiation-epoch and time-stationary average batch sizes $\mathrm{E}[b] \in [b_1, b_2]$, equal-bound specialization $b_1 = b_2 = b \implies \mathrm{E}[b] = b$, dynamic power and $\mathrm{ERP}$, and non-degenerate multi-server witness. |
