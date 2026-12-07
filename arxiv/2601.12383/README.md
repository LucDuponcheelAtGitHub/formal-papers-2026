# Lean 4 Formalization of `arXiv:2601.12383v1` (`PD-QN`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder formalizes **the definitions, preliminary geometry, bounded-domain results, and full-sequence convergence under `(i)`–`(iii)`**, together with **formal counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** for several statements in Ahmad Mousavi, Morteza Kimiaei, Saman Babaie-Kafaki, and Vyacheslav Kungurtsev, *"An efficient penalty decomposition algorithm for minimization over sparse symmetric sets"* (`arXiv:2601.12383v1`, 2026-01-18; `PDQN.tex`). Where statements in Sections 2.3 and 4.2–4.4 admit counterexamples under the stated hypotheses (see `## Formalization Notes`), we formalize the corresponding counterexamples alongside sharp bounded-domain versions where they hold.

## Formalization Notes

The notes below record factual statement discrepancies observed when formalizing Ahmad Mousavi,
Morteza Kimiaei, Saman Babaie-Kafaki, and Vyacheslav Kungurtsev, *"An efficient penalty
decomposition algorithm for minimization over sparse symmetric sets"*, `arXiv:2601.12383v1`
(`PDQN.tex`). All counterexamples and amended theorems below are
formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with all standing and local hypotheses explicitly verified, using canonical
variational-analysis and Hilbert-projection carriers.

---

### 1. Normal cones of the cardinality set (`PDQN.tex:626-640`, `arXiv:2601.12383v1`)

- **Compiled claim**: The remark *"Normal cones for the sparsity set"* (`PDQN.tex:626-640`)
  states that for $C_s = \{x \in \mathbb{R}^n : \|x\|_0 \le s\}$ and **every** $\bar x \in C_s$,
  $$N_{C_s}^F(\bar x) = N_{C_s}(\bar x) = K_{C_s}(\bar x) = \{\gamma \in \mathbb{R}^n : \gamma_{I_1(\bar x)} = 0\},$$
  and in the very next sentence states that when $\|\bar x\|_0 < s$, $N_{C_s}^F(\bar x) = \{0\}$.
- **Note**: The equality $N_{C_s}^F(\bar x) = N_{C_s}(\bar x)$ holds when $\|\bar x\|_0 = s$
  or $s \ge n$, but fails whenever $\|\bar x\|_0 < s < n$. At incomplete support $\|\bar x\|_0 < s$,
  moving along any single off-support coordinate stays in $C_s$, forcing
  $N_{C_s}^F(\bar x) = \{0\}$, whereas approaching $\bar x$ along full-support points of $C_s$ gives
  $$N_{C_s}(\bar x) = \bigcup_{\substack{L \subseteq [n],\, |L| = \min(s, n) \\ I_1(\bar x) \subseteq L}} \{\gamma \in \mathbb{R}^n : \gamma_L = 0\},$$
  which strictly contains $\{0\}$ whenever $\|\bar x\|_0 < s < n$ (in contrast to the cited
  references, which restrict the normal-cone equality to full-support points or distinguish the
  Fréchet and limiting cones when $\|\bar x\|_0 < s$).
- **Lean verification** (`Papers/arxiv_2601_12383/PrelimsTheory.lean`):
  - Exact characterizations: `Papers.arxiv_2601_12383.mem_innerFrechetNormalCone_cardinalitySet_iff`,
    `Papers.arxiv_2601_12383.innerFrechetNormalCone_cardinalitySet_eq_zero_of_lt`,
    `Papers.arxiv_2601_12383.mem_innerLimitingNormalCone_cardinalitySet_iff`, and
    `Papers.arxiv_2601_12383.innerLimitingNormalCone_cardinalitySet_eq_frechet_of_eq`.
  - Formal disproofs: `Papers.arxiv_2601_12383.not_innerLimitingNormalCone_cardinalitySet_eq_frechet`
    ($n = 2, s = 1, \bar x = 0$) and
    `Papers.arxiv_2601_12383.innerLimitingNormalCone_cardinalitySet_ne_frechet_of_lt`
    (all $\|\bar x\|_0 < s < n$).

---

### 2. Local minimizers need not be `CC-AM` stationary (`thm:locmin-CCAM`, `PDQN.tex:775-784`, `arXiv:2601.12383v1`)

- **Compiled claim**: Theorem `thm:locmin-CCAM` (`PDQN.tex:775-784`) asserts that if
  $C \subseteq \mathbb{R}^n$ is closed, convex, and symmetric (nonnegative type-1 or type-2), and
  $\hat x \in C \cap C_s$ is a local minimizer of $f$ over $C \cap C_s$, then $\hat x$ is `CC-AM`
  stationary for `(CCOP)` (and `CC-M` stationary under `CCP`).
- **Note**: In `IsCCAMStationary`, the Fréchet normal cone $N_{C_s}^F(x^k)$ vanishes
  whenever $\|x^k\|_0 < s$. When $0 < s < n$, $C$ can contain a ray or ball outside $C_s$ whose
  unique intersection with $C_s$ in a neighborhood of $0$ has $\|x\|_0 < s$ (here $C \cap C_2 = \{0\}$),
  so $0$ is a global minimizer on $C \cap C_2$ yet admits no `CC-AM` sequence.
- **Lean disproof** (`Papers/arxiv_2601_12383/CounterexamplesLocalAndUnbounded.lean`):
  `Papers.arxiv_2601_12383.thm_locmin_CCAM_refuted` constructs $n = 3, s = 2$,
  $$C = \mathrm{conv}\bigl(\{0\} \cup \overline{\mathbb{B}}((1, 1, 1), 1/2)\bigr), \qquad f(x) = -(x_0 + x_1 + x_2),$$
  proves $C$ is closed, convex, nonnegative, type-1 symmetric, has nonempty interior, and satisfies
  `HasConeContinuityProperty C`, proves $0 \in C \cap C_2$ is a local (indeed global) minimizer of
  $f$ over $C \cap C_2$, and proves `¬ IsCCAMStationary C 2 g 0` (under standard Lean axioms).
  Joint satisfiability of the nonnegative type-1 hypotheses for `PD-QN` is also witnessed in
  `Papers.arxiv_2601_12383.nonvacuity_type1_nonneg_joint_satisfiability`.

---

### 3. Inner support-selection freeze and `thm:BCD_convergence`(ii) (`PDQN.tex:960-963, 990-991, 1676-1688`, `arXiv:2601.12383v1`)

- **Compiled claims**: Algorithm 1 line 10 (`PDQN.tex:991`) sets
  $\mathcal{L}_\ell := I_1(y^{(j-1)}_{\ell-1}) \cup S^\pi_{[i, n]}$ with $|\mathcal{L}_\ell| = s$.
  Remark `rem:support-restart` (`PDQN.tex:960-963`) states that even when
  $|I_1(y^{(j-1)}_{\ell-1})| = s$, the algorithm can swap indices in the support. Theorem
  `thm:BCD_convergence`(ii) (`PDQN.tex:1676-1688`) states that every accumulation point $(x^*, y^*)$
  of the inner loop on bounded $C$ is a block-coordinate minimizer of subproblem `(P_{(x,y;\rho)})`
  over all of $C \cap C_s$.
- **Note**: Because $I_1(y_{\ell-1}) \subseteq I_1(y_{\ell-1}) \cup S^\pi_{[i, n]}$, whenever
  $|I_1(y_{\ell-1})| = s$ the cardinality constraint $|\mathcal{L}_\ell| = s$ forces
  $\mathcal{L}_\ell = I_1(y_{\ell-1})$. Hence the support remains frozen at $I_1(y_0)$ throughout the
  inner loop, and an accumulation point $(x^*, y^*)$ can fail to minimize
  $\Phi_{(\rho, z)}(x^*, \cdot)$ over $C \cap C_s$.
- **Lean disproof and sound parts** (`Papers/arxiv_2601_12383/CounterexamplesLocalAndUnbounded.lean`,
  [`BoundednessAndInner.lean`](Papers/arxiv_2601_12383/BoundednessAndInner.lean)):
  - `Papers.arxiv_2601_12383.thm_BCD_convergence_ii_refuted` exhibits $C = [-10, 10]^2$ ($n = 2, s = 1$),
    $f(x) = -5 x_1$, $H = I$, $\rho = 10$, $z = 0$, $y_0 = (1, 0)$ satisfying Assumptions 1–3 and
    `IsPDQNInnerSeq`, where $(x_\ell, y_\ell) \to ((0, 5/11), (0, 0))$ with
    $x^* \in C \cap C_1$ and $\Phi(x^*, x^*) < \Phi(x^*, y^*)$.
  - Theorem `thm:BCD_convergence` parts `(i)` and `(iii)` hold as stated under exact $x$-minimization
    and non-shrinking support (`y_{\ell-1} \in \mathcal{L}_\ell`), and are proved in
    `Papers.arxiv_2601_12383.thm_BCD_convergence_i` and
    `Papers.arxiv_2601_12383.thm_BCD_convergence_iii`.

---

### 4. Unbounded-domain statements (`C = ℝ^n`) (`PDQN.tex:1158-1170, 1282-1299, 1413-1422, 1544-1562, 1652-1658, 1748-1769`, `arXiv:2601.12383v1`)

- **Compiled claims**: Remark `rem:zeta-bounded` (`PDQN.tex:1158-1170`), Lemma `lem:uniform-bound`
  (`PDQN.tex:1282-1299`), Corollary `cor:autbd` (`PDQN.tex:1413-1422`), Lemma
  `lem:bounded_below_quadratic` (`PDQN.tex:1544-1562`), Corollary `cor:BCD_boundedness`
  (`PDQN.tex:1652-1658`), Remark `rem:zeta-bounded-revision` (`PDQN.tex:1604-1617`), and Theorem
  `thm:outer-model-CCAM` (`PDQN.tex:1748-1769`) state that under Assumptions 1–3, the boundedness
  and subsequential convergence results extend to unbounded sets $C = \mathbb{R}^n$ with a fixed
  reference scalar $\zeta \ge 1$.
- **Note**: Step `(i)` of the proof of `lem:uniform-bound` (`PDQN.tex:1315`) relies on the
  bound $\|\tilde y^{(j-1)}\| \le \zeta$, which holds for bounded $C$ of radius $\zeta$ but fails on
  unbounded $C = \mathbb{R}^n$, where $\tilde y^{(j-1)}$ tracks $x^{(j)}$ and can grow without bound.
- **Lean disproofs and bounded-`C` repairs**:
  - Unbounded disproofs on $C = \mathbb{R}^2$ ($s = 1$, $f(x) = -\tfrac{1}{4}\|x\|^2$, $H = I$,
    $x^{(0)} = y^{(0)} = (20, 0)$, satisfying `AssumptionHessian`, `AssumptionGradGrowth`,
    `AssumptionPenalty`, and `IsPDQNExecution`, where $\|x^{(j)}\| \ge (5/4)^j \cdot 20 \to \infty$)
    in `Papers/arxiv_2601_12383/CounterexamplesLocalAndUnbounded.lean`:
    `Papers.arxiv_2601_12383.lem_uniform_bound_unbounded_refuted`,
    `Papers.arxiv_2601_12383.cor_autbd_unbounded_refuted`,
    `Papers.arxiv_2601_12383.lem_bounded_below_quadratic_unbounded_refuted`,
    `Papers.arxiv_2601_12383.cor_BCD_boundedness_unbounded_refuted`, and
    `Papers.arxiv_2601_12383.thm_outer_model_CCAM_unbounded_refuted`.
    (Joint satisfiability of Assumptions 1–3 on unbounded $C = \mathbb{R}^2$ is also verified in
    `Papers.arxiv_2601_12383.assumptions_jointly_inhabited_unbounded`.)
  - Bounded-`C` proofs in [`BoundednessAndInner.lean`](Papers/arxiv_2601_12383/BoundednessAndInner.lean):
    `lem_uniform_bound_boundedC`, `cor_autbd_boundedC`, `lem_bounded_below_quadratic_boundedC`,
    `cor_BCD_boundedness_boundedC`, and `Papers.arxiv_2601_12383.thm_outer_model_CCAM_i_ii_boundedC` (requiring
    `0 < ζ`, which holds for every symmetric convex set with nonempty interior per `PDQN.tex:716`
    and guards the `γ / ζ` division in `barKappa`). (In the proof of
    `lem:uniform-bound` at `PDQN.tex:1337-1346`, replacing $\rho^{(j-1)}$ by $\rho_{\min}$ in the
    numerator and claiming $\kappa_j \le \bar\kappa$ when $\rho^{(j-1)} > \rho_{\min}$ is also
    avoided by bounding $(\rho^{(j-1)} + \gamma/\zeta)/(\lambda_{\min} + \rho^{(j-1)}) \le \bar\kappa$
    directly in `lem_uniform_bound_boundedC_recurrence`.)

---

### 5. Pre-entrance failure of Proposition `prop:uniform-penalty-bound` (`PDQN.tex:1473-1487`, `arXiv:2601.12383v1`)

- **Compiled claim**: Proposition `prop:uniform-penalty-bound` (`PDQN.tex:1473-1487`) claims that for
  all $j \in \mathbb{N}_0$,
  $$\Phi_{(\rho^{(j)}, x^{(j)})}(x^{(j)}, y^{(j)}) \le \Upsilon := \frac{1}{2}\rho_{\max}(c + 1)^2\zeta^2 + \frac{1}{2(\lambda_{\min} + \rho_{\min})} \sup_{k \in \mathbb{N}_0} \varepsilon_k^2.$$
- **Note**: For $x^{(0)}$ outside $\mathbb{B}(0, c\zeta)$, the initialization condition
  `(e.UpsilonCon)` at `PDQN.tex:981` only imposes a lower bound on $\Upsilon^{(0)}$ and does not
  bound $\Phi_{(\rho^{(0)}, x^{(0)})}(x^{(0)}, y^{(0)})$ by $\Upsilon$, and at $j = 0, 1$ (prior to
  entering $\mathbb{B}(0, c\zeta)$) the penalty term $\frac{1}{2}\rho^{(j)}\|x^{(j)} - y^{(j)}\|^2$
  can exceed $\Upsilon$ even on bounded type-2 symmetric $C$.
- **Lean disproof and post-entrance repair**:
  - `Papers.arxiv_2601_12383.prop_uniform_penalty_bound_refuted` (`CounterexamplesLocalAndUnbounded.lean`)
    constructs $C = [-1, 1]^2$, $f = 0$, $H = I$, $x^{(0)} = (100, 0)$, $y^{(0)} = (1, 0)$
    satisfying all standing hypotheses and shows $\Phi_{(\rho^{(j)}, x^{(j)})}(x^{(j)}, y^{(j)}) > \Upsilon$
    at both $j = 0$ and $j = 1$.
  - `Papers.arxiv_2601_12383.prop_uniform_penalty_bound_after_entrance` (`BoundednessAndInner.lean`)
    proves the repaired bounded-$C$ guarantee: there exists $j_0 \in \mathbb{N}$ such that
    $\Phi_{(\rho^{(j)}, x^{(j)})}(x^{(j)}, y^{(j)}) \le \frac{1}{2}\rho_{\max}(c+1)^2\zeta^2$
    for all $j \ge j_0$.

---

### 6. Bounded-domain finite restarts, outer model-gradient limit, and outer stationarity (`PDQN.tex:1026-1036, 1765-1767, 1836-1842, 1918-1960, 2043-2060`, `arXiv:2601.12383v1`)

- **Compiled claims**:
  - `lem:finite-restarts` (`PDQN.tex:1836-1842`), `rem:finite-restarts-intro` (`PDQN.tex:1026-1036`),
    and `rem:finite-restarts-summary` (`PDQN.tex:1918-1935`) assert that the restart safeguard of
    Algorithm 1 triggers only finitely often under Assumptions 1–3.
  - `thm:outer-model-CCAM`(iii) (`PDQN.tex:1765-1767`) asserts that along the convergent
    subsequence $(x^{(j)}, y^{(j)}) \to (x^*, y^*)$, the vanishing residual
    $\nabla_x \Phi_{(\rho^{(j-1)}, x^{(j-1)})}(x^{(j)}, y^{(j)}) \to 0$ implies
    $\nabla_x \Phi_{(\rho^*, x^*)}(x^*, y^*) = 0$.
  - `thm:outer-original-CCM` (`PDQN.tex:1942-1960`) and `cor:algo-convergence` (`PDQN.tex:2043-2060`)
    assert that under Assumptions 1–3, $\|x^{(j)} - y^{(j)}\| \to 0$ and every accumulation point of
    Algorithm 1 satisfies $x^* = y^* \in C \cap C_s$ and is `BF`, `CC-AM`, and `CC-M` stationary.
- **Discrepancies and formal disproofs** (`Papers/arxiv_2601_12383/CounterexamplesOuterConvergence.lean`):
  1. **Counterexample A (`Papers.arxiv_2601_12383.counterexampleA_refutes_finite_restarts_and_outer_convergence`,
     `Papers.arxiv_2601_12383.pdqnExecution_A_universal`)**: On bounded type-2 symmetric $C = [-1, 1]^2$ ($n = 2, s = 1$)
     with $f_A(x) = -10 x_0$, $H = I$, $x^{(0)} = (0, 0)$, $y^{(0)} = (1, 0)$, $\rho^{(0)} = 21$,
     $\rho_{\min} = 20, \rho_{\max} = 40$, $\tau = 1/2$, and summable tolerances
     $\varepsilon_j = \eta_j = 2^{-(j+1)}$, every valid execution of Algorithm 1 satisfies
     $y^{(j)} = (1, 0)$, $x^{(j)} \to (5/4, 0) \notin C$, $\|x^{(j)} - y^{(j)}\| \to 1/4 > 0$,
     and `restartFlag j = true` for every $j \ge 3$. In Case 2 of the proof of `lem:finite-restarts`
     (`PDQN.tex:1886-1904`), fixed $\rho = \rho_{\max}$ does not contract the primal-dual gap to
     zero on bounded domains. This refutes `lem:finite-restarts`, `thm:outer-original-CCM`, and
     `cor:algo-convergence`.
  2. **Counterexample B (`Papers.arxiv_2601_12383.exists_isPDQNExecution_B_zero_restarts`)**: On $C = [-1, 1]^2$
     ($n = 2, s = 1$) with $f_B(x) = \|x\|^2$, $H = I$, $x^{(0)} = y^{(0)} = (1, 0)$,
     $\rho^{(0)} = 201$, $\rho_{\min} = 200, \rho_{\max} = 202$, $\tau = 1/2$,
     $\varepsilon_j = 2^{-(j+3)}$, and $\eta_j = 2^{-(j+1)}$, there exists a valid execution with
     zero restarts (`restartFlag j = false` for all $j \ge 1$) and
     $x^{(j)} = y^{(j)} = ((-1)^j c_j, 0)$ where $c_j \downarrow c_* \in [3/4, 1)$. Because
     $x^{(j)}$ oscillates between $(c_*, 0)$ and $(-c_*, 0)$, along every convergent subsequence
     $(x^{(j_k)}, y^{(j_k)}) \to (x^*, y^*)$, the shifted iterate $x^{(j_k - 1)}$ converges to
     $-x^* \neq x^*$; hence $\nabla_x \Phi_{(\rho^*, x^*)}(x^*, y^*) = g_B(x^*) \neq 0$ (refuting
     `thm:outer-model-CCAM`(iii)), and $x^*$ fails `BF`, `CC-AM`, and `CC-M` stationarity
     (counterexample to `thm:outer-original-CCM` and `cor:algo-convergence` even in the absence of
     restarts). Meanwhile, bounded-domain parts `(i)` and `(ii)` of `thm:outer-model-CCAM`
     (`Papers.arxiv_2601_12383.thm_outer_model_CCAM_i_ii_boundedC`) and the unconditional inner-termination gradient limit
     $\nabla_x \Phi_{(\rho^{(j-1)}, x^{(j-1)})}(x^{(j)}, y^{(j)}) \to 0$ of part `(iii)`
     (`Papers.arxiv_2601_12383.thm_outer_model_CCAM_iii_grad_tendsto_zero`) hold and are formalized in
     [`BoundednessAndInner.lean`](Papers/arxiv_2601_12383/BoundednessAndInner.lean).

---

### 7. Remarks on `PDQN.tex:602`, Proof Steps in `thm:global-KL-bdd` (`PDQN.tex:2088-2207`), and Downstream Coverage

- **Remark at `PDQN.tex:602`**: The statement that over $C = \mathbb{R}^n$ any `BF` point is
  Lu–Zhang stationary holds (`PrelimsTheory.isLuZhangStationary_of_isBasicFeasible_univ`), and
  Lapucci et al. (2020) Example 2.1 for general $C$ is formalized in
  `PrelimsTheory.exists_isBasicFeasible_not_isLuZhangStationary`. Conversely, over $C = \mathbb{R}^n$,
  `BF` and Lu–Zhang agree when $\|x\|_0 = s$ or $s = n$, while `exists_isLuZhangStationary_not_isBasicFeasible_univ`
  notes that Lu–Zhang does not imply `BF` when $\|x\|_0 < s < n$.
- **Proof of `thm:global-KL-bdd` (`PDQN.tex:2127-2207`)**: The statement of Theorem
  `thm:global-KL-bdd` (`PDQN.tex:2088-2125`) itself holds under its explicit hypotheses
  `(i)`–`(iii)` and summability of $\{\varepsilon_j\}$, and is proved directly in
  `Papers.arxiv_2601_12383.thm_global_KL_bdd` (`FullSequenceConvergence.lean`) without relying
  on the refuted `thm:outer-original-CCM` (note that in Step 2 at `PDQN.tex:2169-2177`, the
  inner residual bound applies to $F_{j-1}$ rather than $F_j$, while hypothesis `(e.rrb)` directly
  bounds the full $(x, y)$-gradient $\|\nabla F_j(x^{(j)}, y^{(j)})\|$, forcing $g(x^*) = 0$ and
  hence `BF`, `CC-AM`, `CC-M`, and `CC-S` stationarity at the full-sequence limit).
- **Downstream results not formalized (depend on `lem:finite-restarts` / `thm:outer-model-CCAM`(iii) / `thm:outer-original-CCM`)**: None omitted among valid claims — all downstream theorems `thm:outer-original-CCM` and `cor:algo-convergence` are themselves formally refuted above, while Theorem `thm:global-KL-bdd` (`PDQN.tex:2088-2125`) is proved directly from its explicit hypotheses `(i)`–`(iii)` and `Summable ε` in `Papers.arxiv_2601_12383.thm_global_KL_bdd` without invoking `thm:outer-original-CCM`. Sections 5–6 (`PDQN.tex:2212-3144`) contain numerical experiments and conclusions without mathematical theorems.

## Source & Attribution

- **Title**: *An efficient penalty decomposition algorithm for minimization over sparse symmetric sets*
- **Author(s)**: Ahmad Mousavi, Morteza Kimiaei, Saman Babaie-Kafaki, Vyacheslav Kungurtsev
- **Copyright**: Copyright © 2026 Ahmad Mousavi, Morteza Kimiaei, Saman Babaie-Kafaki, Vyacheslav Kungurtsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12383v1 (`arXiv:2601.12383v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2601_12383`, built over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace.l0Norm`, `Dynamics.IsOuterSemicontinuousOn`, `VariationalAnalysis.{innerFrechetNormalCone, innerLimitingNormalCone, convexNormalCone}`, `Optimization.metricProj`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Defs.lean`](Papers/arxiv_2601_12383/Defs.lean): Sparsity supports, $C_s$, symmetry predicates (`IsType1Symmetric`, `IsNonnegSet`, `IsType2Symmetric`), stationarity predicates (`IsConvexStationary`, `IsBasicFeasible`, `IsLStationary`, `IsLuZhangStationary`, `IsCCAMStationary`, `IsCCMStationary`, `IsCCSStationary`, `HasConeContinuityProperty`), quadratic penalty model `pdqnModel`, Assumptions 1–3 (`AssumptionHessian`, `AssumptionGradGrowth`, `AssumptionPenalty`), and Algorithm 1 (`IsPDQNInnerStep`, `IsPDQNInnerSeq`, `IsPDQNExecution`).
- [`PrelimsTheory.lean`](Papers/arxiv_2601_12383/PrelimsTheory.lean): Convex and sparse projection characterizations (`isConvexStationary_iff_metricProj`, `isBasicFeasible_iff_metricProj`), `L`-stationarity and local optimality implications, Lu–Zhang vs. `BF` relations (including Lapucci Example 2.1 and incomplete-support counterexample), exact Fréchet/limiting normal cones of $C_s$, `lem_CCP_symmetric`, `isCCMStationary_of_isCCSStationary`, and Section 3.1 subproblem (`P_x`), (`P_y`) characterizations.
- [`BoundednessAndInner.lean`](Papers/arxiv_2601_12383/BoundednessAndInner.lean): Joint non-vacuity (`assumptions_jointly_inhabited_bounded`, `assumptions_jointly_inhabited_unbounded`), sharp bounded-domain results (`lem_uniform_bound_boundedC`, `cor_autbd_boundedC`, post-entrance `prop_uniform_penalty_bound_after_entrance`, `lem_bounded_below_quadratic_boundedC`, `cor_BCD_boundedness_boundedC`), inner-loop BCD convergence (`thm_BCD_convergence_i`, `thm_BCD_convergence_iii`), and subsequential outer convergence (`thm_outer_model_CCAM_i_ii_boundedC`, `thm_outer_model_CCAM_iii_grad_tendsto_zero`).
- [`FullSequenceConvergence.lean`](Papers/arxiv_2601_12383/FullSequenceConvergence.lean): Direct proof of `thm:global-KL-bdd` (`thm_global_KL_bdd`) via $\sqrt{\Psi^{(j)}}$ telescoping and direct proof of $g(x^*) = 0$ (`grad_eq_zero_of_pdqn_agreement_and_step_zero`, `stationarity_of_mem_inter_cardinalitySet_of_grad_eq_zero`), plus joint non-vacuity witness `thm_global_KL_bdd_nonvacuity` ($x^{(0)} = (10, 0) \to (1, 0) \neq 0$).
- [`CounterexamplesLocalAndUnbounded.lean`](Papers/arxiv_2601_12383/CounterexamplesLocalAndUnbounded.lean): Formal disproofs of `thm:locmin-CCAM`, unbounded-domain `lem:uniform-bound`/`cor:autbd`/`lem:bounded_below_quadratic`/`cor:BCD_boundedness`/`thm:outer-model-CCAM`, pre-entrance `prop:uniform-penalty-bound`, and `thm:BCD_convergence`(ii), plus non-vacuity checks `nonvacuity_type2_bounded_joint_satisfiability` and `nonvacuity_type1_nonneg_joint_satisfiability`.
- [`CounterexamplesOuterConvergence.lean`](Papers/arxiv_2601_12383/CounterexamplesOuterConvergence.lean): Counterexamples A and B on $C = [-1, 1]^2$ refuting `lem:finite-restarts`, `thm:outer-model-CCAM`(iii), `thm:outer-original-CCM`, and `cor:algo-convergence`.
- `## Formalization Notes`: Detailed formalization notes and repair summary.
