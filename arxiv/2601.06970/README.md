# Formalization of *Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions* (`arXiv:2601.06970`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source
`BLT-2026.tex` (`arXiv:2601.06970v1`, submitted 2026-01-11, updated 2026-01-13; stopping at
`\end{document}` and excluding commented-out draft blocks). Each item is accompanied by a
machine-checked counterexample in `Papers/arxiv_2601_06970/ErrataWitnesses.lean` (under standard
Lean axioms) and an amended theorem in the formalization.

### 1. Parameter Threshold in Example 2.1(i)

- **Compiled source**: `BLT-2026.tex`, Example 2.1(i).
- **Note**: The source states that $g(x) = -x^2 - x$ is prox-convex on $[0, r]$ with
  modulus $\alpha = 1$ for *all* $\beta > 0$. In fact, for $r > 0$ and $\beta < r / (r + 1)$,
  $g$ fails Definition 2.1 (Eq. (2.13)) on $[0, r]$ with $\alpha = 1$; moreover, at
  $r = 1$ and $\beta = 1 / 4$, $g$ fails prox-convexity on $[0, 1]$ for *every* $\alpha > 0$.
  (In contrast, the follow-up remark after Example 2.1 at $r = 1$, $\beta = 1$ does satisfy
  $r / (r + 1) = 1 / 2 \le 1$.)
- **Counterexamples**: `Papers.arxiv_2601_06970.erratum_exam22_part_i_alpha_one` (for any $r > 0$
  and $0 < \beta < r / (r + 1)$) and `Papers.arxiv_2601_06970.erratum_exam22_part_i_any_alpha`
  (at $r = 1$, $\beta = 1 / 4$, testing $z = 0$ and $\bar{x} = 1 / 2$ against $x = 0, 1$).
- **Formalized statement**: `Papers.arxiv_2601_06970.exam22_part_i_repaired` proves the exact
  equivalence `IsProxConvexAtOn 1 β _ (Set.Icc 0 r) (Set.Icc 0 r) ↔ r / (r + 1) ≤ (β : ℝ)` for
  $r \ge 0$ and $\beta > 0$.

### 2. Common Parameter and Modulus in Lemma 2.1 (Separable Sum)

- **Compiled source**: `BLT-2026.tex`, Lemma 2.1.
- **Note**: Lemma 2.1 asserts that if each $g_i$ is prox-convex on a closed set
  $C_i \subseteq \mathbb{R}^{n_i}$, then $g(x) = \sum_{i=1}^N g_i(x^i)$ is prox-convex on
  $\prod_{i=1}^N C_i$, without requiring a common proximal parameter $\beta > 0$ or a common
  prox-convex modulus $\alpha > 0$ across the components. Because Definition 2.1 couples the
  subproblem parameter $\beta$ and modulus $\alpha$ in Eq. (2.13), components that are
  separately prox-convex at $\beta = 1$ with distinct moduli $\alpha_0 \neq \alpha_1$ can fail
  Eq. (2.13) on the product set at $\beta = 1$ for every $\alpha > 0$.
- **Counterexample**: `Papers.arxiv_2601_06970.erratum_lem21_missing_common_alpha` takes
  $C_0 = [0, 1]$, $C_1 = [0, 4]$, $g_0(x_0) = -(x_0^2 + x_0)/3$ ($\alpha_0 = 2/3$ at $\beta = 1$),
  and $g_1(x_1) = x_1^2$ ($\alpha_1 = 1$ at $\beta = 1$); their sum on $C_0 \times C_1$ fails
  `IsProxConvexOn 1` for every $\alpha > 0$ (tested at $z = (0, 3)$, $\bar{x} = (1, 1)$ against
  $(0, 1)$ and $(1, 3/4)$).
- **Formalized statement**: `Papers.arxiv_2601_06970.separable_sum_isProxConvexOn` (backed by
  `VariationalAnalysis.IsProxConvexAtOn.piLp_sum` and `VariationalAnalysis.IsProxConvexOn.piLp_sum`)
  establishes separable-sum preservation under a shared parameter $\beta > 0$ and shared modulus
  $\alpha > 0$.

### 3. Initial Feasibility ($x_0 \in K$) and Filtration Indexing in Methods 1 and 2

- **Compiled source**: `BLT-2026.tex`, Method 1 (Eq. (3.2)), Proposition 3.1 (Eq. (3.3)),
  Method 2 (Eq. (3.9)), Proposition 3.2 (Eq. (3.10)), and the proof of Theorem 3.3.
- **Discrepancies**:
  1. Both Method 1 and Method 2 specify $x_0 \in \mathbb{R}^n$ rather than $x_0 \in K$. When
     $x_0 \notin K$, the first step $x_1 \in \mathrm{Prox}_{\beta_0 f_i}(K, x_0)$ jumps from
     $x_0 \notin K$ onto $K$ by a distance independent of $2 \beta_0 L$, giving a counterexample
     to Eqs. (3.3), (3.5), and (3.10).
  2. Proposition 3.2 and the proof of Theorem 3.3 define $\mathcal{F}_k := \sigma(r_0, \ldots, r_k)$
     and then assume $r_k$ is independent of $\mathcal{F}_k$. Under this unshifted indexing, $r_k$
     is $\mathcal{F}_k$-measurable, so $x_{k+1}$ is $\mathcal{F}_k$-measurable and Eq. (3.10)
     fails.
- **Counterexamples**:
  - `Papers.arxiv_2601_06970.erratum_infeasible_x0`: on $N = 1$, $K = \{0, 2\}$, $f_0 \equiv 0$
    ($L = 0$, $\alpha = 1$), $\beta_0 = 1$, and $x_0 = 11/10 \notin K$, we obtain $x_1 = 2$,
    violating Eqs. (3.3), (3.5), and (3.10).
  - `Papers.arxiv_2601_06970.erratum_method2_raw_filtration`: on $N = 2$, $K = \mathbb{R}$,
    $f_0(y) = y$, $f_1(y) = -y$ ($L = 1$, $\alpha = 1$), $x_0 = 0$, $\beta_0 = 1$, $x = 10$,
    $r_0$ is not independent of $\sigma(r_0)$, and Eq. (3.10) fails on $\{r_0 = 0\}$
    with probability $1/2$.
- **Amended statements**: `IsPermutedOrbit`, `permutedOrbit_isPermutedOrbit`,
  `stochasticOrbit_mem_K`, `IsPermutedOrbit.cycle_descent_ineq`, `IsPermutedOrbit.tendsto_isMinOn`,
  `stochasticOrbit_condExp_descent`, and `stochasticOrbit_ae_tendsto_isMinOn` require $x_0 \in K$
  and use the pre-step filtration `bernoulliFiltration N k := σ(r₀, …, r_{k-1})`
  (`bernoulliFiltration N 0 = ⊥`), for which `stochasticOrbit ... k` is adapted and `r_k` is
  independent of `bernoulliFiltration N k`.

### 4. Parameter Bound for the Nonconvex Quadratic Component in Section 4

- **Compiled source**: `BLT-2026.tex`, Section 4.
- **Note**: Citing Example 2.1(i) and Lemma 2.1, Section 4 states that
  $f_1(x) = -x_1^2 - x_1 + u^\top A u$ is prox-convex with modulus $\alpha = 1$ on the box $K$
  ($0 \le x_1 \le 2$) for *all* $\beta > 0$. By Item 1 above, $-x_1^2 - x_1$ on $[0, 2]$ satisfies
  Eq. (2.13) with $\alpha = 1$ only for $\beta \ge 2/3$, and for $\beta = 1/4$ the function
  $f_1$ (even with $A = 0$) fails prox-convexity on $K$ for every $\alpha > 0$. Consequently, a
  diminishing step-size schedule $\beta_k \to 0$ eventually leaves the prox-convexity range of $f_1$
  on $K$.
- **Counterexample**: `Papers.arxiv_2601_06970.erratum_section4_small_beta` proves
  `¬ IsProxConvexOn (1 / 4) _ (section4Box 1)` for `section4F1 0` ($m = 1$, $A = 0$).
- **Amended statement & joint convergence witness**:
  `Papers.arxiv_2601_06970.section4F1_isProxConvexOn` establishes `IsProxConvexAtOn 1 β` and
  `IsProxConvexOn β` for `section4F1 A` on `section4Box m` whenever `A.PosSemidef` and
  `2 / 3 ≤ (β : ℝ)`. In addition, `Papers.arxiv_2601_06970.annulus_permuted_and_stochastic_converge`
  exhibits a nonconvex feasible set where all hypotheses of both Theorem 3.1 and Theorem 3.3 hold
  simultaneously across a Robbins–Monro schedule $\beta_k = 1 / (k + 1)$.

### 5. Domain Remark on Lemma 2.2

- **Compiled source**: `BLT-2026.tex`, Lemma 2.2.
- **Note**: Lemma 2.2 is formalized verbatim in
  `Papers.arxiv_2601_06970.proxConvex_of_stronglyQuasiconvex_gutierrezSubdiff` (with the
  non-vacuous witness `Papers.arxiv_2601_06970.exists_witness_lemma22` given by the indicator
  function of $\{0\}$). The formalized proof also notes that combining strong quasiconvexity on $K$
  with the literal condition $\frac{1}{2}(z - \bar{x}) \in \partial^{\le}(h + \iota_K)(\bar{x})$
  for all $z \in \mathbb{R}^n$ forces the effective domain $K \cap \mathrm{dom}\,h$ to be a
  singleton.

## Source & Attribution

- **Title**: *Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions*
- **Author(s)**: José de Brito, Felipe Lara, Tran Van Thang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.06970 (`arXiv:2601.06970v1`); arXiv math.OC (2026), submitted 2026-01-11, updated 2026-01-13 (compiled LaTeX source `BLT-2026.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Umbrella Module**: `Papers.arxiv_2601_06970` (`Papers/arxiv_2601_06970.lean`)
- **Namespace**: `Papers.arxiv_2601_06970`

## Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, and
mathematical remarks in Sections 1–4 of the compiled source (`BLT-2026.tex`), built upon the
reusable prox-convexity library in `PaperLib.Optimization.ProxConvex`:

- For statements in the source whose literal formulation omits a required parameter threshold or
  feasibility/measurability hypothesis (Example 2.1(i), Lemma 2.1, initial point feasibility and
  filtration indexing in Method 1 and Method 2, and the nonconvex quadratic parameter bound in
  Section 4), we prove the sharp amended statements and verify explicit compiling counterexamples on
  genuine real/Euclidean carriers in `Papers/arxiv_2601_06970/ErrataWitnesses.lean` (documented in
  `## Formalization Notes`).
- Empirical MATLAB runtime/iteration tables and figures in Section 4 (`Test 1`, `Test 2`, Figures
  1–7, Tables 1–2) are computational experiments rather than mathematical theorems and are outside
  the formalization scope.

## Reusable Theory (`PaperLib.Optimization.ProxConvex`)

- `PaperLib.Optimization.ProxConvex.Basic`: extended-real $\gamma$-strong quasiconvexity
  (`VariationalAnalysis.IsStronglyQuasiconvexERealOn`), strong convexity implication, the coercivity
  hierarchy (`IsTwoSupercoerciveOn`, `TauCeti.IsNormCoerciveOn`, `IsTwoWeaklyCoerciveOn`),
  constrained Moreau–Yosida resolvents `proxSetOn`, the prox-convexity predicates
  `IsProxConvexAtOn` / `IsProxConvexOn`, and $\ell^2$-product preservation
  (`IsProxConvexAtOn.piLp_sum`, `IsProxConvexOn.piLp_sum`).
- `PaperLib.Optimization.ProxConvex.Coercivity`: strong quasiconvexity implies $2$-supercoercivity
  and existence/uniqueness of global minimizers on closed convex sets; $2$-weak coercivity implies
  nonemptiness of constrained proximal sets.
- `PaperLib.Optimization.ProxConvex.Calculus`: single-valuedness, firm nonexpansiveness, and
  nonexpansiveness of `proxOn`, rescaled subdifferential inclusions, Moreau–Yosida envelope
  identities, three-point proximal descent estimates, and Lipschitz step bounds.
- `PaperLib.Optimization.ProxConvex.Criteria`: convex prox-convexity criteria, positive
  quadratics on nonconvex annuli (`exists_nonconvex_annulus_isProxConvexOn`), and sharp parameter
  criteria for oligopoly cost examples.

## Section-to-Module Mapping

| Paper section | Source reference (`BLT-2026.tex`) | Lean module | Key declarations (`Papers.arxiv_2601_06970.*`) |
|:--- |:--- |:--- |:--- |
| Section 1 | Eq. (1.1) | `PermutedMethod.lean` | `sumObj`, `realSumObj`, `sumObj_eq_coe_realSumObj`, `isMinOn_sumObj_iff_isMinOn_realSumObj` |
| Section 2 | Eqs. (2.1)–(2.2) | `Preliminaries.lean` | `inner_sub_eq_half_norm_sq`, `norm_add_smul_sq` |
| Section 2 | Eqs. (2.3)–(2.7) (strong convexity/quasiconvexity, coercivity) | `Preliminaries.lean` | `strongConvexOn_isStronglyQuasiconvexERealOn`, `sqrt_isStronglyQuasiconvexERealOn_Icc`, `not_convexOn_sqrt_Icc`, `twoSupercoerciveOn_isNormCoerciveOn`, `normCoerciveOn_isTwoWeaklyCoerciveOn`, `stronglyQuasiconvex_isTwoSupercoerciveOn`, `stronglyQuasiconvex_existsUnique_isMinOn`, `twoWeaklyCoercive_nonempty_proxSetOn` |
| Section 2 | Example 2.1, convex criterion | `Preliminaries.lean` | `exam22_part_i_repaired`, `not_convexOn_neg_sq_sub_Icc`, `exam22_part_ii`, `not_convexOn_five_mul_add_log_Icc`, `convex_isProxConvexAtOn_one` |
| Section 2 | Lemma 2.1 | `Preliminaries.lean` | `separable_sum_isProxConvexOn` |
| Section 2 | Lemma 2.2 | `Preliminaries.lean` | `gutierrezSubdiff`, `proxConvex_of_stronglyQuasiconvex_gutierrezSubdiff`, `exists_witness_lemma22` |
| Section 2 | Remark 2.1 | `Preliminaries.lean` | `sqrt_isStronglyQuasiconvex_and_not_isProxConvexOn`, `const_isProxConvexOn_and_not_stronglyQuasiconvex` |
| Section 2 | Eq. (2.14), Prop. 3.3 of [GL1], Lemma 2.3 (Eq. (2.16)) | `Preliminaries.lean` | `proxOn_subsingleton_and_firmlyNonexpansive`, `proxOn_sub_mem_subdifferential_rescaled`, `three_point_prox_descent` |
| Section 3.1 | Method 1 (Eq. (3.2)), Eq. (3.5) | `PermutedMethod.lean` | `IsPermutedOrbit`, `permutedOrbit`, `permutedOrbit_isPermutedOrbit`, `IsPermutedOrbit.step_norm_le` |
| Section 3.1 | Proposition 3.1 (Eq. (3.3)), Remark 3.1 | `PermutedMethod.lean` | `IsPermutedOrbit.cycle_descent_ineq`, `IsPermutedOrbit.strict_cycle_dist_lt` |
| Section 3.1 | Theorem 3.1, Remarks 3.2–3.3 | `PermutedMethod.lean` | `IsPermutedOrbit.tendsto_isMinOn`, `cyclicOrbit`, `cyclicOrbit_tendsto_isMinOn`, `exists_proxConvex_sum_not_proxConvexOn` |
| Section 3.2 | Bernoulli space & Method 2 (Eq. (3.9)) | `StochasticMethod.lean` | `bernoulliSeqMeasure`, `bernoulliSeqMeasure_cylinder`, `bernoulliCoord`, `bernoulliFiltration`, `indep_bernoulliCoord_bernoulliFiltration`, `stochasticOrbit`, `eq_stochasticOrbit_of_mem_proxSetOn`, `measurable_stochasticOrbit` |
| Section 3.2 | Proposition 3.2 (Eq. (3.10)) | `StochasticMethod.lean` | `stochasticOrbit_condExp_descent` |
| Section 3.2 | Theorem 3.2, Theorem 3.3 | `StochasticMethod.lean` | `supermartingale_convergence_thm`, `stochasticOrbit_ae_tendsto_isMinOn` |
| Section 4 | Box model & quadratics (Section 4) | `NumericalModel.lean` | `section4Box`, `isCompact_section4Box`, `quadFormObj`, `convexOn_quadFormObj`, `quadFormObj_isProxConvexOn`, `section4F1_isProxConvexOn`, `section4Obj_exists_isMinOn`, `section4Obj_lipschitz` |
| Section 3–4 | Joint nonconvex convergence witness | `JointWitnesses.lean` | `annulus_permuted_and_stochastic_converge` |
| Section 2–4 | Formalization notes counterexamples | `ErrataWitnesses.lean` | `erratum_exam22_part_i_alpha_one`, `erratum_exam22_part_i_any_alpha`, `erratum_lem21_missing_common_alpha`, `erratum_infeasible_x0`, `erratum_method2_raw_filtration`, `erratum_section4_small_beta` |
