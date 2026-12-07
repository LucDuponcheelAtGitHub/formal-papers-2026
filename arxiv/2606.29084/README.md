# An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for Derivative-Free Nonsmooth Optimization Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **arXiv:2606.29084v1** under standard Lean
axioms.

## Formalization Notes

All notes below refer to the compiled LaTeX source `MatrixCG.tex` of
`arXiv:2606.29084v1`. Each item is paired with a compiling counterexample on intended-domain
carriers satisfying the standing assumptions of the paper together with the corresponding repaired
statement.

### 1. Parameterized vs. Union-Over-$P$ Discrete-Gradient Set in Assumption `(A2)`

- **Source location**: Section 2.5 (lines 849–858) and Standing Assumption `(A2)` (lines 933–952 of
  `MatrixCG.tex`, `arXiv:2606.29084v1`).
- **Mathematical note**: Line 851 defines $V(\mathbf{x}, \lambda)$ at a fixed $\lambda > 0$ as the
  closed convex hull over all $\mathbf{d} \in D$, $\mathbf{e} \in G$, $z \in P$, and
  $\omega \in (0, 1]$, where $P = \{z : (0, \infty) \to (0, \infty) \mid z(\tau)/\tau \to 0 \text{ as } \tau \to 0^+\}$,
  and `(A2)` requires $V(\mathbf{y}, \lambda) \subseteq \partial f(\mathbf{x} + \overline{B}(0, \delta)) + B(0, \delta)$
  for all $\mathbf{y} \in B(\mathbf{x}, \varepsilon)$ and $\lambda \in (0, \lambda_0)$. Because the
  asymptotic condition $z(\tau)/\tau \to 0$ as $\tau \to 0^+$ does not restrict the value
  $z(\lambda)$ at a fixed $\lambda > 0$, choosing $z(\tau) = r(\tau / \lambda)^2 \in P$ produces an
  arbitrarily large coordinate offset $z(\lambda) = r > 0$. In contrast, both Bagirov (2007) and
  the paper's own finite-sample definition Eq. (2.20) (lines 808–809 and 1027–1032) fix
  $(z, \omega) \in P \times (0, 1]$ (specifically $z(\lambda) = \lambda^2$).
- **Counterexample and amended statement** (`Papers.arxiv_2606_29084.DiscreteGradient`):
  - `not_isClarkeDGConsistentAll_smoothHypotFun` proves that on the $C^\infty$, globally
    $1$-Lipschitz, coercive objective $f(\mathbf{x}) = \sqrt{1 + \|\mathbf{x}\|^2}$ on
    `EuclideanSpace ℝ (Fin 2)` (`smoothHypotFun`, satisfying `(A1)` and `(A3)`), `(A2)` fails for
    the union-over-$P$ set `discreteGradientSetAll`.
  - Fixing $(z, \omega) \in P \times (0, 1]$ (`discreteGradientSetParam` / `IsClarkeDGConsistent`)
    holds for every $C^1$ function (`isClarkeDGConsistent_of_contDiff`,
    `isClarkeDGConsistent_smoothHypotFun`) and suffices for all downstream Goldstein and Clarke
    consistency results (`dgClarke_convergence_of_isClarkeDGConsistent`).

### 2. Positive-Collinearity Ray in Theorem 1

- **Source location**: Section 3, Theorem 1 (lines 1441–1486, Eqs. (3.6)–(3.8) of `MatrixCG.tex`,
  `arXiv:2606.29084v1`), Section 4, Corollary 1, and Section 5, Algorithm 2.
- **Mathematical note**: Theorem 1 considers $\mathbf{v}_{k+1} \neq 0$ solving Eq. (2.26),
  $\varrho \in (0, 1)$, and an arbitrary nonzero search direction
  $\mathbf{d}_{k+1}^{\mathrm{MatCSG}} \in \mathbb{R}^n \setminus \{0\}$. When
  $\mathbf{d}_{k+1}^{\mathrm{MatCSG}} = \alpha \mathbf{v}_{k+1}$ with $\alpha > 0$, one has
  $\omega_{k+1} = \alpha \|\mathbf{v}_{k+1}\|^2 > -\varrho \|\mathbf{v}_{k+1}\| \|\mathbf{d}_{k+1}^{\mathrm{MatCSG}}\|$
  (entering the correction branch), $c_{k+1} = 1$, $w_{k+1} = 0$, and
  $\varpi_{k+1} = \omega_{k+1} / \omega_{1,k+1} = \alpha$, so Eq. (3.6) evaluates to
  $\widetilde{\mathbf{d}}_{k+1}^{\mathrm{MatCSG}} = \alpha \mathbf{v}_{k+1} - \alpha \mathbf{v}_{k+1} = 0$,
  leaving Eq. (3.8) undefined rather than equal to $-\varrho$.
- **Counterexample and amended statements** (`Papers.arxiv_2606_29084.MatrixDirection`,
  `Papers.arxiv_2606_29084.OuterStationarity`, and `Papers.arxiv_2606_29084.ClarkeConvergence`):
  - `rawCorrectedDir_eq_zero_of_pos_smul` and `safeguardedMatCSGDir_eq_zero_of_pos_smul` prove this
    collapse for any $\mathbf{v} \neq 0$ and $\mathbf{d} = \alpha \mathbf{v}$ ($\alpha > 0$), and
    `exists_matCSG_pos_collinear_zero_on_smoothHypotFun` realizes it on `smoothHypotFun` in
    `EuclideanSpace ℝ (Fin 2)` using genuine discrete-gradient samples, minimal-norm vectors
    $\mathbf{v}_0, \mathbf{v}_1 \neq 0$, and a sparse diagonal matrix parameter
    $\boldsymbol{\beta}_0$ in Eq. (3.4).
  - Under the non-collinearity condition `angleCosine v d < 1`,
    `inner_div_norm_rawCorrectedDir_eq_neg` and `bounded_angle_safeguardedMatCSGDir` establish
    $\widetilde{\mathbf{d}} \neq 0$ and the exact equality Eq. (3.8), yielding Armijo admissibility
    for Section 4, Corollary 1 via `exists_armijo_step_safeguardedMatCSGDir`.
  - Substituting the steepest-descent fallback $-\mathbf{v}$ along the positively collinear ray
    `angleCosine v d = 1` (`fallbackMatCSGDir`) yields the bounded-angle descent inequality
    unconditionally for all nonzero $\mathbf{v}, \mathbf{d}$ (`bounded_angle_fallbackMatCSGDir`)
    and unconditional Armijo admissibility (`exists_armijo_step_fallbackMatCSGDir`).
  - In Section 5, Algorithm 2, recomputed search directions relative to $\hat{\mathbf{v}}_k$
    accordingly use `dgMatCSGStepDir` (applying `fallbackMatCSGDir` followed by unit
    normalization), while `dgMatCSGSafeguardedStepDir` records the non-collinear regime
    `angleCosine vHat dRaw < 1`.

### 3. Constant Inner Discretization Parameter in Algorithm 1

- **Source location**: Section 4, Algorithm 1 (line 2014), Section 2.5 Standing Assumption `(A4)`
  with its directional consistency inequality Eq. (2.17) (lines 962–974), and Section 4, Theorem 2
  (lines 2187–2214 of `MatrixCG.tex`, `arXiv:2606.29084v1`).
- **Mathematical note**: Line 2014 of Algorithm 1 keeps the inner discrete-gradient step constant at
  $\lambda_{i+1} := \lambda_k > 0$ as the inner trial lengths $t_i \to t^\ast$ contract. Because
  `discreteGradient` satisfies the exact secant identity
  $f(\mathbf{w} + \lambda_k \mathbf{u}) - f(\mathbf{w}) = \lambda_k \mathbf{u}^\top \mathbf{g}_{i_{\max}}(\mathbf{w}, \mathbf{u}, \dots, \lambda_k, \omega)$
  at fixed scale $\lambda_k > 0$ rather than infinitesimal scale, directional consistency
  Eq. (2.17) at arbitrary fixed $\lambda_k > 0$ along opposite coordinate rays (at
  differentiability points) forces $f$ to be affine along coordinate lines and is incompatible with
  `(A1)` and `(A3)`.
- **Counterexample and amended statements** (`Papers.arxiv_2606_29084.TwoPointLineSearch` and
  `Papers.arxiv_2606_29084.CoupledConvergence`):
  - `not_isFixedStepDGDirConsistent_of_isBounded_initialLevelSet` and
    `not_isFixedStepDGDirConsistent_smoothHypotFun` prove that no locally Lipschitz function on
    `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) with a bounded initial sublevel set satisfies
    fixed-step directional consistency `IsFixedStepDGDirConsistent`, and
    `exists_nonterminating_dgTplis_const_lambda_smoothHypotFun` exhibits admissible parameters on
    `smoothHypotFun` for which Algorithm 1 with constant $\lambda_{i+1} = \lambda_k$ never
    terminates.
  - Theorem 2 holds directly under subsequential directional consistency `IsDirSeqConsistent` along
    the trial sequence (`exists_dgTplis_termination`), and allowing the inner discretization step to
    vanish ($\lambda_i \to 0^+$, `IsVanishingDGDirConsistent`) holds for every $C^1$ function
    (`isVanishingDGDirConsistent_of_contDiff`) and guarantees unconditional finite termination
    (`exists_dgTplis_termination_of_vanishing_lambda`).
  - In the coupled `DG-TPLiS` $\to$ `DG-MatCSG` execution (`exists_coupled_dgMatCSG_termination`),
    the inner discretization step sequence `lamInner k` vanishes along inner line-search iterations
    ($i \to \infty$) in accordance with `IsVanishingDGDirConsistent`, while recomputed `MatCSG`
    directions apply `dgMatCSGStepDir`.

## Source & Attribution

- **Title**: *An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for Derivative-Free Nonsmooth Optimization Problems*
- **Author(s)**: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre Aminifard
- **Copyright**: Copyright © 2026 Morteza Kimiaei, Saman Babaie-Kafaki, Zohre Aminifard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29084 (`arXiv:2606.29084v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithmic constructions, propositions,
lemmas, theorems, corollaries, and analytical remarks in Sections 2–6 of `arXiv:2606.29084v1`, as
well as the relative objective-reduction benchmarking criterion and archive-median bounded diagonal
scaling constructions in Sections 7.1–7.2. All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`EuclideanSpace ℝ (Fin n)`, `NonsmoothOptimization.clarkeGradSet`,
`NonsmoothOptimization.goldsteinSubdiff`, `VariationalAnalysis.clarkeDirDeriv`, and
`VariationalAnalysis.clarkeJacobian`).

Section 7.3 (`Results for n = 2–1000`, Figure 1) reports empirical MATLAB/Fortran benchmark runs
and performance profiles on the `TEminmax` test collection and contains no mathematical theorems to
formalize. Three boundary refinements identified during formalization are documented with
intended-domain counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2606.29084v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Sections 2.1–2.5, 2.7) | `Papers.arxiv_2606_29084.DiscreteGradient` | Clarke & `ε`-Clarke stationarity, Rademacher gradient-hull identity (`clarkeGradSet_eq_convexHull_seq_limits`), Goldstein compactness, model stationarity transfer (`isModelGoldsteinStationary_of_dg_covering`, Proposition 1), Bagirov discrete gradients (`discreteGradient`, `sub_eq_mul_inner_discreteGradient`), Lipschitz & descent bounds, finite-sample Goldstein consistency (`convexHull_sampledDG_subset_goldsteinSubdiff_add_closedBall`, Proposition 2), $C^1$ consistency (`isClarkeDGConsistent_of_contDiff`) |
| Sections 2.6–2.7, 3, 4 (Proposition 3, Corollary 1, Eqs. (4.1)–(4.3)), 7.1–7.2 | `Papers.arxiv_2606_29084.MatrixDirection` | Minimal-norm projection & simplex QP equivalence (`exists_probSimplex_isMinOn_qpObjective`, `sampleCombo_eq_of_isMinOn_qpObjective`), matrix conjugate subgradient recurrence (`matCSGDir`), bounded-angle safeguard & steepest-descent fallback (`inner_div_norm_rawCorrectedDir_eq_neg`, `bounded_angle_safeguardedMatCSGDir`, `bounded_angle_fallbackMatCSGDir`, Theorem 1), Armijo decrease (`exists_armijo_step_of_bounded_angle`, Proposition 3; `exists_armijo_step_safeguardedMatCSGDir`, `exists_armijo_step_fallbackMatCSGDir`, Corollary 1), benchmarking ratio (`relObjReduction`), archive-median diagonal scaling (`archiveDiagScaleMatrix`, `bounded_angle_fallback_archiveDiagScale`) |
| Section 4 (Algorithm 1, Lemma 1, Theorem 2) | `Papers.arxiv_2606_29084.TwoPointLineSearch` | Two-point discrete-gradient line search (`DG-TPLiS`), interval contraction, Armijo limit, and infinite upper-endpoint updates (`dgTplisWidth_succ_le`, `exists_dgTplis_limit`, `infinite_upperUpdateIndices`, Lemma 1), finite inner-loop termination (`exists_dgTplis_termination`, `dgTplisOutput_spec`, Theorem 2), smooth vanishing-step admissibility (`isVanishingDGDirConsistent_of_contDiff`, `exists_dgTplis_termination_of_vanishing_lambda`) |
| Section 5 (Algorithm 2, Lemma 2, Theorem 3) | `Papers.arxiv_2606_29084.OuterStationarity` | `DG-MatCSG` step operators, stopping Goldstein stationarity (`dgMatCSG_stop_goldstein_stationarity`), finiteness of successful iterations (`finite_seriousSteps_dgMatCSG`, Lemma 2), enrichment-tail convergence and finite termination (`exists_dgMatCSG_termination`, `dgMatCSGReturn_spec`, Theorem 3) |
| Section 6 (Algorithm 3, Theorem 4) | `Papers.arxiv_2606_29084.ClarkeConvergence` | `DG-Clarke` practical stopping (`dgClarkePracticalReturn_spec`), asymptotic Clarke stationarity of shifted and unshifted cluster points (`dgClarke_convergence`, Theorem 4; `dgClarke_convergence_of_isClarkeDGConsistent`), bounded-error `ε`-Clarke stationarity (`isEpsClarkeStationary_of_mapClusterPt_bounded_error`) |
| Sections 4–6 coupled hierarchy | `Papers.arxiv_2606_29084.CoupledConvergence` | Recursive `DG-TPLiS` -> `DG-MatCSG` coupling (`exists_coupled_dgMatCSG_termination`), `DG-MatCSG` -> `DG-Clarke` composition (`dgClarke_convergence_of_dgMatCSG_runs`), and nonsmooth two-dimensional `ℓ₁` benchmark with non-scalar sparse matrix memory (`exists_nonsmooth_fin2_dgMatCSG_clarke_benchmark`) |
