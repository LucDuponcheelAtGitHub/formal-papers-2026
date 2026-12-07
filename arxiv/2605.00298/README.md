# Data Deletion Can Help in Adaptive RL (`arXiv:2605.00298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Section VI ("Data Deletion in a Simplified
Setting") and Appendices A–B of Param Budhraja, Aditya Gangrade, Alex Olshevsky, and Venkatesh
Saligrama, *Data Deletion Can Help in Adaptive RL* (`arXiv:2605.00298v1`).

## Formalization Notes

The notes below record discrepancies identified while formalizing Section VI and Appendices A–B of
Param Budhraja, Aditya Gangrade, Alex Olshevsky, and Venkatesh Saligrama,
*Data Deletion Can Help in Adaptive RL* (`arXiv:2605.00298v1`, compiled source
`root.tex`). Every note below is accompanied by a compiling
counterexample on `EuclideanSpace ℝ (Fin d)` in `Papers/arxiv_2605_00298/Counterexamples.lean` and
an adjusted formulation in the main formalization.

---

### 1. Regularizer Gradient Bound vs. Strong Convexity (`root.tex:677-706`, Section VI)

* **Compiled statement**: Assumption `as:smooth` (`root.tex:677-690`) assumes uniform boundedness
  of the loss gradient `‖∇ℓ(w; z)‖ ≤ G` for all `w ∈ ℝ^d` and `z`. Assumption `as:reg`
  (`root.tex:692-697`) assumes uniform boundedness of the regularizer gradient `‖∇R(w)‖ ≤ G_R`
  for all `w ∈ ℝ^d`. Assumption `as:strong convexity` (`root.tex:699-706`) assumes that for every
  sample `S`, the regularized objective `F_S(w) = ∑_{i=1}^N ℓ(w; z_i) + λ R(w)` is `α`-strongly
  convex (`∇²F_S(w) ⪰ α I_d` for all `w ∈ ℝ^d`, with `α > 0`).
* **Note**: On `ℝ^d` with `d ≥ 1` and `α > 0`, global `α`-strong convexity forces
  `α ‖w‖ ≤ ‖∇F_S(w) - ∇F_S(0)‖`, which diverges as `‖w‖ → ∞`. Simultaneously requiring
  `‖∇ℓ(w; z)‖ ≤ G` and `‖∇R(w)‖ ≤ G_R` uniformly over `ℝ^d` bounds `‖∇F_S(w)‖ ≤ N G + |λ| G_R`,
  making the three assumptions mutually inconsistent for every `d ≥ 1` and `α > 0` (moreover, the
  later ridge-regression application uses `R(w) = ‖w‖²`, whose gradient `2 w` is unbounded). The
  bound `‖∇R(w)‖ ≤ G_R` is never used in the proofs of Theorem `thm:main` or Appendix A.
* **Lean 4 counterexample and formalization**:
  [`not_smoothRegularizerLiteral_of_isStronglyConvexHessian`](Papers/arxiv_2605_00298/Counterexamples.lean) and
  [`not_smoothRegularizerLiteral_of_stronglyConvex`](Papers/arxiv_2605_00298/Counterexamples.lean) prove `False` from
  `SmoothLoss ℓ G H β`, `SmoothRegularizerLiteral R G_R H_R β_R`, and
  `AllSamplesStronglyConvex ℓ R lam α` whenever `d ≥ 1` (`[NeZero d]`) and `0 < α`.
* **Formalization**: [`SmoothRegularizer`](Papers/arxiv_2605_00298/Defs.lean) omits only the unused uniform gradient bound
  `‖∇R(w)‖ ≤ G_R` while retaining `C²` regularity, `‖∇²R(w)‖_op ≤ H_R`, and `β_R`-Lipschitz
  continuity of `∇²R`. Under this minimal repair, all hypotheses of Theorem `thm:main` are jointly
  inhabited on `EuclideanSpace ℝ (Fin 2)` (see `nonVacLoss`, `nonVacReg`, and
  `nonVac_expectedDeletedTestLoss_lt` in `Papers/arxiv_2605_00298/NonVacuity.lean`).

---

### 2. Third-Order Differentiation Under `C²` Lipschitz-Hessian Hypotheses (`root.tex:1147-1228, 1249-1253`, Appendix A)

* **Compiled statement**: Assumptions `as:smooth` and `as:reg` assume `ℓ(·; z)` and `R` are of class
  `C²` with `β`- and `β_R`-Lipschitz Hessians. In Appendix A, the proof of Lemma
  `lem:second der bound` (`root.tex:1157, 1170-1182`) differentiates `H_{i,t} = ∇²F_{S,t,i}(w_i(t))`,
  `w_i'(t)`, and `f_i'(t)` everywhere on `[0, 1]`, invoking the third-derivative tensor
  `∇³F_{S,t,i}`, and the proof of Theorem `thm:main` (`root.tex:1249-1253`) applies Lagrange's
  second-order remainder `f_i(1) = f_i(0) + f_i'(0) + ½ f_i''(ξ_i)`.
* **Note**: `C²` regularity with Lipschitz Hessians guarantees that `∇²ℓ` and `∇²R` are
  differentiable almost everywhere (Rademacher's theorem), not at every point. Consequently,
  `w_i'` and `f_i'` need not be pointwise differentiable everywhere on `[0, 1]`.
* **Lean 4 counterexample and formalization**: [`cornerLoss`](Papers/arxiv_2605_00298/Counterexamples.lean) and [`cornerReg`](Papers/arxiv_2605_00298/Counterexamples.lean) on
  `EuclideanSpace ℝ (Fin 1)` satisfy `SmoothLoss cornerLoss 4 2 6`, `SmoothRegularizer cornerReg 3 1`,
  and `AllSamplesStronglyConvex cornerLoss cornerReg 1 2`, yet
  [`not_differentiableAt_deriv_pathTestLoss_corner`](Papers/arxiv_2605_00298/Counterexamples.lean) proves that
  `deriv (pathTestLoss ...)` fails to be differentiable at `t = 1 / 2`.
* **Formalization**: `Papers/arxiv_2605_00298/BeneficialDeletion.lean` provides two exact repairs:
  1. Under the paper's `C²` Lipschitz-Hessian assumptions alone, [`abs_deriv_pathTestLoss_sub_le`](Papers/arxiv_2605_00298/BeneficialDeletion.lean)
     proves that `deriv (pathTestLoss ...)` is uniformly `C`-Lipschitz on `[0, 1]`, from which
     [`deletionLossDiff_le`](Papers/arxiv_2605_00298/BeneficialDeletion.lean) and [`beneficial_deletion`](Papers/arxiv_2605_00298/BeneficialDeletion.lean)
     prove Theorem `thm:main` unconditionally via the Fundamental Theorem of Calculus without `C³`.
     In addition, [`abs_hasDerivAt_deriv_pathTestLoss_le`](Papers/arxiv_2605_00298/BeneficialDeletion.lean) proves
     `|f_i''(t)| ≤ C` at every point `t ∈ [0, 1]` where `f_i'` happens to be differentiable.
  2. Under explicit `C³` hypotheses (`∀ z, ContDiff ℝ 3 (fun w ↦ ℓ w z)` and `ContDiff ℝ 3 R`),
     [`differentiableAt_and_abs_deriv_deriv_pathTestLoss_le`](Papers/arxiv_2605_00298/BeneficialDeletion.lean) proves that
     `f_i'` is genuinely differentiable at every `t ∈ [0, 1]` with `|f_i''(t)| ≤ C`.

---

### 3. Ridge-Regression Specialization and Noise-Averaged vs. Samplewise Beneficial Deletion (`root.tex:779-806, 1274-1307`, Section VI & Appendix B)

* **Compiled statement**: In Section VI (`root.tex:796`), the ridge-regression corollary is
  introduced as "Specializing Theorem 1 to this setting yields the following sufficient condition,
  as shown in Appendix B", concluding "then uniform data deletion is beneficial in the ridge
  regression setup described above" (`root.tex:805`). Appendix B (`root.tex:1275-1281, 1307`)
  states formulas `Eq. (11)` (`eq:C ridge`) and `Eq. (12)` (`eq:D ridge`) for `C` and `D` and
  concludes that inequality `Eq. (2)` (`eq:main condn`) is satisfied and Theorem 1 (`thm:main`)
  holds.
* **Note**:
  1. Squared linear loss `ℓ(w; (x, y)) = (⟨w, x⟩ - y)²` has gradient `∇_w ℓ(w; (x, y)) = 2 (⟨w, x⟩ - y) x`,
     which is unbounded over `w ∈ ℝ^d` whenever `x ≠ 0`. Hence ridge regression does not satisfy
     Assumption `as:smooth` and cannot literally be obtained by specializing Theorem `thm:main`
     under global gradient bounds.
  2. Moreover, the Appendix B expressions `Eq. (11)` (`eq:C ridge`) and `Eq. (12)` (`eq:D ridge`)
     evaluate the **expected** curvature bound and **expected** descent scalar averaged over the
     Gaussian training label noise `η ~ N(0, σ² I_N)` rather than holding samplewise for every fixed
     realization `η`. Under all explicit spectral, regularization-range, and `SNR` conditions of
     Corollary 2, uniform deletion decreases population test risk **in expectation over `η`**, and
     need not decrease test risk at every fixed realization (in particular at `η = 0`).
* **Lean 4 counterexample and formalization**: [`ridgeExampleFeatures`](Papers/arxiv_2605_00298/Counterexamples.lean),
  [`ridgeExampleTarget`](Papers/arxiv_2605_00298/Counterexamples.lean), and [`ridgeExampleTestDist`](Papers/arxiv_2605_00298/Counterexamples.lean)
  give an explicit `d = 2, N = 2` ridge-regression instance (`R_feat = 1`, `k₁ = k₃ = 1 / 20`,
  `k₂ = 1 / 10`, `λ = 50`, `σ = 40`) satisfying every hypothesis of Corollary 2
  ([`isCleanIsotropicTestDist_ridgeExampleTestDist`](Papers/arxiv_2605_00298/Counterexamples.lean),
  [`ridgeExample_parameter_conditions`](Papers/arxiv_2605_00298/Counterexamples.lean)).
  [`not_exists_grad_bound_ridgeLoss`](Papers/arxiv_2605_00298/Counterexamples.lean) proves `ridgeLoss` violates the
  global gradient bound of `as:smooth`, and
  [`testRisk_lt_expectedDeletedTestLoss_ridgeExample`](Papers/arxiv_2605_00298/Counterexamples.lean) proves that at the
  noiseless realization `η = 0`, uniform single-example deletion strictly **increases** population
  test risk from `(25 / 26)²` to `(50 / 51)²`.
* **Formalization**: `Papers/arxiv_2605_00298/RidgePath.lean` and `Papers/arxiv_2605_00298/RidgeRegression.lean`
  bypass global bounded gradients via the exact Sherman–Morrison deletion path and Gaussian noise
  integration on `ridgeNoiseMeasure N σ`, proving `Eq. (12)`
  ([`integral_deletionDescentScalar_ridge`](Papers/arxiv_2605_00298/RidgeRegression.lean)), `Eq. (11)`
  ([`abs_integral_deriv2_pathTestLoss_ridge_le`](Papers/arxiv_2605_00298/RidgeRegression.lean)), and Corollary 2 in
  expectation over `η ~ N(0, σ² I_N)` ([`corollary_ridge_beneficial_deletion`](Papers/arxiv_2605_00298/RidgeRegression.lean),
  as well as the division-free variant
  [`corollary_ridge_beneficial_deletion_of_mul_lt`](Papers/arxiv_2605_00298/RidgeRegression.lean) valid even for
  `w_star = 0`). On the exact same instance,
  [`ridgeExample_expectedDeletedTestLoss_lt`](Papers/arxiv_2605_00298/NonVacuity.lean) confirms strict improvement once
  averaged over `η ~ N(0, 40² I_2)`.

## Source & Attribution

- **Title**: *Data Deletion Can Help in Adaptive RL*
- **Author(s)**: Param Budhraja, Aditya Gangrade, Alex Olshevsky, Venkatesh Saligrama
- **Copyright**: Copyright © 2026 Param Budhraja, Aditya Gangrade, Alex Olshevsky, Venkatesh Saligrama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00298 (`arXiv:2605.00298v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized mathematics**: Covers 100% of the formal mathematical assumptions, definitions,
  lemmas, theorems, corollaries, and proofs in Section VI and Appendices A–B of
  `root.tex`:
  * Assumptions VI.1–VI.3 (`SmoothLoss`, `SmoothRegularizer` / `SmoothRegularizerLiteral`,
    `AllSamplesStronglyConvex`).
  * Lemma 3 (`lem:wprime` / `eq:wprime`), Lemma 4 (`lem: first der bound` / `eq:Delta1`), Lemma 5
    (`lem:second der bound` / `eq:second-bound` in both `C²` Lipschitz-derivative and `C³`
    twice-differentiable forms), and Theorem 1 (`thm:main`: `beneficial_deletion`).
  * Necessity of train-test distribution shift (`deletionDescentScalar_nonpos_of_empiricalMeasure`,
    `deletionDescentScalar_neg_of_empiricalMeasure`, and quantitative gradient-proximity form
    `deletionDescentScalar_neg_of_empirical_grad_close`).
  * Ridge-regression deletion path (Sherman–Morrison rational representation and exact path
    derivatives), Gaussian noise expectation formulas Eq. `(11)` and Eq. `(12)`, expected
    beneficial deletion, Corollary 2 (`corollary_ridge_beneficial_deletion` and division-free
    variant `corollary_ridge_beneficial_deletion_of_mul_lt`), and the explicit margin evaluation
    at `(k₁, k₂, k₃) = (1 / 20, 1 / 10, 1 / 20)`.
  * Concrete `d = 2, N = 2` joint non-vacuity witnesses for both Theorem 1 (`nonVacLoss`,
    `nonVacReg`, `nonVacSample`, `nonVacTestDist`) and Corollary 2 (`nonVacRidgeFeatures` with
    distinct orthogonal features `M = I_2`, as well as `ridgeExampleFeatures`), plus formal
    disproofs for the three compiled source discrepancies in `## Formalization Notes`.
* **Boundary of non-theorem sections**: Sections I–V and VII contain Contextual MDP background,
  the empirical buffer-deletion algorithm description (Algorithm 1), and neural-network
  reinforcement/supervised learning benchmark evaluations on Gym, Brax, MNIST, and CIFAR; these
  sections contain no formal mathematical theorems or proofs and are outside the scope of this
  formalization.
* **Statement precision and domain guards**: Explicit positivity/non-vanishing hypotheses
  (`0 < N`, `0 < lam`, `0 < α`, `0 < R_feat`, `0 < σ`, `w_star ≠ 0`, `[NeZero d]`) and
  population test-loss integrability (`∀ w, Integrable (fun z ↦ ℓ w z) P_test`) guard division,
  empty-sample, and Bochner-integral totalizations; see `## Formalization Notes` for the three
  source discrepancies regarding `‖∇R(w)‖ ≤ G_R`, `C³` path differentiation, and noise-averaged
  versus samplewise ridge beneficial deletion.

## Module Structure

* [`Papers/arxiv_2605_00298.lean`](Papers/arxiv_2605_00298/): Root module re-exporting all seven
  formalization modules.
* [`Hessian.lean`](Papers/arxiv_2605_00298/Hessian.lean): Euclidean Hessian operator `hessianOp`, `C²` gradient/Hessian
  linearity, Hessian strong convexity `IsStronglyConvexHessian`, inverse operator `hessianInv` with
  `‖hessianInv F w‖ ≤ 1 / α`, and global minimizer existence, uniqueness, and optimality.
* [`Defs.lean`](Papers/arxiv_2605_00298/Defs.lean): Empirical risk objectives (`F_S`, `F_{S,-i}`, `F_{S,t,i}`), test risk
  `L`, minimizers (`ŵ`, `ŵ_{-i}`, `w_i(t)`), descent scalar `D`, curvature constant `C`,
  Assumptions VI.1–VI.3, and ridge-regression carriers and spectral quantities.
* [`BeneficialDeletion.lean`](Papers/arxiv_2605_00298/BeneficialDeletion.lean): Parametric integral `C²` regularity of
  `testRisk`, implicit-function derivative of `w_i(t)` (Lemma 3), expected first-order derivative
  identity (Lemma 4), `C²` Lipschitz bound on `f_i'` and `C³` second-derivative bound (Lemma 5),
  and Theorem 1 (`beneficial_deletion`).
* [`RidgePath.lean`](Papers/arxiv_2605_00298/RidgePath.lean): Clean isotropic test risk `‖w - w_⋆‖²`, Gram-matrix
  eigendecomposition and trace identity `∑ μ_j = N R²`, regularized Gram operators/inverses,
  Sherman–Morrison rational formula for `w_i(t) - w_⋆` and `f_i(t)`, and exact Taylor integral
  identity for `f_i(1) - f_i(0)`.
* [`RidgeRegression.lean`](Papers/arxiv_2605_00298/RidgeRegression.lean): Gaussian noise moments on `ridgeNoiseMeasure N σ`,
  spectral expectation Eq. `(12)` (`integral_deletionDescentScalar_ridge`), uniform expected
  curvature bound Eq. `(11)` (`abs_integral_deriv2_pathTestLoss_ridge_le`), expected beneficial
  deletion, Corollary 2 (`corollary_ridge_beneficial_deletion`), division-free variant
  `corollary_ridge_beneficial_deletion_of_mul_lt`, and explicit tuning margin check
  `20434 / 46305 ∈ (0.44, 0.45)`.
* [`Counterexamples.lean`](Papers/arxiv_2605_00298/Counterexamples.lean): Disproofs on `EuclideanSpace ℝ (Fin d)` for
  the global regularizer gradient bound inconsistency, `C²` non-differentiability of `f_i'` at
  `t = 1 / 2`, unbounded squared ridge-loss gradient, and strict test-risk increase at `η = 0`.
* [`NonVacuity.lean`](Papers/arxiv_2605_00298/NonVacuity.lean): Concrete `d = 2, N = 2` joint non-vacuity witnesses for
  Theorem 1 and Corollary 2, plus empirical-measure and empirical-gradient-proximity necessity of
  distribution shift (`D ≤ 0` and `D < 0`).
* `## Formalization Notes`: Detailed statement discrepancies, counterexamples, and repairs.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2605_00298'
lake exe axioms --module 'Papers.arxiv_2605_00298'
```
