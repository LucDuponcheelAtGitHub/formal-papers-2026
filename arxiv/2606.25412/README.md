# Formalization of Line Search Methods by Lean (`arXiv:2606.25412`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalization of Line Search Methods by Lean*
- **Author(s)**: Yiyang Zhang, Kenneth W. Shum
- **Copyright**: Copyright © 2026 Yiyang Zhang, Kenneth W. Shum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25412 (`arXiv:2606.25412v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every definition, algorithm, lemma, proposition, theorem, and corollary in `linesearch_arxiv.tex` (`arXiv:2606.25412`).

All declarations live in `namespace Papers.arxiv_2606_25412` and are stated directly on Mathlib's canonical Euclidean inner-product space `EuclideanSpace ℝ (Fin n)` (`n : ℕ`), with explicit bridges connecting gradient Lipschitz continuity and first-order approximation to `TauCeti.HasLipschitzGrad`, the Armijo condition to `Optimization.SatisfiesArmijo`, and the Wolfe condition to `Optimization.SatisfiesWeakWolfe`. All hypotheses of `zoutendijk_general_prefix_le` and `globalConvergence` are verified jointly satisfiable on concrete smooth convex objectives on `EuclideanSpace ℝ (Fin 1)` (`exists_general_zoutendijk_witness` and `exists_globalConvergence_witness`).

## Section-to-Module Mapping

- **`Papers/arxiv_2606_25412/Foundations.lean`** (Sections 2.1, 2.2, and 3.1):
  - Euclidean inner product and norm identities (`inner_eq_sum`, `norm_eq_sqrt_inner`, `inner_self_nonneg`, `norm_sq_eq_inner`, `inner_le_norm_mul_norm`).
  - Gradient Lipschitz continuity (`gradLipschitz`) and first-order Armijo approximation (`firstOrderApprox`), including proofs from Fréchet differentiability (`firstOrderApprox_of_hasFDerivAt`) and `TauCeti.HasLipschitzGrad` (`gradLipschitz_of_hasLipschitzGrad`, `firstOrderApprox_of_hasLipschitzGrad`).
  - Descent directions (`isDescentDirection`, `isDescentDirection_neg_grad`) and existence of strictly decreasing steps (`descentImpliesDecrease`).
- **`Papers/arxiv_2606_25412/LineSearchConditions.lean`** (Sections 3.2–3.6):
  - Armijo condition (`armijo`, `existsArmijoStep`, `armijoImpliesStrictDecrease`) and ray bridge (`armijo_iff_satisfiesArmijo_of_hasFDerivAt`).
  - Backtracking line search (`backtrackStep`, `backtrackPow`, executable fuel-bounded `backtrackRun` and `backtrackRun_finds`, `backtrackingFindsStep`, `btIndex`, `btIndex_least`, `btAlpha`, `btAlphaPos`).
  - Goldstein and Wolfe conditions (`goldstein`, `goldsteinImpliesArmijo`, `curvatureCondition`, `wolfe`, `wolfeImpliesArmijo`, `wolfeCurvatureIneqMain`) and weak-Wolfe ray bridge (`wolfe_iff_satisfiesWeakWolfe_of_hasFDerivAt`).
  - Steepest-descent update and sequence (`nextX`, `xSeq`, `oneStepDescent`, `oneStepStrictDescent`, `xSeq_antitone`).
  - Non-monotonic line search criteria (`grippo`, `grippoRefval`, `grippo_zero_iff_armijo`, `qseq`, `cseq`, `zhangHager`, `qseqEtaZero`, `cseqEtaZero`, `zhangHagerEtaZero`, `cseqConvex`).
- **`Papers/arxiv_2606_25412/ZoutendijkConvergence.lean`** (Section 4):
  - Angle cosine (`cosTheta`, `cosTheta_neg_grad_eq_one`, `cosTheta_neg_grad_sq_eq_one`) and one-step Zoutendijk inequality (`zoutendijkStepCore`).
  - Zoutendijk Theorem (Theorem 4.1) in general-direction form (`zoutendijk_general_prefix_le`), finite-prefix steepest-descent form (`zoutendijkTheorem`), and infinite-series summability (`zoutendijkSeriesSummable`, `zoutendijkSeriesTsumLe`).
  - Subsequence dominance (`subseq_sum_le_full_sum`), contradiction core (`globalConvergenceCore`), gradient-norm infimum convergence (`gradient_norm_inf_zero`, `globalConvergence`, `steepestDescentWolfeGlobalConvergence`), and joint hypothesis non-vacuity witnesses (`exists_general_zoutendijk_witness`, `exists_globalConvergence_witness`).
- **`Papers/arxiv_2606_25412.lean`**:
  - Top-level public export module re-exporting all formalization submodules.

## Related formalizations

- **Companion Lean formalization (Yiyang Zhang, Kenneth W. Shum)** ([https://github.com/AquilaCheung/LEAN-formalization-lineSearchMethods](https://github.com/AquilaCheung/LEAN-formalization-lineSearchMethods)) — Original Lean formalization referenced in arXiv:2606.25412; this Lean 4 package is an independent AI-generated formalization from the paper.
