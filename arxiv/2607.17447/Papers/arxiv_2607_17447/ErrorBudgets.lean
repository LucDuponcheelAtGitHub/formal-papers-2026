module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew F. Dixon, "Calibrating Semantic
   Uncertainty from Observable Language-Model Probabilities", arXiv:2607.17447 (v2),
   https://arxiv.org/abs/2607.17447v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17447.FiniteApproximation
public import Papers.arxiv_2607_17447.InverseRecovery
public import Papers.arxiv_2607_17447.PresentationStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Semantic-to-Posterior Error Budgets and Non-Vacuity Witnesses

This module formalizes the combined semantic-to-posterior error budgets (for arbitrary $\ell_1$-to-
$\ell_2$ Lipschitz log-ratio coordinate maps as well as concrete additive and isometric log-ratio
specializations on compact interior simplices), the affine singular-value error budgets, and
concrete 3-state joint non-vacuity and rank-deficient sharpness witnesses from Matthew F. Dixon,
*Calibrating Semantic Uncertainty from Observable Language-Model Probabilities*
(`arXiv:2607.17447v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17447.combined_semantic_posterior_error_budget`,
  `combined_semantic_posterior_error_budget_alr_on_compactInteriorSimplex`,
  `combined_semantic_posterior_error_budget_ilr_on_compactInteriorSimplex`: combined
  semantic-to-posterior error budget $\frac{2}{c_u}\left\{\frac{2 L_{\mathrm{lr}}}{m_0}
  (e_{\mathrm{sem}} + e_{\mathrm{score}}) + \delta_0\right\}$ for any selected $\ell_1$-Lipschitz
  log-ratio map and its explicit ALR and ILR specializations.
* `Papers.arxiv_2607_17447.affine_semantic_posterior_error_budget`,
  `convex_constrained_affine_semantic_posterior_error_budget`: affine semantic-to-posterior error
  budget $\left(\frac{2 L_{\mathrm{lr}}}{m_0}(e_{\mathrm{sem}} + e_{\mathrm{score}}) +
  \delta_0\right) / \sigma_{\min}(B_u)$ for the Moore--Penrose oracle affine inverse and for
  convex-constrained empirical residual minimizers.
* `Papers.arxiv_2607_17447.exists_finThree_semantic_calibration_witness`,
  `affine_observability_sharpness_rank_deficient_witness`: concrete 3-state joint non-vacuity
  witness (covering both ALR and Helmert ILR pipelines) and rank-deficient sharpness witness.

## Source correspondence

Correspondence with `arXiv:2607.17447v2` (`main.tex`):
* Corollary `cor:combined` (Semantic-to-posterior error budget):
  `combined_semantic_posterior_error_budget`,
  `combined_semantic_posterior_error_budget_alr_on_compactInteriorSimplex`,
  `combined_semantic_posterior_error_budget_ilr_on_compactInteriorSimplex`.
* Corollary `cor:affine-budget` (Affine semantic-to-posterior error budget):
  `affine_semantic_posterior_error_budget`,
  `convex_constrained_affine_semantic_posterior_error_budget`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17447

/-! ### Combined semantic-to-posterior error budgets -/

private lemma selectedLogRatio_sub_target_le
    {𝒳 F : Type*} [Fintype 𝒳] [NormedAddCommGroup F]
    (ℓMap : EuclideanSpace ℝ 𝒳 → F)
    {S : Set (EuclideanSpace ℝ 𝒳)} {p pTilde : EuclideanSpace ℝ 𝒳}
    (hp : p ∈ S) (hpTilde : pTilde ∈ S)
    {L_lr : ℝ} (hL_lr : 0 ≤ L_lr)
    (hLip : ∀ a ∈ S, ∀ b ∈ S, ‖ℓMap a - ℓMap b‖ ≤ L_lr * EuclideanSpace.l1Norm (a - b))
    {m₀ e δ₀ : ℝ} (hm₀ : 0 < m₀) (he_nonneg : 0 ≤ e)
    (hp_err : EuclideanSpace.l1Norm (pTilde - p) ≤ 2 * e / m₀)
    (target : F) (hδ₀ : ‖ℓMap p - target‖ ≤ δ₀) :
    ‖ℓMap pTilde - target‖ ≤ (2 * L_lr / m₀) * e + δ₀ := by
  have h2e_div : 0 ≤ 2 * e / m₀ := div_nonneg (mul_nonneg zero_le_two he_nonneg) hm₀.le
  have hlr : ‖ℓMap pTilde - ℓMap p‖ ≤ (2 * L_lr / m₀) * e := by
    calc
      ‖ℓMap pTilde - ℓMap p‖ ≤ L_lr * EuclideanSpace.l1Norm (pTilde - p) := hLip pTilde hpTilde p hp
      _ = EuclideanSpace.l1Norm (pTilde - p) * L_lr := mul_comm _ _
      _ ≤ (2 * e / m₀) * L_lr := mul_le_mul hp_err le_rfl hL_lr h2e_div
      _ = (2 * L_lr / m₀) * e := by ring
  calc
    ‖ℓMap pTilde - target‖
        = ‖(ℓMap pTilde - ℓMap p) + (ℓMap p - target)‖ := by congr 1; abel
    _ ≤ ‖ℓMap pTilde - ℓMap p‖ + ‖ℓMap p - target‖ := norm_add_le _ _
    _ ≤ (2 * L_lr / m₀) * e + δ₀ := add_le_add hlr hδ₀

/-- End-to-end semantic-to-posterior error budget joining `finite_lexical_approximation` with
`stable_nonlinear_recovery` for any selected log-ratio coordinate map `ℓMap` that is
$L_{\mathrm{lr}}$-Lipschitz from $\ell_1$ to $\ell_2$ on `S`: bounds `‖ℓHat - ℓStar‖` by
`2 * ((2 * L_lr / m₀) * (semanticApproxError + scoreApproxError) + δ₀) / c_u`. -/
theorem combined_semantic_posterior_error_budget {𝒞 ℛ 𝒳 E F : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (ℓMap : EuclideanSpace ℝ 𝒳 → F)
    (Q QTilde : ProbabilityTheory.Kernel 𝒞 ℛ) [ProbabilityTheory.IsMarkovKernel Q]
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B_cells : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B_cells x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c < m₀)
    (S : Set (EuclideanSpace ℝ 𝒳))
    (hp : lexicalComposition Q φ c ∈ S)
    (hpTilde : scoredLexicalComposition QTilde B_cells c ∈ S)
    {L_lr : ℝ} (hL_lr : 0 ≤ L_lr)
    (hLip : ∀ a ∈ S, ∀ b ∈ S, ‖ℓMap a - ℓMap b‖ ≤ L_lr * EuclideanSpace.l1Norm (a - b))
    (L : Set E) (h : E → F)
    {c_u δ₀ : ℝ} (hc_u : 0 < c_u) (hmod : HasLowerObservabilityModulus L h c_u)
    {ℓStar ℓHat : E} (hℓStar : ℓStar ∈ L)
    (hδ₀ : ‖ℓMap (lexicalComposition Q φ c) - h ℓStar‖ ≤ δ₀)
    (hmin : IsArgMinResidualOn L h (ℓMap (scoredLexicalComposition QTilde B_cells c)) ℓHat) :
    ‖ℓHat - ℓStar‖ ≤
      2 * ((2 * L_lr / m₀) *
        (semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c) + δ₀) / c_u :=
  stable_nonlinear_recovery L h hc_u hmod hℓStar
    (selectedLogRatio_sub_target_le ℓMap hp hpTilde hL_lr hLip hm₀
      (add_nonneg (semanticApproxError_nonneg Q φ B_cells c)
        (scoreApproxError_nonneg Q QTilde B_cells c))
      (finite_lexical_approximation Q QTilde φ hφ B_cells hB_meas c hm₀ hM he)
      (h ℓStar) hδ₀)
    hmin

/-- Specialization of `combined_semantic_posterior_error_budget` to additive log-ratio coordinates
`logisticNormalLogRatio r` on `compactInteriorSimplex 𝒳 ε` (`0 < ε`). -/
theorem combined_semantic_posterior_error_budget_alr_on_compactInteriorSimplex {𝒞 ℛ 𝒳 E : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [DecidableEq 𝒳]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [NormedAddCommGroup E] (r : 𝒳)
    {ε : ℝ} (hε : 0 < ε)
    (Q QTilde : ProbabilityTheory.Kernel 𝒞 ℛ) [ProbabilityTheory.IsMarkovKernel Q]
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B_cells : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B_cells x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c < m₀)
    (hp : lexicalComposition Q φ c ∈ compactInteriorSimplex 𝒳 ε)
    (hpTilde : scoredLexicalComposition QTilde B_cells c ∈ compactInteriorSimplex 𝒳 ε)
    (L : Set E) (h : E → EuclideanSpace ℝ {i // i ≠ r})
    {c_u δ₀ : ℝ} (hc_u : 0 < c_u) (hmod : HasLowerObservabilityModulus L h c_u)
    {ℓStar ℓHat : E} (hℓStar : ℓStar ∈ L)
    (hδ₀ : ‖TauCeti.Probability.logisticNormalLogRatio r (lexicalComposition Q φ c) -
      h ℓStar‖ ≤ δ₀)
    (hmin : IsArgMinResidualOn L h
      (TauCeti.Probability.logisticNormalLogRatio r (scoredLexicalComposition QTilde B_cells c))
      ℓHat) :
    ‖ℓHat - ℓStar‖ ≤
      2 * ((2 * (Real.sqrt (2 * max 1 (Fintype.card 𝒳 - 1)) / ε) / m₀) *
        (semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c) + δ₀) / c_u :=
  combined_semantic_posterior_error_budget (TauCeti.Probability.logisticNormalLogRatio r)
    Q QTilde φ hφ B_cells hB_meas c hm₀ hM he (compactInteriorSimplex 𝒳 ε) hp hpTilde
    (div_nonneg (Real.sqrt_nonneg _) hε.le)
    (fun _ ha _ hb ↦ lipschitz_logisticNormalLogRatio_on_compactInteriorSimplex r hε ha hb)
    L h hc_u hmod hℓStar hδ₀ hmin

/-- Specialization of `combined_semantic_posterior_error_budget` to isometric log-ratio coordinates
`ilrCoord V` on `compactInteriorSimplex 𝒳 ε` (`0 < ε`). -/
theorem combined_semantic_posterior_error_budget_ilr_on_compactInteriorSimplex
    {𝒞 ℛ 𝒳 ι E : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [NormedAddCommGroup E]
    {V : Matrix 𝒳 ι ℝ} (hV : IsOrthonormalContrastMatrix V)
    (hcard : Fintype.card ι + 1 = Fintype.card 𝒳)
    {ε : ℝ} (hε : 0 < ε)
    (Q QTilde : ProbabilityTheory.Kernel 𝒞 ℛ) [ProbabilityTheory.IsMarkovKernel Q]
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B_cells : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B_cells x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c < m₀)
    (hp : lexicalComposition Q φ c ∈ compactInteriorSimplex 𝒳 ε)
    (hpTilde : scoredLexicalComposition QTilde B_cells c ∈ compactInteriorSimplex 𝒳 ε)
    (L : Set E) (h : E → EuclideanSpace ℝ ι)
    {c_u δ₀ : ℝ} (hc_u : 0 < c_u) (hmod : HasLowerObservabilityModulus L h c_u)
    {ℓStar ℓHat : E} (hℓStar : ℓStar ∈ L)
    (hδ₀ : ‖ilrCoord V (lexicalComposition Q φ c) - h ℓStar‖ ≤ δ₀)
    (hmin : IsArgMinResidualOn L h
      (ilrCoord V (scoredLexicalComposition QTilde B_cells c)) ℓHat) :
    ‖ℓHat - ℓStar‖ ≤
      2 * ((2 * (1 / ε) / m₀) *
        (semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c) + δ₀) / c_u :=
  combined_semantic_posterior_error_budget (ilrCoord V)
    Q QTilde φ hφ B_cells hB_meas c hm₀ hM he (compactInteriorSimplex 𝒳 ε) hp hpTilde
    (div_nonneg zero_le_one hε.le)
    (fun _ ha _ hb ↦ lipschitz_ilrCoord_on_compactInteriorSimplex hV hcard hε ha hb)
    L h hc_u hmod hℓStar hδ₀ hmin

/-! ### Affine semantic-to-posterior error budgets -/

/-- End-to-end affine semantic-to-posterior error budget for the oracle Moore--Penrose inverse:
joins `finite_lexical_approximation` with `oracleAffineInverse_error_le` for any selected
$\ell_1$-Lipschitz log-ratio coordinate map `ℓMap`. -/
theorem affine_semantic_posterior_error_budget {𝒞 ℛ 𝒳 E F : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (ℓMap : EuclideanSpace ℝ 𝒳 → F)
    (Q QTilde : ProbabilityTheory.Kernel 𝒞 ℛ) [ProbabilityTheory.IsMarkovKernel Q]
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B_cells : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B_cells x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c < m₀)
    (S : Set (EuclideanSpace ℝ 𝒳))
    (hp : lexicalComposition Q φ c ∈ S)
    (hpTilde : scoredLexicalComposition QTilde B_cells c ∈ S)
    {L_lr : ℝ} (hL_lr : 0 ≤ L_lr)
    (hLip : ∀ a ∈ S, ∀ b ∈ S, ‖ℓMap a - ℓMap b‖ ≤ L_lr * EuclideanSpace.l1Norm (a - b))
    (B : E →L[ℝ] F) (hB : Function.Injective B) (d : F)
    {ℓStar : E} {δ₀ : ℝ}
    (hδ₀ : ‖ℓMap (lexicalComposition Q φ c) - affineForwardMap B d ℓStar‖ ≤ δ₀) :
    ‖oracleAffineInverse B d (ℓMap (scoredLexicalComposition QTilde B_cells c)) - ℓStar‖ ≤
      ((2 * L_lr / m₀) *
        (semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c) + δ₀) /
        B.smallestNonzeroSingularValue :=
  oracleAffineInverse_error_le B hB d
    (selectedLogRatio_sub_target_le ℓMap hp hpTilde hL_lr hLip hm₀
      (add_nonneg (semanticApproxError_nonneg Q φ B_cells c)
        (scoreApproxError_nonneg Q QTilde B_cells c))
      (finite_lexical_approximation Q QTilde φ hφ B_cells hB_meas c hm₀ hM he)
      (affineForwardMap B d ℓStar) hδ₀)

/-- End-to-end convex-constrained affine semantic-to-posterior error budget joining
`finite_lexical_approximation` with `convex_constrained_affine_recovery` for any selected
$\ell_1$-Lipschitz log-ratio coordinate map `ℓMap`. -/
theorem convex_constrained_affine_semantic_posterior_error_budget {𝒞 ℛ 𝒳 E F : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (ℓMap : EuclideanSpace ℝ 𝒳 → F)
    (Q QTilde : ProbabilityTheory.Kernel 𝒞 ℛ) [ProbabilityTheory.IsMarkovKernel Q]
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (B_cells : 𝒳 → Set ℛ) (hB_meas : ∀ x, MeasurableSet (B_cells x)) (c : 𝒞)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (he : semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c < m₀)
    (S : Set (EuclideanSpace ℝ 𝒳))
    (hp : lexicalComposition Q φ c ∈ S)
    (hpTilde : scoredLexicalComposition QTilde B_cells c ∈ S)
    {L_lr : ℝ} (hL_lr : 0 ≤ L_lr)
    (hLip : ∀ a ∈ S, ∀ b ∈ S, ‖ℓMap a - ℓMap b‖ ≤ L_lr * EuclideanSpace.l1Norm (a - b))
    (L : Set E) (hL_conv : Convex ℝ L)
    (B : E →L[ℝ] F) (hB : Function.Injective B) (d : F)
    {ℓStar ℓHat : E} {δ₀ : ℝ} (hℓStar : ℓStar ∈ L)
    (hδ₀ : ‖ℓMap (lexicalComposition Q φ c) - affineForwardMap B d ℓStar‖ ≤ δ₀)
    (hmin : IsArgMinResidualOn L (affineForwardMap B d)
      (ℓMap (scoredLexicalComposition QTilde B_cells c)) ℓHat) :
    ‖ℓHat - ℓStar‖ ≤
      ((2 * L_lr / m₀) *
        (semanticApproxError Q φ B_cells c + scoreApproxError Q QTilde B_cells c) + δ₀) /
        B.smallestNonzeroSingularValue :=
  convex_constrained_affine_recovery hL_conv B hB d hℓStar
    (selectedLogRatio_sub_target_le ℓMap hp hpTilde hL_lr hLip hm₀
      (add_nonneg (semanticApproxError_nonneg Q φ B_cells c)
        (scoreApproxError_nonneg Q QTilde B_cells c))
      (finite_lexical_approximation Q QTilde φ hφ B_cells hB_meas c hm₀ hM he)
      (affineForwardMap B d ℓStar) hδ₀)
    hmin

/-! ### Concrete three-state joint non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def witnessWQ : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ match i with
    | 0 => 2 / 5
    | 1 => 1 / 5
    | 2 => 1 / 5
    | 3 => 1 / 5

private noncomputable def witnessWQTilde : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ match i with
    | 0 => 3 / 10
    | 1 => 1 / 4
    | 2 => 1 / 5
    | 3 => 1 / 4

private def witnessPhi : Fin 4 → Option (Fin 3)
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => none

private def witnessBCells : Fin 3 → Set (Fin 4)
  | 0 => {0, 3}
  | 1 => {1}
  | 2 => {2}

private noncomputable def witnessContrastMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  fun x j ↦ match x, j with
    | 0, 0 => 1 / Real.sqrt 2
    | 1, 0 => -1 / Real.sqrt 2
    | 2, 0 => 0
    | 0, 1 => 1 / Real.sqrt 6
    | 1, 1 => 1 / Real.sqrt 6
    | 2, 1 => -2 / Real.sqrt 6

/-- Joint non-vacuity witness on a 3-state model (`Fin 3`) with a 4-token continuation space
(`Fin 4`, containing one unexpressed continuation): simultaneously inhabits all hypotheses of the
finite semantic approximation, presentation stability, ALR and ILR log-ratio geometry, and affine
inverse recovery theorems with strictly partial expressed mass (`4 / 5`), strictly positive
semantic and scoring errors, an explicit $3 \times 2$ Helmert orthonormal contrast matrix, and
strictly positive smallest nonzero singular value. -/
theorem exists_finThree_semantic_calibration_witness :
    ∃ (Q QTilde : ProbabilityTheory.Kernel Unit (Fin 4))
      (_ : ProbabilityTheory.IsMarkovKernel Q)
      (_ : ProbabilityTheory.IsMarkovKernel QTilde)
      (φ : Fin 4 → Option (Fin 3))
      (B_cells : Fin 3 → Set (Fin 4))
      (V : Matrix (Fin 3) (Fin 2) ℝ)
      (B : EuclideanSpace ℝ {i : Fin 3 // i ≠ (2 : Fin 3)} →L[ℝ]
        EuclideanSpace ℝ {i : Fin 3 // i ≠ (2 : Fin 3)}),
      0 < expressedMass Q φ () ∧
      expressedMass Q φ () < 1 ∧
      0 < semanticApproxError Q φ B_cells () ∧
      0 < scoreApproxError Q QTilde B_cells () ∧
      semanticApproxError Q φ B_cells () + scoreApproxError Q QTilde B_cells () <
        expressedMass Q φ () ∧
      lexicalComposition Q φ () ∈ compactInteriorSimplex (Fin 3) (1 / 5) ∧
      scoredLexicalComposition QTilde B_cells () ∈ compactInteriorSimplex (Fin 3) (1 / 5) ∧
      IsOrthonormalContrastMatrix V ∧
      Function.Injective B ∧
      0 < B.smallestNonzeroSingularValue := by
  classical
  have hwQ_nn : ∀ i, 0 ≤ witnessWQ i := fun i ↦ by fin_cases i <;> norm_num [witnessWQ]
  have hwQ_sum : ∑ i : Fin 4, witnessWQ i = 1 := by
    rw [Fin.sum_univ_four]
    norm_num [witnessWQ]
  have hwQT_nn : ∀ i, 0 ≤ witnessWQTilde i := fun i ↦ by
    fin_cases i <;> norm_num [witnessWQTilde]
  have hwQT_sum : ∑ i : Fin 4, witnessWQTilde i = 1 := by
    rw [Fin.sum_univ_four]
    norm_num [witnessWQTilde]
  have hprobQ : MeasureTheory.IsProbabilityMeasure (simplexMeasure witnessWQ) :=
    isProbabilityMeasure_simplexMeasure ((Optimization.mem_stdSimplex_iff).mpr ⟨hwQ_nn, hwQ_sum⟩)
  have hprobQT : MeasureTheory.IsProbabilityMeasure (simplexMeasure witnessWQTilde) :=
    isProbabilityMeasure_simplexMeasure
      ((Optimization.mem_stdSimplex_iff).mpr ⟨hwQT_nn, hwQT_sum⟩)
  let Q : ProbabilityTheory.Kernel Unit (Fin 4) :=
    ProbabilityTheory.Kernel.const Unit (simplexMeasure witnessWQ)
  let QTilde : ProbabilityTheory.Kernel Unit (Fin 4) :=
    ProbabilityTheory.Kernel.const Unit (simplexMeasure witnessWQTilde)
  let B : EuclideanSpace ℝ {i : Fin 3 // i ≠ (2 : Fin 3)} →L[ℝ]
      EuclideanSpace ℝ {i : Fin 3 // i ≠ (2 : Fin 3)} :=
    ContinuousLinearMap.id ℝ _
  have hstate : ∀ x : Fin 3, stateMass Q witnessPhi () x =
      match x with | 0 => 2 / 5 | 1 => 1 / 5 | 2 => 1 / 5 := by
    intro x
    rw [stateMass_def, ProbabilityTheory.Kernel.const_apply, ← MeasureTheory.measureReal_def,
      simplexMeasure_real_apply_of_nonneg hwQ_nn]
    simp_rw [Set.indicator_apply]
    rw [Fin.sum_univ_four]
    fin_cases x <;> simp [witnessPhi, witnessWQ]
  have hexp : expressedMass Q witnessPhi () = 4 / 5 := by
    rw [expressedMass_def, Fin.sum_univ_three, hstate 0, hstate 1, hstate 2]
    norm_num
  have hsem : semanticApproxError Q witnessPhi witnessBCells () = 1 / 5 := by
    rw [semanticApproxError_def, Fin.sum_univ_three]
    have hcell (x : Fin 3) :
        ((Q ()) (symmDiff (idealSemanticCell witnessPhi x) (witnessBCells x))).toReal =
          ∑ i : Fin 4,
            if i ∈ symmDiff (idealSemanticCell witnessPhi x) (witnessBCells x)
            then witnessWQ i else 0 := by
      rw [ProbabilityTheory.Kernel.const_apply, ← MeasureTheory.measureReal_def,
        simplexMeasure_real_apply_of_nonneg hwQ_nn]
      simp_rw [Set.indicator_apply]
    rw [hcell 0, hcell 1, hcell 2]
    simp [Fin.sum_univ_four, idealSemanticCell_def, witnessPhi, witnessBCells, witnessWQ,
      Set.mem_symmDiff]
  have hscore : scoreApproxError Q QTilde witnessBCells () = 1 / 10 := by
    rw [scoreApproxError_def, Fin.sum_univ_three]
    have hcell (x : Fin 3) :
        |((Q ()) (witnessBCells x)).toReal - ((QTilde ()) (witnessBCells x)).toReal| =
          |(∑ i : Fin 4, if i ∈ witnessBCells x then witnessWQ i else 0) -
            (∑ i : Fin 4, if i ∈ witnessBCells x then witnessWQTilde i else 0)| := by
      rw [ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.const_apply,
        ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
        simplexMeasure_real_apply_of_nonneg hwQ_nn, simplexMeasure_real_apply_of_nonneg hwQT_nn]
      simp_rw [Set.indicator_apply]
    rw [hcell 0, hcell 1, hcell 2]
    simp [Fin.sum_univ_four, witnessBCells, witnessWQ, witnessWQTilde]
    norm_num
  have hsstate : ∀ x : Fin 3, scoredStateMass QTilde witnessBCells () x =
      match x with | 0 => 11 / 20 | 1 => 1 / 4 | 2 => 1 / 5 := by
    intro x
    rw [scoredStateMass_def, ProbabilityTheory.Kernel.const_apply, ← MeasureTheory.measureReal_def,
      simplexMeasure_real_apply_of_nonneg hwQT_nn]
    simp_rw [Set.indicator_apply]
    rw [Fin.sum_univ_four]
    fin_cases x <;> simp [witnessBCells, witnessWQTilde]; norm_num
  have hsexp : scoredExpressedMass QTilde witnessBCells () = 1 := by
    rw [scoredExpressedMass_def, Fin.sum_univ_three, hsstate 0, hsstate 1, hsstate 2]
    norm_num
  have hp_mem :
      lexicalComposition Q witnessPhi () ∈ compactInteriorSimplex (Fin 3) (1 / 5) := by
    rw [mem_compactInteriorSimplex_iff, mem_openSimplex_iff]
    have hpos_exp : () ∈ posExpressedDomain Q witnessPhi := by
      rw [mem_posExpressedDomain_iff, hexp]
      norm_num
    refine ⟨⟨fun x ↦ ?_, sum_lexicalComposition Q witnessPhi hpos_exp⟩, fun x ↦ ?_⟩
    · rw [lexicalComposition_apply, hexp]
      fin_cases x <;> simp [hstate]
    · rw [lexicalComposition_apply, hexp]
      fin_cases x <;> simp [hstate] <;> norm_num
  have hpT_mem :
      scoredLexicalComposition QTilde witnessBCells () ∈
        compactInteriorSimplex (Fin 3) (1 / 5) := by
    rw [mem_compactInteriorSimplex_iff, mem_openSimplex_iff]
    have hpos_sexp : 0 < scoredExpressedMass QTilde witnessBCells () := by
      rw [hsexp]
      norm_num
    refine ⟨⟨fun x ↦ ?_, sum_scoredLexicalComposition QTilde witnessBCells () hpos_sexp⟩,
      fun x ↦ ?_⟩
    · rw [scoredLexicalComposition_apply, hsexp]
      fin_cases x <;> simp [hsstate]
    · rw [scoredLexicalComposition_apply, hsexp]
      fin_cases x <;> simp [hsstate] <;> norm_num
  have hV : IsOrthonormalContrastMatrix witnessContrastMatrix := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [isOrthonormalContrastMatrix_iff]
    refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_three]
      fin_cases j <;> fin_cases k <;> simp [witnessContrastMatrix]
      · field_simp; rw [hsq2]; norm_num
      · ring
      · ring
      · field_simp; rw [hsq6]; norm_num
    · rw [Fin.sum_univ_three]
      fin_cases j <;> simp [witnessContrastMatrix] <;> ring
  have hB_inj : Function.Injective B := Function.injective_id
  have hnt : Nontrivial {i : Fin 3 // i ≠ (2 : Fin 3)} :=
    ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  have hB_pos : 0 < B.smallestNonzeroSingularValue :=
    smallestNonzeroSingularValue_pos_of_injective B hB_inj
  refine ⟨Q, QTilde, ⟨fun _ ↦ hprobQ⟩, ⟨fun _ ↦ hprobQT⟩, witnessPhi, witnessBCells,
    witnessContrastMatrix, B, ?_, ?_, ?_, ?_, ?_, hp_mem, hpT_mem, hV, hB_inj, hB_pos⟩
  · rw [hexp]; norm_num
  · rw [hexp]; norm_num
  · rw [hsem]; norm_num
  · rw [hscore]; norm_num
  · rw [hexp, hsem, hscore]; norm_num

/-- Sharpness witness for affine observability: a non-injective linear operator on
`EuclideanSpace ℝ (Fin 2)` has zero smallest nonzero singular value and fails to satisfy
`HasLowerObservabilityModulus` for any positive modulus `c > 0`. -/
theorem affine_observability_sharpness_rank_deficient_witness :
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
    ¬ Function.Injective B ∧
      B.smallestNonzeroSingularValue = 0 ∧
      ∀ c : ℝ, 0 < c → ¬ HasLowerObservabilityModulus Set.univ (affineForwardMap B 0) c := by
  intro B
  refine ⟨fun hinj ↦ ?_, ContinuousLinearMap.smallestNonzeroSingularValue_zero, fun c hc hmod ↦ ?_⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (hinj (by simp [B] : B (EuclideanSpace.basisFun (Fin 2) ℝ 0) = B 0))
    simp at h0
  · have hle := hasLowerObservabilityModulus_iff.mp hmod
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) (Set.mem_univ _) 0 (Set.mem_univ _)
    simp [B, affineForwardMap_apply] at hle
    linarith

end Witnesses

end Papers.arxiv_2607_17447
