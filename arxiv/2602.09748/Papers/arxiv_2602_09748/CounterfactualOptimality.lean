module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, Dick den Hertog,
   Ilker Birbil, "Linear Model Extraction via Factual and Counterfactual Queries",
   arXiv:2602.09748 (v1), https://arxiv.org/abs/2602.09748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2602_09748.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Counterfactual Optimality, Single-Query Extraction, and Universal Directions

Formalization of Sections 4.2.1–4.2.2 (through Lemma 7 and Example 1) of Daan Otto, Jannis Kurtz,
Dick den Hertog, and Ilker Birbil, *Linear Model Extraction via Factual and Counterfactual
Queries* (`arXiv:2602.09748v2`), verified under standard Lean axioms:

1. **KKT and dual-norm optimality conditions**: proves exact distance characterization
   `isOptimalCF_iff_hyperplane_and_norm`, Lemma 4 (`optimality_conditions_cf`), and Corollary 6
   (`isOptimalCF_iff_dual_conditions`).
2. **Single-query extraction for differentiable norms**: proves Theorem 5
   (`cf_extract_hyperplane_differentiable`), exact classifier orientation from one off-hyperplane
   factual query (`orientHyperplane`, `linearClassifier_orientHyperplane_eq`,
   `cf_extract_classifier_differentiable`), and existence of an off-hyperplane coordinate
   perturbation `xF + e^i` (`exists_add_single_not_on_hyperplane`).
3. **Linear-system recovery and homogeneous `b = 0` reduction**: proves hyperplane recovery from
   `p` linearly independent points (`equivalentHyperplane_of_linearIndependent_points`) and Remark 1
   (`eq_zero_of_isOptimalCF_zero`, `homogeneousHyperplaneSubmodule`,
   `finrank_homogeneousHyperplaneSubmodule`,
   `equivalentHyperplane_of_homogeneousHyperplaneSubmodule`).
4. **Universal counterfactual directions, rescaling, and Example 1**: defines `cfStepSize`, proves
   Lemma 7 (`cf_direction_iff`), establishes signed direction rescaling
   (`isOptimalCF_rescale_signed`) with a planar `ℓ₁` counterexample
   (`counterexample_cf_rescale_opposite_sides`), and proves Example 1 vertex/corner directions and
   repaired explicit reconstructions (`lpSeminorm_one_single_coord_of_isOptimalCF`,
   `lpSeminorm_one_single_coord_same_sign_of_isOptimalCF`, `lpSeminorm_top_corner_of_isOptimalCF`,
   `lpSeminorm_top_corner_argmax_of_isOptimalCF`) together with planar counterexamples
   (`counterexample_example_l1_linf_reconstruction`).

## Main declarations

* `Papers.arxiv_2602_09748.isOptimalCF_iff_hyperplane_and_norm`,
  `Papers.arxiv_2602_09748.optimality_conditions_cf`,
  `Papers.arxiv_2602_09748.isOptimalCF_iff_dual_conditions`.
* `Papers.arxiv_2602_09748.cf_extract_hyperplane_differentiable`,
  `Papers.arxiv_2602_09748.orientHyperplane`,
  `Papers.arxiv_2602_09748.linearClassifier_orientHyperplane_eq`,
  `Papers.arxiv_2602_09748.cf_extract_classifier_differentiable`,
  `Papers.arxiv_2602_09748.exists_add_single_not_on_hyperplane`.
* `Papers.arxiv_2602_09748.equivalentHyperplane_of_linearIndependent_points`,
  `Papers.arxiv_2602_09748.homogeneousHyperplaneSubmodule`,
  `Papers.arxiv_2602_09748.finrank_homogeneousHyperplaneSubmodule`,
  `Papers.arxiv_2602_09748.equivalentHyperplane_of_homogeneousHyperplaneSubmodule`.
* `Papers.arxiv_2602_09748.cfStepSize`, `Papers.arxiv_2602_09748.cf_direction_iff`,
  `Papers.arxiv_2602_09748.isOptimalCF_rescale_signed`,
  `Papers.arxiv_2602_09748.isOptimalCF_rescale_same_side`,
  `Papers.arxiv_2602_09748.counterexample_cf_rescale_opposite_sides`,
  `Papers.arxiv_2602_09748.exists_lpSeminorm_one_vertex_cf_direction`,
  `Papers.arxiv_2602_09748.lpSeminorm_top_corner_cf_direction`,
  `Papers.arxiv_2602_09748.lpSeminorm_one_single_coord_of_isOptimalCF`,
  `Papers.arxiv_2602_09748.lpSeminorm_top_corner_of_isOptimalCF`,
  `Papers.arxiv_2602_09748.counterexample_example_l1_linf_reconstruction`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Section 4.2 (`preprint_version.tex:345-445`) and proofs (`preprint_version.tex:813-884`),
including Lemma 4, Theorem 5, Corollary 6, equation `\eqref{eq:syst_eq_CF}`
and Remark 1, Lemma 7, and Example 1.

## Formalization Notes

1. In Section 4.2 (`preprint_version.tex:425-432`), unsigned perturbation rescaling
   `xF₂ + (N₁ v₂ / N₁ v₁) • v₁` fails when `xF₁` and `xF₂` lie in opposite halfspaces
   (`counterexample_cf_rescale_opposite_sides`); multiplying by
   `factualQuery a b xF₁ * factualQuery a b xF₂` (`isOptimalCF_rescale_signed`) restores
   optimality everywhere.
2. In Example 1 (`\label{example:l1-linf}`, `preprint_version.tex:438-444`), both printed
   face-reconstruction formulas fail under the paper's standing assumptions
   (`counterexample_example_l1_linf_reconstruction`):
   - For `ℓ₁`, `xF + (∑ i, d_i) • e^{i₁}` cancels to `0` when coordinates of `d = xCF - xF` have
     mixed signs (which occurs whenever `a` has mixed-sign entries). Replacing `∑ i, d_i` by
     `sgn(d_{i₁}) * ‖d‖₁` (`lpSeminorm_one_single_coord_of_isOptimalCF`) is always optimal and
     matches `∑ i, d_i` when all `0 ≤ sgn(d_{i₁}) * d_i`.
   - For `ℓ_∞`, `xF + d_j • ∑_i sgn(d_i) e^i` reverses the step when `d_j < 0`. Replacing `d_j`
     by `‖d‖_∞ = |d_j|` and taking hypercube vertex signs `±1`
     (`lpSeminorm_top_corner_of_isOptimalCF`) is always optimal and matches `d_j` when `0 < d_j`.
-/

public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09748

variable {p : ℕ}

/-! ### 1. Exact Hyperplane Distance, Lemma 4, and Corollary 6 -/

private lemma factualQuery_mul_sub_eq_abs (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) :
    factualQuery a b xF * (⟪a, xF⟫_ℝ - b) = |b - ⟪a, xF⟫_ℝ| := by
  have hnonneg : 0 ≤ factualQuery a b xF * (⟪a, xF⟫_ℝ - b) := by
    simpa using mul_sub_nonneg_linearClassifier a b xF
  rw [← abs_of_nonneg hnonneg, abs_mul]; simp [abs_sub_comm]

private lemma sub_inner_eq_neg_factualQuery_mul_abs (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) :
    b - ⟪a, xF⟫_ℝ = -factualQuery a b xF * |b - ⟪a, xF⟫_ℝ| := by
  rw [← factualQuery_mul_sub_eq_abs]
  have hsq : factualQuery a b xF * factualQuery a b xF = 1 := by simp
  linear_combination -(b - ⟪a, xF⟫_ℝ) * hsq

private lemma abs_add_abs_le_dualInner_mul_of_mem_oppositeClosedRegion
    {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ oppositeClosedRegion a b xF) :
    |b - ⟪a, xF⟫_ℝ| + |⟪a, z⟫_ℝ - b| ≤ N₁.dualInner a * N₁ (z - xF) := by
  have hzq : 0 ≤ -factualQuery a b xF * (⟪a, z⟫_ℝ - b) := by
    linarith [mem_oppositeClosedRegion_iff.mp hz]
  have hz_abs : |⟪a, z⟫_ℝ - b| = -factualQuery a b xF * (⟪a, z⟫_ℝ - b) := by
    rw [← abs_of_nonneg hzq, abs_mul]; simp
  have hsum : |b - ⟪a, xF⟫_ℝ| + |⟪a, z⟫_ℝ - b| = -factualQuery a b xF * ⟪a, z - xF⟫_ℝ := by
    rw [← factualQuery_mul_sub_eq_abs, hz_abs, inner_sub_right]; ring
  have hle_abs : -factualQuery a b xF * ⟪a, z - xF⟫_ℝ ≤ |⟪a, z - xF⟫_ℝ| :=
    (le_abs_self _).trans (by rw [abs_mul]; simp)
  exact hsum ▸ hle_abs.trans (hN₁.abs_inner_le_dualInner_mul a (z - xF))

/-- Exact dual-norm distance characterization of counterfactual optimality: for `a ≠ 0` and a norm
`N₁`, `xCF` is an optimal counterfactual for `xF` if and only if `⟪a, xCF⟫_ℝ = b` and
`N₁ (xCF - xF) = |b - ⟪a, xF⟫_ℝ| / N₁.dualInner a`. -/
theorem isOptimalCF_iff_hyperplane_and_norm {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF xCF : EuclideanSpace ℝ (Fin p)} :
    IsOptimalCF a b N₁ xF xCF ↔
      ⟪a, xCF⟫_ℝ = b ∧ N₁ (xCF - xF) = |b - ⟪a, xF⟫_ℝ| / N₁.dualInner a := by
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  constructor
  · intro hCF
    obtain ⟨u, hu_le, hu_eq⟩ := hN₁.exists_mem_closedBall_inner_eq_dualInner a
    let t : ℝ := (b - ⟪a, xF⟫_ℝ) / N₁.dualInner a
    let z₀ : EuclideanSpace ℝ (Fin p) := xF + t • u
    have hz₀_inner : ⟪a, z₀⟫_ℝ = b := by
      simp only [z₀, t, inner_add_right, real_inner_smul_right, hu_eq]
      rw [div_mul_cancel₀ _ hd_pos.ne']; ring
    have hz₀_mem : z₀ ∈ oppositeClosedRegion a b xF := by
      rw [mem_oppositeClosedRegion_iff, hz₀_inner, sub_self, mul_zero]
    have hz₀_norm : N₁.dualInner a * N₁ (z₀ - xF) ≤ |b - ⟪a, xF⟫_ℝ| := by
      rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs]
      have habs_t : |t| = |b - ⟪a, xF⟫_ℝ| / N₁.dualInner a := by
        dsimp only [t]; rw [abs_div, abs_of_pos hd_pos]
      rw [habs_t]
      calc
        N₁.dualInner a * (|b - ⟪a, xF⟫_ℝ| / N₁.dualInner a * N₁ u)
          = |b - ⟪a, xF⟫_ℝ| * N₁ u := by field_simp [hd_pos.ne']
        _ ≤ |b - ⟪a, xF⟫_ℝ| * 1 := mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
        _ = |b - ⟪a, xF⟫_ℝ| := mul_one _
    have hlow :=
      abs_add_abs_le_dualInner_mul_of_mem_oppositeClosedRegion hN₁ hCF.mem_oppositeClosedRegion
    have hmin := mul_le_mul_of_nonneg_left (hCF.le hz₀_mem) hd_pos.le
    have habs_zero : |⟪a, xCF⟫_ℝ - b| = 0 := by linarith [abs_nonneg (⟪a, xCF⟫_ℝ - b)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp habs_zero), (eq_div_iff hd_pos.ne').mpr (by linarith)⟩
  · rintro ⟨hb_eq, hnorm_eq⟩
    refine isOptimalCF_iff.mpr ⟨by rw [mem_oppositeClosedRegion_iff, hb_eq, sub_self, mul_zero],
      fun z hz ↦ ?_⟩
    have hlow := abs_add_abs_le_dualInner_mul_of_mem_oppositeClosedRegion hN₁ hz
    have hprod : N₁.dualInner a * N₁ (xCF - xF) = |b - ⟪a, xF⟫_ℝ| := by
      rw [hnorm_eq, mul_div_cancel₀ _ hd_pos.ne']
    exact le_of_mul_le_mul_left (by linarith [abs_nonneg (⟪a, z⟫_ℝ - b)]) hd_pos

/-- KKT optimality conditions for counterfactual queries: when `xCF` is an optimal counterfactual
for `xF` with `xCF ≠ xF`, `xCF` lies on the decision hyperplane `⟪a, xCF⟫_ℝ = b` and `lam • a`
belongs to the subdifferential of `N₁` at `xCF - xF` for a nonzero multiplier `lam ≠ 0`. -/
theorem optimality_conditions_cf {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF xCF : EuclideanSpace ℝ (Fin p)} (hCF : IsOptimalCF a b N₁ xF xCF) (hne : xCF ≠ xF) :
    ⟪a, xCF⟫_ℝ = b ∧
      ∃ lam : ℝ, lam ≠ 0 ∧
        lam • a ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
          (fun x ↦ (N₁ x : EReal)) (xCF - xF) := by
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  obtain ⟨hb_eq, hnorm_eq⟩ := (isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hCF
  have hnorm_pos : 0 < N₁ (xCF - xF) := hN₁.pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hinner_eq : ⟪a, xCF - xF⟫_ℝ = b - ⟪a, xF⟫_ℝ := by rw [inner_sub_right, hb_eq]
  have hinner_ne : ⟪a, xCF - xF⟫_ℝ ≠ 0 := by
    rw [hinner_eq]; exact sub_ne_zero.mpr ((hCF.ne_self_iff hN₁).mp hne).symm
  let lam : ℝ := N₁ (xCF - xF) / ⟪a, xCF - xF⟫_ℝ
  have hlam_ne : lam ≠ 0 := div_ne_zero hnorm_pos.ne' hinner_ne
  refine ⟨hb_eq, lam, hlam_ne, (hN₁.mem_subdifferential_innerₗ_iff (xCF - xF) (lam • a)).mpr ?_⟩
  refine ⟨by rw [real_inner_smul_left]; exact div_mul_cancel₀ _ hinner_ne, ?_⟩
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  have habs_ne : |b - ⟪a, xF⟫_ℝ| ≠ 0 := abs_ne_zero.mpr (hinner_eq ▸ hinner_ne)
  have habs_lam : |lam| * N₁.dualInner a = 1 := by
    dsimp only [lam]; rw [abs_div, abs_of_pos hnorm_pos, hinner_eq, hnorm_eq]
    field_simp [hd_pos.ne', habs_ne]
  exact habs_lam.le

/-- General dual-norm optimality characterization for counterfactual queries: `xCF` is an optimal
counterfactual for `xF` under `N₁` if and only if `⟪a, xCF⟫_ℝ = b` and there exists `lam ≠ 0`
satisfying `lam * ⟪a, xCF - xF⟫_ℝ = N₁ (xCF - xF)` and `N₁.dualInner (lam • a) ≤ 1`. -/
theorem isOptimalCF_iff_dual_conditions {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF xCF : EuclideanSpace ℝ (Fin p)} :
    IsOptimalCF a b N₁ xF xCF ↔
      ∃ lam : ℝ, lam ≠ 0 ∧ ⟪a, xCF⟫_ℝ = b ∧
        lam * ⟪a, xCF - xF⟫_ℝ = N₁ (xCF - xF) ∧ N₁.dualInner (lam • a) ≤ 1 := by
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  constructor
  · intro hCF
    by_cases hne : xCF ≠ xF
    · obtain ⟨hb_eq, lam, hlam, hsub⟩ := optimality_conditions_cf ha hN₁ hCF hne
      obtain ⟨h1, h2⟩ := (hN₁.mem_subdifferential_innerₗ_iff (xCF - xF) (lam • a)).mp hsub
      rw [real_inner_smul_left] at h1; exact ⟨lam, hlam, hb_eq, h1, h2⟩
    · push Not at hne; subst hne
      have hb_eq : ⟪a, xCF⟫_ℝ = b := (hCF.eq_self_iff hN₁).mp rfl
      refine ⟨(N₁.dualInner a)⁻¹, inv_ne_zero hd_pos.ne', hb_eq, by simp, ?_⟩
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
        inv_mul_cancel₀ hd_pos.ne']
  · rintro ⟨lam, _, hb_eq, hlam_eq, hdual_le⟩
    rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁]; refine ⟨hb_eq, ?_⟩
    have hdual_abs : |lam| * N₁.dualInner a ≤ 1 := by
      simpa [map_smul_eq_mul, Real.norm_eq_abs] using hdual_le
    have h1 : N₁ (xCF - xF) ≤ |lam| * |b - ⟪a, xF⟫_ℝ| := by
      rw [← hlam_eq, inner_sub_right, hb_eq]
      exact (le_abs_self _).trans (abs_mul lam (b - ⟪a, xF⟫_ℝ)).le
    have hupper : N₁.dualInner a * N₁ (xCF - xF) ≤ |b - ⟪a, xF⟫_ℝ| := calc
      N₁.dualInner a * N₁ (xCF - xF)
        ≤ (|lam| * N₁.dualInner a) * |b - ⟪a, xF⟫_ℝ| := by
          nlinarith [mul_le_mul_of_nonneg_left h1 hd_pos.le]
      _ ≤ 1 * |b - ⟪a, xF⟫_ℝ| := mul_le_mul_of_nonneg_right hdual_abs (abs_nonneg _)
      _ = |b - ⟪a, xF⟫_ℝ| := one_mul _
    have hlower : |b - ⟪a, xF⟫_ℝ| ≤ N₁.dualInner a * N₁ (xCF - xF) := by
      simpa [inner_sub_right, hb_eq] using hN₁.abs_inner_le_dualInner_mul a (xCF - xF)
    exact (eq_div_iff hd_pos.ne').mpr (by linarith)

/-! ### 2. Differentiable-Norm Single-Query Extraction and Classifier Orientation -/

/-- For any differentiable norm `N₁`, a single counterfactual query at `xF` with `xCF ≠ xF`
recovers a hyperplane `(gradient N₁ (xCF - xF), ⟪gradient N₁ (xCF - xF), xCF⟫_ℝ)` equivalent to
`(a, b)`. -/
theorem cf_extract_hyperplane_differentiable {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hDiff : IsDifferentiableNorm N₁)
    {xF xCF : EuclideanSpace ℝ (Fin p)} (hCF : IsOptimalCF a b N₁ xF xCF) (hne : xCF ≠ xF) :
    let aHat := gradient N₁ (xCF - xF)
    let bHat := ⟪aHat, xCF⟫_ℝ
    EquivalentHyperplane a b aHat bHat := by
  obtain ⟨hb_eq, lam, hlam, hsub⟩ := optimality_conditions_cf ha hDiff.isNorm hCF hne
  have hgrad : lam • a = gradient N₁ (xCF - xF) :=
    (hDiff.mem_subdifferential_iff_eq_gradient (sub_ne_zero.mpr hne)).mp hsub
  dsimp only; rw [← hgrad, real_inner_smul_left, hb_eq]
  exact equivalentHyperplane_of_smul hlam a b

/-- Orients candidate hyperplane parameters `(aHat, bHat)` using the factual label `qFx₀` of a
single point `x₀` outside the hyperplane. -/
noncomputable def orientHyperplane (qFx₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin p)) (bHat : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) × ℝ :=
  ((qFx₀ * linearClassifier aHat bHat x₀) • aHat, (qFx₀ * linearClassifier aHat bHat x₀) * bHat)

theorem orientHyperplane_def (qFx₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin p)) (bHat : ℝ) :
    orientHyperplane qFx₀ aHat bHat = fun x₀ ↦
      ((qFx₀ * linearClassifier aHat bHat x₀) • aHat,
        (qFx₀ * linearClassifier aHat bHat x₀) * bHat) := by rfl

@[simp, grind =]
theorem orientHyperplane_apply (qFx₀ : ℝ) (aHat : EuclideanSpace ℝ (Fin p)) (bHat : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    orientHyperplane qFx₀ aHat bHat x₀ =
      ((qFx₀ * linearClassifier aHat bHat x₀) • aHat,
        (qFx₀ * linearClassifier aHat bHat x₀) * bHat) := by rfl

/-- Given `(aHat, bHat)` defining an equivalent hyperplane to `(a, b)` (`a ≠ 0`) and one point
`x₀` with `⟪aHat, x₀⟫_ℝ ≠ bHat`, orienting `(aHat, bHat)` via `factualQuery a b x₀` recovers the
exact binary classifier `linearClassifier a b` everywhere. -/
theorem linearClassifier_orientHyperplane_eq {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {aHat : EuclideanSpace ℝ (Fin p)} {bHat : ℝ} (hEq : EquivalentHyperplane a b aHat bHat)
    {x₀ : EuclideanSpace ℝ (Fin p)} (hx₀ : ⟪aHat, x₀⟫_ℝ ≠ bHat) :
    let oriented := orientHyperplane (factualQuery a b x₀) aHat bHat x₀
    ∀ x : EuclideanSpace ℝ (Fin p),
      linearClassifier oriented.1 oriented.2 x = linearClassifier a b x := by
  obtain ⟨c, hc, rfl, rfl⟩ := (equivalentHyperplane_iff_exists_smul ha).mp hEq
  dsimp only; intro x; simp only [orientHyperplane_apply, factualQuery_apply]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hx₀_ab : ⟪a, x₀⟫_ℝ ≠ b := fun heq ↦ hx₀ (by rw [real_inner_smul_left, heq])
    have hprod : linearClassifier a b x₀ * linearClassifier (c • a) (c * b) x₀ = -1 := by
      rcases lt_or_gt_of_ne hx₀_ab with hlt | hgt
      · rw [linearClassifier_eq_neg_one_iff.mpr hlt,
          linearClassifier_eq_one_iff.mpr (by rw [real_inner_smul_left]; nlinarith)]; ring
      · rw [linearClassifier_eq_one_iff.mpr hgt.le,
          linearClassifier_eq_neg_one_iff.mpr (by rw [real_inner_smul_left]; nlinarith)]; ring
    rw [hprod, smul_smul, ← mul_assoc]
    exact linearClassifier_smul_pos (by linarith : 0 < -1 * c) a b x
  · rw [linearClassifier_smul_pos hc_pos a b x₀, mul_self_linearClassifier, one_smul, one_mul]
    exact linearClassifier_smul_pos hc_pos a b x

/-- Combining one counterfactual query (`xCF ≠ xF`) under a differentiable norm with one factual
query at any point `x₀` off the recovered hyperplane recovers `linearClassifier a b` exactly. -/
theorem cf_extract_classifier_differentiable {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hDiff : IsDifferentiableNorm N₁)
    {xF xCF x₀ : EuclideanSpace ℝ (Fin p)} (hCF : IsOptimalCF a b N₁ xF xCF) (hne : xCF ≠ xF)
    (hx₀ : ⟪gradient N₁ (xCF - xF), x₀⟫_ℝ ≠ ⟪gradient N₁ (xCF - xF), xCF⟫_ℝ) :
    let aHat := gradient N₁ (xCF - xF)
    let bHat := ⟪aHat, xCF⟫_ℝ
    let oriented := orientHyperplane (factualQuery a b x₀) aHat bHat x₀
    ∀ x : EuclideanSpace ℝ (Fin p),
      linearClassifier oriented.1 oriented.2 x = linearClassifier a b x :=
  linearClassifier_orientHyperplane_eq ha
    (cf_extract_hyperplane_differentiable ha hDiff hCF hne) hx₀

/-- If `xF` lies on the hyperplane `⟪a, xF⟫_ℝ = b` (`a ≠ 0`), then at least one coordinate
perturbation `xF + EuclideanSpace.single i 1` (`i : Fin p`) lies strictly outside the
hyperplane. -/
theorem exists_add_single_not_on_hyperplane {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {xF : EuclideanSpace ℝ (Fin p)} (hxF : ⟪a, xF⟫_ℝ = b) :
    ∃ i : Fin p, ⟪a, xF + EuclideanSpace.single i 1⟫_ℝ ≠ b := by
  by_contra h_all; push Not at h_all; apply ha; ext i
  have hi := h_all i
  rw [inner_add_right, hxF, PiLp.inner_apply, Fintype.sum_eq_single i
    (fun j hj ↦ by simp [hj])] at hi
  simp at hi; simpa using hi

/-! ### 3. Linear-System Hyperplane Recovery and Remark 1 (`b = 0`) -/

/-- Any `p` linearly independent points `pts : Fin p → EuclideanSpace ℝ (Fin p)` determine a
unique vector `aHat` solving the normalized linear system `⟪aHat, pts i⟫_ℝ - 1 = 0` for all `i`. -/
theorem existsUnique_inner_sub_one_eq_zero_of_linearIndependent
    {pts : Fin p → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ pts) :
    ∃! aHat : EuclideanSpace ℝ (Fin p), ∀ i : Fin p, ⟪aHat, pts i⟫_ℝ - 1 = 0 := by
  let B : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    basisOfLinearIndependentOfCardEqFinrank' pts hli (by simp)
  have hB : ∀ i : Fin p, B i = pts i := fun i ↦ by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  let φ : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ := B.constr ℝ (fun _ : Fin p ↦ (1 : ℝ))
  let a₀ : EuclideanSpace ℝ (Fin p) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm φ.toContinuousLinearMap
  have ha₀ : ∀ i : Fin p, ⟪a₀, pts i⟫_ℝ = 1 := fun i ↦ by rw [← hB i]; simp [a₀, φ]
  refine ⟨a₀, fun i ↦ by linarith [ha₀ i], fun a₁ ha₁ ↦ ?_⟩
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).injective
  ext x; change ⟪a₁, x⟫_ℝ = ⟪a₀, x⟫_ℝ
  rw [← B.sum_repr x, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, hB i, sub_eq_zero.mp (ha₁ i), ha₀ i]

/-- Existence of a solution `aHat` to `⟪aHat, pts i⟫_ℝ - 1 = 0` (`i : Fin p`) for any `p`
linearly independent points `pts`. -/
theorem exists_inner_sub_one_eq_zero_of_linearIndependent
    {pts : Fin p → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ pts) :
    ∃ aHat : EuclideanSpace ℝ (Fin p), ∀ i : Fin p, ⟪aHat, pts i⟫_ℝ - 1 = 0 :=
  (existsUnique_inner_sub_one_eq_zero_of_linearIndependent hli).exists

/-- If `pts : Fin p → EuclideanSpace ℝ (Fin p)` is linearly independent on the hyperplane
`⟪a, x⟫_ℝ - b = 0` with `b ≠ 0`, then any pair `(aHat, bHat)` with `bHat ≠ 0` solving
`⟪aHat, pts i⟫_ℝ - bHat = 0` for all `i` defines an equivalent hyperplane. -/
theorem equivalentHyperplane_of_linearIndependent_points {a : EuclideanSpace ℝ (Fin p)}
    {b : ℝ} (hb : b ≠ 0) {pts : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ pts) (hpts : ∀ i : Fin p, ⟪a, pts i⟫_ℝ - b = 0)
    {aHat : EuclideanSpace ℝ (Fin p)} {bHat : ℝ} (hbHat : bHat ≠ 0)
    (hHat : ∀ i : Fin p, ⟪aHat, pts i⟫_ℝ - bHat = 0) :
    EquivalentHyperplane a b aHat bHat := by
  let B : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    basisOfLinearIndependentOfCardEqFinrank' pts hli (by simp)
  have hB : ∀ i : Fin p, B i = pts i := fun i ↦ by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  let c : ℝ := bHat / b
  have hc : c ≠ 0 := div_ne_zero hbHat hb
  have haHat : aHat = c • a := by
    apply sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    nth_rw 2 [← B.sum_repr (aHat - c • a)]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hB i,
      sub_eq_zero.mp (hHat i), sub_eq_zero.mp (hpts i)]
    dsimp only [c]; rw [div_mul_cancel₀ _ hb, sub_self, mul_zero]
  rw [haHat, show bHat = c * b by dsimp only [c]; rw [div_mul_cancel₀ _ hb]]
  exact equivalentHyperplane_of_smul hc a b

/-- If `0` is an optimal counterfactual of any factual point `xF` (`a ≠ 0`), then `b = 0`. -/
theorem eq_zero_of_isOptimalCF_zero {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF : EuclideanSpace ℝ (Fin p)} (hCF0 : IsOptimalCF a b N₁ xF 0) : b = 0 := by
  simpa using ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hCF0).1.symm

/-- Subspace `{aHat | ∀ i, ⟪aHat, pts i⟫_ℝ = 0}` of homogeneous hyperplane normals orthogonal to
a family of points `pts`. -/
def homogeneousHyperplaneSubmodule {ι : Type*}
    (pts : ι → EuclideanSpace ℝ (Fin p)) : Submodule ℝ (EuclideanSpace ℝ (Fin p)) where
  carrier := {aHat | ∀ i, ⟪aHat, pts i⟫_ℝ = 0}
  add_mem' ha₁ ha₂ i := by rw [inner_add_left, ha₁ i, ha₂ i, add_zero]
  zero_mem' i := inner_zero_left (pts i)
  smul_mem' c aHat ha₀ i := by rw [real_inner_smul_left, ha₀ i, mul_zero]

theorem homogeneousHyperplaneSubmodule_def {ι : Type*}
    (pts : ι → EuclideanSpace ℝ (Fin p)) :
    (homogeneousHyperplaneSubmodule pts : Set (EuclideanSpace ℝ (Fin p))) =
      {aHat | ∀ i, ⟪aHat, pts i⟫_ℝ = 0} := by rfl

@[simp, grind =]
theorem mem_homogeneousHyperplaneSubmodule_iff {ι : Type*}
    {pts : ι → EuclideanSpace ℝ (Fin p)} {aHat : EuclideanSpace ℝ (Fin p)} :
    aHat ∈ homogeneousHyperplaneSubmodule pts ↔ ∀ i, ⟪aHat, pts i⟫_ℝ = 0 := by rfl

private lemma homogeneousHyperplaneSubmodule_eq_orthogonal {ι : Type*}
    (pts : ι → EuclideanSpace ℝ (Fin p)) :
    homogeneousHyperplaneSubmodule pts = (Submodule.span ℝ (Set.range pts))ᗮ := by
  ext x; rw [mem_homogeneousHyperplaneSubmodule_iff, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    have hle : Submodule.span ℝ (Set.range pts) ≤
        LinearMap.ker (innerₗ (EuclideanSpace ℝ (Fin p)) x) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hx i
    rw [real_inner_comm]; exact hle hu
  · intro hx i
    rw [real_inner_comm]; exact hx (pts i) (Submodule.subset_span (Set.mem_range_self i))

private lemma finrank_homogeneousHyperplaneSubmodule_of_card {ι : Type*} [Fintype ι] [NeZero p]
    {pts : ι → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ pts)
    (hcard : Fintype.card ι = p - 1) :
    Module.finrank ℝ (homogeneousHyperplaneSubmodule pts) = 1 := by
  rw [homogeneousHyperplaneSubmodule_eq_orthogonal]
  have hp : 0 < p := NeZero.pos p
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range pts))
  rw [finrank_span_eq_card hli, hcard, finrank_euclideanSpace_fin] at hsum; omega

/-- For `p > 0` and `p - 1` linearly independent points `pts`, the homogeneous normal space
`homogeneousHyperplaneSubmodule pts` has dimension `1`. -/
theorem finrank_homogeneousHyperplaneSubmodule [NeZero p]
    {pts : Fin (p - 1) → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ pts) :
    Module.finrank ℝ (homogeneousHyperplaneSubmodule pts) = 1 :=
  finrank_homogeneousHyperplaneSubmodule_of_card hli (Fintype.card_fin (p - 1))

private lemma equivalentHyperplane_of_homogeneous_card {ι : Type*} [Fintype ι]
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ} (hb : b = 0)
    {pts : ι → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ pts)
    (hcard : Fintype.card ι = p - 1) (hpts : ∀ i : ι, ⟪a, pts i⟫_ℝ = 0)
    {aHat : EuclideanSpace ℝ (Fin p)}
    (haHat_mem : aHat ∈ homogeneousHyperplaneSubmodule pts) (haHat_ne : aHat ≠ 0) :
    EquivalentHyperplane a b aHat 0 := by
  have hp : NeZero p := ⟨(pos_dim_of_ne_zero ha).ne'⟩
  have hdim := finrank_homogeneousHyperplaneSubmodule_of_card hli hcard
  have hle : (ℝ ∙ a) ≤ homogeneousHyperplaneSubmodule pts :=
    (Submodule.span_singleton_le_iff_mem a _).mpr
      (mem_homogeneousHyperplaneSubmodule_iff.mpr hpts)
  have hspan_eq := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton ha, hdim])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ haHat_mem)
  have hc : c ≠ 0 := fun hc0 ↦ haHat_ne (by simp [hc0])
  subst hb; simpa using equivalentHyperplane_of_smul hc a 0

/-- Remark 1 (`b = 0` hyperplane extraction): when `b = 0` and
`pts : Fin (p - 1) → EuclideanSpace ℝ (Fin p)` consists of `p - 1` linearly independent points
with `⟪a, pts i⟫_ℝ = 0`, every nonzero `aHat` in `homogeneousHyperplaneSubmodule pts` yields an
equivalent hyperplane `(aHat, 0)`. -/
theorem equivalentHyperplane_of_homogeneousHyperplaneSubmodule
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ} (hb : b = 0)
    {pts : Fin (p - 1) → EuclideanSpace ℝ (Fin p)} (hli : LinearIndependent ℝ pts)
    (hpts : ∀ i : Fin (p - 1), ⟪a, pts i⟫_ℝ = 0) {aHat : EuclideanSpace ℝ (Fin p)}
    (haHat_mem : aHat ∈ homogeneousHyperplaneSubmodule pts) (haHat_ne : aHat ≠ 0) :
    EquivalentHyperplane a b aHat 0 :=
  equivalentHyperplane_of_homogeneous_card ha hb hli (Fintype.card_fin (p - 1)) hpts
    haHat_mem haHat_ne

/-! ### 4. Universal Counterfactual Direction (Lemma 7), Rescaling, and Example 1 -/

/-- Signed counterfactual step size `d_{xF} = (b - ⟪a, xF⟫_ℝ) / N₁.dualInner a`. -/
noncomputable def cfStepSize (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (xF : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (b - ⟪a, xF⟫_ℝ) / N₁.dualInner a

theorem cfStepSize_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    cfStepSize a b N₁ = fun xF ↦ (b - ⟪a, xF⟫_ℝ) / N₁.dualInner a := by rfl

@[simp, grind =]
theorem cfStepSize_apply (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (xF : EuclideanSpace ℝ (Fin p)) :
    cfStepSize a b N₁ xF = (b - ⟪a, xF⟫_ℝ) / N₁.dualInner a := by rfl

/-- Any dual-norm maximizer `v` (`N₁ v ≤ 1` and `⟪a, v⟫_ℝ = N₁.dualInner a`) generates an optimal
counterfactual `xF + cfStepSize a b N₁ xF • v` for every factual point `xF`. -/
theorem isOptimalCF_add_cfStepSize_smul {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {v : EuclideanSpace ℝ (Fin p)} (hv_norm : N₁ v ≤ 1) (hv_inner : ⟪a, v⟫_ℝ = N₁.dualInner a)
    (xF : EuclideanSpace ℝ (Fin p)) :
    IsOptimalCF a b N₁ xF (xF + cfStepSize a b N₁ xF • v) := by
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  have hv_eq_one : N₁ v = 1 := le_antisymm hv_norm
    (by have hcs := hN₁.inner_le_dualInner_mul a v; rw [hv_inner] at hcs; nlinarith)
  rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁]
  refine ⟨by rw [inner_add_right, real_inner_smul_right, cfStepSize_apply, hv_inner,
      div_mul_cancel₀ _ hd_pos.ne']; ring, ?_⟩
  rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, hv_eq_one, mul_one,
    cfStepSize_apply, abs_div, abs_of_pos hd_pos]

/-- Lemma 7 (Universal counterfactual direction): for any factual instance `xF` off the decision
hyperplane (`⟪a, xF⟫_ℝ ≠ b`), `xF + cfStepSize a b N₁ xF • v` is an optimal counterfactual if and
only if `N₁ v ≤ 1` and `⟪a, v⟫_ℝ = N₁.dualInner a`. -/
theorem cf_direction_iff {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF v : EuclideanSpace ℝ (Fin p)} (hxF : ⟪a, xF⟫_ℝ ≠ b) :
    IsOptimalCF a b N₁ xF (xF + cfStepSize a b N₁ xF • v) ↔
      N₁ v ≤ 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a := by
  refine ⟨fun hCF ↦ ?_, fun ⟨hv_le, hv_eq⟩ ↦ isOptimalCF_add_cfStepSize_smul ha hN₁ hv_le hv_eq xF⟩
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  have hsub_ne : b - ⟪a, xF⟫_ℝ ≠ 0 := sub_ne_zero.mpr hxF.symm
  obtain ⟨hb_eq, hnorm_eq⟩ := (isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hCF
  rw [inner_add_right, real_inner_smul_right, cfStepSize_apply] at hb_eq
  have hv_inner : ⟪a, v⟫_ℝ = N₁.dualInner a := by
    apply (div_eq_one_iff_eq hd_pos.ne').mp
    apply mul_left_cancel₀ hsub_ne
    linarith [show (b - ⟪a, xF⟫_ℝ) * (⟪a, v⟫_ℝ / N₁.dualInner a) =
      (b - ⟪a, xF⟫_ℝ) / N₁.dualInner a * ⟪a, v⟫_ℝ by ring]
  rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, cfStepSize_apply, abs_div,
    abs_of_pos hd_pos] at hnorm_eq
  have habs_pos : 0 < |b - ⟪a, xF⟫_ℝ| / N₁.dualInner a := div_pos (abs_pos.mpr hsub_ne) hd_pos
  exact ⟨(by nlinarith : N₁ v = 1).le, hv_inner⟩

/-- Signed perturbation rescaling: given optimal counterfactuals `xCF₁` of `xF₁` (`xCF₁ ≠ xF₁`)
and `xCF₂` of `xF₂`, rescaling `v₁ = xCF₁ - xF₁` by
`factualQuery a b xF₁ * factualQuery a b xF₂ * (N₁ (xCF₂ - xF₂) / N₁ (xCF₁ - xF₁))` always yields
an optimal counterfactual of `xF₂`. -/
theorem isOptimalCF_rescale_signed {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF₁ xCF₁ xF₂ xCF₂ : EuclideanSpace ℝ (Fin p)}
    (hCF₁ : IsOptimalCF a b N₁ xF₁ xCF₁) (hne₁ : xCF₁ ≠ xF₁)
    (hCF₂ : IsOptimalCF a b N₁ xF₂ xCF₂) :
    let v₁ := xCF₁ - xF₁
    let v₂ := xCF₂ - xF₂
    let s := factualQuery a b xF₁ * factualQuery a b xF₂
    IsOptimalCF a b N₁ xF₂ (xF₂ + (s * (N₁ v₂ / N₁ v₁)) • v₁) := by
  have hd_pos : 0 < N₁.dualInner a := hN₁.dualInner_isNorm.pos_of_ne_zero ha
  obtain ⟨hb₁, hnorm₁⟩ := (isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hCF₁
  obtain ⟨_, hnorm₂⟩ := (isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hCF₂
  have hv₁_pos : 0 < N₁ (xCF₁ - xF₁) := hN₁.pos_of_ne_zero (sub_ne_zero.mpr hne₁)
  have hv₁_nonneg : 0 ≤ N₁ (xCF₂ - xF₂) / N₁ (xCF₁ - xF₁) :=
    div_nonneg (apply_nonneg N₁ _) hv₁_pos.le
  dsimp only; rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁]
  refine ⟨?_, ?_⟩
  · have hinner₁ : ⟪a, xCF₁ - xF₁⟫_ℝ =
        -factualQuery a b xF₁ * (N₁.dualInner a * N₁ (xCF₁ - xF₁)) := by
      rw [inner_sub_right, hb₁, sub_inner_eq_neg_factualQuery_mul_abs a b xF₁, hnorm₁,
        mul_div_cancel₀ _ hd_pos.ne']
    have hsub₂ : b - ⟪a, xF₂⟫_ℝ =
        -factualQuery a b xF₂ * (N₁.dualInner a * N₁ (xCF₂ - xF₂)) := by
      rw [sub_inner_eq_neg_factualQuery_mul_abs a b xF₂, hnorm₂, mul_div_cancel₀ _ hd_pos.ne']
    have hq₁_sq : factualQuery a b xF₁ * factualQuery a b xF₁ = 1 := by simp
    have hdiv : N₁ (xCF₂ - xF₂) / N₁ (xCF₁ - xF₁) * N₁ (xCF₁ - xF₁) = N₁ (xCF₂ - xF₂) :=
      div_mul_cancel₀ _ hv₁_pos.ne'
    rw [inner_add_right, real_inner_smul_right, hinner₁]
    linear_combination -hsub₂ -
      factualQuery a b xF₂ * N₁.dualInner a * N₁ (xCF₂ - xF₂) * hq₁_sq -
      factualQuery a b xF₁ * factualQuery a b xF₁ * factualQuery a b xF₂ * N₁.dualInner a * hdiv
  · rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul]
    simp only [factualQuery_apply, abs_linearClassifier, one_mul, abs_of_nonneg hv₁_nonneg]
    rw [div_mul_cancel₀ _ hv₁_pos.ne', hnorm₂]

/-- Same-halfspace perturbation rescaling: when `factualQuery a b xF₁ = factualQuery a b xF₂`,
the unsigned rescaled point `xF₂ + (N₁ (xCF₂ - xF₂) / N₁ (xCF₁ - xF₁)) • (xCF₁ - xF₁)` is an
optimal counterfactual of `xF₂`. -/
theorem isOptimalCF_rescale_same_side {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF₁ xCF₁ xF₂ xCF₂ : EuclideanSpace ℝ (Fin p)}
    (hCF₁ : IsOptimalCF a b N₁ xF₁ xCF₁) (hne₁ : xCF₁ ≠ xF₁)
    (hCF₂ : IsOptimalCF a b N₁ xF₂ xCF₂)
    (hside : factualQuery a b xF₁ = factualQuery a b xF₂) :
    IsOptimalCF a b N₁ xF₂
      (xF₂ + (N₁ (xCF₂ - xF₂) / N₁ (xCF₁ - xF₁)) • (xCF₁ - xF₁)) := by
  have h := isOptimalCF_rescale_signed ha hN₁ hCF₁ hne₁ hCF₂
  dsimp only at h
  have hprod : factualQuery a b xF₁ * factualQuery a b xF₂ = 1 := by rw [hside]; simp
  rwa [hprod, one_mul] at h

private lemma dualInner_lpSeminorm_one_ones_fin2 :
    (EuclideanSpace.lpSeminorm (Fin 2) 1).dualInner !₂[(1 : ℝ), 1] = 1 := by
  rw [EuclideanSpace.dualInner_lpSeminorm_one]
  apply le_antisymm
  · rw [EuclideanSpace.lpSeminorm_top_apply]; refine ciSup_le fun i ↦ ?_; fin_cases i <;> norm_num
  · simpa [EuclideanSpace.lpSeminorm_apply, Real.norm_eq_abs] using PiLp.norm_apply_le
      (WithLp.toLp ∞ (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)).ofLp) (0 : Fin 2)

/-- Planar `ℓ₁` counterexample showing that unsigned perturbation rescaling
`xF₂ + (N₁ v₂ / N₁ v₁) • v₁` fails when `xF₁` and `xF₂` lie on opposite sides of `x₁ + x₂ = 0`. -/
theorem counterexample_cf_rescale_opposite_sides :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    let b : ℝ := 0
    let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpSeminorm (Fin 2) 1
    let xF₁ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let xCF₁ : EuclideanSpace ℝ (Fin 2) := 0
    let xF₂ : EuclideanSpace ℝ (Fin 2) := !₂[(-2 : ℝ), 0]
    let xCF₂ : EuclideanSpace ℝ (Fin 2) := !₂[(-2 : ℝ), 2]
    let v₁ := xCF₁ - xF₁; let v₂ := xCF₂ - xF₂
    a ≠ 0 ∧ N₁.IsNorm ∧ IsOptimalCF a b N₁ xF₁ xCF₁ ∧ IsOptimalCF a b N₁ xF₂ xCF₂ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ xF₂ + (N₁ v₂ / N₁ v₁) • v₁ = !₂[(-4 : ℝ), 0] ∧
      ¬ IsOptimalCF a b N₁ xF₂ (xF₂ + (N₁ v₂ / N₁ v₁) • v₁) := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.lpSeminorm (Fin 2) 1
  have ha : a ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
  have hdual_a : N₁.dualInner a = 1 := dualInner_lpSeminorm_one_ones_fin2
  have hCF₁ : IsOptimalCF a 0 N₁ !₂[(2 : ℝ), 0] 0 := by
    rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual_a]; refine ⟨by simp, ?_⟩; dsimp only [N₁]
    rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [a]
  have hCF₂ : IsOptimalCF a 0 N₁ !₂[(-2 : ℝ), 0] !₂[(-2 : ℝ), 2] := by
    rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual_a]; refine ⟨?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
    · dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two,
        PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a]
  have hv₁_norm : N₁ ((0 : EuclideanSpace ℝ (Fin 2)) - !₂[(2 : ℝ), 0]) = 2 := by
    dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num
  have hv₂_norm : N₁ (!₂[(-2 : ℝ), 2] - !₂[(-2 : ℝ), 0]) = 2 := by
    dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num
  have hv₁₂_ne : ((0 : EuclideanSpace ℝ (Fin 2)) - !₂[(2 : ℝ), 0]) ≠
      (!₂[(-2 : ℝ), 2] - !₂[(-2 : ℝ), 0]) := fun h ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num at hval
  have hv₁_ne : ((0 : EuclideanSpace ℝ (Fin 2)) - !₂[(2 : ℝ), 0]) ≠ 0 := fun h ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num at hval
  have hv₂_ne : (!₂[(-2 : ℝ), 2] - !₂[(-2 : ℝ), 0]) ≠ 0 := fun h ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h) 1; norm_num at hval
  have hpt : !₂[(-2 : ℝ), 0] + (N₁ (!₂[(-2 : ℝ), 2] - !₂[(-2 : ℝ), 0]) /
      N₁ ((0 : EuclideanSpace ℝ (Fin 2)) - !₂[(2 : ℝ), 0])) •
      ((0 : EuclideanSpace ℝ (Fin 2)) - !₂[(2 : ℝ), 0]) = !₂[(-4 : ℝ), 0] := by
    rw [hv₁_norm, hv₂_norm]; ext i; fin_cases i <;> norm_num
  have hnot_opt : ¬ IsOptimalCF a 0 N₁ !₂[(-2 : ℝ), 0] !₂[(-4 : ℝ), 0] := fun hopt ↦ by
    have hb_eq := ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hopt).1
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hb_eq; norm_num [a] at hb_eq
  exact ⟨ha, hN₁, hCF₁, hCF₂, hv₁₂_ne, hv₁_ne, hv₂_ne, hpt, hpt.symm ▸ hnot_opt⟩

/-- Example 1 (`ℓ₁` norm): for any `a ≠ 0`, there exist a coordinate index `j₀ : Fin p` and a
sign `s ∈ ({-1, 1} : Set ℝ)` such that `v = s • EuclideanSpace.single j₀ 1` is a unit `ℓ₁`
vertex maximizing `⟪a, v⟫_ℝ = (lpSeminorm (Fin p) 1).dualInner a`, yielding a single-coordinate
optimal counterfactual for every factual instance `xF`. -/
theorem exists_lpSeminorm_one_vertex_cf_direction {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    (b : ℝ) :
    let N₁ := EuclideanSpace.lpSeminorm (Fin p) 1
    ∃ j₀ : Fin p, ∃ s ∈ ({-1, 1} : Set ℝ),
      let v : EuclideanSpace ℝ (Fin p) := s • EuclideanSpace.single j₀ 1
      N₁ v = 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a ∧
        ∀ xF : EuclideanSpace ℝ (Fin p),
          IsOptimalCF a b N₁ xF (xF + cfStepSize a b N₁ xF • v) ∧
            ∀ i : Fin p, i ≠ j₀ →
              (xF + cfStepSize a b N₁ xF • v).ofLp i = xF.ofLp i := by
  have hp : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (pos_dim_of_ne_zero ha)
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin p ↦ |a.ofLp j|)
    Finset.univ_nonempty
  let s : ℝ := if 0 ≤ a.ofLp j₀ then 1 else -1
  have hs_mem : s ∈ ({-1, 1} : Set ℝ) := by dsimp only [s]; split_ifs <;> simp
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  let v : EuclideanSpace ℝ (Fin p) := s • EuclideanSpace.single j₀ 1
  have hv_norm : EuclideanSpace.lpSeminorm (Fin p) 1 v = 1 := by
    rw [EuclideanSpace.lpSeminorm_one_apply, Fintype.sum_eq_single j₀]
    · simp [v, hs_abs]
    · intro i hi; simp [v, hi]
  have hv_inner : ⟪a, v⟫_ℝ = (EuclideanSpace.lpSeminorm (Fin p) 1).dualInner a := by
    rw [EuclideanSpace.dualInner_lpSeminorm_one, EuclideanSpace.lpSeminorm_top_eq_sup']
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin p ↦ |a.ofLp j|) = |a.ofLp j₀| :=
      le_antisymm (Finset.sup'_le _ _ fun j hj ↦ hj₀_max j hj)
        (Finset.le_sup' (fun j : Fin p ↦ |a.ofLp j|) (Finset.mem_univ j₀))
    rw [hsup, PiLp.inner_apply, Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [v, hj])]
    have hv_j0 : v.ofLp j₀ = s := by simp [v]
    rw [hv_j0]; dsimp only [s]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  exact ⟨j₀, s, hs_mem, hv_norm, hv_inner, fun xF ↦
    ⟨isOptimalCF_add_cfStepSize_smul ha (EuclideanSpace.isNorm_lpSeminorm 1)
      hv_norm.le hv_inner xF, fun i hi ↦ by simp [hi]⟩⟩

/-- Example 1 (`ℓ_∞` norm): for any `a ≠ 0`, the hypercube corner
`v = WithLp.toLp 2 (fun i : Fin p ↦ if 0 ≤ a.ofLp i then 1 else -1)` satisfies `N₁ v = 1` and
`⟪a, v⟫_ℝ = (lpSeminorm (Fin p) ∞).dualInner a`, yielding a corner-direction optimal
counterfactual for every factual instance `xF`. -/
theorem lpSeminorm_top_corner_cf_direction {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ) :
    let N₁ := EuclideanSpace.lpSeminorm (Fin p) ∞
    let v : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (fun i : Fin p ↦ if 0 ≤ a.ofLp i then (1 : ℝ) else -1)
    N₁ v = 1 ∧ ⟪a, v⟫_ℝ = N₁.dualInner a ∧
      ∀ xF : EuclideanSpace ℝ (Fin p),
        IsOptimalCF a b N₁ xF (xF + cfStepSize a b N₁ xF • v) := by
  have hp : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (pos_dim_of_ne_zero ha)
  let v : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i : Fin p ↦ if 0 ≤ a.ofLp i then (1 : ℝ) else -1)
  have hv_norm : EuclideanSpace.lpSeminorm (Fin p) ∞ v = 1 := by
    rw [EuclideanSpace.lpSeminorm_top_eq_sup']; apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      change |if 0 ≤ a.ofLp i then (1 : ℝ) else -1| ≤ 1; split_ifs <;> norm_num
    · obtain ⟨i₀⟩ := hp
      have hi₀ : |v.ofLp i₀| = 1 := by
        change |if 0 ≤ a.ofLp i₀ then (1 : ℝ) else -1| = 1; split_ifs <;> norm_num
      exact hi₀ ▸ Finset.le_sup' (fun i : Fin p ↦ |v.ofLp i|) (Finset.mem_univ i₀)
  have hv_inner : ⟪a, v⟫_ℝ = (EuclideanSpace.lpSeminorm (Fin p) ∞).dualInner a := by
    rw [EuclideanSpace.dualInner_lpSeminorm_top, EuclideanSpace.lpSeminorm_one_apply,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : v.ofLp i = if 0 ≤ a.ofLp i then (1 : ℝ) else -1 := rfl
    rw [hvi]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  exact ⟨hv_norm, hv_inner, fun xF ↦
    isOptimalCF_add_cfStepSize_smul ha (EuclideanSpace.isNorm_lpSeminorm ∞) hv_norm.le hv_inner xF⟩

/-- Example 1 (`ℓ₁` single-coordinate reconstruction): from any optimal counterfactual `xCF` under
`ℓ₁` and any active coordinate `i₁` with `(xCF - xF).ofLp i₁ ≠ 0`, moving along
`EuclideanSpace.single i₁ 1` with signed `ℓ₁`-length `(if 0 ≤ d_{i₁} then 1 else -1) * ‖d‖₁`
yields an optimal counterfactual with the same `ℓ₁`-distance that modifies only coordinate `i₁`. -/
theorem lpSeminorm_one_single_coord_of_isOptimalCF {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hCF : IsOptimalCF a b (EuclideanSpace.lpSeminorm (Fin p) 1) xF xCF)
    {i₁ : Fin p} (hi₁ : (xCF - xF).ofLp i₁ ≠ 0) :
    let N₁ := EuclideanSpace.lpSeminorm (Fin p) 1
    let d := xCF - xF
    let s₁ : ℝ := if 0 ≤ d.ofLp i₁ then 1 else -1
    let xTilde := xF + (s₁ * N₁ d) • EuclideanSpace.single i₁ 1
    IsOptimalCF a b N₁ xF xTilde ∧ N₁ (xTilde - xF) = N₁ d ∧
      ∀ i : Fin p, i ≠ i₁ → xTilde.ofLp i = xF.ofLp i := by
  intro N₁ d s₁ xTilde
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
  obtain ⟨lam, hlam_ne, hb_eq, hlam_eq, hdual_le⟩ :=
    (isOptimalCF_iff_dual_conditions ha hN₁).mp hCF
  have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs₁_mul : s₁ * d.ofLp i₁ = |d.ofLp i₁| := by
    dsimp only [s₁]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · push Not at h; rw [abs_of_neg h]; ring
  have hs₁_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hcoord_le : ∀ i : Fin p, |lam * a.ofLp i| ≤ 1 := fun i ↦ by
    have hdual_top : N₁.dualInner (lam • a) = EuclideanSpace.lpSeminorm (Fin p) ∞ (lam • a) := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_one]
    have hle := PiLp.norm_apply_le (WithLp.toLp ∞ (lam • a).ofLp) i
    rw [← EuclideanSpace.lpSeminorm_apply] at hle
    have h1 := hle.trans (hdual_top ▸ hdual_le)
    simpa [Real.norm_eq_abs] using h1
  have hterm_nonneg : ∀ i : Fin p, 0 ≤ |d.ofLp i| - (lam * a.ofLp i) * d.ofLp i := fun i ↦ by
    have habs : |(lam * a.ofLp i) * d.ofLp i| ≤ |d.ofLp i| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hcoord_le i)
    linarith [(le_abs_self _).trans habs]
  have hsum_zero : ∑ i : Fin p, (|d.ofLp i| - (lam * a.ofLp i) * d.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, ← EuclideanSpace.lpSeminorm_one_apply]
    have hinner_sum : ∑ i : Fin p, (lam * a.ofLp i) * d.ofLp i = lam * ⟪a, d⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.inner_apply]; ring
    rw [hinner_sum, hlam_eq, sub_self]
  have hi₁_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp
    hsum_zero i₁ (Finset.mem_univ i₁)
  have hlam_ai₁ : lam * a.ofLp i₁ = s₁ := by
    apply mul_right_cancel₀ hi₁
    change |d.ofLp i₁| - lam * a.ofLp i₁ * d.ofLp i₁ = 0 at hi₁_zero
    dsimp only [d] at hs₁_mul hi₁_zero
    linarith [hi₁_zero, hs₁_mul]
  have hnorm_tilde : N₁ (xTilde - xF) = N₁ d := by
    dsimp only [xTilde]; rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, abs_mul,
      hs₁_abs, one_mul, abs_of_nonneg (apply_nonneg N₁ d)]
    have he₁ : N₁ (EuclideanSpace.single i₁ (1 : ℝ)) = 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Fintype.sum_eq_single i₁]
      · simp
      · intro i hi; simp [hi]
    rw [he₁, mul_one]
  have hlam_tilde : lam * ⟪a, xTilde - xF⟫_ℝ = N₁ (xTilde - xF) := by
    have hnorm_rhs : N₁ ((s₁ * N₁ d) • EuclideanSpace.single i₁ 1) = N₁ d := by
      have h := hnorm_tilde; dsimp only [xTilde] at h; rwa [add_sub_cancel_left] at h
    dsimp only [xTilde]; rw [add_sub_cancel_left, real_inner_smul_right, PiLp.inner_apply,
      Fintype.sum_eq_single i₁ (fun j hj ↦ by simp [hj])]
    have hsng : ((EuclideanSpace.single i₁ (1 : ℝ)).ofLp i₁) = 1 := by simp
    rw [Real.inner_apply, hsng, mul_one, hnorm_rhs]
    have hprod : lam * (s₁ * N₁ d * a.ofLp i₁) = (lam * a.ofLp i₁) * s₁ * N₁ d := by ring
    rw [hprod, hlam_ai₁, hs₁_sq, one_mul]
  have hb_tilde : ⟪a, xTilde⟫_ℝ = b := by
    apply mul_left_cancel₀ hlam_ne
    have hdiff : lam * ⟪a, xTilde⟫_ℝ - lam * ⟪a, xCF⟫_ℝ = 0 := by
      have h1 : lam * ⟪a, xTilde⟫_ℝ = lam * ⟪a, xF⟫_ℝ + lam * ⟪a, xTilde - xF⟫_ℝ := by
        rw [inner_sub_right]; ring
      have h2 : lam * ⟪a, xCF⟫_ℝ = lam * ⟪a, xF⟫_ℝ + lam * ⟪a, d⟫_ℝ := by
        dsimp only [d]; rw [inner_sub_right]; ring
      rw [h1, h2, hlam_tilde, hnorm_tilde, hlam_eq]; dsimp only [d]; ring
    rw [hb_eq] at hdiff; linarith
  exact ⟨(isOptimalCF_iff_dual_conditions ha hN₁).mpr
    ⟨lam, hlam_ne, hb_tilde, hlam_tilde, hdual_le⟩, hnorm_tilde, fun i hi ↦ by simp [xTilde, hi]⟩

/-- Example 1 (`ℓ₁` same-sign specialization): when all coordinates of `d = xCF - xF` satisfy
`0 ≤ s₁ * d.ofLp i` (`s₁ = if 0 ≤ d.ofLp i₁ then 1 else -1`), the signed `ℓ₁`-norm step equals
`∑ i, d.ofLp i`, matching the formula `xF + (∑ i, d.ofLp i) • EuclideanSpace.single i₁ 1`. -/
theorem lpSeminorm_one_single_coord_same_sign_of_isOptimalCF {a : EuclideanSpace ℝ (Fin p)}
    (ha : a ≠ 0) {b : ℝ} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hCF : IsOptimalCF a b (EuclideanSpace.lpSeminorm (Fin p) 1) xF xCF)
    {i₁ : Fin p} (hi₁ : (xCF - xF).ofLp i₁ ≠ 0)
    (hsame : ∀ i : Fin p,
      0 ≤ (if 0 ≤ (xCF - xF).ofLp i₁ then (1 : ℝ) else -1) * (xCF - xF).ofLp i) :
    let N₁ := EuclideanSpace.lpSeminorm (Fin p) 1
    let d := xCF - xF
    let xTilde := xF + (∑ i : Fin p, d.ofLp i) • EuclideanSpace.single i₁ 1
    IsOptimalCF a b N₁ xF xTilde ∧ N₁ (xTilde - xF) = N₁ d ∧
      ∀ i : Fin p, i ≠ i₁ → xTilde.ofLp i = xF.ofLp i := by
  intro N₁ d xTilde
  let s₁ : ℝ := if 0 ≤ d.ofLp i₁ then 1 else -1
  have hs₁_abs : |s₁| = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hs₁_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hsum_eq : s₁ * N₁ d = ∑ i : Fin p, d.ofLp i := by
    dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : |d.ofLp i| = s₁ * d.ofLp i := by
      rw [← one_mul |d.ofLp i|, ← hs₁_abs, ← abs_mul, abs_of_nonneg (hsame i)]
    rw [habs, ← mul_assoc, hs₁_sq, one_mul]
  have h := lpSeminorm_one_single_coord_of_isOptimalCF ha hCF hi₁
  dsimp only at h
  change IsOptimalCF a b N₁ xF (xF + (s₁ * N₁ d) • EuclideanSpace.single i₁ 1) ∧
    N₁ (xF + (s₁ * N₁ d) • EuclideanSpace.single i₁ 1 - xF) = N₁ d ∧
    ∀ i : Fin p, i ≠ i₁ →
      (xF + (s₁ * N₁ d) • EuclideanSpace.single i₁ 1).ofLp i = xF.ofLp i at h
  rwa [hsum_eq] at h

/-- Example 1 (`ℓ_∞` corner reconstruction): from any optimal counterfactual `xCF ≠ xF` under
`ℓ_∞`, letting `r := lpSeminorm (Fin p) ∞ (xCF - xF)` and
`σ i := if 0 ≤ (xCF - xF).ofLp i then 1 else -1`, the hypercube corner point
`xTilde := xF + WithLp.toLp 2 (fun i ↦ r * σ i)` is an optimal counterfactual with `ℓ_∞`-distance
`r` and `|xTilde.ofLp i - xF.ofLp i| = r` for every coordinate `i`. -/
theorem lpSeminorm_top_corner_of_isOptimalCF {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hCF : IsOptimalCF a b (EuclideanSpace.lpSeminorm (Fin p) ∞) xF xCF) (hne : xCF ≠ xF) :
    let N₁ := EuclideanSpace.lpSeminorm (Fin p) ∞
    let d := xCF - xF
    let r := N₁ d
    let σ : Fin p → ℝ := fun i ↦ if 0 ≤ d.ofLp i then 1 else -1
    let xTilde := xF + WithLp.toLp 2 (fun i ↦ r * σ i)
    IsOptimalCF a b N₁ xF xTilde ∧ N₁ (xTilde - xF) = r ∧
      ∀ i : Fin p, |xTilde.ofLp i - xF.ofLp i| = r := by
  intro N₁ d r σ xTilde
  have hp : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (pos_dim_of_ne_zero ha)
  have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
  have hr_pos : 0 < r := hN₁.pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hσ_abs : ∀ i : Fin p, |σ i| = 1 := fun i ↦ by dsimp only [σ]; split_ifs <;> norm_num
  have hcoord_abs : ∀ i : Fin p, |xTilde.ofLp i - xF.ofLp i| = r := fun i ↦ by
    change |(xF.ofLp i + r * σ i) - xF.ofLp i| = r
    rw [add_sub_cancel_left, abs_mul, hσ_abs i, mul_one, abs_of_pos hr_pos]
  have hnorm_tilde : N₁ (xTilde - xF) = r := by
    dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_top_eq_sup']
    have hconst : ∀ i : Fin p, |(xTilde - xF).ofLp i| = r := fun i ↦ hcoord_abs i
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ (hconst i).le
    · obtain ⟨i₀⟩ := hp
      exact (hconst i₀) ▸ Finset.le_sup' (fun i : Fin p ↦ |(xTilde - xF).ofLp i|)
        (Finset.mem_univ i₀)
  obtain ⟨lam, hlam_ne, hb_eq, hlam_eq, hdual_le⟩ :=
    (isOptimalCF_iff_dual_conditions ha hN₁).mp hCF
  have hdual_sum : ∑ i : Fin p, |lam * a.ofLp i| ≤ 1 := by
    have hdual_one : N₁.dualInner (lam • a) = EuclideanSpace.lpSeminorm (Fin p) 1 (lam • a) := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_top]
    rw [EuclideanSpace.lpSeminorm_one_apply] at hdual_one
    simpa [hdual_one] using hdual_le
  have hd_le : ∀ i : Fin p, |d.ofLp i| ≤ r := fun i ↦ by
    have hle := PiLp.norm_apply_le (WithLp.toLp ∞ d.ofLp) i
    rw [← EuclideanSpace.lpSeminorm_apply] at hle
    simpa [Real.norm_eq_abs, r, N₁] using hle
  have hterm_nonneg : ∀ i : Fin p,
      0 ≤ |lam * a.ofLp i| * r - (lam * a.ofLp i) * d.ofLp i := fun i ↦ by
    have h1 : (lam * a.ofLp i) * d.ofLp i ≤ |lam * a.ofLp i| * |d.ofLp i| := by
      simpa [abs_mul] using le_abs_self ((lam * a.ofLp i) * d.ofLp i)
    have h2 : |lam * a.ofLp i| * |d.ofLp i| ≤ |lam * a.ofLp i| * r :=
      mul_le_mul_of_nonneg_left (hd_le i) (abs_nonneg _)
    linarith
  have hinner_sum : ∑ i : Fin p, (lam * a.ofLp i) * d.ofLp i = lam * ⟪a, d⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.inner_apply]; ring
  have hsum_le : r ≤ (∑ i : Fin p, |lam * a.ofLp i|) * r := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin p, (|lam * a.ofLp i| * r - (lam * a.ofLp i) * d.ofLp i) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hinner_sum, hlam_eq] at hsum_nonneg
    linarith
  have hdual_eq_one : ∑ i : Fin p, |lam * a.ofLp i| = 1 :=
    le_antisymm hdual_sum (le_of_mul_le_mul_right (by linarith) hr_pos)
  have hsum_zero : ∑ i : Fin p, (|lam * a.ofLp i| * r - (lam * a.ofLp i) * d.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdual_eq_one, one_mul, hinner_sum, hlam_eq,
      sub_self]
  have hterm_zero : ∀ i : Fin p, (lam * a.ofLp i) * d.ofLp i = |lam * a.ofLp i| * r := fun i ↦ by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp
      hsum_zero i (Finset.mem_univ i)
    linarith
  have hcoord_match : ∀ i : Fin p, a.ofLp i * (r * σ i) = a.ofLp i * d.ofLp i := fun i ↦ by
    by_cases hai : a.ofLp i = 0
    · simp [hai]
    · have hlai_pos : 0 < |lam * a.ofLp i| := abs_pos.mpr (mul_ne_zero hlam_ne hai)
      have hterm := hterm_zero i
      have h1 : (lam * a.ofLp i) * d.ofLp i ≤ |lam * a.ofLp i| * |d.ofLp i| := by
        simpa [abs_mul] using le_abs_self ((lam * a.ofLp i) * d.ofLp i)
      have h2 : |lam * a.ofLp i| * |d.ofLp i| ≤ |lam * a.ofLp i| * r :=
        mul_le_mul_of_nonneg_left (hd_le i) (abs_nonneg _)
      have habs_d : |d.ofLp i| = r :=
        le_antisymm (hd_le i) (le_of_mul_le_mul_left (by linarith) hlai_pos)
      have hd_eq : d.ofLp i = r * σ i := by
        dsimp only [σ]; split_ifs with h
        · rw [← habs_d, abs_of_nonneg h, mul_one]
        · push Not at h; rw [← habs_d, abs_of_neg h]; ring
      rw [hd_eq]
  have hinner_eq : ⟪a, xTilde - xF⟫_ℝ = ⟪a, d⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (xTilde - xF).ofLp i * a.ofLp i = d.ofLp i * a.ofLp i
    have hsub_i : (xTilde - xF).ofLp i = r * σ i := by simp [xTilde]
    rw [hsub_i]; linarith [hcoord_match i]
  have hb_tilde : ⟪a, xTilde⟫_ℝ = b := by
    have h1 : ⟪a, xTilde⟫_ℝ - ⟪a, xF⟫_ℝ = ⟪a, d⟫_ℝ := by rw [← inner_sub_right, hinner_eq]
    have h2 : ⟪a, d⟫_ℝ = ⟪a, xCF⟫_ℝ - ⟪a, xF⟫_ℝ := by dsimp only [d]; rw [inner_sub_right]
    linarith [hb_eq]
  have hlam_tilde : lam * ⟪a, xTilde - xF⟫_ℝ = N₁ (xTilde - xF) := by
    rw [hinner_eq, hlam_eq, hnorm_tilde]
  exact ⟨(isOptimalCF_iff_dual_conditions ha hN₁).mpr
    ⟨lam, hlam_ne, hb_tilde, hlam_tilde, hdual_le⟩, hnorm_tilde, hcoord_abs⟩

/-- Example 1 (`ℓ_∞` positive-argmax specialization): when a maximizer `j` of
`i ↦ |(xCF - xF).ofLp i|` satisfies `0 < (xCF - xF).ofLp j`, `lpSeminorm (Fin p) ∞ (xCF - xF)`
equals `(xCF - xF).ofLp j`, so `xF + d.ofLp j • WithLp.toLp 2 σ`
(`σ i = if 0 ≤ d.ofLp i then 1 else -1`) is an optimal counterfactual with `ℓ_∞`-distance
`d.ofLp j`. -/
theorem lpSeminorm_top_corner_argmax_of_isOptimalCF {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hCF : IsOptimalCF a b (EuclideanSpace.lpSeminorm (Fin p) ∞) xF xCF)
    {j : Fin p} (hj : ∀ i : Fin p, |(xCF - xF).ofLp i| ≤ |(xCF - xF).ofLp j|)
    (hpos : 0 < (xCF - xF).ofLp j) :
    let N₁ := EuclideanSpace.lpSeminorm (Fin p) ∞
    let d := xCF - xF
    let σ : Fin p → ℝ := fun i ↦ if 0 ≤ d.ofLp i then 1 else -1
    let xTilde := xF + d.ofLp j • WithLp.toLp 2 σ
    IsOptimalCF a b N₁ xF xTilde ∧ N₁ (xTilde - xF) = N₁ d ∧
      ∀ i : Fin p, |xTilde.ofLp i - xF.ofLp i| = N₁ d := by
  intro N₁ d σ xTilde
  have hne : xCF ≠ xF := fun h0 ↦ by
    have : d.ofLp j = 0 := by simp [d, h0]
    linarith
  have hr_eq : N₁ d = d.ofLp j := by
    have hp : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (pos_dim_of_ne_zero ha)
    dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_top_eq_sup']
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin p ↦ |d.ofLp i|) =
        |d.ofLp j| :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hj i)
        (Finset.le_sup' (fun i : Fin p ↦ |d.ofLp i|) (Finset.mem_univ j))
    rw [hsup, abs_of_pos hpos]
  have hvec : WithLp.toLp 2 (fun i ↦ N₁ d * σ i) = d.ofLp j • WithLp.toLp 2 σ := by
    ext i; simp [hr_eq]
  have h := lpSeminorm_top_corner_of_isOptimalCF ha hCF hne
  dsimp only at h
  change IsOptimalCF a b N₁ xF (xF + WithLp.toLp 2 (fun i ↦ N₁ d * σ i)) ∧
    N₁ (xF + WithLp.toLp 2 (fun i ↦ N₁ d * σ i) - xF) = N₁ d ∧
    ∀ i : Fin p, |(xF + WithLp.toLp 2 (fun i ↦ N₁ d * σ i)).ofLp i - xF.ofLp i| = N₁ d at h
  rwa [hvec] at h

/-- Planar (`Fin 2`) counterexamples to both printed reconstruction formulas in Example 1
(`preprint_version.tex:438-444`):
1. Under `ℓ₁` with `a = !₂[1, -1]`, `b = 2`, `xF = 0`, and optimal counterfactual `xCF = !₂[1, -1]`,
   both coordinates of `d = xCF - xF` are nonzero yet `d.ofLp 0 + d.ofLp 1 = 0`, so
   `xF + (d.ofLp 0 + d.ofLp 1) • EuclideanSpace.single 0 1 = 0` is infeasible (`⟪a, 0⟫_ℝ = 0 ≠ 2`)
   and not optimal.
2. Under `ℓ_∞` with `a = !₂[1, 0]`, `b = 0`, `xF = !₂[1, 0]`, and optimal counterfactual `xCF = 0`,
   the maximizer `j = 0` of `|d.ofLp i|` has `d.ofLp 0 = -1 < 0`, so for any zero-sign choice
   `s₁ : ℝ`, `xF + d.ofLp 0 • !₂[-1, s₁]` has first coordinate `2` (`⟪a, xTilde⟫_ℝ = 2 ≠ 0`) and is
   not optimal. -/
theorem counterexample_example_l1_linf_reconstruction :
    (let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
     let b : ℝ := 2
     let N₁ := EuclideanSpace.lpSeminorm (Fin 2) 1
     let xF : EuclideanSpace ℝ (Fin 2) := 0
     let xCF : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
     let d := xCF - xF
     let xTilde := xF + (∑ i : Fin 2, d.ofLp i) • EuclideanSpace.single 0 1
     a ≠ 0 ∧ N₁.IsNorm ∧ IsOptimalCF a b N₁ xF xCF ∧
       d.ofLp 0 ≠ 0 ∧ d.ofLp 1 ≠ 0 ∧ (∑ i : Fin 2, d.ofLp i) = 0 ∧
       xTilde = 0 ∧ ¬ IsOptimalCF a b N₁ xF xTilde) ∧
    (let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
     let b : ℝ := 0
     let N₁ := EuclideanSpace.lpSeminorm (Fin 2) ∞
     let xF : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
     let xCF : EuclideanSpace ℝ (Fin 2) := 0
     let d := xCF - xF
     a ≠ 0 ∧ N₁.IsNorm ∧ IsOptimalCF a b N₁ xF xCF ∧
       (∀ i : Fin 2, |d.ofLp i| ≤ |d.ofLp 0|) ∧ d.ofLp 0 = -1 ∧
       ∀ s₁ : ℝ, ¬ IsOptimalCF a b N₁ xF (xF + d.ofLp 0 • !₂[(-1 : ℝ), s₁])) := by
  constructor
  · let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) 1
    let xF : EuclideanSpace ℝ (Fin 2) := 0
    let xCF : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -1]
    have ha : a ≠ 0 := fun h0 ↦ by
      have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
    have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm 1
    have hdual : N₁.dualInner a = 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_one,
        EuclideanSpace.lpSeminorm_top_eq_sup']
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_; fin_cases i <;> norm_num [a]
      · have h0 : |a.ofLp 0| = 1 := by norm_num [a]
        exact h0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ |a.ofLp i|) (Finset.mem_univ 0)
    have hCF : IsOptimalCF a 2 N₁ xF xCF := by
      rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual]; refine ⟨?_, ?_⟩
      · rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, xCF]
      · dsimp only [N₁]
        rw [EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two, PiLp.inner_apply,
          Fin.sum_univ_two]
        norm_num [a, xF, xCF]
    have hsum : (∑ i : Fin 2, (xCF - xF).ofLp i) = 0 := by
      rw [Fin.sum_univ_two]; norm_num [xCF, xF]
    have hxTilde : xF + (∑ i : Fin 2, (xCF - xF).ofLp i) • EuclideanSpace.single 0 1 = 0 := by
      rw [hsum, zero_smul, add_zero]
    have hnot : ¬ IsOptimalCF a 2 N₁ xF 0 := fun hopt ↦ by
      have hb := ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hopt).1
      simp at hb
    refine ⟨ha, hN₁, hCF, ?_, ?_, hsum, hxTilde, ?_⟩
    · norm_num [xCF, xF]
    · norm_num [xCF, xF]
    · rwa [hxTilde]
  · let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let N₁ := EuclideanSpace.lpSeminorm (Fin 2) ∞
    let xF : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let xCF : EuclideanSpace ℝ (Fin 2) := 0
    have ha : a ≠ 0 := fun h0 ↦ by
      have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [a] at hval
    have hN₁ : N₁.IsNorm := EuclideanSpace.isNorm_lpSeminorm ∞
    have hdual : N₁.dualInner a = 1 := by
      dsimp only [N₁]; rw [EuclideanSpace.dualInner_lpSeminorm_top,
        EuclideanSpace.lpSeminorm_one_apply, Fin.sum_univ_two]; norm_num [a]
    have hCF : IsOptimalCF a 0 N₁ xF xCF := by
      rw [isOptimalCF_iff_hyperplane_and_norm ha hN₁, hdual]; refine ⟨by simp [xCF], ?_⟩
      dsimp only [N₁]; rw [EuclideanSpace.lpSeminorm_top_eq_sup']
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ |(xCF - xF).ofLp i|) = 1 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_; fin_cases i <;> norm_num [xCF, xF]
        · have h0 : |(xCF - xF).ofLp 0| = 1 := by norm_num [xCF, xF]
          exact h0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ |(xCF - xF).ofLp i|) (Finset.mem_univ 0)
      rw [hsup, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, xF]
    have hmax : ∀ i : Fin 2, |(xCF - xF).ofLp i| ≤ |(xCF - xF).ofLp 0| := fun i ↦ by
      fin_cases i <;> norm_num [xCF, xF]
    refine ⟨ha, hN₁, hCF, hmax, by norm_num [xCF, xF], fun s₁ hopt ↦ ?_⟩
    have hb := ((isOptimalCF_iff_hyperplane_and_norm ha hN₁).mp hopt).1
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hb; norm_num [a, xF, xCF] at hb

end Papers.arxiv_2602_09748
