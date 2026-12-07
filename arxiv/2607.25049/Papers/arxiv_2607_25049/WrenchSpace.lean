module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, John S. Baras, Calin
   Belta, "FIRMGrasp: A Friction-Informed Risk Margin for Robust Grasp Synthesis",
   arXiv:2607.25049 (v2), https://arxiv.org/abs/2607.25049. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25049.GraspDefs

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Grasp Wrench Space, Ferrari–Canny Margin, and Baseline Metrics

This module constructs the primitive wrenches, Grasp Wrench Space (GWS) polytope `gwsBody`,
normal/tangential wrench bodies, friction nesting, Hausdorff Lipschitz regularity, force closure,
signed Ferrari–Canny margin, unit-force normalization, and FRoGGeR min-weight margin from
Sections 3 and 7.6 of Enwerem–Baras–Belta (`arXiv:2607.25049v2`).

## Main declarations

* `normalWrench`, `tangentialWrench`, `primitiveWrench`, `primitiveWrench_eq_add_smul`:
  primitive 6D wrench decomposition.
* `gwsBody`, `normalWrenchBody`, `tangentialWrenchBody`, `gwsBody_mono_of_le`,
  `gwsBody_le_normal_add_smul_tangential`, `dist_gwsBody_le`: GWS polytope and regularity.
* `IsForceClosed`, `ferrariCannyMargin`, `ferrariCannyMargin_pos_iff_isForceClosed`,
  `ferrariCannyMargin_mono_of_le`, `ferrariCannyMargin_lipschitzWith`: force closure and signed
  Ferrari–Canny margin.
* `unitForceGwsBody`, `inscribedRadiusAt_unitForceGwsBody`, `unitForceGwsBody_sign_and_order`,
  `minWeightMargin`, `minWeightMargin_le_inv_card`, `isForceClosed_iff_pos_minWeightMargin`:
  unit-force normalized GWS and FRoGGeR min-weight linear-program margin.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2607.25049v2`):

* `\label{eq:primwrench}` and `preprint.tex:309-330`: `normalWrench`, `tangentialWrench`,
  `primitiveWrench`, `gwsBody`, `normalWrenchBody`, `tangentialWrenchBody`, `gwsBody_mono_of_le`.
* `\label{ssec:baselines}` and `\label{eq:minweight}` (`preprint.tex:771-788`): `unitForceGwsBody`,
  `inscribedRadiusAt_unitForceGwsBody`, `unitForceGwsBody_sign_and_order`, `minWeightMargin`,
  `minWeightMargin_le_inv_card`, `isForceClosed_iff_pos_minWeightMargin`.

## Formalization Notes

None in this module; errata on `lem:linearscaling`, `thm:diff`, and `rem:epsmu_curve` are treated
in `WitnessesAndErrata.lean`.
-/

public section

open Metric Set
open scoped BigOperators Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_25049

/-! ### Primitive wrenches and affine decomposition -/

/-- Normal component $w_{n, ij} = (n^{(i)}, (p^{(i)} - o) \times n^{(i)})$ of the primitive
wrench (`preprint.tex:326`). -/
noncomputable def normalWrench {nh : ℕ} (g : HardFingerGrasp nh)
    (p : Fin g.nc × Fin g.ns) : EuclideanSpace ℝ (Fin 6) :=
  wrenchVec
    ((g.contacts p.1).normal, cross3 ((g.contacts p.1).point - g.com) (g.contacts p.1).normal)

/-- Definitional unfolding of `normalWrench`. -/
theorem normalWrench_def {nh : ℕ} (g : HardFingerGrasp nh) (p : Fin g.nc × Fin g.ns) :
    normalWrench g p =
      wrenchVec ((g.contacts p.1).normal,
        cross3 ((g.contacts p.1).point - g.com) (g.contacts p.1).normal) := by rfl

/-- Tangential component $w_{t, ij} = (\hat{t}_{ij}, (p^{(i)} - o) \times \hat{t}_{ij})$ of the
primitive wrench (`preprint.tex:328-329`). -/
noncomputable def tangentialWrench {nh : ℕ} (g : HardFingerGrasp nh)
    (p : Fin g.nc × Fin g.ns) : EuclideanSpace ℝ (Fin 6) :=
  wrenchVec
    (g.unitTangent p.1 p.2, cross3 ((g.contacts p.1).point - g.com) (g.unitTangent p.1 p.2))

/-- Definitional unfolding of `tangentialWrench`. -/
theorem tangentialWrench_def {nh : ℕ} (g : HardFingerGrasp nh) (p : Fin g.nc × Fin g.ns) :
    tangentialWrench g p =
      wrenchVec (g.unitTangent p.1 p.2,
        cross3 ((g.contacts p.1).point - g.com) (g.unitTangent p.1 p.2)) := by rfl

/-- Primitive wrench $w_{ij}(\mu) = (\phi_{ij}(\mu), (p^{(i)} - o) \times \phi_{ij}(\mu))$
(`eq:primwrench`). -/
noncomputable def primitiveWrench {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (p : Fin g.nc × Fin g.ns) : EuclideanSpace ℝ (Fin 6) :=
  wrenchVec (primitiveForce g μ p.1 p.2,
    cross3 ((g.contacts p.1).point - g.com) (primitiveForce g μ p.1 p.2))

/-- Definitional unfolding of `primitiveWrench`. -/
theorem primitiveWrench_def {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (p : Fin g.nc × Fin g.ns) :
    primitiveWrench g μ p =
      wrenchVec (primitiveForce g μ p.1 p.2,
        cross3 ((g.contacts p.1).point - g.com) (primitiveForce g μ p.1 p.2)) := by rfl

/-- Affine decomposition `primitiveWrench g μ p = normalWrench g p + μ • tangentialWrench g p`
(`lem:linearscaling`, first statement). -/
@[simp, grind =]
theorem primitiveWrench_eq_add_smul {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (p : Fin g.nc × Fin g.ns) :
    primitiveWrench g μ p = normalWrench g p + μ • tangentialWrench g p := by
  rw [primitiveWrench_def, normalWrench_def, tangentialWrench_def, primitiveForce_def, map_add,
    map_smul, ← ContinuousLinearEquiv.map_smul, ← ContinuousLinearEquiv.map_add]; rfl

/-- Opposing pairing negates the tangential wrench. -/
@[simp, grind =]
theorem tangentialWrench_opp {nh : ℕ} (g : HardFingerGrasp nh) (p : Fin g.nc × Fin g.ns) :
    tangentialWrench g (p.1, g.opp p.1 p.2) = -tangentialWrench g p := by
  rw [tangentialWrench_def, tangentialWrench_def, g.unitTangent_opp, map_neg,
    ← ContinuousLinearEquiv.map_neg]; rfl

/-- Opposing pairing fixes the normal wrench. -/
@[simp, grind =]
theorem normalWrench_opp {nh : ℕ} (g : HardFingerGrasp nh) (p : Fin g.nc × Fin g.ns) :
    normalWrench g (p.1, g.opp p.1 p.2) = normalWrench g p := by rfl

/-- Reversing the sign of `μ` maps `primitiveWrench g (-μ) p` to the opposing wrench at `μ`. -/
@[grind =]
theorem primitiveWrench_neg_friction {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ)
    (p : Fin g.nc × Fin g.ns) :
    primitiveWrench g (-μ) p = primitiveWrench g μ (p.1, g.opp p.1 p.2) := by
  rw [primitiveWrench_eq_add_smul, primitiveWrench_eq_add_smul, normalWrench_opp,
    tangentialWrench_opp, neg_smul, smul_neg]

/-! ### Grasp wrench space (GWS), friction nesting, Ferrari–Canny margin, and baselines -/

/-- FRoGGeR min-weight linear-program margin $\ell^*(g, \mu)$ (`eq:minweight`,
`preprint.tex:781-786`): supremum of minimum generator weight over nonnegative unit-sum wrench
equilibrium solutions (defaulting to `0` when infeasible). -/
noncomputable def minWeightMargin {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ) : ℝ :=
  sSup {ℓ : ℝ | ∃ α : Fin g.nc × Fin g.ns → ℝ,
    (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧ (∑ p, α p • primitiveWrench g μ p = 0) ∧
    ∀ p, ℓ ≤ α p}

/-- Definitional unfolding of `minWeightMargin`. -/
theorem minWeightMargin_def {nh : ℕ} (g : HardFingerGrasp nh) (μ : ℝ) :
    minWeightMargin g μ =
      sSup {ℓ : ℝ | ∃ α : Fin g.nc × Fin g.ns → ℝ,
        (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧ (∑ p, α p • primitiveWrench g μ p = 0) ∧
        ∀ p, ℓ ≤ α p} := by rfl

/-- Uniform norm bound on tangential wrenches in `ℝ≥0` for Lipschitz continuity in `μ`. -/
noncomputable def tangentialBound {nh : ℕ} (g : HardFingerGrasp nh) : ℝ≥0 :=
  Finset.univ.sup fun p : Fin g.nc × Fin g.ns ↦ ‖tangentialWrench g p‖₊

/-- Every tangential wrench has norm bounded by `tangentialBound g`. -/
theorem norm_tangentialWrench_le {nh : ℕ} (g : HardFingerGrasp nh)
    (p : Fin g.nc × Fin g.ns) :
    ‖tangentialWrench g p‖ ≤ tangentialBound g :=
  Finset.le_sup (f := fun q : Fin g.nc × Fin g.ns ↦ ‖tangentialWrench g q‖₊) (Finset.mem_univ p)

section NonemptyContacts

variable {nh : ℕ}

/-- The grasp wrench space $\mathcal{W}(\mu) = \mathrm{conv}(\{w_{ij}(\mu)\}_{i,j})$ as a
`ConvexBody` in 6D wrench space `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def gwsBody (g : HardFingerGrasp nh) (μ : ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin 6)) :=
  ConvexBody.finRangeHullBody (primitiveWrench g μ)

/-- Definitional unfolding of `gwsBody`. -/
theorem gwsBody_def (g : HardFingerGrasp nh) (μ : ℝ) :
    gwsBody g μ = ConvexBody.finRangeHullBody (primitiveWrench g μ) := by rfl

/-- Normal wrench body $\mathcal{W}_n := \mathcal{W}(0)$ (`preprint.tex:326`). -/
noncomputable def normalWrenchBody (g : HardFingerGrasp nh) :
    ConvexBody (EuclideanSpace ℝ (Fin 6)) :=
  gwsBody g 0

/-- Definitional unfolding of `normalWrenchBody`. -/
theorem normalWrenchBody_def (g : HardFingerGrasp nh) :
    normalWrenchBody g = gwsBody g 0 := by rfl

/-- `normalWrenchBody g` is the convex hull of `normalWrench g`. -/
theorem normalWrenchBody_eq_finRangeHullBody (g : HardFingerGrasp nh) :
    normalWrenchBody g = ConvexBody.finRangeHullBody (normalWrench g) := by
  rw [normalWrenchBody_def, gwsBody_def]
  congr 1; ext p; simp [primitiveWrench_eq_add_smul]

/-- Tangential wrench body $\mathcal{W}_t$ (`preprint.tex:327-329`). -/
noncomputable def tangentialWrenchBody (g : HardFingerGrasp nh) :
    ConvexBody (EuclideanSpace ℝ (Fin 6)) :=
  ConvexBody.finRangeHullBody (tangentialWrench g)

/-- Definitional unfolding of `tangentialWrenchBody`. -/
theorem tangentialWrenchBody_def (g : HardFingerGrasp nh) :
    tangentialWrenchBody g = ConvexBody.finRangeHullBody (tangentialWrench g) := by rfl

/-- Negating the friction coefficient leaves `gwsBody` invariant due to opposing tangent pairs. -/
@[simp, grind =]
theorem gwsBody_neg_friction (g : HardFingerGrasp nh) (μ : ℝ) :
    gwsBody g (-μ) = gwsBody g μ := by
  rw [gwsBody_def, gwsBody_def]
  refine le_antisymm ?_ ?_ <;> rw [ConvexBody.finRangeHullBody_le_iff] <;> intro p
  · rw [primitiveWrench_neg_friction]
    exact ConvexBody.apply_mem_finRangeHullBody _ (p.1, g.opp p.1 p.2)
  · have h := primitiveWrench_neg_friction g (-μ) p
    rw [neg_neg] at h
    rw [h]
    exact ConvexBody.apply_mem_finRangeHullBody _ (p.1, g.opp p.1 p.2)

/-- Friction nesting of the GWS (`preprint.tex:321-325`): for $0 \le \mu_1 \le \mu_2$,
$\mathcal{W}(\mu_1) \subseteq \mathcal{W}(\mu_2)$. -/
theorem gwsBody_mono_of_le (g : HardFingerGrasp nh) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) : gwsBody g μ₁ ≤ gwsBody g μ₂ := by
  rw [gwsBody_def, ConvexBody.finRangeHullBody_le_iff]
  intro p
  rcases eq_or_lt_of_le (hμ₁.trans hμ) with rfl | hμ₂_pos
  · have h0 : μ₁ = 0 := le_antisymm hμ hμ₁
    subst h0; exact ConvexBody.apply_mem_finRangeHullBody _ p
  · let t : ℝ := (1 + μ₁ / μ₂) / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      have hdiv : μ₁ / μ₂ ≤ 1 := (div_le_one hμ₂_pos).mpr hμ
      dsimp [t]; linarith
    have hp₁ := ConvexBody.apply_mem_finRangeHullBody (primitiveWrench g μ₂) p
    have hp₂ := ConvexBody.apply_mem_finRangeHullBody (primitiveWrench g μ₂) (p.1, g.opp p.1 p.2)
    have hcomb := (gwsBody g μ₂).convex hp₁ hp₂ ht0 (sub_nonneg.mpr ht1) (by ring)
    have heq :
        t • primitiveWrench g μ₂ p + (1 - t) • primitiveWrench g μ₂ (p.1, g.opp p.1 p.2) =
          primitiveWrench g μ₁ p := by
      rw [primitiveWrench_eq_add_smul, primitiveWrench_eq_add_smul, normalWrench_opp,
        tangentialWrench_opp, primitiveWrench_eq_add_smul]
      have h2t : (t - (1 - t)) * μ₂ = μ₁ := by
        dsimp [t]; field_simp [hμ₂_pos.ne']; ring
      rw [← h2t]
      module
    rwa [← heq]

/-- Minkowski envelope containment: $\mathcal{W}(\mu) \subseteq \mathcal{W}_n + \mu \mathcal{W}_t$
(`preprint.tex:348-349`, repaired from equality). -/
theorem gwsBody_le_normal_add_smul_tangential (g : HardFingerGrasp nh) (μ : ℝ) :
    gwsBody g μ ≤ normalWrenchBody g + μ • tangentialWrenchBody g := by
  rw [gwsBody_def, ConvexBody.finRangeHullBody_le_iff]
  intro p
  rw [primitiveWrench_eq_add_smul]
  refine ⟨normalWrench g p, ?_, μ • tangentialWrench g p, ?_, rfl⟩
  · rw [normalWrenchBody_eq_finRangeHullBody]
    exact ConvexBody.apply_mem_finRangeHullBody _ p
  · exact ⟨tangentialWrench g p, ConvexBody.apply_mem_finRangeHullBody _ p, rfl⟩

/-- Hausdorff Lipschitz bound on `μ ↦ gwsBody g μ`. -/
theorem dist_gwsBody_le (g : HardFingerGrasp nh) (μ₁ μ₂ : ℝ) :
    dist (gwsBody g μ₁) (gwsBody g μ₂) ≤ (tangentialBound g : ℝ) * |μ₁ - μ₂| := by
  have hdir : ∀ (a b : ℝ) (x : EuclideanSpace ℝ (Fin 6)),
      x ∈ gwsBody g a →
      ∃ y ∈ gwsBody g b, dist x y ≤ (tangentialBound g : ℝ) * |a - b| := by
    intro a b x hx
    rw [gwsBody_def, ConvexBody.mem_finRangeHullBody, convexHull_range_eq_exists_affineCombination]
      at hx
    obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hx
    let y : EuclideanSpace ℝ (Fin 6) := s.affineCombination ℝ (primitiveWrench g b) w
    have hy : y ∈ gwsBody g b := by
      rw [gwsBody_def, ConvexBody.mem_finRangeHullBody,
        convexHull_range_eq_exists_affineCombination]
      exact ⟨s, w, hw_nn, hw_sum, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm,
      Finset.affineCombination_eq_linear_combination s (primitiveWrench g a) w hw_sum]
    dsimp only [y]
    rw [Finset.affineCombination_eq_linear_combination s (primitiveWrench g b) w hw_sum,
      ← Finset.sum_sub_distrib]
    calc ‖∑ p ∈ s, (w p • primitiveWrench g a p - w p • primitiveWrench g b p)‖
        ≤ ∑ p ∈ s, ‖w p • (primitiveWrench g a p - primitiveWrench g b p)‖ := by
          simpa only [smul_sub] using norm_sum_le s _
      _ = ∑ p ∈ s, w p * (|a - b| * ‖tangentialWrench g p‖) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nn p hp), primitiveWrench_eq_add_smul,
            primitiveWrench_eq_add_smul, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
            Real.norm_eq_abs]
      _ ≤ ∑ p ∈ s, w p * (|a - b| * (tangentialBound g : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_tangentialWrench_le g p) (abs_nonneg _)) (hw_nn p hp)
      _ = (tangentialBound g : ℝ) * |a - b| := by
          rw [← Finset.sum_mul, hw_sum, one_mul, mul_comm]
  rw [← ConvexBody.hausdorffDist_coe]
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (tangentialBound g).2 (abs_nonneg _))
    (hdir μ₁ μ₂) (fun y hy ↦ by
      rw [abs_sub_comm]; exact hdir μ₂ μ₁ y hy)

/-- Force closure of grasp `g` at friction `μ`: `0 ∈ interior (gwsBody g μ)`. -/
def IsForceClosed (g : HardFingerGrasp nh) (μ : ℝ) : Prop :=
  (0 : EuclideanSpace ℝ (Fin 6)) ∈ interior (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6)))

/-- Definitional unfolding of `IsForceClosed`. -/
theorem isForceClosed_def (g : HardFingerGrasp nh) (μ : ℝ) :
    IsForceClosed g μ =
      ((0 : EuclideanSpace ℝ (Fin 6)) ∈
        interior (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6)))) := by rfl

/-- Characterization of `IsForceClosed`. -/
@[simp, grind =]
theorem isForceClosed_iff (g : HardFingerGrasp nh) (μ : ℝ) :
    IsForceClosed g μ ↔
      (0 : EuclideanSpace ℝ (Fin 6)) ∈ interior (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) :=
  Iff.rfl

/-- Signed Ferrari–Canny margin $\varepsilon(g, \mu) := \rho_{\mathcal{W}(\mu)}(0)$: positive
inside $\mathrm{int}(\mathcal{W}(\mu))$, zero on $\partial\mathcal{W}(\mu)$, and equal to
$-\mathrm{dist}(0, \mathcal{W}(\mu))$ outside $\mathcal{W}(\mu)$. -/
noncomputable def ferrariCannyMargin (g : HardFingerGrasp nh) (μ : ℝ) : ℝ :=
  (gwsBody g μ).inscribedRadiusAt 0

/-- Definitional unfolding of `ferrariCannyMargin`. -/
theorem ferrariCannyMargin_def (g : HardFingerGrasp nh) (μ : ℝ) :
    ferrariCannyMargin g μ = (gwsBody g μ).inscribedRadiusAt 0 := by rfl

/-- Force closure is equivalent to strict positivity of `ferrariCannyMargin`. -/
@[simp, grind =]
theorem ferrariCannyMargin_pos_iff_isForceClosed (g : HardFingerGrasp nh) (μ : ℝ) :
    0 < ferrariCannyMargin g μ ↔ IsForceClosed g μ := by
  rw [ferrariCannyMargin_def, isForceClosed_iff]
  exact ConvexBody.inscribedRadiusAt_pos_iff_mem_interior

/-- Failure of force closure is equivalent to `ferrariCannyMargin g μ ≤ 0`. -/
theorem ferrariCannyMargin_nonpos_iff_not_isForceClosed (g : HardFingerGrasp nh) (μ : ℝ) :
    ferrariCannyMargin g μ ≤ 0 ↔ ¬ IsForceClosed g μ := by
  rw [← not_lt, (ferrariCannyMargin_pos_iff_isForceClosed g μ).not]

/-- Nonnegativity of `ferrariCannyMargin` holds iff $0 \in \mathcal{W}(\mu)$. -/
theorem ferrariCannyMargin_nonneg_iff_zero_mem (g : HardFingerGrasp nh) (μ : ℝ) :
    0 ≤ ferrariCannyMargin g μ ↔
      (0 : EuclideanSpace ℝ (Fin 6)) ∈ (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) :=
  ConvexBody.inscribedRadiusAt_nonneg_iff_mem

/-- Strict negativity of `ferrariCannyMargin` holds iff $0 \notin \mathcal{W}(\mu)$. -/
theorem ferrariCannyMargin_lt_zero_iff_zero_notMem (g : HardFingerGrasp nh) (μ : ℝ) :
    ferrariCannyMargin g μ < 0 ↔
      (0 : EuclideanSpace ℝ (Fin 6)) ∉ (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) :=
  ConvexBody.inscribedRadiusAt_lt_zero_iff_notMem

/-- Outside the GWS, `ferrariCannyMargin` equals `-Metric.infDist 0 (gwsBody g μ)`. -/
theorem ferrariCannyMargin_eq_neg_infDist_of_zero_notMem (g : HardFingerGrasp nh)
    (μ : ℝ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 6)) ∉
      (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6)))) :
    ferrariCannyMargin g μ =
      -Metric.infDist 0 (gwsBody g μ : Set (EuclideanSpace ℝ (Fin 6))) :=
  ConvexBody.inscribedRadiusAt_eq_neg_infDist_of_notMem h0

/-- Evenness of `ferrariCannyMargin` in `μ`:
`ferrariCannyMargin g (-μ) = ferrariCannyMargin g μ`. -/
@[simp, grind =]
theorem ferrariCannyMargin_neg_friction (g : HardFingerGrasp nh) (μ : ℝ) :
    ferrariCannyMargin g (-μ) = ferrariCannyMargin g μ := by
  rw [ferrariCannyMargin_def, ferrariCannyMargin_def, gwsBody_neg_friction]

/-- Monotonicity of `ferrariCannyMargin` in friction for $0 \le \mu_1 \le \mu_2$. -/
theorem ferrariCannyMargin_mono_of_le (g : HardFingerGrasp nh) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) :
    ferrariCannyMargin g μ₁ ≤ ferrariCannyMargin g μ₂ :=
  ConvexBody.inscribedRadiusAt_mono (gwsBody_mono_of_le g hμ₁ hμ)

/-- Lipschitz continuity of `μ ↦ ferrariCannyMargin g μ` with constant `tangentialBound g`. -/
theorem ferrariCannyMargin_lipschitzWith (g : HardFingerGrasp nh) :
    LipschitzWith (tangentialBound g) (ferrariCannyMargin g) :=
  LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ by
    rw [Real.dist_eq, ferrariCannyMargin_def, ferrariCannyMargin_def]
    calc |(gwsBody g μ₁).inscribedRadiusAt 0 - (gwsBody g μ₂).inscribedRadiusAt 0|
        ≤ dist (gwsBody g μ₁) (gwsBody g μ₂) + ‖(0 : EuclideanSpace ℝ (Fin 6)) - 0‖ :=
          ConvexBody.abs_inscribedRadiusAt_sub_le (gwsBody g μ₁) (gwsBody g μ₂) 0 0
      _ = dist (gwsBody g μ₁) (gwsBody g μ₂) := by simp
      _ ≤ (tangentialBound g : ℝ) * |μ₁ - μ₂| := dist_gwsBody_le g μ₁ μ₂
      _ = (tangentialBound g : ℝ) * dist μ₁ μ₂ := by rw [Real.dist_eq]

/-- Continuity of `μ ↦ ferrariCannyMargin g μ`. -/
theorem continuous_ferrariCannyMargin (g : HardFingerGrasp nh) :
    Continuous (ferrariCannyMargin g) :=
  (ferrariCannyMargin_lipschitzWith g).continuous

/-- `ferrariCannyMargin g` satisfies the signed grasp-quality axiom (`def:graspqual`). -/
theorem isGraspQuality_ferrariCannyMargin (g : HardFingerGrasp nh) :
    IsGraspQuality (IsForceClosed g) (ferrariCannyMargin g) :=
  isGraspQuality_iff.mpr (ferrariCannyMargin_pos_iff_isForceClosed g)

/-! ### Baseline rescalings and FRoGGeR min-weight margin (`ssec:baselines`, `eq:minweight`) -/

/-- Unit-force normalized GWS body (`ssec:baselines`, `preprint.tex:774-780`), scaling each
primitive force to unit norm $\sqrt{1 + \mu^2}^{-1}$. -/
noncomputable def unitForceGwsBody (g : HardFingerGrasp nh) (μ : ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin 6)) :=
  (Real.sqrt (1 + μ ^ 2))⁻¹ • gwsBody g μ

/-- Definitional unfolding of `unitForceGwsBody`. -/
theorem unitForceGwsBody_def (g : HardFingerGrasp nh) (μ : ℝ) :
    unitForceGwsBody g μ = (Real.sqrt (1 + μ ^ 2))⁻¹ • gwsBody g μ := by rfl

/-- Exact scaling relation `(unitForceGwsBody g μ).inscribedRadiusAt 0 =
(Real.sqrt (1 + μ ^ 2))⁻¹ * ferrariCannyMargin g μ` (`preprint.tex:778-780`). -/
theorem inscribedRadiusAt_unitForceGwsBody (g : HardFingerGrasp nh) (μ : ℝ) :
    (unitForceGwsBody g μ).inscribedRadiusAt 0 =
      (Real.sqrt (1 + μ ^ 2))⁻¹ * ferrariCannyMargin g μ := by
  have hc_pos : 0 < (Real.sqrt (1 + μ ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsupp : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      (unitForceGwsBody g μ).innerSupportFun v - inner ℝ (v : EuclideanSpace ℝ (Fin 6)) 0 =
        (Real.sqrt (1 + μ ^ 2))⁻¹ *
          ((gwsBody g μ).innerSupportFun v - inner ℝ (v : EuclideanSpace ℝ (Fin 6)) 0) := by
    intro v
    simp only [inner_zero_right, sub_zero, unitForceGwsBody_def,
      ConvexBody.innerSupportFun_eq_supportFun_toDual]
    exact ConvexBody.supportFun_smul_eq_mul_of_nonneg hc_pos.le (gwsBody g μ) _
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 6)))
    (r := 1)).mpr zero_le_one
  obtain ⟨w₀, hw₀⟩ := (gwsBody g μ).nonempty
  have hle : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      -‖w₀‖ ≤ (gwsBody g μ).innerSupportFun v - inner ℝ (v : EuclideanSpace ℝ (Fin 6)) 0 := by
    intro v
    simp only [inner_zero_right, sub_zero]
    have hcs := abs_real_inner_le_norm w₀ (v : EuclideanSpace ℝ (Fin 6))
    rw [mem_sphere_zero_iff_norm.mp v.2, mul_one, abs_le] at hcs
    linarith [(gwsBody g μ).inner_le_innerSupportFun v hw₀]
  have hbdd : BddBelow ((fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 ↦
      (gwsBody g μ).innerSupportFun v - inner ℝ (v : EuclideanSpace ℝ (Fin 6)) 0) ''
        Set.univ) := ⟨-‖w₀‖, by rintro _ ⟨v, -, rfl⟩; exact hle v⟩
  have hbdd_u : BddBelow ((fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 ↦
      (unitForceGwsBody g μ).innerSupportFun v - inner ℝ (v : EuclideanSpace ℝ (Fin 6)) 0) ''
        Set.univ) :=
    ⟨(Real.sqrt (1 + μ ^ 2))⁻¹ * (-‖w₀‖), by
      rintro _ ⟨v, -, rfl⟩; dsimp only; rw [hsupp v]
      exact mul_le_mul_of_nonneg_left (hle v) hc_pos.le⟩
  rw [ConvexBody.inscribedRadiusAt_def, ferrariCannyMargin_def, ConvexBody.inscribedRadiusAt_def]
  refine le_antisymm ?_ ?_
  · rw [← inv_mul_le_iff₀ hc_pos]
    refine le_csInf ⟨_, ⟨⟨v₀, hv₀⟩, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    dsimp only
    rw [inv_mul_le_iff₀ hc_pos, ← hsupp v]
    exact csInf_le hbdd_u ⟨v, mem_univ _, rfl⟩
  · refine le_csInf ⟨_, ⟨⟨v₀, hv₀⟩, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    dsimp only
    rw [hsupp v]
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨v, mem_univ _, rfl⟩) hc_pos.le

/-- Unit-force rescaling preserves strict positivity, nonnegativity, and pairwise ranking at a
fixed friction `μ` (`preprint.tex:778-780`). -/
theorem unitForceGwsBody_sign_and_order {nh' : ℕ}
    (g : HardFingerGrasp nh) (g' : HardFingerGrasp nh') (μ : ℝ) :
    (0 < (unitForceGwsBody g μ).inscribedRadiusAt 0 ↔ 0 < ferrariCannyMargin g μ) ∧
    ((unitForceGwsBody g μ).inscribedRadiusAt 0 ≤ (unitForceGwsBody g' μ).inscribedRadiusAt 0 ↔
      ferrariCannyMargin g μ ≤ ferrariCannyMargin g' μ) := by
  have hc_pos : 0 < (Real.sqrt (1 + μ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [inscribedRadiusAt_unitForceGwsBody, inscribedRadiusAt_unitForceGwsBody]
  exact ⟨mul_pos_iff_of_pos_left hc_pos, mul_le_mul_iff_right₀ hc_pos⟩

private lemma bddAbove_minWeightMargin_set (g : HardFingerGrasp nh) (μ : ℝ) :
    BddAbove {ℓ : ℝ | ∃ α : Fin g.nc × Fin g.ns → ℝ,
      (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧ (∑ p, α p • primitiveWrench g μ p = 0) ∧
      ∀ p, ℓ ≤ α p} := by
  refine ⟨1, ?_⟩
  rintro ℓ ⟨α, hα_nn, hα_sum, -, hℓ⟩
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (Fin g.nc × Fin g.ns))
  have hp₀ : α p₀ ≤ 1 :=
    (Finset.single_le_sum (fun p _ ↦ hα_nn p) (Finset.mem_univ p₀)).trans_eq hα_sum
  exact (hℓ p₀).trans hp₀

/-- Upper bound `minWeightMargin g μ ≤ (g.nc * g.ns : ℝ)⁻¹` on the FRoGGeR min-weight margin. -/
theorem minWeightMargin_le_inv_card (g : HardFingerGrasp nh) (μ : ℝ) :
    minWeightMargin g μ ≤ ((g.nc * g.ns : ℕ) : ℝ)⁻¹ := by
  have hcard : 0 < ((g.nc * g.ns : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos g.nc_pos g.ns_pos
  set S : Set ℝ := {ℓ : ℝ | ∃ α : Fin g.nc × Fin g.ns → ℝ,
    (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧ (∑ p, α p • primitiveWrench g μ p = 0) ∧
    ∀ p, ℓ ≤ α p}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [minWeightMargin_def, show {ℓ : ℝ | ∃ α : Fin g.nc × Fin g.ns → ℝ,
        (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧ (∑ p, α p • primitiveWrench g μ p = 0) ∧
        ∀ p, ℓ ≤ α p} = ∅ from hS, Real.sSup_empty]
    positivity
  · refine csSup_le hS ?_
    rintro ℓ ⟨α, -, hα_sum, -, hℓ⟩
    have hsum : ∑ _ : Fin g.nc × Fin g.ns, ℓ ≤ ∑ p, α p := Finset.sum_le_sum fun p _ ↦ hℓ p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, hα_sum] at hsum
    rw [← one_div, le_div_iff₀ hcard]
    simpa [mul_comm] using hsum

/-- Under full-dimensional wrench span, strictly positive FRoGGeR min-weight margin is equivalent
to force closure (`0 ∈ interior (gwsBody g μ)`). -/
theorem isForceClosed_iff_pos_minWeightMargin (g : HardFingerGrasp nh) (μ : ℝ)
    (hspan : affineSpan ℝ (Set.range (primitiveWrench g μ)) = ⊤) :
    IsForceClosed g μ ↔ 0 < minWeightMargin g μ := by
  rw [isForceClosed_iff, gwsBody_def, ConvexBody.coe_finRangeHullBody]
  constructor
  · intro h0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
    set m : ℕ := Fintype.card (Fin g.nc × Fin g.ns)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
    set c : EuclideanSpace ℝ (Fin 6) :=
      ∑ p : Fin g.nc × Fin g.ns, (m : ℝ)⁻¹ • primitiveWrench g μ p
    let t : ℝ := r / (2 * (‖c‖ + 1))
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have hz_mem : (0 : EuclideanSpace ℝ (Fin 6)) + t • (0 - c) ∈
        convexHull ℝ (Set.range (primitiveWrench g μ)) := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, zero_add, zero_sub, norm_smul, norm_neg,
        Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖c‖ + 1))]
      nlinarith [norm_nonneg c]
    rw [convexHull_range_eq_exists_affineCombination] at hz_mem
    obtain ⟨s, w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := hz_mem
    rw [Finset.affineCombination_eq_linear_combination s (primitiveWrench g μ) w₀ hw₀_sum]
      at hw₀_eq
    classical
    let w : Fin g.nc × Fin g.ns → ℝ := fun p ↦ if p ∈ s then w₀ p else 0
    have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ by dsimp [w]; split_ifs with h <;> [exact hw₀_nn p h; rfl]
    have hw_sum : ∑ p, w p = 1 := by
      dsimp [w]; rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hw_eq : ∑ p, w p • primitiveWrench g μ p = t • (-c) := by
      simp_rw [w, ite_smul, zero_smul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simpa using hw₀_eq
    have h1pt : 0 < 1 + t := by linarith
    let α : Fin g.nc × Fin g.ns → ℝ := fun p ↦ (1 + t)⁻¹ * w p + (t * (1 + t)⁻¹) * (m : ℝ)⁻¹
    let ℓ : ℝ := (t * (1 + t)⁻¹) * (m : ℝ)⁻¹
    have hℓ_pos : 0 < ℓ := by positivity
    have hα_ge : ∀ p, ℓ ≤ α p := fun p ↦
      le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr h1pt.le) (hw_nn p))
    have hα_nn : ∀ p, 0 ≤ α p := fun p ↦ hℓ_pos.le.trans (hα_ge p)
    have hα_sum : ∑ p, α p = 1 := by
      simp only [α, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change (1 + t)⁻¹ * 1 + t * (1 + t)⁻¹ * ((m : ℝ) * (m : ℝ)⁻¹) = 1
      rw [mul_inv_cancel₀ hm_pos.ne']; field_simp
    have hα_eq : ∑ p, α p • primitiveWrench g μ p = 0 := by
      simp_rw [α, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hw_eq]
      have hc' : (m : ℝ)⁻¹ • ∑ p : Fin g.nc × Fin g.ns, primitiveWrench g μ p = c := by
        rw [Finset.smul_sum]
      rw [hc', smul_smul, smul_smul, smul_neg, neg_add_eq_zero, mul_comm]
    refine hℓ_pos.trans_le ?_
    exact le_csSup (bddAbove_minWeightMargin_set g μ) ⟨α, hα_nn, hα_sum, hα_eq, hα_ge⟩
  · intro hmin
    have hS : {ℓ : ℝ | ∃ α : Fin g.nc × Fin g.ns → ℝ,
        (∀ p, 0 ≤ α p) ∧ (∑ p, α p = 1) ∧ (∑ p, α p • primitiveWrench g μ p = 0) ∧
        ∀ p, ℓ ≤ α p}.Nonempty := by
      by_contra hne
      rw [minWeightMargin_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty] at hmin
      exact lt_irrefl 0 hmin
    obtain ⟨ℓ, ⟨α, -, hα_sum, hα_eq, hℓ⟩, hℓ_pos⟩ := exists_lt_of_lt_csSup hS hmin
    have hint_ne : (interior (convexHull ℝ (Set.range (primitiveWrench g μ)))).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
    obtain ⟨z, hz⟩ := hint_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hz_mem : z ∈ convexHull ℝ (Set.range (primitiveWrench g μ)) := interior_subset hz
    rw [convexHull_range_eq_exists_affineCombination] at hz_mem
    obtain ⟨s, β₀, hβ₀_nn, hβ₀_sum, hβ₀_eq⟩ := hz_mem
    rw [Finset.affineCombination_eq_linear_combination s (primitiveWrench g μ) β₀ hβ₀_sum]
      at hβ₀_eq
    classical
    let β : Fin g.nc × Fin g.ns → ℝ := fun p ↦ if p ∈ s then β₀ p else 0
    have hβ_nn : ∀ p, 0 ≤ β p := fun p ↦ by dsimp [β]; split_ifs with h <;> [exact hβ₀_nn p h; rfl]
    have hβ_sum : ∑ p, β p = 1 := by
      dsimp [β]; rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hβ_eq : ∑ p, β p • primitiveWrench g μ p = z := by
      simp_rw [β, ite_smul, zero_smul]
      rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty β + 1
    have hM_pos : 0 < M := by
      have hp0 := (inferInstance : Nonempty (Fin g.nc × Fin g.ns)).some
      have : 0 ≤ β hp0 := hβ_nn hp0
      have hle : β hp0 ≤ Finset.univ.sup' Finset.univ_nonempty β :=
        Finset.le_sup' β (Finset.mem_univ hp0)
      linarith
    let t : ℝ := ℓ / (2 * M)
    have ht_pos : 0 < t := div_pos hℓ_pos (by positivity)
    have hγ_nn : ∀ p, 0 ≤ (1 + t) * α p - t * β p := fun p ↦ by
      have h1 : t * β p ≤ (ℓ / (2 * M)) * M :=
        mul_le_mul_of_nonneg_left ((Finset.le_sup' β (Finset.mem_univ p)).trans (by linarith))
          ht_pos.le
      have h2 : (ℓ / (2 * M)) * M = ℓ / 2 := by field_simp [hM_pos.ne']
      have h3 : ℓ / 2 ≤ (1 + t) * α p := by nlinarith [hℓ p, ht_pos]
      linarith
    have hγ_sum : ∑ p, ((1 + t) * α p - t * β p) = 1 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hα_sum, hβ_sum]
      ring
    have hw_mem : (-t) • z ∈ convexHull ℝ (Set.range (primitiveWrench g μ)) := by
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, fun p ↦ (1 + t) * α p - t * β p, fun p _ ↦ hγ_nn p, hγ_sum, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination Finset.univ (primitiveWrench g μ) _ hγ_sum]
      simp_rw [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hα_eq, hβ_eq,
        smul_zero, zero_sub, neg_smul]
    have h1pt : 0 < 1 + t := by linarith
    let θ : ℝ := t / (1 + t)
    have hθ_pos : 0 < θ := div_pos ht_pos h1pt
    have hθ_lt : θ < 1 := (div_lt_one h1pt).mpr (by linarith)
    refine mem_interior.mpr ⟨Metric.ball 0 (θ * r), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos hθ_pos hr)⟩
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    let u : EuclideanSpace ℝ (Fin 6) := z + θ⁻¹ • x
    have hu_ball : u ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le)]
      calc θ⁻¹ * ‖x‖ < θ⁻¹ * (θ * r) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hθ_pos)
        _ = r := inv_mul_cancel_left₀ hθ_pos.ne' r
    have hu_mem : u ∈ convexHull ℝ (Set.range (primitiveWrench g μ)) :=
      interior_subset (hball hu_ball)
    have hx_comb : θ • u + (1 - θ) • ((-t) • z) = x := by
      dsimp [u, θ]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul, smul_smul, mul_neg, neg_smul]
      have hcoef : t / (1 + t) - (1 - t / (1 + t)) * t = 0 := by field_simp [h1pt.ne']; ring
      trans (t / (1 + t) - (1 - t / (1 + t)) * t) • z + x
      · module
      · rw [hcoef, zero_smul, zero_add]
    rw [← hx_comb]
    exact (convex_convexHull ℝ _) hu_mem hw_mem hθ_pos.le (sub_nonneg.mpr hθ_lt.le) (by ring)

end NonemptyContacts

end Papers.arxiv_2607_25049

end
