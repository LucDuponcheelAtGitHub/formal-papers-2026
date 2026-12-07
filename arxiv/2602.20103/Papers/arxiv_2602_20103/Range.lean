module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.AffineGeometry
public import Papers.arxiv_2602_20103.PrimalDualMdv

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Range of the Second-Order Limit Map $\Psi(\bar{Z}; \cdot)$ (Section 7.2)

Formalizes Section 7.2 (`sections/mdvZ_range.tex`, lines 47–177) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. **Lemmas 8–10** (`lem:mdvZ-range:ri-aff-1`, `lem:mdvZ-range:ri-aff-2`,
   `lem:mdvZ-range:ri-aff-3`): 1-to-1 recalls `lem_mdvZ_range_ri_aff_1`,
   `lem_mdvZ_range_ri_aff_2`, and `lem_mdvZ_range_ri_aff_3` of the affine-hull and
   relative-interior identities established in `AffineGeometry.lean`.
2. **Proposition 8 (`prop:mdvZ-range:one-side-unique`)**: under strict complementarity, if either
   the primal optimal set $\mathcal{X}_\star$ or the dual optimal set $\mathcal{S}_\star$ is a
   singleton, then for every $\bar{H} \in \mathcal{C}(\bar{Z})$,
   $\phi_{\mathsf{P}}(\bar{Z}; \bar{H}) \in \mathrm{aff}(\mathcal{C}_X)$,
   $-\sigma \phi_{\mathsf{D}}(\bar{Z}; \bar{H}) \in \mathrm{aff}(\mathcal{C}_S)$, and
   $\Psi(\bar{Z}; \bar{H}) \in \mathrm{aff}(\mathcal{C}(\bar{Z}))$ (both in aligned
   strict-complementarity coordinates and coordinate-free form).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20103

open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix Pointwise

/-! ### 1. Relative-interior and affine-hull recalls (Lemmas 8–10) -/

section AffineHullRecalls

/-- **Lemma 8 (`lem:mdvZ-range:ri-aff-1`)**: if `S ⊆ M` contains `Metric.ball x̄ ε ∩ M` for some
`x̄ ∈ M` and `0 < ε`, then `affineSpan ℝ S = M`. -/
theorem lem_mdvZ_range_ri_aff_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : AffineSubspace ℝ H} {S : Set H} (hSM : S ⊆ (M : Set H)) {xbar : H} (hxbar : xbar ∈ M)
    {ε : ℝ} (hε : 0 < ε) (hball : Metric.ball xbar ε ∩ (M : Set H) ⊆ S) :
    affineSpan ℝ S = M :=
  affineSpan_eq_of_ball_inter_subset hSM hxbar hε hball

/-- **Lemma 9 (`lem:mdvZ-range:ri-aff-2`)**: if
`(intrinsicInterior ℝ C₁ ∩ intrinsicInterior ℝ C₂).Nonempty`, then
`affineSpan ℝ (C₁ ∩ C₂) = affineSpan ℝ C₁ ⊓ affineSpan ℝ C₂`. -/
theorem lem_mdvZ_range_ri_aff_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C₁ C₂ : Set H} (hri : (intrinsicInterior ℝ C₁ ∩ intrinsicInterior ℝ C₂).Nonempty) :
    affineSpan ℝ (C₁ ∩ C₂) = affineSpan ℝ C₁ ⊓ affineSpan ℝ C₂ :=
  affineSpan_inter_eq_inf_of_intrinsicInterior_inter_nonempty hri

/-- **Lemma 10 (`lem:mdvZ-range:ri-aff-3`)**: the affine hull of a Minkowski sum equals the
Minkowski sum of the affine hulls, `affineSpan ℝ (C₁ + C₂) = affineSpan ℝ C₁ + affineSpan ℝ C₂`. -/
theorem lem_mdvZ_range_ri_aff_3 {H : Type*} [AddCommGroup H] [Module ℝ H] (C₁ C₂ : Set H) :
    (affineSpan ℝ (C₁ + C₂) : Set H) = (affineSpan ℝ C₁ : Set H) + (affineSpan ℝ C₂ : Set H) :=
  coe_affineSpan_add C₁ C₂

end AffineHullRecalls

/-! ### 2. Range of $\Psi(\bar{Z}; \cdot)$ under one-sided optimal uniqueness (Proposition 8) -/

section RangeOneSideUnique
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma norm_principalSubmatrix_le (p : n → Prop) [DecidablePred p] (M : SymmFrobenius n) :
    ‖principalSubmatrix p M‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  rw [SymmFrobenius.norm_sq_eq_sum_sq, SymmFrobenius.norm_sq_eq_sum_sq]
  have h1 : ∑ i : {k // p k}, ∑ j : {k // p k}, (principalSubmatrix p M).toMatrix i j ^ 2 =
      ∑ i : n, ∑ j : n, if p i ∧ p j then M.toMatrix i j ^ 2 else 0 := by
    rw [sum_eq_sum_subtype_of_zero p _ fun i hi ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_sum_subtype_of_zero p _ fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [i.2, j.2]
  rw [h1]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

private lemma exists_ball_posSemidef_of_posDef {α : Type*} [Fintype α]
    {A₀ : SymmFrobenius α} (hA₀ : A₀.toMatrix.PosDef) :
    ∃ ε > 0, ∀ A : SymmFrobenius α, ‖A - A₀‖ < ε → A.toMatrix.PosSemidef := by
  classical
  by_cases hne : IsEmpty α
  · refine ⟨1, zero_lt_one, fun A _ ↦ ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨A.isHermitian_toMatrix, fun x ↦ ?_⟩
    simp [Subsingleton.elim x 0]
  rw [not_isEmpty_iff] at hne
  obtain ⟨Q, e, hA₀_eq⟩ := exists_conjOrth_eq_diagSymm A₀
  have he_pos : ∀ i, 0 < e i := by
    rw [← Matrix.posDef_diagonal_iff, ← toMatrix_diagSymm, ← posDef_conjOrth_iff Q]
    rwa [← hA₀_eq]
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty e
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ he_pos i
  have hμ_le : ∀ i, μ ≤ e i := fun i ↦ Finset.inf'_le e (Finset.mem_univ i)
  refine ⟨μ, hμ_pos, fun A hA ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨A.isHermitian_toMatrix, fun v ↦ ?_⟩
  rw [star_trivial]
  let Δ := A - A₀
  have hA_eq : A.toMatrix = A₀.toMatrix + Δ.toMatrix := by simp [Δ]
  rw [hA_eq, Matrix.add_mulVec, dotProduct_add]
  have hv_A₀ : μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A₀.toMatrix *ᵥ v) := by
    let w : α → ℝ := Q.1ᵀ *ᵥ v
    have hw_norm : w ⬝ᵥ w = v ⬝ᵥ v := by
      simp only [w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, orth_mul_transpose, Matrix.one_mulVec]
    have hquad : v ⬝ᵥ (A₀.toMatrix *ᵥ v) = ∑ i : α, e i * w i ^ 2 := by
      rw [hA₀_eq, conjOrth_toMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change w ⬝ᵥ (Matrix.diagonal e *ᵥ w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad, ← hw_norm, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hμ_le i) (sq_nonneg _)
  have hv_Δ : |v ⬝ᵥ (Δ.toMatrix *ᵥ v)| ≤ ‖Δ‖ * (v ⬝ᵥ v) := by
    have hquad : |v ⬝ᵥ (Δ.toMatrix *ᵥ v)| ≤
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (α × α)),
          |v p.1 * v p.2| * |Δ.toMatrix p.1 p.2| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_product']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [show v p.1 * (Δ.toMatrix p.1 p.2 * v p.2) = (v p.1 * v p.2) * Δ.toMatrix p.1 p.2 by
        ring, abs_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ : Finset (α × α))
      (fun p ↦ |v p.1 * v p.2|) (fun p ↦ |Δ.toMatrix p.1 p.2|)
    have hsum_v : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (α × α)), |v p.1 * v p.2| ^ 2 =
        (v ⬝ᵥ v) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [sq_abs, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct, sq]
    have hsum_Δ : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (α × α)), |Δ.toMatrix p.1 p.2| ^ 2 =
        ‖Δ‖ ^ 2 := by
      rw [Finset.sum_product, SymmFrobenius.norm_sq_eq_sum_sq]
      simp only [sq_abs]
    rw [hsum_v, hsum_Δ] at hcs
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hsum_le : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (α × α)),
        |v p.1 * v p.2| * |Δ.toMatrix p.1 p.2| ≤ ‖Δ‖ * (v ⬝ᵥ v) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) hvv)
      rw [mul_pow, mul_comm (‖Δ‖ ^ 2) ((v ⬝ᵥ v) ^ 2)]
      exact hcs
    exact hquad.trans hsum_le
  have hneg : -(‖Δ‖ * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (Δ.toMatrix *ᵥ v) := (abs_le.mp hv_Δ).1
  have hdiff : 0 ≤ (μ - ‖Δ‖) * (v ⬝ᵥ v) :=
    mul_nonneg (sub_nonneg.mpr hA.le) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  linarith

private lemma mem_intrinsicInterior_of_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : AffineSubspace ℝ H} {S : Set H}
    (hSM : S ⊆ (M : Set H)) {xbar : H} (hxbar : xbar ∈ M) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball xbar ε ∩ (M : Set H) ⊆ S) :
    xbar ∈ intrinsicInterior ℝ S := by
  have hspan := lem_mdvZ_range_ri_aff_1 hSM hxbar hε hball
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan]
  refine ⟨hxbar, ?_⟩
  filter_upwards [Metric.ball_mem_nhds xbar hε] with y hy hyM
  exact hball ⟨hy, hyM⟩

private lemma mem_intrinsicInterior_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : Submodule ℝ H) {x : H} (hx : x ∈ L) :
    x ∈ intrinsicInterior ℝ (L : Set H) := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ (L : Set H) hx, Filter.Eventually.of_forall fun y hy ↦ ?_⟩
  exact (affineSpan_le (k := ℝ) (V := H) (P := H) (s := (L : Set H))
    (Q := L.toAffineSubspace)).mpr (fun _ h ↦ h) hy

end RangeOneSideUnique

section Helpers

private lemma diag_pos_of_posDef_principalSubmatrix {n : Type*} [Finite n]
    {p : n → Prop} {M : SymmFrobenius n}
    (hM : (principalSubmatrix p M).toMatrix.PosDef) {i : n} (hi : p i) :
    0 < M.toMatrix i i := by
  classical
  let _ := Fintype.ofFinite n
  let v : {k // p k} → ℝ := Pi.single ⟨i, hi⟩ 1
  have hv : v ≠ 0 := fun h ↦ by
    have h1 := congrFun h ⟨i, hi⟩
    simp [v] at h1
  have hpos := hM.dotProduct_mulVec_pos hv
  rw [star_trivial] at hpos
  simpa [v, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos

end Helpers

section RangeOneSideUnique

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma pos_of_isP_of_subsingleton_primalOptSet [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.primalOptSet) {i : n} (hi : isP i) :
    0 < d i := by
  have hXeq : Zbar.posPart = Xsc := hUnique hAlign.Xbar_mem_primalOptSet hAlign.Xsc_mem
  have hpos : 0 < Xsc.toMatrix i i := diag_pos_of_posDef_principalSubmatrix hAlign.Xsc_posDef hi
  rw [← hXeq, hAlign.Zbar_eq, posPart_diagSymm, toMatrix_diagSymm, Matrix.diagonal_apply_eq] at hpos
  exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)

private lemma neg_of_not_isP_of_subsingleton_dualOptSet [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.dualOptSet) {i : n} (hi : ¬ isP i) :
    d i < 0 := by
  have hSeq : σ⁻¹ • (-Zbar.negPart) = Ssc := hUnique hAlign.Sbar_mem_dualOptSet hAlign.Ssc_mem
  have hpos : 0 < Ssc.toMatrix i i := diag_pos_of_posDef_principalSubmatrix hAlign.Ssc_posDef hi
  rw [← hSeq, hAlign.Zbar_eq, diagSymm_negPart_scaled, toMatrix_diagSymm,
    Matrix.diagonal_apply_eq] at hpos
  have hneg : 0 < -min (d i) 0 :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hAlign.sigma_pos)).mp hpos
  have hmin : min (d i) 0 < 0 := neg_pos.mp hneg
  exact (min_lt_iff.mp hmin).resolve_right (lt_irrefl 0)

private lemma mem_coneCX_of_mem_coneKPX_of_subsingleton_primalOptSet [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.primalOptSet)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0)
    {W : SymmFrobenius n} (hW : W ∈ P.coneKPX isP d Q0 e0) :
    W ∈ P.coneCX isP d := by
  let _ := Classical.decPred (fun i ↦ d i = 0 ∧ isP i)
  have hnotP : ∀ i, d i = 0 → ¬ isP i := fun i hi0 hpi ↦
    (pos_of_isP_of_subsingleton_primalOptSet hAlign hUnique hpi).ne' hi0
  obtain ⟨hWA, hWneg, hWhat_0, _⟩ := (P.mem_coneKPX_iff isP d Q0 e0 W).mp hW
  have hWhat_all : arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W) =
      0 := by
    ext a b
    have ha : ¬ isP a.1 := hnotP a.1 a.2
    have hb : ¬ isP b.1 := hnotP b.1 b.2
    rcases lt_or_eq_of_le (he0_D a ha) with ha0 | ha0
    · exact hWhat_0 a b (Or.inl ha0)
    · rcases lt_or_eq_of_le (he0_D b hb) with hb0 | hb0
      · exact hWhat_0 a b (Or.inr (Or.inl hb0))
      · exact hWhat_0 a b (Or.inr (Or.inr ⟨ha0, hb0, Or.inl ha⟩))
  have hW0_zero : principalSubmatrix (fun i ↦ d i = 0) W = 0 := by
    have h1 := congrArg (arxiv_2602_20103.conjOrth Q0) hWhat_all
    rw [conjOrth_conjOrth_inv] at h1
    rw [h1]; ext a b; simp [conjOrth_toMatrix]
  have hW_zero0 : ∀ i j, d i = 0 → d j = 0 → W.toMatrix i j = 0 := fun i j hi hj ↦ by
    have h := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨i, hi⟩ ⟨j, hj⟩) hW0_zero
    simpa using h
  refine (P.mem_coneCX_iff isP d W).mpr ⟨hWA, hWneg, fun i j hi hj _ ↦ hW_zero0 i j hi hj, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) W).isHermitian_toMatrix, fun v ↦ ?_⟩
  have hempty : IsEmpty {i // d i = 0 ∧ isP i} :=
    ⟨fun a ↦ hnotP a.1 a.2.1 a.2.2⟩
  simp [Subsingleton.elim v 0]

private lemma mem_coneCS_of_mem_coneKPS_of_subsingleton_dualOptSet [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.dualOptSet)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a)
    {W : SymmFrobenius n} (hW : W ∈ P.coneKPS isP d Q0 e0) :
    W ∈ P.coneCS isP d := by
  let _ := Classical.decPred (fun i ↦ d i = 0 ∧ ¬ isP i)
  have hisP : ∀ i, d i = 0 → isP i := fun i hi0 ↦
    by_contra fun hni ↦ (neg_of_not_isP_of_subsingleton_dualOptSet hAlign hUnique hni).ne hi0
  obtain ⟨hWP, hWpos, hWhat_0, _⟩ := (P.mem_coneKPS_iff isP d Q0 e0 W).mp hW
  have hWhat_all : arxiv_2602_20103.conjOrth Q0⁻¹ (principalSubmatrix (fun i ↦ d i = 0) W) =
      0 := by
    ext a b
    have ha : isP a.1 := hisP a.1 a.2
    have hb : isP b.1 := hisP b.1 b.2
    rcases eq_or_lt_of_le (he0_P a ha) with ha0 | ha0
    · rcases eq_or_lt_of_le (he0_P b hb) with hb0 | hb0
      · exact hWhat_0 a b (Or.inr (Or.inr ⟨ha0.symm, hb0.symm, Or.inl ha⟩))
      · exact hWhat_0 a b (Or.inr (Or.inl hb0))
    · exact hWhat_0 a b (Or.inl ha0)
  have hW0_zero : principalSubmatrix (fun i ↦ d i = 0) W = 0 := by
    have h1 := congrArg (arxiv_2602_20103.conjOrth Q0) hWhat_all
    rw [conjOrth_conjOrth_inv] at h1
    rw [h1]; ext a b; simp [conjOrth_toMatrix]
  have hW_zero0 : ∀ i j, d i = 0 → d j = 0 → W.toMatrix i j = 0 := fun i j hi hj ↦ by
    have h := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix ⟨i, hi⟩ ⟨j, hj⟩) hW0_zero
    simpa using h
  refine (P.mem_coneCS_iff isP d W).mpr ⟨hWP, hWpos, fun i j hi hj _ ↦ hW_zero0 i j hi hj, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) W).isHermitian_toMatrix.neg, fun v ↦ ?_⟩
  have hempty : IsEmpty {i // d i = 0 ∧ ¬ isP i} :=
    ⟨fun a ↦ a.2.2 (hisP a.1 a.2.1)⟩
  simp [Subsingleton.elim v 0]

private lemma mem_affineSpan_coneCS_of_subsingleton_primalOptSet [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.primalOptSet)
    {W : SymmFrobenius n} (hWP : P.projAPerp W = 0)
    (hWpos : ∀ i j, (0 < d i ∨ 0 < d j) → W.toMatrix i j = 0) :
    W ∈ (affineSpan ℝ (P.coneCS isP d : Set (SymmFrobenius n)) : Set (SymmFrobenius n)) := by
  let _ := Classical.decPred (fun i ↦ d i = 0 ∧ ¬ isP i)
  have hnotP : ∀ i, d i = 0 → ¬ isP i := fun i hi0 hpi ↦
    (pos_of_isP_of_subsingleton_primalOptSet hAlign hUnique hpi).ne' hi0
  let C₁ : Set (SymmFrobenius n) := {H | P.projAPerp H = 0}
  let C₂ : Set (SymmFrobenius n) :=
    {H | (∀ i j, (0 < d i ∨ 0 < d j) → H.toMatrix i j = 0) ∧
      (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef}
  have hCS_eq : (P.coneCS isP d : Set (SymmFrobenius n)) = C₁ ∩ C₂ := by
    ext H
    simp only [SetLike.mem_coe, P.mem_coneCS_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, C₁, C₂]
    refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, fun i j hi hj hp ↦ ?_,
      h4⟩⟩
    rcases hp with h | h
    · exact False.elim (hnotP i hi h)
    · exact False.elim (hnotP j hj h)
  let L₁ : Submodule ℝ (SymmFrobenius n) := LinearMap.ker P.projAPerp.toLinearMap
  have hC₁_eq : C₁ = (L₁ : Set (SymmFrobenius n)) := rfl
  let L₂ : Submodule ℝ (SymmFrobenius n) :=
    { carrier := {H | ∀ i j, (0 < d i ∨ 0 < d j) → H.toMatrix i j = 0}
      add_mem' := fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
      zero_mem' := fun i j _ ↦ by simp
      smul_mem' := fun c A hA i j hij ↦ by simp [hA i j hij] }
  have hC₂_sub : C₂ ⊆ (L₂.toAffineSubspace : Set (SymmFrobenius n)) := fun H hH ↦ hH.1
  let Sbar := σ⁻¹ • (-Zbar.negPart)
  let x₀ : SymmFrobenius n := Sbar - Ssc
  have hx₀_L₁ : x₀ ∈ L₁ := by
    change P.projAPerp (Sbar - Ssc) = 0
    have hSbar_C : P.projAPerp (Sbar - P.C) = 0 :=
      (P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem ▸ hAlign.Sbar_mem_dualOptSet).1
    have hSsc_C : P.projAPerp (Ssc - P.C) = 0 :=
      (P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem ▸ hAlign.Ssc_mem).1
    rw [show Sbar - Ssc = (Sbar - P.C) - (Ssc - P.C) by abel, map_sub, hSbar_C, hSsc_C, sub_self]
  have hx₀_L₂ : x₀ ∈ L₂.toAffineSubspace := by
    change ∀ i j, (0 < d i ∨ 0 < d j) → (Sbar - Ssc).toMatrix i j = 0
    intro i j hij
    have hij' := hij.imp hAlign.isP_of_pos hAlign.isP_of_pos
    rw [map_sub, Matrix.sub_apply, hAlign.dual_zero_of_isP hAlign.Sbar_mem_dualOptSet hij',
      hAlign.Ssc_zero i j hij', sub_zero]
  have hSbar_zero : principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Sbar = 0 := by
    ext a b
    have hSbar_diag : Sbar = diagSymm (fun i ↦ σ⁻¹ * (-min (d i) 0)) := by
      dsimp only [Sbar]; rw [hAlign.Zbar_eq, diagSymm_negPart_scaled]
    rw [toMatrix_principalSubmatrix_apply, hSbar_diag, toMatrix_diagSymm, Matrix.diagonal_apply,
      map_zero, Matrix.zero_apply]
    by_cases hab : a = b
    · subst hab; simp [a.2.1]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hne]
  have hx₀_pd :
      (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) x₀).toMatrix).PosDef := by
    have hsub : -(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) x₀).toMatrix =
        (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Ssc).toMatrix := by
      have hmap : principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) x₀ =
          principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Sbar -
            principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) Ssc :=
        SymmFrobenius.ext fun a b ↦ by simp [x₀]
      rw [hmap, hSbar_zero, zero_sub, map_neg, neg_neg]
    rw [hsub]
    exact posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Ssc_posDef
  let A₀ : SymmFrobenius {i // d i = 0 ∧ ¬ isP i} :=
    -principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) x₀
  have hA₀_pd : A₀.toMatrix.PosDef := hx₀_pd
  obtain ⟨ε, hε, hball⟩ := exists_ball_posSemidef_of_posDef hA₀_pd
  have hball_C₂ : Metric.ball x₀ ε ∩ (L₂.toAffineSubspace : Set (SymmFrobenius n)) ⊆ C₂ := by
    rintro H ⟨hHball, hHL₂⟩
    refine ⟨hHL₂, ?_⟩
    have hnorm : ‖(-principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H) - A₀‖ < ε := by
      rw [show (-principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H) - A₀ =
          -principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) (H - x₀) from
          SymmFrobenius.ext fun a b ↦ by simp [A₀]; ring]
      rw [norm_neg]
      exact (norm_principalSubmatrix_le _ _).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hHball)
    simpa using hball (-principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H) hnorm
  have hx₀_ri₁ : x₀ ∈ intrinsicInterior ℝ C₁ := by
    rw [hC₁_eq]; exact mem_intrinsicInterior_submodule L₁ hx₀_L₁
  have hx₀_ri₂ : x₀ ∈ intrinsicInterior ℝ C₂ :=
    mem_intrinsicInterior_of_ball hC₂_sub hx₀_L₂ hε hball_C₂
  have hspan_C₂ : affineSpan ℝ C₂ = L₂.toAffineSubspace :=
    lem_mdvZ_range_ri_aff_1 hC₂_sub hx₀_L₂ hε hball_C₂
  rw [hCS_eq, coe_affineSpan_inter_eq_inter ⟨x₀, hx₀_ri₁, hx₀_ri₂⟩, hC₁_eq,
    affineSpan_eq_toAffineSubspace_span_of_zero_mem L₁.zero_mem, Submodule.span_eq L₁,
    hspan_C₂]
  exact ⟨hWP, hWpos⟩

private lemma mem_affineSpan_coneCX_of_subsingleton_dualOptSet [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.dualOptSet)
    {W : SymmFrobenius n} (hWA : P.projA W = 0)
    (hWneg : ∀ i j, (d i < 0 ∨ d j < 0) → W.toMatrix i j = 0) :
    W ∈ (affineSpan ℝ (P.coneCX isP d : Set (SymmFrobenius n)) : Set (SymmFrobenius n)) := by
  let _ := Classical.decPred (fun i ↦ d i = 0 ∧ isP i)
  have hisP : ∀ i, d i = 0 → isP i := fun i hi0 ↦
    by_contra fun hni ↦ (neg_of_not_isP_of_subsingleton_dualOptSet hAlign hUnique hni).ne hi0
  let C₁ : Set (SymmFrobenius n) := {H | P.projA H = 0}
  let C₂ : Set (SymmFrobenius n) :=
    {H | (∀ i j, (d i < 0 ∨ d j < 0) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef}
  have hCX_eq : (P.coneCX isP d : Set (SymmFrobenius n)) = C₁ ∩ C₂ := by
    ext H
    simp only [SetLike.mem_coe, P.mem_coneCX_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, C₁, C₂]
    refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, fun i j hi hj hnp ↦ ?_,
      h4⟩⟩
    rcases hnp with h | h
    · exact False.elim (h (hisP i hi))
    · exact False.elim (h (hisP j hj))
  let L₁ : Submodule ℝ (SymmFrobenius n) := LinearMap.ker P.projA.toLinearMap
  have hC₁_eq : C₁ = (L₁ : Set (SymmFrobenius n)) := rfl
  let L₂ : Submodule ℝ (SymmFrobenius n) :=
    { carrier := {H | ∀ i j, (d i < 0 ∨ d j < 0) → H.toMatrix i j = 0}
      add_mem' := fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
      zero_mem' := fun i j _ ↦ by simp
      smul_mem' := fun c A hA i j hij ↦ by simp [hA i j hij] }
  have hC₂_sub : C₂ ⊆ (L₂.toAffineSubspace : Set (SymmFrobenius n)) := fun H hH ↦ hH.1
  let Xbar := Zbar.posPart
  let x₀ : SymmFrobenius n := Xsc - Xbar
  have hx₀_L₁ : x₀ ∈ L₁ := by
    change P.projA (Xsc - Xbar) = 0
    obtain ⟨y₁, S₁, hK₁⟩ := (P.mem_primalOptSet_iff _).mp hAlign.Xsc_mem
    obtain ⟨y₂, S₂, hK₂⟩ := (P.mem_primalOptSet_iff _).mp hAlign.Xbar_mem_primalOptSet
    exact (P.projA_eq_zero_iff _).mpr <| by
      rw [map_sub, ((P.isKktPoint_iff _ _ _).mp hK₁).1,
        ((P.isKktPoint_iff _ _ _).mp hK₂).1, sub_self]
  have hx₀_L₂ : x₀ ∈ L₂.toAffineSubspace := by
    change ∀ i j, (d i < 0 ∨ d j < 0) → (Xsc - Xbar).toMatrix i j = 0
    intro i j hij
    have hij' := hij.imp hAlign.not_isP_of_neg hAlign.not_isP_of_neg
    rw [map_sub, Matrix.sub_apply, hAlign.primal_zero_of_not_isP hAlign.Xsc_mem hij',
      hAlign.primal_zero_of_not_isP hAlign.Xbar_mem_primalOptSet hij', sub_zero]
  have hXbar_zero : principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xbar = 0 := by
    ext a b
    have hXbar_diag : Xbar = diagSymm (fun i ↦ max (d i) 0) := by
      dsimp only [Xbar]; rw [hAlign.Zbar_eq, posPart_diagSymm]
    rw [toMatrix_principalSubmatrix_apply, hXbar_diag, toMatrix_diagSymm, Matrix.diagonal_apply,
      map_zero, Matrix.zero_apply]
    by_cases hab : a = b
    · subst hab; simp [a.2.1]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hne]
  have hx₀_pd :
      (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) x₀).toMatrix.PosDef := by
    have hsub : (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) x₀).toMatrix =
        (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xsc).toMatrix := by
      have hmap : principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) x₀ =
          principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xsc -
            principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) Xbar :=
        SymmFrobenius.ext fun a b ↦ by simp [x₀]
      rw [hmap, hXbar_zero, sub_zero]
    rw [hsub]
    exact posDef_principalSubmatrix_of_imp (fun _ h ↦ h.2) hAlign.Xsc_posDef
  let A₀ : SymmFrobenius {i // d i = 0 ∧ isP i} :=
    principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) x₀
  have hA₀_pd : A₀.toMatrix.PosDef := hx₀_pd
  obtain ⟨ε, hε, hball⟩ := exists_ball_posSemidef_of_posDef hA₀_pd
  have hball_C₂ : Metric.ball x₀ ε ∩ (L₂.toAffineSubspace : Set (SymmFrobenius n)) ⊆ C₂ := by
    rintro H ⟨hHball, hHL₂⟩
    refine ⟨hHL₂, ?_⟩
    have hnorm : ‖principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H - A₀‖ < ε := by
      rw [show principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H - A₀ =
          principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) (H - x₀) from
          SymmFrobenius.ext fun a b ↦ by simp [A₀]]
      exact (norm_principalSubmatrix_le _ _).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hHball)
    simpa using hball (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H) hnorm
  have hx₀_ri₁ : x₀ ∈ intrinsicInterior ℝ C₁ := by
    rw [hC₁_eq]; exact mem_intrinsicInterior_submodule L₁ hx₀_L₁
  have hx₀_ri₂ : x₀ ∈ intrinsicInterior ℝ C₂ :=
    mem_intrinsicInterior_of_ball hC₂_sub hx₀_L₂ hε hball_C₂
  have hspan_C₂ : affineSpan ℝ C₂ = L₂.toAffineSubspace :=
    lem_mdvZ_range_ri_aff_1 hC₂_sub hx₀_L₂ hε hball_C₂
  rw [hCX_eq, coe_affineSpan_inter_eq_inter ⟨x₀, hx₀_ri₁, hx₀_ri₂⟩, hC₁_eq,
    affineSpan_eq_toAffineSubspace_span_of_zero_mem L₁.zero_mem, Submodule.span_eq L₁,
    hspan_C₂]
  exact ⟨hWA, hWneg⟩

/-- **Proposition 8 (`prop:mdvZ-range:one-side-unique`)**, aligned primal–dual form:
under aligned strict-complementarity coordinates, if either `P.primalOptSet` or `P.dualOptSet` is a
singleton, then for any `Hbar ∈ P.coneC Zbar`, `P.mdvX Zbar Hbar ∈ affineSpan ℝ (P.coneCX isP d)`
and `-σ • P.mdvS σ Zbar Hbar ∈ affineSpan ℝ (P.coneCS isP d)`. -/
theorem StandardSdp.IsAlignedDiag.mdvX_and_mdvS_mem_affineSpan [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.primalOptSet ∨ Set.Subsingleton P.dualOptSet)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    P.mdvX Zbar Hbar ∈ (affineSpan ℝ (P.coneCX isP d : Set (SymmFrobenius n)) :
      Set (SymmFrobenius n)) ∧
    -σ • P.mdvS σ Zbar Hbar ∈ (affineSpan ℝ (P.coneCS isP d : Set (SymmFrobenius n)) :
      Set (SymmFrobenius n)) := by
  obtain ⟨Q0, e0, hQ0_blk, hH00, he0_P, he0_D⟩ := exists_blockDiag_orth_diag_H00 hAlign hHbar
  obtain ⟨hX_mem, _, _⟩ := P.mdvX_isMinOn_norm_sq hAlign hQ0_blk hH00 he0_P he0_D
  obtain ⟨hS_mem, _, _⟩ := P.mdvS_isMinOn_norm_sq hAlign hQ0_blk hH00 he0_P he0_D
  rcases hUnique with hP | hD
  · refine ⟨subset_affineSpan ℝ _ (mem_coneCX_of_mem_coneKPX_of_subsingleton_primalOptSet
        hAlign hP he0_D hX_mem), ?_⟩
    obtain ⟨hSP, hSpos, _, _⟩ := (P.mem_coneKPS_iff isP d Q0 e0 _).mp hS_mem
    exact mem_affineSpan_coneCS_of_subsingleton_primalOptSet hAlign hP hSP hSpos
  · refine ⟨?_, subset_affineSpan ℝ _ (mem_coneCS_of_mem_coneKPS_of_subsingleton_dualOptSet
        hAlign hD he0_P hS_mem)⟩
    obtain ⟨hXA, hXneg, _, _⟩ := (P.mem_coneKPX_iff isP d Q0 e0 _).mp hX_mem
    exact mem_affineSpan_coneCX_of_subsingleton_dualOptSet hAlign hD hXA hXneg

/-- **Proposition 8 (`prop:mdvZ-range:one-side-unique`)**, aligned $\Psi$ form:
under aligned strict-complementarity coordinates, if either `P.primalOptSet` or `P.dualOptSet` is a
singleton, then `P.mdvZ Zbar Hbar ∈ affineSpan ℝ (P.coneC Zbar)` for every `Hbar ∈ P.coneC Zbar`. -/
theorem StandardSdp.IsAlignedDiag.mdvZ_mem_affineSpan_coneC [DecidableEq n]
    {P : StandardSdp n m} {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n}
    {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    (hUnique : Set.Subsingleton P.primalOptSet ∨ Set.Subsingleton P.dualOptSet)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    P.mdvZ Zbar Hbar ∈ (affineSpan ℝ (P.coneC Zbar : Set (SymmFrobenius n)) :
      Set (SymmFrobenius n)) := by
  obtain ⟨hX, hS⟩ := hAlign.mdvX_and_mdvS_mem_affineSpan hUnique hHbar
  rw [P.mdvZ_eq_mdvX_sub_smul_mdvS hAlign.sigma_pos.ne' Zbar Hbar, sub_eq_add_neg,
    P.coneC_eq_coneCX_add_coneCS hAlign, lem_mdvZ_range_ri_aff_3, ← neg_smul]
  exact Set.add_mem_add hX hS

private lemma subsingleton_primalOptSet_conjOrth_iff [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) :
    Set.Subsingleton (P.conjOrth Q).primalOptSet ↔ Set.Subsingleton P.primalOptSet := by
  refine ⟨fun h X₁ hX₁ X₂ hX₂ ↦ ?_, fun h X₁ hX₁ X₂ hX₂ ↦ ?_⟩
  · have h1 : arxiv_2602_20103.conjOrth Q⁻¹ X₁ ∈ (P.conjOrth Q).primalOptSet :=
      (P.mem_primalOptSet_conjOrth_iff Q _).mpr (by simpa using hX₁)
    have h2 : arxiv_2602_20103.conjOrth Q⁻¹ X₂ ∈ (P.conjOrth Q).primalOptSet :=
      (P.mem_primalOptSet_conjOrth_iff Q _).mpr (by simpa using hX₂)
    have heq := congrArg (arxiv_2602_20103.conjOrth Q) (h h1 h2)
    simpa using heq
  · have heq := h ((P.mem_primalOptSet_conjOrth_iff Q X₁).mp hX₁)
      ((P.mem_primalOptSet_conjOrth_iff Q X₂).mp hX₂)
    have heq' := congrArg (arxiv_2602_20103.conjOrth Q⁻¹) heq
    simpa using heq'

private lemma subsingleton_dualOptSet_conjOrth_iff [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) :
    Set.Subsingleton (P.conjOrth Q).dualOptSet ↔ Set.Subsingleton P.dualOptSet := by
  refine ⟨fun h S₁ hS₁ S₂ hS₂ ↦ ?_, fun h S₁ hS₁ S₂ hS₂ ↦ ?_⟩
  · have h1 : arxiv_2602_20103.conjOrth Q⁻¹ S₁ ∈ (P.conjOrth Q).dualOptSet :=
      (P.mem_dualOptSet_conjOrth_iff Q _).mpr (by simpa using hS₁)
    have h2 : arxiv_2602_20103.conjOrth Q⁻¹ S₂ ∈ (P.conjOrth Q).dualOptSet :=
      (P.mem_dualOptSet_conjOrth_iff Q _).mpr (by simpa using hS₂)
    have heq := congrArg (arxiv_2602_20103.conjOrth Q) (h h1 h2)
    simpa using heq
  · have heq := h ((P.mem_dualOptSet_conjOrth_iff Q S₁).mp hS₁)
      ((P.mem_dualOptSet_conjOrth_iff Q S₂).mp hS₂)
    have heq' := congrArg (arxiv_2602_20103.conjOrth Q⁻¹) heq
    simpa using heq'

private lemma conjOrth_mem_affineSpan_iff [DecidableEq n] (Q : orthogonalGroup n ℝ)
    (S : Set (SymmFrobenius n)) (x : SymmFrobenius n) :
    arxiv_2602_20103.conjOrth Q⁻¹ x ∈ (affineSpan ℝ (arxiv_2602_20103.conjOrth Q⁻¹ '' S) :
      Set (SymmFrobenius n)) ↔
      x ∈ (affineSpan ℝ S : Set (SymmFrobenius n)) := by
  let e : SymmFrobenius n ≃ᵃ[ℝ] SymmFrobenius n :=
    (conjOrthLinearIsometryEquiv Q⁻¹).toLinearEquiv.toAffineEquiv
  have he_apply : ∀ y, e y = arxiv_2602_20103.conjOrth Q⁻¹ y := fun _ ↦ rfl
  have hmap : affineSpan ℝ (arxiv_2602_20103.conjOrth Q⁻¹ '' S) =
      (affineSpan ℝ S).map e.toAffineMap := by
    rw [AffineSubspace.map_span]
    rfl
  rw [SetLike.mem_coe, hmap, AffineSubspace.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have heq : y = x := by
    have h1 := congrArg (arxiv_2602_20103.conjOrth Q) hyx
    simpa [he_apply] using h1
  rwa [← heq]

/-- **Proposition 8 (`prop:mdvZ-range:one-side-unique`)**: under strict complementarity, if either
the primal optimal solution is unique (`Set.Subsingleton P.primalOptSet`) or the dual optimal
solution is unique (`Set.Subsingleton P.dualOptSet`), then for every
$\bar{H} \in \mathcal{C}(\bar{Z})$,
$\Psi(\bar{Z}; \bar{H}) \in \mathrm{aff}(\mathcal{C}(\bar{Z}))$. -/
theorem StandardSdp.mdvZ_mem_affineSpan_coneC_of_subsingleton (P : StandardSdp n m)
    (hSC : P.HasStrictComplementarity) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    (hUnique : Set.Subsingleton P.primalOptSet ∨ Set.Subsingleton P.dualOptSet)
    {Hbar : SymmFrobenius n} (hHbar : Hbar ∈ P.coneC Zbar) :
    P.mdvZ Zbar Hbar ∈ (affineSpan ℝ (P.coneC Zbar : Set (SymmFrobenius n)) :
      Set (SymmFrobenius n)) := by
  classical
  obtain ⟨Q, Xsc', Ssc', isP, d, hAlign⟩ := P.exists_orth_isAlignedDiag hSC hσ hZbar
  set Zbar' := arxiv_2602_20103.conjOrth Q⁻¹ Zbar
  set Hbar' := arxiv_2602_20103.conjOrth Q⁻¹ Hbar
  have hHbar' : Hbar' ∈ (P.conjOrth Q).coneC Zbar' :=
    (P.mem_coneC_conjOrth_iff Q Zbar Hbar').mpr <| by
      rwa [show arxiv_2602_20103.conjOrth Q Hbar' = Hbar from conjOrth_conjOrth_inv Q Hbar]
  have hUnique' : Set.Subsingleton (P.conjOrth Q).primalOptSet ∨
      Set.Subsingleton (P.conjOrth Q).dualOptSet := by
    rwa [subsingleton_primalOptSet_conjOrth_iff, subsingleton_dualOptSet_conjOrth_iff]
  have hmem' := hAlign.mdvZ_mem_affineSpan_coneC hUnique' hHbar'
  rw [P.mdvZ_conjOrth Q Zbar Hbar, P.coneC_conjOrth Q Zbar] at hmem'
  exact (conjOrth_mem_affineSpan_iff Q (P.coneC Zbar : Set (SymmFrobenius n))
    (P.mdvZ Zbar Hbar)).mp hmem'

end RangeOneSideUnique

end Papers.arxiv_2602_20103
