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

public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2602_20103.FirstOrderCone

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.TangentCone.Prod

/-!
# Tangent Cone $\mathcal{T}$ and Criteria for $\mathcal{C} = \mathcal{T}$

Formalizes the second half of Section 4.3 (`sections/second_order_analysis.tex`) of Kang & Yang
(`arXiv:2602.20103v3`): block-decomposed structure of the Bouligand tangent cone
$\mathcal{T} = \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z}) = \mathcal{T}_X - \mathcal{T}_S$
(`prop:soa:coneT`), the coordinate-free inclusion $\mathcal{T} \subseteq \mathcal{C}$, and the
three sufficient criteria for $\mathcal{C} = \mathcal{T}$ (constraint nondegeneracy, strict
complementarity, and local linear growth, `cor:soa:coneC-equal-coneT`).

## Formalization Notes

In `eq:soa:coneT-XS` (`prop:soa:coneT`), the paper prints $H_{33} \preceq 0$ for $\mathcal{T}_S =
\mathcal{T}_{\mathcal{S}_\star}(\bar{S})$; since $\mathcal{S}_\star \subseteq \mathbb{S}_+^n$ and
$\mathcal{T} = \mathcal{T}_X - \mathcal{T}_S$, the correct sign is $H_{33} \succeq 0$ (used in
`StandardSdp.coneTS`).
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix Pointwise

/-! ### 5. Tangent cone $\mathcal{T} = \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$ (Proposition 3) -/

section ConeTStructure
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma posTangentConeAt_psdCone_diag {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → ℝ) (he : ∀ i, 0 ≤ e i) :
    posTangentConeAt (ProperCone.psdCone α : Set (SymmFrobenius α)) (diagSymm e) =
      {H : SymmFrobenius α | (principalSubmatrix (fun i ↦ e i = 0) H).toMatrix.PosSemidef} := by
  classical
  ext H; refine ⟨fun hH ↦ ?_, fun hH_psd ↦ ?_⟩
  · obtain ⟨h, w, hh_pos, _, hw, hmem⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hH
    refine (isClosed_principalSubmatrix_posSemidef (fun i ↦ e i = 0)).mem_of_tendsto hw
      (Eventually.of_forall fun k ↦ ?_)
    have hsub : (principalSubmatrix (fun i ↦ e i = 0)
        (diagSymm e + h k • w k)).toMatrix.PosSemidef :=
      (ProperCone.mem_psdCone_iff.mp (hmem k)).submatrix _
    rw [show (principalSubmatrix (fun i ↦ e i = 0) (diagSymm e + h k • w k)).toMatrix =
        h k • (principalSubmatrix (fun i ↦ e i = 0) (w k)).toMatrix by
          ext a b; simp [Matrix.diagonal_apply, a.2]] at hsub
    simpa [inv_smul_smul₀ (hh_pos k).ne'] using hsub.smul (inv_nonneg.mpr (hh_pos k).le)
  · have hZpos : (diagSymm e).posPart = diagSymm e := by
      rw [posPart_diagSymm]; ext i j
      by_cases hij : i = j
      · subst hij; simp [max_eq_left (he i)]
      · simp [hij]
    set H0 : SymmFrobenius {i // e i = 0} := principalSubmatrix (fun i ↦ e i = 0) H
    let K : ProperCone ℝ (SymmFrobenius {i // e i = 0}) := ProperCone.psdCone {i // e i = 0}
    have hH0_mem : H0 ∈ K := ProperCone.mem_psdCone_iff.mpr hH_psd
    have hH0pos : H0.posPart = H0 := by
      have hm : H0 = K.proj H0 ∧ 0 = K.polar.proj H0 :=
        (ProperCone.eq_proj_and_polar_proj_iff (K := K) (z := H0) (x := H0) (y := 0)).mpr
          ⟨hH0_mem, K.polar.zero_mem, inner_zero_right _, (add_zero H0).symm⟩
      simpa [K, ProperCone.psdCone_proj_eq_posPart] using hm.1.symm
    have hderiv : firstDirDeriv SymmFrobenius.posPart (diagSymm e) H = H := by
      rw [firstDirDeriv_posPart_diag]; ext i j
      rcases eq_or_lt_of_le (he i) with hi | hi <;> rcases eq_or_lt_of_le (he j) with hj | hj
      · rw [toMatrix_posPartFirstDerivDiag_zero_zero e H hi.symm hj.symm, hH0pos]; rfl
      · exact toMatrix_posPartFirstDerivDiag_zero_pos e H hi.symm hj
      · exact toMatrix_posPartFirstDerivDiag_pos_nonneg e H hi hj.symm.ge
      · exact toMatrix_posPartFirstDerivDiag_pos_nonneg e H hi hj.le
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t ↦ (diagSymm e + t • H).posPart)
      (Eventually.of_forall fun t ↦ (diagSymm e + t • H).posPart_mem_psdCone) ?_
    have hd : Tendsto (fun t : ℝ ↦ t⁻¹ • ((diagSymm e + t • H).posPart - (diagSymm e).posPart))
        (𝓝[>] 0) (𝓝 (firstDirDeriv SymmFrobenius.posPart (diagSymm e) H)) :=
      hasFirstDirDeriv_posPart (diagSymm e) H
    rwa [hZpos, hderiv] at hd

private def embedSubMatrix (p : n → Prop) [DecidablePred p]
    (A : Matrix {i // p i} {i // p i} ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if h : p i ∧ p j then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Continuous linear map embedding a `p`-indexed symmetric submatrix into `SymmFrobenius n` by
zero-padding outside `p × p`. -/
noncomputable def embedSubCLM (p : n → Prop) [DecidablePred p] :
    SymmFrobenius {i // p i} →L[ℝ] SymmFrobenius n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ SymmFrobenius.ofIsSymm (embedSubMatrix p Y.toMatrix) <| by
        ext i j; simp only [Matrix.transpose_apply, embedSubMatrix, Matrix.of_apply]
        by_cases hi : p i <;> by_cases hj : p j
        · simp only [hi, hj, and_self, ↓reduceDIte]
          exact congrFun (congrFun Y.isSymm_toMatrix ⟨i, hi⟩) ⟨j, hj⟩
        · simp only [hi, hj, and_false, false_and, ↓reduceDIte]
        · simp only [hi, hj, and_false, false_and, ↓reduceDIte]
        · simp only [hi, hj, and_self, ↓reduceDIte]
      map_add' := fun X Y ↦ SymmFrobenius.toMatrix_injective <| by
        simp only [map_add, SymmFrobenius.toMatrix_ofIsSymm]
        ext i j; simp only [embedSubMatrix, Matrix.of_apply, Matrix.add_apply]
        by_cases h : p i ∧ p j <;> simp [h]
      map_smul' := fun r X ↦ SymmFrobenius.toMatrix_injective <| by
        simp only [RingHom.id_apply, map_smul, SymmFrobenius.toMatrix_ofIsSymm]
        ext i j; simp only [embedSubMatrix, Matrix.of_apply, Matrix.smul_apply]
        by_cases h : p i ∧ p j <;> simp [h] }

/-- Matrix entries of `embedSubCLM p Y`. -/
lemma toMatrix_embedSubCLM (p : n → Prop) [DecidablePred p]
    (Y : SymmFrobenius {i // p i}) (i j : n) :
    (embedSubCLM p Y).toMatrix i j =
      if h : p i ∧ p j then Y.toMatrix ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
  simp only [embedSubCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rfl

private lemma posTangentConeAt_psdSlice [DecidableEq n]
    (L : SymmFrobenius n →L[ℝ] SymmFrobenius n) (p : n → Prop) (e : n → ℝ)
    (he_nonneg : ∀ i, p i → 0 ≤ e i) (he_zero : ∀ i, ¬ p i → e i = 0)
    (Xsc : SymmFrobenius n) (hXsc_L : L Xsc = L (diagSymm e))
    (hXsc_zero : ∀ i j, (¬ p i ∨ ¬ p j) → Xsc.toMatrix i j = 0)
    (hXsc_pd : (principalSubmatrix p Xsc).toMatrix.PosDef) :
    posTangentConeAt
      {X : SymmFrobenius n | L X = L (diagSymm e) ∧ X ∈ ProperCone.psdCone n ∧
        ∀ i j, (¬ p i ∨ ¬ p j) → X.toMatrix i j = 0} (diagSymm e) =
    {H : SymmFrobenius n | L H = 0 ∧ (∀ i j, (¬ p i ∨ ¬ p j) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ e i = 0 ∧ p i) H).toMatrix.PosSemidef} := by
  classical
  let E := embedSubCLM p
  have hE_left : ∀ Y, principalSubmatrix p (E Y) = Y := fun Y ↦ by
    ext a b; rw [toMatrix_principalSubmatrix_apply, toMatrix_embedSubCLM]; simp [a.2, b.2]
  have hE_zero : ∀ Y i j, (¬ p i ∨ ¬ p j) → (E Y).toMatrix i j = 0 := fun Y i j hij ↦ by
    rw [toMatrix_embedSubCLM]; simp [show ¬(p i ∧ p j) from fun h ↦ hij.elim (· h.1) (· h.2)]
  have hE_rec : ∀ X, (∀ i j, (¬ p i ∨ ¬ p j) → X.toMatrix i j = 0) →
      E (principalSubmatrix p X) = X := fun X h0 ↦ by
    ext i j; rw [toMatrix_embedSubCLM]
    by_cases h : p i ∧ p j
    · simp [h]
    · simp [h, h0 i j (not_and_or.mp h)]
  have hE_psd : ∀ Y, E Y ∈ ProperCone.psdCone n ↔ Y ∈ ProperCone.psdCone {i // p i} := fun Y ↦ by
    rw [ProperCone.mem_psdCone_iff, ProperCone.mem_psdCone_iff]
    exact ⟨fun h ↦ by rw [← hE_left Y]; exact h.submatrix _,
      fun h ↦ psd_of_zero_outside p (hE_zero Y) (by rwa [hE_left])⟩
  let e₀ : {i // p i} → ℝ := fun i ↦ e i.1
  let Xbar₀ := diagSymm e₀
  have hEXbar : E Xbar₀ = diagSymm e := by
    ext i j; rw [toMatrix_embedSubCLM]; split_ifs with h
    · simp [Xbar₀, e₀, Matrix.diagonal_apply, Subtype.mk.injEq]
    · rw [toMatrix_diagSymm, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [he_zero i ((not_and_or.mp h).elim id id)]
      · simp [hij]
  let M : Submodule ℝ (SymmFrobenius {i // p i}) := LinearMap.ker (L.comp E).toLinearMap
  let C₀ : Set (SymmFrobenius {i // p i}) :=
    (· + (-Xbar₀)) '' (ProperCone.psdCone {i // p i} : Set (SymmFrobenius {i // p i}))
  have hC₀_conv : Convex ℝ C₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, (ProperCone.psdCone _).convex hx hy ha hb hab, by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]⟩
  have hint : (interior C₀ ∩ (M : Set _)).Nonempty :=
    ⟨principalSubmatrix p Xsc + (-Xbar₀),
      interior_maximal (Set.image_mono interior_subset)
        ((Homeomorph.addRight (-Xbar₀)).isOpenMap _ isOpen_interior)
        ⟨principalSubmatrix p Xsc, ProperCone.mem_interior_psdCone_iff.mpr hXsc_pd, rfl⟩,
      by change L (E (principalSubmatrix p Xsc + (-Xbar₀))) = 0
         rw [map_add, map_neg, hE_rec Xsc hXsc_zero, hEXbar, map_add, map_neg, hXsc_L,
           add_neg_cancel]⟩
  let A : Set (SymmFrobenius {i // p i}) :=
    {Y | L (E Y) = L (diagSymm e) ∧ Y ∈ ProperCone.psdCone {i // p i}}
  have hA_eq : A = (· + Xbar₀) '' (C₀ ∩ (M : Set _)) := by
    ext Y; simp only [A, C₀, M, Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hL, hpsd⟩ ↦ ⟨Y + (-Xbar₀), ⟨⟨Y, hpsd, rfl⟩, by
      rw [map_add, map_neg, hEXbar, map_add, map_neg, hL, add_neg_cancel]⟩, by abel⟩, ?_⟩
    rintro ⟨_, ⟨⟨Z, hZ, rfl⟩, hL⟩, rfl⟩; rw [neg_add_cancel_right]
    exact ⟨by rw [map_add, map_neg, hEXbar, map_add, map_neg, add_neg_eq_zero] at hL; exact hL, hZ⟩
  have hA_tan : posTangentConeAt A Xbar₀ =
      posTangentConeAt (ProperCone.psdCone {i // p i} : Set _) Xbar₀ ∩ (M : Set _) := by
    have h1 := VariationalAnalysis.posTangentConeAt_translate (C₀ ∩ (M : Set _)) 0 Xbar₀
    have h2 := VariationalAnalysis.posTangentConeAt_translate
      (ProperCone.psdCone {i // p i} : Set _) Xbar₀ (-Xbar₀)
    rw [zero_add, ← hA_eq] at h1; rw [add_neg_cancel] at h2
    rw [h1, VariationalAnalysis.posTangentConeAt_inter_submodule_of_convex hC₀_conv M
      M.isClosed_of_finiteDimensional M.zero_mem hint, h2]
  have hA_conv : Convex ℝ A := fun Y₁ ⟨hL₁, hP₁⟩ Y₂ ⟨hL₂, hP₂⟩ a b ha hb hab ↦
    ⟨by rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hL₁, hL₂, ← add_smul,
        hab, one_smul], (ProperCone.psdCone _).convex hP₁ hP₂ ha hb hab⟩
  have hS_eq : {X : SymmFrobenius n | L X = L (diagSymm e) ∧ X ∈ ProperCone.psdCone n ∧
      ∀ i j, (¬ p i ∨ ¬ p j) → X.toMatrix i j = 0} = E '' A := by
    ext X; simp only [A, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hL, hpsd, h0⟩ ↦ ⟨principalSubmatrix p X, ⟨by rwa [hE_rec X h0],
        (hE_psd _).mp (by rwa [hE_rec X h0])⟩, hE_rec X h0⟩,
      fun ⟨Y, ⟨hL, hpsd⟩, hYX⟩ ↦ ⟨hYX ▸ hL, hYX ▸ (hE_psd Y).mpr hpsd, hYX ▸ hE_zero Y⟩⟩
  have hIm_eq : E '' posTangentConeAt A Xbar₀ =
      {H : SymmFrobenius n | L H = 0 ∧ (∀ i j, (¬ p i ∨ ¬ p j) → H.toMatrix i j = 0) ∧
        (principalSubmatrix (fun i ↦ e i = 0 ∧ p i) H).toMatrix.PosSemidef} := by
    rw [hA_tan, posTangentConeAt_psdCone_diag e₀ (fun i ↦ he_nonneg i.1 i.2)]
    ext H; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
      M, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨K, ⟨hKpsd, hKL⟩, rfl⟩
      exact ⟨hKL, hE_zero K, psd_submatrix_of_eq hKpsd (fun a ↦ ⟨⟨a.1, a.2.2⟩, a.2.1⟩) fun a b ↦ by
        rw [toMatrix_principalSubmatrix_apply, toMatrix_embedSubCLM]; simp [a.2.2, b.2.2]⟩
    · rintro ⟨hHL, hH0, hHpsd⟩
      exact ⟨principalSubmatrix p H, ⟨psd_submatrix_of_eq hHpsd (fun a ↦ ⟨a.1.1, a.2, a.1.2⟩)
        (fun _ _ ↦ rfl), by rwa [hE_rec H hH0]⟩, hE_rec H hH0⟩
  rw [hS_eq, ← hEXbar, VariationalAnalysis.posTangentConeAt_image_linear_of_convex hA_conv
      ⟨by rw [hEXbar], ProperCone.mem_psdCone_iff.mpr
        (Matrix.posSemidef_diagonal_iff.mpr fun i : {k // p k} ↦ he_nonneg i.1 i.2)⟩ E, hIm_eq]
  exact ((isClosed_eq L.continuous continuous_const).inter <|
    (isClosed_forall_entries_zero _).inter (isClosed_principalSubmatrix_posSemidef _)).closure_eq

/-- Bouligand tangent cone $\mathcal{T} = \mathcal{T}_{\mathcal{Z}_\star}(\bar{Z})$. -/
noncomputable def StandardSdp.coneT (P : StandardSdp n m) (σ : ℝ) (Zbar : SymmFrobenius n) :
    Set (SymmFrobenius n) := posTangentConeAt (P.diffOptSet σ) Zbar

lemma StandardSdp.coneT_def (P : StandardSdp n m) (σ : ℝ) (Zbar : SymmFrobenius n) :
    P.coneT σ Zbar = posTangentConeAt (P.diffOptSet σ) Zbar := by rfl

@[simp] lemma StandardSdp.mem_coneT_iff (P : StandardSdp n m) (σ : ℝ) (Zbar H : SymmFrobenius n) :
    H ∈ P.coneT σ Zbar ↔ H ∈ posTangentConeAt (P.diffOptSet σ) Zbar := by rfl

theorem StandardSdp.isClosed_coneT (P : StandardSdp n m) (σ : ℝ) (Zbar : SymmFrobenius n) :
    IsClosed (P.coneT σ Zbar) := VariationalAnalysis.isClosed_posTangentConeAt (P.diffOptSet σ) Zbar

theorem StandardSdp.zero_mem_coneT (P : StandardSdp n m) {σ : ℝ} {Zbar : SymmFrobenius n}
    (hZbar : Zbar ∈ P.diffOptSet σ) : (0 : SymmFrobenius n) ∈ P.coneT σ Zbar :=
  VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hZbar

theorem StandardSdp.smul_mem_coneT (P : StandardSdp n m) {σ : ℝ} {Zbar H : SymmFrobenius n}
    (hH : H ∈ P.coneT σ Zbar) {c : ℝ} (hc : 0 ≤ c) : c • H ∈ P.coneT σ Zbar :=
  VariationalAnalysis.smul_mem_posTangentConeAt hH hc

theorem StandardSdp.convex_coneT (P : StandardSdp n m) {σ : ℝ} {Zbar : SymmFrobenius n}
    (hZbar : Zbar ∈ P.diffOptSet σ) : Convex ℝ (P.coneT σ Zbar) := by
  rw [coneT_def, VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex
    (P.convex_diffOptSet σ) hZbar]
  refine Convex.closure ?_
  rintro _ ⟨t₁, ht₁, Z₁, hZ₁, rfl⟩ _ ⟨t₂, ht₂, Z₂, hZ₂, rfl⟩ a b ha hb _
  set s := a * t₁ + b * t₂
  by_cases hs : s = 0
  · have h1 : a * t₁ = 0 := le_antisymm (by linarith [mul_nonneg hb ht₂]) (mul_nonneg ha ht₁)
    exact ⟨0, le_rfl, Zbar, hZbar, by
      rw [smul_smul, smul_smul, h1, show b * t₂ = 0 by linarith]; simp⟩
  · have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂))
      (Ne.symm hs)
    have hsum : a * t₁ / s + b * t₂ / s = 1 := by rw [← add_div, div_self hs]
    refine ⟨s, hs_pos.le, (a * t₁ / s) • Z₁ + (b * t₂ / s) • Z₂,
      P.convex_diffOptSet σ hZ₁ hZ₂ (div_nonneg (mul_nonneg ha ht₁) hs_pos.le)
        (div_nonneg (mul_nonneg hb ht₂) hs_pos.le) hsum, ?_⟩
    rw [show (a * t₁ / s) • Z₁ + (b * t₂ / s) • Z₂ - Zbar =
        (a * t₁ / s) • (Z₁ - Zbar) + (b * t₂ / s) • (Z₂ - Zbar) by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hsum, one_smul]]
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs]

theorem StandardSdp.mem_coneT_conjOrth_iff [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (σ : ℝ) (Zbar H : SymmFrobenius n) :
    H ∈ (P.conjOrth Q).coneT σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) ↔
      arxiv_2602_20103.conjOrth Q H ∈ P.coneT σ Zbar := by
  let e : SymmFrobenius n ≃L[ℝ] SymmFrobenius n :=
    (conjOrthLinearIsometryEquiv Q).toContinuousLinearEquiv
  have hpre : (P.conjOrth Q).diffOptSet σ = e ⁻¹' (P.diffOptSet σ) := by
    ext Z; exact P.mem_diffOptSet_conjOrth_iff Q σ Z
  rw [coneT_def, coneT_def, hpre,
    VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv]
  change e H ∈ posTangentConeAt (P.diffOptSet σ) (e (arxiv_2602_20103.conjOrth Q⁻¹ Zbar)) ↔ _
  rw [show e (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) = Zbar from conjOrth_conjOrth_inv Q Zbar]; rfl

theorem StandardSdp.coneT_conjOrth [DecidableEq n] (P : StandardSdp n m)
    (Q : orthogonalGroup n ℝ) (σ : ℝ) (Zbar : SymmFrobenius n) :
    (P.conjOrth Q).coneT σ (arxiv_2602_20103.conjOrth Q⁻¹ Zbar) =
      arxiv_2602_20103.conjOrth Q⁻¹ '' (P.coneT σ Zbar) := by
  ext H; simp only [mem_coneT_conjOrth_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨arxiv_2602_20103.conjOrth Q H, h, conjOrth_inv_conjOrth Q H⟩,
    fun ⟨K, hK, hKH⟩ ↦ by rwa [← hKH, conjOrth_conjOrth_inv]⟩

/-- Primal tangent cone $\mathcal{T}_X = \mathcal{T}_{\mathcal{X}_\star}(\bar{X})$
(`eq:soa:coneT-XS`). -/
noncomputable def StandardSdp.coneTX (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    ProperCone ℝ (SymmFrobenius n) := by
  classical
  exact mkBlockCone
    {H | P.projA H = 0 ∧ (∀ i j, (¬ isP i ∨ ¬ isP j) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef}
    P.projA (fun i j ↦ ¬ isP i ∨ ¬ isP j)
    (principalSubmatrixLM (fun i ↦ d i = 0 ∧ isP i)).toContinuousLinearMap fun H ↦ by
      simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff,
        LinearMap.coe_toContinuousLinearMap', principalSubmatrixLM_apply]

lemma StandardSdp.coneTX_def (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    (P.coneTX isP d : Set (SymmFrobenius n)) =
      {H | P.projA H = 0 ∧ (∀ i j, (¬ isP i ∨ ¬ isP j) → H.toMatrix i j = 0) ∧
        (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef} := by
  classical
  exact mkBlockCone_coe _ _ _ _ _

@[simp] lemma StandardSdp.mem_coneTX_iff (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ)
    (H : SymmFrobenius n) :
    H ∈ P.coneTX isP d ↔
      P.projA H = 0 ∧ (∀ i j, (¬ isP i ∨ ¬ isP j) → H.toMatrix i j = 0) ∧
        (principalSubmatrix (fun i ↦ d i = 0 ∧ isP i) H).toMatrix.PosSemidef := by
  classical
  exact mem_mkBlockCone_iff _ _ _ _ _ H

/-- Dual tangent cone $\mathcal{T}_S = \mathcal{T}_{\mathcal{S}_\star}(\bar{S})$
(`eq:soa:coneT-XS`, with repaired sign $H_{33} \succeq 0$). -/
noncomputable def StandardSdp.coneTS (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    ProperCone ℝ (SymmFrobenius n) := by
  classical
  exact mkBlockCone
    {H | P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
      (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix.PosSemidef}
    P.projAPerp (fun i j ↦ isP i ∨ isP j)
    (principalSubmatrixLM (fun i ↦ d i = 0 ∧ ¬ isP i)).toContinuousLinearMap fun H ↦ by
      simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff,
        LinearMap.coe_toContinuousLinearMap', principalSubmatrixLM_apply]

lemma StandardSdp.coneTS_def (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ) :
    (P.coneTS isP d : Set (SymmFrobenius n)) =
      {H | P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
        (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix.PosSemidef} := by
  classical
  exact mkBlockCone_coe _ _ _ _ _

@[simp] lemma StandardSdp.mem_coneTS_iff (P : StandardSdp n m) (isP : n → Prop) (d : n → ℝ)
    (H : SymmFrobenius n) :
    H ∈ P.coneTS isP d ↔
      P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
        (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix.PosSemidef := by
  classical
  exact mem_mkBlockCone_iff _ _ _ _ _ H

/-- Exact tangent cone to `P.primalOptSet` at `Zbar.posPart` under alignment
(`prop:soa:coneT` Part 1). -/
theorem StandardSdp.posTangentConeAt_primalOptSet_eq_coneTX [DecidableEq n] {P : StandardSdp n m}
    {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    posTangentConeAt P.primalOptSet Zbar.posPart = (P.coneTX isP d : Set (SymmFrobenius n)) := by
  let e : n → ℝ := fun i ↦ max (d i) 0
  have hXbar_eq : Zbar.posPart = diagSymm e := by rw [hAlign.Zbar_eq, posPart_diagSymm]
  obtain ⟨ybar, Sbar, hKbar⟩ :=
    (P.mem_primalOptSet_iff Zbar.posPart).mp hAlign.Xbar_mem_primalOptSet
  have hAXbar : P.A Zbar.posPart = P.b := ((P.isKktPoint_iff _ ybar Sbar).mp hKbar).1
  have hset : P.primalOptSet =
      {X : SymmFrobenius n | P.projA X = P.projA (diagSymm e) ∧ X ∈ ProperCone.psdCone n ∧
        ∀ i j, (¬ isP i ∨ ¬ isP j) → X.toMatrix i j = 0} := by
    ext X; refine ⟨fun hX ↦ ?_, fun ⟨hproj, hpsd, h0⟩ ↦ ?_⟩
    · have hX' := P.primalOptSet_eq_of_mem_dualOptSet hAXbar hAlign.Ssc_mem ▸ hX
      exact ⟨by rw [← hXbar_eq]; exact sub_eq_zero.mp (by rw [← map_sub]; exact hX'.1),
        hX'.2.1, fun i j hij ↦ hAlign.primal_zero_of_not_isP hX hij⟩
    · rw [P.primalOptSet_eq_of_mem_dualOptSet hAXbar hAlign.Ssc_mem]
      refine ⟨by rw [map_sub, hXbar_eq, hproj, sub_self], hpsd, ?_⟩
      rw [SymmFrobenius.inner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : isP i
      · rw [hAlign.Ssc_zero i j (Or.inl hi), mul_zero]
      · rw [h0 i j (Or.inl hi), zero_mul]
  have hXsc_L : P.projA Xsc = P.projA (diagSymm e) :=
    (hset ▸ hAlign.Xsc_mem).1
  rw [hset, hXbar_eq, posTangentConeAt_psdSlice P.projA isP e (fun i _ ↦ le_max_right _ _)
    (fun i hi ↦ max_eq_right (hAlign.d_nonpos_of_not_isP i hi)) Xsc hXsc_L hAlign.Xsc_zero
    hAlign.Xsc_posDef, coneTX_def]
  have hp_eq : (fun i ↦ e i = 0 ∧ isP i) = (fun i ↦ d i = 0 ∧ isP i) := funext fun i ↦
    propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [show e i = d i from max_eq_left (hAlign.d_nonneg_of_isP i h2)]
        at h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by simp [e, h1], h2⟩⟩
  rw [hp_eq]

/-- Exact tangent cone to `P.dualOptSet` at `σ⁻¹ • (-Zbar.negPart)` under alignment
(`prop:soa:coneT` Part 1, with repaired sign $H_{33} \succeq 0$). -/
theorem StandardSdp.posTangentConeAt_dualOptSet_eq_coneTS [DecidableEq n] {P : StandardSdp n m}
    {σ : ℝ} {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    posTangentConeAt P.dualOptSet (σ⁻¹ • (-Zbar.negPart)) =
      (P.coneTS isP d : Set (SymmFrobenius n)) := by
  let e : n → ℝ := fun i ↦ σ⁻¹ * (-min (d i) 0)
  have hSbar_eq : σ⁻¹ • (-Zbar.negPart) = diagSymm e := by
    rw [hAlign.Zbar_eq, diagSymm_negPart_scaled]
  have hSbar_C : P.projAPerp (diagSymm e) = P.projAPerp P.C := by
    have hS' := P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem ▸ hAlign.Sbar_mem_dualOptSet
    rw [← hSbar_eq]; exact sub_eq_zero.mp (by rw [← map_sub]; exact hS'.1)
  have hset : P.dualOptSet =
      {S : SymmFrobenius n | P.projAPerp S = P.projAPerp (diagSymm e) ∧ S ∈ ProperCone.psdCone n ∧
        ∀ i j, (¬ ¬ isP i ∨ ¬ ¬ isP j) → S.toMatrix i j = 0} := by
    ext S; refine ⟨fun hS ↦ ?_, fun ⟨hproj, hpsd, h0⟩ ↦ ?_⟩
    · have hS' := P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem ▸ hS
      exact ⟨(sub_eq_zero.mp (by rw [← map_sub]; exact hS'.1)).trans hSbar_C.symm, hS'.2.1,
        fun i j hij ↦ hAlign.dual_zero_of_isP hS (hij.imp not_not.mp not_not.mp)⟩
    · rw [P.dualOptSet_eq_of_mem_primalOptSet hAlign.Xsc_mem]
      refine ⟨by rw [map_sub, hproj, hSbar_C, sub_self], hpsd, ?_⟩
      rw [SymmFrobenius.inner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : isP i
      · rw [h0 i j (Or.inl (not_not.mpr hi)), zero_mul]
      · rw [hAlign.Xsc_zero i j (Or.inl hi), mul_zero]
  have hSsc_L : P.projAPerp Ssc = P.projAPerp (diagSymm e) := (hset ▸ hAlign.Ssc_mem).1
  rw [hset, hSbar_eq, posTangentConeAt_psdSlice P.projAPerp (fun i ↦ ¬ isP i) e
    (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hAlign.sigma_pos.le) (neg_nonneg.mpr (min_le_right _ _)))
    (fun i hi ↦ by dsimp only [e]; rw [min_eq_right (hAlign.d_nonneg_of_isP i (not_not.mp hi)),
      neg_zero, mul_zero])
    Ssc hSsc_L (fun i j hij ↦ hAlign.Ssc_zero i j (hij.imp not_not.mp not_not.mp))
    hAlign.Ssc_posDef, coneTS_def]
  have hp_eq : (fun i ↦ e i = 0 ∧ ¬ isP i) = (fun i ↦ d i = 0 ∧ ¬ isP i) := funext fun i ↦
    propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by
        have hm := neg_eq_zero.mp <|
          (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hAlign.sigma_pos.ne')
        rwa [min_eq_left (hAlign.d_nonpos_of_not_isP i h2)] at hm, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simp [e, h1], h2⟩⟩
  ext H; simp only [Set.mem_ofPred_eq, not_not]; rw [hp_eq]

/-- Continuous linear projection masking a symmetric matrix to its `p × p` principal block. -/
noncomputable def blockMaskCLM (p : n → Prop) [DecidablePred p] :
    SymmFrobenius n →L[ℝ] SymmFrobenius n :=
  (embedSubCLM p).comp (principalSubmatrixLM p).toContinuousLinearMap

/-- Matrix entries of `blockMaskCLM p X`. -/
lemma toMatrix_blockMaskCLM (p : n → Prop) [DecidablePred p]
    (X : SymmFrobenius n) (i j : n) :
    (blockMaskCLM p X).toMatrix i j = if p i ∧ p j then X.toMatrix i j else 0 := by
  simp only [blockMaskCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    principalSubmatrixLM_apply]
  rw [toMatrix_embedSubCLM]; by_cases h : p i ∧ p j <;> simp [h]

/-- **Proposition 3 (`prop:soa:coneT`), Part (1)**: Under alignment,
$\mathcal{T} = \mathcal{T}_X - \mathcal{T}_S$. -/
theorem StandardSdp.coneT_eq_coneTX_sub_coneTS [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    P.coneT σ Zbar =
      (P.coneTX isP d : Set (SymmFrobenius n)) - (P.coneTS isP d : Set (SymmFrobenius n)) := by
  classical
  let L : SymmFrobenius n × SymmFrobenius n →L[ℝ] SymmFrobenius n :=
    ContinuousLinearMap.fst ℝ _ _ - σ • ContinuousLinearMap.snd ℝ _ _
  have hZ_eq : L (Zbar.posPart, σ⁻¹ • (-Zbar.negPart)) = Zbar := by
    change Zbar.posPart - σ • (σ⁻¹ • (-Zbar.negPart)) = Zbar
    rw [smul_inv_smul₀ hAlign.sigma_pos.ne', sub_neg_eq_add, Zbar.posPart_add_negPart]
  have hDiff : P.diffOptSet σ = L '' (P.primalOptSet ×ˢ P.dualOptSet) := by
    ext Z; simp only [StandardSdp.mem_diffOptSet_iff, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨X, hX, S, hS, h⟩ ↦ ⟨X, S, ⟨hX, hS⟩, h.symm⟩,
      fun ⟨X, S, ⟨hX, hS⟩, h⟩ ↦ ⟨X, hX, S, hS, h.symm⟩⟩
  have hIm : L '' ((P.coneTX isP d : Set _) ×ˢ (P.coneTS isP d : Set _)) =
      (P.coneTX isP d : Set (SymmFrobenius n)) - (P.coneTS isP d : Set (SymmFrobenius n)) := by
    ext H; simp only [Set.mem_image, Set.mem_prod, Set.mem_sub, SetLike.mem_coe, Prod.exists]
    refine ⟨fun ⟨U, V, ⟨hU, hV⟩, h⟩ ↦ ⟨U, hU, σ • V, (P.coneTS isP d).smul_mem hV
        hAlign.sigma_pos.le, h⟩,
      fun ⟨U, hU, V, hV, h⟩ ↦ ⟨U, σ⁻¹ • V, ⟨hU, (P.coneTS isP d).smul_mem hV
        (inv_nonneg.mpr hAlign.sigma_pos.le)⟩, by
          change U - σ • (σ⁻¹ • V) = H; rwa [smul_inv_smul₀ hAlign.sigma_pos.ne']⟩⟩
  have hClosed : IsClosed ((P.coneTX isP d : Set (SymmFrobenius n)) -
      (P.coneTS isP d : Set (SymmFrobenius n))) := by
    let MP := blockMaskCLM isP; let MD := blockMaskCLM (fun i ↦ ¬ isP i)
    have heq : (P.coneTX isP d : Set (SymmFrobenius n)) -
          (P.coneTS isP d : Set (SymmFrobenius n)) =
        (MP ⁻¹' (P.coneTX isP d : Set (SymmFrobenius n)) ∩
          (-MD) ⁻¹' (P.coneTS isP d : Set (SymmFrobenius n))) ∩ {H | MP H + MD H = H} := by
      ext H; simp only [Set.mem_sub, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
        Set.mem_ofPred_eq, neg_apply]
      refine ⟨?_, fun ⟨⟨hU, hV⟩, hsum⟩ ↦ ⟨MP H, hU, -MD H, hV, by rw [sub_neg_eq_add, hsum]⟩⟩
      rintro ⟨U, hU, V, hV, rfl⟩
      have hU0 := ((P.mem_coneTX_iff isP d U).mp hU).2.1
      have hV0 := ((P.mem_coneTS_iff isP d V).mp hV).2.1
      have hMP : MP (U - V) = U := by
        ext i j; rw [toMatrix_blockMaskCLM, map_sub, Matrix.sub_apply]
        by_cases h : isP i ∧ isP j
        · simp [h, hV0 i j (Or.inl h.1)]
        · simp [h, hU0 i j (not_and_or.mp h)]
      have hMD : MD (U - V) = -V := by
        ext i j; rw [toMatrix_blockMaskCLM, map_sub, map_neg, Matrix.sub_apply, Matrix.neg_apply]
        by_cases h : ¬ isP i ∧ ¬ isP j
        · simp [h, hU0 i j (Or.inl h.1)]
        · simp [h, hV0 i j ((not_and_or.mp h).imp not_not.mp not_not.mp)]
      exact ⟨⟨by rwa [hMP], by rwa [hMD, neg_neg]⟩, by rw [hMP, hMD]; abel⟩
    rw [heq]
    exact (((P.coneTX isP d).isClosed.preimage MP.continuous).inter
      ((P.coneTS isP d).isClosed.preimage (-MD).continuous)).inter
      (isClosed_eq (MP.continuous.add MD.continuous) continuous_id)
  rw [coneT_def, hDiff, ← hZ_eq,
    VariationalAnalysis.posTangentConeAt_image_linear_of_convex
      (P.convex_primalOptSet.prod P.convex_dualOptSet)
      ⟨hAlign.Xbar_mem_primalOptSet, hAlign.Sbar_mem_dualOptSet⟩ L,
    Convex.posTangentConeAt_prod P.convex_primalOptSet P.convex_dualOptSet,
    P.posTangentConeAt_primalOptSet_eq_coneTX hAlign,
    P.posTangentConeAt_dualOptSet_eq_coneTS hAlign, hIm, hClosed.closure_eq]

/-- **Proposition 3 (`prop:soa:coneT`), Part (2)**: Under alignment, $\mathcal{T}$ consists of the
directions in $\mathcal{C}$ whose $(1,3)$ and $(2,4)$ blocks vanish. -/
theorem StandardSdp.coneT_eq_coneC_inter_zero_blocks [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d) :
    P.coneT σ Zbar =
      (P.coneC Zbar : Set (SymmFrobenius n)) ∩
        {H | (∀ i j, 0 < d i → d j = 0 → ¬ isP j → H.toMatrix i j = 0) ∧
          (∀ i j, d i = 0 → isP i → d j < 0 → H.toMatrix i j = 0)} := by
  rw [P.coneT_eq_coneTX_sub_coneTS hAlign, P.coneC_eq_coneCX_add_coneCS hAlign]
  ext H; simp only [Set.mem_inter_iff, Set.mem_sub, Set.mem_add, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, V, hV, rfl⟩
    obtain ⟨hUA, hU0, hUpsd⟩ := (P.mem_coneTX_iff isP d U).mp hU
    obtain ⟨hVP, hV0, hVpsd⟩ := (P.mem_coneTS_iff isP d V).mp hV
    refine ⟨⟨U, (P.mem_coneCX_iff isP d U).mpr ⟨hUA,
        fun i j hij ↦ hU0 i j (hij.imp hAlign.not_isP_of_neg hAlign.not_isP_of_neg),
        fun i j _ _ hnp ↦ hU0 i j hnp, hUpsd⟩,
      -V, (P.mem_coneCS_iff isP d (-V)).mpr ⟨by rw [map_neg, hVP, neg_zero],
        fun i j hij ↦ by
          simp [hV0 i j (hij.imp hAlign.isP_of_pos hAlign.isP_of_pos)],
        fun i j _ _ hp ↦ by simp [hV0 i j hp],
        psd_submatrix_of_eq hVpsd id fun _ _ ↦ by simp⟩, by abel⟩,
      fun i j hi _ hnj ↦ by
        simp [hU0 i j (Or.inr hnj), hV0 i j (Or.inl (hAlign.isP_of_pos hi))],
      fun i j _ hpi hj ↦ by
        simp [hU0 i j (Or.inr (hAlign.not_isP_of_neg hj)), hV0 i j (Or.inl hpi)]⟩
  · rintro ⟨⟨U, hU, V, hV, rfl⟩, h13, h24⟩
    obtain ⟨hUA, hUneg, hUz, hUpsd⟩ := (P.mem_coneCX_iff isP d U).mp hU
    obtain ⟨hVP, hVpos, hVz, hVnsd⟩ := (P.mem_coneCS_iff isP d V).mp hV
    have hU0_r : ∀ a b, ¬ isP b → U.toMatrix a b = 0 := fun a b hnb ↦ by
      rcases lt_or_eq_of_le (hAlign.d_nonpos_of_not_isP b hnb) with hbn | hb0
      · exact hUneg a b (Or.inr hbn)
      · rcases lt_trichotomy (d a) 0 with ha | ha | ha
        · exact hUneg a b (Or.inl ha)
        · exact hUz a b ha hb0 (Or.inr hnb)
        · have h1 := h13 a b ha hb0 hnb
          rwa [map_add, Matrix.add_apply, hVpos a b (Or.inl ha), add_zero] at h1
    have hV0_l : ∀ a b, isP a → V.toMatrix a b = 0 := fun a b hpa ↦ by
      rcases eq_or_lt_of_le (hAlign.d_nonneg_of_isP a hpa) with ha0 | hap
      · rcases lt_trichotomy (d b) 0 with hb | hb | hb
        · have h1 := h24 a b ha0.symm hpa hb
          rwa [map_add, Matrix.add_apply, hUneg a b (Or.inr hb), zero_add] at h1
        · exact hVz a b ha0.symm hb (Or.inl hpa)
        · exact hVpos a b (Or.inr hb)
      · exact hVpos a b (Or.inl hap)
    refine ⟨U, (P.mem_coneTX_iff isP d U).mpr ⟨hUA, fun i j hij ↦ hij.elim
        (fun hi ↦ by rw [U.toMatrix_apply_comm]; exact hU0_r j i hi) (hU0_r i j), hUpsd⟩,
      -V, (P.mem_coneTS_iff isP d (-V)).mpr ⟨by rw [map_neg, hVP, neg_zero],
        fun i j hij ↦ by
          rw [map_neg, Matrix.neg_apply]
          exact hij.elim (fun hi ↦ by rw [hV0_l i j hi, neg_zero])
            (fun hj ↦ by rw [V.toMatrix_apply_comm, hV0_l j i hj, neg_zero]),
        psd_submatrix_of_eq hVnsd id fun _ _ ↦ by simp⟩, by abel⟩

/-- Coordinate-free inclusion $\mathcal{T} \subseteq \mathcal{C}$ for any optimal point
`Zbar ∈ P.diffOptSet σ` (`0 < σ`). -/
theorem StandardSdp.coneT_subset_coneC (P : StandardSdp n m) {σ : ℝ} (hσ : 0 < σ)
    {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ) :
    P.coneT σ Zbar ⊆ (P.coneC Zbar : Set (SymmFrobenius n)) := by
  intro H hH
  obtain ⟨hXbar, _⟩ := (P.mem_diffOptSet_iff_posPart_negPart hσ Zbar).mp hZbar
  obtain ⟨ybar, Sbar, hKbar⟩ := (P.mem_primalOptSet_iff Zbar.posPart).mp hXbar
  have hAX : P.A Zbar.posPart = P.b := ((P.isKktPoint_iff _ ybar Sbar).mp hKbar).1
  set Xtilde := Zbar.posPart
  have hlip : ∀ Z₁ Z₂ : SymmFrobenius n,
      ‖P.admmResidual σ Xtilde Z₁ - P.admmResidual σ Xtilde Z₂‖ ≤ 2 * ‖Z₁ - Z₂‖ := fun Z₁ Z₂ ↦ by
    have hdiff : P.admmResidual σ Xtilde Z₁ - P.admmResidual σ Xtilde Z₂ =
        -P.projA (Z₁.posPart - Z₂.posPart) - P.projAPerp (Z₁.negPart - Z₂.negPart) := by
      simp only [StandardSdp.admmResidual_def, map_sub, map_add]; abel
    have hA_le : ∀ W, ‖P.projA W‖ ≤ ‖W‖ := fun W ↦ le_of_sq_le_sq
      (by linarith [P.norm_sq_eq_projA_add_projAPerp W, sq_nonneg ‖P.projAPerp W‖]) (norm_nonneg W)
    have hP_le : ∀ W, ‖P.projAPerp W‖ ≤ ‖W‖ := fun W ↦ le_of_sq_le_sq
      (by linarith [P.norm_sq_eq_projA_add_projAPerp W, sq_nonneg ‖P.projA W‖]) (norm_nonneg W)
    have hpos : ‖Z₁.posPart - Z₂.posPart‖ ≤ ‖Z₁ - Z₂‖ := by
      simpa [← ProperCone.psdCone_proj_eq_posPart, dist_eq_norm] using
        (ProperCone.psdCone n).lipschitzWith_one_proj.dist_le_mul Z₁ Z₂
    have hneg : ‖Z₁.negPart - Z₂.negPart‖ ≤ ‖Z₁ - Z₂‖ := by
      simpa [← ProperCone.polar_psdCone_proj_eq_negPart, dist_eq_norm] using
        (ProperCone.psdCone n).polar.lipschitzWith_one_proj.dist_le_mul Z₁ Z₂
    rw [hdiff]
    calc ‖-P.projA (Z₁.posPart - Z₂.posPart) - P.projAPerp (Z₁.negPart - Z₂.negPart)‖
        ≤ ‖-P.projA (Z₁.posPart - Z₂.posPart)‖ + ‖P.projAPerp (Z₁.negPart - Z₂.negPart)‖ :=
          norm_sub_le _ _
      _ ≤ ‖Z₁.posPart - Z₂.posPart‖ + ‖Z₁.negPart - Z₂.negPart‖ := by
          rw [norm_neg]; exact add_le_add (hA_le _) (hP_le _)
      _ ≤ 2 * ‖Z₁ - Z₂‖ := by linarith
  obtain ⟨h, w, hh_pos, hh_lim, hw, hmem⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hH
  have hlim1 : Tendsto (fun k ↦ (h k)⁻¹ •
      (P.admmResidual σ Xtilde (Zbar + h k • H) - P.admmResidual σ Xtilde Zbar))
      atTop (𝓝 (P.deltaFirst Zbar H)) := by
    rw [P.deltaFirst_def]
    exact (P.hasFirstDirDeriv_admmResidual σ Xtilde Zbar H).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Eventually.of_forall hh_pos⟩)
  have hlim0 : Tendsto (fun k ↦ (h k)⁻¹ •
      (P.admmResidual σ Xtilde (Zbar + h k • H) - P.admmResidual σ Xtilde Zbar))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul (2 : ℝ))
    rw [(P.admmResidual_eq_zero_iff_mem_diffOptSet hAX hσ Zbar).mpr hZbar, sub_zero,
      ← sub_zero (P.admmResidual σ Xtilde (Zbar + h k • H)),
      ← (P.admmResidual_eq_zero_iff_mem_diffOptSet hAX hσ _).mpr (hmem k),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos k).le)]
    calc (h k)⁻¹ * ‖P.admmResidual σ Xtilde (Zbar + h k • H) -
            P.admmResidual σ Xtilde (Zbar + h k • w k)‖
        ≤ (h k)⁻¹ * (2 * ‖(Zbar + h k • H) - (Zbar + h k • w k)‖) :=
          mul_le_mul_of_nonneg_left (hlip _ _) (inv_nonneg.mpr (hh_pos k).le)
      _ = 2 * ‖w k - H‖ := by
          rw [show (Zbar + h k • H) - (Zbar + h k • w k) = h k • (H - w k) by module,
            norm_smul, Real.norm_of_nonneg (hh_pos k).le, norm_sub_rev]
          field_simp [(hh_pos k).ne']
  exact (P.mem_coneC_iff Zbar H).mpr (tendsto_nhds_unique hlim1 hlim0)

end ConeTStructure

/-! ### 6. Constraint nondegeneracy and criteria for $\mathcal{C} = \mathcal{T}$ (Corollary 1) -/

section EqualityCriteria
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Lineality space $\mathcal{L}_{\mathbb{S}_+^n}(X)$ of the PSD tangent cone at `X`. -/
def psdTangentLineality (X : SymmFrobenius n) : Submodule ℝ (SymmFrobenius n) where
  carrier := {H | ∀ u v : n → ℝ, X.toMatrix *ᵥ u = 0 → X.toMatrix *ᵥ v = 0 →
    u ⬝ᵥ (H.toMatrix *ᵥ v) = 0}
  add_mem' hA hB u v hu hv := by
    rw [map_add, Matrix.add_mulVec, dotProduct_add, hA u v hu hv, hB u v hu hv, add_zero]
  zero_mem' _ _ _ _ := by simp
  smul_mem' _ _ hA u v hu hv := by
    rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, hA u v hu hv, smul_zero]

lemma psdTangentLineality_def (X : SymmFrobenius n) :
    (psdTangentLineality X : Set (SymmFrobenius n)) =
      {H | ∀ u v : n → ℝ, X.toMatrix *ᵥ u = 0 → X.toMatrix *ᵥ v = 0 →
        u ⬝ᵥ (H.toMatrix *ᵥ v) = 0} := by rfl

@[simp] lemma mem_psdTangentLineality_iff (X H : SymmFrobenius n) :
    H ∈ psdTangentLineality X ↔
      ∀ u v : n → ℝ, X.toMatrix *ᵥ u = 0 → X.toMatrix *ᵥ v = 0 →
        u ⬝ᵥ (H.toMatrix *ᵥ v) = 0 := by rfl

private lemma mem_psdTangentLineality_conjOrth [DecidableEq n] (Q : orthogonalGroup n ℝ)
    {X H : SymmFrobenius n} (hH : H ∈ psdTangentLineality X) :
    conjOrth Q H ∈ psdTangentLineality (conjOrth Q X) := by
  intro u v hu hv
  have hQ : Q.1ᵀ * Q.1 = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one, orth_inv_val] using
      congrArg Subtype.val (inv_mul_cancel Q)
  have hker : ∀ w : n → ℝ, (conjOrth Q X).toMatrix *ᵥ w = 0 → X.toMatrix *ᵥ (Q.1ᵀ *ᵥ w) = 0 := by
    intro w hw; have h1 := congrArg (Q.1ᵀ *ᵥ ·) hw
    rwa [conjOrth_toMatrix, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Q.1ᵀ, hQ,
      Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
  rw [conjOrth_toMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hH _ _ (hker u hu) (hker v hv)

theorem mem_psdTangentLineality_conjOrth_iff [DecidableEq n] (Q : orthogonalGroup n ℝ)
    (X H : SymmFrobenius n) :
    H ∈ psdTangentLineality (conjOrth Q⁻¹ X) ↔ conjOrth Q H ∈ psdTangentLineality X :=
  ⟨fun h ↦ by simpa using mem_psdTangentLineality_conjOrth Q h,
    fun h ↦ by simpa using mem_psdTangentLineality_conjOrth Q⁻¹ h⟩

theorem mem_psdTangentLineality_diag_iff [DecidableEq n] (e : n → ℝ) (H : SymmFrobenius n) :
    H ∈ psdTangentLineality (diagSymm e) ↔ ∀ i j, e i = 0 → e j = 0 → H.toMatrix i j = 0 := by
  refine ⟨fun hH i j hi hj ↦ ?_, fun h0 u v hu hv ↦ ?_⟩
  · have hvec : ∀ k, e k = 0 → (diagSymm e).toMatrix *ᵥ Pi.single k (1 : ℝ) = 0 := fun k hk ↦ by
      ext r; simp only [toMatrix_diagSymm, Matrix.mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
      by_cases hr : r = k <;> simp [hr, hk]
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hH _ _ (hvec i hi) (hvec j hj)
  · have hker : ∀ w : n → ℝ, (diagSymm e).toMatrix *ᵥ w = 0 → ∀ k, e k ≠ 0 → w k = 0 := fun w hw k
      hk ↦ (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun hw k)).resolve_left hk
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : e i = 0
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      by_cases hj : e j = 0
      · rw [h0 i j hi hj, zero_mul]
      · rw [hker v hv j hj, mul_zero]
    · rw [hker u hu i hi, zero_mul]

/-- For `X ∈ ProperCone.psdCone n`, `psdTangentLineality X` equals
$T_{\mathbb{S}_+^n}(X) \cap (-T_{\mathbb{S}_+^n}(X))$. -/
theorem mem_psdTangentLineality_iff_mem_posTangentConeAt
    {X : SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) (H : SymmFrobenius n) :
    H ∈ psdTangentLineality X ↔
      H ∈ posTangentConeAt (ProperCone.psdCone n : Set (SymmFrobenius n)) X ∧
        -H ∈ posTangentConeAt (ProperCone.psdCone n : Set (SymmFrobenius n)) X := by
  classical
  obtain ⟨Q, e, hX_eq⟩ := exists_conjOrth_eq_diagSymm X
  have hXd : conjOrth Q⁻¹ X = diagSymm e := by simpa using congrArg (conjOrth Q⁻¹) hX_eq
  have he : ∀ i, 0 ≤ e i := Matrix.posSemidef_diagonal_iff.mp <| by
    have h := ProperCone.mem_psdCone_iff.mp ((conjOrth_mem_psdCone_iff Q⁻¹ X).mpr hX)
    rwa [hXd, toMatrix_diagSymm] at h
  let E : SymmFrobenius n ≃L[ℝ] SymmFrobenius n :=
    (conjOrthLinearIsometryEquiv Q).toContinuousLinearEquiv
  have hpre : (ProperCone.psdCone n : Set (SymmFrobenius n)) =
      E ⁻¹' (ProperCone.psdCone n : Set (SymmFrobenius n)) := by
    ext Y; exact (conjOrth_mem_psdCone_iff Q Y).symm
  have htan : ∀ K : SymmFrobenius n,
      K ∈ posTangentConeAt (ProperCone.psdCone n : Set (SymmFrobenius n)) X ↔
        conjOrth Q⁻¹ K ∈ posTangentConeAt (ProperCone.psdCone n : Set (SymmFrobenius n))
          (diagSymm e) := fun K ↦ by
    have h1 := VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv
      E (ProperCone.psdCone n : Set (SymmFrobenius n)) (diagSymm e)
    rw [← hpre] at h1; rw [h1, Set.mem_preimage]; simp [E, hX_eq]
  rw [htan H, htan (-H), conjOrth_neg_eq, posTangentConeAt_psdCone_diag e he,
    ← conjOrth_conjOrth_inv Q H, ← mem_psdTangentLineality_conjOrth_iff Q, hXd,
    mem_psdTangentLineality_diag_iff]
  simp only [Set.mem_ofPred_eq, conjOrth_inv_conjOrth]
  set K := conjOrth Q⁻¹ H
  refine ⟨fun h0 ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ i j hi hj ↦ ?_⟩
  · rw [show (principalSubmatrix (fun i ↦ e i = 0) K).toMatrix = 0 by
      ext a b; exact h0 a.1 b.1 a.2 b.2]; exact Matrix.PosSemidef.zero
  · rw [show (principalSubmatrix (fun i ↦ e i = 0) (-K)).toMatrix = 0 by
      ext a b; simp [h0 a.1 b.1 a.2 b.2]]; exact Matrix.PosSemidef.zero
  · refine zero_block_of_psd_diag h1 (q := fun _ ↦ True) (fun c _ ↦ ?_) (a := ⟨i, hi⟩)
      (b := ⟨j, hj⟩) (Or.inl trivial)
    have hp := h1.diag_nonneg (i := c); have hn := h2.diag_nonneg (i := c)
    simp only [toMatrix_principalSubmatrix_apply, map_neg, Matrix.neg_apply] at hp hn
    simp only [toMatrix_principalSubmatrix_apply]; linarith

/-- Primal constraint nondegeneracy: $\ker \mathcal{A} + \mathcal{L}_{\mathbb{S}_+^n}(X) =
\mathbb{S}^n$ (`cor:soa:coneC-equal-coneT` Part 1). -/
def StandardSdp.IsPrimalNondegenerate (P : StandardSdp n m) (X : SymmFrobenius n) : Prop :=
  LinearMap.ker P.A ⊔ psdTangentLineality X = ⊤

lemma StandardSdp.isPrimalNondegenerate_def (P : StandardSdp n m) (X : SymmFrobenius n) :
    P.IsPrimalNondegenerate X ↔ LinearMap.ker P.A ⊔ psdTangentLineality X = ⊤ := by rfl

/-- Dual constraint nondegeneracy: $\mathrm{range}\,\mathcal{A}^* +
\mathcal{L}_{\mathbb{S}_+^n}(S) = \mathbb{S}^n$ (`cor:soa:coneC-equal-coneT` Part 1). -/
def StandardSdp.IsDualNondegenerate (P : StandardSdp n m) (S : SymmFrobenius n) : Prop :=
  LinearMap.range P.A.adjoint ⊔ psdTangentLineality S = ⊤

lemma StandardSdp.isDualNondegenerate_def (P : StandardSdp n m) (S : SymmFrobenius n) :
    P.IsDualNondegenerate S ↔ LinearMap.range P.A.adjoint ⊔ psdTangentLineality S = ⊤ := by rfl

private lemma sup_eq_top_conjOrth_iff [DecidableEq n] (Q : orthogonalGroup n ℝ)
    {M₁ M₂ N₁ N₂ : Submodule ℝ (SymmFrobenius n)}
    (hM : ∀ U, U ∈ M₁ ↔ conjOrth Q U ∈ M₂) (hN : ∀ V, V ∈ N₁ ↔ conjOrth Q V ∈ N₂) :
    M₁ ⊔ N₁ = ⊤ ↔ M₂ ⊔ N₂ = ⊤ := by
  simp only [Submodule.eq_top_iff', Submodule.mem_sup]
  refine ⟨fun h Y ↦ ?_, fun h Y ↦ ?_⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := h (conjOrth Q⁻¹ Y)
    exact ⟨conjOrth Q U, (hM U).mp hU, conjOrth Q V, (hN V).mp hV, by
      simpa [conjOrth_add] using congrArg (conjOrth Q) hUV⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := h (conjOrth Q Y)
    exact ⟨conjOrth Q⁻¹ U, (hM _).mpr (by simpa using hU), conjOrth Q⁻¹ V,
      (hN _).mpr (by simpa using hV), by simpa [conjOrth_add] using congrArg (conjOrth Q⁻¹) hUV⟩

@[simp] theorem StandardSdp.isPrimalNondegenerate_conjOrth_iff [DecidableEq n]
    (P : StandardSdp n m) (Q : orthogonalGroup n ℝ) (X : SymmFrobenius n) :
    (P.conjOrth Q).IsPrimalNondegenerate (arxiv_2602_20103.conjOrth Q⁻¹ X) ↔
      P.IsPrimalNondegenerate X :=
  sup_eq_top_conjOrth_iff Q (fun _ ↦ by simp [LinearMap.mem_ker])
    (fun V ↦ mem_psdTangentLineality_conjOrth_iff Q X V)

@[simp] theorem StandardSdp.isDualNondegenerate_conjOrth_iff [DecidableEq n]
    (P : StandardSdp n m) (Q : orthogonalGroup n ℝ) (S : SymmFrobenius n) :
    (P.conjOrth Q).IsDualNondegenerate (arxiv_2602_20103.conjOrth Q⁻¹ S) ↔
      P.IsDualNondegenerate S :=
  sup_eq_top_conjOrth_iff Q (fun U ↦ by
      simp only [LinearMap.mem_range, conjOrth_adjoint]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simpa using congrArg (arxiv_2602_20103.conjOrth Q) hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, by simpa using congrArg (arxiv_2602_20103.conjOrth Q⁻¹) hy⟩⟩)
    (fun V ↦ mem_psdTangentLineality_conjOrth_iff Q S V)

/-- **Corollary 1 (`cor:soa:coneC-equal-coneT`), Part (1)**: Primal and dual constraint
nondegeneracy imply $\mathcal{C} = \mathcal{T} = \{0\}$. -/
theorem StandardSdp.coneC_eq_coneT_of_nondegenerate (P : StandardSdp n m)
    {σ : ℝ} (hσ : 0 < σ) {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    (hPN : P.IsPrimalNondegenerate Zbar.posPart)
    (hDN : P.IsDualNondegenerate (σ⁻¹ • (-Zbar.negPart))) :
    (P.coneC Zbar : Set (SymmFrobenius n)) = {0} ∧
      (P.coneC Zbar : Set (SymmFrobenius n)) = P.coneT σ Zbar := by
  classical
  have hC0 : (P.coneC Zbar : Set (SymmFrobenius n)) = {0} := by
    obtain ⟨Q, d, hZ⟩ := exists_conjOrth_eq_diagSymm Zbar
    set P' := P.conjOrth Q
    have hZd : arxiv_2602_20103.conjOrth Q⁻¹ Zbar = diagSymm d := by
      simpa using congrArg (arxiv_2602_20103.conjOrth Q⁻¹) hZ
    have hPN' : P'.IsPrimalNondegenerate (diagSymm d).posPart := by
      rw [← hZd, posPart_conjOrth]; exact (P.isPrimalNondegenerate_conjOrth_iff Q _).mpr hPN
    have hDN' : P'.IsDualNondegenerate (σ⁻¹ • (-(diagSymm d).negPart)) := by
      rw [← hZd, negPart_conjOrth, ← conjOrth_neg_eq, ← conjOrth_smul]
      exact (P.isDualNondegenerate_conjOrth_iff Q _).mpr hDN
    ext H; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hH ↦ ?_, fun h0 ↦ h0 ▸ (P.coneC Zbar).zero_mem⟩
    set H' := arxiv_2602_20103.conjOrth Q⁻¹ H
    have hH' : H' ∈ P'.coneC (diagSymm d) := by
      rw [← hZd, P.mem_coneC_conjOrth_iff]; simpa [H'] using hH
    obtain ⟨hpA, hpP⟩ := (P'.mem_coneC_iff_proj (diagSymm d) H').mp hH'
    rw [firstDirDeriv_posPart_diag] at hpA; rw [firstDirDeriv_negPart_diag] at hpP
    set U := posPartFirstDerivDiag d H'; set V := negPartFirstDerivDiag d H'
    have h14 : ∀ i j, ((0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) → H'.toMatrix i j = 0 :=
      fun _ _ hij ↦ P'.coneC_diag_pos_neg_zero d hH' hij
    have hU0 : U = 0 := by
      obtain ⟨_, ⟨y, rfl⟩, W, hW, hUW⟩ := Submodule.mem_sup.mp
        (show U ∈ LinearMap.range P'.A.adjoint ⊔
          psdTangentLineality (σ⁻¹ • (-(diagSymm d).negPart)) by rw [hDN']; trivial)
      rw [diagSymm_negPart_scaled, mem_psdTangentLineality_diag_iff] at hW
      have hU_y : inner ℝ U (P'.A.adjoint y) = 0 := by
        rw [← P'.projA_adjoint y, ← P'.inner_projA_left, hpA, inner_zero_left]
      have hU_W : inner ℝ U W = 0 := by
        rw [SymmFrobenius.inner_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi : d i < 0
        · rw [posPartFirstDerivDiag_eq_zero_of_neg d h14 (Or.inl hi), zero_mul]
        · by_cases hj : d j < 0
          · rw [posPartFirstDerivDiag_eq_zero_of_neg d h14 (Or.inr hj), zero_mul]
          · rw [hW i j (by simp [min_eq_right (not_lt.mp hi)])
              (by simp [min_eq_right (not_lt.mp hj)]), mul_zero]
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
        rw [show inner ℝ U U = inner ℝ U (P'.A.adjoint y + W) by rw [hUW],
          inner_add_right, hU_y, hU_W, add_zero]
    have hV0 : V = 0 := by
      obtain ⟨W₁, hW₁, W₂, hW₂, hVW⟩ := Submodule.mem_sup.mp
        (show V ∈ LinearMap.ker P'.A ⊔ psdTangentLineality (diagSymm d).posPart by
          rw [hPN']; trivial)
      rw [posPart_diagSymm, mem_psdTangentLineality_diag_iff] at hW₂
      have hV_1 : inner ℝ V W₁ = 0 := by
        rw [show W₁ = P'.projAPerp W₁ by
          rw [P'.projAPerp_apply, (P'.projA_eq_zero_iff W₁).mpr hW₁, sub_zero],
          ← P'.inner_projAPerp_left, hpP, inner_zero_left]
      have hV_2 : inner ℝ V W₂ = 0 := by
        rw [SymmFrobenius.inner_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi : 0 < d i
        · rw [negPartFirstDerivDiag_eq_zero_of_pos d h14 (Or.inl hi), zero_mul]
        · by_cases hj : 0 < d j
          · rw [negPartFirstDerivDiag_eq_zero_of_pos d h14 (Or.inr hj), zero_mul]
          · rw [hW₂ i j (max_eq_right (not_lt.mp hi)) (max_eq_right (not_lt.mp hj)), mul_zero]
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
        rw [show inner ℝ V V = inner ℝ V (W₁ + W₂) by rw [hVW],
          inner_add_right, hV_1, hV_2, add_zero]
    have hH'0 : H' = 0 := by
      simpa [U, V, hU0, hV0] using (posPartFirstDerivDiag_add_negPartFirstDerivDiag d H').symm
    simpa [H', ← conjOrthLinearIsometryEquiv_apply] using
      congrArg (arxiv_2602_20103.conjOrth Q) hH'0
  refine ⟨hC0, Set.Subset.antisymm ?_ (P.coneT_subset_coneC hσ hZbar)⟩
  rw [hC0]; exact Set.singleton_subset_iff.mpr (P.zero_mem_coneT hZbar)

private lemma eventually_psd_diagSymm_add_smul [DecidableEq n] (p : n → Prop)
    {e : n → ℝ} {W : SymmFrobenius n} (he_pos : ∀ i, p i → 0 < e i)
    (he_zero : ∀ i, ¬ p i → e i = 0)
    (hW0 : ∀ i j, (¬ p i ∨ ¬ p j) → W.toMatrix i j = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, diagSymm e + t • W ∈ ProperCone.psdCone n := by
  classical
  have hpd : (principalSubmatrix p (diagSymm e)).toMatrix.PosDef := by
    rw [show (principalSubmatrix p (diagSymm e)).toMatrix =
        Matrix.diagonal fun i : {k // p k} ↦ e i.1 by
      ext ⟨i, _⟩ ⟨j, _⟩; simp [Matrix.diagonal_apply, Subtype.mk.injEq], Matrix.posDef_diagonal_iff]
    exact fun i ↦ he_pos i.1 i.2
  have hcont : Continuous
      (fun t : ℝ ↦ principalSubmatrix p (diagSymm e) + t • principalSubmatrix p W) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : principalSubmatrix p (diagSymm e) + (0 : ℝ) • principalSubmatrix p W ∈
      interior (ProperCone.psdCone {k // p k} : Set _) := by
    rw [zero_smul, add_zero]; exact ProperCone.mem_interior_psdCone_iff.mpr hpd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      principalSubmatrix p (diagSymm e) + t • principalSubmatrix p W ∈
        (ProperCone.psdCone {k // p k} : Set _) :=
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually <|
      Filter.mem_of_superset (isOpen_interior.mem_nhds h0) interior_subset
  filter_upwards [hev] with t ht
  refine ProperCone.mem_psdCone_iff.mpr (psd_of_zero_outside p (fun i j hij ↦ ?_)
    (psd_submatrix_of_eq (ProperCone.mem_psdCone_iff.mp ht) id fun _ _ ↦ by simp))
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, toMatrix_diagSymm,
    Matrix.diagonal_apply, hW0 i j hij, smul_zero, add_zero]
  by_cases h1 : i = j
  · subst h1; simp [he_zero i (hij.elim id id)]
  · simp [h1]

/-- **Corollary 1 (`cor:soa:coneC-equal-coneT`), Part (2)**: Strict complementarity at `Zbar`
implies $\mathcal{C} = \mathcal{T}$. -/
theorem StandardSdp.coneC_eq_coneT_of_strictlyComplementary (P : StandardSdp n m)
    {σ : ℝ} (hσ : 0 < σ) {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    (hSC : (Zbar.posPart.toMatrix + (σ⁻¹ • (-Zbar.negPart)).toMatrix).PosDef) :
    (P.coneC Zbar : Set (SymmFrobenius n)) = P.coneT σ Zbar := by
  classical
  refine Set.Subset.antisymm ?_ (P.coneT_subset_coneC hσ hZbar)
  obtain ⟨Q, d, hZ⟩ := exists_conjOrth_eq_diagSymm Zbar
  set P' := P.conjOrth Q
  have hZd : arxiv_2602_20103.conjOrth Q⁻¹ Zbar = diagSymm d := by
    simpa using congrArg (arxiv_2602_20103.conjOrth Q⁻¹) hZ
  have hZmem' : diagSymm d ∈ P'.diffOptSet σ := by
    rw [← hZd, P.mem_diffOptSet_conjOrth_iff]; simpa using hZbar
  obtain ⟨hXbar', hSbar'⟩ := (P'.mem_diffOptSet_iff_posPart_negPart hσ (diagSymm d)).mp hZmem'
  have hd_ne : ∀ i, d i ≠ 0 := by
    have hpd' : ((diagSymm d).posPart + σ⁻¹ • (-(diagSymm d).negPart)).toMatrix.PosDef := by
      have hconj : arxiv_2602_20103.conjOrth Q⁻¹ (Zbar.posPart + σ⁻¹ • (-Zbar.negPart)) =
          (diagSymm d).posPart + σ⁻¹ • (-(diagSymm d).negPart) := by
        rw [conjOrth_add, conjOrth_smul, conjOrth_neg_eq, ← posPart_conjOrth, ← negPart_conjOrth,
          hZd]
      rw [← hconj, posDef_conjOrth_iff, map_add]; exact hSC
    have hdiag : ((diagSymm d).posPart + σ⁻¹ • (-(diagSymm d).negPart)).toMatrix =
        Matrix.diagonal (fun i ↦ max (d i) 0 + σ⁻¹ * (-min (d i) 0)) := by
      rw [posPart_diagSymm, diagSymm_negPart_scaled, map_add, toMatrix_diagSymm, toMatrix_diagSymm]
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.posDef_diagonal_iff] at hpd'
    intro i hi; have hlt := hpd' i; simp [hi] at hlt
  let eX : n → ℝ := fun i ↦ max (d i) 0
  let eS : n → ℝ := fun i ↦ σ⁻¹ * (-min (d i) 0)
  have hXdiag : (diagSymm d).posPart = diagSymm eX := posPart_diagSymm d
  have hSdiag : σ⁻¹ • (-(diagSymm d).negPart) = diagSymm eS := diagSymm_negPart_scaled σ d
  intro H hH
  set H' := arxiv_2602_20103.conjOrth Q⁻¹ H
  have hH' : H' ∈ P'.coneC (diagSymm d) := by
    rw [← hZd, P.mem_coneC_conjOrth_iff]; simpa [H'] using hH
  suffices hH'T : H' ∈ P'.coneT σ (diagSymm d) by
    simpa [H'] using (P.mem_coneT_conjOrth_iff Q σ Zbar H').mp (hZd ▸ hH'T)
  obtain ⟨hpA, hpP⟩ := (P'.mem_coneC_iff_proj (diagSymm d) H').mp hH'
  rw [firstDirDeriv_posPart_diag] at hpA; rw [firstDirDeriv_negPart_diag] at hpP
  set U := posPartFirstDerivDiag d H'; set V := negPartFirstDerivDiag d H'
  have h14 : ∀ i j, ((0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j)) → H'.toMatrix i j = 0 :=
    fun _ _ hij ↦ P'.coneC_diag_pos_neg_zero d hH' hij
  have hU0 : ∀ i j, (¬ (0 < d i) ∨ ¬ (0 < d j)) → U.toMatrix i j = 0 := fun i j hij ↦
    posPartFirstDerivDiag_eq_zero_of_neg d h14
      (hij.imp (fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hd_ne i))
        (fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hd_ne j)))
  have hV0 : ∀ i j, (¬ (d i < 0) ∨ ¬ (d j < 0)) → V.toMatrix i j = 0 := fun i j hij ↦
    negPartFirstDerivDiag_eq_zero_of_pos d h14
      (hij.imp (fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hd_ne i).symm)
        (fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hd_ne j).symm))
  obtain ⟨y', S', hK'⟩ := (P'.mem_primalOptSet_iff _).mp hXbar'
  have hAX' : P'.A (diagSymm d).posPart = P'.b := ((P'.isKktPoint_iff _ y' S').mp hK').1
  have hSbar_C : P'.projAPerp (σ⁻¹ • (-(diagSymm d).negPart) - P'.C) = 0 :=
    (P'.dualOptSet_eq_of_mem_primalOptSet hXbar' ▸ hSbar').1
  have hX_psd := eventually_psd_diagSymm_add_smul (fun i ↦ 0 < d i) (e := eX) (W := U)
    (fun i hi ↦ by simpa [eX, max_eq_left hi.le] using hi)
    (fun i hi ↦ max_eq_right (not_lt.mp hi)) hU0
  have hS_psd := eventually_psd_diagSymm_add_smul (fun i ↦ d i < 0) (e := eS) (W := -σ⁻¹ • V)
    (fun i hi ↦ mul_pos (inv_pos.mpr hσ) (by simpa [min_eq_left hi.le] using neg_pos.mpr hi))
    (fun i hi ↦ by simp [eS, min_eq_right (not_lt.mp hi)])
    (fun i j hij ↦ by simp [hV0 i j hij])
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t ↦ diagSymm d + t • H') ?_
    (tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      simp only [add_sub_cancel_left, inv_smul_smul₀ ht.ne'])
  filter_upwards [hX_psd, hS_psd] with t hXt hSt
  have hXmem : (diagSymm d).posPart + t • U ∈ P'.primalOptSet := by
    rw [P'.primalOptSet_eq_of_mem_dualOptSet hAX' hSbar', hXdiag, hSdiag]
    refine ⟨by rw [add_sub_cancel_left, map_smul, hpA, smul_zero], hXt,
      inner_diagSymm_eq_zero_of_diag_zero _ eS fun i ↦ ?_⟩
    by_cases hi : d i < 0
    · simp [eX, max_eq_right hi.le, hU0 i i (Or.inl (not_lt.mpr hi.le))]
    · simp [eS, min_eq_right (not_lt.mp hi)]
  have hSmem : σ⁻¹ • (-(diagSymm d).negPart) + t • (-σ⁻¹ • V) ∈ P'.dualOptSet := by
    rw [P'.dualOptSet_eq_of_mem_primalOptSet hXbar', hSdiag, hXdiag]
    refine ⟨by rw [← hSdiag, add_sub_right_comm, map_add, map_smul, hSbar_C, zero_add,
        show -σ⁻¹ • V = (-σ⁻¹) • V by simp, map_smul, hpP, smul_zero, smul_zero], hSt,
      inner_diagSymm_eq_zero_of_diag_zero _ eX fun i ↦ ?_⟩
    by_cases hi : 0 < d i
    · simp [eS, min_eq_right hi.le, hV0 i i (Or.inl (not_lt.mpr hi.le))]
    · simp [eX, max_eq_right (not_lt.mp hi)]
  refine (P'.mem_diffOptSet_iff σ _).mpr ⟨_, hXmem, _, hSmem, ?_⟩
  have hσV : σ • (-σ⁻¹ • V) = -V := by
    rw [show -σ⁻¹ • V = (-σ⁻¹) • V by simp, smul_smul, mul_neg, mul_inv_cancel₀ hσ.ne',
      neg_one_smul]
  have hsum : ((diagSymm d).posPart + t • U) -
      σ • (σ⁻¹ • (-(diagSymm d).negPart) + t • (-σ⁻¹ • V)) =
      ((diagSymm d).posPart + (diagSymm d).negPart) + t • (U + V) := by
    rw [smul_add, smul_inv_smul₀ hσ.ne', smul_comm σ t, hσV]; module
  rw [hsum, (diagSymm d).posPart_add_negPart, posPartFirstDerivDiag_add_negPartFirstDerivDiag]

/-- Determinant form of Corollary 1 Part (2): `Zbar.toMatrix.det ≠ 0` implies
$\mathcal{C} = \mathcal{T}$. -/
theorem StandardSdp.coneC_eq_coneT_of_det_ne_zero [DecidableEq n] (P : StandardSdp n m)
    {σ : ℝ} (hσ : 0 < σ) {Zbar : SymmFrobenius n} (hZbar : Zbar ∈ P.diffOptSet σ)
    (hdet : Zbar.toMatrix.det ≠ 0) :
    (P.coneC Zbar : Set (SymmFrobenius n)) = P.coneT σ Zbar := by
  obtain ⟨hX, hS⟩ := (P.mem_diffOptSet_iff_posPart_negPart hσ Zbar).mp hZbar
  obtain ⟨y, hK⟩ := P.isKktPoint_of_mem_optSet hX hS
  have hZeq : Zbar.posPart - σ • (σ⁻¹ • (-Zbar.negPart)) = Zbar := by
    rw [smul_inv_smul₀ hσ.ne', sub_neg_eq_add, Zbar.posPart_add_negPart]
  exact P.coneC_eq_coneT_of_strictlyComplementary hσ hZbar <|
    (P.posDef_add_iff_det_sub_smul_ne_zero hK hσ).mpr (by rwa [hZeq])

/-- **Corollary 1 (`cor:soa:coneC-equal-coneT`), Part (3)**: Local linear growth around `Zbar`
implies $\mathcal{C} = \mathcal{T}$. -/
theorem StandardSdp.coneC_eq_coneT_of_local_linear_growth (P : StandardSdp n m)
    {σ : ℝ} (hσ : 0 < σ) {Xtilde Zbar : SymmFrobenius n}
    (hXtilde : P.A Xtilde = P.b) (hZbar : Zbar ∈ P.diffOptSet σ)
    (hLG : ∃ γ > 0, ∃ r > 0, ∀ Z ∈ Metric.closedBall Zbar r,
      γ * Metric.infDist Z (P.diffOptSet σ) ≤ ‖P.admmResidual σ Xtilde Z‖) :
    (P.coneC Zbar : Set (SymmFrobenius n)) = P.coneT σ Zbar := by
  refine Set.Subset.antisymm ?_ (P.coneT_subset_coneC hσ hZbar)
  obtain ⟨γ, hγ, r, hr, hgrowth⟩ := hLG
  let K : ProperCone ℝ (SymmFrobenius n) :=
    { carrier := P.coneT σ Zbar
      zero_mem' := P.zero_mem_coneT hZbar
      add_mem' := fun hx hy ↦ by
        simpa [smul_add, smul_smul] using P.smul_mem_coneT
          (P.convex_coneT hZbar hx hy (by positivity : (0 : ℝ) ≤ 2⁻¹)
            (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)) (by positivity : (0 : ℝ) ≤ 2)
      smul_mem' := fun c _ hx ↦ P.smul_mem_coneT hx c.2
      isClosed' := P.isClosed_coneT σ Zbar }
  intro H hH; by_contra hnot
  set V := K.polar.proj H
  have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr fun hV0 ↦ hnot <| by
    have hsum := K.add_polar_proj_eq_self H
    rw [show K.polar.proj H = 0 from hV0, add_zero] at hsum; exact hsum ▸ K.proj_mem H
  have hVH : inner ℝ V H = ‖V‖ ^ 2 := by
    rw [show inner ℝ V H = inner ℝ V (K.proj H + V) by rw [K.add_polar_proj_eq_self H],
      inner_add_right, real_inner_comm (K.proj H) V, K.inner_proj_polar_proj H, zero_add,
      real_inner_self_eq_norm_sq]
  have hdist : ∀ t > 0, t * ‖V‖ ≤ Metric.infDist (Zbar + t • H) (P.diffOptSet σ) := fun t ht ↦ by
    refine (Metric.le_infDist ⟨Zbar, hZbar⟩).mpr fun Z hZ ↦ ?_
    have hVZ : inner ℝ V (Z - Zbar) ≤ 0 := by
      rw [real_inner_comm]
      exact ProperCone.mem_polar_iff.mp (K.polar.proj_mem H) _
        (VariationalAnalysis.sub_mem_posTangentConeAt_of_convex (P.convex_diffOptSet σ) hZbar hZ)
    have hle : t * ‖V‖ ^ 2 ≤ ‖V‖ * dist (Zbar + t • H) Z := calc
      t * ‖V‖ ^ 2 = inner ℝ V (t • H) := by rw [inner_smul_right, hVH]
      _ ≤ inner ℝ V (t • H) - inner ℝ V (Z - Zbar) := by linarith
      _ = inner ℝ V ((Zbar + t • H) - Z) := by rw [← inner_sub_right]; congr 1; abel
      _ ≤ ‖V‖ * dist (Zbar + t • H) Z := by rw [dist_eq_norm]; exact real_inner_le_norm _ _
    exact le_of_mul_le_mul_left (by linarith [sq ‖V‖]) hV_pos
  have hlim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (P.admmResidual σ Xtilde (Zbar + t • H) -
      P.admmResidual σ Xtilde Zbar)‖) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (P.mem_coneC_iff Zbar H).mp hH; rw [P.deltaFirst_def] at h0
    simpa [h0] using (P.hasFirstDirDeriv_admmResidual σ Xtilde Zbar H).norm
  have hlb : ∀ᶠ t : ℝ in 𝓝[>] 0,
      γ * ‖V‖ ≤ ‖t⁻¹ • (P.admmResidual σ Xtilde (Zbar + t • H) -
        P.admmResidual σ Xtilde Zbar)‖ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r / (‖H‖ + 1))] with t ⟨ht_pos, ht_lt⟩
    have hball : Zbar + t • H ∈ Metric.closedBall Zbar r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      nlinarith [(le_div_iff₀ (by positivity)).mp ht_lt.le]
    rw [(P.admmResidual_eq_zero_iff_mem_diffOptSet hXtilde hσ Zbar).mpr hZbar, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have h1 : t * (γ * ‖V‖) ≤ ‖P.admmResidual σ Xtilde (Zbar + t • H)‖ := by
      nlinarith [hgrowth _ hball, hdist t ht_pos]
    simpa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne'] using
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)
  linarith [ge_of_tendsto hlim hlb, mul_pos hγ hV_pos]

end EqualityCriteria

end Papers.arxiv_2602_20103
