module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2611_11397.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Papers.arxiv_2611_11397.RigidityThm
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character

/-!
# Coefficient-Group Criterion (Theorem 2.8)

This module formalizes Theorem 2.8 of Ruyong Feng's *Inverse problem in difference Galois theory*:
- `no_proper_gauge_of_rigidity`: no $K$-gauge transformation of a rigid $A$ with $T_A = G$ lies
  in any proper closed subgroup $H \subsetneq G$;
- `criterion`: if $A$ satisfies the rigidity hypothesis and $T_A = G$, then $G$ is the difference
  Galois group of $\sigma(Y) = A Y$ over $(K, \sigma)$.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv
open scoped TensorProduct MatrixGroups

/-! ### Coefficient-Group Criterion (Theorem 2.8) -/

/-- **Theorem 2.8(1)** (`\label{result_original_5_2,criterion}`): Under the rigidity hypothesis
$A(x) = h + O(x^{-2})$ with $h$ semisimple and
$1 \notin \mathrm{span}_{\mathbb{Q}} \mathcal{P}(A)$,
if $T_A = G$, then no $K$-gauge transformation $\sigma(B) A B^{-1}$ ($B \in G(K)$) lies in any
proper closed subgroup $H \subsetneq G$. -/
private lemma eq_zero_of_includeRight_eq_zero {C : Type u} [Field C]
    (A : Type u) [CommRing A] [Algebra C A] (y : A)
    (hy : (Algebra.TensorProduct.includeRight (R := C) (A := RatFunc C) (B := A)) y = 0) :
    y = 0 := by
  obtain ⟨Q_K, hQ_K⟩ := Submodule.exists_isCompl (C ∙ (1 : RatFunc C))
  let φ : RatFunc C →ₗ[C] C :=
    (LinearEquiv.toSpanNonzeroSingleton C (RatFunc C) (1 : RatFunc C)
        one_ne_zero).symm.toLinearMap ∘ₗ
      Submodule.projectionOnto (C ∙ (1 : RatFunc C)) Q_K hQ_K
  have hφ1 : φ 1 = 1 := by
    have hmem : (1 : RatFunc C) ∈ C ∙ (1 : RatFunc C) := Submodule.mem_span_singleton_self 1
    change (LinearEquiv.toSpanNonzeroSingleton C (RatFunc C) (1 : RatFunc C) one_ne_zero).symm
      (Submodule.projectionOnto (C ∙ (1 : RatFunc C)) Q_K hQ_K 1) = 1
    rw [Submodule.projectionOnto_apply_left hQ_K ⟨1, hmem⟩]
    apply (LinearEquiv.toSpanNonzeroSingleton C (RatFunc C) (1 : RatFunc C) one_ne_zero).injective
    simp
  have h1 := congrArg (fun z : RatFunc C ⊗[C] A ↦ TensorProduct.lid C A (φ.rTensor A z)) hy
  rw [map_zero] at h1
  change TensorProduct.lid C A (φ.rTensor A ((1 : RatFunc C) ⊗ₜ[C] y)) = 0 at h1
  rw [LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul] at h1
  exact h1

private lemma stab_conj_of_algHom {C : Type u} [Field C]
    {Q_H : Type u} [CommRing Q_H] [HopfAlgebra C Q_H]
    (W : Type u) [AddCommGroup W] [Module C W] [TauCeti.Comodule C Q_H W]
    (ℓ L₀ : Submodule C W) (w w₀ : W)
    (B_pt : WithConv (Q_H →ₐ[C] CommAlgCat.of C (RatFunc C)))
    (r : RatFunc C)
    (hr : r • (TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w)) =
      (1 : RatFunc C) ⊗ₜ[C] w₀)
    (hr_ne : r ≠ 0)
    (hℓ_span : ℓ = C ∙ w) (hL₀_span : L₀ = C ∙ w₀)
    (S : CommAlgCat.{u} C) (ι_K : RatFunc C →ₐ[C] S)
    (g_univ : WithConv (Q_H →ₐ[C] S))
    (hstab_L₀ : ∀ g : WithConv (Q_H →ₐ[C] S),
      (L₀.baseChange S).map (TauCeti.Comodule.endOfPoint W g.ofConv) = L₀.baseChange S) :
    (ℓ.baseChange S).map (TauCeti.Comodule.endOfPoint W g_univ.ofConv) = ℓ.baseChange S := by
  let B_S : WithConv (Q_H →ₐ[C] S) := AlgHom.mapValue ι_K B_pt
  let g₀ : WithConv (Q_H →ₐ[C] S) := B_S⁻¹ * g_univ * B_S
  have hg₀_stab := hstab_L₀ g₀
  have hS_trans : L₀.baseChange S =
      (ℓ.baseChange S).map (TauCeti.Comodule.pointsAction W B_S⁻¹).toLinearMap := by
    have hr_S : ι_K.toLinearMap.rTensor W
        (r • (TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w))) =
        (1 : S) ⊗ₜ[C] w₀ := by
      simpa using congrArg (ι_K.toLinearMap.rTensor W) hr
    have hcomp := LinearMap.congr_fun
      (TauCeti.Comodule.rTensor_comp_endOfPoint W ι_K B_pt⁻¹.ofConv)
      ((1 : RatFunc C) ⊗ₜ[C] w)
    simp only [LinearMap.comp_apply] at hcomp
    have hLHS : ι_K.toLinearMap.rTensor W
          (TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w)) =
        TauCeti.Comodule.pointsAction W B_S⁻¹ ((1 : S) ⊗ₜ[C] w) := by
      have hinv : B_S⁻¹.ofConv = ι_K.comp B_pt⁻¹.ofConv := by
        have h1 : B_S⁻¹ = AlgHom.mapValue ι_K B_pt⁻¹ := (map_inv _ B_pt).symm
        rw [h1]
        ext x
        rw [AlgHom.mapValue_apply]
      have hL1 : TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w) =
          (TauCeti.Comodule.endOfPoint W B_pt⁻¹.ofConv).restrictScalars C
            ((1 : RatFunc C) ⊗ₜ[C] w) :=
        LinearMap.congr_fun (TauCeti.Comodule.pointsAction_toLinearMap (V := W) B_pt⁻¹) _
      have hL2 : TauCeti.Comodule.pointsAction W B_S⁻¹ ((1 : S) ⊗ₜ[C] w) =
          (TauCeti.Comodule.endOfPoint W B_S⁻¹.ofConv).restrictScalars C ((1 : S) ⊗ₜ[C] w) :=
        LinearMap.congr_fun (TauCeti.Comodule.pointsAction_toLinearMap (V := W) B_S⁻¹) _
      rw [hL1, hL2, hinv, hcomp, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    have hRHS : ι_K.toLinearMap.rTensor W
          (r • (TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w))) =
        (ι_K r) • (ι_K.toLinearMap.rTensor W
          (TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w))) := by
      have h1 : ∀ z : RatFunc C ⊗[C] W,
          ι_K.toLinearMap.rTensor W (r • z) = (ι_K r) • ι_K.toLinearMap.rTensor W z := by
        intro z
        refine z.inductionOn (fun a m ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp [TensorProduct.smul_tmul', smul_eq_mul, map_mul]
        · simp [smul_add, hx, hy]
      exact h1 _
    have hr_eq_S : (ι_K r) • TauCeti.Comodule.pointsAction W B_S⁻¹ ((1 : S) ⊗ₜ[C] w) =
        (1 : S) ⊗ₜ[C] w₀ := by
      rw [← hLHS, ← hRHS, hr_S]
    have hunit : IsUnit (ι_K r) := (IsUnit.mk0 r hr_ne).map ι_K
    rw [hL₀_span, hℓ_span, Submodule.baseChange_span, Submodule.baseChange_span,
      Set.image_singleton, Set.image_singleton, Submodule.map_span, Set.image_singleton]
    change S ∙ ((1 : S) ⊗ₜ[C] w₀) =
      S ∙ TauCeti.Comodule.pointsAction W B_S⁻¹ ((1 : S) ⊗ₜ[C] w)
    rw [← hr_eq_S, Submodule.span_singleton_smul_eq hunit]
  have hconj : g_univ = B_S * g₀ * B_S⁻¹ := by
    dsimp only [g₀]
    group
  rw [hconj]
  have hmap : TauCeti.Comodule.endOfPoint W (B_S * g₀ * B_S⁻¹).ofConv =
      (TauCeti.Comodule.pointsAction W B_S).toLinearMap ∘ₗ
        (TauCeti.Comodule.endOfPoint W g₀.ofConv) ∘ₗ
        (TauCeti.Comodule.pointsAction W B_S⁻¹).toLinearMap :=
    LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply,
        ← LinearMap.congr_fun (TauCeti.Comodule.pointsAction_toLinearMap (V := W) _),
        map_mul, mul_apply_eq_comp, LinearEquiv.coe_coe]
  have hcomp_id : (TauCeti.Comodule.pointsAction W B_S).toLinearMap ∘ₗ
      (TauCeti.Comodule.pointsAction W B_S⁻¹).toLinearMap = LinearMap.id :=
    LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, (TauCeti.Comodule.pointsAction W).map_inv,
        ← mul_apply_eq_comp, mul_inv_cancel]
      rfl
  have hmap_comp : ∀ (f g : (↥S ⊗[C] W) →ₗ[↥S] (↥S ⊗[C] W))
      (p : Submodule ↥S (↥S ⊗[C] W)), p.map (g ∘ₗ f) = (p.map f).map g := fun f g p ↦ by
    ext y
    simp only [Submodule.mem_map, LinearMap.comp_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [hmap, hmap_comp, hmap_comp, ← hS_trans, hg₀_stab, hS_trans, ← hmap_comp, hcomp_id,
    Submodule.map_id]

private lemma quotientIdeal_eq_bot_of_stab_conj {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (J_G : TauCeti.HopfIdeal C (_root_.CommHopfAlgCat.quotient
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I))
    (W : Type u) [AddCommGroup W] [Module C W]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) W]
    (ℓ L₀ : Submodule C W) (w w₀ : W)
    (B_pt : WithConv ((TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) →ₐ[C]
      (CommAlgCat.of C (RatFunc C))))
    (r : RatFunc C)
    (hr : r • (TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w)) =
      (1 : RatFunc C) ⊗ₜ[C] w₀)
    (hr_ne : r ≠ 0)
    (hℓ_span : ℓ = C ∙ w) (hL₀_span : L₀ = C ∙ w₀)
    (hℓ_stab : ∀ (S : CommAlgCat.{u} C)
      (g : TauCeti.HopfAlgebra.points
        (H := _root_.CommHopfAlgCat.quotient
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I) S),
      g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.quotient
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I) J_G S ↔
      (ℓ.baseChange S).map (TauCeti.Comodule.endOfPoint W g.ofConv) = ℓ.baseChange S)
    (hstab_L₀ : ∀ (S : CommAlgCat.{u} C)
      (g : WithConv ((TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) →ₐ[C] S)),
      (L₀.baseChange S).map (TauCeti.Comodule.endOfPoint W g.ofConv) = L₀.baseChange S) :
    J_G = ⊥ := by
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let S : CommAlgCat.{u} C := CommAlgCat.of C (RatFunc C ⊗[C] (H ⧸ I.toIdeal))
  let ι_K : RatFunc C →ₐ[C] S := Algebra.TensorProduct.includeLeft
  let ι_G : (H ⧸ I.toIdeal) →ₐ[C] S := Algebra.TensorProduct.includeRight
  let g_univ : WithConv ((H ⧸ I.toIdeal) →ₐ[C] S) := WithConv.toConv ι_G
  have hgu_stab : (ℓ.baseChange S).map (TauCeti.Comodule.endOfPoint W g_univ.ofConv) =
      ℓ.baseChange S :=
    stab_conj_of_algHom W ℓ L₀ w w₀ B_pt r hr hr_ne hℓ_span hL₀_span S ι_K g_univ
      (hstab_L₀ S)
  have hgu_JG : g_univ ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.quotient H I) J_G S :=
    (hℓ_stab S g_univ).mpr hgu_stab
  ext y
  rw [TauCeti.HopfIdeal.mem_bot]
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy]; exact zero_mem _⟩
  exact eq_zero_of_includeRight_eq_zero (H ⧸ I.toIdeal) y
    ((TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hgu_JG y hy)

private lemma quotientIdeal_eq_bot_of_line_stabilizer {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hA : IsRigidityHypothesis I A)
    (hTA : coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n A.1) = I)
    (J_G : TauCeti.HopfIdeal C (_root_.CommHopfAlgCat.quotient
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I))
    (D_sub : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (B : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hD_eq : TauCeti.GeneralLinear.pointsMulEquiv n D_sub.1 =
      Matrix.GeneralLinearGroup.map (shiftHom C) (TauCeti.GeneralLinear.pointsMulEquiv n B.1) *
        TauCeti.GeneralLinear.pointsMulEquiv n A.1 *
        (TauCeti.GeneralLinear.pointsMulEquiv n B.1)⁻¹)
    (hD_JG : liftSubgroupPoint I D_sub ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I)
        J_G (CommAlgCat.of C (RatFunc C)))
    (W : Type u) [AddCommGroup W] [Module C W] [Module.Finite C W]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) W]
    (ℓ : Submodule C W) (hℓ_dim : Module.finrank C ℓ = 1)
    (hℓ_stab : ∀ (S : CommAlgCat.{u} C)
      (g : TauCeti.HopfAlgebra.points
        (H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) S),
      g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.quotient
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I) J_G S ↔
        (ℓ.baseChange S).map (TauCeti.Comodule.endOfPoint W g.ofConv) = ℓ.baseChange S) :
    J_G = ⊥ := by
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let q := _root_.CommHopfAlgCat.mkQuotient H I
  have hq_surj : Function.Surjective (q.hom : H →ₐc[C] (H ⧸ I.toIdeal)) :=
    _root_.CommHopfAlgCat.mkQuotient_surjective H I
  have hℓ_ne : ℓ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hℓ_dim; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hℓ_ne
  have hℓ_span : ℓ = C ∙ w :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
      (by rw [finrank_span_singleton hw_ne, hℓ_dim])).symm
  let B_pt := liftSubgroupPoint I B
  let A_pt := liftSubgroupPoint I A
  let D_pt' := liftSubgroupPoint I D_sub
  let v : RatFunc C ⊗[C] W :=
    TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w)
  let L : Submodule (RatFunc C) (RatFunc C ⊗[C] W) :=
    (ℓ.baseChange (RatFunc C)).map (TauCeti.Comodule.pointsAction W B_pt⁻¹).toLinearMap
  have hL_span : L = (RatFunc C) ∙ v := by
    dsimp only [L]
    rw [hℓ_span, Submodule.baseChange_span, Set.image_singleton, Submodule.map_span,
      Set.image_singleton]
    rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1w : (1 : RatFunc C) ⊗ₜ[C] w = 0 := by
      have := congrArg (TauCeti.Comodule.pointsAction W B_pt) hv0
      simpa [v] using this
    obtain ⟨Q_K, hQ_K⟩ := Submodule.exists_isCompl (C ∙ (1 : RatFunc C))
    let φ : RatFunc C →ₗ[C] C :=
      (LinearEquiv.toSpanNonzeroSingleton C (RatFunc C) (1 : RatFunc C)
          one_ne_zero).symm.toLinearMap ∘ₗ
        Submodule.projectionOnto (C ∙ (1 : RatFunc C)) Q_K hQ_K
    have hφ1 : φ 1 = 1 := by
      have hmem : (1 : RatFunc C) ∈ C ∙ (1 : RatFunc C) := Submodule.mem_span_singleton_self 1
      change (LinearEquiv.toSpanNonzeroSingleton C (RatFunc C) (1 : RatFunc C) one_ne_zero).symm
        (Submodule.projectionOnto (C ∙ (1 : RatFunc C)) Q_K hQ_K 1) = 1
      rw [Submodule.projectionOnto_apply_left hQ_K ⟨1, hmem⟩]
      apply (LinearEquiv.toSpanNonzeroSingleton C (RatFunc C)
        (1 : RatFunc C) one_ne_zero).injective
      simp
    have hw0 := congrArg (fun z : RatFunc C ⊗[C] W ↦ TensorProduct.lid C W (φ.rTensor W z)) h1w
    simp only [LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul] at hw0
    exact hw_ne hw0
  have hD_conj : D_pt' = AlgHom.mapValue (shiftAut C).toAlgHom B_pt * A_pt * B_pt⁻¹ := by
    apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H I (CommAlgCat.of C (RatFunc C))
    apply (TauCeti.GeneralLinear.pointsMulEquiv n).injective
    simp only [D_pt', A_pt, B_pt, map_mul, map_inv]
    have hmap_val : TauCeti.CommHopfAlgCat.quotientPointsHom H I (CommAlgCat.of C (RatFunc C))
        (AlgHom.mapValue (shiftAut C).toAlgHom (liftSubgroupPoint I B)) =
        AlgHom.mapValue (shiftAut C).toAlgHom
          (TauCeti.CommHopfAlgCat.quotientPointsHom H I (CommAlgCat.of C (RatFunc C))
            (liftSubgroupPoint I B)) := by
      apply WithConv.ofConv_injective
      ext x
      simp only [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
      erw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply,
        TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
      rfl
    rw [hmap_val, quotientPointsHom_liftSubgroupPoint, quotientPointsHom_liftSubgroupPoint,
      quotientPointsHom_liftSubgroupPoint, hD_eq]
    have hsh_rh : (((shiftAut C : RatFunc C ≃ₐ[C] RatFunc C) :
        RatFunc C →ₐ[C] RatFunc C) : RatFunc C →+* RatFunc C) = shiftHom C := by
      ext x; simp [shiftHom_apply]
    rw [TauCeti.GeneralLinear.pointsMulEquiv_mapValue, hsh_rh]
  have hL_inv : IsRationalDifferenceInvariantLine I A W L := by
    rw [isRationalDifferenceInvariantLine_iff]
    refine ⟨by rw [hL_span, finrank_span_singleton hv_ne], fun z hz ↦ ?_⟩
    rw [hL_span, Submodule.mem_span_singleton] at hz
    obtain ⟨f, rfl⟩ := hz
    have hsh_f : shiftTensor C W (f • v) = shiftAut C f • shiftTensor C W v := by
      have h1 : ∀ z : RatFunc C ⊗[C] W,
          shiftTensor C W (f • z) = shiftAut C f • shiftTensor C W z := by
        intro z
        refine z.inductionOn (fun a m ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp [TensorProduct.smul_tmul', smul_eq_mul, shiftTensor_tmul, map_mul]
        · simp [smul_add, hx, hy]
      exact h1 v
    have hsh_v : shiftTensor C W v =
        TauCeti.Comodule.pointsAction W A_pt
          (TauCeti.Comodule.pointsAction W B_pt⁻¹
            (TauCeti.Comodule.pointsAction W D_pt'⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w))) := by
      have hinv_eq :
          (AlgHom.mapValue (shiftAut C).toAlgHom B_pt)⁻¹ = A_pt * B_pt⁻¹ * D_pt'⁻¹ := by
        rw [hD_conj, mul_inv_rev, mul_inv_rev, inv_inv]
        group
      rw [show v = TauCeti.Comodule.pointsAction W B_pt⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w) from rfl,
        shiftTensor_comp_pointsAction, shiftTensor_tmul, map_one (shiftAut C), map_inv, hinv_eq]
      simp [map_mul]
    have hDinv_mem : TauCeti.Comodule.pointsAction W D_pt'⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w) ∈
        ℓ.baseChange (RatFunc C) := by
      have hstab := (hℓ_stab (CommAlgCat.of C (RatFunc C)) D_pt'⁻¹).mp (inv_mem hD_JG)
      rw [← hstab]
      change (TauCeti.Comodule.pointsAction W D_pt'⁻¹).toLinearMap ((1 : RatFunc C) ⊗ₜ[C] w) ∈ _
      rw [TauCeti.Comodule.pointsAction_toLinearMap (V := W) D_pt'⁻¹]
      exact Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem (1 : RatFunc C) hw_mem)
    rw [hsh_f, hsh_v, map_smul]
    have hmem_L : TauCeti.Comodule.pointsAction W B_pt⁻¹
        (TauCeti.Comodule.pointsAction W D_pt'⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w)) ∈ L :=
      Submodule.mem_map_of_mem hDinv_mem
    change (shiftAut C f • (TauCeti.Comodule.pointsAction W A_pt).symm
        (TauCeti.Comodule.pointsAction W A_pt
          (TauCeti.Comodule.pointsAction W B_pt⁻¹
            (TauCeti.Comodule.pointsAction W D_pt'⁻¹ ((1 : RatFunc C) ⊗ₜ[C] w))))) ∈ L
    rw [(TauCeti.Comodule.pointsAction W A_pt).symm_apply_apply]
    exact Submodule.smul_mem _ _ hmem_L
  obtain ⟨L₀, hL₀_dim, hL_eq⟩ := rigidity I A hA W L hL_inv
  have hL₀_ne : L₀ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hL₀_dim; omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₀_ne
  have hL₀_span : L₀ = C ∙ w₀ :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem))
      (by rw [finrank_span_singleton hw₀_ne, hL₀_dim])).symm
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl L₀
  let bL₀ : Module.Basis Unit C L₀ :=
    (Module.Basis.singleton Unit C).map
      (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton C L₀ (⟨w₀, hw₀_mem⟩ : L₀)) ⟨by
        intro a b hab
        have h1 : a • w₀ = b • w₀ := congrArg Subtype.val hab
        exact smul_left_injective C hw₀_ne h1, by
        rintro ⟨x, hx⟩
        rw [hL₀_span, Submodule.mem_span_singleton] at hx
        obtain ⟨a, rfl⟩ := hx
        exact ⟨a, rfl⟩⟩)
  let bQ : Module.Basis (Fin (Module.finrank C Q)) C Q := Module.finBasis C Q
  let ι := Unit ⊕ Fin (Module.finrank C Q)
  let bW : Module.Basis ι C W :=
    (bL₀.prod bQ).map (Submodule.prodEquivOfIsCompl L₀ Q hQ)
  have hbW0 : bW (Sum.inl ()) = w₀ := by
    change Submodule.prodEquivOfIsCompl L₀ Q hQ ((bL₀.prod bQ) (Sum.inl ())) = w₀
    rw [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    change ((bL₀ () : L₀) : W) = w₀
    dsimp only [bL₀]
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    change ((LinearMap.toSpanSingleton C L₀ ⟨w₀, hw₀_mem⟩ (1 : C) : L₀) : W) = w₀
    simp
  let S_gen : Set (H ⧸ I.toIdeal) :=
    {x : H ⧸ I.toIdeal | ∃ i : ι, i ≠ Sum.inl () ∧
      x = TauCeti.Comodule.coefficientMatrix (C := H ⧸ I.toIdeal) bW i (Sum.inl ())}
  let I_stab_Q : TauCeti.HopfIdeal C (H ⧸ I.toIdeal) :=
    TauCeti.HopfIdeal.ofSpan S_gen
      (by
        rintro _ ⟨i, hi, rfl⟩
        rw [TauCeti.Comodule.comul_coefficientMatrix_eq_sum bW i (Sum.inl ()),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl ()))]
        refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · exact Ideal.tmul_mem_leftTensorIdeal _ _
            (Ideal.subset_span ⟨i, hi, rfl⟩ : _ ∈ Ideal.span S_gen) _
        · refine sum_mem fun k hk ↦ Ideal.tmul_mem_rightTensorIdeal _ _ _ ?_
          exact (Ideal.subset_span ⟨k, (Finset.mem_erase.mp hk).1, rfl⟩ : _ ∈ Ideal.span S_gen))
      (by
        rintro _ ⟨i, hi, rfl⟩
        rw [TauCeti.Comodule.counit_coefficientMatrix bW i (Sum.inl ()), ite_eq_right_iff.mpr]
        exact fun h ↦ absurd h hi)
      (by
        rintro _ ⟨i, hi, rfl⟩
        let c := TauCeti.Comodule.coefficientMatrix (C := H ⧸ I.toIdeal) bW
        have hsum0 :
            ∑ k : ι, HopfAlgebra.antipode C (c (Sum.inl ()) k) * c k (Sum.inl ()) = 1 := by
          simpa [c, TauCeti.Comodule.coefficientMatrix_apply] using
            TauCeti.Comodule.sum_antipode_mul_matrixCoefficient_eq_algebraMap
              (C := H ⧸ I.toIdeal) bW (Sum.inl ()) (Sum.inl ())
        have hsumi : ∑ k : ι, HopfAlgebra.antipode C (c i k) * c k (Sum.inl ()) = 0 := by
          have hzero : bW.coord i (bW (Sum.inl ())) = 0 := by
            simp [Module.Basis.coord_apply, Module.Basis.repr_self, hi.symm]
          simpa [c, TauCeti.Comodule.coefficientMatrix_apply, hzero] using
            TauCeti.Comodule.sum_antipode_mul_matrixCoefficient_eq_algebraMap
              (C := H ⧸ I.toIdeal) bW i (Sum.inl ())
        have hinv1 : 1 - HopfAlgebra.antipode C (c (Sum.inl ()) (Sum.inl ())) *
            c (Sum.inl ()) (Sum.inl ()) ∈ Ideal.span S_gen := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl ()))] at hsum0
          have heq : 1 - HopfAlgebra.antipode C (c (Sum.inl ()) (Sum.inl ())) *
              c (Sum.inl ()) (Sum.inl ()) =
              ∑ k ∈ Finset.univ.erase (Sum.inl ()),
                HopfAlgebra.antipode C (c (Sum.inl ()) k) * c k (Sum.inl ()) := by
            rw [← hsum0]
            ring
          rw [heq]
          exact sum_mem fun k hk ↦ Ideal.mul_mem_left _ _
            (Ideal.subset_span ⟨k, (Finset.mem_erase.mp hk).1, rfl⟩)
        have hmul_mem : HopfAlgebra.antipode C (c i (Sum.inl ())) *
            c (Sum.inl ()) (Sum.inl ()) ∈ Ideal.span S_gen := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl ()))] at hsumi
          have heq : HopfAlgebra.antipode C (c i (Sum.inl ())) * c (Sum.inl ()) (Sum.inl ()) =
              - ∑ k ∈ Finset.univ.erase (Sum.inl ()),
                HopfAlgebra.antipode C (c i k) * c k (Sum.inl ()) := by
            exact eq_neg_of_add_eq_zero_left hsumi
          rw [heq]
          exact neg_mem (sum_mem fun k hk ↦ Ideal.mul_mem_left _ _
            (Ideal.subset_span ⟨k, (Finset.mem_erase.mp hk).1, rfl⟩))
        have hid : HopfAlgebra.antipode C (c i (Sum.inl ())) =
            HopfAlgebra.antipode C (c i (Sum.inl ())) *
              (1 - HopfAlgebra.antipode C (c (Sum.inl ()) (Sum.inl ())) *
                c (Sum.inl ()) (Sum.inl ())) +
            (HopfAlgebra.antipode C (c i (Sum.inl ())) * c (Sum.inl ()) (Sum.inl ())) *
              HopfAlgebra.antipode C (c (Sum.inl ()) (Sum.inl ())) := by
          ring
        rw [hid]
        exact add_mem (Ideal.mul_mem_left _ _ hinv1) (Ideal.mul_mem_right _ _ hmul_mem))
  let I_stab : TauCeti.HopfIdeal C H := I_stab_Q.comapOfSurjective q.hom hq_surj
  have hA_stab : A.1 ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I_stab (CommAlgCat.of C (RatFunc C)) := by
    have hA_L : (L.map (TauCeti.Comodule.pointsAction W A_pt).toLinearMap) = L := by
      have h1w₀ : (1 : RatFunc C) ⊗ₜ[C] w₀ ∈ L := by
        rw [hL_eq, hL₀_span, Submodule.baseChange_span, Set.image_singleton,
          TensorProduct.mk_apply]
        exact Submodule.mem_span_singleton_self _
      have hL_c : L = (RatFunc C) ∙ ((1 : RatFunc C) ⊗ₜ[C] w₀) := by
        rw [hL_eq, hL₀_span, Submodule.baseChange_span, Set.image_singleton,
          TensorProduct.mk_apply]
      have hsh_in :
          shiftTensor C W ((1 : RatFunc C) ⊗ₜ[C] w₀) = (1 : RatFunc C) ⊗ₜ[C] w₀ := by
        simp [shiftTensor_tmul]
      have hback :
          (TauCeti.Comodule.pointsAction W A_pt).symm ((1 : RatFunc C) ⊗ₜ[C] w₀) ∈ L := by
        rw [← hsh_in]
        exact (isRationalDifferenceInvariantLine_iff.mp hL_inv).2 _ h1w₀
      rw [hL_c, Submodule.mem_span_singleton] at hback
      obtain ⟨r, hr⟩ := hback
      have hr_ne : r ≠ 0 := by
        intro hr0
        rw [hr0, zero_smul] at hr
        have h0 : (1 : RatFunc C) ⊗ₜ[C] w₀ = 0 := by
          have := congrArg (TauCeti.Comodule.pointsAction W A_pt) hr
          simpa using this.symm
        have hv0 := congrArg (fun z : RatFunc C ⊗[C] W ↦
          (bW.baseChange (RatFunc C)).equivFun z (Sum.inl ())) h0
        simp only [map_zero, Pi.zero_apply,
          Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
          ← hbW0, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at hv0
        exact one_ne_zero hv0
      have hforw : TauCeti.Comodule.pointsAction W A_pt ((1 : RatFunc C) ⊗ₜ[C] w₀) =
          r⁻¹ • ((1 : RatFunc C) ⊗ₜ[C] w₀) := by
        have h1 := congrArg (TauCeti.Comodule.pointsAction W A_pt) hr
        rw [LinearEquiv.apply_symm_apply, map_smul] at h1
        have h2 := congrArg (r⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at h2
        exact h2
      rw [hL_c, Submodule.map_span, Set.image_singleton]
      change (RatFunc C) ∙ (TauCeti.Comodule.pointsAction W A_pt ((1 : RatFunc C) ⊗ₜ[C] w₀)) = _
      rw [hforw, Submodule.span_singleton_smul_eq (IsUnit.mk0 r⁻¹ (inv_ne_zero hr_ne))]
    have h1w₀_act : TauCeti.Comodule.pointsAction W A_pt ((1 : RatFunc C) ⊗ₜ[C] w₀) ∈
        (RatFunc C) ∙ ((1 : RatFunc C) ⊗ₜ[C] w₀) := by
      have hL_c : L = (RatFunc C) ∙ ((1 : RatFunc C) ⊗ₜ[C] w₀) := by
        rw [hL_eq, hL₀_span, Submodule.baseChange_span, Set.image_singleton,
          TensorProduct.mk_apply]
      rw [← hL_c, ← hA_L]
      exact Submodule.mem_map_of_mem (by rw [hL_c]; exact Submodule.mem_span_singleton_self _)
    rw [Submodule.mem_span_singleton] at h1w₀_act
    obtain ⟨r, hr⟩ := h1w₀_act
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [TauCeti.HopfIdeal.mem_comapOfSurjective, ← TauCeti.HopfIdeal.mem_toIdeal,
      TauCeti.HopfIdeal.ofSpan_toIdeal] at hx
    have hpt_eq : A.1.ofConv x = A_pt.ofConv (q.hom x) := by
      have hq_eq := congrArg (fun p : WithConv (H →ₐ[C] RatFunc C) ↦ p.ofConv x)
        (quotientPointsHom_liftSubgroupPoint I A)
      erw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
        AlgHom.comp_apply] at hq_eq
      erw [hq_eq]
    rw [hpt_eq]
    have hkill : ∀ y ∈ Ideal.span S_gen, A_pt.ofConv y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hco : (bW.baseChange (RatFunc C)).equivFun
            (TauCeti.Comodule.pointsAction W A_pt ((1 : RatFunc C) ⊗ₜ[C] w₀)) i =
            A_pt.ofConv (TauCeti.Comodule.coefficientMatrix (C := H ⧸ I.toIdeal) bW
              i (Sum.inl ())) := by
          change (bW.baseChange (RatFunc C)).equivFun
            ((TauCeti.Comodule.pointsAction W A_pt).toLinearMap ((1 : RatFunc C) ⊗ₜ[C] w₀)) i = _
          rw [TauCeti.Comodule.pointsAction_toLinearMap, TauCeti.Comodule.endOfPoint_tmul,
            one_smul, ← hbW0,
            TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix bW (Sum.inl ()),
            map_sum, map_sum, map_sum]
          simp [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
            Module.Basis.repr_self, Finsupp.single_apply]
        have hr_i := congrArg (fun z ↦ (bW.baseChange (RatFunc C)).equivFun z i) hr
        rw [hco, map_smul, Pi.smul_apply, smul_eq_mul] at hr_i
        have hb0 : (bW.baseChange (RatFunc C)).equivFun ((1 : RatFunc C) ⊗ₜ[C] w₀) i = 0 := by
          rw [← hbW0]
          simp [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
            Module.Basis.repr_self, hi.symm]
        rw [hb0, mul_zero] at hr_i
        exact hr_i.symm
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [smul_eq_mul, ha]
    exact hkill _ hx
  have hI_stab_le : I_stab ≤ I := by
    rw [← hTA]
    exact le_coeffGroupHopfIdeal_of_mem (by simpa using hA_stab)
  have hI_stab_Q_bot : I_stab_Q = ⊥ := by
    have hmap : I_stab_Q = I_stab.map q.hom :=
      (TauCeti.HopfIdeal.map_comapOfSurjective I_stab_Q q.hom hq_surj).symm
    rw [hmap, TauCeti.HopfIdeal.map_eq_bot_iff_le_ker _ _ hq_surj]
    intro x hx
    rw [TauCeti.HopfIdeal.mem_kerOfSurjective]
    have hq_eq : q.hom x = Bialgebra.Quotient.mkBialgHom I.toIdeal x :=
      congrArg (fun f : H →ₐc[C] H.quotient I ↦ f x)
        (_root_.CommHopfAlgCat.hom_mkQuotient H I).symm
    rw [hq_eq, Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact TauCeti.HopfIdeal.mem_toIdeal.mpr (hI_stab_le hx)
  have hcoeff_zero : ∀ i : ι, i ≠ Sum.inl () →
      TauCeti.Comodule.coefficientMatrix (C := H ⧸ I.toIdeal) bW i (Sum.inl ()) = 0 := by
    intro i hi
    have hmem : TauCeti.Comodule.coefficientMatrix (C := H ⧸ I.toIdeal) bW i (Sum.inl ()) ∈
        I_stab_Q := by
      rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.ofSpan_toIdeal]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    rw [hI_stab_Q_bot] at hmem
    exact TauCeti.HopfIdeal.mem_bot.mp hmem
  have hstab_L₀ : ∀ (S : CommAlgCat.{u} C)
      (g : WithConv ((H ⧸ I.toIdeal) →ₐ[C] S)),
      (L₀.baseChange S).map (TauCeti.Comodule.endOfPoint W g.ofConv) = L₀.baseChange S := by
    have hmapsTo : ∀ (S : CommAlgCat.{u} C) (g : WithConv ((H ⧸ I.toIdeal) →ₐ[C] S)),
        Set.MapsTo (TauCeti.Comodule.endOfPoint W g.ofConv)
          (L₀.baseChange S) (L₀.baseChange S) := by
      intro S g z hz
      rw [hL₀_span, Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply,
        SetLike.mem_coe, Submodule.mem_span_singleton] at hz ⊢
      obtain ⟨s, rfl⟩ := hz
      rw [map_smul, TauCeti.Comodule.endOfPoint_tmul, one_smul, ← hbW0,
        TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix bW (Sum.inl ()), map_sum, map_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl ()))]
      have hrest : ∑ x ∈ Finset.univ.erase (Sum.inl ()),
          (TensorProduct.comm C W S) ((LinearMap.lTensor W g.ofConv.toLinearMap)
            (bW x ⊗ₜ[C] TauCeti.Comodule.coefficientMatrix bW x (Sum.inl ()))) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [hcoeff_zero x (Finset.mem_erase.mp hx).1, TensorProduct.tmul_zero,
            map_zero, map_zero]
      rw [hrest, add_zero]
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul, hbW0]
      exact ⟨s * g.ofConv (TauCeti.Comodule.coefficientMatrix (C := H ⧸ I.toIdeal) bW
          (Sum.inl ()) (Sum.inl ())),
        by rw [mul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
    intro S g
    exact TauCeti.Comodule.map_endOfPoint_eq_of_mapsTo W g g⁻¹ (mul_inv_cancel g) _
      (hmapsTo S g) (hmapsTo S g⁻¹)
  have hvw₀ : (1 : RatFunc C) ⊗ₜ[C] w₀ ∈ L := by
    rw [hL_eq, hL₀_span, Submodule.baseChange_span, Set.image_singleton]
    exact Submodule.mem_span_singleton_self _
  rw [hL_span, Submodule.mem_span_singleton] at hvw₀
  obtain ⟨r, hr⟩ := hvw₀
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_smul] at hr
    have hv0 := congrArg (fun z : RatFunc C ⊗[C] W ↦
      (bW.baseChange (RatFunc C)).equivFun z (Sum.inl ())) hr
    simp only [map_zero, Pi.zero_apply,
      Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      ← hbW0, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at hv0
    exact one_ne_zero hv0.symm
  exact quotientIdeal_eq_bot_of_stab_conj I J_G W ℓ L₀ w w₀ B_pt r hr hr_ne
    hℓ_span hL₀_span hℓ_stab hstab_L₀

/-- **Theorem 2.8** (`\label{result_original_3_4}`): Let $G \le \mathrm{GL}_n(C)$ have defining
Hopf ideal $I$ and let $A \in G(K)$ satisfy the rigidity hypothesis and generate $G$ as a
coefficient group ($I_{T_A} = I$). Then for every proper subgroup $H \subsetneq G$ (defining ideal
$J \supsetneq I$) and every $B \in G(K)$, $\sigma(B) A B^{-1} \notin H(K)$. -/
theorem no_proper_gauge_of_rigidity {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hA : IsRigidityHypothesis I A)
    (hTA : coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n A.1) = I)
    (J : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hIJ : I < J)
    (B : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C))) :
    (TauCeti.GeneralLinear.pointsMulEquiv n).symm
      (Matrix.GeneralLinearGroup.map (shiftHom C) (TauCeti.GeneralLinear.pointsMulEquiv n B.1) *
        TauCeti.GeneralLinear.pointsMulEquiv n A.1 *
        (TauCeti.GeneralLinear.pointsMulEquiv n B.1)⁻¹) ∉
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) J (CommAlgCat.of C (RatFunc C)) := by
  intro hD_J
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let q := _root_.CommHopfAlgCat.mkQuotient H I
  have hq_surj : Function.Surjective (q.hom : H →ₐc[C] (H ⧸ I.toIdeal)) :=
    _root_.CommHopfAlgCat.mkQuotient_surjective H I
  let J_G : TauCeti.HopfIdeal C (_root_.CommHopfAlgCat.quotient H I) := J.map q.hom
  have hJ_G_ne : J_G ≠ ⊥ := by
    intro hbot
    have hJ_eq : J_G = J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal) := by
      change J.map q.hom = _
      rw [← _root_.CommHopfAlgCat.hom_mkQuotient H I]
    rw [hJ_eq, TauCeti.HopfIdeal.map_eq_bot_iff_le_ker _ _
        (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal),
      TauCeti.HopfIdeal.kerOfSurjective_mkBialgHom] at hbot
    exact hIJ.not_ge hbot
  have : Algebra.FiniteType C (H ⧸ I.toIdeal) :=
    Algebra.FiniteType.of_surjective q.hom.toAlgHom hq_surj
  have : IsNoetherianRing (H ⧸ I.toIdeal) := Algebra.FiniteType.isNoetherianRing C _
  have hJ_G_fg : J_G.toIdeal.FG := IsNoetherian.noetherian J_G.toIdeal
  obtain ⟨V_reg, d, hV_fin, ℓ, hℓ_dim, _, hℓ_stab⟩ :=
    TauCeti.HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer J_G hJ_G_fg
  have : Module.Finite C V_reg := hV_fin
  let _ : AddCommGroup V_reg := Module.addCommMonoidToAddCommGroup C
  let _ : TauCeti.Comodule C (H ⧸ I.toIdeal) ↥(⋀[C]^d V_reg) :=
    TauCeti.Comodule.exteriorPower C (H ⧸ I.toIdeal) V_reg d
  let D_pt : TauCeti.HopfAlgebra.points (H := H) (CommAlgCat.of C (RatFunc C)) :=
    (TauCeti.GeneralLinear.pointsMulEquiv n).symm
      (Matrix.GeneralLinearGroup.map (shiftHom C) (TauCeti.GeneralLinear.pointsMulEquiv n B.1) *
        TauCeti.GeneralLinear.pointsMulEquiv n A.1 *
        (TauCeti.GeneralLinear.pointsMulEquiv n B.1)⁻¹)
  have hD_I : D_pt ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of C (RatFunc C)) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hD_J x (hIJ.le hx)
  let D_sub : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of C (RatFunc C)) :=
    ⟨D_pt, hD_I⟩
  have hD_eq : TauCeti.GeneralLinear.pointsMulEquiv n D_sub.1 =
      Matrix.GeneralLinearGroup.map (shiftHom C) (TauCeti.GeneralLinear.pointsMulEquiv n B.1) *
        TauCeti.GeneralLinear.pointsMulEquiv n A.1 *
        (TauCeti.GeneralLinear.pointsMulEquiv n B.1)⁻¹ :=
    MulEquiv.apply_symm_apply _ _
  have hD_JG : liftSubgroupPoint I D_sub ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.quotient H I) J_G
        (CommAlgCat.of C (RatFunc C)) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro y hy
    rw [show J_G = J.map q.hom from rfl,
      TauCeti.HopfIdeal.mem_map_iff_of_surjective hq_surj] at hy
    obtain ⟨x, hxJ, rfl⟩ := hy
    have hq_eq := congrArg (fun p : WithConv (H →ₐ[C] RatFunc C) ↦ p.ofConv x)
      (quotientPointsHom_liftSubgroupPoint I D_sub)
    erw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
      AlgHom.comp_apply] at hq_eq
    erw [hq_eq]
    exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hD_J x hxJ
  exact hJ_G_ne (quotientIdeal_eq_bot_of_line_stabilizer I A hA hTA J_G D_sub B hD_eq hD_JG
    ↥(⋀[C]^d V_reg) ℓ hℓ_dim hℓ_stab)

/-- **Theorem 2.8(2)** (`\label{result_original_5_2,criterion}`): Under the rigidity hypothesis and
$T_A = G$, the difference system $\sigma(Y) = A Y$ admits a difference Picard--Vessiot ring over
$(C(x), \sigma)$ with fundamental matrix $Z \in G(R)$ and difference Galois group equal to
$G(C)$. -/
theorem criterion {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hA : IsRigidityHypothesis I A)
    (hTA : coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n A.1) = I) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin n) R),
      σ_R.IsDifferencePicardVessiotRingFor (shiftHom C)
          (TauCeti.GeneralLinear.pointsMulEquiv n A.1 : Matrix (Fin n) (Fin n) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv n).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C R) ∧
        Set.range (fun τ : RingHom.DifferenceGal (shiftHom C) σ_R ↦
            RingHom.differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv n g.1)) := by
  have hsh : shiftHom C = (RatFunc.translationAut (1 : C)).toRingEquiv.toRingHom := by
    rw [shiftHom_def, shiftAut_def]
  rw [hsh]
  exact RingHom.exists_differencePicardVessiotRingFor_of_no_proper_gauge n I A
    (fun J hIJ B ↦ by
      rw [← hsh]
      exact no_proper_gauge_of_rigidity I A hA hTA J hIJ B)

end

end Papers.arxiv_2611_11397

