module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Tian,
"UCP Extension in Dimension Three", arXiv:2609.38539v1,
https://arxiv.org/abs/2609.38539. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2609_38539.UniqueExtensionAndBoundary

import PaperLib.Analysis.CStarAlgebra.Calkin
import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorSpace.ArvesonBoundary
import PaperLib.Analysis.OperatorSpace.BilateralShift

/-!
# Finite-Dimensional Counterexample to Arveson's Hyperrigidity Conjecture

This module constructs an explicit finite-dimensional concrete operator subsystem
$S \subset A = C^*(S)$ on $\ell^2(\mathbb{Z}) \oplus \mathbb{C}$ such that every irreducible
unital $\star$-representation of $A$ is a boundary representation for $S$, while $S$ fails the
unique extension property on the Calkin-quotient representation
$\sigma : A \to \mathcal{B}(\ell^2(\mathbb{Z}))$.

## Main declarations

- `exists_finiteDim_boundary_all_irreps_not_uep`: unconditional existence (in any universe `uA`)
  of a finite-dimensional operator subsystem $S \subset A = C^*(S)$ such that every irreducible
  unital $\star$-representation of $A$ is a boundary representation for $S$, yet some unital
  $\star$-representation $\sigma : A \to \mathcal{B}(H_0)$ fails `HasUniqueExtensionProperty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38539

open CStarAlgebra Filter OperatorSubsystem Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace lp

universe uA

section CounterexampleConstruction

private abbrev CounterIdx0 : Type uA := ULift.{uA} ℤ
private abbrev CounterIdx : Type uA := Option (ULift.{uA} ℤ)
private abbrev CounterH0 : Type uA := lp (fun _ : CounterIdx0.{uA} ↦ ℂ) 2
private abbrev CounterH : Type uA := lp (fun _ : CounterIdx.{uA} ↦ ℂ) 2

private def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →L[ℂ] H :=
  (innerSL ℂ v).smulRight u

private lemma rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v w : H) : rankOneOp u v w = ⟪v, w⟫_ℂ • u := rfl

private lemma rankOneOp_add_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₁ u₂ v : H) : rankOneOp (u₁ + u₂) v = rankOneOp u₁ v + rankOneOp u₂ v := by
  ext w; simp only [rankOneOp_apply, add_apply, smul_add]

private lemma rankOneOp_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (u v : H) : rankOneOp (c • u) v = c • rankOneOp u v := by
  ext w; rw [smul_apply, rankOneOp_apply, rankOneOp_apply, smul_comm]

private lemma norm_rankOneOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : ‖rankOneOp u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun w ↦ ?_
  rw [rankOneOp_apply, norm_smul]
  calc ‖⟪v, w⟫_ℂ‖ * ‖u‖
      ≤ (‖v‖ * ‖w‖) * ‖u‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm v w) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring

private lemma rankOneOp_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    (rankOneOp u v).adjoint = rankOneOp v u := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (rankOneOp v u) (rankOneOp u v)).mpr
    fun x y ↦ ?_).symm
  rw [rankOneOp_apply, rankOneOp_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
    mul_comm]

private lemma rankOneOp_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    star (rankOneOp u v) = rankOneOp v u := by
  rw [ContinuousLinearMap.star_eq_adjoint, rankOneOp_adjoint]

private lemma rankOneOp_comp_rankOneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u₁ v₁ u₂ v₂ : H) :
    (rankOneOp u₁ v₁).comp (rankOneOp u₂ v₂) = ⟪v₁, u₂⟫_ℂ • rankOneOp u₁ v₂ := by
  ext w
  simp only [ContinuousLinearMap.comp_apply, rankOneOp_apply, smul_apply,
    inner_smul_right, smul_smul]
  ring_nf

private lemma clm_comp_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (u v : H) :
    A.comp (rankOneOp u v) = rankOneOp (A u) v := by
  ext w; simp [rankOneOp_apply]

private lemma isCompactOperator_rankOneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    IsCompactOperator ⇑(rankOneOp u v) := by
  have hle : LinearMap.range ((rankOneOp u v : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      Submodule.span ℂ ({u} : Set H) := by
    rintro _ ⟨w, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hfin : ((rankOneOp u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange :=
    (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)
  exact hfin.isCompactOperator

private def eNone : CounterH.{uA} := lp.single 2 none 1
private def eInt (n : ℤ) : CounterH.{uA} := lp.single 2 (some (ULift.up n)) 1
private def e0Int (n : ℤ) : CounterH0.{uA} := lp.single 2 (ULift.up n) 1

private lemma norm_eNone : ‖(eNone : CounterH.{uA})‖ = 1 := by simp [eNone, lp.norm_single]
private lemma norm_eInt (n : ℤ) : ‖(eInt n : CounterH.{uA})‖ = 1 := by simp [eInt, lp.norm_single]
private lemma norm_e0Int (n : ℤ) : ‖(e0Int n : CounterH0.{uA})‖ = 1 := by
  simp [e0Int, lp.norm_single]
private lemma eNone_ne_zero : (eNone : CounterH.{uA}) ≠ 0 := fun h ↦ by
  have := norm_eNone.{uA}; rw [h, norm_zero] at this; norm_num at this
private lemma e0Int_ne_zero (n : ℤ) : (e0Int n : CounterH0.{uA}) ≠ 0 := fun h ↦ by
  have := norm_e0Int.{uA} n; rw [h, norm_zero] at this; norm_num at this
private lemma inner_eNone_self : ⟪(eNone : CounterH.{uA}), eNone⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_eNone]; simp
private lemma inner_eInt_self (n : ℤ) : ⟪(eInt n : CounterH.{uA}), eInt n⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_eInt]; simp
private lemma inner_eNone_eInt (n : ℤ) : ⟪(eNone : CounterH.{uA}), eInt n⟫_ℂ = 0 := by
  rw [eNone, eInt, lp.inner_single_left]; simp [lp.single_apply]
private lemma inner_eInt_eNone (n : ℤ) : ⟪(eInt n : CounterH.{uA}), eNone⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_eNone_eInt, map_zero]
private lemma inner_eInt_eInt {m n : ℤ} (h : m ≠ n) : ⟪(eInt m : CounterH.{uA}), eInt n⟫_ℂ = 0 := by
  rw [eInt, eInt, lp.inner_single_left]; simp [lp.single_apply, h]
private lemma inner_eNone_apply (y : CounterH.{uA}) : ⟪(eNone : CounterH.{uA}), y⟫_ℂ = y none := by
  rw [eNone, lp.inner_single_left]; simp
private lemma inner_eInt_apply (n : ℤ) (y : CounterH.{uA}) :
    ⟪(eInt n : CounterH.{uA}), y⟫_ℂ = y (some (ULift.up n)) := by
  rw [eInt, lp.inner_single_left]; simp

private def counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA} :=
  (ContinuousLinearMap.lpEquivOfEquiv (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA})).conjStarAlgEquiv
    ContinuousLinearMap.bilateralShift

private lemma star_mul_counterU0 :
    star (counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) * counterU0 = 1 := by
  dsimp [counterU0]
  rw [← map_star, ← map_mul, ContinuousLinearMap.star_mul_bilateralShift, map_one]

private lemma counterU0_mul_star :
    (counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) * star counterU0 = 1 := by
  dsimp [counterU0]
  rw [← map_star, ← map_mul, ContinuousLinearMap.bilateralShift_mul_star, map_one]

private lemma counterU0_apply (ξ : CounterH0.{uA}) (n : CounterIdx0.{uA}) :
    counterU0 ξ n = ξ (ULift.up (n.down - 1)) := by
  change (ContinuousLinearMap.lpEquivOfEquiv (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA}))
    (ContinuousLinearMap.bilateralShift
      ((ContinuousLinearMap.lpEquivOfEquiv
        (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA})).symm ξ)) n = _
  rw [ContinuousLinearMap.lpEquivOfEquiv_apply, ContinuousLinearMap.bilateralShift_apply,
    ContinuousLinearMap.lpEquivOfEquiv_symm_apply]
  rfl

private lemma star_counterU0_apply (ξ : CounterH0.{uA}) (n : CounterIdx0.{uA}) :
    (star (counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA})) ξ n = ξ (ULift.up (n.down + 1)) := by
  have hstar : star (counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) =
      (ContinuousLinearMap.lpEquivOfEquiv
        (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA})).conjStarAlgEquiv
        (star ContinuousLinearMap.bilateralShift) := by
    dsimp [counterU0]; rw [map_star]
  rw [hstar]
  change (ContinuousLinearMap.lpEquivOfEquiv (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA}))
    ((star ContinuousLinearMap.bilateralShift)
      ((ContinuousLinearMap.lpEquivOfEquiv
        (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA})).symm ξ)) n = _
  rw [ContinuousLinearMap.lpEquivOfEquiv_apply, ContinuousLinearMap.star_bilateralShift_apply,
    ContinuousLinearMap.lpEquivOfEquiv_symm_apply]
  rfl

private lemma counterU0_e0Int (n : ℤ) :
    (counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) (e0Int n) = e0Int (n + 1) := by
  ext ⟨k⟩; rw [counterU0_apply]; simp only [e0Int, lp.single_apply, Pi.single_apply, ULift.up.injEq]
  split_ifs <;> first | rfl | omega

private lemma star_counterU0_e0Int (n : ℤ) :
    (star (counterU0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA})) (e0Int n) = e0Int (n - 1) := by
  ext ⟨k⟩; rw [star_counterU0_apply]
  simp only [e0Int, lp.single_apply, Pi.single_apply, ULift.up.injEq]
  split_ifs <;> first | rfl | omega

private lemma eq_zero_of_mem_adjoin_counterU0_of_isCompactOperator
    {X : CounterH0.{uA} →L[ℂ] CounterH0.{uA}}
    (hX : X ∈ (StarAlgebra.adjoin ℂ {counterU0}).topologicalClosure)
    (hK : IsCompactOperator ⇑X) : X = 0 := by
  let U := ContinuousLinearMap.lpEquivOfEquiv (Equiv.ulift.symm : ℤ ≃ CounterIdx0.{uA})
  let eConj := U.conjStarAlgEquiv
  let S : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := eConj.symm X
  have hS_mem :
      S ∈ (StarAlgebra.adjoin ℂ {ContinuousLinearMap.bilateralShift}).topologicalClosure := by
    have hmap : StarSubalgebra.map eConj.symm.toStarAlgHom
        (StarAlgebra.adjoin ℂ {counterU0}).topologicalClosure =
        (StarAlgebra.adjoin ℂ {ContinuousLinearMap.bilateralShift}).topologicalClosure := by
      rw [← StarSubalgebra.topologicalClosure_map _ _
        ((StarAlgEquiv.isometry eConj.symm).isClosedEmbedding.isClosedMap)
        (StarAlgEquiv.isometry eConj.symm).continuous, StarAlgHom.map_adjoin, Set.image_singleton]
      have hback : eConj.symm.toStarAlgHom counterU0 = ContinuousLinearMap.bilateralShift :=
        eConj.symm_apply_apply ContinuousLinearMap.bilateralShift
      rw [hback]
    rw [← hmap]
    exact ⟨X, hX, rfl⟩
  have hS0 : S = 0 :=
    ContinuousLinearMap.eq_zero_of_mem_adjoin_bilateralShift_of_isCompactOperator
      hS_mem (hK.conjStarAlgEquiv U.symm)
  exact eConj.symm.injective (hS0.trans (map_zero eConj.symm).symm)

private lemma tsum_option_eq {α : Type*} (f : Option α → ℝ)
    (hsome : Summable (fun a ↦ f (some a))) :
    ∑' o : Option α, f o = f none + ∑' a : α, f (some a) := by
  let e : Option α ≃ α ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit.{0, _} α
  have hnone : Summable (fun _ : PUnit.{1} ↦ f none) := (hasSum_fintype _).summable
  have hsum : ∑' x : α ⊕ PUnit.{1}, f (e.symm x) =
      (∑' a : α, f (some a)) + ∑' _ : PUnit.{1}, f none :=
    Summable.tsum_sum (f := fun x ↦ f (e.symm x)) hsome hnone
  have hp : ∑' _ : PUnit.{1}, f none = f none := by
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [← e.symm.tsum_eq f, hsum, hp, add_comm]

private def counterInclFun (ξ : CounterH0.{uA}) : CounterIdx.{uA} → ℂ
  | none => 0
  | some n => ξ n

private lemma memℓp_counterInclFun (ξ : CounterH0.{uA}) :
    Memℓp (counterInclFun ξ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hs : Summable (fun n : CounterIdx0.{uA} ↦ ‖ξ n‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp ξ)
  have hinv :
      Summable ((fun o : CounterIdx.{uA} ↦ ‖counterInclFun ξ o‖ ^ (2 : ℝ)) ∘ Option.some) := hs
  refine (Function.Injective.summable_iff (Option.some_injective (α := CounterIdx0.{uA}))
    fun o ho ↦ ?_).mp hinv
  cases o with
  | none => simp [counterInclFun]
  | some n => exact absurd ⟨n, rfl⟩ ho

private def counterIncl : CounterH0.{uA} →ₗᵢ[ℂ] CounterH.{uA} where
  toFun ξ := ⟨counterInclFun ξ, memℓp_counterInclFun ξ⟩
  map_add' ξ η := by
    ext o; rw [lp.coeFn_add, Pi.add_apply]; cases o <;> simp [counterInclFun]
  map_smul' c ξ := by
    ext o; rw [lp.coeFn_smul, Pi.smul_apply]; cases o <;> simp [counterInclFun]
  norm_map' ξ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hs : Summable (fun n : CounterIdx0.{uA} ↦
        ‖counterInclFun ξ (some n)‖ ^ (2 : ℝ)) := by
      simpa [counterInclFun] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp ξ)
    have htsum := tsum_option_eq (fun o : CounterIdx.{uA} ↦ ‖counterInclFun ξ o‖ ^ (2 : ℝ)) hs
    change (∑' o : CounterIdx.{uA}, ‖counterInclFun ξ o‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = _
    rw [htsum]
    simp [counterInclFun]

private def counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA} :=
  counterIncl.toContinuousLinearMap

private lemma counterV_apply_none (ξ : CounterH0.{uA}) : counterV ξ none = 0 := rfl
private lemma counterV_apply_some (ξ : CounterH0.{uA}) (n : CounterIdx0.{uA}) :
    counterV ξ (some n) = ξ n := rfl

private lemma counterV_e0Int (n : ℤ) : counterV (e0Int n) = eInt n := by
  ext o
  cases o with
  | none => simp [counterV_apply_none, eInt, lp.single_apply]
  | some k =>
    simp only [counterV_apply_some, eInt, e0Int, lp.single_apply, Pi.single_apply,
      Option.some.injEq]

private def counterProjFun (y : CounterH.{uA}) : CounterIdx0.{uA} → ℂ := fun n ↦ y (some n)

private lemma memℓp_counterProjFun (y : CounterH.{uA}) : Memℓp (counterProjFun y) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hs : Summable (fun o : CounterIdx.{uA} ↦ ‖y o‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp y)
  exact hs.comp_injective (Option.some_injective (α := CounterIdx0.{uA}))

private def counterProj : CounterH.{uA} →L[ℂ] CounterH0.{uA} :=
  let f : CounterH.{uA} →ₗ[ℂ] CounterH0.{uA} :=
    { toFun := fun y ↦ ⟨counterProjFun y, memℓp_counterProjFun y⟩
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
  f.mkContinuous 1 fun y ↦ by
    rw [one_mul]
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hs : Summable (fun n : CounterIdx0.{uA} ↦ ‖y (some n)‖ ^ (2 : ℝ)) := by
      simpa [counterProjFun] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
        (memℓp_counterProjFun y)
    have hle : (∑' n : CounterIdx0.{uA},
        ‖(⟨counterProjFun y, memℓp_counterProjFun y⟩ : CounterH0.{uA}) n‖ ^ (2 : ℝ)) ≤
        ∑' o : CounterIdx.{uA}, ‖y o‖ ^ (2 : ℝ) := by
      rw [tsum_option_eq (fun o : CounterIdx.{uA} ↦ ‖y o‖ ^ (2 : ℝ)) hs]
      simp only [counterProjFun, le_add_iff_nonneg_left]; positivity
    exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle (by norm_num)

private lemma counterProj_apply (y : CounterH.{uA}) (n : CounterIdx0.{uA}) :
    counterProj y n = y (some n) := rfl

private lemma counterProj_eNone : counterProj (eNone : CounterH.{uA}) = 0 := by
  ext n; simp [counterProj_apply, eNone, lp.single_apply]

private lemma counterProj_eInt (n : ℤ) : counterProj (eInt n) = e0Int n := by
  ext k
  simp only [counterProj_apply, eInt, e0Int, lp.single_apply, Pi.single_apply, Option.some.injEq]

private lemma inner_counterV_eNone (ξ : CounterH0.{uA}) :
    ⟪counterV ξ, (eNone : CounterH.{uA})⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_eNone_apply, counterV_apply_none, map_zero]

private lemma counterV_adjoint_eq :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint = counterProj := by
  refine ((ContinuousLinearMap.eq_adjoint_iff counterProj
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA})).mpr fun y ξ ↦ ?_).symm
  obtain ⟨c, hc⟩ : ∃ c : ℂ, y = counterV (counterProj y) + c • (eNone : CounterH.{uA}) := by
    refine ⟨y none, ?_⟩
    ext o
    rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
    cases o with
    | none => simp [counterV_apply_none, eNone, lp.single_apply]
    | some n => simp [counterV_apply_some, counterProj_apply, eNone, lp.single_apply]
  conv_rhs => rw [hc]
  rw [inner_add_left, inner_smul_left,
    (inner_eNone_apply (counterV ξ)).trans (counterV_apply_none ξ), mul_zero, add_zero]
  exact (counterIncl.inner_map_map (counterProj y) ξ).symm

private lemma counterV_adjoint_comp_counterV :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint.comp counterV = 1 := by
  ext ξ n
  rw [ContinuousLinearMap.comp_apply, counterV_adjoint_eq, counterProj_apply, counterV_apply_some]
  rfl

private def counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA} := rankOneOp eNone eNone

private lemma counterP0_apply (y : CounterH.{uA}) :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) y = (y none) • eNone := by
  dsimp [counterP0]; rw [rankOneOp_apply, inner_eNone_apply]

private lemma counterV_comp_counterV_adjoint :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).comp counterV.adjoint = 1 - counterP0 := by
  ext y o
  rw [ContinuousLinearMap.comp_apply, counterV_adjoint_eq, sub_apply,
    one_apply_eq_self, counterP0_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply]
  cases o with
  | none => simp [counterV_apply_none, eNone, lp.single_apply]
  | some n => simp [counterV_apply_some, counterProj_apply, eNone, lp.single_apply]

private lemma counterP0_star : star (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) = counterP0 :=
  rankOneOp_star eNone eNone
private lemma counterP0_mul_self :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) * counterP0 = counterP0 := by
  dsimp [counterP0]
  change (rankOneOp eNone eNone).comp (rankOneOp eNone eNone) = rankOneOp eNone eNone
  rw [rankOneOp_comp_rankOneOp, inner_eNone_self, one_smul]
private lemma counterP0_eNone : (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) eNone = eNone := by
  dsimp [counterP0]; rw [rankOneOp_apply, inner_eNone_self, one_smul]
private lemma counterP0_eInt (n : ℤ) :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) (eInt n) = 0 := by
  dsimp [counterP0]; rw [rankOneOp_apply, inner_eNone_eInt, zero_smul]
private lemma counterP0_comp_counterV :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}).comp counterV = 0 := by
  ext ξ o; rw [ContinuousLinearMap.comp_apply, counterP0_apply, counterV_apply_none, zero_smul]; rfl
private lemma counterV_adjoint_comp_counterP0 :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint.comp counterP0 = 0 := by
  ext y n
  rw [ContinuousLinearMap.comp_apply, counterP0_apply, map_smul, counterV_adjoint_eq,
    counterProj_eNone, smul_zero]; rfl
private lemma norm_counterP0 : ‖(counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA})‖ = 1 := by
  refine le_antisymm ?_ ?_
  · calc ‖(counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA})‖
        ≤ ‖(eNone : CounterH.{uA})‖ * ‖(eNone : CounterH.{uA})‖ := norm_rankOneOp_le eNone eNone
      _ = 1 := by rw [norm_eNone, mul_one]
  · have h := (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}).le_opNorm eNone
    rw [counterP0_eNone, norm_eNone, mul_one] at h; exact h
private lemma essentialNorm_counterP0 :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}).essentialNorm = 0 :=
  ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator
    (isCompactOperator_rankOneOp eNone eNone)

private def counterT : CounterH.{uA} →L[ℂ] CounterH.{uA} :=
  counterV.comp (counterU0.comp counterV.adjoint)
private lemma star_counterT :
    star (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) =
      counterV.comp ((star counterU0).comp counterV.adjoint) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; dsimp [counterT]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.comp_assoc]
private lemma star_mul_counterT :
    star (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) * counterT = 1 - counterP0 := by
  rw [ContinuousLinearMap.mul_def, star_counterT]; dsimp [counterT]
  calc (counterV.comp ((star counterU0).comp counterV.adjoint)).comp
        (counterV.comp (counterU0.comp counterV.adjoint))
      = counterV.comp ((star counterU0).comp
          ((counterV.adjoint.comp counterV).comp (counterU0.comp counterV.adjoint))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = counterV.comp ((star counterU0 * counterU0).comp counterV.adjoint) := by
          rw [counterV_adjoint_comp_counterV, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc (star counterU0),
            ← ContinuousLinearMap.mul_def (star counterU0) counterU0]
    _ = 1 - counterP0 := by
          rw [star_mul_counterU0, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            counterV_comp_counterV_adjoint]
private lemma counterT_mul_star :
    (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) * star counterT = 1 - counterP0 := by
  rw [ContinuousLinearMap.mul_def, star_counterT]; dsimp [counterT]
  calc (counterV.comp (counterU0.comp counterV.adjoint)).comp
        (counterV.comp ((star counterU0).comp counterV.adjoint))
      = counterV.comp (counterU0.comp
          ((counterV.adjoint.comp counterV).comp ((star counterU0).comp counterV.adjoint))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = counterV.comp ((counterU0 * star counterU0).comp counterV.adjoint) := by
          rw [counterV_adjoint_comp_counterV, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc counterU0,
            ← ContinuousLinearMap.mul_def counterU0 (star counterU0)]
    _ = 1 - counterP0 := by
          rw [counterU0_mul_star, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            counterV_comp_counterV_adjoint]
private lemma counterT_eInt (n : ℤ) :
    (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) (eInt n) = eInt (n + 1) := by
  change counterV (counterU0 (counterV.adjoint (eInt n))) = eInt (n + 1)
  rw [counterV_adjoint_eq, counterProj_eInt, counterU0_e0Int, counterV_e0Int]
private lemma star_counterT_eInt (n : ℤ) :
    (star (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA})) (eInt n) = eInt (n - 1) := by
  rw [star_counterT]
  change counterV ((star counterU0) (counterV.adjoint (eInt n))) = eInt (n - 1)
  rw [counterV_adjoint_eq, counterProj_eInt, star_counterU0_e0Int, counterV_e0Int]
private lemma counterV_comp_counterT_comp_counterV :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint.comp (counterT.comp counterV) =
      counterU0 := by
  dsimp [counterT]
  calc counterV.adjoint.comp ((counterV.comp (counterU0.comp counterV.adjoint)).comp counterV)
      = (counterV.adjoint.comp counterV).comp
          (counterU0.comp (counterV.adjoint.comp counterV)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = counterU0 := by
          rw [counterV_adjoint_comp_counterV, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
private lemma counterV_comp_star_counterT_comp_counterV :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint.comp
        ((star counterT).comp counterV) = star counterU0 := by
  rw [star_counterT]
  calc counterV.adjoint.comp
        ((counterV.comp ((star counterU0).comp counterV.adjoint)).comp counterV)
      = (counterV.adjoint.comp counterV).comp
          ((star counterU0).comp (counterV.adjoint.comp counterV)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = star counterU0 := by
          rw [counterV_adjoint_comp_counterV, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

private def counterC : CounterH.{uA} →L[ℂ] CounterH.{uA} :=
  rankOneOp (eInt 0) eNone + rankOneOp eNone (eInt 0)
private lemma counterC_star : star (counterC : CounterH.{uA} →L[ℂ] CounterH.{uA}) = counterC := by
  dsimp [counterC]; rw [star_add, rankOneOp_star, rankOneOp_star, add_comm]

private lemma counterC_mul_counterP0 :
    (counterC : CounterH.{uA} →L[ℂ] CounterH.{uA}) * counterP0 = rankOneOp (eInt 0) eNone := by
  dsimp [counterC, counterP0]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp, rankOneOp_comp_rankOneOp,
    rankOneOp_comp_rankOneOp, inner_eNone_self, inner_eInt_eNone, one_smul, zero_smul, add_zero]

private lemma counterP0_mul_counterC :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) * counterC = rankOneOp eNone (eInt 0) := by
  dsimp [counterC, counterP0]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_add, rankOneOp_comp_rankOneOp,
    rankOneOp_comp_rankOneOp, inner_eNone_eInt, inner_eNone_self, zero_smul, one_smul, zero_add]

private lemma counterC_eq_add :
    (counterC : CounterH.{uA} →L[ℂ] CounterH.{uA}) =
      counterC * counterP0 + counterP0 * counterC := by
  rw [counterC_mul_counterP0, counterP0_mul_counterC]; rfl

private lemma counterC_mul_counterC :
    (counterC : CounterH.{uA} →L[ℂ] CounterH.{uA}) * counterC =
      rankOneOp (eInt 0) (eInt 0) + counterP0 := by
  dsimp [counterC, counterP0]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, rankOneOp_comp_rankOneOp, rankOneOp_comp_rankOneOp,
    rankOneOp_comp_rankOneOp, rankOneOp_comp_rankOneOp, inner_eNone_eInt, inner_eNone_self,
    inner_eInt_self, inner_eInt_eNone]
  simp only [zero_smul, one_smul, zero_add, add_zero]

private lemma counterV_comp_counterC_comp_counterV :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint.comp (counterC.comp counterV) = 0 := by
  rw [show counterC = counterC * counterP0 + counterP0 * counterC from counterC_eq_add]
  simp only [ContinuousLinearMap.mul_def]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, counterP0_comp_counterV, ContinuousLinearMap.comp_zero,
    ← ContinuousLinearMap.comp_assoc counterV.adjoint counterP0,
    counterV_adjoint_comp_counterP0, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, add_zero]

private lemma counterV_comp_counterC_sq_comp_counterV :
    (counterV : CounterH0.{uA} →L[ℂ] CounterH.{uA}).adjoint.comp
        ((counterC * counterC).comp counterV) =
      rankOneOp (e0Int 0) (e0Int 0) := by
  rw [counterC_mul_counterC, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    counterP0_comp_counterV, ContinuousLinearMap.comp_zero, add_zero]
  ext ξ n
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    rankOneOp_apply, rankOneOp_apply]
  have hinner :
      ⟪(eInt 0 : CounterH.{uA}), counterV ξ⟫_ℂ = ⟪(e0Int 0 : CounterH0.{uA}), ξ⟫_ℂ := by
    rw [← counterV_e0Int 0]; exact counterIncl.inner_map_map (e0Int 0) ξ
  rw [hinner, map_smul, counterV_adjoint_eq, counterProj_eInt]

private def counterS0 : OperatorSubsystem (CounterH.{uA} →L[ℂ] CounterH.{uA}) :=
  OperatorSubsystem.spanStar
    (Submodule.span ℂ
      ({1, counterT, counterP0, counterC} : Set (CounterH.{uA} →L[ℂ] CounterH.{uA})))
    (Submodule.subset_span (by simp))

private lemma carrier_counterS0 :
    (counterS0 : OperatorSubsystem (CounterH.{uA} →L[ℂ] CounterH.{uA})).carrier =
      Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    change x ∈ counterS0 at hx
    rw [counterS0, OperatorSubsystem.mem_spanStar_iff] at hx
    rcases hx with ⟨s, hs, t, ht, rfl⟩
    have hs' : s ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
      refine Submodule.span_mono ?_ hs
      intro y hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    have ht' : star t ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
      induction ht using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl | rfl
        · rw [star_one]; exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · rw [counterP0_star]; exact Submodule.subset_span (by simp)
        · rw [counterC_star]; exact Submodule.subset_span (by simp)
      | zero => rw [star_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => rw [star_add]; exact Submodule.add_mem _ ih1 ih2
      | smul c _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih
    exact Submodule.add_mem _ hs' ht'
  · refine Submodule.span_le.mpr fun y hy ↦ ?_
    change y ∈ counterS0
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact counterS0.one_mem'
    · exact OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp))
    · exact counterS0.star_mem'
        (OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp)))
    · exact OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp))
    · exact OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp))

private instance instFiniteDimensionalCounterS0 :
    FiniteDimensional ℂ (counterS0 : OperatorSubsystem (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
  change FiniteDimensional ℂ (counterS0 : OperatorSubsystem _).carrier
  rw [carrier_counterS0]
  exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

private lemma counterP0_mem_counterS0 :
    (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterS0 :=
  OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp))
private lemma counterT_mem_counterS0 :
    (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterS0 :=
  OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp))
private lemma star_counterT_mem_counterS0 :
    star (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterS0 :=
  counterS0.star_mem' counterT_mem_counterS0
private lemma counterC_mem_counterS0 :
    (counterC : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterS0 :=
  OperatorSubsystem.le_carrier_spanStar _ _ (Submodule.subset_span (by simp))

private abbrev counterA : StarSubalgebra ℂ (CounterH.{uA} →L[ℂ] CounterH.{uA}) :=
  counterS0.cstarClosure
private abbrev CounterA : Type uA := counterA.{uA}
private abbrev counterS : OperatorSubsystem CounterA.{uA} := counterS0.toCStarClosure

private instance instNontrivialCounterA : Nontrivial CounterA.{uA} := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 : (1 : CounterH.{uA} →L[ℂ] CounterH.{uA}) = 0 := congrArg Subtype.val h
  have he := congrArg (fun op : CounterH.{uA} →L[ℂ] CounterH.{uA} ↦ op eNone) h1
  simp only [one_apply_eq_self, zero_apply] at he
  exact eNone_ne_zero he

private instance instFiniteDimensionalCounterS : FiniteDimensional ℂ counterS.{uA} := by
  let e : counterS.{uA} ≃ₗ[ℂ] counterS0 :=
    { toFun := fun x ↦ ⟨x.1.1, OperatorSubsystem.mem_toCStarClosure_iff.mp x.2⟩
      invFun := fun x ↦
        ⟨⟨x.1, counterS0.subset_cstarClosure x.2⟩,
          OperatorSubsystem.mem_toCStarClosure_iff.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.symm.finiteDimensional

private def counterA_T : CounterA.{uA} :=
  ⟨counterT, counterS0.subset_cstarClosure counterT_mem_counterS0⟩
private def counterA_P0 : CounterA.{uA} :=
  ⟨counterP0, counterS0.subset_cstarClosure counterP0_mem_counterS0⟩
private def counterA_C : CounterA.{uA} :=
  ⟨counterC, counterS0.subset_cstarClosure counterC_mem_counterS0⟩

private lemma counterA_T_star_mul : star counterA_T.{uA} * counterA_T.{uA} = 1 - counterA_P0 :=
  Subtype.ext star_mul_counterT
private lemma counterA_T_mul_star : counterA_T.{uA} * star counterA_T.{uA} = 1 - counterA_P0 :=
  Subtype.ext counterT_mul_star
private lemma counterA_P0_star : star counterA_P0.{uA} = counterA_P0 :=
  Subtype.ext counterP0_star
private lemma counterA_P0_mul_self : counterA_P0.{uA} * counterA_P0.{uA} = counterA_P0 :=
  Subtype.ext counterP0_mul_self
private lemma counterA_C_star : star counterA_C.{uA} = counterA_C :=
  Subtype.ext counterC_star
private lemma counterA_C_eq_add :
    counterA_C.{uA} = counterA_C * counterA_P0 + counterA_P0 * counterA_C :=
  Subtype.ext counterC_eq_add

private lemma counterA_mem_of_generators (S : StarSubalgebra ℂ CounterA.{uA})
    (hS_closed : IsClosed (S : Set CounterA.{uA}))
    (h1 : (1 : CounterA.{uA}) ∈ S)
    (ht : counterA_T.{uA} ∈ S)
    (hts : star counterA_T.{uA} ∈ S)
    (hp : counterA_P0.{uA} ∈ S)
    (hc : counterA_C.{uA} ∈ S) :
    ∀ a : CounterA.{uA}, a ∈ S := by
  have hS_sub : (counterS.{uA} : Set CounterA.{uA}) ⊆ S := by
    intro x hx
    have hx' : x.1 ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
      rw [← carrier_counterS0]; exact OperatorSubsystem.mem_toCStarClosure_iff.mp hx
    have hsub : ∀ y ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})),
        y ∈ StarSubalgebra.map counterA.subtype S := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, h1, rfl⟩
        · exact ⟨counterA_T, ht, rfl⟩
        · exact ⟨star counterA_T, hts, rfl⟩
        · exact ⟨counterA_P0, hp, rfl⟩
        · exact ⟨counterA_C, hc, rfl⟩
      | zero => exact zero_mem _
      | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
      | smul c _ _ ih => exact StarSubalgebra.smul_mem _ ih c
    obtain ⟨s, hs, hsx⟩ := hsub _ hx'
    rwa [← Subtype.ext hsx]
  have hS_top : S = ⊤ :=
    top_unique (cstarClosure_toCStarClosure counterS0 ▸
      counterS.cstarClosure_minimal hS_sub hS_closed)
  intro a; exact hS_top.symm ▸ StarSubalgebra.mem_top

private lemma isCompactOperator_mem_counterA (K : CounterH.{uA} →L[ℂ] CounterH.{uA})
    (hK : IsCompactOperator K) : K ∈ counterA.{uA} := by
  let L : CounterH.{uA} →L[ℂ] (CounterH.{uA} →L[ℂ] CounterH.{uA}) :=
    let f : CounterH.{uA} →ₗ[ℂ] (CounterH.{uA} →L[ℂ] CounterH.{uA}) :=
      { toFun := fun u ↦ rankOneOp u eNone
        map_add' := fun u₁ u₂ ↦ rankOneOp_add_left u₁ u₂ eNone
        map_smul' := fun c u ↦ rankOneOp_smul_left c u eNone }
    f.mkContinuous ‖(eNone : CounterH.{uA})‖ fun u ↦
      (norm_rankOneOp_le u eNone).trans_eq (mul_comm _ _)
  let E_rank : Submodule ℂ CounterH.{uA} :=
    { carrier := { u : CounterH.{uA} | rankOneOp u eNone ∈ counterA.{uA} }
      add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
        change rankOneOp (u₁ + u₂) eNone ∈ counterA.{uA}
        rw [rankOneOp_add_left]; exact counterA.add_mem h₁ h₂
      zero_mem' := by
        change rankOneOp 0 eNone ∈ counterA.{uA}
        have h0 : rankOneOp (0 : CounterH.{uA}) eNone = 0 := by ext w; simp [rankOneOp_apply]
        rw [h0]; exact counterA.zero_mem
      smul_mem' := fun c {u} hu ↦ by
        change rankOneOp (c • u) eNone ∈ counterA.{uA}
        rw [rankOneOp_smul_left]; exact counterA.smul_mem hu c }
  have hE_closed : IsClosed (E_rank : Set CounterH.{uA}) :=
    (counterS0.isClosed_cstarClosure).preimage L.continuous
  have hP0_memA : (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterA.{uA} :=
    counterS0.subset_cstarClosure counterP0_mem_counterS0
  have hT_memA : (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterA.{uA} :=
    counterS0.subset_cstarClosure counterT_mem_counterS0
  have hTs_memA : star (counterT : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterA.{uA} :=
    counterS0.subset_cstarClosure star_counterT_mem_counterS0
  have hC_memA : (counterC : CounterH.{uA} →L[ℂ] CounterH.{uA}) ∈ counterA.{uA} :=
    counterS0.subset_cstarClosure counterC_mem_counterS0
  have heNone_mem : (eNone : CounterH.{uA}) ∈ E_rank := hP0_memA
  have he0_mem : (eInt 0 : CounterH.{uA}) ∈ E_rank := by
    change rankOneOp (eInt 0) eNone ∈ counterA.{uA}
    rw [← counterC_mul_counterP0]; exact counterA.mul_mem hC_memA hP0_memA
  have hT_pres : ∀ {u : CounterH.{uA}}, u ∈ E_rank → counterT u ∈ E_rank := fun {u} hu ↦ by
    change rankOneOp (counterT u) eNone ∈ counterA.{uA}
    rw [← clm_comp_rankOneOp]; exact counterA.mul_mem hT_memA hu
  have hTs_pres : ∀ {u : CounterH.{uA}}, u ∈ E_rank → (star counterT) u ∈ E_rank :=
    fun {u} hu ↦ by
      change rankOneOp ((star counterT) u) eNone ∈ counterA.{uA}
      rw [← clm_comp_rankOneOp]; exact counterA.mul_mem hTs_memA hu
  have heNat_mem : ∀ n : ℕ, (eInt n : CounterH.{uA}) ∈ E_rank := fun n ↦ by
    induction n with
    | zero => exact he0_mem
    | succ n ih => have hs := hT_pres ih; rwa [counterT_eInt] at hs
  have heNeg_mem : ∀ n : ℕ, (eInt (-n) : CounterH.{uA}) ∈ E_rank := fun n ↦ by
    induction n with
    | zero => simpa using he0_mem
    | succ n ih =>
      have hs := hTs_pres ih; rw [star_counterT_eInt] at hs
      rwa [show ((-n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring] at hs
  have heInt_mem : ∀ n : ℤ, (eInt n : CounterH.{uA}) ∈ E_rank := fun n ↦ by
    cases n with
    | ofNat n => exact heNat_mem n
    | negSucc n =>
      have := heNeg_mem (n + 1); rwa [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
  have hE_orth : E_rankᗮ = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_orthogonal] at hz; ext o
    cases o with
    | none => exact (inner_eNone_apply z).symm.trans (hz eNone heNone_mem)
    | some n => exact (inner_eInt_apply n.down z).symm.trans (hz (eInt n.down) (heInt_mem n.down))
  have : CompleteSpace E_rank := hE_closed.completeSpace_coe
  have hE_top : E_rank = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ by
    have hx : x ∈ E_rankᗮᗮ := fun y hy ↦ by
      rw [hE_orth, Submodule.mem_bot] at hy; rw [hy, inner_zero_left]
    exact (E_rank.orthogonal_orthogonal ▸ hx)
  have hrank_mem : ∀ u v : CounterH.{uA}, rankOneOp u v ∈ counterA.{uA} := fun u v ↦ by
    have hu : u ∈ E_rank := hE_top.symm ▸ Submodule.mem_top
    have hv : v ∈ E_rank := hE_top.symm ▸ Submodule.mem_top
    have hprod : (rankOneOp u eNone) * star (rankOneOp v eNone) = rankOneOp u v := by
      rw [ContinuousLinearMap.mul_def, rankOneOp_star, rankOneOp_comp_rankOneOp,
        inner_eNone_self, one_smul]
    rw [← hprod]; exact counterA.mul_mem hu (counterA.star_mem' hv)
  have hfin_mem : ∀ R : CounterH.{uA} →L[ℂ] CounterH.{uA},
      (R : CounterH.{uA} →ₗ[ℂ] CounterH.{uA}).HasFiniteRange → R ∈ counterA.{uA} := by
    intro R hR
    let W := LinearMap.range (R : CounterH.{uA} →ₗ[ℂ] CounterH.{uA})
    let _ : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR
    let b := stdOrthonormalBasis ℂ W
    have hsum : R = ∑ i, rankOneOp (b i : CounterH.{uA}) (R.adjoint (b i : CounterH.{uA})) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hcoe : (∑ i, ⟪b i, ⟨R x, ⟨x, rfl⟩⟩⟫_ℂ • (b i : CounterH.{uA})) = R x := by
        simpa using congrArg Subtype.val (b.sum_repr' ⟨R x, ⟨x, rfl⟩⟩)
      rw [← hcoe, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [rankOneOp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [hsum]; exact counterA.sum_mem fun i _ ↦ hrank_mem _ _
  have hclos := ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange
    CounterH.{uA}
  have hK_mem_id : K ∈ (ContinuousLinearMap.compactTwoSidedIdeal ℂ CounterH.{uA} :
      Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) :=
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK
  rw [hclos] at hK_mem_id
  have hle : closure { R : CounterH.{uA} →L[ℂ] CounterH.{uA} |
      (R : CounterH.{uA} →ₗ[ℂ] CounterH.{uA}).HasFiniteRange } ≤
      (counterA.{uA} : Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) :=
    closure_minimal (fun R hR ↦ hfin_mem R hR) counterS0.isClosed_cstarClosure
  exact hle hK_mem_id

private lemma norm_ucp_le {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : A →CP (H →L[ℂ] H)) (hΦ1 : Φ 1 = 1) (a : A) :
    ‖Φ a‖ ≤ ‖a‖ := by
  have hsq : ‖Φ.stinespringOp‖ ^ 2 ≤ 1 := by
    rw [Φ.norm_stinespringOp_sq, hΦ1]; exact ContinuousLinearMap.norm_id_le
  have hop : ‖Φ.toContinuousLinearMap‖ ≤ 1 := by
    rw [← Φ.norm_stinespringOp_sq_eq_opNorm]; exact hsq
  exact (Φ.toContinuousLinearMap.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg a) hop)

private lemma isBoundaryRepresentation_counterS_of_p0_ne_zero
    {K : Type uA} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : CounterA.{uA} →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : π.toNonUnitalStarAlgHom.IsIrreducible)
    (hp0_ne : π counterA_P0 ≠ 0) :
    IsBoundaryRepresentation counterS.{uA} π := by
  have : Nontrivial CounterH.{uA} := ⟨⟨eNone, 0, eNone_ne_zero⟩⟩
  have hp0_proj : IsStarProjection (π counterA_P0) := by
    refine ⟨?_, ?_⟩
    · rw [isIdempotentElem_iff, ← map_mul]; exact congrArg π counterA_P0_mul_self
    · rw [isSelfAdjoint_iff, ← map_star]; exact congrArg π counterA_P0_star
  obtain ⟨w, hw⟩ : ∃ w : K, π counterA_P0 w ≠ 0 := by
    by_contra hall; push Not at hall; exact hp0_ne (ContinuousLinearMap.ext hall)
  let c0 : ℂ := ((‖π counterA_P0 w‖⁻¹ : ℝ) : ℂ)
  let v₀ : K := c0 • π counterA_P0 w
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp [v₀, c0]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv₀_fix : π counterA_P0 v₀ = v₀ := by
    dsimp [v₀]
    rw [map_smul]; congr 1
    change (π counterA_P0 * π counterA_P0) w = π counterA_P0 w
    rw [hp0_proj.isIdempotentElem.eq]
  have hrank_mem : ∀ u : CounterH.{uA},
      rankOneOp u eNone ∈ counterA.{uA} := fun u ↦
    isCompactOperator_mem_counterA _ (isCompactOperator_rankOneOp u eNone)
  let W0 : CounterH.{uA} →ₗᵢ[ℂ] K :=
    { toFun := fun u ↦ π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀
      map_add' := fun u₁ u₂ ↦ by
        have heq : (⟨rankOneOp (u₁ + u₂) eNone, hrank_mem (u₁ + u₂)⟩ : CounterA.{uA}) =
            ⟨rankOneOp u₁ eNone, hrank_mem u₁⟩ + ⟨rankOneOp u₂ eNone, hrank_mem u₂⟩ :=
          Subtype.ext (rankOneOp_add_left u₁ u₂ eNone)
        rw [heq, map_add, add_apply]
      map_smul' := fun c u ↦ by
        have heq : (⟨rankOneOp (c • u) eNone, hrank_mem (c • u)⟩ : CounterA.{uA}) =
            c • ⟨rankOneOp u eNone, hrank_mem u⟩ :=
          Subtype.ext (rankOneOp_smul_left c u eNone)
        change (π ⟨rankOneOp (c • u) eNone, hrank_mem (c • u)⟩) v₀ =
          (RingHom.id ℂ) c • (π ⟨rankOneOp u eNone, hrank_mem u⟩) v₀
        rw [heq, map_smul π c _, smul_apply, RingHom.id_apply]
      norm_map' := fun u ↦ by
        have hsq : ‖π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀‖ ^ 2 = ‖u‖ ^ 2 := by
          have hprod' :
              (star (⟨rankOneOp u eNone, hrank_mem u⟩ : CounterA.{uA}) *
                ⟨rankOneOp u eNone, hrank_mem u⟩) = ⟪u, u⟫_ℂ • counterA_P0 := by
            apply Subtype.ext
            change (star (rankOneOp u eNone)).comp (rankOneOp u eNone) = ⟪u, u⟫_ℂ • counterP0
            rw [rankOneOp_star, rankOneOp_comp_rankOneOp]; rfl
          have hnorm_c : ((‖π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀‖ ^ 2 : ℝ) : ℂ) =
              ((‖u‖ ^ 2 : ℝ) : ℂ) := by
            calc ((‖π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀‖ ^ 2 : ℝ) : ℂ)
                = ⟪π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀,
                    π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀⟫_ℂ := by
                  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
              _ = ⟪v₀, (π ⟨rankOneOp u eNone, hrank_mem u⟩).adjoint
                    (π ⟨rankOneOp u eNone, hrank_mem u⟩ v₀)⟫_ℂ :=
                  (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
              _ = ⟪v₀, (star (π ⟨rankOneOp u eNone, hrank_mem u⟩) *
                    π ⟨rankOneOp u eNone, hrank_mem u⟩) v₀⟫_ℂ := by
                  rw [← ContinuousLinearMap.star_eq_adjoint]; rfl
              _ = ⟪v₀, π (star ⟨rankOneOp u eNone, hrank_mem u⟩ *
                    ⟨rankOneOp u eNone, hrank_mem u⟩) v₀⟫_ℂ := by
                  rw [← map_star, ← map_mul]
              _ = ⟪v₀, (⟪u, u⟫_ℂ • π counterA_P0) v₀⟫_ℂ := by rw [hprod', map_smul π]
              _ = ⟪u, u⟫_ℂ * ⟪v₀, π counterA_P0 v₀⟫_ℂ := by rw [smul_apply, inner_smul_right]
              _ = ⟪u, u⟫_ℂ * 1 := by
                  rw [hv₀_fix, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v₀, hv₀_norm]; simp
              _ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
                  rw [mul_one, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
          exact_mod_cast hnorm_c
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hW0_intertwine : ∀ (a : CounterA.{uA}) (u : CounterH.{uA}),
      π a (W0 u) = W0 (a.1 u) := fun a u ↦ by
    change (π a * π ⟨rankOneOp u eNone, hrank_mem u⟩) v₀ =
      π ⟨rankOneOp (a.1 u) eNone, hrank_mem (a.1 u)⟩ v₀
    rw [← map_mul]
    exact congrArg (fun x : CounterA.{uA} ↦ π x v₀)
      (Subtype.ext (clm_comp_rankOneOp a.1 u eNone))
  have hW0_range_closed : IsClosed (LinearMap.range W0.toLinearMap : Set K) :=
    W0.isometry.isClosedEmbedding.isClosed_range
  have hW0_inv : π.toNonUnitalStarAlgHom.IsInvariantSubspace (LinearMap.range W0.toLinearMap) :=
    by rintro a _ ⟨u, rfl⟩; exact ⟨a.1 u, (hW0_intertwine a u).symm⟩
  have hW0_ne_bot : LinearMap.range W0.toLinearMap ≠ ⊥ := by
    intro hbot
    have hv0_mem : v₀ ∈ LinearMap.range W0.toLinearMap := ⟨eNone, by
      change π counterA_P0 v₀ = v₀; exact hv₀_fix⟩
    rw [hbot, Submodule.mem_bot] at hv0_mem
    rw [hv0_mem, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  have hW0_surj : Function.Surjective W0 := by
    rcases hπ.2 _ hW0_range_closed hW0_inv with hbot | htop
    · exact absurd hbot hW0_ne_bot
    · intro k
      have hk : k ∈ LinearMap.range W0.toLinearMap := htop.symm ▸ Submodule.mem_top
      exact hk
  let W : CounterH.{uA} ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective W0 hW0_surj
  let eConj : (CounterH.{uA} →L[ℂ] CounterH.{uA}) ≃⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun T ↦ W.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp W.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      invFun := fun T ↦ W.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp W.toContinuousLinearEquiv.toContinuousLinearMap)
      left_inv := fun T ↦ by ext x; simp
      right_inv := fun T ↦ by ext k; simp
      map_mul' := fun _ _ ↦ by ext k; simp
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp
      map_star' := fun T ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
        calc ⟪W (T.adjoint (W.symm x)), y⟫_ℂ
            = ⟪T.adjoint (W.symm x), W.symm y⟫_ℂ :=
                LinearIsometryEquiv.inner_map_eq_flip W (T.adjoint (W.symm x)) y
          _ = ⟪W.symm x, T (W.symm y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T _ _
          _ = ⟪x, W (T (W.symm y))⟫_ℂ := by
                rw [← inner_conj_symm,
                  ← LinearIsometryEquiv.inner_map_eq_flip W (T (W.symm y)) x,
                  inner_conj_symm] }
  have hπ_eq : π = eConj.toStarAlgHom.comp counterA.subtype := by
    refine StarAlgHom.ext fun a ↦ ?_
    ext k; obtain ⟨u, rfl⟩ := W.surjective k
    change π a (W0 u) = W (a.1 (W.symm (W u)))
    rw [LinearIsometryEquiv.symm_apply_apply]; exact hW0_intertwine a u
  have hP0_lt : (counterP0 : CounterH.{uA} →L[ℂ] CounterH.{uA}).essentialNorm < ‖counterP0‖ := by
    rw [essentialNorm_counterP0, norm_counterP0]; exact zero_lt_one
  have hbdry := OperatorSubsystem.isBoundaryRepresentation_of_essentialNorm_lt_opNorm
    counterS0 isCompactOperator_mem_counterA counterP0_mem_counterS0 hP0_lt
  have huep_sub : HasUniqueExtensionProperty counterS.{uA}
      (counterA.subtype.toAlgHom.toLinearMap.comp counterS.subtype) := by
    refine ⟨⟨CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
        counterA.subtype.toNonUnitalStarAlgHom, ⟨map_one counterA.subtype, fun _ ↦ rfl⟩,
        fun Ψ hΨ ↦ ?_⟩, fun Ψ hΨ ↦ ?_⟩
    · exact (cp_ext fun a ↦ hbdry.unique_ucp Ψ hΨ.1 (fun x ↦ hΨ.2 x) a)
    · exact ⟨counterA.subtype, LinearMap.ext fun a ↦
        hbdry.unique_ucp Ψ hΨ.1 (fun x ↦ hΨ.2 x) a⟩
  refine ⟨hπ, ?_⟩
  have hrest : π.toAlgHom.toLinearMap.comp counterS.subtype =
      (starAlgEquivToLinearMap eConj).comp
        (counterA.subtype.toAlgHom.toLinearMap.comp counterS.subtype) := by
    refine LinearMap.ext fun x ↦ ?_
    exact DFunLike.congr_fun hπ_eq x.1
  rw [hrest]
  exact (hasUniqueExtensionProperty_conj_equiv counterS.{uA} _ eConj).mp huep_sub

private lemma counterS_case2_r0_eq_zero
    {K : Type uA} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Ψ : CounterA.{uA} →CP (K →L[ℂ] K)) (hΨ1 : Ψ 1 = 1)
    {ζ : ℂ} (hζ_norm : star ζ * ζ = 1)
    (hp0_md : counterA_P0.{uA} ∈ Ψ.cstarMultiplicativeDomain hΨ1)
    (ht0_md : counterA_T.{uA} ∈ Ψ.cstarMultiplicativeDomain hΨ1)
    (ht0s_md : star counterA_T.{uA} ∈ Ψ.cstarMultiplicativeDomain hΨ1)
    (hΨp0 : Ψ counterA_P0.{uA} = 0)
    (hΨt0 : Ψ counterA_T.{uA} = ζ • 1)
    (hΨt0s : Ψ (star counterA_T.{uA}) = star ζ • 1)
    (r0 : CounterA.{uA})
    (hr0 : r0.1 = rankOneOp (eInt 0 : CounterH.{uA}) (eInt 0)) :
    Ψ r0 = 0 := by
  have hle_N : ∀ N : ℕ, ‖Ψ r0‖ ≤ ((2 * N + 1 : ℝ))⁻¹ ^ ((1 : ℝ) / 2) := fun N ↦ by
    let D := Ψ.cstarMultiplicativeDomain hΨ1
    let p0D : D := ⟨counterA_P0, hp0_md⟩
    let tD : D := ⟨counterA_T, ht0_md⟩
    let tsD : D := ⟨star counterA_T, ht0s_md⟩
    let polyD : D := (((2 * N + 1 : ℕ) : ℂ)⁻¹) • ((1 - p0D) +
      ∑ k ∈ Finset.Icc 1 N, ((star ζ ^ k) • (tD ^ k) + (ζ ^ k) • (tsD ^ k)))
    let polyA : CounterA.{uA} := polyD.1
    have hpoly_md : polyA ∈ D := polyD.2
    have hΨpoly : Ψ polyA = 1 := by
      let hom := Ψ.cstarMultiplicativeDomainStarAlgHom hΨ1
      change hom polyD = 1
      have hterm : ∀ k ∈ Finset.Icc 1 N,
          (star ζ ^ k) • (ζ • (1 : K →L[ℂ] K)) ^ k +
            (ζ ^ k) • (star ζ • (1 : K →L[ℂ] K)) ^ k = (2 : ℂ) • (1 : K →L[ℂ] K) := fun k _ ↦ by
        rw [smul_pow, smul_pow, one_pow, smul_smul, smul_smul, ← mul_pow, ← mul_pow,
          hζ_norm, mul_comm ζ (star ζ), hζ_norm, one_pow, one_smul, ← two_smul ℂ (1 : K →L[ℂ] K)]
      have hsum_hom : ∑ k ∈ Finset.Icc 1 N,
          ((star ζ ^ k) • (ζ • (1 : K →L[ℂ] K)) ^ k +
            (ζ ^ k) • (star ζ • (1 : K →L[ℂ] K)) ^ k) =
          ((2 * N : ℕ) : ℂ) • (1 : K →L[ℂ] K) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1; push_cast; ring
      have hhom_eq : hom polyD = (((2 * N + 1 : ℕ) : ℂ)⁻¹) • ((1 - 0) +
          ∑ k ∈ Finset.Icc 1 N, ((star ζ ^ k) • (ζ • (1 : K →L[ℂ] K)) ^ k +
            (ζ ^ k) • (star ζ • (1 : K →L[ℂ] K)) ^ k)) := by
        simp only [polyD, map_smul, map_add, map_sub, map_one, map_sum, map_pow]
        rw [show hom p0D = 0 from hΨp0, show hom tD = ζ • 1 from hΨt0,
          show hom tsD = star ζ • 1 from hΨt0s]
      have hne0 : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc hom polyD
          = (((2 * N + 1 : ℕ) : ℂ)⁻¹) •
              ((1 : K →L[ℂ] K) + ((2 * N : ℕ) : ℂ) • (1 : K →L[ℂ] K)) := by
              rw [hhom_eq, sub_zero, hsum_hom]
        _ = (((2 * N + 1 : ℕ) : ℂ)⁻¹) • ((1 : ℂ) • (1 : K →L[ℂ] K) +
              ((2 * N : ℕ) : ℂ) • (1 : K →L[ℂ] K)) := by rw [one_smul]
        _ = (((2 * N + 1 : ℕ) : ℂ)⁻¹ * (1 + ((2 * N : ℕ) : ℂ))) • (1 : K →L[ℂ] K) := by
              rw [← add_smul, smul_smul]
        _ = 1 := by
              rw [show (1 : ℂ) + ((2 * N : ℕ) : ℂ) = ((2 * N + 1 : ℕ) : ℂ) by push_cast; ring,
                inv_mul_cancel₀ hne0, one_smul]
    have hΨ_mul : Ψ r0 = Ψ (polyA * r0) := by
      rw [Ψ.map_mul_of_mem_cstarMultiplicativeDomain_left hΨ1 hpoly_md r0, hΨpoly, one_mul]
    have hnorm_poly : ‖polyA.1 (eInt 0)‖ ≤ ((2 * N + 1 : ℝ))⁻¹ ^ ((1 : ℝ) / 2) := by
      have hpowT : ∀ k : ℕ, (counterT ^ k) (eInt 0 : CounterH.{uA}) = eInt k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ih, counterT_eInt]; push_cast; rfl
      have hpowTs : ∀ k : ℕ,
          ((star counterT) ^ k) (eInt 0 : CounterH.{uA}) = eInt (-k) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ih, star_counterT_eInt]; congr 1; push_cast; ring
      have hvec : polyA.1 (eInt 0) = (((2 * N + 1 : ℕ) : ℂ)⁻¹) • (eInt 0 + ∑ k ∈ Finset.Icc 1 N,
          ((star ζ ^ k) • eInt k + (ζ ^ k) • eInt (-k))) := by
        have hpoly_val : polyA.1 = (((2 * N + 1 : ℕ) : ℂ)⁻¹) • ((1 - counterP0) +
            ∑ k ∈ Finset.Icc 1 N,
              ((star ζ ^ k) • (counterT ^ k) + (ζ ^ k) • ((star counterT) ^ k))) := by
          change (counterA.subtype.comp D.subtype) polyD = _
          simp only [polyD, map_smul, map_add, map_sub, map_one, map_sum, map_pow]; rfl
        rw [hpoly_val]
        simp only [smul_apply, add_apply, sub_apply, one_apply_eq_self, counterP0_eInt, sub_zero,
          sum_apply]
        congr 1; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpowT k, hpowTs k]
      let vSum : CounterH.{uA} := eInt 0 + ∑ k ∈ Finset.Icc 1 N,
        ((star ζ ^ k) • eInt k + (ζ ^ k) • eInt (-k))
      have hvSum_sq : ‖vSum‖ ^ 2 = (2 * N + 1 : ℝ) := by
        have hinner_v : ⟪vSum, vSum⟫_ℂ = ((2 * N + 1 : ℕ) : ℂ) := by
          have hterm_inner : ∀ k ∈ Finset.Icc 1 N, ⟪(eInt 0 : CounterH.{uA}),
              (star ζ ^ k) • eInt k + (ζ ^ k) • eInt (-k)⟫_ℂ = 0 := fun k hk ↦ by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [inner_add_right, inner_smul_right, inner_smul_right, inner_eInt_eInt (by omega),
              inner_eInt_eInt (by omega), mul_zero, mul_zero, add_zero]
          have hcross1 : ∀ k ∈ Finset.Icc 1 N, ⟪(star ζ ^ k) • eInt k + (ζ ^ k) • eInt (-k),
              (eInt 0 : CounterH.{uA})⟫_ℂ = 0 := fun k hk ↦ by
            rw [← inner_conj_symm, hterm_inner k hk, map_zero]
          have hpair : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
              ⟪(star ζ ^ k₁) • eInt k₁ + (ζ ^ k₁) • eInt (-k₁),
                (star ζ ^ k₂) • eInt k₂ + (ζ ^ k₂) • eInt (-k₂)⟫_ℂ =
              if k₁ = k₂ then 2 else 0 := fun k₁ hk₁ k₂ hk₂ ↦ by
            have hk1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
            have hk2 : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
            split_ifs with hkk
            · subst hkk
              simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
                inner_eInt_self, inner_eInt_eInt (show (k₁ : ℤ) ≠ -k₁ by omega),
                inner_eInt_eInt (show (-k₁ : ℤ) ≠ k₁ by omega)]
              have h1 : star (star ζ ^ k₁) * star ζ ^ k₁ = 1 := by
                rw [star_pow, star_star, ← mul_pow, mul_comm, hζ_norm, one_pow]
              have h2 : star (ζ ^ k₁) * ζ ^ k₁ = 1 := by
                rw [star_pow, ← mul_pow, hζ_norm, one_pow]
              simp only [starRingEnd_apply]
              rw [mul_one, mul_one, mul_zero, mul_zero, add_zero, zero_add,
                mul_comm (star ζ ^ k₁), h1, mul_comm (ζ ^ k₁), h2]
              norm_num
            · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
                inner_eInt_eInt (show (k₁ : ℤ) ≠ k₂ by omega),
                inner_eInt_eInt (show (k₁ : ℤ) ≠ -k₂ by omega),
                inner_eInt_eInt (show (-k₁ : ℤ) ≠ k₂ by omega),
                inner_eInt_eInt (show (-k₁ : ℤ) ≠ -k₂ by omega)]; simp
          dsimp [vSum]
          rw [inner_add_left, inner_add_right, inner_add_right, inner_eInt_self]
          simp_rw [sum_inner, inner_sum]
          rw [Finset.sum_eq_zero fun k hk ↦ by
              simpa only [starRingEnd_apply] using hterm_inner k hk,
            Finset.sum_eq_zero fun k hk ↦ by simpa only [starRingEnd_apply] using hcross1 k hk,
            add_zero, zero_add]
          have hsum2 : ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N,
              ⟪(starRingEnd ℂ) ζ ^ k₁ • eInt k₁ + ζ ^ k₁ • eInt (-k₁),
                (starRingEnd ℂ) ζ ^ k₂ • eInt k₂ + ζ ^ k₂ • eInt (-k₂)⟫_ℂ = ((2 * N : ℕ) : ℂ) := by
            calc ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N,
                  ⟪(starRingEnd ℂ) ζ ^ k₁ • eInt k₁ + ζ ^ k₁ • eInt (-k₁),
                    (starRingEnd ℂ) ζ ^ k₂ • eInt k₂ + ζ ^ k₂ • eInt (-k₂)⟫_ℂ
                = ∑ k₁ ∈ Finset.Icc 1 N, (2 : ℂ) := Finset.sum_congr rfl fun k₁ hk₁ ↦ by
                    rw [Finset.sum_congr rfl fun k₂ hk₂ ↦ by
                          simpa only [starRingEnd_apply] using hpair k₁ hk₁ k₂ hk₂,
                      Finset.sum_ite_eq]
                    simp [hk₁]
              _ = ((2 * N : ℕ) : ℂ) := by
                  rw [Finset.sum_const, Nat.card_Icc]; simp [nsmul_eq_mul]; ring
          rw [hsum2]; push_cast; ring
        refine Complex.ofReal_injective ?_
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) vSum] at hinner_v
        push_cast at hinner_v ⊢
        exact hinner_v
      rw [hvec, norm_smul, norm_inv, Complex.norm_natCast,
        show ‖vSum‖ = Real.sqrt (2 * (N : ℝ) + 1) from
          by rw [← Real.sqrt_sq (norm_nonneg vSum), hvSum_sq]]
      have hpos : (0 : ℝ) < (2 * (N : ℝ) + 1) := by positivity
      push_cast
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hpos.le,
        ← Real.rpow_neg_one (2 * (N : ℝ) + 1), ← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
      norm_num
    have hnorm_prod : ‖(polyA * r0).1‖ ≤ ((2 * N + 1 : ℝ))⁻¹ ^ ((1 : ℝ) / 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have happ : (polyA * r0).1 y = ⟪(eInt 0 : CounterH.{uA}), y⟫_ℂ • polyA.1 (eInt 0) := by
        change (polyA.1.comp r0.1) y = _; rw [hr0, clm_comp_rankOneOp, rankOneOp_apply]
      rw [happ, norm_smul]
      calc ‖⟪(eInt 0 : CounterH.{uA}), y⟫_ℂ‖ * ‖polyA.1 (eInt 0)‖
          ≤ (‖(eInt 0 : CounterH.{uA})‖ * ‖y‖) * ((2 * N + 1 : ℝ)⁻¹ ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (norm_inner_le_norm _ _) hnorm_poly (norm_nonneg _) (by positivity)
        _ = ((2 * N + 1 : ℝ)⁻¹ ^ ((1 : ℝ) / 2)) * ‖y‖ := by rw [norm_eInt, one_mul, mul_comm]
    calc ‖Ψ r0‖ = ‖Ψ (polyA * r0)‖ := by rw [hΨ_mul]
      _ ≤ ‖polyA * r0‖ := norm_ucp_le Ψ hΨ1 (polyA * r0)
      _ = ‖(polyA * r0).1‖ := rfl
      _ ≤ ((2 * N + 1 : ℝ))⁻¹ ^ ((1 : ℝ) / 2) := hnorm_prod
  have hnorm0 : ‖Ψ r0‖ = 0 := by
    have ht : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.atTop_add
        ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        tendsto_const_nhds)
    have ht_rpow : Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℝ))⁻¹ ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp ht
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht_rpow hle_N) (norm_nonneg _)
  exact norm_eq_zero.mp hnorm0

private lemma isBoundaryRepresentation_counterS_of_p0_eq_zero
    {K : Type uA} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : CounterA.{uA} →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : π.toNonUnitalStarAlgHom.IsIrreducible)
    (hp0_zero : π counterA_P0 = 0) :
    IsBoundaryRepresentation counterS.{uA} π := by
  have hπC : π counterA_C = 0 := by
    rw [counterA_C_eq_add, map_add, map_mul, map_mul, hp0_zero, mul_zero, zero_mul, add_zero]
  have hπT_unit_l : star (π counterA_T) * π counterA_T = 1 := by
    rw [← map_star, ← map_mul, counterA_T_star_mul, map_sub, map_one, hp0_zero, sub_zero]
  have hπT_unit_r : π counterA_T * star (π counterA_T) = 1 := by
    rw [← map_star, ← map_mul, counterA_T_mul_star, map_sub, map_one, hp0_zero, sub_zero]
  have hcomm_T : ∀ a : CounterA.{uA}, Commute (π a) (π counterA_T) := by
    let Z : StarSubalgebra ℂ CounterA.{uA} :=
      { carrier := { a : CounterA.{uA} | Commute (π a) (π counterA_T) }
        mul_mem' := fun ha hb ↦ by
          change Commute (π (_ * _)) (π counterA_T); rw [map_mul]; exact ha.mul_left hb
        one_mem' := by change Commute (π 1) (π counterA_T); rw [map_one]; exact Commute.one_left _
        add_mem' := fun ha hb ↦ by
          change Commute (π (_ + _)) (π counterA_T); rw [map_add]; exact ha.add_left hb
        zero_mem' := by
          change Commute (π 0) (π counterA_T); rw [map_zero]; exact Commute.zero_left _
        algebraMap_mem' := fun c ↦ by
          change Commute (π (algebraMap ℂ _ c)) (π counterA_T)
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
          exact Algebra.commute_algebraMap_left c _
        star_mem' := fun {a} ha ↦ by
          change Commute (π (star a)) (π counterA_T)
          rw [map_star, commute_iff_eq]
          have hs : star (π counterA_T) * star (π a) = star (π a) * star (π counterA_T) := by
            simpa [star_mul] using congrArg star ha.eq
          calc star (π a) * π counterA_T
              = π counterA_T * (star (π counterA_T) * star (π a)) * π counterA_T := by
                  rw [← mul_assoc, hπT_unit_r, one_mul]
            _ = π counterA_T * (star (π a) * star (π counterA_T)) * π counterA_T := by rw [hs]
            _ = π counterA_T * star (π a) := by
                rw [mul_assoc, mul_assoc, hπT_unit_l, mul_one] }
    have hπ_cont : Continuous π :=
      (LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
        exact NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom (a - b)).continuous
    have hZ_closed : IsClosed (Z : Set CounterA.{uA}) :=
      isClosed_eq (hπ_cont.mul continuous_const) (continuous_const.mul hπ_cont)
    exact counterA_mem_of_generators Z hZ_closed Z.one_mem (Commute.refl _)
      (by change Commute (π (star counterA_T)) (π counterA_T)
          rw [map_star, commute_iff_eq, hπT_unit_l, hπT_unit_r])
      (by change Commute (π counterA_P0) (π counterA_T); rw [hp0_zero]; exact Commute.zero_left _)
      (by change Commute (π counterA_C) (π counterA_T); rw [hπC]; exact Commute.zero_left _)
  have hπ_irr_iff := (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp hπ
  have hπ_t0_bot : π counterA_T ∈ (⊥ : VonNeumannAlgebra K).toStarSubalgebra := by
    rw [← hπ_irr_iff.2]
    change π counterA_T ∈ π.toNonUnitalStarAlgHom.commutant
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a; exact (hcomm_T a).eq.symm
  rw [VonNeumannAlgebra.toStarSubalgebra_bot, StarSubalgebra.mem_bot] at hπ_t0_bot
  obtain ⟨ζ, hζ⟩ := hπ_t0_bot
  have hπ_t0 : π counterA_T = ζ • (1 : K →L[ℂ] K) := by rw [← hζ, Algebra.algebraMap_eq_smul_one]
  have : Nontrivial K :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      hπ).1
  have hζ_norm : star ζ * ζ = 1 := by
    have h1 := hπT_unit_l; rw [hπ_t0, star_smul, smul_mul_smul_comm, mul_one] at h1
    exact smul_left_injective ℂ (one_ne_zero : (1 : K →L[ℂ] K) ≠ 0) (by simpa using h1)
  have hΨ_unique : ∀ (Ψ : CounterA.{uA} →CP (K →L[ℂ] K)), Ψ 1 = 1 →
      (∀ x : counterS.{uA}, Ψ x.1 = π x.1) → ∀ a : CounterA.{uA}, Ψ a = π a := by
    intro Ψ hΨ1 hΨ_eq
    have hΨp0 : Ψ counterA_P0 = 0 := by
      rw [hΨ_eq ⟨counterA_P0, OperatorSubsystem.mem_toCStarClosure_iff.mpr counterP0_mem_counterS0⟩]
      exact hp0_zero
    have hΨc0 : Ψ counterA_C = 0 := by
      rw [hΨ_eq ⟨counterA_C, OperatorSubsystem.mem_toCStarClosure_iff.mpr counterC_mem_counterS0⟩]
      exact hπC
    have hΨt0 : Ψ counterA_T = ζ • 1 := by
      rw [hΨ_eq ⟨counterA_T, OperatorSubsystem.mem_toCStarClosure_iff.mpr counterT_mem_counterS0⟩]
      exact hπ_t0
    have hΨt0s : Ψ (star counterA_T) = star ζ • 1 := by
      rw [hΨ_eq ⟨star counterA_T,
        OperatorSubsystem.mem_toCStarClosure_iff.mpr star_counterT_mem_counterS0⟩,
        map_star, hπ_t0, star_smul, star_one]
    have hp0_md : counterA_P0 ∈ Ψ.cstarMultiplicativeDomain hΨ1 := by
      rw [Ψ.mem_cstarMultiplicativeDomain_iff hΨ1]
      rw [counterA_P0_star, counterA_P0_mul_self, hΨp0, mul_zero]; exact ⟨rfl, rfl⟩
    have ht0_md : counterA_T ∈ Ψ.cstarMultiplicativeDomain hΨ1 := by
      rw [Ψ.mem_cstarMultiplicativeDomain_iff hΨ1]
      rw [counterA_T_star_mul, counterA_T_mul_star, map_sub, hΨ1, hΨp0, sub_zero, hΨt0]
      simp only [star_smul, star_one, smul_mul_smul_comm, mul_one, hζ_norm,
        show ζ * star ζ = 1 from (mul_comm _ _).trans hζ_norm, one_smul, and_self]
    have ht0s_md : star counterA_T ∈ Ψ.cstarMultiplicativeDomain hΨ1 :=
      (Ψ.cstarMultiplicativeDomain hΨ1).star_mem' ht0_md
    have hr0_memA : rankOneOp (eInt 0 : CounterH.{uA}) (eInt 0) ∈ counterA.{uA} :=
      isCompactOperator_mem_counterA _ (isCompactOperator_rankOneOp _ _)
    let r0 : CounterA.{uA} := ⟨rankOneOp (eInt 0) (eInt 0), hr0_memA⟩
    have hΨr0 : Ψ r0 = 0 :=
      counterS_case2_r0_eq_zero Ψ hΨ1 hζ_norm hp0_md ht0_md ht0s_md hΨp0 hΨt0 hΨt0s r0 rfl
    have hc0_md : counterA_C ∈ Ψ.cstarMultiplicativeDomain hΨ1 := by
      rw [Ψ.mem_cstarMultiplicativeDomain_iff hΨ1]
      have hc2 : counterA_C * counterA_C = r0 + counterA_P0 := Subtype.ext counterC_mul_counterC
      rw [counterA_C_star, hc2, map_add, hΨr0, hΨp0, hΨc0, add_zero, mul_zero]; exact ⟨rfl, rfl⟩
    have hS_sub : (counterS.{uA} : Set CounterA.{uA}) ⊆ Ψ.cstarMultiplicativeDomain hΨ1 := by
      intro x hx
      have hx' : x.1 ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
          Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
        rw [← carrier_counterS0]; exact OperatorSubsystem.mem_toCStarClosure_iff.mp hx
      have hmd_sub : ∀ y ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
          Set (CounterH.{uA} →L[ℂ] CounterH.{uA})),
          y ∈ StarSubalgebra.map counterA.subtype (Ψ.cstarMultiplicativeDomain hΨ1) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, (Ψ.cstarMultiplicativeDomain hΨ1).one_mem, rfl⟩
          · exact ⟨counterA_T, ht0_md, rfl⟩
          · exact ⟨star counterA_T, ht0s_md, rfl⟩
          · exact ⟨counterA_P0, hp0_md, rfl⟩
          · exact ⟨counterA_C, hc0_md, rfl⟩
        | zero => exact zero_mem _
        | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
        | smul c _ _ ih => exact StarSubalgebra.smul_mem _ ih c
      obtain ⟨m, hm, hmx⟩ := hmd_sub _ hx'
      rwa [← Subtype.ext hmx]
    exact Ψ.eq_on_cstarClosure_of_subset_cstarMultiplicativeDomain hΨ1 hS_sub
      (cstarClosure_toCStarClosure counterS0) (fun x ↦ hΨ_eq x)
  refine ⟨hπ, ⟨CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      π.toNonUnitalStarAlgHom, ⟨map_one π, fun _ ↦ rfl⟩,
      fun Ψ hΨ ↦ cp_ext (hΨ_unique Ψ hΨ.1 (fun x ↦ hΨ.2 x))⟩,
    fun Ψ hΨ ↦ ⟨π, LinearMap.ext (hΨ_unique Ψ hΨ.1 (fun x ↦ hΨ.2 x))⟩⟩

private lemma isBoundaryRepresentation_counterS_of_isIrreducible
    {K : Type uA} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : CounterA.{uA} →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : π.toNonUnitalStarAlgHom.IsIrreducible) :
    IsBoundaryRepresentation counterS.{uA} π := by
  by_cases hp0_ne : π counterA_P0 ≠ 0
  · exact isBoundaryRepresentation_counterS_of_p0_ne_zero π hπ hp0_ne
  · exact isBoundaryRepresentation_counterS_of_p0_eq_zero π hπ (not_not.mp hp0_ne)

private def counterB0 : StarSubalgebra ℂ (CounterH0.{uA} →L[ℂ] CounterH0.{uA}) :=
  (StarAlgebra.adjoin ℂ {counterU0}).topologicalClosure

private instance instIsClosedCounterB0 :
    IsClosed (counterB0.{uA} : Set (CounterH0.{uA} →L[ℂ] CounterH0.{uA})) :=
  StarSubalgebra.isClosed_topologicalClosure _

private def counterEmbed :
    (CounterH0.{uA} →L[ℂ] CounterH0.{uA}) →⋆ₙₐ[ℂ] (CounterH.{uA} →L[ℂ] CounterH.{uA}) where
  toFun X := counterV.comp (X.comp counterV.adjoint)
  map_zero' := by ext y o; simp
  map_add' _ _ := by ext y o; simp
  map_smul' _ _ := by ext y o; simp
  map_mul' X Y := by
    change counterV.comp ((X.comp Y).comp counterV.adjoint) =
      (counterV.comp (X.comp counterV.adjoint)).comp (counterV.comp (Y.comp counterV.adjoint))
    calc counterV.comp ((X.comp Y).comp counterV.adjoint)
        = counterV.comp (X.comp (Y.comp counterV.adjoint)) := by
            rw [ContinuousLinearMap.comp_assoc X Y]
      _ = counterV.comp (X.comp ((counterV.adjoint.comp counterV).comp
            (Y.comp counterV.adjoint))) := by
            rw [counterV_adjoint_comp_counterV, ContinuousLinearMap.one_def,
              ContinuousLinearMap.id_comp]
      _ = (counterV.comp (X.comp counterV.adjoint)).comp
            (counterV.comp (Y.comp counterV.adjoint)) := by
            simp only [ContinuousLinearMap.comp_assoc]
  map_star' X := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

private lemma calkin_counterP0 : ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} counterP0 = 0 :=
  (ContinuousLinearMap.calkinStarAlgHom_apply _).trans
    ((ContinuousLinearMap.calkinMk_eq_zero_iff).mpr (isCompactOperator_rankOneOp eNone eNone))

private lemma calkin_counterC : ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} counterC = 0 :=
  (ContinuousLinearMap.calkinStarAlgHom_apply _).trans
    ((ContinuousLinearMap.calkinMk_eq_zero_iff).mpr
      ((isCompactOperator_rankOneOp (eInt 0) eNone).add
        (isCompactOperator_rankOneOp eNone (eInt 0))))

private def counterQB0 :
    counterB0.{uA} →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ CounterH.{uA} where
  toFun X := ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} (counterEmbed X.1)
  map_one' := by
    have he1 : counterEmbed (1 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) = 1 - counterP0 :=
      counterV_comp_counterV_adjoint
    change ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} (counterEmbed 1) = 1
    rw [he1, map_sub, map_one, calkin_counterP0, sub_zero]
  map_mul' X Y := by
    change ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} (counterEmbed (X.1 * Y.1)) = _
    rw [show counterEmbed (X.1 * Y.1) = counterEmbed X.1 * counterEmbed Y.1 from
      counterEmbed.map_mul' X.1 Y.1, map_mul]
  map_zero' := by
    change ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} (counterEmbed 0) = 0
    rw [show counterEmbed (0 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) = 0 from
      counterEmbed.map_zero', map_zero]
  map_add' X Y := by
    change ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} (counterEmbed (X.1 + Y.1)) = _
    rw [show counterEmbed (X.1 + Y.1) = counterEmbed X.1 + counterEmbed Y.1 from
      counterEmbed.map_add' X.1 Y.1, map_add]
  commutes' c := by
    change ContinuousLinearMap.calkinStarAlgHom CounterH.{uA}
      (counterEmbed (algebraMap ℂ _ c)) = algebraMap ℂ _ c
    rw [Algebra.algebraMap_eq_smul_one,
      show counterEmbed (c • (1 : CounterH0.{uA} →L[ℂ] CounterH0.{uA})) = c • counterEmbed 1 from
        counterEmbed.map_smul' c 1,
      map_smul, Algebra.algebraMap_eq_smul_one,
      show counterEmbed (1 : CounterH0.{uA} →L[ℂ] CounterH0.{uA}) = 1 - counterP0 from
        counterV_comp_counterV_adjoint,
      map_sub, map_one, calkin_counterP0, sub_zero]
  map_star' X := by
    change ContinuousLinearMap.calkinStarAlgHom CounterH.{uA} (counterEmbed (star X.1)) = _
    rw [show counterEmbed (star X.1) = star (counterEmbed X.1) from
      counterEmbed.map_star' X.1, map_star]

private lemma counterQB0_injective : Function.Injective (counterQB0.{uA}) := by
  rw [injective_iff_map_eq_zero]; intro X hX0
  have hKc : IsCompactOperator ⇑(counterEmbed X.1) := by
    rw [← ContinuousLinearMap.calkinMk_eq_zero_iff]
    simpa [counterQB0, ContinuousLinearMap.calkinStarAlgHom_apply] using hX0
  have hX_comp : X.1 = counterV.adjoint.comp ((counterEmbed X.1).comp counterV) := by
    change X.1 = counterV.adjoint.comp ((counterV.comp (X.1.comp counterV.adjoint)).comp counterV)
    calc X.1 = (counterV.adjoint.comp counterV).comp
          (X.1.comp (counterV.adjoint.comp counterV)) := by
            rw [counterV_adjoint_comp_counterV, ContinuousLinearMap.one_def,
              ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
      _ = counterV.adjoint.comp ((counterV.comp (X.1.comp counterV.adjoint)).comp counterV) := by
            simp only [ContinuousLinearMap.comp_assoc]
  exact Subtype.ext (eq_zero_of_mem_adjoin_counterU0_of_isCompactOperator X.2
    (hX_comp ▸ (hKc.comp_clm counterV).clm_comp counterV.adjoint))

private def counterQ :
    CounterA.{uA} →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ CounterH.{uA} :=
  (ContinuousLinearMap.calkinStarAlgHom CounterH.{uA}).comp counterA.subtype

private def counterU0_memB0 : counterB0.{uA} :=
  ⟨counterU0, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ rfl)⟩

private lemma counterQ_mem_range_counterQB0 (a : CounterA.{uA}) :
    counterQ.{uA} a ∈ counterQB0.{uA}.range := by
  have hqB₀_iso : Isometry counterQB0.{uA} :=
    NonUnitalStarAlgHom.isometry counterQB0.toNonUnitalStarAlgHom counterQB0_injective
  have hqB₀_closed : IsClosed
      (counterQB0.{uA}.range : Set (ContinuousLinearMap.CalkinAlgebra ℂ CounterH.{uA})) := by
    have : CompleteSpace counterB0.{uA} := instIsClosedCounterB0.completeSpace_coe
    exact hqB₀_iso.isClosedEmbedding.isClosed_range
  have hqA_cont : Continuous counterQ.{uA} :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
      exact NonUnitalStarAlgHom.norm_apply_le counterQ.{uA}.toNonUnitalStarAlgHom
        (x - y)).continuous
  let R : StarSubalgebra ℂ CounterA.{uA} :=
    { carrier := { x : CounterA.{uA} | counterQ.{uA} x ∈ counterQB0.{uA}.range }
      mul_mem' := fun {x y} hx hy ↦ by
        obtain ⟨bx, hbx⟩ := hx; obtain ⟨by_, hby⟩ := hy
        exact ⟨bx * by_, (map_mul counterQB0 bx by_).trans
          (hbx ▸ hby ▸ (map_mul counterQ x y).symm)⟩
      one_mem' := ⟨1, (map_one counterQB0).trans (map_one counterQ).symm⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨bx, hbx⟩ := hx; obtain ⟨by_, hby⟩ := hy
        exact ⟨bx + by_, (map_add counterQB0 bx by_).trans
          (hbx ▸ hby ▸ (map_add counterQ x y).symm)⟩
      zero_mem' := ⟨0, (map_zero counterQB0).trans (map_zero counterQ).symm⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ counterB0.{uA} c,
        (counterQB0.commutes c).trans (counterQ.commutes c).symm⟩
      star_mem' := fun {x} hx ↦ by
        obtain ⟨b, hb⟩ := hx
        exact ⟨star b, (map_star counterQB0 b).trans ((congrArg star hb).trans
          (map_star counterQ x).symm)⟩ }
  have hR_closed : IsClosed (R : Set CounterA.{uA}) := hqB₀_closed.preimage hqA_cont
  exact counterA_mem_of_generators R hR_closed R.one_mem ⟨counterU0_memB0, rfl⟩
    ⟨star counterU0_memB0,
      (map_star counterQB0 counterU0_memB0).trans (map_star counterQ counterA_T).symm⟩
    ⟨0, (map_zero counterQB0).trans calkin_counterP0.symm⟩
    ⟨0, (map_zero counterQB0).trans calkin_counterC.symm⟩ a

private noncomputable def counterEB0 : counterB0.{uA} ≃⋆ₐ[ℂ] counterQB0.{uA}.range :=
  StarAlgEquiv.ofBijective (counterQB0.codRestrict counterQB0.range fun x ↦ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ counterQB0_injective (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

private noncomputable def counterSigma :
    CounterA.{uA} →⋆ₐ[ℂ] (CounterH0.{uA} →L[ℂ] CounterH0.{uA}) :=
  counterB0.subtype.comp (counterEB0.symm.toStarAlgHom.comp
    (counterQ.{uA}.codRestrict counterQB0.range counterQ_mem_range_counterQB0))

private lemma counterSigma_eq (a : CounterA.{uA}) (b : counterB0.{uA})
    (h : counterQB0 b = counterQ a) : counterSigma a = b.1 := by
  have hes : counterEB0.symm ((counterQ.{uA}.codRestrict counterQB0.range
      counterQ_mem_range_counterQB0) a) = b := by
    rw [← show counterEB0 b = (counterQ.{uA}.codRestrict counterQB0.range
        counterQ_mem_range_counterQB0) a from Subtype.ext h, counterEB0.symm_apply_apply]
  change counterB0.subtype (counterEB0.symm ((counterQ.{uA}.codRestrict counterQB0.range
    counterQ_mem_range_counterQB0) a)) = b.1
  rw [hes]; rfl

private noncomputable def counterPhi :
    CounterA.{uA} →CP (CounterH0.{uA} →L[ℂ] CounterH0.{uA}) :=
  CStarAlgebra.compressionCP counterA.subtype.toNonUnitalStarAlgHom counterV

private lemma not_uep_counterS :
    ∃ (H₀ : Type uA) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (σ : CounterA.{uA} →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)),
      ¬ HasUniqueExtensionProperty counterS.{uA}
        (σ.toAlgHom.toLinearMap.comp counterS.subtype) := by
  have hΦ1 : counterPhi.{uA} 1 = 1 := by
    change counterV.adjoint.comp ((1 : CounterH.{uA} →L[ℂ] CounterH.{uA}).comp counterV) = 1
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, counterV_adjoint_comp_counterV]
  have hσc : counterSigma.{uA} counterA_C = 0 :=
    counterSigma_eq counterA_C 0 ((map_zero counterQB0).trans calkin_counterC.symm)
  have hΦσ : ∀ x : counterS.{uA}, counterPhi.{uA} x.1 = counterSigma.{uA} x.1 := by
    let E_eq : Submodule ℂ CounterA.{uA} :=
      { carrier := { a : CounterA.{uA} | counterPhi.{uA} a = counterSigma.{uA} a }
        add_mem' := fun {a b} ha hb ↦ by
          change counterPhi (a + b) = counterSigma (a + b); rw [map_add, map_add, ha, hb]
        zero_mem' := by change counterPhi 0 = counterSigma 0; rw [map_zero, map_zero]
        smul_mem' := fun c {a} ha ↦ by
          change counterPhi (c • a) = counterSigma (c • a); rw [map_smul, map_smul, ha] }
    intro x
    have hx' : x.1.1 ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})) := by
      rw [← carrier_counterS0]; exact OperatorSubsystem.mem_toCStarClosure_iff.mp x.2
    have hE_sub : ∀ y ∈ Submodule.span ℂ ({1, counterT, star counterT, counterP0, counterC} :
        Set (CounterH.{uA} →L[ℂ] CounterH.{uA})),
        y ∈ Submodule.map counterA.subtype.toLinearMap E_eq := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by change counterPhi 1 = counterSigma 1; rw [hΦ1, map_one], rfl⟩
        · refine ⟨counterA_T, ?_, rfl⟩
          have hσt : counterSigma counterA_T = counterU0 :=
            counterSigma_eq counterA_T counterU0_memB0 rfl
          change counterV.adjoint.comp (counterT.comp counterV) = counterSigma counterA_T
          rw [counterV_comp_counterT_comp_counterV, hσt]
        · refine ⟨star counterA_T, ?_, rfl⟩
          have hσts : counterSigma (star counterA_T) = star counterU0 :=
            counterSigma_eq (star counterA_T) (star counterU0_memB0)
              ((map_star counterQB0 counterU0_memB0).trans (map_star counterQ counterA_T).symm)
          change counterV.adjoint.comp ((star counterT).comp counterV) =
            counterSigma (star counterA_T)
          rw [counterV_comp_star_counterT_comp_counterV, hσts]
        · refine ⟨counterA_P0, ?_, rfl⟩
          have hσp : counterSigma counterA_P0 = 0 :=
            counterSigma_eq counterA_P0 0 ((map_zero counterQB0).trans calkin_counterP0.symm)
          change counterV.adjoint.comp (counterP0.comp counterV) = counterSigma counterA_P0
          rw [← ContinuousLinearMap.comp_assoc, counterV_adjoint_comp_counterP0,
            ContinuousLinearMap.zero_comp, hσp]
        · refine ⟨counterA_C, ?_, rfl⟩
          change counterV.adjoint.comp (counterC.comp counterV) = counterSigma counterA_C
          rw [counterV_comp_counterC_comp_counterV, hσc]
      | zero => exact zero_mem _
      | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
      | smul c _ _ ih => exact Submodule.smul_mem _ c ih
    obtain ⟨e, he, hex⟩ := hE_sub _ hx'
    rwa [← Subtype.ext hex]
  refine ⟨CounterH0.{uA}, inferInstance, inferInstance, inferInstance, counterSigma.{uA},
    fun huep ↦ ?_⟩
  let σCP : CounterA.{uA} →CP (CounterH0.{uA} →L[ℂ] CounterH0.{uA}) :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap counterSigma.{uA}.toNonUnitalStarAlgHom
  have hΦ_mem : counterPhi.{uA} ∈ ucpExtensionSet counterS.{uA}
      (counterSigma.{uA}.toAlgHom.toLinearMap.comp counterS.subtype) := ⟨hΦ1, hΦσ⟩
  have hσ_mem : σCP ∈ ucpExtensionSet counterS.{uA}
      (counterSigma.{uA}.toAlgHom.toLinearMap.comp counterS.subtype) :=
    ⟨map_one counterSigma.{uA}, fun _ ↦ rfl⟩
  have heq_val := congrArg (fun Ψ : CounterA.{uA} →CP (CounterH0.{uA} →L[ℂ] CounterH0.{uA}) ↦
    Ψ (counterA_C * counterA_C)) (huep.1.unique hΦ_mem hσ_mem)
  have hΦc2 : counterPhi.{uA} (counterA_C * counterA_C) = rankOneOp (e0Int 0) (e0Int 0) :=
    counterV_comp_counterC_sq_comp_counterV
  have hσc2 : σCP (counterA_C * counterA_C) = 0 := by
    change counterSigma (counterA_C * counterA_C) = 0; rw [map_mul, hσc, mul_zero]
  rw [hΦc2, hσc2] at heq_val
  have he0 := congrArg (fun op : CounterH0.{uA} →L[ℂ] CounterH0.{uA} ↦ op (e0Int 0)) heq_val
  rw [rankOneOp_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_e0Int, zero_apply] at he0
  simp only [one_pow, map_one, one_smul] at he0
  exact e0Int_ne_zero 0 he0

end CounterexampleConstruction

/-- **Existence of a finite-dimensional counterexample to Arveson's hyperrigidity conjecture**:
constructed unconditionally under standard Lean axioms in any universe `uA` on
`lp (fun _ : Option (ULift.{uA} ℤ) ↦ ℂ) 2`. There exist a nontrivial unital C⋆-algebra `A`,
a finite-dimensional operator subsystem `S : OperatorSubsystem A` generating `A`, such that every
irreducible unital $\star$-representation of `A` is a boundary representation for `S`, yet some
unital $\star$-representation $\sigma$ of `A` fails `HasUniqueExtensionProperty` on `S`. -/
theorem exists_finiteDim_boundary_all_irreps_not_uep :
    ∃ (A : Type uA) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : Nontrivial A) (S : OperatorSubsystem A) (_ : FiniteDimensional ℂ S),
      S.cstarClosure = ⊤ ∧
      (∀ {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
        π.toNonUnitalStarAlgHom.IsIrreducible → IsBoundaryRepresentation S π) ∧
      ∃ (H₀ : Type uA) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
        (_ : CompleteSpace H₀) (σ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)),
        ¬ HasUniqueExtensionProperty S (σ.toAlgHom.toLinearMap.comp S.subtype) :=
  ⟨CounterA.{uA}, inferInstance, inferInstance, inferInstance, instNontrivialCounterA,
    counterS.{uA}, instFiniteDimensionalCounterS, cstarClosure_toCStarClosure counterS0,
    fun {_} _ _ _ π hπ ↦ isBoundaryRepresentation_counterS_of_isIrreducible π hπ,
    not_uep_counterS⟩

end Papers.arxiv_2609_38539

end
