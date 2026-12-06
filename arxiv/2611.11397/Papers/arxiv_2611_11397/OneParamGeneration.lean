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

public import Papers.arxiv_2611_11397.Realization

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
import TauCeti.Algebra.AlgebraicGroup.Connected.Generated
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

/-!
# One-Parameter Generation, Interpolation Curve, and Dilation

This module formalizes Lemma 3.2, the interpolation curve construction of Sections 3.2–3.3, and
Lemma 3.3 of Ruyong Feng's *Inverse problem in difference Galois theory*:
- **Lemma 3.2** (`exists_finite_oneParam_generation`): finite generation of any nontrivial
  connected linear algebraic group $H$ over $C$ by $\mathbb{G}_a$ and $\mathbb{G}_m$ subgroups;
- **Section 3.2–3.3** (`o2Subalgebra`, `evalInftyO2`, `lagrangePoly`, `interpRat`,
  `interpSingPoly`): the $O(x^{-2})$-regular subalgebra at infinity and Lagrange interpolants;
- **Lemma 3.3** (`notMem_span_rat_of_root_pow_sub_two`, `exists_dilation_notMem_span_rat`):
  arithmetic dilation of finite singularity sets.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv

private lemma inftyValuation_add_eq_of_lt {C : Type*} [Field C] {a b : RatFunc C}
    (ha : @RatFunc.inftyValuation C _ (Classical.decEq _) a = 1)
    (hb : @RatFunc.inftyValuation C _ (Classical.decEq _) b < 1) :
    @RatFunc.inftyValuation C _ (Classical.decEq _) (a + b) = 1 := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  exact (Valuation.map_add_eq_of_lt_left (RatFunc.inftyValuation C)
    (hb.trans_eq ha.symm)).trans ha

private lemma isOrderMinusTwo_add {C : Type*} [Field C] {f g : RatFunc C}
    (hf : IsOrderMinusTwo f) (hg : IsOrderMinusTwo g) : IsOrderMinusTwo (f + g) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [isOrderMinusTwo_iff] at hf hg ⊢
  exact ((RatFunc.inftyValuation C).map_add f g).trans (max_le hf hg)

private lemma isOrderMinusTwo_neg {C : Type*} [Field C] {f : RatFunc C}
    (hf : IsOrderMinusTwo f) : IsOrderMinusTwo (-f) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [isOrderMinusTwo_iff] at hf ⊢
  simpa using hf

private lemma isOrderMinusTwo_sub {C : Type*} [Field C] {f g : RatFunc C}
    (hf : IsOrderMinusTwo f) (hg : IsOrderMinusTwo g) : IsOrderMinusTwo (f - g) := by
  rw [sub_eq_add_neg]
  exact isOrderMinusTwo_add hf (isOrderMinusTwo_neg hg)

private lemma isOrderMinusTwo_mul_of_mem_inftySubring {C : Type*} [Field C] {a b : RatFunc C}
    (ha : a ∈ inftySubring C) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a * b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [mem_inftySubring] at ha
  rw [isOrderMinusTwo_iff] at hb ⊢
  rw [map_mul]
  calc RatFunc.inftyValuation C a * RatFunc.inftyValuation C b
      ≤ 1 * WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := mul_le_mul' ha hb
    _ = WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := one_mul _

section Lemma32

private lemma connectedSpace_primeSpectrum_of_isDomain (R : Type*) [CommRing R] [IsDomain R] :
    ConnectedSpace (PrimeSpectrum R) :=
  inferInstance

/-- Target coordinate Hopf algebra for a one-parameter subgroup (`true` for $\mathbb{G}_a$,
`false` for $\mathbb{G}_m$). -/
@[expose] noncomputable def oneParamTarget (C : Type u) [Field C] :
    Bool → _root_.CommHopfAlgCat.{u} C
  | true => _root_.CommHopfAlgCat.of C (SymmetricAlgebra C C)
  | false => _root_.CommHopfAlgCat.of C (LaurentPolynomial C)

private lemma exists_ga_or_gm_surj_of_jordan {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} (I0 : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hconn : ConnectedSpace (PrimeSpectrum (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸
      I0.toIdeal)))
    (J : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I0.toIdeal))
    (hJ_kill_ga : ∀ φ : (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I0.toIdeal) →ₐc[C]
        SymmetricAlgebra C C,
      Function.Surjective φ → J.toIdeal ≤ RingHom.ker φ.toAlgHom.toRingHom)
    (hJ_kill_gm : ∀ φ : (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I0.toIdeal) →ₐc[C]
        LaurentPolynomial C,
      Function.Surjective φ → J.toIdeal ≤ RingHom.ker φ.toAlgHom.toRingHom) :
    J = ⊥ := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let H := H_GL ⧸ I0.toIdeal
  let FT_H := TauCeti.FiniteTypeCommHopfAlgCat.of C H
  let _ : IsReduced H := TauCeti.HopfAlgebra.isReduced_of_charZero C H
  rw [← TauCeti.HopfIdeal.vanishingIdeal_top (k := C) (H := H)]
  rw [le_antisymm_iff]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.HopfIdeal.le_vanishingIdeal_iff]
    intro g _
    let gs := TauCeti.HopfAlgebra.Point.semisimplePart C H C g
    let gu := TauCeti.HopfAlgebra.Point.unipotentPart C H C g
    have hgu_eq : g = gs * gu :=
      (TauCeti.HopfAlgebra.Point.semisimplePart_mul_unipotentPart C H C g).symm
    rw [hgu_eq]
    have hgu_mem : gu ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of C H) J (CommAlgCat.of C C) := by
      by_cases hgu1 : gu = 1
      · rw [hgu1]
        exact (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (_root_.CommHopfAlgCat.of C H) J (CommAlgCat.of C C)).one_mem
      · let u_GL := (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I0 (CommAlgCat.of C C)) gu
        have hu_mem : u_GL ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            H_GL I0 (CommAlgCat.of C C) := by
          rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
          intro x hx
          have hq := TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
            H_GL I0 (CommAlgCat.of C C) gu x
          change u_GL.ofConv x = _ at hq
          rw [hq]
          have hx0 : Ideal.Quotient.mk I0.toIdeal x = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
          change gu.ofConv (Ideal.Quotient.mk I0.toIdeal x) = 0
          rw [hx0, map_zero]
        let u_sub : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I0 (CommAlgCat.of C C) :=
          ⟨u_GL, hu_mem⟩
        have hgu_lift : liftSubgroupPoint I0 u_sub = gu := by
          apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I0 (CommAlgCat.of C C)
          exact quotientPointsHom_liftSubgroupPoint I0 u_sub
        have hgu_unip : TauCeti.HopfAlgebra.IsUnipotentPoint (liftSubgroupPoint I0 u_sub) := by
          rw [hgu_lift, TauCeti.HopfAlgebra.isUnipotentPoint_def]
          intro M
          exact TauCeti.HopfAlgebra.Point.isUnipotent_pointsAction_unipotentPart C H C g M
        have hu_ne : u_sub ≠ 1 := by
          intro h1
          apply hgu1
          rw [← hgu_lift, h1]
          apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I0 (CommAlgCat.of C C)
          rw [quotientPointsHom_liftSubgroupPoint]
          simp
        obtain ⟨φ, hφ_surj, hφ_map⟩ :=
          exists_ga_bialgHom_of_isUnipotentPoint I0 u_sub hgu_unip hu_ne
        rw [← hgu_lift, ← hφ_map, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
        intro x hx
        rw [BialgHom.mapDomain_apply_apply]
        have hx_ker := hJ_kill_ga φ hφ_surj (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
        rw [RingHom.mem_ker] at hx_ker
        change _ = (0 : C)
        rw [show (φ x : SymmetricAlgebra C C) = 0 from hx_ker, map_zero]
    have hgs_mem : gs ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of C H) J (CommAlgCat.of C C) := by
      have hgs_ss : TauCeti.HopfAlgebra.IsSemisimplePoint gs := by
        rw [TauCeti.HopfAlgebra.isSemisimplePoint_def]
        intro M
        exact TauCeti.HopfAlgebra.Point.isSemisimple_pointsAction_semisimplePart C H C g M
      have hsmooth : TauCeti.smoothCommHopfAlgProperty C FT_H.obj :=
        TauCeti.smoothCommHopfAlgProperty_of_charZero C FT_H.obj
      obtain ⟨I_T, hI_T_torus, hgs_T⟩ :=
        AlgebraicGroup.exists_torus_quotientPointsSubgroup_mem_of_isSemisimplePoint
          FT_H hsmooth hconn gs hgs_ss
      have hI_T_split : TauCeti.splitTorusCommHopfAlgProperty C
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient FT_H I_T) :=
        TauCeti.torusCommHopfAlgProperty.split C _ hI_T_torus
      rw [TauCeti.splitTorusCommHopfAlgProperty_iff] at hI_T_split
      obtain ⟨m, ⟨e⟩⟩ := hI_T_split
      let q_T : H →ₐc[C] (H ⧸ I_T.toIdeal) := Bialgebra.Quotient.mkBialgHom I_T.toIdeal
      let e_inv : (H ⧸ I_T.toIdeal) →ₐc[C]
          MonoidAlgebra C (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :=
        TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom e.inv
      let π : H →ₐc[C] MonoidAlgebra C (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :=
        e_inv.comp q_T
      have hπ_surj : Function.Surjective π := by
        have he_surj : Function.Surjective e_inv :=
          (ConcreteCategory.bijective_of_isIso e.inv).2
        exact he_surj.comp Ideal.Quotient.mk_surjective
      let gs_T := TauCeti.CommHopfAlgCat.liftQuotientPoint (_root_.CommHopfAlgCat.of C H) I_T
        (CommAlgCat.of C C) gs
        (fun x hx ↦ (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hgs_T x hx)
      have hgs_q : BialgHom.mapDomain q_T gs_T = gs := by
        apply WithConv.ofConv_injective
        apply AlgHom.ext
        intro x
        rw [BialgHom.mapDomain_apply_apply]
        exact (TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
          (_root_.CommHopfAlgCat.of C H) I_T (CommAlgCat.of C C) gs_T x).symm.trans
          (congrArg (fun p : WithConv (H →ₐ[C] C) ↦ p.ofConv x)
            (TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint
              (_root_.CommHopfAlgCat.of C H) I_T (CommAlgCat.of C C) gs _))
      let gs_D : WithConv (MonoidAlgebra C (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) →ₐ[C] C) :=
        BialgHom.mapDomain (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom e.hom) gs_T
      let c : ULift.{u} (Fin m) → Cˣ := TauCeti.SplitTorus.pointsMulEquiv gs_D
      let ψ : Fin m → Multiplicative (ULift.{u} (Fin m) →₀ ℤ) →* Multiplicative ℤ := fun j ↦
        { toFun := fun χ ↦ Multiplicative.ofAdd (Multiplicative.toAdd χ (ULift.up j))
          map_one' := by simp
          map_mul' := fun x y ↦ by simp }
      let ι : Fin m → Multiplicative ℤ →* Multiplicative (ULift.{u} (Fin m) →₀ ℤ) := fun j ↦
        { toFun := fun z ↦
            Multiplicative.ofAdd (Finsupp.single (ULift.up j) (Multiplicative.toAdd z))
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [Finsupp.single_add] }
      have hprod_gs : gs = (List.ofFn fun j : Fin m ↦
          TauCeti.Cocharacter.pointsHom C (π.cocharacter (ψ j)) (c (ULift.up j))).prod := by
        rw [← hgs_q]
        have he_eq : gs_T = BialgHom.mapDomain e_inv gs_D := by
          dsimp [gs_D]
          rw [← MonoidHom.comp_apply (BialgHom.mapDomain e_inv), ← BialgHom.mapDomain_comp]
          have hid : (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom e.hom).comp e_inv =
              BialgHom.id C _ := by
            have hcat : e.inv ≫ e.hom = 𝟙 _ := e.inv_hom_id
            exact congrArg TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom hcat
          rw [hid, BialgHom.mapDomain_id]
          rfl
        rw [he_eq]
        rw [← MonoidHom.comp_apply (BialgHom.mapDomain q_T), ← BialgHom.mapDomain_comp]
        change BialgHom.mapDomain π gs_D = _
        let termD : Fin m →
            WithConv (MonoidAlgebra C (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) →ₐ[C] C) :=
          fun j ↦ (TauCeti.DiagonalizableGroup.pointsMulEquiv (R := C)).symm
            { toFun := fun χ ↦ (c (ULift.up j)) ^ (Multiplicative.toAdd χ (ULift.up j))
              map_one' := by simp
              map_mul' := fun x y ↦ by simp [zpow_add] }
        have hterm : ∀ j : Fin m,
            TauCeti.Cocharacter.pointsHom C (π.cocharacter (ψ j)) (c (ULift.up j)) =
              BialgHom.mapDomain π (termD j) := by
          intro j
          rw [BialgHom.pointsHom_cocharacter]
          congr 1
          apply (TauCeti.DiagonalizableGroup.pointsMulEquiv (R := C) (A := C)).injective
          apply MonoidHom.ext
          intro χ
          rw [TauCeti.DiagonalizableGroup.pointsMulEquiv_cocharPoints,
            MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
          dsimp [ψ]
          simp
          rfl
        have hlist : (List.ofFn fun j : Fin m ↦
            TauCeti.Cocharacter.pointsHom C (π.cocharacter (ψ j)) (c (ULift.up j))) =
            (List.ofFn termD).map (BialgHom.mapDomain π) := by
          rw [List.map_ofFn]
          congr 1
          funext j
          exact hterm j
        rw [hlist, ← map_list_prod]
        congr 1
        apply (TauCeti.DiagonalizableGroup.pointsMulEquiv (R := C) (A := C)).injective
        apply MonoidHom.ext
        intro χ
        rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
        have hgsD_eq : TauCeti.DiagonalizableGroup.pointsMulEquiv gs_D χ =
            ∏ x : ULift.{u} (Fin m), c x ^ (Multiplicative.toAdd χ x) := by
          have hc' := TauCeti.SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv
            (R := C) (A := C) gs_D
          have hback := congrArg (TauCeti.freeAbelianCharEquiv.symm) hc'
          rw [MulEquiv.symm_apply_apply] at hback
          rw [← hback, ← ofAdd_toAdd χ, TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ zpow_zero _)]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          simp [c]
        rw [hgsD_eq, Fintype.prod_equiv (Equiv.ulift : ULift.{u} (Fin m) ≃ Fin m)
          (fun x ↦ c x ^ (Multiplicative.toAdd χ x))
          (fun j ↦ c (ULift.up j) ^ (Multiplicative.toAdd χ (ULift.up j))) (fun _ ↦ rfl)]
        change _ = (∏ j : Fin m, TauCeti.DiagonalizableGroup.pointsMulEquiv (termD j)) χ
        have hev_prod :
            (∏ j : Fin m, TauCeti.DiagonalizableGroup.pointsMulEquiv (termD j)) χ =
              ∏ j : Fin m, TauCeti.DiagonalizableGroup.pointsMulEquiv (termD j) χ :=
          map_prod (MonoidHom.eval χ)
            (fun j : Fin m ↦ TauCeti.DiagonalizableGroup.pointsMulEquiv (termD j)) Finset.univ
        rw [hev_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp [termD]
        simp
      rw [hprod_gs]
      refine (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of C H) J (CommAlgCat.of C C)).list_prod_mem fun p hp ↦ ?_
      rw [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      have hsurj_j : Function.Surjective (π.cocharacter (ψ j)) := by
        have hcomp : ∀ y : MonoidAlgebra C (Multiplicative ℤ),
            MonoidAlgebra.mapDomainBialgHom C (ψ j)
              (MonoidAlgebra.mapDomainBialgHom C (ι j) y) = y := by
          intro y
          induction y using MonoidAlgebra.induction_linear with
          | zero => simp
          | add x y hx hy => simp only [map_add, hx, hy]
          | single z r =>
              simp only [MonoidAlgebra.mapDomainBialgHom_single]
              have h1 : ψ j (ι j z) = z := by
                change Multiplicative.ofAdd
                  (Finsupp.single (ULift.up j) (Multiplicative.toAdd z) (ULift.up j)) = z
                simp
              rw [h1]
        have hsurj_map : Function.Surjective (MonoidAlgebra.mapDomainBialgHom C (ψ j)) :=
          fun y ↦ ⟨MonoidAlgebra.mapDomainBialgHom C (ι j) y, hcomp y⟩
        have heq := BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter (R := C) (π := π) (ψ j)
        intro y
        obtain ⟨x, hx⟩ := (hsurj_map.comp hπ_surj)
          (AddMonoidAlgebra.toMultiplicativeBialgEquiv C C ℤ y)
        refine ⟨x, ?_⟩
        apply (AddMonoidAlgebra.toMultiplicativeBialgEquiv C C ℤ).injective
        exact (BialgHom.congr_fun heq x).trans hx
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      rw [TauCeti.Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply]
      have hx_ker := hJ_kill_gm (π.cocharacter (ψ j)) hsurj_j (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
      rw [RingHom.mem_ker] at hx_ker
      change _ = (0 : C)
      rw [show (π.cocharacter (ψ j) x : LaurentPolynomial C) = 0 from hx_ker, map_zero]
    exact (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of C H) J (CommAlgCat.of C C)).mul_mem hgs_mem hgu_mem
  · rw [TauCeti.HopfIdeal.vanishingIdeal_top]
    exact bot_le

/-- **Lemma 3.2** (`\label{result_original_6_2}`): Every nontrivial connected linear algebraic
group $H = V(I_0) \subseteq \mathrm{GL}_n(C)$ is generated as an algebraic group by finitely many
closed subgroups isomorphic to $\mathbb{G}_a$ or $\mathbb{G}_m$. -/
theorem exists_finite_oneParam_generation {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} (I0 : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hconn : ConnectedSpace
      (PrimeSpectrum (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I0.toIdeal)))
    (hnontriv : I0 ≠ TauCeti.HopfIdeal.augmentation C _) :
    ∃ (r : ℕ) (_ : 0 < r) (isAdd : Fin r → Bool)
      (φ : ∀ i : Fin r,
        (_root_.CommHopfAlgCat.of C
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I0.toIdeal)) ⟶
          oneParamTarget C (isAdd i)),
      (∀ i, Function.Surjective (φ i).hom) ∧
        TauCeti.CommHopfAlgCat.commonKernelHopfIdeal
          (H := _root_.CommHopfAlgCat.of C
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I0.toIdeal))
          (K := fun i ↦ oneParamTarget C (isAdd i))
          φ = ⊥ := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let H := H_GL ⧸ I0.toIdeal
  let H_cat := _root_.CommHopfAlgCat.of C H
  let FT_H := TauCeti.FiniteTypeCommHopfAlgCat.of C H
  let P : TauCeti.HopfIdeal C FT_H.obj → Prop := fun J ↦
    ∃ (r : ℕ) (isAdd : Fin r → Bool)
      (φ : ∀ i : Fin r, H_cat ⟶ oneParamTarget C (isAdd i)),
      (∀ i, Function.Surjective (φ i).hom) ∧
        J = TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
          (K := fun i ↦ oneParamTarget C (isAdd i)) φ
  have hP0 : P (TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
      (K := fun i : Fin 0 ↦ oneParamTarget C (Fin.elim0 i)) (fun i ↦ Fin.elim0 i)) :=
    ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, rfl⟩
  have hsmooth : ∀ {J : TauCeti.HopfIdeal C FT_H.obj}, P J →
      TauCeti.smoothCommHopfAlgProperty C (_root_.CommHopfAlgCat.of C (FT_H.obj ⧸ J.toIdeal)) := by
    intro J _
    have _ : Algebra.FiniteType C (FT_H.obj ⧸ J.toIdeal) := inferInstance
    exact TauCeti.smoothCommHopfAlgProperty_of_charZero C
      (_root_.CommHopfAlgCat.of C (FT_H.obj ⧸ J.toIdeal))
  have hconnJ : ∀ {J : TauCeti.HopfIdeal C FT_H.obj}, P J →
      ConnectedSpace (PrimeSpectrum (FT_H.obj ⧸ J.toIdeal)) := by
    rintro J ⟨r, isAdd, φ, _, rfl⟩
    have _ : Algebra.FiniteType C (_root_.CommHopfAlgCat.quotient H_cat
        (TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
          (K := fun i ↦ oneParamTarget C (isAdd i)) φ)) :=
      inferInstance
    refine TauCeti.CommHopfAlgCat.connectedSpace_commonKernelQuotient (k := C)
      (H := H_cat) (K := fun i ↦ oneParamTarget C (isAdd i)) φ ?_
    intro i
    cases isAdd i
    · change ConnectedSpace (PrimeSpectrum (LaurentPolynomial C))
      exact connectedSpace_primeSpectrum_of_isDomain _
    · change ConnectedSpace (PrimeSpectrum (SymmetricAlgebra C C))
      let _ : IsDomain (SymmetricAlgebra C C) := (symmAlgEquivPoly C).toMulEquiv.isDomain _
      exact connectedSpace_primeSpectrum_of_isDomain _
  obtain ⟨J, ⟨r, isAdd, φ, hφ_surj, rfl⟩, hJ_min⟩ :=
    TauCeti.HopfIdeal.exists_minimal_of_smooth_of_connected (H := FT_H) P hsmooth hconnJ ⟨_, hP0⟩
  have hJ_bot : TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
      (K := fun i ↦ oneParamTarget C (isAdd i)) φ = ⊥ := by
    refine exists_ga_or_gm_surj_of_jordan I0 hconn _ ?_ ?_
    · intro ψ hψ
      let isAdd' : Fin (r + 1) → Bool := Fin.snoc isAdd true
      let φ' : ∀ i : Fin (r + 1), H_cat ⟶ oneParamTarget C (isAdd' i) := fun i ↦
        Fin.lastCases
          (_root_.CommHopfAlgCat.ofHom ψ ≫ eqToHom (by simp [isAdd', oneParamTarget]))
          (fun j ↦ φ j ≫ eqToHom (by simp [isAdd', Fin.snoc_castSucc])) i
      let J' := TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
        (K := fun i ↦ oneParamTarget C (isAdd' i)) φ'
      have hP' : P J' := ⟨r + 1, isAdd', φ', fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · intro y
          dsimp [φ']
          simp only [Fin.lastCases_last, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
          have he := (ConcreteCategory.bijective_of_isIso
            (eqToHom (by simp [isAdd', oneParamTarget] :
              oneParamTarget C true = oneParamTarget C (isAdd' (Fin.last r))))).2
          exact (he.comp hψ) y
        · intro j y
          dsimp [φ']
          simp only [Fin.lastCases_castSucc, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
          have he := (ConcreteCategory.bijective_of_isIso
            (eqToHom (by simp [isAdd', Fin.snoc_castSucc] :
              oneParamTarget C (isAdd j) = oneParamTarget C (isAdd' j.castSucc)))).2
          exact (he.comp (hφ_surj j)) y, rfl⟩
      have hle : J' ≤ TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
          (K := fun i ↦ oneParamTarget C (isAdd i)) φ := by
        rw [TauCeti.CommHopfAlgCat.le_commonKernelHopfIdeal_iff]
        intro j
        have hk := TauCeti.CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
          (H := H_cat) (K := fun i ↦ oneParamTarget C (isAdd' i)) φ' j.castSucc
        intro x hx
        have hx' := hk hx
        rw [RingHom.mem_ker] at hx' ⊢
        dsimp [φ'] at hx'
        simp only [Fin.lastCases_castSucc, _root_.CommHopfAlgCat.hom_comp,
          BialgHom.comp_apply] at hx'
        exact (ConcreteCategory.bijective_of_isIso (eqToHom (by simp [isAdd', Fin.snoc_castSucc] :
          oneParamTarget C (isAdd j) = oneParamTarget C (isAdd' j.castSucc)))).1
          (hx'.trans (map_zero _).symm)
      have heq := hJ_min hP' hle
      have hk := TauCeti.CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
        (H := H_cat) (K := fun i ↦ oneParamTarget C (isAdd' i)) φ' (Fin.last r)
      intro x hx
      have hx' := hk (heq hx)
      rw [RingHom.mem_ker] at hx' ⊢
      dsimp [φ'] at hx'
      simp only [Fin.lastCases_last, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hx'
      exact (ConcreteCategory.bijective_of_isIso (eqToHom (by simp [isAdd', oneParamTarget] :
        oneParamTarget C true = oneParamTarget C (isAdd' (Fin.last r))))).1
        (hx'.trans (map_zero _).symm)
    · intro ψ hψ
      let isAdd' : Fin (r + 1) → Bool := Fin.snoc isAdd false
      let φ' : ∀ i : Fin (r + 1), H_cat ⟶ oneParamTarget C (isAdd' i) := fun i ↦
        Fin.lastCases
          (_root_.CommHopfAlgCat.ofHom ψ ≫ eqToHom (by simp [isAdd', oneParamTarget]))
          (fun j ↦ φ j ≫ eqToHom (by simp [isAdd', Fin.snoc_castSucc])) i
      let J' := TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
        (K := fun i ↦ oneParamTarget C (isAdd' i)) φ'
      have hP' : P J' := ⟨r + 1, isAdd', φ', fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · intro y
          dsimp [φ']
          simp only [Fin.lastCases_last, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
          have he := (ConcreteCategory.bijective_of_isIso
            (eqToHom (by simp [isAdd', oneParamTarget] :
              oneParamTarget C false = oneParamTarget C (isAdd' (Fin.last r))))).2
          exact (he.comp hψ) y
        · intro j y
          dsimp [φ']
          simp only [Fin.lastCases_castSucc, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
          have he := (ConcreteCategory.bijective_of_isIso
            (eqToHom (by simp [isAdd', Fin.snoc_castSucc] :
              oneParamTarget C (isAdd j) = oneParamTarget C (isAdd' j.castSucc)))).2
          exact (he.comp (hφ_surj j)) y, rfl⟩
      have hle : J' ≤ TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
          (K := fun i ↦ oneParamTarget C (isAdd i)) φ := by
        rw [TauCeti.CommHopfAlgCat.le_commonKernelHopfIdeal_iff]
        intro j
        have hk := TauCeti.CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
          (H := H_cat) (K := fun i ↦ oneParamTarget C (isAdd' i)) φ' j.castSucc
        intro x hx
        have hx' := hk hx
        rw [RingHom.mem_ker] at hx' ⊢
        dsimp [φ'] at hx'
        simp only [Fin.lastCases_castSucc, _root_.CommHopfAlgCat.hom_comp,
          BialgHom.comp_apply] at hx'
        exact (ConcreteCategory.bijective_of_isIso (eqToHom (by simp [isAdd', Fin.snoc_castSucc] :
          oneParamTarget C (isAdd j) = oneParamTarget C (isAdd' j.castSucc)))).1
          (hx'.trans (map_zero _).symm)
      have heq := hJ_min hP' hle
      have hk := TauCeti.CommHopfAlgCat.commonKernelHopfIdeal_toIdeal_le_ker
        (H := H_cat) (K := fun i ↦ oneParamTarget C (isAdd' i)) φ' (Fin.last r)
      intro x hx
      have hx' := hk (heq hx)
      rw [RingHom.mem_ker] at hx' ⊢
      dsimp [φ'] at hx'
      simp only [Fin.lastCases_last, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hx'
      exact (ConcreteCategory.bijective_of_isIso (eqToHom (by simp [isAdd', oneParamTarget] :
        oneParamTarget C false = oneParamTarget C (isAdd' (Fin.last r))))).1
        (hx'.trans (map_zero _).symm)
  have hr : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr_eq
    have haug : TauCeti.CommHopfAlgCat.commonKernelHopfIdeal (H := H_cat)
        (K := fun i ↦ oneParamTarget C (isAdd i)) φ =
        TauCeti.HopfIdeal.augmentation C ↑H_cat := by
      refine le_antisymm (TauCeti.HopfIdeal.le_augmentation C ↑H_cat _) ?_
      rw [TauCeti.CommHopfAlgCat.le_commonKernelHopfIdeal_iff]
      intro i
      exact Fin.elim0 i
    rw [haug] at hJ_bot
    apply hnontriv
    refine le_antisymm I0.le_augmentation ?_
    rw [TauCeti.HopfIdeal.le_def]
    intro x hx
    have hx' : Ideal.Quotient.mk I0.toIdeal x ∈ TauCeti.HopfIdeal.augmentation C ↑H_cat := by
      rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.augmentation_toIdeal] at hx ⊢
      change x ∈ RingHom.ker (Bialgebra.counitAlgHom C H_GL).toRingHom at hx
      change (Ideal.Quotient.mk I0.toIdeal x) ∈
        RingHom.ker (Bialgebra.counitAlgHom C ↑H_cat).toRingHom
      rw [RingHom.mem_ker] at hx ⊢
      change Coalgebra.counit (R := C) x = 0 at hx
      change Coalgebra.counit (R := C) (Bialgebra.Quotient.mkBialgHom (R := C) I0.toIdeal x) = 0
      simpa using hx
    rw [hJ_bot, TauCeti.HopfIdeal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx'
    exact hx'
  exact ⟨r, hr, isAdd, φ, hφ_surj, hJ_bot⟩

end Lemma32

section InterpolationAndDilation

/-- The $O(x^{-2})$-regular subalgebra at infinity: rational functions $f \in C(x)$
satisfying $f - c \in O(x^{-2})$ for some $c \in C$. -/
noncomputable def o2Subalgebra (C : Type*) [Field C] : Subalgebra C (RatFunc C) where
  carrier := {f : RatFunc C | ∃ c : C, IsOrderMinusTwo (f - RatFunc.C c)}
  mul_mem' := by
    rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
    refine ⟨cf * cg, ?_⟩
    have hf_mem : f ∈ inftySubring C := by
      rw [show f = RatFunc.C cf + (f - RatFunc.C cf) by ring]
      exact add_mem (by rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem cf)
        (mem_inftySubring.mpr (le_trans (isOrderMinusTwo_iff.mp hcf)
          (WithZero.coe_le_coe.mpr (by decide))))
    have hg_mem : RatFunc.C cg ∈ inftySubring C := by
      rw [← RatFunc.algebraMap_eq_C]
      exact (inftySubring C).algebraMap_mem cg
    have hid : f * g - RatFunc.C (cf * cg) =
        f * (g - RatFunc.C cg) + RatFunc.C cg * (f - RatFunc.C cf) := by
      rw [map_mul]
      ring
    rw [hid]
    exact isOrderMinusTwo_add (isOrderMinusTwo_mul_of_mem_inftySubring hf_mem hcg)
      (isOrderMinusTwo_mul_of_mem_inftySubring hg_mem hcf)
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
    refine ⟨cf + cg, ?_⟩
    rw [map_add, show f + g - (RatFunc.C cf + RatFunc.C cg) =
      (f - RatFunc.C cf) + (g - RatFunc.C cg) by ring]
    exact isOrderMinusTwo_add hcf hcg
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' c := ⟨c, by rw [RatFunc.algebraMap_eq_C, sub_self]; exact isOrderMinusTwo_zero⟩

/-- Membership criterion for `o2Subalgebra C`. -/
@[simp]
lemma mem_o2Subalgebra {C : Type*} [Field C] {f : RatFunc C} :
    f ∈ o2Subalgebra C ↔ ∃ c : C, IsOrderMinusTwo (f - RatFunc.C c) := by
  change f ∈ (o2Subalgebra C : Set (RatFunc C)) ↔ _
  rw [o2Subalgebra]
  rfl

private lemma o2Subalgebra_const_unique {C : Type*} [Field C] {f : RatFunc C} {c₁ c₂ : C}
    (h1 : IsOrderMinusTwo (f - RatFunc.C c₁)) (h2 : IsOrderMinusTwo (f - RatFunc.C c₂)) :
    c₁ = c₂ := by
  by_contra hne
  have hsub : IsOrderMinusTwo (RatFunc.C (c₂ - c₁)) := by
    rw [map_sub, show RatFunc.C c₂ - RatFunc.C c₁ =
      (f - RatFunc.C c₁) - (f - RatFunc.C c₂) by ring]
    exact isOrderMinusTwo_sub h1 h2
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hv := isOrderMinusTwo_iff.mp hsub
  rw [RatFunc.inftyValuation.C _ (sub_ne_zero.mpr (Ne.symm hne))] at hv
  have hlt : (1 : WithZero (Multiplicative ℤ)) < 1 :=
    lt_of_le_of_lt hv (WithZero.coe_lt_coe.mpr (by decide))
  exact hlt.ne rfl

private noncomputable def chooseO2Const {C : Type*} [Field C] (f : o2Subalgebra C) : C :=
  Classical.choose f.2

private lemma chooseO2Const_spec {C : Type*} [Field C] (f : o2Subalgebra C) :
    IsOrderMinusTwo (f.1 - RatFunc.C (chooseO2Const f)) :=
  Classical.choose_spec f.2

/-- Evaluation at $\infty$ on `o2Subalgebra C`, sending $c + O(x^{-2})$ to $c$. -/
noncomputable def evalInftyO2 {C : Type*} [Field C] : o2Subalgebra C →ₐ[C] C where
  toFun := chooseO2Const
  map_one' := by
    symm
    exact o2Subalgebra_const_unique (by simp) (chooseO2Const_spec 1)
  map_mul' f g := by
    have hf := chooseO2Const_spec f
    have hg := chooseO2Const_spec g
    have hfg := chooseO2Const_spec (f * g)
    have hf_mem : f.1 ∈ inftySubring C := by
      rw [show f.1 = RatFunc.C (chooseO2Const f) + (f.1 - RatFunc.C (chooseO2Const f)) by ring]
      exact add_mem (by rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _)
        (mem_inftySubring.mpr (le_trans (isOrderMinusTwo_iff.mp hf)
          (WithZero.coe_le_coe.mpr (by decide))))
    have hg_mem : RatFunc.C (chooseO2Const g) ∈ inftySubring C := by
      rw [← RatFunc.algebraMap_eq_C]
      exact (inftySubring C).algebraMap_mem _
    have hmul : IsOrderMinusTwo ((f * g).1 -
        RatFunc.C (chooseO2Const f * chooseO2Const g)) := by
      change IsOrderMinusTwo (f.1 * g.1 - RatFunc.C (chooseO2Const f * chooseO2Const g))
      rw [map_mul, show f.1 * g.1 - RatFunc.C (chooseO2Const f) * RatFunc.C (chooseO2Const g) =
        f.1 * (g.1 - RatFunc.C (chooseO2Const g)) +
          RatFunc.C (chooseO2Const g) * (f.1 - RatFunc.C (chooseO2Const f)) by ring]
      exact isOrderMinusTwo_add (isOrderMinusTwo_mul_of_mem_inftySubring hf_mem hg)
        (isOrderMinusTwo_mul_of_mem_inftySubring hg_mem hf)
    exact o2Subalgebra_const_unique hfg hmul
  map_zero' := by
    symm
    exact o2Subalgebra_const_unique (by simp) (chooseO2Const_spec 0)
  map_add' f g := by
    have hf := chooseO2Const_spec f
    have hg := chooseO2Const_spec g
    have hfg := chooseO2Const_spec (f + g)
    have hadd : IsOrderMinusTwo ((f + g).1 -
        RatFunc.C (chooseO2Const f + chooseO2Const g)) := by
      change IsOrderMinusTwo ((f.1 + g.1) - RatFunc.C (chooseO2Const f + chooseO2Const g))
      rw [map_add, show f.1 + g.1 - (RatFunc.C (chooseO2Const f) +
        RatFunc.C (chooseO2Const g)) =
        (f.1 - RatFunc.C (chooseO2Const f)) + (g.1 - RatFunc.C (chooseO2Const g)) by ring]
      exact isOrderMinusTwo_add hf hg
    exact o2Subalgebra_const_unique hfg hadd
  commutes' c := by
    symm
    have hc := chooseO2Const_spec (algebraMap C (o2Subalgebra C) c)
    change IsOrderMinusTwo (RatFunc.C c - RatFunc.C (chooseO2Const (algebraMap C _ c))) at hc
    exact o2Subalgebra_const_unique
      (by rw [Algebra.algebraMap_self, RingHom.id_apply, sub_self]; exact isOrderMinusTwo_zero) hc

/-- Every element of `o2Subalgebra C` differs from its value at infinity by an $O(x^{-2})$ term. -/
lemma isOrderMinusTwo_sub_evalInftyO2 {C : Type*} [Field C] (f : o2Subalgebra C) :
    IsOrderMinusTwo (f.1 - RatFunc.C (evalInftyO2 f)) :=
  chooseO2Const_spec f

/-- Characterization of `evalInftyO2`: if `f - C c` is $O(x^{-2})$, then `evalInftyO2 f = c`. -/
lemma evalInftyO2_eq_of_isOrderMinusTwo {C : Type*} [Field C] {f : o2Subalgebra C}
    {c : C} (hc : IsOrderMinusTwo (f.1 - RatFunc.C c)) :
    evalInftyO2 f = c :=
  o2Subalgebra_const_unique (isOrderMinusTwo_sub_evalInftyO2 f) hc

/-- If $p \in O(x^{-2})$, then $1 + p \ne 0$ and $(1 + p)^{-1} \in 1 + O(x^{-2})$. -/
lemma inv_mem_o2Subalgebra_of_one_add {C : Type*} [Field C] {p : RatFunc C}
    (hp : IsOrderMinusTwo p) :
    (1 + p) ≠ 0 ∧ ∃ q : o2Subalgebra C, q.1 = (1 + p)⁻¹ ∧ evalInftyO2 q = 1 := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hp_lt : RatFunc.inftyValuation C p < 1 :=
    lt_of_le_of_lt (isOrderMinusTwo_iff.mp hp) (WithZero.coe_lt_coe.mpr (by decide))
  have hv : RatFunc.inftyValuation C (1 + p) = 1 :=
    inftyValuation_add_eq_of_lt (map_one _) hp_lt
  have hne : 1 + p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  have hinv_mem : (1 + p)⁻¹ ∈ inftySubring C := by
    rw [mem_inftySubring, map_inv₀, hv, inv_one]
  have hord : IsOrderMinusTwo ((1 + p)⁻¹ - RatFunc.C 1) := by
    have hid : (1 + p)⁻¹ - RatFunc.C 1 = (1 + p)⁻¹ * (-p) := by
      rw [map_one]
      field_simp [hne]
      ring
    rw [hid]
    exact isOrderMinusTwo_mul_of_mem_inftySubring hinv_mem (isOrderMinusTwo_neg hp)
  refine ⟨hne, ⟨(1 + p)⁻¹, ⟨1, hord⟩⟩, rfl, ?_⟩
  exact evalInftyO2_eq_of_isOrderMinusTwo hord

/-- The Lagrange interpolation polynomial $L_i(z) = \prod_{j \ne i} \frac{z - (j+1)}{i - j}$
for $i \in \mathrm{Fin}\,r$. -/
noncomputable def lagrangePoly (C : Type*) [Field C] {r : ℕ} (i : Fin r) : Polynomial C :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (((i.1 + 1 : C) - (j.1 + 1 : C))⁻¹) *
      (Polynomial.X - Polynomial.C (j.1 + 1 : C))

/-- The Lagrange polynomial $L_i$ evaluates to $\delta_{ij}$ at $j + 1$. -/
lemma lagrangePoly_eval {C : Type*} [Field C] [CharZero C] {r : ℕ} (i j : Fin r) :
    (lagrangePoly C i).eval (j.1 + 1 : C) = if i = j then 1 else 0 := by
  classical
  rw [lagrangePoly, Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hne_nat : i.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
    have hdiff : ((i.1 : C) - (k.1 : C)) ≠ 0 := by
      intro h0
      exact hne_nat (Nat.cast_injective (sub_eq_zero.mp h0))
    simp [Polynomial.eval_mul, Polynomial.eval_sub, inv_mul_cancel₀ hdiff]
  · simp only [hij, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
    simp [Polynomial.eval_mul, Polynomial.eval_sub]

private lemma lagrangePoly_natDegree_le {C : Type*} [Field C] {r : ℕ} (i : Fin r) :
    (lagrangePoly C i).natDegree ≤ r - 1 := by
  classical
  rw [lagrangePoly]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ j ∈ Finset.univ.erase i,
      (Polynomial.C (((i.1 + 1 : C) - (j.1 + 1 : C))⁻¹) *
        (Polynomial.X - Polynomial.C (j.1 + 1 : C))).natDegree ≤ 1 := by
    intro j _
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
  have hsum : ∑ j ∈ Finset.univ.erase i,
      (Polynomial.C (((i.1 + 1 : C) - (j.1 + 1 : C))⁻¹) *
        (Polynomial.X - Polynomial.C (j.1 + 1 : C))).natDegree ≤
      ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum hle
  simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using hsum

/-- The rational interpolant $p_i(z) = \frac{(i+1)^M L_i(z)}{z^M}$ with $M = r + 1$. -/
noncomputable def interpRat (C : Type*) [Field C] {r : ℕ} (i : Fin r) : RatFunc C :=
  RatFunc.C ((i.1 + 1 : C) ^ (r + 1)) *
    algebraMap (Polynomial C) (RatFunc C) (lagrangePoly C i) /
    (RatFunc.X : RatFunc C) ^ (r + 1)

/-- Each rational interpolant $p_i(z)$ has order at least $2$ at $\infty$. -/
lemma interpRat_isOrderMinusTwo {C : Type*} [Field C] {r : ℕ} (_hr : 0 < r) (i : Fin r) :
    IsOrderMinusTwo (interpRat C i) := by
  rw [isOrderMinusTwo_iff_zero_or_intDegree_le]
  by_cases hp : interpRat C i = 0
  · exact Or.inl hp
  · refine Or.inr ?_
    have hnum_ne : Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i ≠ 0 := by
      intro h0
      apply hp
      rw [interpRat]
      have hmap0 : algebraMap (Polynomial C) (RatFunc C)
          (Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i) = 0 := by
        rw [h0, map_zero]
      rw [map_mul, RatFunc.algebraMap_C] at hmap0
      rw [hmap0, zero_div]
    have hden_ne : (Polynomial.X : Polynomial C) ^ (r + 1) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have hinterp_eq : interpRat C i =
        algebraMap (Polynomial C) (RatFunc C)
          (Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i) *
          (algebraMap (Polynomial C) (RatFunc C) ((Polynomial.X : Polynomial C) ^ (r + 1)))⁻¹ := by
      simp only [interpRat, div_eq_mul_inv, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
    rw [hinterp_eq, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hnum_ne)
      (inv_ne_zero (RatFunc.algebraMap_ne_zero hden_ne)), RatFunc.intDegree_inv,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have hd1 : (Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i).natDegree ≤ r - 1 :=
      (Polynomial.natDegree_C_mul_le ((i.1 + 1 : C) ^ (r + 1)) (lagrangePoly C i)).trans
        (lagrangePoly_natDegree_le i)
    have hd2 : ((Polynomial.X : Polynomial C) ^ (r + 1)).natDegree = r + 1 := by simp
    rw [hd2]
    omega

/-- Each rational interpolant $p_i(z)$ has no pole at any nonzero point $s \in C$. -/
lemma interpRat_hasNoPoleAt_of_ne_zero {C : Type*} [Field C] {r : ℕ} (i : Fin r)
    {s : C} (hs : s ≠ 0) :
    HasNoPoleAt s (interpRat C i) := by
  have heq : interpRat C i =
      algebraMap (Polynomial C) (RatFunc C)
        (Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i) /
        algebraMap (Polynomial C) (RatFunc C) ((Polynomial.X : Polynomial C) ^ (r + 1)) := by
    simp only [interpRat, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [heq]
  exact hasNoPoleAt_div _ _ (by simp [pow_ne_zero _ hs])

/-- The rational interpolant $p_i(z)$ evaluates to $\delta_{ij}$ at $z = j + 1$. -/
lemma interpRat_localEval {C : Type*} [Field C] [CharZero C] {r : ℕ} (i j : Fin r) :
    let hne : HasNoPoleAt (j.1 + 1 : C) (interpRat C i) :=
      interpRat_hasNoPoleAt_of_ne_zero i (by
        have hj : (0 : ℤ) < (j.1 : ℤ) + 1 := by omega
        exact_mod_cast hj.ne')
    localEvalHom (j.1 + 1 : C) ⟨interpRat C i, mem_localRingAt.mpr hne⟩ =
      if i = j then 1 else 0 := by
  classical
  intro hne
  have hs : (j.1 + 1 : C) ≠ 0 := by
    have hj : (0 : ℤ) < (j.1 : ℤ) + 1 := by omega
    exact_mod_cast hj.ne'
  let num : Polynomial C := Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i
  let den : Polynomial C := (Polynomial.X : Polynomial C) ^ (r + 1)
  have hden0 : den.eval (j.1 + 1 : C) ≠ 0 := by simp [den, pow_ne_zero _ hs]
  have hinterp : interpRat C i =
      algebraMap (Polynomial C) (RatFunc C) num /
        algebraMap (Polynomial C) (RatFunc C) den := by
    simp only [interpRat, num, den, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hev : localEvalHom (j.1 + 1 : C) ⟨interpRat C i, mem_localRingAt.mpr hne⟩ =
      num.eval (j.1 + 1 : C) / den.eval (j.1 + 1 : C) := by
    have hid : algebraMap (Polynomial C) (RatFunc C) num =
        interpRat C i * algebraMap (Polynomial C) (RatFunc C) den := by
      rw [hinterp, div_mul_cancel₀ _
        (RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero))]
    let fnum : localRingAt C (j.1 + 1 : C) :=
      ⟨algebraMap (Polynomial C) (RatFunc C) num,
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ num)⟩
    let fden : localRingAt C (j.1 + 1 : C) :=
      ⟨algebraMap (Polynomial C) (RatFunc C) den,
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ den)⟩
    have hf : fnum = ⟨interpRat C i, mem_localRingAt.mpr hne⟩ * fden := Subtype.ext hid
    have hmap := congrArg (localEvalHom (j.1 + 1 : C)) hf
    rw [map_mul] at hmap
    have hev_num : localEvalHom (j.1 + 1 : C) fnum = num.eval (j.1 + 1 : C) := by
      simp [fnum, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    have hev_den : localEvalHom (j.1 + 1 : C) fden = den.eval (j.1 + 1 : C) := by
      simp [fden, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    rw [hev_num, hev_den] at hmap
    exact eq_div_of_mul_eq hden0 hmap.symm
  rw [hev]
  simp only [num, den, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, lagrangePoly_eval]
  split_ifs with hij
  · subst hij
    rw [mul_one, div_self (pow_ne_zero _ hs)]
  · simp

/-- The monic polynomial $Q_i(z) = z^{r+1} + (i+1)^{r+1} L_i(z)$ whose roots bound the
finite poles of the $i$-th multiplicative factor $1 + p_i(z)$ and its inverse. -/
noncomputable def interpSingPoly (C : Type*) [Field C] {r : ℕ} (i : Fin r) : Polynomial C :=
  (Polynomial.X : Polynomial C) ^ (r + 1) +
    Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i

/-- Definitional expansion of `interpSingPoly`. -/
lemma interpSingPoly_def (C : Type*) [Field C] {r : ℕ} (i : Fin r) :
    interpSingPoly C i = (Polynomial.X : Polynomial C) ^ (r + 1) +
      Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i := by
  rw [interpSingPoly]

/-- Evaluation of `interpSingPoly` at a point $z \in C$. -/
@[simp]
lemma interpSingPoly_eval (C : Type*) [Field C] {r : ℕ} (i : Fin r) (z : C) :
    (interpSingPoly C i).eval z =
      z ^ (r + 1) + (i.1 + 1 : C) ^ (r + 1) * (lagrangePoly C i).eval z := by
  simp [interpSingPoly]

/-- `interpSingPoly C i` is nonzero whenever $r > 0$. -/
lemma interpSingPoly_ne_zero {C : Type*} [Field C] {r : ℕ} (_hr : 0 < r) (i : Fin r) :
    interpSingPoly C i ≠ 0 := by
  intro h0
  have hdeg1 : (Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i).natDegree < r + 1 := by
    have hd := (Polynomial.natDegree_C_mul_le ((i.1 + 1 : C) ^ (r + 1))
      (lagrangePoly C i)).trans (lagrangePoly_natDegree_le i)
    omega
  have hdeg_lt : (Polynomial.C ((i.1 + 1 : C) ^ (r + 1)) * lagrangePoly C i).natDegree <
      ((Polynomial.X : Polynomial C) ^ (r + 1)).natDegree := by
    simp only [Polynomial.natDegree_X_pow]
    exact hdeg1
  have hdeg : (interpSingPoly C i).natDegree = r + 1 := by
    rw [interpSingPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt]
    simp
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

/-- $1 + p_i(z) = Q_i(z) / z^{r+1}$ in $C(z)$. -/
lemma one_add_interpRat_eq_div {C : Type*} [Field C] {r : ℕ} (i : Fin r) :
    1 + interpRat C i =
      algebraMap (Polynomial C) (RatFunc C) (interpSingPoly C i) /
        algebraMap (Polynomial C) (RatFunc C) ((Polynomial.X : Polynomial C) ^ (r + 1)) := by
  have hX : (RatFunc.X : RatFunc C) ^ (r + 1) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  simp only [interpRat, interpSingPoly, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]
  field_simp [hX]

private lemma irreducible_X_pow_sub_two_rat (m : ℕ) (hm : 0 < m) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ m - Polynomial.C 2) := by
  let fZ : Polynomial ℤ := Polynomial.X ^ m - Polynomial.C 2
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime Int.prime_two.ne_zero).mpr Int.prime_two
  have hfZ_eis : fZ.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine hfZ_monic.isEisensteinAt_of_mem_of_notMem hp.ne_top ?_ ?_
    · intro k hk
      dsimp [fZ] at hk ⊢
      rw [Polynomial.natDegree_X_pow_sub_C] at hk
      simp only [Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs
      all_goals
        first
        | omega
        | (rw [zero_sub]; exact Submodule.neg_mem _
            (Ideal.subset_span (Set.mem_singleton (2 : ℤ))))
        | (rw [sub_zero]; exact Ideal.zero_mem _)
    · dsimp [fZ]
      simp only [Polynomial.coeff_X_pow, Polynomial.coeff_C,
        hm.ne'.symm, ↓reduceIte, zero_sub]
      rw [Submodule.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hd
      have h2 : (4 : ℤ) ∣ 2 := hd
      omega
  have hfZ_irred : Irreducible fZ :=
    hfZ_eis.irreducible hp hfZ_monic.isPrimitive
      (by dsimp [fZ]; rw [Polynomial.natDegree_X_pow_sub_C]; exact hm)
  have hirr := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hfZ_monic.isPrimitive).mp hfZ_irred
  simpa [fZ, Polynomial.C_ofNat] using hirr

/-- **Lemma 3.3** (`\label{result_original_7_1}`): For every finite set $\mathcal{P}_0 \subset C$,
there is $t \in C^\times$ such that $1 \notin \mathrm{span}_{\mathbb{Q}}(t \mathcal{P}_0)$.
Moreover, if $\mathcal{P}_0$ lies in a number field $F$ of degree $D$, any root $t \in C$
of $T^{D+1} - 2$ has this property. -/
theorem notMem_span_rat_of_root_pow_sub_two {C : Type*} [Field C] [CharZero C]
    (F : IntermediateField ℚ C) [FiniteDimensional ℚ F]
    (P0 : Finset C) (hP0 : ∀ s ∈ P0, s ∈ F) (t : C)
    (ht : t ^ (Module.finrank ℚ F + 1) = 2) :
    (1 : C) ∉ Submodule.span ℚ ((t * ·) '' (P0 : Set C)) := by
  classical
  set D := Module.finrank ℚ F
  let f : Polynomial ℚ := Polynomial.X ^ (D + 1) - Polynomial.C 2
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero D)
  have hf_irred : Irreducible f := irreducible_X_pow_sub_two_rat (D + 1) (Nat.succ_pos D)
  have hrt : Polynomial.aeval t f = 0 := by
    simp [f, ht]
  have ht_int : IsIntegral ℚ t := ⟨f, hf_monic, hrt⟩
  have hmin : minpoly ℚ t = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irred hrt hf_monic).symm
  have hdim_t : Module.finrank ℚ (IntermediateField.adjoin ℚ {t}) = D + 1 := by
    rw [IntermediateField.adjoin.finrank ht_int, hmin]
    simp [f]
  have ht_not_F : t ∉ F := by
    intro htF
    have hle : IntermediateField.adjoin ℚ {t} ≤ F :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr htF)
    have hrank := Submodule.finrank_mono (show (IntermediateField.adjoin ℚ {t}).toSubmodule ≤
      F.toSubmodule from hle)
    change Module.finrank ℚ (IntermediateField.adjoin ℚ {t}) ≤ D at hrank
    rw [hdim_t] at hrank
    omega
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero D)] at ht
    norm_num at ht
  intro h1
  rw [Submodule.mem_span_set'] at h1
  obtain ⟨k, c, g, hc⟩ := h1
  let s_fun : Fin k → C := fun i ↦ Classical.choose (g i).2
  have hs_mem : ∀ i, s_fun i ∈ P0 ∧ t * s_fun i = (g i).1 :=
    fun i ↦ Classical.choose_spec (g i).2
  have hsum_F : (∑ i : Fin k, c i • s_fun i) ∈ F := by
    refine F.sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact F.mul_mem (F.algebraMap_mem (c i)) (hP0 _ (hs_mem i).1)
  have heq : (1 : C) = t * ∑ i : Fin k, c i • s_fun i := by
    calc (1 : C) = ∑ i : Fin k, c i • (g i).1 := hc.symm
      _ = ∑ i : Fin k, c i • (t * s_fun i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(hs_mem i).2]
      _ = t * ∑ i : Fin k, c i • s_fun i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, Algebra.smul_def]
          ring
  have ht_eq : t = (∑ i : Fin k, c i • s_fun i)⁻¹ := eq_inv_of_mul_eq_one_left heq.symm
  apply ht_not_F
  rw [ht_eq]
  exact F.inv_mem hsum_F

/-- **Lemma 3.3 (general existence)**: For every finite subset $\mathcal{P}_0 \subset C$
over an algebraically closed field of characteristic zero, there exists $t \in C^\times$ such that
$1 \notin \mathrm{span}_{\mathbb{Q}}(t \mathcal{P}_0)$. -/
theorem exists_dilation_notMem_span_rat {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    (P0 : Finset C) :
    ∃ t : Cˣ, (1 : C) ∉ Submodule.span ℚ (((t : C) * ·) '' (P0 : Set C)) := by
  classical
  let W : Submodule ℚ C := Submodule.span ℚ (P0 : Set C)
  let _ : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Finset.finite_toSet P0)
  let D := Module.finrank ℚ W
  let f : Polynomial ℚ := Polynomial.X ^ (D + 1) - Polynomial.C 2
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero D)
  have hf_irred : Irreducible f := irreducible_X_pow_sub_two_rat (D + 1) (Nat.succ_pos D)
  have hf_deg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero]
    dsimp [f]
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero C f hf_deg
  have ha_int : IsIntegral ℚ a := ⟨f, hf_monic, ha⟩
  have hmin : minpoly ℚ a = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irred ha hf_monic).symm
  have hdim_a : Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) = D + 1 := by
    rw [IntermediateField.adjoin.finrank ha_int, hmin]
    simp [f]
  have hex_notW : ∃ b : C, b ∉ W := by
    by_contra h
    push Not at h
    have hle : (IntermediateField.adjoin ℚ {a}).toSubmodule ≤ W := fun x _ ↦ h x
    have hrank := Submodule.finrank_mono hle
    change Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) ≤ D at hrank
    rw [hdim_a] at hrank
    omega
  obtain ⟨b, hbW⟩ := hex_notW
  have hb0 : b ≠ 0 := fun h0 ↦ hbW (h0 ▸ W.zero_mem)
  refine ⟨(Units.mk0 b hb0)⁻¹, ?_⟩
  intro h1
  rw [Submodule.mem_span_set'] at h1
  obtain ⟨k, c, g, hc⟩ := h1
  let s_fun : Fin k → C := fun i ↦ Classical.choose (g i).2
  have hs_mem : ∀ i, s_fun i ∈ P0 ∧ (Units.mk0 b hb0)⁻¹.1 * s_fun i = (g i).1 :=
    fun i ↦ Classical.choose_spec (g i).2
  have hb_mem : b ∈ W := by
    have hbe : b = ∑ i : Fin k, c i • s_fun i := by
      calc b = b * 1 := (mul_one b).symm
        _ = b * ∑ i : Fin k, c i • (g i).1 := by rw [hc]
        _ = b * ∑ i : Fin k, c i • ((Units.mk0 b hb0)⁻¹.1 * s_fun i) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [(hs_mem i).2]
        _ = ∑ i : Fin k, c i • s_fun i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def, Units.val_inv_eq_inv_val]
            change b * (algebraMap ℚ C (c i) * (b⁻¹ * s_fun i)) =
              algebraMap ℚ C (c i) * s_fun i
            rw [mul_left_comm b, ← mul_assoc b, mul_inv_cancel₀ hb0, one_mul]
    rw [hbe]
    exact W.sum_mem fun i _ ↦ W.smul_mem (c i) (Submodule.subset_span (hs_mem i).1)
  exact hbW hb_mem

end InterpolationAndDilation

end

end Papers.arxiv_2611_11397
