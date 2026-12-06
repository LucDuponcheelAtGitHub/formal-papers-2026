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

public import Papers.arxiv_2611_11397.OneParamGeneration
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Group

import Mathlib.Algebra.Polynomial.Laurent.Roots
import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Main Theorem: Inverse Problem for Cyclic Component Groups

This module formalizes Lemma 3.4 and the main realization theorem (Theorem 1.1) of Ruyong Feng's
*Inverse problem in difference Galois theory*:
- **Lemma 3.4** (`exists_semisimple_generator_componentGroup`): lifting a generator of a cyclic
  component group $G / G^\circ$ to a semisimple element $h \in G(C)$;
- **Dilation & local-evaluation helpers** (`scaleRatFunc`, `scaleO2`, `scaleLocal`): rescaling
  $z \mapsto t^{-1} z$ on rational functions, $O(x^{-2})$-regular functions, and local rings;
- **Main realization theorem** (`exists_rigidity_coeffMatrix_of_isCyclic_componentGroup`): for
  every closed linear algebraic group $G \subseteq \mathrm{GL}_n(C)$ whose component group
  $G / G^\circ$ is cyclic, construction of $A \in G(C(x))$ satisfying the rigidity hypothesis
  and $T_A = G$.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv

section Lemma34

/-- **Lemma 3.4** (`\label{result_original_7_3}`): If $G = V(I) \subseteq \mathrm{GL}_n(C)$ has
cyclic component group $G / G^\circ$, then there exists a semisimple point $h \in G(C)$ whose
image generates $G / G^\circ$. -/
theorem exists_semisimple_generator_componentGroup {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hcyc :
      let _ : Group (ConnectedComponents (PrimeSpectrum
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient
            (TauCeti.FiniteTypeCommHopfAlgCat.of C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj)) :=
        TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents _
      IsCyclic (ConnectedComponents (PrimeSpectrum
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient
          (TauCeti.FiniteTypeCommHopfAlgCat.of C
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj))) :
    ∃ h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C),
      TauCeti.HopfAlgebra.IsSemisimplePoint (liftSubgroupPoint I h) ∧
        (let _ : Group (ConnectedComponents (PrimeSpectrum
            (TauCeti.FiniteTypeCommHopfAlgCat.quotient
              (TauCeti.FiniteTypeCommHopfAlgCat.of C
                (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj)) :=
          TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents _
        Subgroup.zpowers
          (TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap
            (TauCeti.FiniteTypeCommHopfAlgCat.quotient
              (TauCeti.FiniteTypeCommHopfAlgCat.of C
                (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I)
            (liftSubgroupPoint I h)) = ⊤) := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let FT_GL := TauCeti.FiniteTypeCommHopfAlgCat.of C H_GL
  let FT_G := TauCeti.FiniteTypeCommHopfAlgCat.quotient FT_GL I
  let _ : Group (ConnectedComponents (PrimeSpectrum FT_G.obj)) :=
    TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents FT_G
  have hcyc' : IsCyclic (ConnectedComponents (PrimeSpectrum FT_G.obj)) := hcyc
  obtain ⟨c, hc⟩ := hcyc'.exists_generator
  obtain ⟨g0, hg0c⟩ := TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap_surjective FT_G c
  let gs := TauCeti.HopfAlgebra.Point.semisimplePart C (H_GL ⧸ I.toIdeal) C g0
  let gu := TauCeti.HopfAlgebra.Point.unipotentPart C (H_GL ⧸ I.toIdeal) C g0
  have hgs_ss : TauCeti.HopfAlgebra.IsSemisimplePoint gs := by
    rw [TauCeti.HopfAlgebra.isSemisimplePoint_def]
    intro M
    exact TauCeti.HopfAlgebra.Point.isSemisimple_pointsAction_semisimplePart C _ C g0 M
  have hgu_one : TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap FT_G gu = 1 := by
    rw [TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap_eq_one_iff]
    by_cases hgu1 : gu = 1
    · rw [hgu1]
      exact (TauCeti.CommHopfAlgCat.quotientPointsSubgroup FT_G.obj
        (TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C) (H := FT_G))
        (CommAlgCat.of C C)).one_mem
    · let u_GL := (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)) gu
      have hu_mem : u_GL ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          H_GL I (CommAlgCat.of C C) := by
        rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
        intro x hx
        rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
        have hx0 : Ideal.Quotient.mk I.toIdeal x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
        change gu.ofConv (Ideal.Quotient.mk I.toIdeal x) = 0
        rw [hx0, map_zero]
      let u_sub : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C C) :=
        ⟨u_GL, hu_mem⟩
      have hgu_lift : liftSubgroupPoint I u_sub = gu := by
        apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I (CommAlgCat.of C C)
        exact quotientPointsHom_liftSubgroupPoint I u_sub
      have hgu_unip : TauCeti.HopfAlgebra.IsUnipotentPoint (liftSubgroupPoint I u_sub) := by
        rw [hgu_lift, TauCeti.HopfAlgebra.isUnipotentPoint_def]
        intro M
        exact TauCeti.HopfAlgebra.Point.isUnipotent_pointsAction_unipotentPart C _ C g0 M
      have hu_ne : u_sub ≠ 1 := by
        intro h1
        apply hgu1
        rw [← hgu_lift, h1]
        apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I (CommAlgCat.of C C)
        rw [quotientPointsHom_liftSubgroupPoint]
        simp
      obtain ⟨φ, _, hφ_map⟩ := exists_ga_bialgHom_of_isUnipotentPoint I u_sub hgu_unip hu_ne
      have hid_le :
          (TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C) (H := FT_G)).toIdeal ≤
            RingHom.ker φ.toAlgHom.toRingHom := by
        have _ : ConnectedSpace
            (PrimeSpectrum (_root_.CommHopfAlgCat.of C (SymmetricAlgebra C C))) := by
          change ConnectedSpace (PrimeSpectrum (SymmetricAlgebra C C))
          let ψ : SymmetricAlgebra C C →ₐ[C] Polynomial C :=
            ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := Polynomial C)).symm
              (Multiplicative.ofAdd Polynomial.X)).ofConv
          have hψ_inj : Function.Injective ψ := by
            intro a b hab
            have hcomp : (Polynomial.aeval (SymmetricAlgebra.ι C C 1)).comp ψ =
                AlgHom.id C (SymmetricAlgebra C C) := by
              apply SymmetricAlgebra.algHom_ext
              apply LinearMap.ext
              intro x
              have hx : x = x • (1 : C) := by simp
              change Polynomial.aeval (SymmetricAlgebra.ι C C 1) (ψ (SymmetricAlgebra.ι C C x)) =
                SymmetricAlgebra.ι C C x
              rw [hx, LinearMap.map_smul, map_smul,
                TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, map_smul,
                Polynomial.aeval_X]
            have hinv : ∀ z : SymmetricAlgebra C C,
                Polynomial.aeval (SymmetricAlgebra.ι C C 1) (ψ z) = z :=
              fun z ↦ AlgHom.congr_fun hcomp z
            rw [← hinv a, ← hinv b, hab]
          exact ψ.toRingHom.connectedSpace_primeSpectrum_of_injective hψ_inj
        exact TauCeti.CommHopfAlgCat.identityComponentHopfIdeal_toIdeal_le_ker_of_connected
          (_root_.CommHopfAlgCat.ofHom φ)
      rw [← hgu_lift, ← hφ_map, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      rw [BialgHom.mapDomain_apply_apply]
      have hx_ker := RingHom.mem_ker.mp (hid_le (TauCeti.HopfIdeal.mem_toIdeal.mp hx))
      change _ = (0 : C)
      rw [show (φ x : SymmetricAlgebra C C) = 0 from hx_ker, map_zero]
  have hgsc : TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap FT_G gs = c := by
    have hmul : g0 = gs * gu :=
      (TauCeti.HopfAlgebra.Point.semisimplePart_mul_unipotentPart C _ C g0).symm
    have hmap := congrArg (TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap FT_G) hmul
    rw [map_mul, hgu_one, mul_one] at hmap
    exact hmap.symm.trans hg0c
  let h_GL := (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)) gs
  have hh_mem :
      h_GL ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C C) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    have hq := TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply H_GL I (CommAlgCat.of C C) gs x
    change h_GL.ofConv x = _ at hq
    rw [hq]
    have hx0 : Ideal.Quotient.mk I.toIdeal x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
    change gs.ofConv (Ideal.Quotient.mk I.toIdeal x) = 0
    rw [hx0, map_zero]
  refine ⟨⟨h_GL, hh_mem⟩, ?_, ?_⟩
  · have hl : liftSubgroupPoint I ⟨h_GL, hh_mem⟩ = gs := by
      apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I (CommAlgCat.of C C)
      exact quotientPointsHom_liftSubgroupPoint I ⟨h_GL, hh_mem⟩
    rw [hl]
    exact hgs_ss
  · have hl : liftSubgroupPoint I ⟨h_GL, hh_mem⟩ = gs := by
      apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective H_GL I (CommAlgCat.of C C)
      exact quotientPointsHom_liftSubgroupPoint I ⟨h_GL, hh_mem⟩
    rw [hl, hgsc, Subgroup.eq_top_iff']
    intro y
    obtain ⟨m, rfl⟩ := hc y
    exact ⟨m, rfl⟩

end Lemma34

section DilationHelpers

/-- The $C$-algebra automorphism of $C(z)$ sending $z \mapsto t^{-1} z$ for $t \in C^\times$. -/
noncomputable def scaleRatFunc {C : Type*} [Field C] (t : Cˣ) : RatFunc C ≃ₐ[C] RatFunc C :=
  RatFunc.mobiusAutOf (a := (t : C)⁻¹) (b := 0) (c := 0) (d := 1) (by simp)

private lemma scaleRatFunc_X {C : Type*} [Field C] (t : Cˣ) :
    scaleRatFunc t RatFunc.X = RatFunc.C (t : C)⁻¹ * RatFunc.X := by
  rw [scaleRatFunc, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def]
  simp

private lemma scaleRatFunc_algebraMap {C : Type*} [Field C] (t : Cˣ) (p : Polynomial C) :
    scaleRatFunc t (algebraMap (Polynomial C) (RatFunc C) p) =
      algebraMap (Polynomial C) (RatFunc C) (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)) := by
  induction p using Polynomial.induction_on with
  | C c =>
      rw [Polynomial.C_comp, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  | add p q hp hq =>
      rw [Polynomial.add_comp, map_add, map_add, map_add, hp, hq]
  | monomial n c h =>
      rw [pow_succ, ← mul_assoc, Polynomial.mul_comp, Polynomial.X_comp, map_mul, map_mul, h,
        RatFunc.algebraMap_X, scaleRatFunc_X, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X,
        ← map_mul, ← map_mul]

private lemma comp_scale_natDegree {C : Type*} [Field C] (t : Cˣ) (p : Polynomial C) :
    (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).natDegree = p.natDegree := by
  have hdeg : (Polynomial.C (t : C)⁻¹ * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero t.ne_zero), Polynomial.natDegree_X]
  rw [Polynomial.natDegree_comp, hdeg, mul_one]

private lemma comp_scale_eval {C : Type*} [Field C] (t : Cˣ) (p : Polynomial C) (s : C) :
    (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).eval ((t : C) * s) = p.eval s := by
  simp [Polynomial.eval_comp, t.ne_zero]

private lemma scaleRatFunc_isOrderMinusTwo {C : Type*} [Field C] (t : Cˣ) {f : RatFunc C}
    (hf : IsOrderMinusTwo f) : IsOrderMinusTwo (scaleRatFunc t f) := by
  rw [isOrderMinusTwo_iff_zero_or_intDegree_le] at hf ⊢
  rcases hf with rfl | hdeg
  · exact Or.inl (map_zero _)
  · by_cases hf0 : f = 0
    · subst hf0; exact Or.inl (map_zero _)
    · refine Or.inr ?_
      have hnum0 : f.num ≠ 0 := RatFunc.num_ne_zero hf0
      have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hcomp_ne : ∀ p : Polynomial C, p ≠ 0 →
          p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X) ≠ 0 := by
        intro p hp h0
        have hlead : (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).leadingCoeff =
            p.leadingCoeff * (t : C)⁻¹ ^ p.natDegree := by
          rw [Polynomial.leadingCoeff_comp (by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero t.ne_zero), Polynomial.natDegree_X]
            omega)]
          simp
        rw [h0, Polynomial.leadingCoeff_zero] at hlead
        rcases mul_eq_zero.mp hlead.symm with hc | hpow
        · exact hp (Polynomial.leadingCoeff_eq_zero.mp hc)
        · exact pow_ne_zero _ (inv_ne_zero t.ne_zero) hpow
      have hnum_s0 := hcomp_ne f.num hnum0
      have hden_s0 := hcomp_ne f.denom hden0
      have hsf : scaleRatFunc t f =
          algebraMap (Polynomial C) (RatFunc C)
            (f.num.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)) /
          algebraMap (Polynomial C) (RatFunc C)
            (f.denom.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)) := by
        conv_lhs => rw [← RatFunc.num_div_denom f]
        rw [map_div₀, scaleRatFunc_algebraMap, scaleRatFunc_algebraMap]
      rw [hsf, div_eq_mul_inv, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hnum_s0)
        (inv_ne_zero (RatFunc.algebraMap_ne_zero hden_s0)), RatFunc.intDegree_inv,
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
        comp_scale_natDegree, comp_scale_natDegree]
      have hfd : f.intDegree = (f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ) := by
        conv_lhs => rw [← RatFunc.num_div_denom f]
        rw [div_eq_mul_inv, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hnum0)
          (inv_ne_zero (RatFunc.algebraMap_ne_zero hden0)), RatFunc.intDegree_inv,
          RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
        ring
      linarith

/-- Rescaling $z \mapsto t^{-1} z$ as a $C$-algebra automorphism of `o2Subalgebra C`. -/
noncomputable def scaleO2 {C : Type*} [Field C] (t : Cˣ) : o2Subalgebra C ≃ₐ[C] o2Subalgebra C where
  toFun f := ⟨scaleRatFunc t f.1, by
    obtain ⟨c, hc⟩ := mem_o2Subalgebra.mp f.2
    refine mem_o2Subalgebra.mpr ⟨c, ?_⟩
    have hsub : scaleRatFunc t f.1 - RatFunc.C c = scaleRatFunc t (f.1 - RatFunc.C c) := by
      rw [map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    rw [hsub]
    exact scaleRatFunc_isOrderMinusTwo t hc⟩
  invFun f := ⟨scaleRatFunc t⁻¹ f.1, by
    obtain ⟨c, hc⟩ := mem_o2Subalgebra.mp f.2
    refine mem_o2Subalgebra.mpr ⟨c, ?_⟩
    have hsub : scaleRatFunc t⁻¹ f.1 - RatFunc.C c = scaleRatFunc t⁻¹ (f.1 - RatFunc.C c) := by
      rw [map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    rw [hsub]
    exact scaleRatFunc_isOrderMinusTwo t⁻¹ hc⟩
  left_inv f := by
    apply Subtype.ext
    change scaleRatFunc t⁻¹ (scaleRatFunc t f.1) = f.1
    rw [← AlgEquiv.trans_apply]
    have htrans : (scaleRatFunc (C := C) t).trans (scaleRatFunc t⁻¹) = AlgEquiv.refl := by
      apply RatFunc.algEquiv_ext
      simp [scaleRatFunc_X, ← RatFunc.algebraMap_eq_C]
    rw [htrans]
    rfl
  right_inv f := by
    apply Subtype.ext
    change scaleRatFunc t (scaleRatFunc t⁻¹ f.1) = f.1
    rw [← AlgEquiv.trans_apply]
    have htrans : (scaleRatFunc (C := C) t⁻¹).trans (scaleRatFunc t) = AlgEquiv.refl := by
      apply RatFunc.algEquiv_ext
      simp [scaleRatFunc_X, ← RatFunc.algebraMap_eq_C]
    rw [htrans]
    rfl
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext ((scaleRatFunc t).commutes c)

private lemma evalInftyO2_scaleO2 {C : Type*} [Field C] (t : Cˣ) (f : o2Subalgebra C) :
    evalInftyO2 (scaleO2 t f) = evalInftyO2 f := by
  apply evalInftyO2_eq_of_isOrderMinusTwo
  change IsOrderMinusTwo (scaleRatFunc t f.1 - RatFunc.C (evalInftyO2 f))
  rw [show scaleRatFunc t f.1 - RatFunc.C (evalInftyO2 f) =
      scaleRatFunc t (f.1 - RatFunc.C (evalInftyO2 f)) by
    rw [map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]]
  exact scaleRatFunc_isOrderMinusTwo t (isOrderMinusTwo_sub_evalInftyO2 f)

private lemma scaleRatFunc_hasNoPoleAt {C : Type*} [Field C] (t : Cˣ) (s : C) {f : RatFunc C}
    (hf : HasNoPoleAt s f) : HasNoPoleAt ((t : C) * s) (scaleRatFunc t f) := by
  have hsf : scaleRatFunc t f =
      algebraMap (Polynomial C) (RatFunc C)
        (f.num.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)) /
      algebraMap (Polynomial C) (RatFunc C)
        (f.denom.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, scaleRatFunc_algebraMap, scaleRatFunc_algebraMap]
  rw [hsf]
  refine hasNoPoleAt_div _ _ ?_
  rw [comp_scale_eval]
  exact hasNoPoleAt_iff.mp hf

/-- Rescaling $z \mapsto t^{-1} z$ maps the local ring at $s$ into the local ring at $t s$. -/
noncomputable def scaleLocal {C : Type*} [Field C] (t : Cˣ) (s : C) :
    localRingAt C s →ₐ[C] localRingAt C ((t : C) * s) where
  toFun f := ⟨scaleRatFunc t f.1, mem_localRingAt.mpr
    (scaleRatFunc_hasNoPoleAt t s (mem_localRingAt.mp f.2))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext ((scaleRatFunc t).commutes c)

private lemma localEvalHom_scaleLocal {C : Type*} [Field C] (t : Cˣ) (s : C)
    (f : localRingAt C s) :
    localEvalHom ((t : C) * s) (scaleLocal t s f) = localEvalHom s f := by
  let p := f.1.num
  let q := f.1.denom
  have hq0 : q.eval s ≠ 0 := hasNoPoleAt_iff.mp (mem_localRingAt.mp f.2)
  have hqt0 : (q.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).eval ((t : C) * s) ≠ 0 := by
    rw [comp_scale_eval]
    exact hq0
  have hid1 : algebraMap (Polynomial C) (RatFunc C) p =
      f.1 * algebraMap (Polynomial C) (RatFunc C) q := by
    conv_rhs => rw [← RatFunc.num_div_denom f.1]
    rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f.1))]
  let fp : localRingAt C s := ⟨algebraMap (Polynomial C) (RatFunc C) p,
    mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ p)⟩
  let fq : localRingAt C s := ⟨algebraMap (Polynomial C) (RatFunc C) q,
    mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ q)⟩
  have hfp : fp = f * fq := Subtype.ext hid1
  have h1 : localEvalHom s f = p.eval s / q.eval s := by
    have hm := congrArg (localEvalHom s) hfp
    rw [map_mul] at hm
    have hp_ev : localEvalHom s fp = p.eval s := by
      simp [fp, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    have hq_ev : localEvalHom s fq = q.eval s := by
      simp [fq, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    rw [hp_ev, hq_ev] at hm
    exact eq_div_of_mul_eq hq0 hm.symm
  have h2 : localEvalHom ((t : C) * s) (scaleLocal t s f) =
      (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).eval ((t : C) * s) /
      (q.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).eval ((t : C) * s) := by
    have hm := congrArg (localEvalHom ((t : C) * s) ∘ scaleLocal t s) hfp
    dsimp only [Function.comp_apply] at hm
    rw [map_mul] at hm
    have hsp : scaleLocal t s fp = ⟨algebraMap (Polynomial C) (RatFunc C)
        (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)),
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ _)⟩ :=
      Subtype.ext (scaleRatFunc_algebraMap t p)
    have hsq : scaleLocal t s fq = ⟨algebraMap (Polynomial C) (RatFunc C)
        (q.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)),
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ _)⟩ :=
      Subtype.ext (scaleRatFunc_algebraMap t q)
    have hp_ev : localEvalHom ((t : C) * s) (scaleLocal t s fp) =
        (p.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).eval ((t : C) * s) := by
      rw [hsp]
      simp [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    have hq_ev : localEvalHom ((t : C) * s) (scaleLocal t s fq) =
        (q.comp (Polynomial.C (t : C)⁻¹ * Polynomial.X)).eval ((t : C) * s) := by
      rw [hsq]
      simp [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    rw [map_mul, hp_ev, hq_ev] at hm
    exact eq_div_of_mul_eq hqt0 hm.symm
  rw [h1, h2, comp_scale_eval, comp_scale_eval]

end DilationHelpers

section MainTheoremHelpers

private lemma mem_quotientPointsSubgroup_mapValue {C : Type u} [Field C] {n : ℕ}
    {A B : Type u} [CommRing A] [Algebra C A] [CommRing B] [Algebra C B]
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (g : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] A))
    (φ : A →ₐ[C] B)
    (hg : g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C A)) :
    AlgHom.mapValue φ g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C B) := by
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [AlgHom.mapValue_apply]
  change φ (g.ofConv x) = 0
  rw [(TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hg x hx, map_zero]

private lemma isRigidityHypothesis_of_empty_poleSet {C : Type u} [Field C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    (hh_ss : TauCeti.HopfAlgebra.IsSemisimplePoint (liftSubgroupPoint I h)) :
    IsRigidityHypothesis I ⟨AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1,
      mem_quotientPointsSubgroup_mapValue I h.1 (Algebra.ofId C (RatFunc C)) h.2⟩ := by
  let h_mat := TauCeti.GeneralLinear.pointsMulEquiv n h.1
  let A_pt : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra C n →ₐ[C] RatFunc C) :=
    AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1
  have hmv : TauCeti.GeneralLinear.pointsMulEquiv n A_pt =
      h_mat.map (Algebra.ofId C (RatFunc C)).toRingHom :=
    TauCeti.GeneralLinear.pointsMulEquiv_mapValue n (Algebra.ofId C (RatFunc C)) h.1
  rw [isRigidityHypothesis_iff]
  refine ⟨h, hh_ss, ?_, ?_⟩
  · rw [hasZeroFirstJetAtInfty_iff]
    intro i j
    change IsOrderMinusTwo ((TauCeti.GeneralLinear.pointsMulEquiv n A_pt i j) -
      RatFunc.C (h_mat i j))
    rw [hmv]
    change IsOrderMinusTwo (RatFunc.C (h_mat i j) - RatFunc.C (h_mat i j))
    rw [sub_self]
    exact isOrderMinusTwo_zero
  · have hpole : poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A_pt) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [mem_poleSet_iff] at hs
      obtain ⟨i, j, hne | hne⟩ := hs
      · apply hne
        rw [hmv]
        exact hasNoPoleAt_C _ _
      · apply hne
        rw [hmv, ← map_inv]
        exact hasNoPoleAt_C _ _
    change (1 : C) ∉ Submodule.span ℚ (poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A_pt) :
      Set C)
    rw [hpole, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot]
    exact one_ne_zero

private lemma coeffGroup_eq_of_componentGen {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (I_TA : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hI_le : I ≤ I_TA)
    (h : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C))
    (hh_TA : h.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I_TA (CommAlgCat.of C C))
    (hgen :
      let _ : Group (ConnectedComponents (PrimeSpectrum
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient
            (TauCeti.FiniteTypeCommHopfAlgCat.of C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj)) :=
        TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents _
      Subgroup.zpowers
        (TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient
            (TauCeti.FiniteTypeCommHopfAlgCat.of C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I)
          (liftSubgroupPoint I h)) = ⊤)
    (hI0_TA : TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C)
        (H := TauCeti.FiniteTypeCommHopfAlgCat.quotient
          (TauCeti.FiniteTypeCommHopfAlgCat.of C
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I) =
        TauCeti.HopfIdeal.augmentation C _ ∨
      ∀ g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
          ((TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C)
            (H := TauCeti.FiniteTypeCommHopfAlgCat.quotient
              (TauCeti.FiniteTypeCommHopfAlgCat.of C
                (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I)).comap
            (Bialgebra.Quotient.mkBialgHom (R := C) I.toIdeal))
          (CommAlgCat.of C C),
        g.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I_TA (CommAlgCat.of C C)) :
    I_TA = I := by
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let FT_GL := TauCeti.FiniteTypeCommHopfAlgCat.of C H_GL
  let FT_G := TauCeti.FiniteTypeCommHopfAlgCat.quotient FT_GL I
  let _ : Group (ConnectedComponents (PrimeSpectrum FT_G.obj)) :=
    TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents FT_G
  let q_I : H_GL →ₐc[C] H_GL ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom (R := C) I.toIdeal
  let I0_G := TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C) (H := FT_G)
  let I0 : TauCeti.HopfIdeal C H_GL := I0_G.comap q_I
  have hG_TA : ∀ g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C C),
      g.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C) := by
    intro g
    have hg_mem : TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap FT_G
        (liftSubgroupPoint I g) ∈
        Subgroup.zpowers (TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap FT_G
          (liftSubgroupPoint I h)) := by
      rw [hgen]
      trivial
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
    let u_G : WithConv ((H_GL ⧸ I.toIdeal) →ₐ[C] C) :=
      liftSubgroupPoint I g * (liftSubgroupPoint I h)⁻¹ ^ m
    have hu_ker : u_G ∈ (TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap FT_G).ker := by
      rw [MonoidHom.mem_ker]
      simp only [u_G, map_mul, map_zpow, map_inv, ← hm]
      rw [inv_zpow, mul_inv_cancel]
    rw [TauCeti.FiniteTypeCommHopfAlgCat.rationalComponentMap_ker] at hu_ker
    have hu_TA : (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)) u_G ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C) := by
      rcases hI0_TA with haug | hI0_sub
      · have hu1 : u_G = 1 := by
          apply WithConv.ofConv_injective
          apply AlgHom.ext
          intro y
          have hy_aug : y - algebraMap C (H_GL ⧸ I.toIdeal) (Coalgebra.counit (R := C) y) ∈
              TauCeti.HopfIdeal.augmentation C (H_GL ⧸ I.toIdeal) := by
            rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.augmentation_toIdeal,
              RingHom.mem_ker]
            change Coalgebra.counit (R := C) (y - algebraMap C _ (Coalgebra.counit (R := C) y)) = 0
            rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one,
              smul_eq_mul, mul_one, sub_self]
          rw [← haug] at hy_aug
          have hy0 := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp
            hu_ker _ (TauCeti.HopfIdeal.mem_toIdeal.mp hy_aug)
          rw [map_sub, sub_eq_zero] at hy0
          change u_G.ofConv y = u_G.ofConv (algebraMap C _ (Coalgebra.counit (R := C) y)) at hy0
          rw [hy0, AlgHom.commutes]
          exact (AlgHom.convOne_apply y).symm
        rw [hu1, map_one]
        exact (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C)).one_mem
      · have hu_I0 : (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)) u_G ∈
            TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I0 (CommAlgCat.of C C) := by
          rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
          intro x hx
          rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
          have hqx : q_I x ∈ I0_G.toIdeal :=
            TauCeti.HopfIdeal.mem_toIdeal.mpr (TauCeti.HopfIdeal.mem_comap.mp hx)
          exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hu_ker
            (q_I x) hqx
        exact hI0_sub ⟨_, hu_I0⟩
    have hq_eq : (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)) u_G =
        g.1 * (h.1⁻¹) ^ m := by
      simp only [u_G, map_mul, map_zpow, map_inv]
      rw [quotientPointsHom_liftSubgroupPoint, quotientPointsHom_liftSubgroupPoint]
    rw [hq_eq] at hu_TA
    have hhm : (h.1) ^ m ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
        (CommAlgCat.of C C) :=
      (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C)).zpow_mem
        hh_TA m
    have hmul :=
      (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C)).mul_mem
        hu_TA hhm
    rw [mul_assoc, inv_zpow, inv_mul_cancel, mul_one] at hmul
    exact hmul
  refine le_antisymm ?_ hI_le
  let _ : IsReduced (H_GL ⧸ I.toIdeal) := TauCeti.HopfAlgebra.isReduced_of_charZero C _
  have hmap_bot : I_TA.map q_I = ⊥ := by
    rw [← le_bot_iff, ← TauCeti.HopfIdeal.vanishingIdeal_top (k := C) (H := H_GL ⧸ I.toIdeal)]
    rw [TauCeti.HopfIdeal.le_vanishingIdeal_iff]
    intro g _
    let g_GL := (TauCeti.CommHopfAlgCat.quotientPointsHom H_GL I (CommAlgCat.of C C)) g
    have hg_I :
        g_GL ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C C) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
      have hx0 : q_I x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
      change g.ofConv (q_I x) = 0
      rw [hx0, map_zero]
    have hg_TA := hG_TA ⟨g_GL, hg_I⟩
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro y hy
    rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.map_toIdeal] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        have hpt := TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply H_GL I (CommAlgCat.of C C)
          g x
        change g_GL.ofConv x = g.ofConv (q_I x) at hpt
        erw [← hpt]
        exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hg_TA x
          (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]
  rw [TauCeti.HopfIdeal.le_def]
  intro x hx
  have hx' : q_I x ∈ I_TA.map q_I := by
    rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.map_toIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [hmap_bot, TauCeti.HopfIdeal.mem_bot] at hx'
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx'

private lemma pow_two_injective_of_charZero {C : Type*} [Field C] [CharZero C] :
    Function.Injective (fun m : ℕ ↦ (2 : C) ^ m) := by
  intro a b hab
  have hab' : ((2 ^ a : ℕ) : C) = ((2 ^ b : ℕ) : C) := by simpa using hab
  exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.cast_injective hab')

private lemma eval_ga_zero_of_all_nat_eval {C : Type*} [Field C] [CharZero C]
    (y : SymmetricAlgebra C C)
    (h : ∀ m : ℕ, ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
      (Multiplicative.ofAdd (m : C))).ofConv y = 0) :
    y = 0 := by
  let ψ : SymmetricAlgebra C C →ₐ[C] Polynomial C :=
    ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := Polynomial C)).symm
      (Multiplicative.ofAdd Polynomial.X)).ofConv
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hcomp : (Polynomial.aeval (SymmetricAlgebra.ι C C 1)).comp ψ =
        AlgHom.id C (SymmetricAlgebra C C) := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro x
      have hx : x = x • (1 : C) := by simp
      change Polynomial.aeval (SymmetricAlgebra.ι C C 1) (ψ (SymmetricAlgebra.ι C C x)) =
        SymmetricAlgebra.ι C C x
      rw [hx, LinearMap.map_smul, map_smul,
        TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, map_smul,
        Polynomial.aeval_X]
    have hinv : ∀ z : SymmetricAlgebra C C,
        Polynomial.aeval (SymmetricAlgebra.ι C C 1) (ψ z) = z :=
      fun z ↦ AlgHom.congr_fun hcomp z
    rw [← hinv a, ← hinv b, hab]
  have hp : ∀ m : ℕ, (ψ y).IsRoot (m : C) := by
    intro m
    rw [Polynomial.IsRoot.def]
    have hcomp : (Polynomial.aeval (m : C)).comp ψ =
        ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
          (Multiplicative.ofAdd (m : C))).ofConv := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro x
      have hx : x = x • (1 : C) := by simp
      change Polynomial.aeval (m : C) (ψ (SymmetricAlgebra.ι C C x)) = _
      rw [hx, LinearMap.map_smul, map_smul, map_smul, map_smul]
      dsimp only [ψ]
      change x • Polynomial.aeval (m : C)
          (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := Polynomial C)).symm
            (Multiplicative.ofAdd Polynomial.X)).ofConv (SymmetricAlgebra.ι C C 1)) =
        x • ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := C)).symm
          (Multiplicative.ofAdd (m : C))).ofConv (SymmetricAlgebra.ι C C 1)
      rw [TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι,
        TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, toAdd_ofAdd,
        Polynomial.aeval_X]
    have hm := AlgHom.congr_fun hcomp y
    rw [AlgHom.comp_apply] at hm
    change (ψ y).eval (m : C) = _ at hm
    rw [hm, h m]
  have hp0 : ψ y = 0 := Polynomial.eq_zero_of_infinite_isRoot (ψ y)
    ((Set.infinite_range_of_injective Nat.cast_injective).mono fun x hx ↦ by
      obtain ⟨m, rfl⟩ := hx
      exact hp m)
  exact hψ_inj (hp0.trans (map_zero _).symm)

private lemma eval_gm_zero_of_all_pow_two_eval {C : Type*} [Field C] [CharZero C]
    (y : LaurentPolynomial C)
    (h : ∀ m : ℕ, ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := C) (A := C)).symm
      (Units.mk0 ((2 : C) ^ m) (pow_ne_zero m (by norm_num)))).ofConv y = 0) :
    y = 0 := by
  refine LaurentPolynomial.eq_zero_of_infinite_smeval_eq_zero (S := C) y ?_
  let f : ℕ → Cˣ := fun m ↦ Units.mk0 ((2 : C) ^ m) (pow_ne_zero m (by norm_num))
  have hf_inj : Function.Injective f := fun a b hab ↦
    pow_two_injective_of_charZero (congrArg Units.val hab)
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨m, rfl⟩
  have heq : ∀ z : LaurentPolynomial C,
      LaurentPolynomial.smeval z (f m) =
        ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := C) (A := C)).symm (f m)).ofConv z := by
    intro z
    rw [TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply]
    induction z using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp [LaurentPolynomial.smeval_add, ha, hb]
    | C_mul_T n a =>
      simp only [LaurentPolynomial.smeval_C_mul_T_n, smul_eq_mul, map_mul, TauCeti.laurentEval_T]
      rw [TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_C]
      rfl
  rw [Set.mem_ofPred_eq, heq]
  exact h m

private noncomputable def evalOneParamGa {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = true)
    (φ : H ⟶ oneParamTarget C b) {A : Type u} [CommRing A] [Algebra C A] (a : A) :
    WithConv (↥H →ₐ[C] A) :=
  let ψ : ↥H →ₐc[C] SymmetricAlgebra C C :=
    (φ ≫ eqToHom (congrArg (oneParamTarget C) hb)).hom
  BialgHom.mapDomain ψ
    ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := A)).symm (Multiplicative.ofAdd a))

private noncomputable def evalOneParamGm {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = false)
    (φ : H ⟶ oneParamTarget C b) {A : Type u} [CommRing A] [Algebra C A] (u : Aˣ) :
    WithConv (↥H →ₐ[C] A) :=
  let ψ : ↥H →ₐc[C] LaurentPolynomial C :=
    (φ ≫ eqToHom (congrArg (oneParamTarget C) hb)).hom
  BialgHom.mapDomain ψ
    ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := C) (A := A)).symm u)

private lemma mapDomain_mapValue_comm {C : Type u} [Field C] {H₁ H₂ A B : Type u}
    [CommRing H₁] [CommRing H₂] [HopfAlgebra C H₁] [HopfAlgebra C H₂]
    [CommRing A] [Algebra C A] [CommRing B] [Algebra C B]
    (ψ : H₁ →ₐc[C] H₂) (f : A →ₐ[C] B) (q : WithConv (H₂ →ₐ[C] A)) :
    AlgHom.mapValue f (BialgHom.mapDomain ψ q) = BialgHom.mapDomain ψ (AlgHom.mapValue f q) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply,
    WithConv.ofConv_toConv, AlgHom.comp_apply]

private lemma dite_bool_true {α : Sort*} {b : Bool} (hb : b = true)
    (t : b = true → α) (e : ¬ b = true → α) : (if h : b = true then t h else e h) = t hb := by
  split_ifs; rfl

private lemma dite_bool_false {α : Sort*} {b : Bool} (hb : ¬ b = true)
    (t : b = true → α) (e : ¬ b = true → α) : (if h : b = true then t h else e h) = e hb := by
  split_ifs; rfl

private lemma evalOneParamGa_mapValue {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = true)
    (φ : H ⟶ oneParamTarget C b) {A B : Type u} [CommRing A] [Algebra C A]
    [CommRing B] [Algebra C B] (f : A →ₐ[C] B) (a : A) :
    AlgHom.mapValue f (evalOneParamGa hb φ a) = evalOneParamGa hb φ (f a) := by
  dsimp only [evalOneParamGa]
  have h1 : AlgHom.mapValue f
      ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := A)).symm (Multiplicative.ofAdd a)) =
      (TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := B)).symm
        (Multiplicative.ofAdd (f a)) := by
    apply WithConv.ofConv_injective
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change (AlgHom.mapValue f ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := A)).symm
      (Multiplicative.ofAdd a))).ofConv (SymmetricAlgebra.ι C C x) =
      ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := C) (A := B)).symm
        (Multiplicative.ofAdd (f a))).ofConv (SymmetricAlgebra.ι C C x)
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    have hx : x = x • (1 : C) := by simp
    rw [hx, LinearMap.map_smul, map_smul, map_smul, map_smul,
      TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι,
      TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, toAdd_ofAdd,
      Algebra.smul_def]
  let ψ : ↥H →ₐc[C] SymmetricAlgebra C C :=
    (φ ≫ eqToHom (congrArg (oneParamTarget C) hb)).hom
  change AlgHom.mapValue f (BialgHom.mapDomain ψ _) = BialgHom.mapDomain ψ _
  rw [mapDomain_mapValue_comm, h1]

private lemma evalOneParamGm_mapValue {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = false)
    (φ : H ⟶ oneParamTarget C b) {A B : Type u} [CommRing A] [Algebra C A]
    [CommRing B] [Algebra C B] (f : A →ₐ[C] B) (u : Aˣ) :
    AlgHom.mapValue f (evalOneParamGm hb φ u) =
      evalOneParamGm hb φ (Units.map f.toRingHom.toMonoidHom u) := by
  dsimp only [evalOneParamGm]
  have h1 : AlgHom.mapValue f
      ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := C) (A := A)).symm u) =
      (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := C) (A := B)).symm
        (Units.map f.toRingHom.toMonoidHom u) := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro z
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
      TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply,
      TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply,
      WithConv.ofConv_toConv, WithConv.ofConv_toConv]
    induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, map_mul, map_mul, TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_C,
        TauCeti.laurentEval_T, TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_C,
        TauCeti.laurentEval_T, AlgHom.commutes]
      congr 1
      rw [← map_zpow, Units.coe_map]
      rfl
  let ψ : ↥H →ₐc[C] LaurentPolynomial C :=
    (φ ≫ eqToHom (congrArg (oneParamTarget C) hb)).hom
  change AlgHom.mapValue f (BialgHom.mapDomain ψ _) = BialgHom.mapDomain ψ _
  rw [mapDomain_mapValue_comm, h1]

private lemma evalOneParamGa_zero {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = true)
    (φ : H ⟶ oneParamTarget C b) {A : Type u} [CommRing A] [Algebra C A] :
    evalOneParamGa hb φ (0 : A) = 1 := by
  dsimp only [evalOneParamGa]
  rw [ofAdd_zero, map_one, map_one]

private lemma evalOneParamGm_one {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = false)
    (φ : H ⟶ oneParamTarget C b) {A : Type u} [CommRing A] [Algebra C A] :
    evalOneParamGm hb φ (1 : Aˣ) = 1 := by
  dsimp only [evalOneParamGm]
  rw [map_one, map_one]

private lemma evalOneParamGa_natCast {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = true)
    (φ : H ⟶ oneParamTarget C b) (m : ℕ) :
    evalOneParamGa hb φ (m : C) = (evalOneParamGa hb φ (1 : C)) ^ m := by
  dsimp only [evalOneParamGa]
  rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

private lemma evalOneParamGm_pow {C : Type u} [Field C]
    {H : _root_.CommHopfAlgCat.{u} C} {b : Bool} (hb : b = false)
    (φ : H ⟶ oneParamTarget C b) {A : Type u} [CommRing A] [Algebra C A] (u : Aˣ) (m : ℕ) :
    evalOneParamGm hb φ (u ^ m) = (evalOneParamGm hb φ u) ^ m := by
  dsimp only [evalOneParamGm]
  rw [map_pow, map_pow]

private lemma nonempty_iff_connectedSpace_quotient_identityComponent {C : Type u} [Field C]
    [IsAlgClosed C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) :
    let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
    let FT_G := TauCeti.FiniteTypeCommHopfAlgCat.quotient
      (TauCeti.FiniteTypeCommHopfAlgCat.of C H_GL) I
    let q_I : H_GL →ₐc[C] H_GL ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom (R := C) I.toIdeal
    let I0_G := TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C) (H := FT_G)
    let I0 : TauCeti.HopfIdeal C H_GL := I0_G.comap q_I
    ConnectedSpace (PrimeSpectrum (H_GL ⧸ I0.toIdeal)) := by
  intro H_GL FT_G q_I I0_G I0
  let q0 : (H_GL ⧸ I.toIdeal) →ₐc[C] (H_GL ⧸ I.toIdeal) ⧸ I0_G.toIdeal :=
    Bialgebra.Quotient.mkBialgHom (R := C) I0_G.toIdeal
  let π : H_GL →ₐ[C] (H_GL ⧸ I.toIdeal) ⧸ I0_G.toIdeal := (q0.comp q_I).toAlgHom
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π.toRingHom = I0.toIdeal := by
    ext x
    rw [RingHom.mem_ker, TauCeti.HopfIdeal.comap_toIdeal, Ideal.mem_comap]
    change Ideal.Quotient.mk I0_G.toIdeal (q_I x) = 0 ↔ q_I x ∈ I0_G.toIdeal
    exact Ideal.Quotient.eq_zero_iff_mem
  let e : (H_GL ⧸ I0.toIdeal) ≃ₐ[C] (H_GL ⧸ I.toIdeal) ⧸ I0_G.toIdeal :=
    (Ideal.quotientEquivAlgOfEq C hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hπ_surj)
  have _ : ConnectedSpace (PrimeSpectrum ((H_GL ⧸ I.toIdeal) ⧸ I0_G.toIdeal)) :=
    TauCeti.FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent FT_G
  exact e.toRingHom.connectedSpace_primeSpectrum_of_injective e.toRingEquiv.injective

end MainTheoremHelpers

section MainTheorem

/-- **Main Realization Theorem (Theorem 1.1, rigidity & $T_A = G$)**
(`\label{result_original_8_1}`): Let $G = V(I) \subseteq \mathrm{GL}_n(C)$ be a closed linear
algebraic group over an algebraically closed field $C$ of characteristic $0$ whose component group
$G / G^\circ$ is cyclic. Then there exists $A \in G(C(x))$ satisfying the rigidity hypothesis and
having coefficient group $T_A = G$. -/
theorem exists_rigidity_coeffMatrix_of_isCyclic_componentGroup {C : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (hcyc :
      let _ : Group (ConnectedComponents (PrimeSpectrum
          (TauCeti.FiniteTypeCommHopfAlgCat.quotient
            (TauCeti.FiniteTypeCommHopfAlgCat.of C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj)) :=
        TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents _
      IsCyclic (ConnectedComponents (PrimeSpectrum
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient
          (TauCeti.FiniteTypeCommHopfAlgCat.of C
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) I).obj))) :
    ∃ A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)),
      IsRigidityHypothesis I A ∧
        coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n A.1) = I := by
  classical
  let H_GL := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let FT_GL := TauCeti.FiniteTypeCommHopfAlgCat.of C H_GL
  let FT_G := TauCeti.FiniteTypeCommHopfAlgCat.quotient FT_GL I
  obtain ⟨h, hh_ss, hgen⟩ := exists_semisimple_generator_componentGroup I hcyc
  let q_I : H_GL →ₐc[C] H_GL ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom (R := C) I.toIdeal
  let I0_G := TauCeti.HopfAlgebra.identityComponentHopfIdeal (k := C) (H := FT_G)
  let I0 : TauCeti.HopfIdeal C H_GL := I0_G.comap q_I
  have hI_le_I0 : I ≤ I0 := by
    rw [TauCeti.HopfIdeal.le_def]
    intro x hx
    rw [TauCeti.HopfIdeal.mem_comap]
    have hx0 : q_I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [hx0]
    exact TauCeti.HopfIdeal.mem_toIdeal.mp I0_G.toIdeal.zero_mem
  by_cases hI0_aug : I0_G = TauCeti.HopfIdeal.augmentation C (H_GL ⧸ I.toIdeal)
  · refine ⟨⟨AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1,
        mem_quotientPointsSubgroup_mapValue _ _ (Algebra.ofId C (RatFunc C)) h.2⟩,
      isRigidityHypothesis_of_empty_poleSet I h hh_ss, ?_⟩
    let I_TA := coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n
      (AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1))
    have hA_I : AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1 ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C (RatFunc C)) :=
      mem_quotientPointsSubgroup_mapValue _ _ (Algebra.ofId C (RatFunc C)) h.2
    have hI_le_TA : I ≤ I_TA := le_coeffGroupHopfIdeal_of_mem
      (by simpa only [MulEquiv.symm_apply_apply] using hA_I)
    have hA_TA : AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1 ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C (RatFunc C)) := by
      simpa only [MulEquiv.symm_apply_apply] using
        mem_quotientPointsSubgroup_coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n
          (AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1))
    have hh_TA : h.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
        (CommAlgCat.of C C) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      have hx0 := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hA_TA x hx
      rw [AlgHom.mapValue_apply] at hx0
      change RatFunc.C (h.1.ofConv x) = 0 at hx0
      exact RatFunc.C_injective (hx0.trans (map_zero _).symm)
    exact coeffGroup_eq_of_componentGen I I_TA hI_le_TA h hh_TA hgen (Or.inl hI0_aug)
  · have hconn0 : ConnectedSpace (PrimeSpectrum (H_GL ⧸ I0.toIdeal)) :=
      nonempty_iff_connectedSpace_quotient_identityComponent I
    have hI0_nontriv : I0 ≠ TauCeti.HopfIdeal.augmentation C H_GL := by
      intro heq
      apply hI0_aug
      refine le_antisymm I0_G.le_augmentation ?_
      rw [TauCeti.HopfIdeal.le_def]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx_aug : x ∈ TauCeti.HopfIdeal.augmentation C H_GL := by
        rw [← TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.augmentation_toIdeal] at hy ⊢
        rw [RingHom.mem_ker] at hy ⊢
        change Coalgebra.counit (R := C) (q_I x) = 0 at hy
        simpa using hy
      rw [← heq] at hx_aug
      exact TauCeti.HopfIdeal.mem_comap.mp hx_aug
    obtain ⟨r, hr, isAdd, φ, hφ_surj, hker_bot⟩ :=
      exists_finite_oneParam_generation I0 hconn0 hI0_nontriv
    let p_o2 : Fin r → o2Subalgebra C := fun i ↦
      ⟨interpRat C i, mem_o2Subalgebra.mpr ⟨0, by simpa using interpRat_isOrderMinusTwo hr i⟩⟩
    have hp_o2_infty : ∀ i, evalInftyO2 (p_o2 i) = 0 := fun i ↦
      evalInftyO2_eq_of_isOrderMinusTwo (by simpa using interpRat_isOrderMinusTwo hr i)
    let u_o2 : Fin r → (o2Subalgebra C)ˣ := fun i ↦
      let hinv := inv_mem_o2Subalgebra_of_one_add (interpRat_isOrderMinusTwo hr i)
      { val := 1 + p_o2 i
        inv := Classical.choose hinv.2
        val_inv := Subtype.ext (by
          change (1 + interpRat C i) * (Classical.choose hinv.2).1 = 1
          rw [(Classical.choose_spec hinv.2).1, mul_inv_cancel₀ hinv.1])
        inv_val := Subtype.ext (by
          change (Classical.choose hinv.2).1 * (1 + interpRat C i) = 1
          rw [(Classical.choose_spec hinv.2).1, inv_mul_cancel₀ hinv.1]) }
    have hu_o2_infty : ∀ i, evalInftyO2 (u_o2 i : o2Subalgebra C) = 1 := by
      intro i
      change evalInftyO2 (1 + p_o2 i) = 1
      rw [map_add, map_one, hp_o2_infty, add_zero]
    let F_o2 : Fin r → WithConv ((H_GL ⧸ I0.toIdeal) →ₐ[C] o2Subalgebra C) := fun i ↦
      if hb : isAdd i then evalOneParamGa hb (φ i) (p_o2 i)
      else evalOneParamGm (Bool.eq_false_iff.mpr hb) (φ i) (u_o2 i)
    have hF_o2_infty : ∀ i, AlgHom.mapValue evalInftyO2 (F_o2 i) = 1 := by
      intro i
      by_cases hb : isAdd i
      · dsimp only [F_o2]
        rw [dite_bool_true hb]
        erw [evalOneParamGa_mapValue hb (φ i)]
        rw [hp_o2_infty i, evalOneParamGa_zero]
      · dsimp only [F_o2]
        rw [dite_bool_false hb]
        erw [evalOneParamGm_mapValue (Bool.eq_false_iff.mpr hb) (φ i)]
        have hu1 : Units.map evalInftyO2.toRingHom.toMonoidHom (u_o2 i) = 1 :=
          Units.ext (hu_o2_infty i)
        rw [hu1, evalOneParamGm_one]
    let B_o2 : WithConv ((H_GL ⧸ I0.toIdeal) →ₐ[C] o2Subalgebra C) := (List.ofFn F_o2).prod
    have hB_o2_infty : AlgHom.mapValue evalInftyO2 B_o2 = 1 := by
      dsimp [B_o2]
      rw [map_list_prod]
      refine List.prod_eq_one fun p hp ↦ ?_
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [List.mem_ofFn] at hq
      obtain ⟨i, rfl⟩ := hq
      exact hF_o2_infty i
    let P0 : Finset C := insert (0 : C)
      ((Finset.univ : Finset (Fin r)).biUnion fun i ↦
        if isAdd i = false then (interpSingPoly C i).roots.toFinset else ∅)
    obtain ⟨t, ht⟩ := exists_dilation_notMem_span_rat P0
    let q_I0 : H_GL →ₐc[C] H_GL ⧸ I0.toIdeal := Bialgebra.Quotient.mkBialgHom (R := C) I0.toIdeal
    let B_dil_o2 : WithConv ((H_GL ⧸ I0.toIdeal) →ₐ[C] o2Subalgebra C) :=
      AlgHom.mapValue (scaleO2 t).toAlgHom B_o2
    let B_dil_GL : WithConv (H_GL →ₐ[C] o2Subalgebra C) := BialgHom.mapDomain q_I0 B_dil_o2
    let A_o2_GL : WithConv (H_GL →ₐ[C] o2Subalgebra C) :=
      AlgHom.mapValue (Algebra.ofId C (o2Subalgebra C)) h.1 * B_dil_GL
    let A_pt : WithConv (H_GL →ₐ[C] RatFunc C) :=
      AlgHom.mapValue (o2Subalgebra C).val A_o2_GL
    have hB_dil_I0 : AlgHom.mapValue (o2Subalgebra C).val B_dil_GL ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I0 (CommAlgCat.of C (RatFunc C)) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      rw [AlgHom.mapValue_apply, AlgHom.comp_apply, BialgHom.mapDomain_apply_apply]
      have hx0 : q_I0 x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (TauCeti.HopfIdeal.mem_toIdeal.mp hx)
      change ((o2Subalgebra C).val) (B_dil_o2.ofConv (q_I0 x)) = 0
      rw [hx0, map_zero, map_zero]
    have hB_dil_I : AlgHom.mapValue (o2Subalgebra C).val B_dil_GL ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I (CommAlgCat.of C (RatFunc C)) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hB_dil_I0 x
        (TauCeti.HopfIdeal.mem_toIdeal.mpr (hI_le_I0 (TauCeti.HopfIdeal.mem_toIdeal.mp hx)))
    have hA_I : A_pt ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I
        (CommAlgCat.of C (RatFunc C)) := by
      have hh_rat := mem_quotientPointsSubgroup_mapValue I h.1 (Algebra.ofId C (RatFunc C)) h.2
      have hmul := (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I
        (CommAlgCat.of C (RatFunc C))).mul_mem hh_rat hB_dil_I
      have heq : A_pt = AlgHom.mapValue (Algebra.ofId C (RatFunc C)) h.1 *
          AlgHom.mapValue (o2Subalgebra C).val B_dil_GL := by
        dsimp [A_pt, A_o2_GL]
        rw [map_mul]
        congr 1
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        simp [AlgHom.mapValue_apply]
      rw [heq]
      exact hmul
    have hA_infty : AlgHom.mapValue evalInftyO2 A_o2_GL = h.1 := by
      dsimp [A_o2_GL, B_dil_GL, B_dil_o2]
      rw [map_mul]
      have h1 :
          AlgHom.mapValue evalInftyO2 (AlgHom.mapValue (Algebra.ofId C (o2Subalgebra C)) h.1) =
          h.1 := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        simp [AlgHom.mapValue_apply]
      have h2 : AlgHom.mapValue evalInftyO2
          (BialgHom.mapDomain q_I0 (AlgHom.mapValue (scaleO2 t).toAlgHom B_o2)) = 1 := by
        have hcomp : AlgHom.mapValue evalInftyO2
            (BialgHom.mapDomain q_I0 (AlgHom.mapValue (scaleO2 t).toAlgHom B_o2)) =
            BialgHom.mapDomain q_I0
              (AlgHom.mapValue (evalInftyO2.comp (scaleO2 t).toAlgHom) B_o2) := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          simp [AlgHom.mapValue_apply]
        rw [hcomp]
        have hev_eq : evalInftyO2.comp (scaleO2 t).toAlgHom = evalInftyO2 := by
          apply AlgHom.ext
          intro f
          exact evalInftyO2_scaleO2 t f
        rw [hev_eq, hB_o2_infty, map_one]
      rw [h1, h2, mul_one]
    let F_loc : ∀ (s' : C), s' ≠ 0 →
        (∀ i : Fin r, isAdd i = false → (interpSingPoly C i).eval s' ≠ 0) →
        Fin r → WithConv ((H_GL ⧸ I0.toIdeal) →ₐ[C] localRingAt C s') :=
      fun s' hs'_ne0 hs'_Q i ↦
        if hb : isAdd i then
          let p_loc : localRingAt C s' :=
            ⟨interpRat C i, mem_localRingAt.mpr (interpRat_hasNoPoleAt_of_ne_zero i hs'_ne0)⟩
          evalOneParamGa hb (φ i) p_loc
        else
          let hbf := Bool.eq_false_iff.mpr hb
          have hp_loc : HasNoPoleAt s' (1 + interpRat C i) := by
            rw [one_add_interpRat_eq_div]
            exact hasNoPoleAt_div _ _ (by simp [pow_ne_zero _ hs'_ne0])
          have hinv_loc : HasNoPoleAt s' (1 + interpRat C i)⁻¹ := by
            rw [one_add_interpRat_eq_div, inv_div]
            exact hasNoPoleAt_div _ _ (hs'_Q i hbf)
          have hne1 : 1 + interpRat C i ≠ 0 :=
            (inv_mem_o2Subalgebra_of_one_add (interpRat_isOrderMinusTwo hr i)).1
          let u_loc : (localRingAt C s')ˣ :=
            { val := ⟨1 + interpRat C i, mem_localRingAt.mpr hp_loc⟩
              inv := ⟨(1 + interpRat C i)⁻¹, mem_localRingAt.mpr hinv_loc⟩
              val_inv := Subtype.ext (mul_inv_cancel₀ hne1)
              inv_val := Subtype.ext (inv_mul_cancel₀ hne1) }
          evalOneParamGm hbf (φ i) u_loc
    have hP0_cond : ∀ {s' : C}, s' ∉ P0 →
        s' ≠ 0 ∧ (∀ i : Fin r, isAdd i = false → (interpSingPoly C i).eval s' ≠ 0) := by
      intro s' hs'
      refine ⟨fun h0 ↦ hs' (h0 ▸ Finset.mem_insert_self 0 _), fun i hb h0 ↦ hs' ?_⟩
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      rw [hb, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Multiset.mem_toFinset,
        Polynomial.mem_roots (interpSingPoly_ne_zero hr i), Polynomial.IsRoot]
      exact h0
    have hB_loc_eq : ∀ {s' : C} (hs'_ne0 : s' ≠ 0)
        (hs'_Q : ∀ i : Fin r, isAdd i = false → (interpSingPoly C i).eval s' ≠ 0),
        AlgHom.mapValue (localRingAt C s').val (List.ofFn (F_loc s' hs'_ne0 hs'_Q)).prod =
          AlgHom.mapValue (o2Subalgebra C).val B_o2 := by
      intro s' hs'_ne0 hs'_Q
      dsimp [B_o2]
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 1
      apply List.ofFn_inj.mpr
      funext i
      by_cases hb : isAdd i
      · dsimp only [Function.comp_apply, F_loc, F_o2]
        rw [dite_bool_true hb, dite_bool_true hb]
        erw [evalOneParamGa_mapValue hb (φ i), evalOneParamGa_mapValue hb (φ i)]
        rfl
      · dsimp only [Function.comp_apply, F_loc, F_o2]
        rw [dite_bool_false hb, dite_bool_false hb]
        erw [evalOneParamGm_mapValue (Bool.eq_false_iff.mpr hb) (φ i),
          evalOneParamGm_mapValue (Bool.eq_false_iff.mpr hb) (φ i)]
        congr 1
        apply Units.ext
        rfl
    let A_loc_fn : ∀ {s' : C} (hs'_ne0 : s' ≠ 0)
        (hs'_Q : ∀ i : Fin r, isAdd i = false → (interpSingPoly C i).eval s' ≠ 0),
        WithConv (H_GL →ₐ[C] localRingAt C ((t : C) * s')) :=
      fun {s'} hs'_ne0 hs'_Q ↦
        AlgHom.mapValue (Algebra.ofId C (localRingAt C ((t : C) * s'))) h.1 *
          BialgHom.mapDomain q_I0
            (AlgHom.mapValue (scaleLocal t s') (List.ofFn (F_loc s' hs'_ne0 hs'_Q)).prod)
    have hA_loc_eq : ∀ {s' : C} (hs'_ne0 : s' ≠ 0)
        (hs'_Q : ∀ i : Fin r, isAdd i = false → (interpSingPoly C i).eval s' ≠ 0),
        AlgHom.mapValue (localRingAt C ((t : C) * s')).val
            (A_loc_fn hs'_ne0 hs'_Q) = A_pt := by
      intro s' hs'_ne0 hs'_Q
      dsimp [A_pt, A_o2_GL, A_loc_fn, B_dil_GL, B_dil_o2]
      rw [map_mul, map_mul]
      congr 1
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        simp [AlgHom.mapValue_apply]
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        simp only [AlgHom.mapValue_apply, AlgHom.comp_apply, BialgHom.mapDomain_apply_apply]
        change scaleRatFunc t (((localRingAt C s').val)
            ((List.ofFn (F_loc s' hs'_ne0 hs'_Q)).prod.ofConv (q_I0 x))) =
          scaleRatFunc t (((o2Subalgebra C).val) (B_o2.ofConv (q_I0 x)))
        congr 1
        have hpt := congrArg (fun p : WithConv ((H_GL ⧸ I0.toIdeal) →ₐ[C] RatFunc C) ↦
          p.ofConv (q_I0 x)) (hB_loc_eq hs'_ne0 hs'_Q)
        simpa [AlgHom.mapValue_apply] using hpt
    have hrig : IsRigidityHypothesis I ⟨A_pt, hA_I⟩ := by
      rw [isRigidityHypothesis_iff]
      refine ⟨h, hh_ss, ?_, ?_⟩
      · rw [hasZeroFirstJetAtInfty_iff]
        intro i j
        let A_o2_mat := TauCeti.GeneralLinear.pointsMulEquiv n A_o2_GL
        let h_mat := TauCeti.GeneralLinear.pointsMulEquiv n h.1
        have hmv1 : TauCeti.GeneralLinear.pointsMulEquiv n A_pt =
            A_o2_mat.map (o2Subalgebra C).val.toRingHom :=
          TauCeti.GeneralLinear.pointsMulEquiv_mapValue n (o2Subalgebra C).val A_o2_GL
        have hmv2 : h_mat = A_o2_mat.map evalInftyO2.toRingHom := by
          have := TauCeti.GeneralLinear.pointsMulEquiv_mapValue n evalInftyO2 A_o2_GL
          rw [hA_infty] at this
          exact this
        change IsOrderMinusTwo ((TauCeti.GeneralLinear.pointsMulEquiv n A_pt i j) -
          RatFunc.C (h_mat i j))
        rw [hmv1, hmv2]
        change IsOrderMinusTwo ((A_o2_mat i j).1 - RatFunc.C (evalInftyO2 (A_o2_mat i j)))
        exact isOrderMinusTwo_sub_evalInftyO2 (A_o2_mat i j)
      · have hpole_sub : (poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A_pt) : Set C) ⊆
            ((t : C) * ·) '' (P0 : Set C) := by
          intro s hs
          by_contra hs_not
          let s' := (t : C)⁻¹ * s
          have hs' : s' ∉ P0 := fun hs'_mem ↦ hs_not ⟨s', hs'_mem, by
            dsimp [s']; rw [← mul_assoc, mul_inv_cancel₀ t.ne_zero, one_mul]⟩
          obtain ⟨hs'_ne0, hs'_Q⟩ := hP0_cond hs'
          let A_loc := A_loc_fn hs'_ne0 hs'_Q
          have hA_eq := hA_loc_eq hs'_ne0 hs'_Q
          have hs_eq : (t : C) * s' = s := by
            dsimp [s']; rw [← mul_assoc, mul_inv_cancel₀ t.ne_zero, one_mul]
          have hno : ∀ i j,
              HasNoPoleAt s ((TauCeti.GeneralLinear.pointsMulEquiv n A_pt :
                Matrix (Fin n) (Fin n) (RatFunc C)) i j) ∧
              HasNoPoleAt s ((TauCeti.GeneralLinear.pointsMulEquiv n A_pt)⁻¹ i j) := by
            have hmv := TauCeti.GeneralLinear.pointsMulEquiv_mapValue n
              (localRingAt C ((t : C) * s')).val A_loc
            rw [hA_eq] at hmv
            intro i j
            constructor
            · rw [hmv, ← hs_eq]
              exact mem_localRingAt.mp ((TauCeti.GeneralLinear.pointsMulEquiv n A_loc i j).2)
            · rw [hmv, ← map_inv, ← hs_eq]
              exact mem_localRingAt.mp ((TauCeti.GeneralLinear.pointsMulEquiv n A_loc)⁻¹ i j).2
          rw [Finset.mem_coe, mem_poleSet_iff] at hs
          obtain ⟨i, j, hbad | hbad⟩ := hs
          · exact hbad (hno i j).1
          · exact hbad (hno i j).2
        change (1 : C) ∉ Submodule.span ℚ (poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A_pt) :
          Set C)
        exact fun h1 ↦ ht (Submodule.span_mono hpole_sub h1)
    refine ⟨⟨A_pt, hA_I⟩, hrig, ?_⟩
    let I_TA := coeffGroupHopfIdeal (TauCeti.GeneralLinear.pointsMulEquiv n A_pt)
    have hI_le_TA : I ≤ I_TA := le_coeffGroupHopfIdeal_of_mem
      (by simpa only [MulEquiv.symm_apply_apply] using hA_I)
    have hA_TA : A_pt ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
        (CommAlgCat.of C (RatFunc C)) := by
      simpa only [MulEquiv.symm_apply_apply] using
        mem_quotientPointsSubgroup_coeffGroupHopfIdeal
          (TauCeti.GeneralLinear.pointsMulEquiv n A_pt)
    have hh_TA : h.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
        (CommAlgCat.of C C) := by
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      have hx0 := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hA_TA x hx
      have hx_o2 : A_o2_GL.ofConv x = 0 := Subtype.ext (by
        simpa [A_pt, AlgHom.mapValue_apply] using hx0)
      have hinf := congrArg evalInftyO2 hx_o2
      rw [map_zero] at hinf
      have hpt := congrArg (fun p : WithConv (H_GL →ₐ[C] C) ↦ p.ofConv x) hA_infty
      rw [AlgHom.mapValue_apply] at hpt
      exact hpt.symm.trans hinf
    let g_of : ∀ (j : Fin r) (m : ℕ), WithConv ((H_GL ⧸ I0.toIdeal) →ₐ[C] C) := fun j m ↦
      if hb : isAdd j then evalOneParamGa hb (φ j) (m : C)
      else evalOneParamGm (Bool.eq_false_iff.mpr hb) (φ j)
        (Units.mk0 ((2 : C) ^ m) (pow_ne_zero m (by norm_num)))
    have hg_pow : ∀ (j : Fin r) (m : ℕ), g_of j m = (g_of j 1) ^ m := by
      intro j m
      by_cases hb : isAdd j
      · simp only [g_of, dite_bool_true hb, evalOneParamGa_natCast]
        rw [pow_one]
      · simp only [g_of, dite_bool_false hb]
        rw [← evalOneParamGm_pow]
        congr 1
        ext
        simp
    have hg1_TA : ∀ j : Fin r, BialgHom.mapDomain q_I0 (g_of j 1) ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C) := by
      intro j
      let s' : C := ((j.1 : ℕ) : C) + 1
      have hs'_ne0 : s' ≠ 0 := by
        dsimp only [s']
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1)
      have hs'_notP0 : s' ∉ P0 := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with h0 | hbi
        · exact hs'_ne0 h0
        · rw [Finset.mem_biUnion] at hbi
          obtain ⟨i, _, hi⟩ := hbi
          split_ifs at hi with hadd
          · rw [Multiset.mem_toFinset, Polynomial.mem_roots (interpSingPoly_ne_zero hr i),
              Polynomial.IsRoot, interpSingPoly_eval] at hi
            have hlag : (lagrangePoly C i).eval s' = if j = i then 1 else 0 := by
              simpa [s', eq_comm] using lagrangePoly_eval i j
            rw [hlag] at hi
            split_ifs at hi with hij
            · subst hij
              change s' ^ (r + 1) + s' ^ (r + 1) * 1 = 0 at hi
              rw [mul_one, ← two_mul] at hi
              rcases mul_eq_zero.mp hi with h20 | hs0
              · norm_num at h20
              · exact pow_ne_zero _ hs'_ne0 hs0
            · rw [mul_zero, add_zero] at hi
              exact pow_ne_zero _ hs'_ne0 hi
          · exact Finset.notMem_empty _ hi
      obtain ⟨_, hs'_Q⟩ := hP0_cond hs'_notP0
      let s : C := (t : C) * s'
      let A_loc := A_loc_fn hs'_ne0 hs'_Q
      have hA_eq := hA_loc_eq hs'_ne0 hs'_Q
      have hEv_eq : AlgHom.mapValue (localEvalHom s) A_loc =
          h.1 * BialgHom.mapDomain q_I0 (g_of j 1) := by
        dsimp [A_loc, A_loc_fn]
        rw [map_mul]
        congr 1
        · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          simp [AlgHom.mapValue_apply]
        · have hq_comm : AlgHom.mapValue (localEvalHom s)
              (BialgHom.mapDomain q_I0
                (AlgHom.mapValue (scaleLocal t s')
                  (List.ofFn (F_loc s' hs'_ne0 hs'_Q)).prod)) =
              BialgHom.mapDomain q_I0
                (AlgHom.mapValue (localEvalHom s')
                  (List.ofFn (F_loc s' hs'_ne0 hs'_Q)).prod) := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            simp only [AlgHom.mapValue_apply, AlgHom.comp_apply, BialgHom.mapDomain_apply_apply]
            exact localEvalHom_scaleLocal t s' _
          rw [hq_comm]
          congr 1
          rw [map_list_prod, List.map_ofFn]
          have hF_ev : ∀ i : Fin r,
              AlgHom.mapValue (localEvalHom s') (F_loc s' hs'_ne0 hs'_Q i) =
                if i = j then g_of j 1 else 1 := by
            intro i
            by_cases hb : isAdd i
            · dsimp only [F_loc]
              rw [dite_bool_true hb]
              erw [evalOneParamGa_mapValue hb (φ i)]
              have hev : localEvalHom s' ⟨interpRat C i,
                  mem_localRingAt.mpr (interpRat_hasNoPoleAt_of_ne_zero i hs'_ne0)⟩ =
                  if i = j then (1 : C) else 0 := interpRat_localEval i j
              rw [hev]
              split_ifs with hij
              · subst hij
                dsimp only [g_of]
                rw [dite_bool_true hb, Nat.cast_one]
              · exact evalOneParamGa_zero hb (φ i)
            · dsimp only [F_loc]
              rw [dite_bool_false hb]
              erw [evalOneParamGm_mapValue (Bool.eq_false_iff.mpr hb) (φ i)]
              have hev : localEvalHom s' ⟨1 + interpRat C i, mem_localRingAt.mpr
                  (by rw [one_add_interpRat_eq_div]
                      exact hasNoPoleAt_div _ _ (by simp [pow_ne_zero _ hs'_ne0]))⟩ =
                  1 + if i = j then (1 : C) else 0 := by
                rw [show (⟨1 + interpRat C i, mem_localRingAt.mpr
                    (by rw [one_add_interpRat_eq_div]
                        exact hasNoPoleAt_div _ _ (by simp [pow_ne_zero _ hs'_ne0]))⟩ :
                    localRingAt C s') = 1 + ⟨interpRat C i, mem_localRingAt.mpr
                      (interpRat_hasNoPoleAt_of_ne_zero i hs'_ne0)⟩ by rfl,
                  map_add, map_one]
                exact congrArg (1 + ·) (interpRat_localEval i j)
              split_ifs with hij
              · subst hij
                dsimp only [g_of]
                rw [dite_bool_false hb]
                congr 1
                apply Units.ext
                change localEvalHom s' ⟨1 + interpRat C i, _⟩ = (2 : C) ^ 1
                rw [hev]
                split_ifs <;> [norm_num; contradiction]
              · have hu1 : Units.map (localEvalHom s').toRingHom.toMonoidHom
                    { val := ⟨1 + interpRat C i, mem_localRingAt.mpr
                        (by rw [one_add_interpRat_eq_div]
                            exact hasNoPoleAt_div _ _ (by simp [pow_ne_zero _ hs'_ne0]))⟩
                      inv := ⟨(1 + interpRat C i)⁻¹, mem_localRingAt.mpr
                        (by rw [one_add_interpRat_eq_div, inv_div]
                            exact hasNoPoleAt_div _ _ (hs'_Q i (Bool.eq_false_iff.mpr hb)))⟩
                      val_inv := Subtype.ext (mul_inv_cancel₀
                        (inv_mem_o2Subalgebra_of_one_add (interpRat_isOrderMinusTwo hr i)).1)
                      inv_val := Subtype.ext (inv_mul_cancel₀
                        (inv_mem_o2Subalgebra_of_one_add (interpRat_isOrderMinusTwo hr i)).1) } =
                    1 :=
                  Units.ext (by
                    change localEvalHom s' ⟨1 + interpRat C i, _⟩ = 1
                    rw [hev]
                    split_ifs
                    rw [add_zero])
                rw [hu1, evalOneParamGm_one]
          change (List.ofFn fun i : Fin r ↦
              AlgHom.mapValue (localEvalHom s') (F_loc s' hs'_ne0 hs'_Q i)).prod = g_of j 1
          rw [show (List.ofFn fun i : Fin r ↦
              AlgHom.mapValue (localEvalHom s') (F_loc s' hs'_ne0 hs'_Q i)) =
              List.ofFn (fun i : Fin r ↦ if i = j then g_of j 1 else 1) by
            congr 1; funext i; exact hF_ev i]
          have hlist_prod : ∀ {M : Type u} [Monoid M] {m : ℕ} (j0 : Fin m) (a : M),
              (List.ofFn fun i : Fin m ↦ if i = j0 then a else 1).prod = a := by
            intro M _ m j0 a
            induction m with
            | zero => exact Fin.elim0 j0
            | succ m ih =>
              rw [List.ofFn_succ, List.prod_cons]
              refine Fin.cases ?_ ?_ j0
              · simp only [↓reduceIte, Fin.succ_ne_zero]
                have htail : (List.ofFn fun _ : Fin m ↦ (1 : M)).prod = 1 := by
                  rw [List.ofFn_const, List.prod_replicate, one_pow]
                rw [htail, mul_one]
              · intro k
                rw [ite_eq_right_iff.mpr (fun (h : (0 : Fin (m + 1)) = k.succ) ↦
                  False.elim (Fin.succ_ne_zero k h.symm)), one_mul]
                simp only [Fin.succ_inj]
                exact ih k
          exact hlist_prod j (g_of j 1)
      have hmul_TA : h.1 * BialgHom.mapDomain q_I0 (g_of j 1) ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C) := by
        rw [← hEv_eq, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
        intro x hx
        have hpt := congrArg (fun p : WithConv (H_GL →ₐ[C] RatFunc C) ↦ p.ofConv x) hA_eq
        rw [AlgHom.mapValue_apply] at hpt
        have hx0 := hpt.trans
          ((TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hA_TA x hx)
        have hx_loc : A_loc.ofConv x = 0 := Subtype.ext (by
          simpa [AlgHom.mapValue_apply] using hx0)
        rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, hx_loc, map_zero]
      have h_inv_TA := (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
        (CommAlgCat.of C C)).inv_mem hh_TA
      have hres := (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
        (CommAlgCat.of C C)).mul_mem h_inv_TA hmul_TA
      rwa [← mul_assoc, inv_mul_cancel, one_mul] at hres
    have hI0_le_TA : I_TA ≤ I0 := by
      have hmap_le : I_TA.map q_I0 ≤ TauCeti.CommHopfAlgCat.commonKernelHopfIdeal φ := by
        refine (TauCeti.CommHopfAlgCat.le_commonKernelHopfIdeal_iff φ (I_TA.map q_I0)).mpr ?_
        intro j
        rw [TauCeti.HopfIdeal.map_toIdeal, Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        have hpow_mem : ∀ m : ℕ, BialgHom.mapDomain q_I0 (g_of j m) ∈
            TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C) := by
          intro m
          rw [hg_pow, map_pow]
          exact (TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA
            (CommAlgCat.of C C)).pow_mem (hg1_TA j) m
        have hzero : ∀ m : ℕ, (g_of j m).ofConv (q_I0 x) = 0 := fun m ↦ by
          have h1 := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff
            H_GL I_TA (CommAlgCat.of C C) _).mp (hpow_mem m) x hx
          rw [BialgHom.mapDomain_apply_apply] at h1
          exact h1
        by_cases hb : isAdd j
        · let e := eqToHom (congrArg (oneParamTarget C) hb)
          apply (ConcreteCategory.bijective_of_isIso e).1
          rw [map_zero]
          change ((e.hom ((φ j).hom (q_I0 x)) : SymmetricAlgebra C C)) = 0
          refine eval_ga_zero_of_all_nat_eval _ fun m ↦ ?_
          have hm := hzero m
          dsimp only [g_of] at hm
          rw [dite_bool_true hb] at hm
          dsimp only [evalOneParamGa] at hm
          erw [BialgHom.mapDomain_apply_apply] at hm
          exact hm
        · have hbf : isAdd j = false := Bool.eq_false_iff.mpr hb
          let e := eqToHom (congrArg (oneParamTarget C) hbf)
          apply (ConcreteCategory.bijective_of_isIso e).1
          rw [map_zero]
          change ((e.hom ((φ j).hom (q_I0 x)) : LaurentPolynomial C)) = 0
          refine eval_gm_zero_of_all_pow_two_eval _ fun m ↦ ?_
          have hm := hzero m
          dsimp only [g_of] at hm
          rw [dite_bool_false hb] at hm
          dsimp only [evalOneParamGm] at hm
          erw [BialgHom.mapDomain_apply_apply] at hm
          exact hm
      rw [hker_bot, le_bot_iff] at hmap_le
      rw [TauCeti.HopfIdeal.le_def]
      intro x hx
      have hqx : q_I0 x ∈ (I_TA.map q_I0).toIdeal := by
        rw [TauCeti.HopfIdeal.map_toIdeal]
        exact Ideal.mem_map_of_mem _ hx
      rw [hmap_le, TauCeti.HopfIdeal.bot_toIdeal, Ideal.mem_bot] at hqx
      exact TauCeti.HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqx)
    have hI0_sub : ∀ g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I0 (CommAlgCat.of C C),
        g.1 ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup H_GL I_TA (CommAlgCat.of C C) := by
      intro g
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      exact (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp g.2 x
        (TauCeti.HopfIdeal.mem_toIdeal.mpr (hI0_le_TA (TauCeti.HopfIdeal.mem_toIdeal.mp hx)))
    exact coeffGroup_eq_of_componentGen I I_TA hI_le_TA h hh_TA hgen (Or.inr hI0_sub)

end MainTheorem

end

end Papers.arxiv_2611_11397
