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
public import Mathlib.LinearAlgebra.Semisimple
public import Papers.arxiv_2611_11397.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Papers.arxiv_2611_11397.Rigidity
import Papers.arxiv_2611_11397.RigidityThm
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule

/-!
# Scalar Coboundary Resonance and Constant Gauges (Section 4.8)

This module formalizes Section 4.8 of Ruyong Feng's
*Inverse problem in difference Galois theory*:
- **Lemma 4.1** (`\label{result_original_9_1}`): For any nonconstant $f \in C(x)^*$, the finite
  zero--pole support of $\sigma(f)/f$ contains two distinct points differing by a positive integer;
- **Constant-gauge consequence** (`\label{sub_original_9_5}`): If $A \in \mathrm{GL}_n(C(x))$
  satisfies the rigidity hypothesis (`IsRigidityHypothesis ⊥ A`) and $A = \sigma(P) D P^{-1}$ for
  some $P \in \mathrm{GL}_n(C(x))$ and constant semisimple $D \in \mathrm{GL}_n(C)$, then $P$ is
  constant ($P \in \mathrm{GL}_n(C)$).
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv
open scoped Matrix TensorProduct

private def cgDiagonal {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → Kˣ) : Matrix.GeneralLinearGroup (Fin n) K :=
  ⟨Matrix.diagonal (fun i ↦ (d i : K)), Matrix.diagonal (fun i ↦ (((d i)⁻¹ : Kˣ) : K)),
    by ext i j; rw [Matrix.diagonal_mul_diagonal]; simp,
    by ext i j; rw [Matrix.diagonal_mul_diagonal]; simp⟩

private lemma cgDiagonal_coe {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → Kˣ) :
    (cgDiagonal d : Matrix (Fin n) (Fin n) K) = Matrix.diagonal (fun i ↦ (d i : K)) :=
  rfl

private lemma cg_orderAt_one {C : Type*} [Field C] (s : C) :
    orderAt s (1 : RatFunc C) = 0 := by
  rw [orderAt_of_ne_zero s (one_ne_zero)]
  simp

private lemma cg_hasNoPoleAt_sum {C : Type*} [Field C] {ι : Type*} (s : C)
    (t : Finset ι) (f : ι → RatFunc C) (hf : ∀ i ∈ t, HasNoPoleAt s (f i)) :
    HasNoPoleAt s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasNoPoleAt_add (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma cg_orderAt_inv {C : Type*} [Field C] (s : C) (f : RatFunc C) (hf : f ≠ 0) :
    orderAt s f⁻¹ = -orderAt s f := by
  have h1 : orderAt s (f * f⁻¹) = orderAt s (1 : RatFunc C) := by rw [mul_inv_cancel₀ hf]
  rw [orderAt_mul, cg_orderAt_one] at h1
  have hzf : orderAt s f ≠ ⊤ := by rw [orderAt_of_ne_zero s hf]; exact WithTop.coe_ne_top
  have hwf : orderAt s f⁻¹ ≠ ⊤ := by
    rw [orderAt_of_ne_zero s (inv_ne_zero hf)]; exact WithTop.coe_ne_top
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hzf
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hwf
  rw [← hz, ← hw] at h1 ⊢
  change ((z + w : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) at h1
  rw [WithTop.coe_eq_coe] at h1
  change ((w : ℤ) : WithTop ℤ) = ((-z : ℤ) : WithTop ℤ)
  rw [WithTop.coe_eq_coe]
  omega

private lemma cg_orderAt_div {C : Type*} [Field C] (s : C) (f g : RatFunc C)
    (_hf : f ≠ 0) (hg : g ≠ 0) :
    orderAt s (f / g) = orderAt s f - orderAt s g := by
  rw [div_eq_mul_inv, orderAt_mul, cg_orderAt_inv s g hg, sub_eq_add_neg]

private lemma cg_pointsAction_equivFun {C : Type u} [Field C] {n m : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    {V : Type u} [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (b : Module.Basis (Fin m) C V) {S : CommAlgCat.{u} C}
    (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I S) (z : S ⊗[C] V) :
    (b.baseChange S).equivFun (TauCeti.Comodule.pointsAction V (liftSubgroupPoint I g) z) =
      Matrix.mulVec (repMatrix I b g : Matrix (Fin m) (Fin m) S)
        ((b.baseChange S).equivFun z) := by
  let e : (S ⊗[C] V) ≃ₗ[S] (Fin m → S) := (b.baseChange S).equivFun
  have hlin :
      e.toLinearMap ∘ₗ (TauCeti.Comodule.pointsAction V (liftSubgroupPoint I g)).toLinearMap =
      Matrix.toLin' (repMatrix I b g : Matrix (Fin m) (Fin m) S) ∘ₗ e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.baseChange_apply, TauCeti.Comodule.pointsAction_toLinearMap,
      TauCeti.Comodule.endOfPoint_tmul, one_smul,
      TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix b j, map_sum,
      LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul]
    ext i
    simp only [e, Module.Basis.equivFun_apply, Finset.sum_apply,
      Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self, Finsupp.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, coe_repMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq, mul_one]
  exact LinearMap.congr_fun hlin z

private lemma cg_shiftTensor_equivFun {C : Type*} [Field C] {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module C V] (b : Module.Basis (Fin m) C V)
    (z : RatFunc C ⊗[C] V) (i : Fin m) :
    (b.baseChange (RatFunc C)).equivFun (shiftTensor C V z) i =
      shiftHom C ((b.baseChange (RatFunc C)).equivFun z i) := by
  have hz := ((b.baseChange (RatFunc C)).sum_equivFun z).symm
  conv_lhs => rw [hz]
  simp only [map_sum, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, shiftTensor_tmul, shiftHom_apply, Module.Basis.equivFun_apply, Finset.sum_apply,
    Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self, Finsupp.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma shiftEquiv_rootMultiplicity {C : Type*} [Field C]
    (p : Polynomial C) (a : C) :
    (Polynomial.shiftEquiv C p).rootMultiplicity a = p.rootMultiplicity (a + 1) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hp' : Polynomial.shiftEquiv C p ≠ 0 := fun h0 ↦
    hp ((Polynomial.shiftEquiv C).injective (by simpa using h0))
  refine le_antisymm ?_ ?_
  · rw [Polynomial.le_rootMultiplicity_iff hp]
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd (Polynomial.shiftEquiv C p) a
    have hq' := congrArg (Polynomial.shiftEquiv C).symm hq
    rw [(Polynomial.shiftEquiv C).symm_apply_apply p, map_mul, map_pow, map_sub,
      Polynomial.shiftEquiv_symm_X, Polynomial.shiftEquiv_symm_C, sub_sub,
      add_comm (1 : Polynomial C) (Polynomial.C a), ← Polynomial.C_1, ← map_add] at hq'
    exact ⟨(Polynomial.shiftEquiv C).symm q, hq'⟩
  · rw [Polynomial.le_rootMultiplicity_iff hp']
    obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p (a + 1)
    have hq' := congrArg (Polynomial.shiftEquiv C) hq
    rw [map_mul, map_pow, map_sub, Polynomial.shiftEquiv_X, Polynomial.shiftEquiv_C] at hq'
    exact ⟨Polynomial.shiftEquiv C q, by simpa [add_sub_add_right_eq_sub] using hq'⟩

private lemma orderAt_shiftHom {C : Type*} [Field C] (a : C) (f : RatFunc C) :
    orderAt a (shiftHom C f) = orderAt (a + 1) f := by
  by_cases hf : f = 0
  · subst hf; simp
  have hp0 : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hq0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hnum_ne : algebraMap (Polynomial C) (RatFunc C) f.num ≠ 0 := RatFunc.algebraMap_ne_zero hp0
  have hden_ne : algebraMap (Polynomial C) (RatFunc C) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hq0
  have hsh_num_ne : algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C f.num) ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h0 ↦
      hp0 ((Polynomial.shiftEquiv C).injective (by simpa using h0))
  have hsh_den_ne :
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C f.denom) ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h0 ↦
      hq0 ((Polynomial.shiftEquiv C).injective (by simpa using h0))
  have hfd : f = algebraMap (Polynomial C) (RatFunc C) f.num /
      algebraMap (Polynomial C) (RatFunc C) f.denom := (RatFunc.num_div_denom f).symm
  conv_lhs => rw [hfd]
  conv_rhs => rw [hfd]
  rw [map_div₀, shiftHom_algebraMap, shiftHom_algebraMap,
    cg_orderAt_div a _ _ hsh_num_ne hsh_den_ne, cg_orderAt_div (a + 1) _ _ hnum_ne hden_ne,
    orderAt_of_ne_zero a hsh_num_ne, orderAt_of_ne_zero a hsh_den_ne,
    orderAt_of_ne_zero (a + 1) hnum_ne, orderAt_of_ne_zero (a + 1) hden_ne]
  have hr1 : ∀ x : C, (1 : Polynomial C).rootMultiplicity x = 0 := fun x ↦
    Polynomial.rootMultiplicity_eq_zero (by simp)
  simp only [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, hr1, Nat.cast_zero, sub_zero,
    shiftEquiv_rootMultiplicity]

/-- **Lemma 4.1** (`\label{result_original_9_1}`): If $f \in C(x)^*$ is nonconstant, then the
finite zero--pole support of $\sigma(f)/f$ contains two distinct points differing by a positive
integer. -/
theorem lemma_4_1_scalar_coboundary_resonance {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {f : RatFunc C} (hf0 : f ≠ 0) (hf_nc : f ∉ Set.range (RatFunc.C : C → RatFunc C)) :
    ∃ (a b : C) (k : ℕ), 0 < k ∧ b = a + (k : C) ∧
      orderAt a (shiftHom C f / f) ≠ 0 ∧ orderAt b (shiftHom C f / f) ≠ 0 := by
  classical
  have hs₀ : ∃ s₀ : C, orderAt s₀ f ≠ 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨γ, k, _, hfac⟩ := factor_of_orderAt_eq_zero hf0 ∅ (fun s _ ↦ hnone s)
    apply hf_nc
    refine ⟨γ, ?_⟩
    simpa using hfac.symm
  obtain ⟨s₀, hs₀_ne⟩ := hs₀
  let S : Finset C := f.num.roots.toFinset ∪ f.denom.roots.toFinset
  have hS_sub : ∀ s : C, orderAt s f ≠ 0 → s ∈ S := by
    intro s hs
    rw [orderAt_of_ne_zero s hf0] at hs
    have hdiff : (f.num.rootMultiplicity s : ℤ) ≠ (f.denom.rootMultiplicity s : ℤ) := by
      intro heq
      apply hs
      rw [heq, sub_self, WithTop.coe_zero]
    have hpos : 0 < f.num.rootMultiplicity s ∨ 0 < f.denom.rootMultiplicity s := by
      omega
    dsimp only [S]
    rw [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset]
    rcases hpos with h1 | h2
    · left
      rw [Polynomial.mem_roots (RatFunc.num_ne_zero hf0)]
      exact Polynomial.dvd_iff_isRoot.mp
        (pow_one (Polynomial.X - Polynomial.C s) ▸
          (Polynomial.le_rootMultiplicity_iff (RatFunc.num_ne_zero hf0)).mp h1)
    · right
      rw [Polynomial.mem_roots (RatFunc.denom_ne_zero f)]
      exact Polynomial.dvd_iff_isRoot.mp
        (pow_one (Polynomial.X - Polynomial.C s) ▸
          (Polynomial.le_rootMultiplicity_iff (RatFunc.denom_ne_zero f)).mp h2)
  have hinj : Function.Injective (fun k : ℤ ↦ s₀ + (k : C)) := fun k₁ k₂ hk ↦
    Int.cast_injective (add_left_cancel hk)
  let K_all : Finset ℤ := S.preimage (fun k : ℤ ↦ s₀ + (k : C)) (hinj.injOn)
  let K : Finset ℤ := K_all.filter fun k ↦ orderAt (s₀ + (k : C)) f ≠ 0
  have h0_mem : (0 : ℤ) ∈ K := by
    rw [Finset.mem_filter, Finset.mem_preimage]
    refine ⟨hS_sub (s₀ + ((0 : ℤ) : C)) (by simpa using hs₀_ne), by simpa using hs₀_ne⟩
  have hKne : K.Nonempty := ⟨0, h0_mem⟩
  let m : ℤ := K.min' hKne
  let M : ℤ := K.max' hKne
  have hm_le_M : m ≤ M := Finset.min'_le K M (Finset.max'_mem K hKne)
  have hm_mem : orderAt (s₀ + (m : C)) f ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem K hKne)).2
  have hM_mem : orderAt (s₀ + (M : C)) f ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem K hKne)).2
  have hm1_zero : orderAt (s₀ + ((m - 1 : ℤ) : C)) f = 0 := by
    by_contra hne
    have hmem : m - 1 ∈ K := by
      rw [Finset.mem_filter, Finset.mem_preimage]
      exact ⟨hS_sub _ hne, hne⟩
    have := Finset.min'_le K (m - 1) hmem
    omega
  have hM1_zero : orderAt (s₀ + ((M + 1 : ℤ) : C)) f = 0 := by
    by_contra hne
    have hmem : M + 1 ∈ K := by
      rw [Finset.mem_filter, Finset.mem_preimage]
      exact ⟨hS_sub _ hne, hne⟩
    have := Finset.le_max' K (M + 1) hmem
    omega
  let a : C := s₀ + ((m - 1 : ℤ) : C)
  let b : C := s₀ + (M : C)
  let k : ℕ := (M - (m - 1)).toNat
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hb_eq : b = a + (k : C) := by
    dsimp [a, b, k]
    have hcast : ((M - (m - 1)).toNat : ℤ) = M - (m - 1) := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, hcast]
    push_cast
    ring
  have hsh_ne : shiftHom C f ≠ 0 := (map_ne_zero (shiftHom C)).mpr hf0
  have ha_ord : orderAt a (shiftHom C f / f) ≠ 0 := by
    rw [cg_orderAt_div a _ _ hsh_ne hf0, orderAt_shiftHom,
      show a + 1 = s₀ + (m : C) by dsimp [a]; push_cast; ring, hm1_zero, sub_zero]
    exact hm_mem
  have hb_ord : orderAt b (shiftHom C f / f) ≠ 0 := by
    rw [cg_orderAt_div b _ _ hsh_ne hf0, orderAt_shiftHom,
      show b + 1 = s₀ + ((M + 1 : ℤ) : C) by dsimp [b]; push_cast; ring, hM1_zero, zero_sub]
    intro hneg0
    apply hM_mem
    have hzb : orderAt b f ≠ ⊤ := by rw [orderAt_of_ne_zero b hf0]; exact WithTop.coe_ne_top
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hzb
    rw [← hz] at hneg0 ⊢
    change ((-z : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) at hneg0
    rw [WithTop.coe_eq_coe] at hneg0
    change (z : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
    rw [WithTop.coe_eq_coe]
    omega
  exact ⟨a, b, k, hk_pos, hb_eq, ha_ord, hb_ord⟩

private lemma exists_eigenvector_basis {C : Type*} [Field C] [IsAlgClosed C] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) C) (hss : Module.End.IsSemisimple (Matrix.toLin' D)) :
    ∃ (w : Fin n → (Fin n → C)) (μ : Fin n → C),
      LinearIndependent C w ∧ Submodule.span C (Set.range w) = ⊤ ∧
      ∀ j, D *ᵥ w j = μ j • w j := by
  classical
  let f : Module.End C (Fin n → C) := Matrix.toLin' D
  let S : Set (Fin n → C) := ⋃ μ : C, (f.eigenspace μ : Set (Fin n → C))
  have hspanS : Submodule.span C S = ⊤ := by
    rw [eq_top_iff, ← hss.iSup_eigenspace_eq_top, iSup_le_iff]
    intro μ x hx
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨μ, hx⟩)
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ := _root_.exists_linearIndependent C S
  rw [hspanS] at hb_span
  have hfin : b.Finite := hb_ind.finite
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b = n := by
    have hfr := Module.finrank_eq_card_basis
      (Module.Basis.mk hb_ind (le_of_eq (by simpa [Subtype.range_coe_subtype] using hb_span.symm)))
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let e : Fin n ≃ b := (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin b).symm
  let w : Fin n → (Fin n → C) := fun j ↦ (e j).1
  have hw_ind : LinearIndependent C w := hb_ind.comp (fun j ↦ (e j : b)) e.injective
  have hw_span : Submodule.span C (Set.range w) = ⊤ := by
    have hrange : Set.range w = b := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact (e j).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [w]⟩
    rw [hrange]
    exact hb_span
  have hw_eig : ∀ j, ∃ μ : C, D *ᵥ w j = μ • w j := fun j ↦ by
    have hmem : w j ∈ S := hb_sub (e j).2
    rw [Set.mem_iUnion] at hmem
    obtain ⟨μ, hμ⟩ := hmem
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hμ
    exact ⟨μ, hμ⟩
  choose μ hμ using hw_eig
  exact ⟨w, μ, hw_ind, hw_span, hμ⟩

/-- **§4.8** (`\label{sub_original_9_5}`): Suppose $A \in \mathrm{GL}_n(C(x))$ satisfies the
rigidity hypothesis (`IsRigidityHypothesis ⊥ A`) and $A = \sigma(P) D P^{-1}$ for some
$P \in \mathrm{GL}_n(C(x))$ and constant semisimple $D \in \mathrm{GL}_n(C)$. Then $P$ is constant
($P \in \mathrm{GL}_n(C)$). -/
theorem constant_gauge_of_rigidity_to_semisimple {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] {n : ℕ}
    (A_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
      (⊥ : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
      (CommAlgCat.of C (RatFunc C)))
    (hrig : IsRigidityHypothesis (⊥ : TauCeti.HopfIdeal C
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)) A_pt)
    (P : Matrix.GeneralLinearGroup (Fin n) (RatFunc C))
    (D : Matrix.GeneralLinearGroup (Fin n) C)
    (hD_ss : Module.End.IsSemisimple (Matrix.toLin' (D : Matrix (Fin n) (Fin n) C)))
    (hA_eq : TauCeti.GeneralLinear.pointsMulEquiv n A_pt.1 =
      P.map (shiftHom C) * D.map RatFunc.C * P⁻¹) :
    ∃ P₀ : Matrix.GeneralLinearGroup (Fin n) C, P = P₀.map RatFunc.C := by
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C n
  let _ : TauCeti.Comodule C (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal) (Fin n → C) :=
    TauCeti.GeneralLinear.corestrictStandardComodule C n
      (_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
  let b := Pi.basisFun C (Fin n)
  let e : (RatFunc C ⊗[C] (Fin n → C)) ≃ₗ[RatFunc C] (Fin n → RatFunc C) :=
    (b.baseChange (RatFunc C)).equivFun
  let A := TauCeti.GeneralLinear.pointsMulEquiv n A_pt.1
  have hA_rep : repMatrix (⊥ : TauCeti.HopfIdeal C H) b A_pt = A := by
    let _ : TauCeti.Comodule C H (Fin n → C) := TauCeti.GeneralLinear.standardComodule C n
    apply Units.ext
    ext i j
    rw [coe_repMatrix_apply, TauCeti.Comodule.coefficientMatrix_corestrict,
      TauCeti.GeneralLinear.coefficientMatrix_basisFun, Matrix.map_apply]
    have hpt : (liftSubgroupPoint ⊥ A_pt).ofConv
        ((_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
          (TauCeti.GeneralLinear.genericMatrix C n i j)) =
        A_pt.1.ofConv (TauCeti.GeneralLinear.genericMatrix C n i j) := by
      have hq := congrArg (fun p : WithConv (H →ₐ[C] (CommAlgCat.of C (RatFunc C))) ↦
          p.ofConv (TauCeti.GeneralLinear.genericMatrix C n i j))
        (quotientPointsHom_liftSubgroupPoint ⊥ A_pt)
      erw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
        AlgHom.comp_apply] at hq
      exact hq
    change (liftSubgroupPoint ⊥ A_pt).ofConv
        ((_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
          (TauCeti.GeneralLinear.genericMatrix C n i j)) = _
    rw [hpt]
    simp only [A, TauCeti.GeneralLinear.pointsMulEquiv_apply,
      TauCeti.GeneralLinear.pointToGeneralLinear_apply,
      TauCeti.GeneralLinear.genericMatrix_apply]
  obtain ⟨w, μ, hw_ind, hw_span, hμ⟩ :=
    exists_eigenvector_basis (D : Matrix (Fin n) (Fin n) C) hD_ss
  have hμ_ne : ∀ j, μ j ≠ 0 := fun j h0 ↦ by
    have hw0 := hμ j
    rw [h0, zero_smul] at hw0
    have hmul := congrArg (((D⁻¹ : Matrix.GeneralLinearGroup (Fin n) C) :
      Matrix (Fin n) (Fin n) C) *ᵥ ·) hw0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hw_ind.ne_zero j hmul
  have hcol : ∀ j : Fin n, ∃ (q : Fin n → C) (f : RatFunc C),
      q ≠ 0 ∧ f ≠ 0 ∧
      (P : Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ (RatFunc.C ∘ w j) =
        f • (RatFunc.C ∘ q) := by
    intro j
    let vK : Fin n → RatFunc C := (P : Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ (RatFunc.C ∘ w j)
    have hvK_ne : vK ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
        Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have hidx : ∃ i, w j i ≠ 0 := Function.ne_iff.mp (hw_ind.ne_zero j)
      obtain ⟨i, hi⟩ := hidx
      exact hi (RatFunc.C_injective (by simpa using congrFun h1 i))
    let v : RatFunc C ⊗[C] (Fin n → C) := e.symm vK
    let L : Submodule (RatFunc C) (RatFunc C ⊗[C] (Fin n → C)) := (RatFunc C) ∙ v
    have hinv : ∀ z ∈ L,
        (TauCeti.Comodule.pointsAction (Fin n → C) (liftSubgroupPoint ⊥ A_pt)).symm
          (shiftTensor C (Fin n → C) z) ∈ L := by
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      have hshift_vK : (fun i ↦ shiftHom C (vK i)) =
          RatFunc.C (μ j)⁻¹ • ((A : Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ vK) := by
        have h1 : (fun i ↦ shiftHom C (vK i)) =
            (P.map (shiftHom C) : Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ (RatFunc.C ∘ w j) := by
          ext i
          simp only [vK, Matrix.mulVec, dotProduct, map_sum, map_mul, Function.comp_apply,
            shiftHom_C, Matrix.GeneralLinearGroup.map_apply]
        have h2 : (D : Matrix (Fin n) (Fin n) C).map RatFunc.C *ᵥ (RatFunc.C ∘ w j) =
            RatFunc.C (μ j) • (RatFunc.C ∘ w j) := by
          ext i
          have hi := congrArg RatFunc.C (congrFun (hμ j) i)
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            map_sum, map_mul] at hi
          simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
            Pi.smul_apply, smul_eq_mul, ← RatFunc.algebraMap_eq_C] using hi
        have h3 : ((D⁻¹ : Matrix.GeneralLinearGroup (Fin n) C).map RatFunc.C :
              Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ (RatFunc.C ∘ w j) =
            RatFunc.C (μ j)⁻¹ • (RatFunc.C ∘ w j) := by
          have hmul := congrArg
            (((D⁻¹ : Matrix.GeneralLinearGroup (Fin n) C).map RatFunc.C :
              Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ ·) h2
          have hDcoe : ((D : Matrix (Fin n) (Fin n) C).map RatFunc.C) =
              ((D.map RatFunc.C : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
                Matrix (Fin n) (Fin n) (RatFunc C)) := rfl
          rw [hDcoe, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel,
            map_one, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
          have hmul' : RatFunc.C (μ j)⁻¹ • (RatFunc.C ∘ w j) =
              RatFunc.C (μ j)⁻¹ • (RatFunc.C (μ j) •
                (((D⁻¹ : Matrix.GeneralLinearGroup (Fin n) C).map RatFunc.C :
                  Matrix (Fin n) (Fin n) (RatFunc C)) *ᵥ (RatFunc.C ∘ w j))) :=
            congrArg (RatFunc.C (μ j)⁻¹ • ·) hmul
          rw [smul_smul, ← RatFunc.algebraMap_eq_C, ← RingHom.map_mul,
            inv_mul_cancel₀ (hμ_ne j), map_one, one_smul] at hmul'
          exact hmul'.symm
        have h4 : (P.map (shiftHom C) : Matrix (Fin n) (Fin n) (RatFunc C)) =
            (A : Matrix (Fin n) (Fin n) (RatFunc C)) *
              (P : Matrix (Fin n) (Fin n) (RatFunc C)) *
              (D⁻¹.map RatFunc.C : Matrix (Fin n) (Fin n) (RatFunc C)) := by
          have hA' : A = P.map (shiftHom C) * D.map RatFunc.C * P⁻¹ := hA_eq
          have hPsh_eq : P.map (shiftHom C) = A * P * D⁻¹.map RatFunc.C := by
            rw [hA', map_inv]
            group
          exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (RatFunc C) ↦
            (M : Matrix (Fin n) (Fin n) (RatFunc C))) hPsh_eq
        rw [h1, h4, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
      have hsv : shiftTensor C (Fin n → C) v =
          RatFunc.C (μ j)⁻¹ •
            TauCeti.Comodule.pointsAction (Fin n → C) (liftSubgroupPoint ⊥ A_pt) v := by
        apply e.injective
        rw [map_smul, cg_pointsAction_equivFun ⊥ b A_pt, hA_rep]
        ext i
        have hsh_i := cg_shiftTensor_equivFun b v i
        have hev : (b.baseChange (RatFunc C)).equivFun v = vK := e.apply_symm_apply vK
        rw [hsh_i, hev]
        exact congrFun hshift_vK i
      have hsh_r : shiftTensor C (Fin n → C) (r • v) =
          shiftAut C r • shiftTensor C (Fin n → C) v := by
        induction v using TensorProduct.inductionOn with
        | tmul a x =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, shiftTensor_tmul, shiftTensor_tmul,
            map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add x y hx hy =>
          rw [smul_add, map_add, hx, hy, map_add, smul_add]
      rw [hsh_r, hsv, smul_comm, map_smul, map_smul, LinearEquiv.symm_apply_apply]
      exact Submodule.smul_mem L _
        (Submodule.smul_mem L _ (Submodule.mem_span_singleton_self (R := RatFunc C) v))
    have hL_inv : IsRationalDifferenceInvariantLine (⊥ : TauCeti.HopfIdeal C H) A_pt
        (Fin n → C) L := by
      rw [isRationalDifferenceInvariantLine_iff]
      refine ⟨finrank_span_singleton
        (fun hv0 ↦ hvK_ne (by simpa [v] using congrArg e hv0)), hinv⟩
    obtain ⟨L₀, hL₀_dim, hL_eq⟩ := rigidity (⊥ : TauCeti.HopfIdeal C H) A_pt hrig (Fin n → C) L
      hL_inv
    have hL₀_ne : L₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL₀_dim; omega
    obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₀_ne
    have hv_in : v ∈ Submodule.baseChange (RatFunc C) L₀ :=
      hL_eq ▸ Submodule.mem_span_singleton_self v
    have hbase_span :
        Submodule.baseChange (RatFunc C) L₀ = RatFunc C ∙ ((1 : RatFunc C) ⊗ₜ[C] q) := by
      have hL0_eq : L₀ = C ∙ q := by
        have hle : C ∙ q ≤ L₀ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        exact (Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_singleton hq_ne, hL₀_dim])).symm
      rw [hL0_eq, Submodule.baseChange_span, Set.image_singleton]; rfl
    rw [hbase_span, Submodule.mem_span_singleton] at hv_in
    obtain ⟨f, hf⟩ := hv_in
    have hf0 : f ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hf
      exact hvK_ne (by simpa [v] using congrArg e hf.symm)
    refine ⟨q, f, hq_ne, hf0, ?_⟩
    have heq := congrArg e hf.symm
    rw [e.apply_symm_apply, map_smul] at heq
    ext i
    have hi := congrFun heq i
    simpa [e, b, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Pi.basisFun_repr, Algebra.smul_def, mul_one, RatFunc.algebraMap_eq_C] using hi
  choose q f hq_ne hf_ne hcol_eq using hcol
  let S_mat : Matrix (Fin n) (Fin n) C := Matrix.of fun i j ↦ w j i
  let Q_mat : Matrix (Fin n) (Fin n) C := Matrix.of fun i j ↦ q j i
  have hS_unit : IsUnit S_mat.det := by
    let bw := Module.Basis.mk hw_ind (le_of_eq hw_span.symm)
    have hbw_eq : S_mat = (Pi.basisFun C (Fin n)).toMatrix bw := by
      ext i j; simp [S_mat, bw, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hbw_eq]
    exact ⟨⟨((Pi.basisFun C (Fin n)).toMatrix bw).det,
        (bw.toMatrix (Pi.basisFun C (Fin n))).det,
        by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one],
        by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩, rfl⟩
  let S_gl : Matrix.GeneralLinearGroup (Fin n) C := Matrix.GeneralLinearGroup.mk'' S_mat hS_unit
  have hPS_eq : (P : Matrix (Fin n) (Fin n) (RatFunc C)) * (S_gl.map RatFunc.C :
      Matrix (Fin n) (Fin n) (RatFunc C)) =
      Q_mat.map RatFunc.C * Matrix.diagonal f := by
    ext i j
    have hij := congrFun (hcol_eq j) i
    simpa [S_gl, S_mat, Q_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      mul_comm] using hij
  have hQ_unit : IsUnit Q_mat.det := by
    have hdet := congrArg Matrix.det hPS_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hQdet : (Q_mat.map RatFunc.C).det = RatFunc.C Q_mat.det := by
      simpa using (RatFunc.C.map_det Q_mat).symm
    rw [hQdet] at hdet
    have hLHS_ne : (P : Matrix (Fin n) (Fin n) (RatFunc C)).det *
        (S_gl.map RatFunc.C : Matrix (Fin n) (Fin n) (RatFunc C)).det ≠ 0 :=
      mul_ne_zero (Matrix.isUnits_det_units P).ne_zero
        (Matrix.isUnits_det_units (S_gl.map RatFunc.C)).ne_zero
    have hQ_ne : RatFunc.C Q_mat.det ≠ 0 := fun h0 ↦
      hLHS_ne (by rw [hdet, h0, zero_mul])
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ hQ_ne (by simp [h0])
  let Q_gl : Matrix.GeneralLinearGroup (Fin n) C := Matrix.GeneralLinearGroup.mk'' Q_mat hQ_unit
  let f_gl : Matrix.GeneralLinearGroup (Fin n) (RatFunc C) :=
    cgDiagonal (fun m ↦ Units.mk0 (f m) (hf_ne m))
  let μ_gl : Matrix.GeneralLinearGroup (Fin n) C :=
    cgDiagonal (fun m ↦ Units.mk0 (μ m) (hμ_ne m))
  have hPS_gl : P * S_gl.map RatFunc.C = Q_gl.map RatFunc.C * f_gl := by
    apply Units.ext
    simpa [Q_gl, f_gl, cgDiagonal_coe] using hPS_eq
  have hP_gl : P = Q_gl.map RatFunc.C * f_gl * S_gl⁻¹.map RatFunc.C := by
    rw [map_inv]
    calc P = P * S_gl.map RatFunc.C * (S_gl.map RatFunc.C)⁻¹ := by group
      _ = Q_gl.map RatFunc.C * f_gl * (S_gl.map RatFunc.C)⁻¹ := by rw [hPS_gl]
  have hSDS : S_gl⁻¹ * D * S_gl = μ_gl := by
    apply eq_of_mul_inv_eq_one
    have hDS : (D : Matrix (Fin n) (Fin n) C) * S_mat = S_mat * Matrix.diagonal μ := by
      ext i j
      have hij := congrFun (hμ j) i
      simpa [S_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm]
        using hij
    have hDS_gl : D * S_gl = S_gl * μ_gl := by
      apply Units.ext
      simpa [S_gl, μ_gl, cgDiagonal_coe] using hDS
    calc S_gl⁻¹ * D * S_gl * μ_gl⁻¹ = S_gl⁻¹ * (D * S_gl) * μ_gl⁻¹ := by group
      _ = S_gl⁻¹ * (S_gl * μ_gl) * μ_gl⁻¹ := by rw [hDS_gl]
      _ = 1 := by group
  have hQ_const_map : (Q_gl.map RatFunc.C).map (shiftHom C) = Q_gl.map RatFunc.C := by
    apply Units.ext; ext i j
    simp only [Matrix.GeneralLinearGroup.map_apply, shiftHom_C]
  have hSinv_const_map : (S_gl⁻¹.map RatFunc.C).map (shiftHom C) = S_gl⁻¹.map RatFunc.C := by
    apply Units.ext; ext i j
    simp only [Matrix.GeneralLinearGroup.map_apply, shiftHom_C]
  have hQinvAQ_gl : Q_gl⁻¹.map RatFunc.C * A * Q_gl.map RatFunc.C =
      f_gl.map (shiftHom C) * μ_gl.map RatFunc.C * f_gl⁻¹ := by
    have hPsh : P.map (shiftHom C) =
        Q_gl.map RatFunc.C * f_gl.map (shiftHom C) * S_gl⁻¹.map RatFunc.C := by
      rw [hP_gl, map_mul, map_mul, hQ_const_map, hSinv_const_map]
    have hPinv : P⁻¹ = S_gl.map RatFunc.C * f_gl⁻¹ * Q_gl⁻¹.map RatFunc.C := by
      rw [hP_gl, mul_inv_rev, mul_inv_rev, ← map_inv, inv_inv, map_inv]
      group
    dsimp only [A]
    rw [hA_eq, hPsh, hPinv]
    calc Q_gl⁻¹.map RatFunc.C *
          (Q_gl.map RatFunc.C * f_gl.map (shiftHom C) * S_gl⁻¹.map RatFunc.C *
            D.map RatFunc.C * (S_gl.map RatFunc.C * f_gl⁻¹ * Q_gl⁻¹.map RatFunc.C)) *
          Q_gl.map RatFunc.C
      _ = (Q_gl⁻¹.map RatFunc.C * Q_gl.map RatFunc.C) * f_gl.map (shiftHom C) *
            ((S_gl⁻¹ * D * S_gl).map RatFunc.C) * f_gl⁻¹ *
            (Q_gl⁻¹.map RatFunc.C * Q_gl.map RatFunc.C) := by
          simp only [map_mul]; group
      _ = f_gl.map (shiftHom C) * μ_gl.map RatFunc.C * f_gl⁻¹ := by
          rw [← map_mul, inv_mul_cancel, map_one, one_mul, mul_one, hSDS]
  have hdiag_entry : ∀ m : Fin n,
      ((Q_gl⁻¹.map RatFunc.C * A * Q_gl.map RatFunc.C :
          Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
        Matrix (Fin n) (Fin n) (RatFunc C)) m m =
        RatFunc.C (μ m) * (shiftHom C (f m) / f m) := by
    intro m
    rw [hQinvAQ_gl]
    have hfinv : (f_gl⁻¹ : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) =
        cgDiagonal (fun k ↦ (Units.mk0 (f k) (hf_ne k))⁻¹) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      apply Units.ext
      ext a b
      rw [Units.val_mul, Units.val_one]
      by_cases hab : a = b
      · subst hab; simp [f_gl, cgDiagonal_coe, inv_mul_cancel₀ (hf_ne a)]
      · simp [f_gl, cgDiagonal_coe, hab]
    rw [hfinv, Units.val_mul, Units.val_mul]
    simp only [f_gl, μ_gl, cgDiagonal_coe, Matrix.GeneralLinearGroup.map_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [hx]) (by simp),
      Finset.sum_eq_single m (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [↓reduceIte]
    rw [div_eq_mul_inv]
    ring
  have hdiag_inv_entry : ∀ m : Fin n,
      ((Q_gl⁻¹.map RatFunc.C * A⁻¹ * Q_gl.map RatFunc.C :
          Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) :
        Matrix (Fin n) (Fin n) (RatFunc C)) m m =
        (RatFunc.C (μ m) * (shiftHom C (f m) / f m))⁻¹ := by
    intro m
    have hinv_eq : Q_gl⁻¹.map RatFunc.C * A⁻¹ * Q_gl.map RatFunc.C =
        (Q_gl⁻¹.map RatFunc.C * A * Q_gl.map RatFunc.C)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, map_inv, inv_inv, ← map_inv]
      group
    rw [hinv_eq, hQinvAQ_gl, mul_inv_rev, mul_inv_rev, inv_inv]
    have hfinv : (f_gl.map (shiftHom C))⁻¹ =
        cgDiagonal (fun k ↦ Units.mk0 (shiftHom C (f k))⁻¹
          (inv_ne_zero ((map_ne_zero (shiftHom C)).mpr (hf_ne k)))) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      apply Units.ext
      ext a b
      rw [Units.val_mul, Units.val_one]
      by_cases hab : a = b
      · subst hab
        simp only [f_gl, cgDiagonal_coe, Matrix.GeneralLinearGroup.map_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, Units.val_mk0,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
        exact inv_mul_cancel₀ ((map_ne_zero (shiftHom C)).mpr (hf_ne a))
      · simp [f_gl, cgDiagonal_coe, hab]
    have hμinv : (μ_gl.map RatFunc.C)⁻¹ =
        cgDiagonal (fun k ↦ Units.mk0 (RatFunc.C (μ k)⁻¹)
          (fun h0 ↦ hμ_ne k (inv_eq_zero.mp (RatFunc.C_injective (by simpa using h0))))) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      apply Units.ext
      ext a b
      rw [Units.val_mul, Units.val_one]
      by_cases hab : a = b
      · subst hab
        simp only [μ_gl, cgDiagonal_coe, Matrix.GeneralLinearGroup.map_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, Units.val_mk0,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Matrix.one_apply]
        rw [← RatFunc.algebraMap_eq_C, ← RingHom.map_mul, inv_mul_cancel₀ (hμ_ne a), map_one]
      · simp [μ_gl, cgDiagonal_coe, hab]
    rw [hfinv, hμinv, Units.val_mul, Units.val_mul]
    simp only [f_gl, cgDiagonal_coe, Matrix.mul_apply, Matrix.diagonal_apply, Units.val_mk0]
    rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [hx]) (by simp),
      Finset.sum_eq_single m (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [↓reduceIte]
    rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv, ← RatFunc.algebraMap_eq_C, map_inv₀]
    ring
  have hf_const : ∀ j : Fin n, ∃ c : Cˣ, f j = RatFunc.C (c : C) := by
    intro j
    by_contra hnc
    have hnc' : f j ∉ Set.range (RatFunc.C : C → RatFunc C) := fun ⟨c, hc⟩ ↦ by
      have hc0 : c ≠ 0 := fun h0 ↦ hf_ne j (by rw [← hc, h0, map_zero])
      exact hnc ⟨Units.mk0 c hc0, hc.symm⟩
    obtain ⟨a, b_pt, k, hk_pos, hb_eq, ha_ord, hb_ord⟩ :=
      lemma_4_1_scalar_coboundary_resonance (hf_ne j) hnc'
    have hpole_of_ord : ∀ s : C, orderAt s (shiftHom C (f j) / f j) ≠ 0 →
        s ∈ poleSet A := by
      intro s hs_ord
      by_contra hs_nmem
      have hAs : ∀ r t, HasNoPoleAt s ((A : Matrix (Fin n) (Fin n) (RatFunc C)) r t) :=
        fun r t ↦ by_contra fun hn ↦ hs_nmem ((mem_poleSet_iff A s).mpr ⟨r, t, Or.inl hn⟩)
      have hAinvs : ∀ r t, HasNoPoleAt s ((↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) r t) :=
        fun r t ↦ by_contra fun hn ↦ hs_nmem ((mem_poleSet_iff A s).mpr ⟨r, t, Or.inr hn⟩)
      have hconj_noPole : ∀ (M : Matrix (Fin n) (Fin n) (RatFunc C)),
          (∀ r t, HasNoPoleAt s (M r t)) →
          HasNoPoleAt s (((Q_gl⁻¹.map RatFunc.C : Matrix (Fin n) (Fin n) (RatFunc C)) *
            M * (Q_gl.map RatFunc.C : Matrix (Fin n) (Fin n) (RatFunc C))) j j) := by
        intro M hM
        simp only [Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply]
        exact cg_hasNoPoleAt_sum s Finset.univ _ fun l _ ↦
          hasNoPoleAt_mul
            (cg_hasNoPoleAt_sum s Finset.univ _ fun r _ ↦
              hasNoPoleAt_mul (hasNoPoleAt_C s _) (hM r l))
            (hasNoPoleAt_C s _)
      have hpos_no : HasNoPoleAt s (RatFunc.C (μ j) * (shiftHom C (f j) / f j)) := by
        have h0 := hconj_noPole (A : Matrix (Fin n) (Fin n) (RatFunc C)) hAs
        rwa [← Units.val_mul, ← Units.val_mul, hdiag_entry j] at h0
      have hneg_no : HasNoPoleAt s (RatFunc.C (μ j) * (shiftHom C (f j) / f j))⁻¹ := by
        have h0 := hconj_noPole (↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) hAinvs
        rwa [← Units.val_mul, ← Units.val_mul, hdiag_inv_entry j] at h0
      have hord_pos : 0 ≤ orderAt s (shiftHom C (f j) / f j) := by
        have hmul : HasNoPoleAt s (shiftHom C (f j) / f j) := by
          have := hasNoPoleAt_mul (hasNoPoleAt_C s (μ j)⁻¹) hpos_no
          rwa [← mul_assoc, ← RatFunc.algebraMap_eq_C, ← map_mul, inv_mul_cancel₀ (hμ_ne j),
            map_one, one_mul] at this
        exact (orderAt_nonneg_iff_hasNoPoleAt s _).mpr hmul
      have hord_neg : 0 ≤ orderAt s (shiftHom C (f j) / f j)⁻¹ := by
        have hmul : HasNoPoleAt s (shiftHom C (f j) / f j)⁻¹ := by
          have := hasNoPoleAt_mul (hasNoPoleAt_C s (μ j)) hneg_no
          rw [mul_inv, ← mul_assoc, ← RatFunc.algebraMap_eq_C, ← map_inv₀, ← RingHom.map_mul,
            mul_inv_cancel₀ (hμ_ne j), map_one, one_mul] at this
          exact this
        exact (orderAt_nonneg_iff_hasNoPoleAt s _).mpr hmul
      have hdiv_ne : shiftHom C (f j) / f j ≠ 0 :=
        div_ne_zero ((map_ne_zero (shiftHom C)).mpr (hf_ne j)) (hf_ne j)
      rw [cg_orderAt_inv s _ hdiv_ne] at hord_neg
      apply hs_ord
      have hzdiv : orderAt s (shiftHom C (f j) / f j) ≠ ⊤ := by
        rw [orderAt_of_ne_zero s hdiv_ne]; exact WithTop.coe_ne_top
      obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hzdiv
      rw [← hz] at hord_pos hord_neg ⊢
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hord_pos
      change ((0 : ℤ) : WithTop ℤ) ≤ ((-z : ℤ) : WithTop ℤ) at hord_neg
      rw [WithTop.coe_le_coe] at hord_neg
      change (z : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
      rw [WithTop.coe_eq_coe]
      omega
    have ha_mem : a ∈ poleSet A := hpole_of_ord a ha_ord
    have hb_mem : b_pt ∈ poleSet A := hpole_of_ord b_pt hb_ord
    rw [isRigidityHypothesis_iff] at hrig
    obtain ⟨_, _, _, hnotspan⟩ := hrig
    apply hnotspan
    have hkC : (k : C) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have h1_eq : (1 : C) = ((k : ℚ)⁻¹) • (b_pt - a) := by
      rw [hb_eq, add_sub_cancel_left, Rat.smul_def]
      push_cast
      exact (inv_mul_cancel₀ hkC).symm
    rw [h1_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hb_mem)
      (Submodule.subset_span ha_mem))
  choose c hc using hf_const
  let c_diag : Matrix.GeneralLinearGroup (Fin n) C := cgDiagonal c
  refine ⟨Q_gl * c_diag * S_gl⁻¹, ?_⟩
  apply Units.ext
  ext i j
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (RatFunc C) ↦
    (M * (S_gl⁻¹.map RatFunc.C : Matrix (Fin n) (Fin n) (RatFunc C))) i j) hPS_eq
  rw [Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
    Units.val_one, Matrix.mul_one] at h1
  have hdiag : Matrix.diagonal f = Matrix.diagonal (fun m ↦ RatFunc.C (c m : C)) := by
    congr 1; funext m; exact hc m
  rw [hdiag] at h1
  simpa [c_diag, Q_gl, cgDiagonal_coe] using h1

end

end Papers.arxiv_2611_11397
