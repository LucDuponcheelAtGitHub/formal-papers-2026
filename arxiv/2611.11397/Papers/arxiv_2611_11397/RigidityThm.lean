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
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Papers.arxiv_2611_11397.Rigidity
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Rigidity of Rational Difference-Invariant Lines (Theorem 2.5)

This module formalizes Theorem 2.5 and Remarks 2.6--2.7 of Ruyong Feng's
*Inverse problem in difference Galois theory*:
- the rigidity theorem for rational difference-invariant lines (`rigidity`);
- the $\mathrm{GL}_2$ non-semisimple counterexample (`example_glTwo_nonconstant_line`);
- the translation-invariant formulation of $1 \notin \mathrm{span}_{\mathbb{Q}} \mathcal{P}(A)$
  (`remark_translation_invariant_iff`).
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv
open scoped TensorProduct MatrixGroups

/-! ### Rigidity of Rational Difference-Invariant Lines (Theorem 2.5) -/

private lemma isOrderMinusTwo_add {C : Type*} [Field C] {a b : RatFunc C}
    (ha : IsOrderMinusTwo a) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a + b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [isOrderMinusTwo_iff] at ha hb ⊢
  exact ((RatFunc.inftyValuation C).map_add a b).trans (max_le ha hb)

private lemma isOrderMinusTwo_neg {C : Type*} [Field C] {a : RatFunc C}
    (ha : IsOrderMinusTwo a) : IsOrderMinusTwo (-a) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [isOrderMinusTwo_iff] at ha ⊢
  simpa only [Valuation.map_neg] using ha

private lemma isOrderMinusTwo_sub {C : Type*} [Field C] {a b : RatFunc C}
    (ha : IsOrderMinusTwo a) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a - b) := by
  rw [sub_eq_add_neg]
  exact isOrderMinusTwo_add ha (isOrderMinusTwo_neg hb)

private lemma isOrderMinusTwo_mul_of_mem_inftySubring {C : Type*} [Field C] {a b : RatFunc C}
    (ha : a ∈ inftySubring C) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a * b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [mem_inftySubring] at ha
  rw [isOrderMinusTwo_iff] at hb ⊢
  rw [map_mul]
  simpa only [one_mul] using mul_le_mul' ha hb

private lemma isOrderMinusTwo_C_mul_X_inv_sq {C : Type*} [Field C] (c : C) :
    IsOrderMinusTwo (RatFunc.C c * (RatFunc.X : RatFunc C)⁻¹ ^ 2) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  by_cases hc : c = 0
  · simp [hc]
  rw [isOrderMinusTwo_iff, map_mul, map_pow, RatFunc.inftyValuation.C _ hc,
    inftyValuation_X_inv, one_mul, ← WithZero.coe_pow]
  exact WithZero.coe_le_coe.mpr (by decide)

private lemma eq_zero_of_isOrderMinusTwo_C_add_C_mul_X_inv {C : Type*} [Field C] {a b : C}
    (h : IsOrderMinusTwo (RatFunc.C a + RatFunc.C b * (RatFunc.X : RatFunc C)⁻¹)) :
    a = 0 ∧ b = 0 := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hb_lt : RatFunc.inftyValuation C (RatFunc.C b * (RatFunc.X : RatFunc C)⁻¹) < 1 := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · rw [map_mul, RatFunc.inftyValuation.C _ hb0, inftyValuation_X_inv, one_mul]
      exact WithZero.coe_lt_coe.mpr (by decide)
  have ha : a = 0 := by
    by_contra ha0
    have hval := inftyValuation_add_eq_of_lt (RatFunc.inftyValuation.C _ ha0) hb_lt
    rw [isOrderMinusTwo_iff, hval] at h
    exact absurd h (not_le_of_gt (WithZero.coe_lt_coe.mpr (by decide)))
  refine ⟨ha, ?_⟩
  by_contra hb0
  rw [ha, map_zero, zero_add, isOrderMinusTwo_iff, map_mul,
    RatFunc.inftyValuation.C _ hb0, inftyValuation_X_inv, one_mul] at h
  exact absurd h (not_le_of_gt (WithZero.coe_lt_coe.mpr (by decide)))

private lemma eq_zero_of_isSemisimple_sub_one {C V : Type*} [Field C] [AddCommGroup V]
    [Module C V] {M : Module.End C V} (hM : M.IsSemisimple) {v w : V}
    (hv : M v = v) (hw : v = (M - (LinearMap.id : Module.End C V)) w) : v = 0 := by
  set T : Module.End C V := M - algebraMap C (Module.End C V) 1
  have hT : T.IsSemisimple :=
    (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : C))).mpr hM
  have hker_invt : LinearMap.ker T ∈ T.invtSubmodule := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    rw [LinearMap.mem_ker] at hx
    rw [hx, map_zero]
  obtain ⟨q, hq_invt, hcompl⟩ := Module.End.isSemisimple_iff.mp hT (LinearMap.ker T) hker_invt
  have hw_sup : w ∈ LinearMap.ker T ⊔ q := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw_sup
  have hv_ker : v ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    simp [T, hv]
  have hv_q : v ∈ q := by
    have hw' : v = T (u₁ + u₂) := by simpa [T] using hw
    rw [hw', map_add, LinearMap.mem_ker.mp hu₁, zero_add]
    exact hq_invt hu₂
  have hv_bot : v ∈ LinearMap.ker T ⊓ q := ⟨hv_ker, hv_q⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hv_bot
  exact hv_bot

private lemma poly_mul_X_inv_pow_isOrderMinusTwo {C : Type*} [Field C] (p : Polynomial C)
    (d : ℕ) (hd : p.natDegree ≤ d) :
    IsOrderMinusTwo (algebraMap (Polynomial C) (RatFunc C) p *
      (RatFunc.X : RatFunc C)⁻¹ ^ d -
      (RatFunc.C (p.coeff d) +
        RatFunc.C (if d = 0 then 0 else p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹)) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  have hp : p = ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k :=
    p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd0' : d = 0 := by omega
    subst hd0'
    rw [hp]
    simp [RatFunc.algebraMap_C]
  · have h1 : algebraMap (Polynomial C) (RatFunc C) p =
        RatFunc.C (p.coeff 0) + RatFunc.C (p.coeff 1) * RatFunc.X := by
      conv_lhs => rw [hp, Finset.sum_range_succ, Finset.sum_range_one]
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [h1]
    simp only [pow_one, one_ne_zero, ↓reduceIte, Nat.sub_self]
    have hX_inv : (RatFunc.X : RatFunc C) * (RatFunc.X : RatFunc C)⁻¹ = 1 :=
      mul_inv_cancel₀ (@RatFunc.X_ne_zero C _)
    rw [add_mul, mul_assoc, hX_inv, mul_one,
      show RatFunc.C (p.coeff 0) * (RatFunc.X : RatFunc C)⁻¹ + RatFunc.C (p.coeff 1) -
        (RatFunc.C (p.coeff 1) + RatFunc.C (p.coeff 0) * (RatFunc.X : RatFunc C)⁻¹) = 0 by ring]
    exact isOrderMinusTwo_zero
  · have hd_split : d + 1 = (d - 1) + 1 + 1 := by omega
    let r : Polynomial C :=
      ∑ k ∈ Finset.range (d - 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
    have hp_split : p = r + Polynomial.C (p.coeff (d - 1)) * Polynomial.X ^ (d - 1) +
        Polynomial.C (p.coeff d) * Polynomial.X ^ d := by
      conv_lhs => rw [hp, hd_split, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hdiff : algebraMap (Polynomial C) (RatFunc C) p * (RatFunc.X : RatFunc C)⁻¹ ^ d -
        (RatFunc.C (p.coeff d) +
          RatFunc.C (if d = 0 then 0 else p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹) =
        algebraMap (Polynomial C) (RatFunc C) r * (RatFunc.X : RatFunc C)⁻¹ ^ d := by
      have hd0 : d ≠ 0 := by omega
      have hX_inv : (RatFunc.X : RatFunc C) * (RatFunc.X : RatFunc C)⁻¹ = 1 :=
        mul_inv_cancel₀ (@RatFunc.X_ne_zero C _)
      have hXd : (RatFunc.X : RatFunc C) ^ d * (RatFunc.X : RatFunc C)⁻¹ ^ d = 1 := by
        rw [← mul_pow, hX_inv, one_pow]
      have hXd1 : (RatFunc.X : RatFunc C) ^ (d - 1) * (RatFunc.X : RatFunc C)⁻¹ ^ d =
          (RatFunc.X : RatFunc C)⁻¹ := by
        have hpow : (d - 1) + 1 = d := Nat.sub_add_cancel (by omega)
        conv_lhs =>
          enter [2]
          rw [← hpow, pow_succ (RatFunc.X : RatFunc C)⁻¹]
        rw [← mul_assoc, ← mul_pow, hX_inv, one_pow, one_mul]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
      conv_lhs => enter [1, 1]; rw [hp_split]
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      calc (algebraMap (Polynomial C) (RatFunc C) r +
              RatFunc.C (p.coeff (d - 1)) * RatFunc.X ^ (d - 1) +
              RatFunc.C (p.coeff d) * RatFunc.X ^ d) * (RatFunc.X : RatFunc C)⁻¹ ^ d -
            (RatFunc.C (p.coeff d) + RatFunc.C (p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹)
          = algebraMap (Polynomial C) (RatFunc C) r * (RatFunc.X : RatFunc C)⁻¹ ^ d +
              RatFunc.C (p.coeff (d - 1)) *
                (RatFunc.X ^ (d - 1) * (RatFunc.X : RatFunc C)⁻¹ ^ d) +
              RatFunc.C (p.coeff d) * (RatFunc.X ^ d * (RatFunc.X : RatFunc C)⁻¹ ^ d) -
            (RatFunc.C (p.coeff d) +
              RatFunc.C (p.coeff (d - 1)) * (RatFunc.X : RatFunc C)⁻¹) := by
              ring
        _ = algebraMap (Polynomial C) (RatFunc C) r * (RatFunc.X : RatFunc C)⁻¹ ^ d := by
              rw [hXd1, hXd, mul_one]; ring
    rw [hdiff]
    by_cases hr0 : r = 0
    · simp [hr0]
    have hr_deg : r.natDegree + 2 ≤ d := by
      have hlt : r.natDegree < d - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun k hk ↦ ?_⟩
        rw [Finset.mem_range] at hk
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt hk
      omega
    rw [isOrderMinusTwo_iff, map_mul, map_pow, RatFunc.inftyValuation_apply,
      @RatFunc.inftyValuation.polynomial C _ (Classical.decEq _) r hr0, inftyValuation_X_inv,
      ← WithZero.coe_pow]
    change WithZero.coe (Multiplicative.ofAdd (r.natDegree : ℤ)) *
        WithZero.coe ((Multiplicative.ofAdd (-1 : ℤ)) ^ d) ≤
      WithZero.coe (Multiplicative.ofAdd (-2 : ℤ))
    rw [← WithZero.coe_mul, ← ofAdd_nsmul, ← ofAdd_add, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le, nsmul_eq_mul]
    omega

private lemma shiftEquiv_natDegree_le {C : Type*} [Field C] (p : Polynomial C)
    (d : ℕ) (hd : p.natDegree ≤ d) :
    (Polynomial.shiftEquiv C p).natDegree ≤ d := by
  have hp := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  have hsh : Polynomial.shiftEquiv C p =
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k := by
    conv_lhs => rw [hp]
    simp [map_sum, map_mul, map_pow]
  rw [hsh]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k hk ↦ ?_⟩
  rw [Finset.mem_range] at hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hdeg : ((Polynomial.X + 1 : Polynomial C) ^ k).natDegree = k := by
    rw [← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : C)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  rw [hdeg]
  omega

private lemma shiftEquiv_coeff_top_and_sub {C : Type*} [Field C] (p : Polynomial C)
    (d : ℕ) (hd : p.natDegree ≤ d) :
    (Polynomial.shiftEquiv C p).coeff d = p.coeff d ∧
      (1 ≤ d → (Polynomial.shiftEquiv C p).coeff (d - 1) =
        (d : C) * p.coeff d + p.coeff (d - 1)) := by
  have hsh : Polynomial.shiftEquiv C p =
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k := by
    have hp := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
    conv_lhs => rw [hp]
    simp [map_sum, map_mul, map_pow]
  have hX1_deg : ∀ k : ℕ, ((Polynomial.X + 1 : Polynomial C) ^ k).natDegree = k := fun k ↦ by
    rw [← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : C)).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  have hcoeff_d : (Polynomial.shiftEquiv C p).coeff d = p.coeff d := by
    rw [hsh, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ]
    simp only [Polynomial.lcoeff_apply]
    have hlt : ∑ k ∈ Finset.range d,
        (Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k).coeff d = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (p := (Polynomial.X + 1 : Polynomial C) ^ k)
          (by rw [hX1_deg]; exact Finset.mem_range.mp hk), mul_zero]
    have hlead : ((Polynomial.X + 1 : Polynomial C) ^ d).coeff d = 1 := by
      have hm := (Polynomial.monic_X_add_C (1 : C)).pow d
      rw [Polynomial.C_1] at hm
      simpa [hX1_deg d] using hm.coeff_natDegree
    rw [hlt, zero_add, Polynomial.coeff_C_mul, hlead, mul_one]
  refine ⟨hcoeff_d, fun hd1 ↦ ?_⟩
  rw [hsh, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ]
  simp only [Polynomial.lcoeff_apply]
  have hd_split : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
  rw [hd_split, Finset.sum_range_succ, ← hd_split]
  have hlt : ∑ k ∈ Finset.range (d - 1),
      (Polynomial.C (p.coeff k) * (Polynomial.X + 1) ^ k).coeff (d - 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (p := (Polynomial.X + 1 : Polynomial C) ^ k)
        (by rw [hX1_deg]; exact Finset.mem_range.mp hk), mul_zero]
  have hc1 : (Polynomial.C (p.coeff (d - 1)) * (Polynomial.X + 1) ^ (d - 1)).coeff (d - 1) =
      p.coeff (d - 1) := by
    have hm := (Polynomial.monic_X_add_C (1 : C)).pow (d - 1)
    rw [Polynomial.C_1] at hm
    have htop : ((Polynomial.X + 1 : Polynomial C) ^ (d - 1)).coeff (d - 1) = 1 := by
      simpa [hX1_deg (d - 1)] using hm.coeff_natDegree
    rw [Polynomial.coeff_C_mul, htop, mul_one]
  have hc2 : ((Polynomial.X + 1 : Polynomial C) ^ d).coeff (d - 1) = (d : C) := by
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, one_pow, mul_one, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (d - 1)]
    · simp [Nat.choose_symm hd1]
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hlt, zero_add, hc1, Polynomial.coeff_C_mul, hc2, mul_comm, add_comm]

lemma factor_of_orderAt_eq_zero {C : Type*} [Field C] [IsAlgClosed C]
    {c : RatFunc C} (hc : c ≠ 0) (P : Finset C) (hord : ∀ s : C, s ∉ P → orderAt s c = 0) :
    ∃ (γ : C) (k : C → ℤ), γ ≠ 0 ∧
      c = RatFunc.C γ * ∏ s ∈ P, (RatFunc.X - RatFunc.C s) ^ k s := by
  classical
  have hcnum : c.num ≠ 0 := RatFunc.num_ne_zero hc
  have hcden : c.denom ≠ 0 := RatFunc.denom_ne_zero c
  have hcop : IsCoprime c.num c.denom := RatFunc.isCoprime_num_denom c
  have hzero_out : ∀ s ∉ P,
      c.num.rootMultiplicity s = 0 ∧ c.denom.rootMultiplicity s = 0 := by
    intro s hs
    have h0 := hord s hs
    rw [orderAt_of_ne_zero s hc, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h0
    have hnotboth : c.num.rootMultiplicity s = 0 ∨ c.denom.rootMultiplicity s = 0 := by
      by_contra h
      push Not at h
      have hd1 : Polynomial.X - Polynomial.C s ∣ c.num :=
        Polynomial.dvd_iff_isRoot.mpr
          ((Polynomial.rootMultiplicity_pos hcnum).mp (Nat.pos_of_ne_zero h.1))
      have hd2 : Polynomial.X - Polynomial.C s ∣ c.denom :=
        Polynomial.dvd_iff_isRoot.mpr
          ((Polynomial.rootMultiplicity_pos hcden).mp (Nat.pos_of_ne_zero h.2))
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' hd1 hd2)
      simp at hdeg
    omega
  have hsplit : ∀ (p : Polynomial C), p ≠ 0 →
      (∀ s ∉ P, p.rootMultiplicity s = 0) →
      p = Polynomial.C p.leadingCoeff *
        ∏ s ∈ P, (Polynomial.X - Polynomial.C s) ^ p.rootMultiplicity s := by
    intro p hp0 hp_out
    have hsub : p.roots.toFinset ⊆ P := by
      intro s hs
      by_contra hsP
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def] at hs
      have hpos := (Polynomial.rootMultiplicity_pos hp0).mpr hs
      have h0 := hp_out s hsP
      omega
    have hprod := (IsAlgClosed.splits p).eq_prod_roots
    rw [Polynomial.prod_multiset_root_eq_finset_root] at hprod
    rw [Finset.prod_subset hsub (fun s _ hs_not ↦ by
      have hnr : ¬ p.IsRoot s := fun hr ↦
        hs_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hr))
      rw [Polynomial.rootMultiplicity_eq_zero hnr, pow_zero])] at hprod
    exact hprod
  have hnum := hsplit c.num hcnum (fun s hs ↦ (hzero_out s hs).1)
  have hden := hsplit c.denom hcden (fun s hs ↦ (hzero_out s hs).2)
  let γ : C := c.num.leadingCoeff / c.denom.leadingCoeff
  let k : C → ℤ :=
    fun s ↦ (c.num.rootMultiplicity s : ℤ) - (c.denom.rootMultiplicity s : ℤ)
  have hγ : γ ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hcnum)
    (Polynomial.leadingCoeff_ne_zero.mpr hcden)
  refine ⟨γ, k, hγ, ?_⟩
  have hXsub : ∀ s : C, (RatFunc.X - RatFunc.C s : RatFunc C) ≠ 0 := fun s ↦ by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero s)
  have hmap_prod : ∀ e : C → ℕ,
      algebraMap (Polynomial C) (RatFunc C) (∏ s ∈ P, (Polynomial.X - Polynomial.C s) ^ e s) =
        ∏ s ∈ P, (RatFunc.X - RatFunc.C s : RatFunc C) ^ (e s : ℤ) := by
    intro e
    simp only [map_prod, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      zpow_natCast]
  rw [← RatFunc.num_div_denom c]
  conv_lhs => rw [hnum, hden]
  simp only [map_mul, RatFunc.algebraMap_C, hmap_prod]
  rw [mul_div_mul_comm, div_eq_mul_inv (∏ s ∈ P, _), ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  · simp [γ, ← RatFunc.algebraMap_C, map_div₀]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only [k]
    rw [← zpow_neg, ← zpow_add₀ (hXsub s), ← sub_eq_add_neg]

private lemma linearFactor_zpow_isOrderMinusTwo {C : Type*} [Field C] (s : C) (k : ℤ) :
    IsOrderMinusTwo ((1 - RatFunc.C s * (RatFunc.X : RatFunc C)⁻¹) ^ k -
      (1 - RatFunc.C ((k : C) * s) * (RatFunc.X : RatFunc C)⁻¹)) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  let u : RatFunc C := (RatFunc.X : RatFunc C)⁻¹
  have hu_mem : u ∈ inftySubring C := by
    rw [mem_inftySubring, inftyValuation_X_inv]
    exact WithZero.coe_le_coe.mpr (by decide)
  have hlin_mem : ∀ a : C, (1 - RatFunc.C a * u) ∈ inftySubring C := fun a ↦
    sub_mem (one_mem _) (mul_mem (by
      rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem a) hu_mem)
  have hinv_ord : IsOrderMinusTwo ((1 - RatFunc.C s * u)⁻¹ - (1 + RatFunc.C s * u)) := by
    have hne : 1 - RatFunc.C s * u ≠ 0 := by
      intro h0
      have hv := congrArg (RatFunc.inftyValuation C) (sub_eq_zero.mp h0)
      rw [map_one, map_mul] at hv
      have hlt : RatFunc.inftyValuation C (RatFunc.C s) * RatFunc.inftyValuation C u < 1 := by
        by_cases hs0 : s = 0
        · simp [hs0]
        · rw [RatFunc.inftyValuation.C _ hs0, inftyValuation_X_inv, one_mul]
          exact WithZero.coe_lt_coe.mpr (by decide)
      exact hlt.ne hv.symm
    have hinv_mem : (1 - RatFunc.C s * u)⁻¹ ∈ inftySubring C := by
      have hv : RatFunc.inftyValuation C (1 - RatFunc.C s * u) = 1 := by
        rw [sub_eq_add_neg]
        refine inftyValuation_add_eq_of_lt (map_one _) ?_
        rw [Valuation.map_neg, map_mul]
        by_cases hs0 : s = 0
        · simp [hs0]
        · rw [RatFunc.inftyValuation.C _ hs0, inftyValuation_X_inv, one_mul]
          exact WithZero.coe_lt_coe.mpr (by decide)
      rw [mem_inftySubring, map_inv₀, hv, inv_one]
    have hid : (1 - RatFunc.C s * u)⁻¹ - (1 + RatFunc.C s * u) =
        (1 - RatFunc.C s * u)⁻¹ * (RatFunc.C (s ^ 2) * u ^ 2) := by
      rw [map_pow]
      field_simp [hne]
      ring
    rw [hid]
    exact isOrderMinusTwo_mul_of_mem_inftySubring hinv_mem (isOrderMinusTwo_C_mul_X_inv_sq (s ^ 2))
  have hnat : ∀ (a : C) (n : ℕ),
      IsOrderMinusTwo ((1 - RatFunc.C a * u) ^ n - (1 - RatFunc.C ((n : C) * a) * u)) := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      have hid : (1 - RatFunc.C a * u) ^ (n + 1) - (1 - RatFunc.C (((n + 1 : ℕ) : C) * a) * u) =
          (1 - RatFunc.C a * u) *
            ((1 - RatFunc.C a * u) ^ n - (1 - RatFunc.C ((n : C) * a) * u)) +
          RatFunc.C ((n : C) * a ^ 2) * u ^ 2 := by
        push_cast
        simp only [add_mul, one_mul, map_add, map_mul, map_pow]
        ring
      rw [hid]
      exact isOrderMinusTwo_add (isOrderMinusTwo_mul_of_mem_inftySubring (hlin_mem a) ih)
        (isOrderMinusTwo_C_mul_X_inv_sq ((n : C) * a ^ 2))
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat s n
  · have hstep : IsOrderMinusTwo (((1 - RatFunc.C s * u)⁻¹) ^ n -
        (1 + RatFunc.C s * u) ^ n) := by
      clear hnat
      induction n with
      | zero => simp
      | succ n ih =>
        have hid : ((1 - RatFunc.C s * u)⁻¹) ^ (n + 1) - (1 + RatFunc.C s * u) ^ (n + 1) =
            (1 + RatFunc.C s * u) * (((1 - RatFunc.C s * u)⁻¹) ^ n - (1 + RatFunc.C s * u) ^ n) +
            ((1 - RatFunc.C s * u)⁻¹) ^ n *
              ((1 - RatFunc.C s * u)⁻¹ - (1 + RatFunc.C s * u)) := by
          ring
        rw [hid]
        have h1_mem : (1 + RatFunc.C s * u) ∈ inftySubring C :=
          add_mem (one_mem _)
            (mul_mem (by rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem s)
              hu_mem)
        have hinv_mem : ((1 - RatFunc.C s * u)⁻¹) ^ n ∈ inftySubring C := by
          have hv : RatFunc.inftyValuation C (1 - RatFunc.C s * u) = 1 := by
            rw [sub_eq_add_neg]
            refine inftyValuation_add_eq_of_lt (map_one _) ?_
            rw [Valuation.map_neg, map_mul]
            by_cases hs0 : s = 0
            · simp [hs0]
            · rw [RatFunc.inftyValuation.C _ hs0, inftyValuation_X_inv, one_mul]
              exact WithZero.coe_lt_coe.mpr (by decide)
          rw [mem_inftySubring, map_pow, map_inv₀, hv, inv_one, one_pow]
        exact isOrderMinusTwo_add (isOrderMinusTwo_mul_of_mem_inftySubring h1_mem ih)
          (isOrderMinusTwo_mul_of_mem_inftySubring hinv_mem hinv_ord)
    have hneg_nat := hnat (-s) n
    simp only [map_neg, neg_mul, mul_neg, sub_neg_eq_add] at hneg_nat
    have heq : (1 - RatFunc.C s * u) ^ (-(n : ℤ)) = ((1 - RatFunc.C s * u)⁻¹) ^ n := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [heq]
    have hcomb := isOrderMinusTwo_add hstep hneg_nat
    simpa [sub_add_sub_cancel, Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg] using hcomb

private lemma prod_linearFactor_zpow_isOrderMinusTwo {C : Type*} [Field C]
    (P : Finset C) (k : C → ℤ) :
    IsOrderMinusTwo (∏ s ∈ P, (1 - RatFunc.C s * (RatFunc.X : RatFunc C)⁻¹) ^ k s -
      (1 - RatFunc.C (∑ s ∈ P, (k s : C) * s) * (RatFunc.X : RatFunc C)⁻¹)) ∧
      (∏ s ∈ P, (1 - RatFunc.C s * (RatFunc.X : RatFunc C)⁻¹) ^ k s) ∈ inftySubring C := by
  classical
  let u : RatFunc C := (RatFunc.X : RatFunc C)⁻¹
  have hu_mem : u ∈ inftySubring C := by
    rw [mem_inftySubring, inftyValuation_X_inv]
    exact WithZero.coe_le_coe.mpr (by decide)
  have h1_mem : ∀ a : C, (1 - RatFunc.C a * u) ∈ inftySubring C := fun a ↦
    sub_mem (one_mem _) (mul_mem (by
      rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem a) hu_mem)
  induction P using Finset.induction with
  | empty => simp [one_mem]
  | @insert s P hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    have hterm_mem : (1 - RatFunc.C s * u) ^ k s ∈ inftySubring C := by
      have hv : RatFunc.inftyValuation C (1 - RatFunc.C s * u) = 1 := by
        rw [sub_eq_add_neg]
        refine inftyValuation_add_eq_of_lt (map_one _) ?_
        rw [Valuation.map_neg, map_mul]
        by_cases hs0 : s = 0
        · simp [hs0]
        · rw [RatFunc.inftyValuation.C _ hs0, inftyValuation_X_inv, one_mul]
          exact WithZero.coe_lt_coe.mpr (by decide)
      rw [mem_inftySubring, map_zpow₀, hv, one_zpow]
    refine ⟨?_, mul_mem hterm_mem ih.2⟩
    set A := (1 - RatFunc.C s * u) ^ k s
    set a := (k s : C) * s
    set B := ∏ t ∈ P, (1 - RatFunc.C t * u) ^ k t
    set b := ∑ t ∈ P, (k t : C) * t
    have hA : IsOrderMinusTwo (A - (1 - RatFunc.C a * u)) :=
      linearFactor_zpow_isOrderMinusTwo s (k s)
    have hB : IsOrderMinusTwo (B - (1 - RatFunc.C b * u)) := ih.1
    have hid : A * B - (1 - RatFunc.C (a + b) * u) =
        A * (B - (1 - RatFunc.C b * u)) +
          (1 - RatFunc.C b * u) * (A - (1 - RatFunc.C a * u)) +
          RatFunc.C (a * b) * u ^ 2 := by
      simp only [map_add, map_mul]
      ring
    rw [hid]
    exact isOrderMinusTwo_add
      (isOrderMinusTwo_add (isOrderMinusTwo_mul_of_mem_inftySubring hterm_mem hB)
        (isOrderMinusTwo_mul_of_mem_inftySubring (h1_mem b) hA))
      (isOrderMinusTwo_C_mul_X_inv_sq (a * b))

lemma shiftTensor_comp_pointsAction {C : Type u} [Field C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (V : Type u) [AddCommGroup V] [Module C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (g : WithConv
      ((TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) →ₐ[C] RatFunc C))
    (z : RatFunc C ⊗[C] V) :
    shiftTensor C V (TauCeti.Comodule.pointsAction V g z) =
      TauCeti.Comodule.pointsAction V (AlgHom.mapValue (shiftAut C).toAlgHom g)
        (shiftTensor C V z) := by
  have h := LinearMap.congr_fun
    (TauCeti.Comodule.rTensor_comp_endOfPoint V (shiftAut C).toAlgHom g.ofConv) z
  simp only [LinearMap.comp_apply] at h
  have hr : ∀ x : RatFunc C ⊗[C] V,
      ((shiftAut C).toLinearEquiv.rTensor V) x =
        ((shiftAut C).toAlgHom.toLinearMap.rTensor V) x := fun _ ↦ rfl
  rw [shiftTensor_def, hr, hr]
  change (LinearMap.rTensor V (shiftAut C).toAlgHom.toLinearMap)
      ((TauCeti.Comodule.pointsAction V g).toLinearMap z) =
    (TauCeti.Comodule.pointsAction V (AlgHom.mapValue (shiftAut C).toAlgHom g)).toLinearMap
      ((LinearMap.rTensor V (shiftAut C).toAlgHom.toLinearMap) z)
  rw [TauCeti.Comodule.pointsAction_toLinearMap, TauCeti.Comodule.pointsAction_toLinearMap,
    AlgHom.mapValue_apply]
  exact h

private lemma pointsAction_equivFun {C : Type u} [Field C] {n m : ℕ}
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

private lemma shiftTensor_equivFun {C : Type*} [Field C] {m : ℕ}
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

/-- **Theorem 2.5** (`\label{result_original_3_1,rigidity}`): Under the rigidity hypothesis
$A(x) = h + O(x^{-2})$ with $h \in G(C)$ semisimple and
$1 \notin \mathrm{span}_{\mathbb{Q}} \mathcal{P}(A)$, every rational difference-invariant $K$-line
$L \subseteq K \otimes_C V$ in any finite-dimensional algebraic representation is the scalar
extension $K \otimes_C L_0$ of a $C$-line $L_0 \subseteq V$. -/
theorem rigidity {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] {n : ℕ}
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hA : IsRigidityHypothesis I A)
    (V : Type u) [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    [TauCeti.Comodule C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n ⧸ I.toIdeal) V]
    (L : Submodule (RatFunc C) (RatFunc C ⊗[C] V))
    (hL : IsRationalDifferenceInvariantLine I A V L) :
    ∃ L₀ : Submodule C V, Module.finrank C L₀ = 1 ∧ L = L₀.baseChange (RatFunc C) := by
  let _ : DecidableEq C := Classical.decEq _
  rw [isRigidityHypothesis_iff] at hA
  obtain ⟨h, hss, hjet, hnotspan⟩ := hA
  rw [isRationalDifferenceInvariantLine_iff] at hL
  let m := Module.finrank C V
  let b : Module.Basis (Fin m) C V := Module.finBasis C V
  let e : (RatFunc C ⊗[C] V) ≃ₗ[RatFunc C] (Fin m → RatFunc C) :=
    (b.baseChange (RatFunc C)).equivFun
  let L' : Submodule (RatFunc C) (Fin m → RatFunc C) := L.map e.toLinearMap
  have hL'_dim : Module.finrank (RatFunc C) L' = 1 := by
    rw [← hL.1]
    exact LinearEquiv.finrank_map_eq e L
  obtain ⟨v, hv_prim, hv_ord⟩ := exists_primitive_generator L' hL'_dim
  obtain ⟨hv_span, a, hav⟩ := isPrimitiveGenerator_iff.mp hv_prim
  let vK : Fin m → RatFunc C := fun i ↦ algebraMap (Polynomial C) (RatFunc C) (v i)
  have hvK_ne : vK ≠ 0 := by
    intro h0
    have h1 : (1 : RatFunc C) = 0 := by
      rw [← map_one (algebraMap (Polynomial C) (RatFunc C)), ← hav, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul, show algebraMap (Polynomial C) (RatFunc C) (v i) = 0 from congrFun h0 i,
        mul_zero]
    exact one_ne_zero h1
  have hvK_mem : e.symm vK ∈ L := by
    have hv_mem : vK ∈ L' := hv_span ▸ Submodule.mem_span_singleton_self vK
    obtain ⟨z, hzL, hze⟩ := hv_mem
    have : z = e.symm vK := e.injective (by simpa [e] using hze.trans (e.apply_symm_apply vK).symm)
    rwa [← this]
  have hinv_mem := hL.2 (e.symm vK) hvK_mem
  have hshift_mem : e ((TauCeti.Comodule.pointsAction V (liftSubgroupPoint I A)).symm
      (shiftTensor C V (e.symm vK))) ∈ L' :=
    ⟨_, hinv_mem, rfl⟩
  rw [hv_span, Submodule.mem_span_singleton] at hshift_mem
  obtain ⟨c, hc_eq⟩ := hshift_mem
  let B : Matrix.GeneralLinearGroup (Fin m) (RatFunc C) := repMatrix I b A
  have hshift_vec : (fun i ↦ shiftHom C (vK i)) =
      c • Matrix.mulVec (B : Matrix (Fin m) (Fin m) (RatFunc C)) vK := by
    have h1 : e (shiftTensor C V (e.symm vK)) =
        Matrix.mulVec (B : Matrix (Fin m) (Fin m) (RatFunc C))
          (e ((TauCeti.Comodule.pointsAction V (liftSubgroupPoint I A)).symm
            (shiftTensor C V (e.symm vK)))) := by
      rw [← pointsAction_equivFun I b A]
      simp [e]
    rw [← hc_eq, Matrix.mulVec_smul] at h1
    ext i
    have hi := congrFun h1 i
    rw [shiftTensor_equivFun b (e.symm vK) i] at hi
    simpa [e] using hi
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hshift_vec
    apply hvK_ne
    ext i
    exact (shiftAut C).injective (by simpa [shiftHom_apply] using congrFun hshift_vec i)
  let P := poleSet (TauCeti.GeneralLinear.pointsMulEquiv n A.1)
  have hord_c : ∀ s : C, s ∉ P → orderAt s c = 0 := by
    intro s hs
    have hsB : s ∉ poleSet B := fun hsB ↦ hs (poleSet_repMatrix_subset I A b hsB)
    have h0 := (hv_ord s).2
    rw [show (fun i ↦ shiftHom C (vK i)) =
      c • Matrix.mulVec (B : Matrix _ _ _) vK from hshift_vec] at h0
    rw [orderAtVec_smul s] at h0
    have hB_eq : orderAtVec s (Matrix.mulVec (B : Matrix (Fin m) (Fin m) (RatFunc C)) vK) =
        orderAtVec s vK := by
      have hmap : B = Matrix.GeneralLinearGroup.map (localRingAt C s).val.toRingHom
          (liftGLLocalRingAt hsB) := (map_liftGLLocalRingAt hsB).symm
      conv_lhs => rw [hmap]
      exact orderAtVec_mulVec_of_gl_localRingAt s (liftGLLocalRingAt hsB) vK
    rw [hB_eq, (hv_ord s).1, add_zero] at h0
    exact h0
  obtain ⟨γ, k, hγ_ne, hc_fac⟩ := factor_of_orderAt_eq_zero hc_ne P hord_c
  let d : ℕ := Finset.univ.sup fun i ↦ (v i).natDegree
  have hdeg_le : ∀ i, (v i).natDegree ≤ d :=
    fun i ↦ Finset.le_sup (f := fun i ↦ (v i).natDegree) (Finset.mem_univ i)
  let vd : Fin m → C := fun i ↦ (v i).coeff d
  let vd1 : Fin m → C := fun i ↦ if d = 0 then 0 else (v i).coeff (d - 1)
  have hvd_ne : vd ≠ 0 := by
    intro h0
    rcases eq_or_ne d 0 with hd0 | hd0
    · apply hvK_ne
      ext i
      have hle := hd0 ▸ hdeg_le i
      have hv0 : v i = Polynomial.C ((v i).coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hle
      have hcd : (v i).coeff 0 = 0 := by
        have h0i : vd i = 0 := congrFun h0 i
        simpa [vd, hd0] using h0i
      simp only [vK]
      rw [hv0, hcd, map_zero, map_zero]
      rfl
    · have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun hm0 ↦ hvK_ne (funext fun i ↦ Fin.elim0 (hm0 ▸ i))
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i ↦ (v i).natDegree)
      have hvi_ne : v i ≠ 0 := by
        intro hvi0
        rw [hvi0, Polynomial.natDegree_zero] at hi
        exact hd0 hi
      have hlc : (v i).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, ← hi]
        exact congrFun h0 i
      exact hvi_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  let u : RatFunc C := (RatFunc.X : RatFunc C)⁻¹
  let c_unit : RatFunc C := RatFunc.C γ * ∏ s ∈ P, (1 - RatFunc.C s * u) ^ k s
  let e_sum : ℤ := ∑ s ∈ P, k s
  have hc_split : c = (RatFunc.X : RatFunc C) ^ e_sum * c_unit := by
    rw [hc_fac]
    have hX_inv : (RatFunc.X : RatFunc C) * u = 1 := mul_inv_cancel₀ (@RatFunc.X_ne_zero C _)
    have hterm : ∀ s ∈ P, (RatFunc.X - RatFunc.C s : RatFunc C) ^ k s =
        (RatFunc.X : RatFunc C) ^ k s * (1 - RatFunc.C s * u) ^ k s := fun s _ ↦ by
      rw [← mul_zpow, mul_sub, mul_one, mul_left_comm, hX_inv, mul_one]
    have hprod_zpow : ∏ s ∈ P, (RatFunc.X : RatFunc C) ^ k s =
        (RatFunc.X : RatFunc C) ^ e_sum := by
      dsimp only [e_sum]
      induction P using Finset.induction with
      | empty => simp
      | @insert s P hs ih =>
        rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, zpow_add₀ (@RatFunc.X_ne_zero C _)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, hprod_zpow]
    simp only [c_unit]
    ring
  have he_sum : e_sum = 0 := by
    let _ : DecidableEq (RatFunc C) := Classical.decEq _
    let lhs_vec : Fin m → RatFunc C := fun i ↦ shiftHom C (vK i) * u ^ d
    let rhs_vec : Fin m → RatFunc C := fun i ↦
      c_unit * (Matrix.mulVec (B : Matrix (Fin m) (Fin m) (RatFunc C))
        (fun j ↦ vK j * u ^ d) i)
    have hvec_eq : lhs_vec = (RatFunc.X : RatFunc C) ^ e_sum • rhs_vec := by
      ext i
      have hi := congrFun hshift_vec i
      simp only [lhs_vec, rhs_vec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [hi, Pi.smul_apply, smul_eq_mul, hc_split, Matrix.mulVec, dotProduct]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hinf_ord : ∀ x : RatFunc C, x ∈ inftySubring C → RatFunc.inftyValuation C x ≤ 1 :=
      fun _ hx ↦ mem_inftySubring.mp hx
    have h_v_mem : ∀ i, vK i * u ^ d ∈ inftySubring C := fun i ↦ by
      have hord := poly_mul_X_inv_pow_isOrderMinusTwo (v i) d (hdeg_le i)
      have hc_mem : RatFunc.C (vd i) + RatFunc.C (vd1 i) * u ∈ inftySubring C := by
        refine add_mem (by
            rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _)
          (mul_mem (by
              rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _)
            (mem_inftySubring.mpr (by
              rw [inftyValuation_X_inv]; exact WithZero.coe_le_coe.mpr (by decide))))
      simpa [vK, vd, vd1, u] using add_mem (mem_inftySubring_of_isOrderMinusTwo hord) hc_mem
    have h_sv_mem : ∀ i, shiftHom C (vK i) * u ^ d ∈ inftySubring C := fun i ↦ by
      have hdeg_sh : (Polynomial.shiftEquiv C (v i)).natDegree ≤ d :=
        shiftEquiv_natDegree_le (v i) d (hdeg_le i)
      have hord := poly_mul_X_inv_pow_isOrderMinusTwo (Polynomial.shiftEquiv C (v i)) d hdeg_sh
      have hc_mem : RatFunc.C ((Polynomial.shiftEquiv C (v i)).coeff d) +
          RatFunc.C (if d = 0 then 0 else (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) * u ∈
            inftySubring C := by
        refine add_mem (by
            rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _)
          (mul_mem (by
              rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _)
            (mem_inftySubring.mpr (by
              rw [inftyValuation_X_inv]; exact WithZero.coe_le_coe.mpr (by decide))))
      have h1 := add_mem (mem_inftySubring_of_isOrderMinusTwo hord) hc_mem
      have hsum : algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C (v i)) * u ^ d =
          (algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C (v i)) * u ^ d -
            (RatFunc.C ((Polynomial.shiftEquiv C (v i)).coeff d) +
              RatFunc.C (if d = 0 then 0 else
                (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) * u)) +
            (RatFunc.C ((Polynomial.shiftEquiv C (v i)).coeff d) +
              RatFunc.C
                (if d = 0 then 0 else (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) * u) := by
        ring
      rw [← hsum] at h1
      simpa only [vK, shiftHom_algebraMap] using h1
    have h_cu_val : RatFunc.inftyValuation C c_unit = 1 := by
      have h1 : ∏ s ∈ P, (1 - RatFunc.C s * u) ^ k s =
          1 + ((∏ s ∈ P, (1 - RatFunc.C s * u) ^ k s -
            (1 - RatFunc.C (∑ s ∈ P, (k s : C) * s) * u)) -
            RatFunc.C (∑ s ∈ P, (k s : C) * s) * u) := by ring
      have hlt : RatFunc.inftyValuation C ((∏ s ∈ P, (1 - RatFunc.C s * u) ^ k s -
            (1 - RatFunc.C (∑ s ∈ P, (k s : C) * s) * u)) -
            RatFunc.C (∑ s ∈ P, (k s : C) * s) * u) < 1 := by
        refine lt_of_le_of_lt ((RatFunc.inftyValuation C).map_sub _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt
            (isOrderMinusTwo_iff.mp (prod_linearFactor_zpow_isOrderMinusTwo P k).1)
            (WithZero.coe_lt_coe.mpr (by decide))
        · by_cases hq0 : ∑ s ∈ P, (k s : C) * s = 0
          · simp [hq0]
          · rw [map_mul, RatFunc.inftyValuation.C _ hq0, inftyValuation_X_inv, one_mul]
            exact WithZero.coe_lt_coe.mpr (by decide)
      rw [show c_unit = RatFunc.C γ * _ from rfl, map_mul, RatFunc.inftyValuation.C _ hγ_ne,
        one_mul, h1, inftyValuation_add_eq_of_lt (map_one _) hlt]
    let M0 : Matrix (Fin m) (Fin m) C := γ • (repMatrix I b h : Matrix (Fin m) (Fin m) C)
    have hM0_vd : Matrix.mulVec M0 vd ≠ 0 := by
      intro h0
      have hγ_inv : Matrix.mulVec (repMatrix I b h : Matrix (Fin m) (Fin m) C) vd = 0 := by
        have h1 : γ • Matrix.mulVec (repMatrix I b h : Matrix (Fin m) (Fin m) C) vd = 0 := by
          simpa [M0, Matrix.smul_mulVec] using h0
        exact (smul_eq_zero.mp h1).resolve_left hγ_ne
      apply hvd_ne
      have hmul := congrArg
        (Matrix.mulVec (↑(repMatrix I b h)⁻¹ : Matrix (Fin m) (Fin m) C)) hγ_inv
      simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using hmul
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hM0_vd
    have hlhs_val : RatFunc.inftyValuation C (lhs_vec i0) ≤ 1 := hinf_ord _ (h_sv_mem i0)
    have hrhs_val : RatFunc.inftyValuation C (rhs_vec i0) = 1 := by
      have hjet_rep :=
        (hasZeroFirstJetAtInfty_iff).mp (hasZeroFirstJetAtInfty_repMatrix I A h hjet b)
      have hB_mem :
          ∀ i j, (B : Matrix (Fin m) (Fin m) (RatFunc C)) i j ∈ inftySubring C := fun i j ↦ by
        have hc :
            RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) i j) ∈ inftySubring C := by
          rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _
        have hsum : (B : Matrix (Fin m) (Fin m) (RatFunc C)) i j =
            ((B : Matrix (Fin m) (Fin m) (RatFunc C)) i j -
              RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) i j)) +
              RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) i j) := by ring
        rw [hsum]
        exact add_mem (mem_inftySubring_of_isOrderMinusTwo (hjet_rep i j)) hc
      have hv_ord_i :
          ∀ j, RatFunc.inftyValuation C (vK j * u ^ d - RatFunc.C (vd j)) < 1 := fun j ↦ by
        have h1 := poly_mul_X_inv_pow_isOrderMinusTwo (v j) d (hdeg_le j)
        have hsplit : vK j * u ^ d - RatFunc.C (vd j) =
            (vK j * u ^ d - (RatFunc.C (vd j) + RatFunc.C (vd1 j) * u)) +
              RatFunc.C (vd1 j) * u := by
          ring
        rw [hsplit]
        refine lt_of_le_of_lt ((RatFunc.inftyValuation C).map_add _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (isOrderMinusTwo_iff.mp h1) (WithZero.coe_lt_coe.mpr (by decide))
        · by_cases hb0 : vd1 j = 0
          · simp [hb0]
          · rw [map_mul, RatFunc.inftyValuation.C _ hb0, inftyValuation_X_inv, one_mul]
            exact WithZero.coe_lt_coe.mpr (by decide)
      have h_cu_lt : RatFunc.inftyValuation C (c_unit - RatFunc.C γ) < 1 := by
        have hP := (prod_linearFactor_zpow_isOrderMinusTwo P k).1
        have h1 : c_unit - RatFunc.C γ =
            RatFunc.C γ * ((∏ s ∈ P, (1 - RatFunc.C s * u) ^ k s -
              (1 - RatFunc.C (∑ s ∈ P, (k s : C) * s) * u)) -
              RatFunc.C (∑ s ∈ P, (k s : C) * s) * u) := by
          simp only [c_unit]; ring
        rw [h1, map_mul, RatFunc.inftyValuation.C _ hγ_ne, one_mul]
        refine lt_of_le_of_lt ((RatFunc.inftyValuation C).map_sub _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (isOrderMinusTwo_iff.mp hP) (WithZero.coe_lt_coe.mpr (by decide))
        · by_cases hq0 : ∑ s ∈ P, (k s : C) * s = 0
          · simp [hq0]
          · rw [map_mul, RatFunc.inftyValuation.C _ hq0, inftyValuation_X_inv, one_mul]
            exact WithZero.coe_lt_coe.mpr (by decide)
      have hdiff_lt :
          RatFunc.inftyValuation C (rhs_vec i0 - RatFunc.C (Matrix.mulVec M0 vd i0)) < 1 := by
        have hM_eq : RatFunc.C (Matrix.mulVec M0 vd i0) =
            RatFunc.C γ * ∑ j, RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) i0 j) *
              RatFunc.C (vd j) := by
          have hM0_eq : Matrix.mulVec M0 vd i0 =
              γ * ∑ j, (repMatrix I b h : Matrix (Fin m) (Fin m) C) i0 j * vd j := by
            rw [show M0 = γ • (repMatrix I b h : Matrix (Fin m) (Fin m) C) from rfl,
              Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          rw [hM0_eq, map_mul, map_sum]
          simp only [map_mul]
        have hsplit : rhs_vec i0 - RatFunc.C (Matrix.mulVec M0 vd i0) =
            (c_unit - RatFunc.C γ) * Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i0 +
            RatFunc.C γ * ∑ j, ((B : Matrix _ _ _) i0 j -
              RatFunc.C ((repMatrix I b h : Matrix _ _ _) i0 j)) * (vK j * u ^ d) +
            RatFunc.C γ * ∑ j, RatFunc.C ((repMatrix I b h : Matrix _ _ _) i0 j) *
              (vK j * u ^ d - RatFunc.C (vd j)) := by
          rw [hM_eq]
          simp only [rhs_vec, Matrix.mulVec, dotProduct, Finset.mul_sum]
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit]
        have hsum_le : ∀ (s : Finset (Fin m)) (f : Fin m → RatFunc C),
            (∀ j ∈ s, RatFunc.inftyValuation C (f j) ≤ 1) →
            RatFunc.inftyValuation C (∑ j ∈ s, f j) ≤ 1 := by
          intro s f hf
          induction s using Finset.induction with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj]
            exact ((RatFunc.inftyValuation C).map_add _ _).trans
              (max_le (hf j (Finset.mem_insert_self j s))
                (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))
        have hsum_lt : ∀ (s : Finset (Fin m)) (f : Fin m → RatFunc C),
            (∀ j ∈ s, RatFunc.inftyValuation C (f j) < 1) →
            RatFunc.inftyValuation C (∑ j ∈ s, f j) < 1 := by
          intro s f hf
          induction s using Finset.induction with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj]
            exact lt_of_le_of_lt ((RatFunc.inftyValuation C).map_add _ _)
              (max_lt (hf j (Finset.mem_insert_self j s))
                (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))
        refine lt_of_le_of_lt ((RatFunc.inftyValuation C).map_add _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt ((RatFunc.inftyValuation C).map_add _ _) (max_lt ?_ ?_)
          · rw [map_mul]
            have hmv_le : RatFunc.inftyValuation C
                (Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i0) ≤ 1 := by
              rw [Matrix.mulVec, dotProduct]
              refine hsum_le Finset.univ _ fun j _ ↦ ?_
              rw [map_mul]
              exact mul_le_one' (hinf_ord _ (hB_mem i0 j)) (hinf_ord _ (h_v_mem j))
            exact mul_lt_one_of_lt_of_le h_cu_lt hmv_le
          · rw [map_mul, RatFunc.inftyValuation.C _ hγ_ne, one_mul]
            refine hsum_lt Finset.univ _ fun j _ ↦ ?_
            rw [map_mul]
            exact mul_lt_one_of_lt_of_le (lt_of_le_of_lt (isOrderMinusTwo_iff.mp (hjet_rep i0 j))
              (WithZero.coe_lt_coe.mpr (by decide))) (hinf_ord _ (h_v_mem j))
        · rw [map_mul, RatFunc.inftyValuation.C _ hγ_ne, one_mul]
          refine hsum_lt Finset.univ _ fun j _ ↦ ?_
          rw [map_mul, mul_comm]
          exact mul_lt_one_of_lt_of_le (hv_ord_i j)
            (hinf_ord (RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) i0 j)) (by
              rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _))
      have hsum : rhs_vec i0 = RatFunc.C (Matrix.mulVec M0 vd i0) +
          (rhs_vec i0 - RatFunc.C (Matrix.mulVec M0 vd i0)) := by ring
      rw [hsum]
      exact inftyValuation_add_eq_of_lt (RatFunc.inftyValuation.C _ hi0) hdiff_lt
    have hv_eq := congrArg (RatFunc.inftyValuation C) (congrFun hvec_eq i0)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X_zpow,
      hrhs_val, mul_one] at hv_eq
    have hlhs_le : WithZero.exp e_sum ≤ 1 := by
      rw [← hv_eq]
      exact hlhs_val
    have he_le : e_sum ≤ 0 := WithZero.coe_le_coe.mp hlhs_le
    have h_sv_top :
        ∀ i, RatFunc.inftyValuation C (lhs_vec i - RatFunc.C (vd i)) < 1 := fun i ↦ by
      have hdeg_sh : (Polynomial.shiftEquiv C (v i)).natDegree ≤ d :=
        shiftEquiv_natDegree_le (v i) d (hdeg_le i)
      have h1 := poly_mul_X_inv_pow_isOrderMinusTwo (Polynomial.shiftEquiv C (v i)) d hdeg_sh
      have htop := (shiftEquiv_coeff_top_and_sub (v i) d (hdeg_le i)).1
      have hsplit : lhs_vec i - RatFunc.C (vd i) =
          (lhs_vec i - (RatFunc.C ((Polynomial.shiftEquiv C (v i)).coeff d) +
            RatFunc.C (if d = 0 then 0 else (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) * u)) +
            RatFunc.C (if d = 0 then 0 else
              (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) * u := by
        simp only [lhs_vec, vK, shiftHom_algebraMap, vd, htop, u]; ring
      rw [hsplit]
      refine lt_of_le_of_lt ((RatFunc.inftyValuation C).map_add _ _) (max_lt ?_ ?_)
      · rw [isOrderMinusTwo_iff] at h1
        have h1' : RatFunc.inftyValuation C
            (lhs_vec i - (RatFunc.C ((Polynomial.shiftEquiv C (v i)).coeff d) +
              RatFunc.C
                (if d = 0 then 0 else (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) * u)) ≤
            WithZero.coe (Multiplicative.ofAdd (-2 : ℤ)) := by
          simpa only [lhs_vec, vK, shiftHom_algebraMap, u] using h1
        exact lt_of_le_of_lt h1' (WithZero.coe_lt_coe.mpr (by decide))
      · by_cases hb0 : (if d = 0 then 0 else (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) = 0
        · simp [hb0]
        · rw [map_mul, RatFunc.inftyValuation.C _ hb0, inftyValuation_X_inv, one_mul]
          exact WithZero.coe_lt_coe.mpr (by decide)
    have hrhs_le : ∀ i, RatFunc.inftyValuation C (rhs_vec i) ≤ 1 := fun i ↦ by
      have hjet_rep :=
        (hasZeroFirstJetAtInfty_iff).mp (hasZeroFirstJetAtInfty_repMatrix I A h hjet b)
      have hB_mem :
          ∀ r s, (B : Matrix (Fin m) (Fin m) (RatFunc C)) r s ∈ inftySubring C := fun r s ↦ by
        have hc :
            RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) r s) ∈ inftySubring C := by
          rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem _
        have hsum : (B : Matrix (Fin m) (Fin m) (RatFunc C)) r s =
            ((B : Matrix (Fin m) (Fin m) (RatFunc C)) r s -
              RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) r s)) +
              RatFunc.C ((repMatrix I b h : Matrix (Fin m) (Fin m) C) r s) := by ring
        rw [hsum]
        exact add_mem (mem_inftySubring_of_isOrderMinusTwo (hjet_rep r s)) hc
      have hsum_le : ∀ (s : Finset (Fin m)) (f : Fin m → RatFunc C),
          (∀ j ∈ s, RatFunc.inftyValuation C (f j) ≤ 1) →
          RatFunc.inftyValuation C (∑ j ∈ s, f j) ≤ 1 := by
        intro s f hf
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          exact ((RatFunc.inftyValuation C).map_add _ _).trans
            (max_le (hf j (Finset.mem_insert_self j s))
              (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))
      have hmv_le : RatFunc.inftyValuation C
          (Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i) ≤ 1 := by
        rw [Matrix.mulVec, dotProduct]
        refine hsum_le Finset.univ _ fun j _ ↦ ?_
        rw [map_mul]
        exact mul_le_one' (hinf_ord _ (hB_mem i j)) (hinf_ord _ (h_v_mem j))
      rw [show rhs_vec i = c_unit * _ from rfl, map_mul]
      exact mul_le_one' h_cu_val.le hmv_le
    obtain ⟨i1, hi1⟩ := Function.ne_iff.mp hvd_ne
    have hlhs_i1 : RatFunc.inftyValuation C (lhs_vec i1) = 1 := by
      have hsum : lhs_vec i1 = RatFunc.C (vd i1) + (lhs_vec i1 - RatFunc.C (vd i1)) := by ring
      rw [hsum]
      exact inftyValuation_add_eq_of_lt (RatFunc.inftyValuation.C _ hi1) (h_sv_top i1)
    have hv1 := congrArg (RatFunc.inftyValuation C) (congrFun hvec_eq i1)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X_zpow, hlhs_i1] at hv1
    have hge_one : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp e_sum := by
      rw [hv1]
      exact mul_le_of_le_one_right bot_le (hrhs_le i1)
    have he_ge : 0 ≤ e_sum := WithZero.coe_le_coe.mp hge_one
    exact le_antisymm he_le he_ge
  rw [he_sum, zpow_zero, one_mul] at hc_split
  rw [hc_split] at hshift_vec
  let q : C := ∑ s ∈ P, (k s : C) * s
  let M0 : Matrix (Fin m) (Fin m) C := γ • (repMatrix I b h : Matrix (Fin m) (Fin m) C)
  have hu_mem : u ∈ inftySubring C := by
    rw [mem_inftySubring, inftyValuation_X_inv]
    exact WithZero.coe_le_coe.mpr (by decide)
  have hc_mem : ∀ x : C, RatFunc.C x ∈ inftySubring C := fun x ↦ by
    rw [← RatFunc.algebraMap_eq_C]
    exact (inftySubring C).algebraMap_mem x
  have hjet_rep := (hasZeroFirstJetAtInfty_iff).mp (hasZeroFirstJetAtInfty_repMatrix I A h hjet b)
  have hv_exp :
      ∀ j, IsOrderMinusTwo (vK j * u ^ d - (RatFunc.C (vd j) + RatFunc.C (vd1 j) * u)) :=
    fun j ↦ poly_mul_X_inv_pow_isOrderMinusTwo (v j) d (hdeg_le j)
  have hv_mem : ∀ j, vK j * u ^ d ∈ inftySubring C := fun j ↦ by
    have h1 := mem_inftySubring_of_isOrderMinusTwo (hv_exp j)
    simpa using add_mem h1 (add_mem (hc_mem (vd j)) (mul_mem (hc_mem (vd1 j)) hu_mem))
  have hcu_exp : IsOrderMinusTwo (c_unit - (RatFunc.C γ - RatFunc.C (γ * q) * u)) := by
    have hP := (prod_linearFactor_zpow_isOrderMinusTwo P k).1
    have hid : c_unit - (RatFunc.C γ - RatFunc.C (γ * q) * u) =
        RatFunc.C γ * (∏ s ∈ P, (1 - RatFunc.C s * u) ^ k s - (1 - RatFunc.C q * u)) := by
      simp only [c_unit, q, map_mul]; ring
    rw [hid]
    exact isOrderMinusTwo_mul_of_mem_inftySubring (hc_mem γ) hP
  have hcu_mem : c_unit ∈ inftySubring C :=
    mul_mem (hc_mem γ) (prod_linearFactor_zpow_isOrderMinusTwo P k).2
  have hrhs_exp : ∀ i, IsOrderMinusTwo (c_unit *
      Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i -
      (RatFunc.C (Matrix.mulVec M0 vd i) +
        RatFunc.C (Matrix.mulVec M0 vd1 i - q * Matrix.mulVec M0 vd i) * u)) := by
    intro i
    let hM := (repMatrix I b h : Matrix (Fin m) (Fin m) C)
    have hmv_exp : IsOrderMinusTwo (Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i -
        (RatFunc.C (Matrix.mulVec hM vd i) + RatFunc.C (Matrix.mulVec hM vd1 i) * u)) := by
      have hid : Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i -
          (RatFunc.C (Matrix.mulVec hM vd i) + RatFunc.C (Matrix.mulVec hM vd1 i) * u) =
          ∑ j, ((B : Matrix _ _ _) i j - RatFunc.C (hM i j)) * (vK j * u ^ d) +
          ∑ j, RatFunc.C (hM i j) *
            (vK j * u ^ d - (RatFunc.C (vd j) + RatFunc.C (vd1 j) * u)) := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hid]
      have hsum_ord : ∀ (s : Finset (Fin m)) (f : Fin m → RatFunc C),
          (∀ j ∈ s, IsOrderMinusTwo (f j)) → IsOrderMinusTwo (∑ j ∈ s, f j) := by
        intro s f hf
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          exact isOrderMinusTwo_add (hf j (Finset.mem_insert_self j s))
            (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
      exact isOrderMinusTwo_add
        (hsum_ord Finset.univ _ fun j _ ↦ by
          rw [mul_comm]
          exact isOrderMinusTwo_mul_of_mem_inftySubring (hv_mem j) (hjet_rep i j))
        (hsum_ord Finset.univ _ fun j _ ↦
          isOrderMinusTwo_mul_of_mem_inftySubring (hc_mem (hM i j)) (hv_exp j))
    let S_mv := Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i
    let a0 := Matrix.mulVec hM vd i
    let a1 := Matrix.mulVec hM vd1 i
    have hid2 : c_unit * S_mv - (RatFunc.C (Matrix.mulVec M0 vd i) +
        RatFunc.C (Matrix.mulVec M0 vd1 i - q * Matrix.mulVec M0 vd i) * u) =
        c_unit * (S_mv - (RatFunc.C a0 + RatFunc.C a1 * u)) +
        (c_unit - (RatFunc.C γ - RatFunc.C (γ * q) * u)) * (RatFunc.C a0 + RatFunc.C a1 * u) -
        RatFunc.C (γ * q * a1) * u ^ 2 := by
      have hm0 : Matrix.mulVec M0 vd i = γ * a0 := by simp [M0, hM, a0, Matrix.smul_mulVec]
      have hm1 : Matrix.mulVec M0 vd1 i = γ * a1 := by simp [M0, hM, a1, Matrix.smul_mulVec]
      rw [hm0, hm1]
      simp only [map_sub, map_mul]
      ring
    rw [hid2]
    have ha_mem : RatFunc.C a0 + RatFunc.C a1 * u ∈ inftySubring C :=
      add_mem (hc_mem a0) (mul_mem (hc_mem a1) hu_mem)
    exact isOrderMinusTwo_sub
      (isOrderMinusTwo_add (isOrderMinusTwo_mul_of_mem_inftySubring hcu_mem hmv_exp)
        (by rw [mul_comm]; exact isOrderMinusTwo_mul_of_mem_inftySubring ha_mem hcu_exp))
      (isOrderMinusTwo_C_mul_X_inv_sq (γ * q * a1))
  have hlhs_exp : ∀ i, IsOrderMinusTwo (shiftHom C (vK i) * u ^ d -
      (RatFunc.C (vd i) + RatFunc.C (if d = 0 then 0 else (d : C) * vd i + vd1 i) * u)) := by
    intro i
    have hdeg_sh : (Polynomial.shiftEquiv C (v i)).natDegree ≤ d :=
      shiftEquiv_natDegree_le (v i) d (hdeg_le i)
    have h1 := poly_mul_X_inv_pow_isOrderMinusTwo (Polynomial.shiftEquiv C (v i)) d hdeg_sh
    obtain ⟨htop, hsub⟩ := shiftEquiv_coeff_top_and_sub (v i) d (hdeg_le i)
    have heq_ite : (if d = 0 then (0 : C) else (Polynomial.shiftEquiv C (v i)).coeff (d - 1)) =
        (if d = 0 then 0 else (d : C) * vd i + vd1 i) := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp [hd0, vd, vd1, hsub (Nat.pos_of_ne_zero hd0)]
    rw [htop, heq_ite] at h1
    simpa only [vK, shiftHom_algebraMap, u, vd] using h1
  have hcmp : ∀ i, vd i = Matrix.mulVec M0 vd i ∧
      (if d = 0 then (0 : C) else (d : C) * vd i + vd1 i) =
        Matrix.mulVec M0 vd1 i - q * Matrix.mulVec M0 vd i := by
    intro i
    have heq_i : shiftHom C (vK i) * u ^ d =
        c_unit * Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i := by
      have hi := congrFun hshift_vec i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum] at hi ⊢
      rw [hi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiff := isOrderMinusTwo_sub (hrhs_exp i) (hlhs_exp i)
    rw [heq_i] at hdiff
    have hclean : RatFunc.C (vd i - Matrix.mulVec M0 vd i) +
        RatFunc.C ((if d = 0 then (0 : C) else (d : C) * vd i + vd1 i) -
          (Matrix.mulVec M0 vd1 i - q * Matrix.mulVec M0 vd i)) * u =
        (c_unit * Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i -
          (RatFunc.C (Matrix.mulVec M0 vd i) +
            RatFunc.C (Matrix.mulVec M0 vd1 i - q * Matrix.mulVec M0 vd i) * u)) -
        (c_unit * Matrix.mulVec (B : Matrix _ _ _) (fun j ↦ vK j * u ^ d) i -
          (RatFunc.C (vd i) + RatFunc.C (if d = 0 then 0 else (d : C) * vd i + vd1 i) * u)) := by
      simp only [map_sub]; ring
    rw [← hclean] at hdiff
    obtain ⟨h0, h1⟩ := eq_zero_of_isOrderMinusTwo_C_add_C_mul_X_inv hdiff
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  have hM0_vd : Matrix.toLin' M0 vd = vd := by
    ext i
    simpa [Matrix.toLin'_apply] using (hcmp i).1.symm
  have hd_zero : d = 0 := by
    by_contra hd0
    have hrel : ((d : C) + q) • vd =
        (Matrix.toLin' M0 - (LinearMap.id : Module.End C (Fin m → C))) vd1 := by
      ext i
      have h1 := (hcmp i).2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0, ← (hcmp i).1] at h1
      simp only [Pi.smul_apply, smul_eq_mul, LinearMap.sub_apply, Matrix.toLin'_apply,
        LinearMap.id_apply, Pi.sub_apply]
      linear_combination h1
    have hM0_ss : Module.End.IsSemisimple (Matrix.toLin' M0) := by
      have hss_rep := (isSemisimple_repMatrix I h hss b).1
      rw [show Matrix.toLin' M0 =
        γ • Matrix.toLin' (repMatrix I b h : Matrix (Fin m) (Fin m) C) from by
        ext x i; simp [M0, Matrix.toLin'_apply]]
      exact Module.End.IsSemisimple_smul γ hss_rep
    have hzero_smul := eq_zero_of_isSemisimple_sub_one hM0_ss
      (by rw [map_smul, hM0_vd]) hrel
    have hsum0 : (d : C) + q = 0 := by
      by_contra hne
      apply hvd_ne
      ext i
      have hi := congrFun hzero_smul i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hne
    have h1_span : (1 : C) ∈ Submodule.span ℚ ((P : Finset C) : Set C) := by
      have hd_cast_ne : (d : C) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have h1_eq : (1 : C) = ∑ s ∈ P, ((-(k s : ℚ) / (d : ℚ)) • s) := by
        apply mul_left_cancel₀ hd_cast_ne
        rw [mul_one, Finset.mul_sum]
        have hq_eq : (d : C) = -∑ s ∈ P, (k s : C) * s := eq_neg_of_add_eq_zero_left hsum0
        conv_lhs => rw [hq_eq]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Rat.smul_def]
        push_cast
        field_simp [hd_cast_ne]
      rw [h1_eq]
      exact Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span hs)
    exact hnotspan h1_span
  have hv_const : vK = fun i ↦ RatFunc.C (vd i) := by
    ext i
    have hle := hd_zero ▸ hdeg_le i
    have hv0 := Polynomial.eq_C_of_natDegree_le_zero hle
    simp only [vK, vd, hd_zero]
    rw [hv0, RatFunc.algebraMap_C, Polynomial.coeff_C_zero]
  let w₀ : V := b.equivFun.symm vd
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    apply hvd_ne
    have h1 : b.equivFun w₀ = vd := b.equivFun.apply_symm_apply vd
    rw [h0, map_zero] at h1
    exact h1.symm
  refine ⟨C ∙ w₀, finrank_span_singleton hw₀_ne, ?_⟩
  rw [Submodule.baseChange_span, Set.image_singleton]
  have h1w : (1 : RatFunc C) ⊗ₜ[C] w₀ = e.symm vK := by
    apply e.injective
    rw [e.apply_symm_apply, hv_const]
    ext i
    have hw_rep : b.equivFun w₀ i = vd i := congrFun (b.equivFun.apply_symm_apply vd) i
    simp only [Module.Basis.equivFun_apply] at hw_rep
    simp [e, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, hw_rep,
      Algebra.smul_def, mul_one, RatFunc.algebraMap_eq_C]
  change L = RatFunc C ∙ ((1 : RatFunc C) ⊗ₜ[C] w₀)
  rw [h1w]
  apply le_antisymm
  · intro z hz
    have hzL' : e z ∈ L' := ⟨z, hz, rfl⟩
    rw [hv_span, Submodule.mem_span_singleton] at hzL'
    obtain ⟨r, hr⟩ := hzL'
    rw [Submodule.mem_span_singleton]
    refine ⟨r, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact hr
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hvK_mem

/-! ### $\mathrm{GL}_2$ Non-Semisimple Example and Translation-Invariant Form (Remarks 2.6--2.7) -/

/-- **Example (Section 2)**: For $G = \mathrm{GL}_2$ and $A = \begin{pmatrix} 1 & 1 \\ 0 & 1
\end{pmatrix}$, the line $L = K (x, 1)^{\mathsf{T}}$ is rational difference-invariant, has
$\mathcal{P}(A) = \varnothing$ and $A(x) = h + O(x^{-2})$ with $h = A$, yet $h$ is not semisimple
and $L$ is not the scalar extension of any $C$-line. -/
theorem example_glTwo_nonconstant_line {C : Type u} [Field C] [CharZero C] :
    let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C 2
    let _ : TauCeti.Comodule C (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal) (Fin 2 → C) :=
      TauCeti.GeneralLinear.corestrictStandardComodule C 2
        (_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
    let A_mat : Matrix (Fin 2) (Fin 2) (RatFunc C) := !![1, 1; 0, 1]
    let A_gl : Matrix.GeneralLinearGroup (Fin 2) (RatFunc C) :=
      Matrix.GeneralLinearGroup.mk'' A_mat (by simp [A_mat, Matrix.det_fin_two])
    let h_mat : Matrix (Fin 2) (Fin 2) C := !![1, 1; 0, 1]
    let h_gl : Matrix.GeneralLinearGroup (Fin 2) C :=
      Matrix.GeneralLinearGroup.mk'' h_mat (by simp [h_mat, Matrix.det_fin_two])
    let A_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H ⊥ (CommAlgCat.of C (RatFunc C)) :=
      ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm A_gl,
        by rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; simp⟩
    let h_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H ⊥ (CommAlgCat.of C C) :=
      ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm h_gl,
        by rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; simp⟩
    let v : RatFunc C ⊗[C] (Fin 2 → C) :=
      RatFunc.X ⊗ₜ[C] Pi.single 0 1 + (1 : RatFunc C) ⊗ₜ[C] Pi.single 1 1
    let L : Submodule (RatFunc C) (RatFunc C ⊗[C] (Fin 2 → C)) := (RatFunc C) ∙ v
    IsRationalDifferenceInvariantLine (⊥ : TauCeti.HopfIdeal C H) A_pt (Fin 2 → C) L ∧
      poleSet (TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1) = ∅ ∧
      HasZeroFirstJetAtInfty
        (TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1 : Matrix (Fin 2) (Fin 2) (RatFunc C))
        (TauCeti.GeneralLinear.pointsMulEquiv 2 h_pt.1 : Matrix (Fin 2) (Fin 2) C) ∧
      ¬ TauCeti.HopfAlgebra.IsSemisimplePoint
          (liftSubgroupPoint (⊥ : TauCeti.HopfIdeal C H) h_pt) ∧
      ¬ ∃ L₀ : Submodule C (Fin 2 → C),
          Module.finrank C L₀ = 1 ∧ L = L₀.baseChange (RatFunc C) := by
  dsimp only
  let H := TauCeti.GeneralLinear.coordinateHopfAlgebra C 2
  let _ : TauCeti.Comodule C (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal) (Fin 2 → C) :=
    TauCeti.GeneralLinear.corestrictStandardComodule C 2
      (_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
  let A_mat : Matrix (Fin 2) (Fin 2) (RatFunc C) := !![1, 1; 0, 1]
  let A_gl : Matrix.GeneralLinearGroup (Fin 2) (RatFunc C) :=
    Matrix.GeneralLinearGroup.mk'' A_mat (by simp [A_mat, Matrix.det_fin_two])
  let h_mat : Matrix (Fin 2) (Fin 2) C := !![1, 1; 0, 1]
  let h_gl : Matrix.GeneralLinearGroup (Fin 2) C :=
    Matrix.GeneralLinearGroup.mk'' h_mat (by simp [h_mat, Matrix.det_fin_two])
  let A_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H ⊥ (CommAlgCat.of C (RatFunc C)) :=
    ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm A_gl,
      by rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; simp⟩
  let h_pt : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H ⊥ (CommAlgCat.of C C) :=
    ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm h_gl,
      by rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; simp⟩
  let v : RatFunc C ⊗[C] (Fin 2 → C) :=
    RatFunc.X ⊗ₜ[C] Pi.single 0 1 + (1 : RatFunc C) ⊗ₜ[C] Pi.single 1 1
  let L : Submodule (RatFunc C) (RatFunc C ⊗[C] (Fin 2 → C)) := (RatFunc C) ∙ v
  let b : Module.Basis (Fin 2) C (Fin 2 → C) := Pi.basisFun C (Fin 2)
  let e : (RatFunc C ⊗[C] (Fin 2 → C)) ≃ₗ[RatFunc C] (Fin 2 → RatFunc C) :=
    (b.baseChange (RatFunc C)).equivFun
  have hrep_eq : ∀ {S : CommAlgCat.{u} C}
      (g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup H ⊥ S),
      repMatrix ⊥ b g = TauCeti.GeneralLinear.pointsMulEquiv 2 g.1 := by
    intro S g
    let _ : TauCeti.Comodule C H (Fin 2 → C) := TauCeti.GeneralLinear.standardComodule C 2
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [coe_repMatrix_apply, TauCeti.Comodule.coefficientMatrix_corestrict,
      TauCeti.GeneralLinear.coefficientMatrix_basisFun, Matrix.map_apply]
    have hpt : (liftSubgroupPoint ⊥ g).ofConv
        ((_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
          (TauCeti.GeneralLinear.genericMatrix C 2 i j)) =
        g.1.ofConv (TauCeti.GeneralLinear.genericMatrix C 2 i j) := by
      have hq := congrArg (fun p : WithConv (H →ₐ[C] S) ↦
          p.ofConv (TauCeti.GeneralLinear.genericMatrix C 2 i j))
        (quotientPointsHom_liftSubgroupPoint ⊥ g)
      erw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
        AlgHom.comp_apply] at hq
      exact hq
    change (liftSubgroupPoint ⊥ g).ofConv
        ((_root_.CommHopfAlgCat.mkQuotient H ⊥).hom
          (TauCeti.GeneralLinear.genericMatrix C 2 i j)) =
      _
    rw [hpt, TauCeti.GeneralLinear.pointsMulEquiv_apply,
      TauCeti.GeneralLinear.pointToGeneralLinear_apply,
      TauCeti.GeneralLinear.genericMatrix_apply]
  have hA_eq : (repMatrix ⊥ b A_pt : Matrix (Fin 2) (Fin 2) (RatFunc C)) = A_mat := by
    rw [hrep_eq A_pt]
    simp [A_pt, A_gl]
  have hh_eq : (repMatrix ⊥ b h_pt : Matrix (Fin 2) (Fin 2) C) = h_mat := by
    rw [hrep_eq h_pt]
    simp [h_pt, h_gl]
  have hev : e v = ![RatFunc.X, 1] := by
    ext i
    fin_cases i <;> simp [e, b, v, Module.Basis.equivFun_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : e v (1 : Fin 2) = e 0 (1 : Fin 2) := congrFun (congrArg (⇑e) hv0) (1 : Fin 2)
    rw [hev, map_zero, Pi.zero_apply, Matrix.cons_val_one] at h1
    exact one_ne_zero h1
  have hinv : ∀ z ∈ L,
      (TauCeti.Comodule.pointsAction (Fin 2 → C) (liftSubgroupPoint ⊥ A_pt)).symm
      (shiftTensor C (Fin 2 → C) z) ∈ L := by
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨f, rfl⟩ := hz
    have hsh : shiftTensor C (Fin 2 → C) (f • v) =
        shiftAut C f • shiftTensor C (Fin 2 → C) v := by
      simp [v, shiftTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, shiftAut_X,
        map_add, map_mul]
    have hsv : shiftTensor C (Fin 2 → C) v =
        TauCeti.Comodule.pointsAction (Fin 2 → C) (liftSubgroupPoint ⊥ A_pt) v := by
      apply e.injective
      rw [pointsAction_equivFun ⊥ b A_pt, hA_eq, hev]
      ext i
      rw [shiftTensor_equivFun b v i, hev]
      fin_cases i <;> simp [A_mat]
    rw [hsh, hsv, map_smul, LinearEquiv.symm_apply_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isRationalDifferenceInvariantLine_iff]
    exact ⟨finrank_span_singleton hv_ne, hinv⟩
  · have hA_coe' : (TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1 :
        Matrix (Fin 2) (Fin 2) (RatFunc C)) = !![1, 1; 0, 1] := by
      simp [A_pt, A_gl, A_mat]
    have hA_inv' : (((TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) (RatFunc C)) :
        Matrix (Fin 2) (Fin 2) (RatFunc C)) = !![1, -1; 0, 1] := by
      have hmul : (TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1 :
          Matrix (Fin 2) (Fin 2) (RatFunc C)) * !![1, -1; 0, 1] = 1 := by
        rw [hA_coe']
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hmul_l := congrArg (((((TauCeti.GeneralLinear.pointsMulEquiv 2 A_pt.1)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) (RatFunc C)) :
        Matrix (Fin 2) (Fin 2) (RatFunc C))) * ·) hmul
      rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at hmul_l
      exact hmul_l.symm
    ext s
    simp only [Finset.notMem_empty, iff_false, mem_poleSet_iff, not_exists, not_or, not_not,
      hasNoPoleAt_iff]
    intro i j
    rw [hA_coe', hA_inv']
    have hm1 : ¬Polynomial.eval s (-1 : RatFunc C).denom = 0 := by
      rw [← map_one RatFunc.C, ← map_neg, RatFunc.denom_C]
      simp
    fin_cases i <;> fin_cases j <;> simp [hm1]
  · rw [hasZeroFirstJetAtInfty_iff]
    intro i j
    simp only [MulEquiv.apply_symm_apply]
    change IsOrderMinusTwo ((A_mat i j : RatFunc C) - RatFunc.C (h_mat i j))
    fin_cases i <;> fin_cases j <;> simp [A_mat, h_mat]
  · intro hss
    have hend := (isSemisimple_repMatrix ⊥ h_pt hss b).1
    rw [hh_eq] at hend
    set T : Module.End C (Fin 2 → C) :=
      Matrix.toLin' h_mat - algebraMap C (Module.End C (Fin 2 → C)) 1
    have hT_ss : T.IsSemisimple :=
      (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : C))).mpr hend
    have hT_nil : IsNilpotent T := ⟨2, by
      apply LinearMap.ext
      intro w
      ext i
      have hx : ∀ y : Fin 2 → C, T y = ![y 1, 0] := fun y ↦ by
        ext j
        fin_cases j <;>
          simp [T, h_mat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      simp only [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply,
        Pi.zero_apply]
      rw [hx (T w), hx w]
      fin_cases i <;> simp⟩
    have hT0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hT_nil hT_ss
    have h10 := congrFun (LinearMap.congr_fun hT0 (Pi.single 1 1)) 0
    simp [T, h_mat, Matrix.toLin'_apply] at h10
  · rintro ⟨L₀, hL₀_dim, hL_eq⟩
    have hL₀_ne : L₀ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hL₀_dim; omega
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₀_ne
    have h1w : (1 : RatFunc C) ⊗ₜ[C] w₀ ∈ L := by
      change _ ∈ RatFunc C ∙ v
      rw [show RatFunc C ∙ v = Submodule.baseChange (RatFunc C) L₀ from hL_eq]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hw₀_mem
    rw [Submodule.mem_span_singleton] at h1w
    obtain ⟨f, hf⟩ := h1w
    have hf0 := congrFun (congrArg e hf) 0
    have hf1 := congrFun (congrArg e hf) 1
    rw [map_smul, hev] at hf0 hf1
    simp only [e, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, b,
      Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Algebra.smul_def, mul_one, RatFunc.algebraMap_eq_C] at hf0 hf1
    have hw1_ne : w₀ 1 ≠ 0 := by
      intro hw1
      rw [hw1, map_zero] at hf1
      rw [hf1, zero_mul] at hf0
      apply hw₀_ne
      ext i
      fin_cases i
      · exact (RatFunc.C_injective (by simpa using hf0.symm))
      · exact hw1
    let _ : DecidableEq (RatFunc C) := Classical.decEq _
    have hv_eq : RatFunc.C (w₀ 1) * RatFunc.X = RatFunc.C (w₀ 0) := by
      rw [← hf1]
      exact hf0
    have hval := congrArg (RatFunc.inftyValuation C) hv_eq
    rw [map_mul, RatFunc.inftyValuation.C _ hw1_ne, RatFunc.inftyValuation.X, one_mul] at hval
    have hc_le : RatFunc.inftyValuation C (RatFunc.C (w₀ 0)) ≤ 1 := by
      by_cases hw0 : w₀ 0 = 0
      · simp [hw0]
      · rw [RatFunc.inftyValuation.C _ hw0]
    rw [← hval] at hc_le
    exact absurd hc_le (not_le_of_gt (WithZero.coe_lt_coe.mpr (by decide)))

/-- **Remark 2.7** (`\label{result_original_3_3}`): When $\mathcal{P}$ is nonempty and
$s_0 \in \mathcal{P}$, the non-containment $1 \notin \mathrm{span}_{\mathbb{Q}}
\{s - s_0 : s \in \mathcal{P}\}$ is equivalent to
$\bigl\{\sum_{s \in \mathcal{P}} k_s s :
k_s \in \mathbb{Z},\ \sum_{s \in \mathcal{P}} k_s = 0\bigr\}
\cap \mathbb{Z} = \{0\}$. -/
theorem remark_translation_invariant_iff {C : Type*} [Field C] [CharZero C]
    (P : Finset C) {s₀ : C} (hs₀ : s₀ ∈ P) :
    (1 : C) ∉ Submodule.span ℚ {x : C | ∃ s ∈ P, x = s - s₀} ↔
      ({z : C | ∃ k : P → ℤ, (∑ s, k s) = 0 ∧ (∑ s, (k s : C) * s.1) = z} ∩
        Set.range (Int.cast : ℤ → C)) = {0} := by
  classical
  constructor
  · intro hnot
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, hksum, hkval⟩, n, rfl⟩
      by_contra hn0
      have hn : n ≠ 0 := fun h ↦ hn0 (by simp [h])
      apply hnot
      have h1_eq : (1 : C) = ∑ s : P, ((k s : ℚ) / (n : ℚ)) • (s.1 - s₀) := by
        have hnC : (n : C) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hsub : ∑ s : P, (k s : C) * (s.1 - s₀) = (n : C) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hkval]
          have h0 : (∑ s : P, (k s : C)) = 0 := by exact_mod_cast hksum
          rw [h0, zero_mul, sub_zero]
        calc (1 : C) = (n : C)⁻¹ * (n : C) := (inv_mul_cancel₀ hnC).symm
          _ = (n : C)⁻¹ * ∑ s : P, (k s : C) * (s.1 - s₀) := by rw [hsub]
          _ = ∑ s : P, ((k s : ℚ) / (n : ℚ)) • (s.1 - s₀) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Rat.smul_def]
            push_cast
            ring
      rw [h1_eq]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s.1, s.2, rfl⟩)
    · rintro rfl
      refine ⟨⟨0, by simp, by simp⟩, 0, by simp⟩
  · intro hset h1
    have hrange : {x : C | ∃ s ∈ P, x = s - s₀} = Set.range (fun s : P ↦ s.1 - s₀) := by
      ext x; simp [eq_comm]
    rw [hrange, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨q, hq⟩ := h1
    let D : ℕ := ∏ s : P, (q s).den
    have hD_pos : 0 < D := Finset.prod_pos fun s _ ↦ (q s).den_pos
    let a : P → ℤ := fun s ↦
      if s.1 = s₀ then 0 else (q s).num * ((D / (q s).den : ℕ) : ℤ)
    let p₀ : P := ⟨s₀, hs₀⟩
    let k : P → ℤ := fun s ↦
      if s.1 = s₀ then - ∑ t ∈ Finset.univ.filter (fun t : P ↦ t.1 ≠ s₀), a t else a s
    have hksum : ∑ s : P, k s = 0 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P)
        (fun s : P ↦ s.1 = s₀) k
      have huniq : Finset.univ.filter (fun s : P ↦ s.1 = s₀) = {p₀} := by
        ext s; simp [p₀, Subtype.ext_iff]
      rw [huniq, Finset.sum_singleton] at hsplit
      have hk0 : k p₀ = - ∑ t ∈ Finset.univ.filter (fun t : P ↦ t.1 ≠ s₀), a t := by
        simp [k, p₀]
      have hk1 : ∑ s ∈ Finset.univ.filter (fun s : P ↦ ¬ s.1 = s₀), k s =
          ∑ t ∈ Finset.univ.filter (fun t : P ↦ t.1 ≠ s₀), a t :=
        Finset.sum_congr rfl fun s hs ↦ by
          have hne := (Finset.mem_filter.mp hs).2
          simp [k, hne]
      rw [← hsplit, hk0, hk1, neg_add_cancel]
    have ha_cast :
        ∀ s : P, s.1 ≠ s₀ → ((a s : ℚ) : C) = ((q s * (D : ℚ) : ℚ) : C) := by
      intro s hs
      have hdvd : (q s).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
      have hq_mul : (a s : ℚ) = q s * (D : ℚ) := by
        have hden : ((q s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q s).den_pos.ne'
        have ha_def : a s = (q s).num * ((D / (q s).den : ℕ) : ℤ) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hs
        rw [ha_def, Int.cast_mul, Int.cast_natCast,
          Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (q s).den_pos.ne'),
          ← Rat.mul_den_eq_num]
        field_simp [hden]
      rw [hq_mul]
    have hkval : ∑ s : P, (k s : C) * s.1 = (D : C) := by
      have h0 : ∑ s : P, (k s : C) * s.1 = ∑ s : P, (k s : C) * (s.1 - s₀) := by
        have hsum0 : (∑ s : P, (k s : C)) = 0 := by exact_mod_cast hksum
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
      rw [h0]
      have hsum_nz : ∑ s : P, (k s : C) * (s.1 - s₀) =
          ∑ s : P, ((q s * (D : ℚ) : ℚ) : C) * (s.1 - s₀) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s.1 = s₀
        · simp [hs]
        · have hk_eq : k s = a s := ite_eq_right_iff.mpr fun h ↦ absurd h hs
          rw [hk_eq, ← ha_cast s hs]
          simp
      rw [hsum_nz]
      calc ∑ s : P, ((q s * (D : ℚ) : ℚ) : C) * (s.1 - s₀)
          = (D : C) * ∑ s : P, q s • (s.1 - s₀) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Rat.smul_def]
            push_cast
            ring
        _ = (D : C) := by rw [hq, mul_one]
    have hD_in : (D : C) ∈
        ({z : C | ∃ k : P → ℤ, (∑ s, k s) = 0 ∧ (∑ s, (k s : C) * s.1) = z} ∩
          Set.range (Int.cast : ℤ → C)) :=
      ⟨⟨k, hksum, hkval⟩, (D : ℤ), by simp⟩
    rw [hset, Set.mem_singleton_iff] at hD_in
    exact (Nat.cast_ne_zero.mpr hD_pos.ne') hD_in


end

end Papers.arxiv_2611_11397
