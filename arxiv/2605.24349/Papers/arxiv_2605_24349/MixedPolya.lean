/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.Defs
public import Papers.arxiv_2605_24349.PreserverSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Mixed Pólya Problem and Zero Locus of the $q$-Permanent

Formalization of Section 6 (characterizations, non-integer fixed-$q$ counterexample, coset
decomposition, Remark 6.2 unit-circle behavior, and $n \ge 5$ dihedral obstruction) of
`arXiv:2605.24349v2` inside `namespace Papers.arxiv_2605_24349` under standard Lean axioms.
Low-dimensional counts ($a_2 = 4, a_3 = 15, a_4 = 8$), Appendix A tables, Proposition 6.3,
Table 2, Corollary 6.4, and Example 6.5 are formalized in
`Papers.arxiv_2605_24349.MixedPolyaInvariants`.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

/-! ### 1. Boolean gap, coefficient identity, and universal characterization -/

section Characterization

/-- The boolean gap $\delta_\sigma(M) = \ell(\sigma) - \mathrm{Tr}_\sigma(M)$. -/
def booleanGap {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (σ.invLength : ℝ) - σTrace σ M
theorem booleanGap_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    booleanGap σ M = (σ.invLength : ℝ) - σTrace σ M := by rfl

private lemma invLength_eq_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.invLength = #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) := by
  rw [Equiv.Perm.invLength_def]; congr 1; ext ⟨i, j⟩; simp [Finset.mem_inversions]
theorem permanent_cpowMatrix_hadamard {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (cpowMatrix z M ⊙ A).permanent =
      ∑ σ : Equiv.Perm (Fin n), z ^ ((σTrace σ M : ℝ) : ℂ) * diagProd σ A := by
  rw [← Matrix.qPermanent_one_eq_permanent, qPermanent_cpowMatrix_hadamard hz]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp
theorem det_cpowMatrix_hadamard {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (cpowMatrix z M ⊙ A).det =
      ∑ σ : Equiv.Perm (Fin n),
        (-1 : ℂ) ^ σ.invLength * z ^ ((σTrace σ M : ℝ) : ℂ) * diagProd σ A := by
  rw [← Matrix.qPermanent_neg_one_eq_det, qPermanent_cpowMatrix_hadamard hz]

/-- Coefficient-extraction equivalence for the mixed Pólya identity at any nonzero `q`. -/
theorem mixedConverterProp_iff_coeff {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℝ} :
    mixedConverterProp n q M ↔
      ∀ σ : Equiv.Perm (Fin n),
        q ^ σ.invLength =
          ((1 + q) / 2) * q ^ ((σTrace σ M : ℝ) : ℂ) +
            ((1 - q) / 2) * (-1 : ℂ) ^ σ.invLength * (-q) ^ ((σTrace σ M : ℝ) : ℂ) := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
  rw [mixedConverterProp_iff]
  refine ⟨fun hA ↦ eq_of_sum_diagProd_eq _ _ fun A ↦ ?_, fun hσ A ↦ ?_⟩
  · have h := hA A
    rw [Matrix.qPermanent_def, permanent_cpowMatrix_hadamard hq, det_cpowMatrix_hadamard hnq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h
    simp_rw [← diagProd_def] at h; exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · rw [Matrix.qPermanent_def, permanent_cpowMatrix_hadamard hq, det_cpowMatrix_hadamard hnq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [← diagProd_def, hσ σ]; ring

private lemma neg_mul_cpow_int (q : ℂ) (k : ℤ) :
    (-q) ^ ((k : ℝ) : ℂ) = (-1 : ℂ) ^ k * q ^ k := by
  rw [show ((k : ℝ) : ℂ) = (k : ℂ) by norm_cast, Complex.cpow_intCast,
    show -q = (-1 : ℂ) * q by ring, mul_zpow]
private lemma mixed_coeff_of_int {q : ℂ} (hq : q ≠ 0) (ℓ : ℕ) (k : ℤ) :
    ((1 + q) / 2) * q ^ ((k : ℝ) : ℂ) +
      ((1 - q) / 2) * (-1 : ℂ) ^ ℓ * (-q) ^ ((k : ℝ) : ℂ) =
      if Even ((ℓ : ℤ) + k) then q ^ k else q ^ (k + 1) := by
  rw [neg_mul_cpow_int q k, show ((k : ℝ) : ℂ) = (k : ℂ) by norm_cast, Complex.cpow_intCast]
  have hpow : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ k = (-1 : ℂ) ^ ((ℓ : ℤ) + k) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  rw [show ((1 + q) / 2) * q ^ k + ((1 - q) / 2) * (-1 : ℂ) ^ ℓ * ((-1 : ℂ) ^ k * q ^ k) =
      (q ^ k / 2) * ((1 + q) + (1 - q) * (-1 : ℂ) ^ ((ℓ : ℤ) + k)) by rw [← hpow]; ring]
  split_ifs with hev
  · rw [hev.neg_one_zpow]; ring
  · rw [(Int.not_even_iff_odd.mp hev).neg_one_zpow, zpow_add₀ hq, zpow_one]; ring
private lemma zpow_eq_nat_pow_of_norm_ne_one {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    (ℓ : ℕ) (m : ℤ) (heq : q ^ m = q ^ ℓ) : m = (ℓ : ℤ) := by
  have hnorm : ‖q‖ ^ m = ‖q‖ ^ (ℓ : ℤ) := by simpa [norm_zpow, norm_pow] using congrArg norm heq
  by_contra hne; rcases lt_or_gt_of_ne hq1 with hqlt | hqgt
  · have hinv : 1 < ‖q‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hq)).mpr hqlt
    have hnorm' : (‖q‖⁻¹) ^ (-m) = (‖q‖⁻¹) ^ (-(ℓ : ℤ)) := by
      simp only [_root_.inv_zpow, _root_.zpow_neg, inv_inv, hnorm]
    exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ ne_of_gt (zpow_lt_zpow_right₀ hinv (neg_lt_neg h)) hnorm')
      (fun h ↦ ne_of_lt (zpow_lt_zpow_right₀ hinv (neg_lt_neg h)) hnorm')
  · exact (lt_or_gt_of_ne hne).elim (fun h ↦ ne_of_lt (zpow_lt_zpow_right₀ hqgt h) hnorm)
      (fun h ↦ ne_of_gt (zpow_lt_zpow_right₀ hqgt h) hnorm)
private lemma mixedConverterProp_of_gap {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ σ : Equiv.Perm (Fin n),
      σTrace σ M = (σ.invLength : ℝ) ∨ σTrace σ M = (σ.invLength : ℝ) - 1) :
    mixedConverterProp n q M := by
  rw [mixedConverterProp_iff_coeff hq]; intro σ; rcases hM σ with h | h
  · have hres := mixed_coeff_of_int hq σ.invLength (σ.invLength : ℤ)
    simp only [show Even ((σ.invLength : ℤ) + (σ.invLength : ℤ)) from ⟨_, by ring⟩,
      ↓reduceIte, zpow_natCast] at hres
    rw [← hres]; congr 2 <;> simp [h]
  · have hres := mixed_coeff_of_int hq σ.invLength ((σ.invLength : ℤ) - 1)
    have hnot : ¬ Even ((σ.invLength : ℤ) + ((σ.invLength : ℤ) - 1)) :=
      Int.not_even_iff_odd.mpr ⟨(σ.invLength : ℤ) - 1, by ring⟩
    simp only [hnot, ↓reduceIte, sub_add_cancel, zpow_natCast] at hres
    rw [← hres]; congr 2 <;> (rw [h]; push_cast; ring)

/-- Fixed-`q` integer-trace characterization: for `q ∈ ℂˣ \ S¹` and a matrix `M` with integer
`σ`-traces, `M ∈ mixedExponentsFixed n q` iff `σTrace σ M ∈ {ℓ(σ), ℓ(σ) - 1}` for all `σ`. -/
theorem mem_mixedExponentsFixed_iff_of_int_σTrace {n : ℕ} {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hint : ∀ σ : Equiv.Perm (Fin n), σTrace σ M ∈ Set.range (Int.cast : ℤ → ℝ)) :
    M ∈ mixedExponentsFixed n q ↔
      ∀ σ : Equiv.Perm (Fin n),
        σTrace σ M = (σ.invLength : ℝ) ∨ σTrace σ M = (σ.invLength : ℝ) - 1 := by
  rw [mem_mixedExponentsFixed_iff]
  refine ⟨fun hM σ ↦ ?_, fun hM ↦ mixedConverterProp_of_gap hq hM⟩
  have hcoeff := (mixedConverterProp_iff_coeff hq).mp hM σ; obtain ⟨k, hk⟩ := hint σ
  rw [← hk, mixed_coeff_of_int hq σ.invLength k] at hcoeff; split_ifs at hcoeff with hev
  · left; rw [← hk]
    exact_mod_cast zpow_eq_nat_pow_of_norm_ne_one hq hq1 σ.invLength k hcoeff.symm
  · right; have hk1 := zpow_eq_nat_pow_of_norm_ne_one hq hq1 σ.invLength (k + 1) hcoeff.symm
    rw [← hk, show k = (σ.invLength : ℤ) - 1 by omega]; push_cast; ring

private lemma σTrace_int_of_mixed_at_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h2 : mixedConverterProp n 2 M) (σ : Equiv.Perm (Fin n)) :
    σTrace σ M ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have hcoeff := (mixedConverterProp_iff_coeff (by norm_num : (2 : ℂ) ≠ 0)).mp h2 σ
  set t : ℝ := σTrace σ M
  have h2t : (2 : ℂ) ^ (t : ℂ) = (((2 : ℝ) ^ t : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) t).symm
  have hneg2 : (-2 : ℂ) ^ (t : ℂ) =
      (((2 : ℝ) ^ t : ℝ) : ℂ) * Complex.exp (((t * Real.pi : ℝ) : ℂ) * Complex.I) := by
    have hlog : Complex.log (-2 : ℂ) = (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [Complex.log, show ‖(-2 : ℂ)‖ = 2 by norm_num,
        show (-2 : ℂ).arg = Real.pi by
          simpa using Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0)]
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog, add_mul, Complex.exp_add,
      show Complex.exp ((Real.log 2 : ℂ) * (t : ℂ)) = (((2 : ℝ) ^ t : ℝ) : ℂ) by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_exp]; push_cast; rfl]
    congr 2; push_cast; ring
  have him := congrArg Complex.im hcoeff
  rw [h2t, hneg2,
    show (2 : ℂ) ^ σ.invLength = (((2 : ℝ) ^ σ.invLength : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_im, show ((1 + (2 : ℂ)) / 2) * (((2 : ℝ) ^ t : ℝ) : ℂ) +
      ((1 - (2 : ℂ)) / 2) * (-1 : ℂ) ^ σ.invLength *
        ((((2 : ℝ) ^ t : ℝ) : ℂ) * Complex.exp (((t * Real.pi : ℝ) : ℂ) * Complex.I)) =
      (((3 / 2 * (2 : ℝ) ^ t : ℝ) : ℂ)) +
      (((-(1 / 2) * (-1 : ℝ) ^ σ.invLength * (2 : ℝ) ^ t : ℝ) : ℂ)) *
        Complex.exp (((t * Real.pi : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.exp_mul_I] at him
  simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero,
    zero_add] at him
  have hfac : -(1 / 2 : ℝ) * (-1 : ℝ) ^ σ.invLength * (2 : ℝ) ^ t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (Real.rpow_pos_of_pos (by norm_num) t).ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp him.symm).resolve_left hfac)
  exact ⟨k, mul_right_cancel₀ Real.pi_ne_zero (by linarith)⟩

/-- Universal mixed Pólya characterization (Theorem 6.1, Eq. `(delta)`):
`M ∈ mixedExponentsUniversal n` iff `σTrace σ M ∈ {ℓ(σ), ℓ(σ) - 1}` for all `σ`. -/
theorem mem_mixedExponentsUniversal_iff_σTrace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ mixedExponentsUniversal n ↔
      ∀ σ : Equiv.Perm (Fin n),
        σTrace σ M = (σ.invLength : ℝ) ∨ σTrace σ M = (σ.invLength : ℝ) - 1 := by
  rw [mem_mixedExponentsUniversal_iff]
  refine ⟨fun hM ↦ ?_, fun hM q hq _ ↦ mixedConverterProp_of_gap hq hM⟩
  have h2 : mixedConverterProp n 2 M := hM 2 (by norm_num) (by norm_num)
  exact (mem_mixedExponentsFixed_iff_of_int_σTrace (by norm_num : (2 : ℂ) ≠ 0)
    (by norm_num : ‖(2 : ℂ)‖ ≠ 1) (σTrace_int_of_mixed_at_two h2)).mp
    (mem_mixedExponentsFixed_iff.mpr h2)

/-- Universal mixed Pólya characterization in terms of the boolean gap `δ_σ(M) ∈ {0, 1}`. -/
theorem mem_mixedExponentsUniversal_iff_booleanGap {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ mixedExponentsUniversal n ↔
      ∀ σ : Equiv.Perm (Fin n), booleanGap σ M = 0 ∨ booleanGap σ M = 1 := by
  rw [mem_mixedExponentsUniversal_iff_σTrace]
  refine forall_congr' fun σ ↦ ?_; simp only [booleanGap_def]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))⟩

/-- Every universal mixed Pólya converter satisfies the mixed identity at every nonzero `q`. -/
theorem mixedExponentsUniversal_subset_mixedExponentsFixed {n : ℕ} {q : ℂ} (hq : q ≠ 0) :
    mixedExponentsUniversal n ⊆ mixedExponentsFixed n q := fun _ hM ↦
  mem_mixedExponentsFixed_iff.mpr
    (mixedConverterProp_of_gap hq (mem_mixedExponentsUniversal_iff_σTrace.mp hM))

/-- Explicit $2 \times 2$ base matrix $M_0 = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
def mixedMat2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
theorem mixedMat2_def : mixedMat2 = !![0, 1; -1, 0] := by rfl
/-- Explicit $3 \times 3$ converter matrix from Eq. `(ex4)`. -/
def mixedMat3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 2; -1, 0, 0; 0, 0, 0]
theorem mixedMat3_def : mixedMat3 = !![0, 1, 2; -1, 0, 0; 0, 0, 0] := by rfl
/-- Explicit $4 \times 4$ converter matrix from Eq. `(ex4)`. -/
def mixedMat4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, 5, 6, 8; -4, -2, -2, 0; -2, -1, -1, 0; 0, 0, 0, 0]
theorem mixedMat4_def :
    mixedMat4 = !![3, 5, 6, 8; -4, -2, -2, 0; -2, -1, -1, 0; 0, 0, 0, 0] := by rfl

private lemma σTrace_map_intCast {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℤ) :
    σTrace σ (M.map (Int.cast : ℤ → ℝ)) = ((σTrace σ M : ℤ) : ℝ) := by
  simp [σTrace_def, Int.cast_sum]
theorem mem_mixedExponentsUniversal_of_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ σ : Equiv.Perm (Fin n),
      σTrace σ M = (σ.invLength : ℤ) ∨ σTrace σ M = (σ.invLength : ℤ) - 1) :
    M.map (Int.cast : ℤ → ℝ) ∈ mixedExponentsUniversal n := by
  rw [mem_mixedExponentsUniversal_iff_σTrace]; intro σ; rw [σTrace_map_intCast]
  rcases h σ with h1 | h1
  · exact Or.inl (by exact_mod_cast h1)
  · exact Or.inr (by rw [h1]; push_cast; ring)
private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize e0 : σ 0 = a0 at *; generalize e1 : σ 1 = a1 at *
  fin_cases a0 <;> fin_cases a1
  · exact absurd rfl h01
  · exact Or.inl (Equiv.ext fun i ↦ by fin_cases i <;> simp [e0, e1])
  · exact Or.inr (Equiv.ext fun i ↦ by fin_cases i <;> simp [e0, e1])
  · exact absurd rfl h01

end Characterization

/-! ### 2. Erratum 4a: Non-integer fixed-$q$ solution at $q = i / 2$ -/

section ErratumNonIntFixedQ

private lemma cpow_pm_I_div_two (s : ℝ) (hs : s = 1 ∨ s = -1) (t : ℝ) :
    ((s : ℂ) * (Complex.I / 2)) ^ (t : ℂ) = (((2 : ℝ) ^ (-t) : ℝ) : ℂ) *
      ((Real.cos (t * Real.pi / 2) : ℂ) +
        (s : ℂ) * (Real.sin (t * Real.pi / 2) : ℂ) * Complex.I) := by
  have hz : (s : ℂ) * (Complex.I / 2) ≠ 0 := by
    rcases hs with rfl | rfl <;> simp [div_eq_mul_inv, Complex.I_ne_zero]
  have hnorm : ‖(s : ℂ) * (Complex.I / 2)‖ = 1 / 2 := by rcases hs with rfl | rfl <;> simp
  have harg : ((s : ℂ) * (Complex.I / 2)).arg = s * (Real.pi / 2) := by
    rcases hs with rfl | rfl
    · rw [Complex.ofReal_one, one_mul,
        show (Complex.I / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 2), Complex.arg_I, one_mul]
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        show (-(Complex.I / 2) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
        Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 2), Complex.arg_neg_I]; ring
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log, hnorm, harg, add_mul, Complex.exp_add,
    show Complex.exp ((Real.log (1 / 2) : ℂ) * (t : ℂ)) = (((2 : ℝ) ^ (-t) : ℝ) : ℂ) by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Complex.ofReal_exp]
      push_cast; congr 1; ring,
    show ((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I * (t : ℂ) =
      (((s * (t * Real.pi / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
  rcases hs with rfl | rfl <;>
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_neg, Complex.sin_neg]

/-- Erratum 4a: At $q = i / 2 \in \mathbb{C}^\times \setminus \mathbb{S}^1$, there exists a
non-integer $t_0 \in (-4, -3)$ for which `Matrix.diagonal ![t₀, 0]` belongs to
`mixedExponentsFixed 2 (I / 2)`. -/
theorem exists_nonint_mixedExponentsFixed_I_div_two :
    ∃ t₀ ∈ Set.Ioo (-4 : ℝ) (-3),
      ((1 + Complex.I / 2) / 2) * (Complex.I / 2) ^ (t₀ : ℂ) +
        ((1 - Complex.I / 2) / 2) * (-(Complex.I / 2)) ^ (t₀ : ℂ) = 1 ∧
      Matrix.diagonal (![t₀, 0] : Fin 2 → ℝ) ∈ mixedExponentsFixed 2 (Complex.I / 2) ∧
      t₀ ∉ Set.range (Int.cast : ℤ → ℝ) := by
  let g : ℝ → ℝ := fun t ↦
    (2 : ℝ) ^ (-t) * (Real.cos (t * Real.pi / 2) - (1 / 2) * Real.sin (t * Real.pi / 2))
  have hg_cont : Continuous g := by
    have hpow : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) := by
      rw [show (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) = fun t ↦ Real.exp (Real.log 2 * (-t)) from
        funext fun t ↦ Real.rpow_def_of_pos (by norm_num) (-t)]
      exact Real.continuous_exp.comp (continuous_const.mul continuous_neg)
    exact hpow.mul ((Real.continuous_cos.comp (by fun_prop)).sub
      (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))))
  have hg_m4 : g (-4) = 16 := by
    rw [show g (-4) = (2 : ℝ) ^ (4 : ℝ) * (Real.cos (-(2 * Real.pi)) -
      (1 / 2) * Real.sin (-(2 * Real.pi))) by simp only [g]; ring_nf]
    simp [Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi]; norm_num
  have hg_m3 : g (-3) = -4 := by
    rw [show g (-3) = (2 : ℝ) ^ (3 : ℝ) * (Real.cos (Real.pi / 2 - 2 * Real.pi) -
      (1 / 2) * Real.sin (Real.pi / 2 - 2 * Real.pi)) by simp only [g]; ring_nf,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (-4 : ℝ) ≤ -3) hg_cont.continuousOn
      (by rw [hg_m3, hg_m4]; constructor <;> norm_num : (1 : ℝ) ∈ Set.Ioo (g (-3)) (g (-4)))
  have hcoeff1 : ((1 + Complex.I / 2) / 2) * (Complex.I / 2) ^ (t₀ : ℂ) +
      ((1 - Complex.I / 2) / 2) * (-(Complex.I / 2)) ^ (t₀ : ℂ) = 1 := by
    have hp := cpow_pm_I_div_two 1 (Or.inl rfl) t₀
    have hm := cpow_pm_I_div_two (-1) (Or.inr rfl) t₀
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul] at hp hm
    rw [hp, hm, show ((1 + Complex.I / 2) / 2) * ((((2 : ℝ) ^ (-t₀) : ℝ) : ℂ) *
        ((Real.cos (t₀ * Real.pi / 2) : ℂ) + (Real.sin (t₀ * Real.pi / 2) : ℂ) * Complex.I)) +
        ((1 - Complex.I / 2) / 2) * ((((2 : ℝ) ^ (-t₀) : ℝ) : ℂ) *
        ((Real.cos (t₀ * Real.pi / 2) : ℂ) + -(Real.sin (t₀ * Real.pi / 2) : ℂ) * Complex.I)) =
        (g t₀ : ℂ) by simp only [g]; push_cast; ring_nf; simp only [Complex.I_sq]; ring,
      ht₀_eq, Complex.ofReal_one]
  refine ⟨t₀, ht₀_mem, hcoeff1, ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hq0 : (Complex.I / 2 : ℂ) ≠ 0 := by simp [div_eq_mul_inv, Complex.I_ne_zero]
    rw [mem_mixedExponentsFixed_iff, mixedConverterProp_iff_coeff hq0]; intro σ
    rcases perm_fin_two_cases σ with rfl | rfl
    · rw [show σTrace (1 : Equiv.Perm (Fin 2)) (Matrix.diagonal ![t₀, 0]) = t₀ by
          simp [σTrace_def, Fin.sum_univ_two],
        Equiv.Perm.invLength_one, pow_zero, pow_zero, mul_one, hcoeff1]
    · rw [show σTrace (Equiv.swap (0 : Fin 2) 1) (Matrix.diagonal ![t₀, 0]) = 0 by
          simp [σTrace_def, Fin.sum_univ_two],
        show (Equiv.swap (0 : Fin 2) 1).invLength = 1 by rw [invLength_eq_card]; decide]
      simp; ring
  · have : (-4 : ℤ) < k := by exact_mod_cast (hk ▸ ht₀_mem.1 : (-4 : ℝ) < (k : ℝ))
    have : k < (-3 : ℤ) := by exact_mod_cast (hk ▸ ht₀_mem.2 : (k : ℝ) < (-3 : ℝ))
    omega

end ErratumNonIntFixedQ

/-! ### 3. Consistent target set, affine coset decomposition, and Remark 6.2 -/

section CosetDecompositionAndRemark

private lemma swap_trace_sub_entry {n : ℕ} [NeZero n] (M' : Matrix (Fin n) (Fin n) ℝ)
    {a b : Fin n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrow0 : ∀ j, M' 0 j = 0) (ha_col0 : M' a 0 = 0) :
    σTrace (Equiv.swap a b) M' - σTrace (Equiv.swap a b * Equiv.swap 0 a) M' = M' a b := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap a b
  let π₂ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap 0 a
  have hπ2 : π₂ a = 0 := by
    simp [π₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm]
  simp only [σTrace_def, ← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩),
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1],
    add_zero, hrow0 (π₁ 0), hrow0 (π₂ 0), sub_self, zero_add,
    show π₁ a = b from Equiv.swap_apply_left a b, hπ2, ha_col0, sub_zero]

/-- Every compatible integer target vector `k ∈ preserverCompatLattice n` is realized by an
integer matrix `M₀ : Matrix (Fin n) (Fin n) ℤ`. -/
theorem exists_int_matrix_of_mem_preserverCompatLattice {n : ℕ} {k : Equiv.Perm (Fin n) → ℤ}
    (hk : k ∈ preserverCompatLattice n) :
    ∃ M₀ : Matrix (Fin n) (Fin n) ℤ, ∀ σ : Equiv.Perm (Fin n), σTrace σ M₀ = k σ := by
  obtain ⟨M, hM⟩ := mem_preserverCompatLattice_iff.mp hk
  have hM_trace : ∀ σ, σTrace σ M = (k σ : ℝ) := fun σ ↦ by
    simpa [incidenceMap_apply] using congrFun hM σ
  rcases Nat.lt_or_ge n 2 with hn | hn2
  · interval_cases n
    · exact ⟨0, fun σ ↦ by
        rw [σTrace_zero]; exact_mod_cast (by simpa [σTrace_def] using hM_trace σ : (0 : ℝ) = k σ)⟩
    · exact ⟨Matrix.of fun _ _ ↦ k 1, fun σ ↦ by rw [Subsingleton.elim σ 1]; simp [σTrace_def]⟩
  · have : NeZero n := ⟨by omega⟩; let last : Fin n := ⟨n - 1, by omega⟩
    have h0l : (0 : Fin n) ≠ last := fun h ↦ by
      have := congrArg Fin.val h; dsimp [last] at this; omega
    let u0 : Fin n → ℝ := fun a ↦
      if a = 0 then 0 else if (a : ℕ) + 1 < n then M a 0 - M 0 0 else 0
    let u : Fin n → ℝ := fun a ↦
      if a = last then -(∑ x ∈ Finset.univ.erase last, u0 x + ∑ b : Fin n, M 0 b) else u0 a
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ u a + M 0 b
    have hR_mem : R ∈ preserverSubmodule n := by
      rw [mem_preserverSubmodule_iff_exists_add]; refine ⟨u, fun b ↦ M 0 b, fun _ _ ↦ rfl, ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
        Finset.sum_congr rfl fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1]
      simp only [u, ↓reduceIte]; ring
    let M' : Matrix (Fin n) (Fin n) ℝ := M - R
    have hM'_trace : ∀ σ, σTrace σ M' = (k σ : ℝ) := fun σ ↦ by
      rw [σTrace_sub, hM_trace σ, (mem_preserverSubmodule_iff.mp hR_mem) σ, sub_zero]
    have hrow0 : ∀ j : Fin n, M' 0 j = 0 := fun j ↦ by simp [M', R, u, u0, h0l]
    have hcol0 : ∀ a : Fin n, a ≠ last → M' a 0 = 0 := fun a hal ↦ by
      rcases eq_or_ne a 0 with rfl | ha0; · exact hrow0 0
      have halt : (a : ℕ) + 1 < n := by
        have := a.isLt; have : (a : ℕ) ≠ n - 1 := fun h ↦ hal (Fin.ext h); omega
      simp [M', R, u, u0, hal, ha0, halt]
    have hmid_int : ∀ a b : Fin n, a ≠ 0 → a ≠ last → b ≠ 0 → ∃ m : ℤ, M' a b = (m : ℝ) :=
      fun a b ha0 hal hb0 ↦ ⟨k (Equiv.swap a b) - k (Equiv.swap a b * Equiv.swap 0 a), by
        rw [Int.cast_sub, ← hM'_trace _, ← hM'_trace _,
          swap_trace_sub_entry M' ha0 hb0 hrow0 (hcol0 a hal)]⟩
    have hM'_int : ∀ i j : Fin n, ∃ m : ℤ, M' i j = (m : ℝ) := fun i j ↦ by
      rcases eq_or_ne i 0 with rfl | hi0; · exact ⟨0, by rw [hrow0, Int.cast_zero]⟩
      rcases eq_or_ne i last with rfl | hil
      · let σ : Equiv.Perm (Fin n) := Equiv.swap last j
        obtain ⟨ms, hms⟩ := Finset.sum_induction (s := Finset.univ.erase last)
          (fun x ↦ M' x (σ x)) (fun y : ℝ ↦ ∃ m : ℤ, y = (m : ℝ))
          (fun _ _ ⟨m1, h1⟩ ⟨m2, h2⟩ ↦ ⟨m1 + m2, by rw [h1, h2, Int.cast_add]⟩)
          ⟨0, by simp⟩ fun x hx ↦ by
            have hxl := (Finset.mem_erase.mp hx).1
            by_cases hx0 : x = 0; · exact ⟨0, by rw [hx0, hrow0, Int.cast_zero]⟩
            by_cases hσ0 : σ x = 0; · exact ⟨0, by rw [hσ0, hcol0 x hxl, Int.cast_zero]⟩
            exact hmid_int x (σ x) hx0 hxl hσ0
        have htr : σTrace σ M' = M' last j + ∑ x ∈ Finset.univ.erase last, M' x (σ x) := by
          rw [σTrace_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]; simp [σ]
        exact ⟨k σ - ms, by rw [Int.cast_sub, ← hM'_trace σ, htr, hms]; ring⟩
      · rcases eq_or_ne j 0 with rfl | hj0
        · exact ⟨0, by rw [hcol0 i hil, Int.cast_zero]⟩
        · exact hmid_int i j hi0 hil hj0
    let M₀ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ Classical.choose (hM'_int i j)
    refine ⟨M₀, fun σ ↦ ?_⟩
    exact_mod_cast (show ((σTrace σ M₀ : ℤ) : ℝ) = (k σ : ℝ) by
      rw [← σTrace_map_intCast, ← hM'_trace σ]; congr 1; ext i j
      exact (Classical.choose_spec (hM'_int i j)).symm)

private lemma mixedTargetSet_finite (n : ℕ) :
    { b : Equiv.Perm (Fin n) → ℤ |
      (∀ σ : Equiv.Perm (Fin n), b σ = (σ.invLength : ℤ) ∨ b σ = (σ.invLength : ℤ) - 1) ∧
      ∃ M₀ : Matrix (Fin n) (Fin n) ℤ, ∀ σ : Equiv.Perm (Fin n), σTrace σ M₀ = b σ }.Finite :=
  ((Fintype.piFinset fun σ : Equiv.Perm (Fin n) ↦
      ({(σ.invLength : ℤ), (σ.invLength : ℤ) - 1} : Finset ℤ) :
        Set (Equiv.Perm (Fin n) → ℤ))).toFinite.subset fun b hb ↦ by
    simpa [Fintype.mem_piFinset] using hb.1

/-- The finite set of consistent boolean-gap target vectors `b : Equiv.Perm (Fin n) → ℤ`
with `b σ ∈ {ℓ(σ), ℓ(σ) - 1}` realizable by an integer matrix `M₀`. -/
noncomputable def mixedTargetSet (n : ℕ) : Finset (Equiv.Perm (Fin n) → ℤ) :=
  (mixedTargetSet_finite n).toFinset

@[simp]
theorem mem_mixedTargetSet_iff {n : ℕ} {b : Equiv.Perm (Fin n) → ℤ} :
    b ∈ mixedTargetSet n ↔
      (∀ σ : Equiv.Perm (Fin n), b σ = (σ.invLength : ℤ) ∨ b σ = (σ.invLength : ℤ) - 1) ∧
      ∃ M₀ : Matrix (Fin n) (Fin n) ℤ, ∀ σ : Equiv.Perm (Fin n), σTrace σ M₀ = b σ := by
  simp [mixedTargetSet]

theorem exists_mem_mixedTargetSet_of_mem_universal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ mixedExponentsUniversal n) :
    ∃ b ∈ mixedTargetSet n, ∀ σ : Equiv.Perm (Fin n), σTrace σ M = (b σ : ℝ) := by
  classical
  have htr := mem_mixedExponentsUniversal_iff_σTrace.mp hM
  let b : Equiv.Perm (Fin n) → ℤ := fun σ ↦
    if σTrace σ M = (σ.invLength : ℝ) then (σ.invLength : ℤ) else (σ.invLength : ℤ) - 1
  have hb_eq : ∀ σ, σTrace σ M = (b σ : ℝ) := fun σ ↦ by rcases htr σ with h | h <;> simp [b, h]
  obtain ⟨A, hA⟩ := exists_int_matrix_of_mem_preserverCompatLattice
    (mem_preserverCompatLattice_iff.mpr ⟨M, funext fun σ ↦ by rw [incidenceMap_apply, hb_eq σ]⟩)
  exact ⟨b, mem_mixedTargetSet_iff.mpr
    ⟨fun σ ↦ by by_cases h : σTrace σ M = (σ.invLength : ℝ) <;> simp [b, h], A, hA⟩, hb_eq⟩

/-- Theorem 6.1 (affine coset decomposition): `mixedExponentsUniversal n` is the pairwise
disjoint union over `b ∈ mixedTargetSet n` of the affine spaces `M₀ b + preserverSubmodule n`
modeled on `preserverSubmodule n`, with integer base matrices `M₀ b`. -/
theorem mixedExponentsUniversal_eq_iUnion (n : ℕ) :
    ∃ M₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℤ,
      (∀ b ∈ mixedTargetSet n, ∀ σ : Equiv.Perm (Fin n), σTrace σ (M₀ b) = b σ) ∧
      mixedExponentsUniversal n =
        (⋃ b ∈ mixedTargetSet n,
          { M : Matrix (Fin n) (Fin n) ℝ |
            ∃ R ∈ preserverSubmodule n, M = (M₀ b).map (Int.cast : ℤ → ℝ) + R }) ∧
      Pairwise fun b₁ b₂ : mixedTargetSet n ↦
        Disjoint
          { M : Matrix (Fin n) (Fin n) ℝ |
            ∃ R ∈ preserverSubmodule n, M = (M₀ b₁).map (Int.cast : ℤ → ℝ) + R }
          { M : Matrix (Fin n) (Fin n) ℝ |
            ∃ R ∈ preserverSubmodule n, M = (M₀ b₂).map (Int.cast : ℤ → ℝ) + R } := by
  classical
  let M₀ : (Equiv.Perm (Fin n) → ℤ) → Matrix (Fin n) (Fin n) ℤ := fun b ↦
    if hb : ∃ A : Matrix (Fin n) (Fin n) ℤ, ∀ σ, σTrace σ A = b σ then Classical.choose hb else 0
  have hM₀ : ∀ b ∈ mixedTargetSet n, ∀ σ, σTrace σ (M₀ b) = b σ := fun b hb σ ↦ by
    have hex := (mem_mixedTargetSet_iff.mp hb).2
    dsimp only [M₀]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex σ
  refine ⟨M₀, hM₀, ?_, ?_⟩
  · ext M; rw [Set.mem_iUnion₂]
    refine ⟨fun hM ↦ ?_, fun ⟨b, hb, R, hR, hEq⟩ ↦ ?_⟩
    · obtain ⟨b, hb_mem, hb_eq⟩ := exists_mem_mixedTargetSet_of_mem_universal hM
      refine ⟨b, hb_mem, M - (M₀ b).map (Int.cast : ℤ → ℝ),
        mem_preserverSubmodule_iff.mpr fun σ ↦ ?_, by abel⟩
      rw [σTrace_sub, hb_eq σ, σTrace_map_intCast, hM₀ b hb_mem σ, sub_self]
    · rw [mem_mixedExponentsUniversal_iff_σTrace]; intro σ
      rw [hEq, σTrace_add, σTrace_map_intCast, hM₀ b hb σ, (mem_preserverSubmodule_iff.mp hR) σ,
        add_zero]
      rcases (mem_mixedTargetSet_iff.mp hb).1 σ with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by rw [h]; push_cast; ring)
  · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hne
    rw [Set.disjoint_left]; rintro M ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, hM⟩; apply hne; ext σ
    have hσ := congrArg (σTrace σ) hM
    simp only [σTrace_add, σTrace_map_intCast, hM₀ b₁ hb₁ σ, hM₀ b₂ hb₂ σ,
      (mem_preserverSubmodule_iff.mp hR₁) σ, (mem_preserverSubmodule_iff.mp hR₂) σ,
      add_zero] at hσ
    exact_mod_cast hσ

/-! #### Remark 6.2: Unit-circle behavior for `q ∈ S¹ \ {-1, 1}` -/

private lemma unitCircle_coeff_implies_int {q : ℂ} (hq1 : ‖q‖ = 1) (hq_ne1 : q ≠ 1)
    (hq_nem1 : q ≠ -1) (ℓ : ℕ) (t : ℝ)
    (heq : q ^ ℓ = ((1 + q) / 2) * q ^ (t : ℂ) +
      ((1 - q) / 2) * (-1 : ℂ) ^ ℓ * (-q) ^ (t : ℂ)) :
    t ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have hsq_q : q.re ^ 2 + q.im ^ 2 = 1 := by
    have h := Complex.sq_norm q; rw [hq1, one_pow, Complex.normSq_apply] at h; linarith
  have him : q.im ≠ 0 := fun h0 ↦
    (sq_eq_one_iff.mp (by nlinarith [hsq_q, h0] : q.re ^ 2 = 1)).elim
      (fun h1 ↦ hq_ne1 (Complex.ext h1 (by simpa using h0)))
      (fun hm1 ↦ hq_nem1 (Complex.ext hm1 (by simpa using h0)))
  have hexp : ∀ z : ℂ, ‖z‖ = 1 → z ^ (t : ℂ) = Complex.exp (((z.arg * t : ℝ) : ℂ) * Complex.I) :=
    fun z hz ↦ by
      rw [Complex.cpow_def_of_ne_zero (fun h ↦ by rw [h, norm_zero] at hz; norm_num at hz),
        Complex.log, hz, Real.log_one, Complex.ofReal_zero, zero_add]; congr 1; push_cast; ring
  set s : ℝ := ((-q).arg - q.arg) * t
  have hratio : (-q) ^ (t : ℂ) = q ^ (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := by
    rw [hexp q hq1, hexp (-q) (by simpa using hq1), ← Complex.exp_add]
    congr 1; simp only [s]; push_cast; ring
  have hnsq : ‖((1 + q) / 2) + ((1 - q) / 2) * (-1 : ℂ) ^ ℓ *
      Complex.exp ((s : ℂ) * Complex.I)‖ ^ 2 = 1 := by
    have hn1 := congrArg norm (show q ^ ℓ = q ^ (t : ℂ) * (((1 + q) / 2) +
      ((1 - q) / 2) * (-1 : ℂ) ^ ℓ * Complex.exp ((s : ℂ) * Complex.I)) by rw [heq, hratio]; ring)
    rw [norm_pow, hq1, one_pow, norm_mul, hexp q hq1, Complex.norm_exp_ofReal_mul_I,
      one_mul] at hn1
    rw [← hn1, one_pow]
  have hnsq_eval : ‖((1 + q) / 2) + ((1 - q) / 2) * (-1 : ℂ) ^ ℓ *
      Complex.exp ((s : ℂ) * Complex.I)‖ ^ 2 = 1 + (-1 : ℝ) ^ ℓ * q.im * Real.sin s := by
    have hsg2 : ((-1 : ℝ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
    have hcs := Real.sin_sq_add_cos_sq s
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I,
      show (-1 : ℂ) ^ ℓ = (((-1 : ℝ) ^ ℓ : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im]
    generalize (-1 : ℝ) ^ ℓ = sg at hsg2 ⊢
    calc _ = (1 + 2 * q.re + (q.re ^ 2 + q.im ^ 2)) / 4 +
            ((1 - 2 * q.re + (q.re ^ 2 + q.im ^ 2)) / 4) * sg ^ 2 *
              (Real.sin s ^ 2 + Real.cos s ^ 2) +
            sg * ((1 - (q.re ^ 2 + q.im ^ 2)) / 2 * Real.cos s + q.im * Real.sin s) := by ring
      _ = 1 + sg * q.im * Real.sin s := by rw [hsq_q, hcs, hsg2]; ring
  have hsin_s : Real.sin s = 0 :=
    (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ ℓ * q.im * Real.sin s = 0)).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) him)
  have hsin_pi : Real.sin (t * Real.pi) = 0 := by
    rcases lt_or_gt_of_ne him with him_neg | him_pos
    · have ha := Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg
      rwa [show s = t * Real.pi by simp only [s, ha]; ring] at hsin_s
    · have ha := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos
      rw [show s = -(t * Real.pi) by simp only [s, ha]; ring, Real.sin_neg] at hsin_s; linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_pi
  exact ⟨k, mul_right_cancel₀ Real.pi_ne_zero (by linarith)⟩

/-- Remark 6.2 (unit-circle characterization): for `q ∈ S¹ \ {-1, 1}`, a real matrix `M` lies in
`mixedExponentsFixed n q` iff every `σTrace σ M` is an integer `k` satisfying `q^k = q^{ℓ(σ)}`
when `ℓ(σ) + k` is even and `q^{k + 1} = q^{ℓ(σ)}` when `ℓ(σ) + k` is odd. -/
theorem mem_mixedExponentsFixed_unitCircle_iff {n : ℕ} {q : ℂ} (hq1 : ‖q‖ = 1)
    (hq_ne1 : q ≠ 1) (hq_nem1 : q ≠ -1) {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ mixedExponentsFixed n q ↔
      ∀ σ : Equiv.Perm (Fin n), ∃ k : ℤ,
        σTrace σ M = (k : ℝ) ∧
        ((Even ((σ.invLength : ℤ) + k) ∧ q ^ k = q ^ σ.invLength) ∨
         (Odd ((σ.invLength : ℤ) + k) ∧ q ^ (k + 1) = q ^ σ.invLength)) := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq1; norm_num at hq1
  rw [mem_mixedExponentsFixed_iff, mixedConverterProp_iff_coeff hq0]
  refine forall_congr' fun σ ↦ ⟨fun heq ↦ ?_, fun ⟨k, hk, hcase⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := unitCircle_coeff_implies_int hq1 hq_ne1 hq_nem1 σ.invLength (σTrace σ M) heq
    rw [← hk, mixed_coeff_of_int hq0 σ.invLength k] at heq; refine ⟨k, hk.symm, ?_⟩
    split_ifs at heq with hev
    · exact Or.inl ⟨hev, heq.symm⟩
    · exact Or.inr ⟨Int.not_even_iff_odd.mp hev, heq.symm⟩
  · rw [hk, mixed_coeff_of_int hq0 σ.invLength k]
    rcases hcase with ⟨hev, hpow⟩ | ⟨hodd, hpow⟩
    · simp [hev, hpow]
    · simp [Int.not_even_iff_odd.mpr hodd, hpow]

/-- Remark 6.2 (lattice of parallel sheets at roots of unity): when `q ^ (2 * m) = 1`, shifting
any `M ∈ mixedExponentsUniversal n` by `(2 * m : ℝ) • S₀` for an integer-trace matrix `S₀`
produces parallel affine sheets inside `mixedExponentsFixed n q`. -/
theorem add_mem_mixedExponentsFixed_of_root_of_unity {n m : ℕ} {q : ℂ} (hq : q ≠ 0)
    (hqpow : q ^ (2 * m) = 1) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ mixedExponentsUniversal n)
    {k : Equiv.Perm (Fin n) → ℤ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : ∀ σ : Equiv.Perm (Fin n), σTrace σ S₀ = (k σ : ℝ)) :
    M + ((2 * m : ℕ) : ℝ) • S₀ ∈ mixedExponentsFixed n q := by
  have htr := mem_mixedExponentsUniversal_iff_σTrace.mp hM
  rw [mem_mixedExponentsFixed_iff, mixedConverterProp_iff_coeff hq]; intro σ
  have hqk : q ^ (((2 * m : ℕ) : ℤ) * k σ) = 1 := by
    rw [_root_.zpow_mul, zpow_natCast, hqpow, _root_.one_zpow]
  obtain ⟨δ, hδ, hMσ⟩ : ∃ δ : ℤ, (δ = 0 ∨ δ = 1) ∧ σTrace σ M = ((σ.invLength : ℤ) - δ : ℤ) :=
    (htr σ).elim (fun h ↦ ⟨0, Or.inl rfl, by simp [h]⟩)
      (fun h ↦ ⟨1, Or.inr rfl, by rw [h]; push_cast; ring⟩)
  let t : ℤ := ((σ.invLength : ℤ) - δ) + ((2 * m : ℕ) : ℤ) * k σ
  rw [show σTrace σ (M + ((2 * m : ℕ) : ℝ) • S₀) = (t : ℝ) by
      rw [σTrace_add, σTrace_smul, smul_eq_mul, hMσ, hS₀ σ]; simp [t],
    mixed_coeff_of_int hq σ.invLength t]
  rcases hδ with rfl | rfl
  · have hev : Even ((σ.invLength : ℤ) + t) :=
      ⟨(σ.invLength : ℤ) + (m : ℤ) * k σ, by dsimp only [t]; push_cast; ring⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    simp only [t, sub_zero, zpow_add₀ hq, hqk, mul_one, zpow_natCast]
  · have hnot : ¬ Even ((σ.invLength : ℤ) + t) := Int.not_even_iff_odd.mpr
      ⟨(σ.invLength : ℤ) - 1 + (m : ℤ) * k σ, by dsimp only [t]; push_cast; ring⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [show t + 1 = (σ.invLength : ℤ) + ((2 * m : ℕ) : ℤ) * k σ by dsimp only [t]; omega,
      zpow_add₀ hq, hqk, mul_one, zpow_natCast]

/-- Remark 6.2 (non-root-of-unity rigidity): when `q ∈ S¹ \ {-1, 1}` is not a root of unity,
`mixedExponentsFixed n q = mixedExponentsUniversal n`. -/
theorem mixedExponentsFixed_eq_universal_of_not_root_of_unity {n : ℕ} {q : ℂ} (hq1 : ‖q‖ = 1)
    (hq_ne1 : q ≠ 1) (hq_nem1 : q ≠ -1) (hnrou : ∀ d : ℤ, d ≠ 0 → q ^ d ≠ 1) :
    mixedExponentsFixed n q = mixedExponentsUniversal n := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq1; norm_num at hq1
  refine Set.Subset.antisymm (fun M hM ↦ ?_)
    (mixedExponentsUniversal_subset_mixedExponentsFixed hq0)
  rw [mem_mixedExponentsFixed_unitCircle_iff hq1 hq_ne1 hq_nem1] at hM
  rw [mem_mixedExponentsUniversal_iff_σTrace]; intro σ; obtain ⟨k, hk, hcase⟩ := hM σ
  have hdiv : ∀ (m : ℤ), q ^ m = q ^ σ.invLength → m = (σ.invLength : ℤ) := fun m hpow ↦
    sub_eq_zero.mp (by_contra fun hne ↦
      hnrou _ hne (by rw [zpow_sub₀ hq0, hpow, zpow_natCast, div_self (pow_ne_zero _ hq0)]))
  rcases hcase with ⟨_, hpow⟩ | ⟨_, hpow⟩
  · exact Or.inl (by rw [hk, hdiv k hpow]; norm_cast)
  · exact Or.inr (by
      rw [hk, show k = (σ.invLength : ℤ) - 1 by have := hdiv (k + 1) hpow; omega]
      push_cast; ring)

end CosetDecompositionAndRemark

/-! ### 4. Dihedral obstruction for $n \ge 5$ (Theorem 6.1, L919–925) -/

section DihedralObstruction

/-- Canonical embedding of `Equiv.Perm (Fin 5)` into `Equiv.Perm (Fin n)` for `5 ≤ n`,
fixing all indices `i ≥ 5`. -/
def embedPermFive {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin n) where
  toFun i := if h : (i : ℕ) < 5 then ⟨(σ ⟨i, h⟩ : ℕ), lt_of_lt_of_le (σ ⟨i, h⟩).isLt hn⟩ else i
  invFun i :=
    if h : (i : ℕ) < 5 then ⟨(σ⁻¹ ⟨i, h⟩ : ℕ), lt_of_lt_of_le (σ⁻¹ ⟨i, h⟩).isLt hn⟩ else i
  left_inv i := by by_cases h : (i : ℕ) < 5 <;> simp [h]
  right_inv i := by by_cases h : (i : ℕ) < 5 <;> simp [h]

theorem embedPermFive_apply_of_lt {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin 5)) {i : Fin n}
    (hi : (i : ℕ) < 5) :
    embedPermFive hn σ i = ⟨(σ ⟨i, hi⟩ : ℕ), lt_of_lt_of_le (σ ⟨i, hi⟩).isLt hn⟩ := by
  simp [embedPermFive, hi]

theorem embedPermFive_apply_of_ge {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin 5)) {i : Fin n}
    (hi : 5 ≤ (i : ℕ)) : embedPermFive hn σ i = i := by simp [embedPermFive, not_lt.mpr hi]

theorem embedPermFive_injective {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective (embedPermFive hn) := fun σ τ heq ↦ by
  ext i
  have h := congrArg (fun π : Equiv.Perm (Fin n) ↦ (π ⟨i, lt_of_lt_of_le i.isLt hn⟩ : ℕ)) heq
  rwa [embedPermFive_apply_of_lt hn σ i.isLt, embedPermFive_apply_of_lt hn τ i.isLt] at h

private lemma embedPermFive_inv_snd_lt {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin 5))
    {p : Fin n × Fin n} (hp : p.1 < p.2 ∧ embedPermFive hn σ p.2 < embedPermFive hn σ p.1) :
    (p.2 : ℕ) < 5 := by
  by_contra h2ge; push Not at h2ge; rw [embedPermFive_apply_of_ge hn σ h2ge] at hp
  by_cases h1 : (p.1 : ℕ) < 5
  · rw [embedPermFive_apply_of_lt hn σ h1] at hp
    have := (σ ⟨p.1, h1⟩).isLt; have : (p.2 : ℕ) < (σ ⟨p.1, h1⟩ : ℕ) := hp.2; omega
  · rw [embedPermFive_apply_of_ge hn σ (not_lt.mp h1)] at hp; exact not_lt.mpr hp.1.le hp.2

/-- Embedding `Equiv.Perm (Fin 5)` into `Equiv.Perm (Fin n)` preserves inversion length. -/
theorem invLength_embedPermFive {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin 5)) :
    (embedPermFive hn σ).invLength = σ.invLength := by
  rw [Equiv.Perm.invLength_def, Equiv.Perm.invLength_def]
  refine Finset.card_bij (fun p hp ↦
    let hp' : p.1 < p.2 ∧ embedPermFive hn σ p.2 < embedPermFive hn σ p.1 := by
      simpa [Finset.mem_inversions] using hp
    let h2 := embedPermFive_inv_snd_lt hn σ hp'
    (⟨(p.1 : ℕ), lt_trans hp'.1 h2⟩, ⟨(p.2 : ℕ), h2⟩)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_inversions, Finset.mem_univ, true_and] at hp ⊢
    have h2 := embedPermFive_inv_snd_lt hn σ hp; have h1 : (p.1 : ℕ) < 5 := lt_trans hp.1 h2
    have hval : (embedPermFive hn σ p.2 : ℕ) < (embedPermFive hn σ p.1 : ℕ) := hp.2
    rw [embedPermFive_apply_of_lt hn σ h1, embedPermFive_apply_of_lt hn σ h2] at hval
    exact ⟨hp.1, hval⟩
  · intro _ _ _ _ heq; simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
  · intro q hq; simp only [Finset.mem_inversions, Finset.mem_univ, true_and] at hq
    refine ⟨(⟨q.1, lt_of_lt_of_le q.1.isLt hn⟩, ⟨q.2, lt_of_lt_of_le q.2.isLt hn⟩), ?_,
      by ext <;> rfl⟩
    simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
    exact ⟨hq.1, by rw [embedPermFive_apply_of_lt hn σ q.2.isLt,
      embedPermFive_apply_of_lt hn σ q.1.isLt]; exact hq.2⟩

private def rot5 (k : ZMod 5) : Equiv.Perm (Fin 5) := Equiv.addRight ⟨k.val, ZMod.val_lt k⟩
private def refl5 (k : ZMod 5) : Equiv.Perm (Fin 5) :=
  (Equiv.addRight ⟨k.val, ZMod.val_lt k⟩).trans Fin.revPerm
private lemma dihedralPermHom_five_r_eq (k : ZMod 5) :
    dihedralPermHom 5 (DihedralGroup.r k) = rot5 k := Equiv.ext fun i ↦ dihedralPermHom_r k i
private lemma dihedralPermHom_five_sr_eq (k : ZMod 5) :
    dihedralPermHom 5 (DihedralGroup.sr k) = refl5 k := Equiv.ext fun i ↦ dihedralPermHom_sr k i

/-- The 5 embedded rotations $C_5 \subset \mathfrak{S}_n$ for $n \ge 5$. -/
def dihedralFiveRotations {n : ℕ} (hn : 5 ≤ n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image fun k : ZMod 5 ↦ embedPermFive hn (dihedralPermHom 5 (DihedralGroup.r k))

/-- The 5 embedded reflections $R_5 \subset \mathfrak{S}_n$ for $n \ge 5$. -/
def dihedralFiveReflections {n : ℕ} (hn : 5 ≤ n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.image fun k : ZMod 5 ↦ embedPermFive hn (dihedralPermHom 5 (DihedralGroup.sr k))

private lemma embed_rot5_inj {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective fun k : ZMod 5 ↦
      embedPermFive hn (dihedralPermHom 5 (DihedralGroup.r k)) := fun _ _ h ↦
  (by decide : Function.Injective rot5)
    (by simpa only [dihedralPermHom_five_r_eq] using embedPermFive_injective hn h)

private lemma embed_refl5_inj {n : ℕ} (hn : 5 ≤ n) :
    Function.Injective fun k : ZMod 5 ↦
      embedPermFive hn (dihedralPermHom 5 (DihedralGroup.sr k)) := fun _ _ h ↦
  (by decide : Function.Injective refl5)
    (by simpa only [dihedralPermHom_five_sr_eq] using embedPermFive_injective hn h)

theorem card_dihedralFiveRotations {n : ℕ} (hn : 5 ≤ n) :
    (dihedralFiveRotations hn).card = 5 := by
  rw [dihedralFiveRotations, Finset.card_image_of_injective _ (embed_rot5_inj hn),
    Finset.card_univ, ZMod.card]

theorem card_dihedralFiveReflections {n : ℕ} (hn : 5 ≤ n) :
    (dihedralFiveReflections hn).card = 5 := by
  rw [dihedralFiveReflections, Finset.card_image_of_injective _ (embed_refl5_inj hn),
    Finset.card_univ, ZMod.card]

private lemma sum_embedPermFive_permMatrix {n : ℕ} (hn : 5 ≤ n) (f : ZMod 5 → Equiv.Perm (Fin 5))
    (hf : (∑ k : ZMod 5, (f k).permMatrix ℤ) = Matrix.of fun _ _ : Fin 5 ↦ (1 : ℤ))
    (i j : Fin n) :
    (∑ k : ZMod 5, (embedPermFive hn (f k)).permMatrix ℝ) i j =
      if (i : ℕ) < 5 ∧ (j : ℕ) < 5 then 1 else if i = j then 5 else 0 := by
  simp only [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hi : (i : ℕ) < 5
  · by_cases hj : (j : ℕ) < 5
    · simp only [hi, hj, and_self, ↓reduceIte]
      have h5 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ ↦ (M ⟨i, hi⟩ ⟨j, hj⟩ : ℝ)) hf
      simp only [Matrix.sum_apply, Matrix.of_apply, Int.cast_sum, Int.cast_one,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq] at h5
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h5
      rw [embedPermFive_apply_of_lt hn _ hi]
      have hiff : (⟨(f k ⟨i, hi⟩ : ℕ), lt_of_lt_of_le (f k ⟨i, hi⟩).isLt hn⟩ : Fin n) = j ↔
          f k ⟨i, hi⟩ = ⟨j, hj⟩ := by simp [Fin.ext_iff]
      by_cases h : f k ⟨i, hi⟩ = ⟨j, hj⟩ <;> simp [hiff, h]
    · have hne : ∀ k : ZMod 5, embedPermFive hn (f k) i ≠ j := fun k h ↦ by
        rw [embedPermFive_apply_of_lt hn _ hi] at h
        have := (f k ⟨i, hi⟩).isLt
        have : (j : ℕ) = (f k ⟨i, hi⟩ : ℕ) := (congrArg Fin.val h).symm; omega
      simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi), hne]
  · simp [hi, embedPermFive_apply_of_ge hn _ (not_lt.mp hi)]

/-- The sum of permutation matrices over $C_5$ equals the sum over $R_5$. -/
theorem sum_permMatrix_dihedralFive_rotations_eq_reflections {n : ℕ} (hn : 5 ≤ n) :
    (∑ σ ∈ dihedralFiveRotations hn, σ.permMatrix ℝ) =
      ∑ σ ∈ dihedralFiveReflections hn, σ.permMatrix ℝ := by
  have h5 : (∑ k : ZMod 5, (rot5 k).permMatrix ℤ) = (Matrix.of fun _ _ : Fin 5 ↦ (1 : ℤ)) ∧
      (∑ k : ZMod 5, (refl5 k).permMatrix ℤ) = (Matrix.of fun _ _ : Fin 5 ↦ (1 : ℤ)) := by decide
  rw [dihedralFiveRotations, dihedralFiveReflections,
    Finset.sum_image (fun _ _ _ _ h ↦ embed_rot5_inj hn h),
    Finset.sum_image (fun _ _ _ _ h ↦ embed_refl5_inj hn h)]
  simp only [dihedralPermHom_five_r_eq, dihedralPermHom_five_sr_eq]
  ext i j
  rw [sum_embedPermFive_permMatrix hn _ h5.1 i j, sum_embedPermFive_permMatrix hn _ h5.2 i j]

/-- For every real $n \times n$ matrix $M$ ($n \ge 5$), the sum of $\sigma$-traces over $C_5$
equals the sum over $R_5$. -/
theorem sum_σTrace_dihedralFive_eq {n : ℕ} (hn : 5 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ σ ∈ dihedralFiveRotations hn, σTrace σ M) =
      ∑ σ ∈ dihedralFiveReflections hn, σTrace σ M := by
  have h1 : ∀ S : Finset (Equiv.Perm (Fin n)),
      (∑ σ ∈ S, σTrace σ M) = ∑ i : Fin n, ∑ j : Fin n, (∑ σ ∈ S, σ.permMatrix ℝ) i j * M i j :=
    fun S ↦ by
      simp only [← σTrace_eq_sum_permMatrix_mul, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, h1, sum_permMatrix_dihedralFive_rotations_eq_reflections hn]

theorem sum_invLength_dihedralFive_rotations {n : ℕ} (hn : 5 ≤ n) :
    (∑ σ ∈ dihedralFiveRotations hn, σ.invLength) = 20 := by
  rw [dihedralFiveRotations, Finset.sum_image (fun _ _ _ _ h ↦ embed_rot5_inj hn h)]
  simp only [invLength_embedPermFive hn, dihedralPermHom_five_r_eq, invLength_eq_card]; decide

theorem sum_invLength_dihedralFive_reflections {n : ℕ} (hn : 5 ≤ n) :
    (∑ σ ∈ dihedralFiveReflections hn, σ.invLength) = 30 := by
  rw [dihedralFiveReflections, Finset.sum_image (fun _ _ _ _ h ↦ embed_refl5_inj hn h)]
  simp only [invLength_embedPermFive hn, dihedralPermHom_five_sr_eq, invLength_eq_card]; decide

/-- Theorem 6.1 (obstruction for $n \ge 5$): $\mathcal{M}_n = \varnothing$ for all $n \ge 5$. -/
theorem mixedExponentsUniversal_eq_empty_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    mixedExponentsUniversal n = ∅ := by
  ext M; simp only [Set.mem_empty_iff_false, iff_false]; intro hM
  have hgap := mem_mixedExponentsUniversal_iff_booleanGap.mp hM
  have hr : (∑ σ ∈ dihedralFiveRotations hn, (σ.invLength : ℝ)) = 20 := by
    exact_mod_cast sum_invLength_dihedralFive_rotations hn
  have hsr : (∑ σ ∈ dihedralFiveReflections hn, (σ.invLength : ℝ)) = 30 := by
    exact_mod_cast sum_invLength_dihedralFive_reflections hn
  have hdiff : (∑ σ ∈ dihedralFiveRotations hn, booleanGap σ M) -
      (∑ σ ∈ dihedralFiveReflections hn, booleanGap σ M) = -10 := by
    simp only [booleanGap_def, Finset.sum_sub_distrib, hr, hsr,
      sum_σTrace_dihedralFive_eq hn M]; ring
  have hnonneg : 0 ≤ ∑ σ ∈ dihedralFiveRotations hn, booleanGap σ M :=
    Finset.sum_nonneg fun σ _ ↦ by rcases hgap σ with h | h <;> linarith
  have hle5 : (∑ σ ∈ dihedralFiveReflections hn, booleanGap σ M) ≤ 5 := by
    calc
      (∑ σ ∈ dihedralFiveReflections hn, booleanGap σ M)
          ≤ ∑ _σ ∈ dihedralFiveReflections hn, (1 : ℝ) :=
            Finset.sum_le_sum fun σ _ ↦ by rcases hgap σ with h | h <;> linarith
      _ = 5 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_dihedralFiveReflections hn]; norm_num
  linarith

/-- For all $n \ge 5$, there are $a_n = 0$ consistent boolean-gap target vectors. -/
theorem card_mixedTargetSet_of_five_le {n : ℕ} (hn : 5 ≤ n) : (mixedTargetSet n).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb; obtain ⟨hgap, M₀, hM₀⟩ := mem_mixedTargetSet_iff.mp hb
  have hmem := mem_mixedExponentsUniversal_of_int M₀ fun σ ↦ by rw [hM₀ σ]; exact hgap σ
  rw [mixedExponentsUniversal_eq_empty_of_five_le hn] at hmem; exact hmem

/-- Fixed-$q$ integer-trace obstruction for $n \ge 5$ and $q \in \mathbb{C}^\times \setminus
\mathbb{S}^1$. -/
theorem not_mem_mixedExponentsFixed_of_five_le_of_int_σTrace {n : ℕ} (hn : 5 ≤ n)
    {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1) {M : Matrix (Fin n) (Fin n) ℝ}
    (hint : ∀ σ : Equiv.Perm (Fin n), σTrace σ M ∈ Set.range (Int.cast : ℤ → ℝ)) :
    M ∉ mixedExponentsFixed n q := fun hM ↦ by
  have hu : M ∈ mixedExponentsUniversal n :=
    mem_mixedExponentsUniversal_iff_σTrace.mpr
      ((mem_mixedExponentsFixed_iff_of_int_σTrace hq hq1 hint).mp hM)
  rw [mixedExponentsUniversal_eq_empty_of_five_le hn] at hu; exact hu

end DihedralObstruction

end Papers.arxiv_2605_24349
