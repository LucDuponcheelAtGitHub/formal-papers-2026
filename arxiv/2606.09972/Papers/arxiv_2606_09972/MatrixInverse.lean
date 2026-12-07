module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Wiener-Hopf Matrix Inverse and Appendix B Erratum Repair

Formalization of the lower-triangular Wiener-Hopf recursion matrix `A^(N)` from Section 2
(`MTDSPCM.tex:230-235`), the counterexample to the literal formula printed
in Appendix B (`MTDSPCM.tex:442-458`), and an all-`N` proof of the repaired
exact rational inverse `(A^(N))⁻¹` using formal Laurent series residues and polynomial root
counting.

## Main declarations

* `Papers.arxiv_2606_09972.genBinom`, `Papers.arxiv_2606_09972.genBinomPoly`: generalized
  binomial coefficients `α (α - 1) ⋯ (α - k + 1) / k!` over `ℚ` and their polynomial form.
* `Papers.arxiv_2606_09972.whMatrix`: the `(N + 1) × (N + 1)` rational Wiener-Hopf matrix `A^(N)`.
* `Papers.arxiv_2606_09972.whMatrixInvPrinted`,
  `Papers.arxiv_2606_09972.whMatrix_mul_whMatrixInvPrinted_zero_ne_one`: the literal real-valued
  matrix formula printed in Appendix B and its failure at `N = 0`.
* `Papers.arxiv_2606_09972.whMatrixInv`: the repaired exact rational inverse `(A^(N))⁻¹` with
  `2 ^ (N + 1 - j)` in place of `2 ^ (N + 1 / 2 - j)`.
* `Papers.arxiv_2606_09972.whMatrix_mul_whMatrixInv`,
  `Papers.arxiv_2606_09972.whMatrixInv_mul_whMatrix`,
  `Papers.arxiv_2606_09972.whMatrix_mulVec_unique`: exact two-sided matrix inverse and unique
  solution of the Wiener-Hopf linear system for all `N : ℕ`.

## Source correspondence

* `arXiv:2606.09972v2` (`MTDSPCM.tex:225-235`): linear system and matrix
  entries `A_{sj}^{(N)}`.
* `arXiv:2606.09972v2` (`MTDSPCM.tex:442-458`): explicit inverse `(A^(N))⁻¹`.

## Formalization Notes

In Appendix B (`MTDSPCM.tex:442-458`, `arXiv:2606.09972v2`), the printed
formula for `(A^(N))⁻¹_{j,s}` contains `2^{N + 1/2 - j}` in both the diagonal branch `s = j` and
the off-diagonal branch `s < j`. At `N = 0`, `A^{(0)}_{0,0} = 1/2` while the printed formula gives
`2^{1/2}`, yielding `(A^{(0)} (A^{(0)})^{-1}_{printed})_{0,0} = (√2)⁻¹ ≠ 1`. Replacing
`2^{N + 1/2 - j}` by `2^{N + 1 - j}` yields the exact two-sided inverse of `A^{(N)}` for all
`N : ℕ`.
-/

public section

namespace Papers.arxiv_2606_09972

open Matrix Polynomial
open scoped PowerSeries LaurentSeries

/-! ### Generalized Binomial Coefficients -/

/-- Generalized binomial coefficient `α (α - 1) ⋯ (α - k + 1) / k!` over `ℚ`. -/
noncomputable def genBinom (α : ℚ) (k : ℕ) : ℚ :=
  ((ascPochhammer ℚ k).eval (α - (k : ℚ) + 1)) / (k.factorial : ℚ)

/-- Unfolding lemma for `genBinom`. -/
theorem genBinom_def (α : ℚ) (k : ℕ) :
    genBinom α k = ((ascPochhammer ℚ k).eval (α - (k : ℚ) + 1)) / (k.factorial : ℚ) := by
  rfl

@[simp]
theorem genBinom_zero (α : ℚ) : genBinom α 0 = 1 := by
  simp [genBinom]

@[simp]
theorem genBinom_one (α : ℚ) : genBinom α 1 = α := by
  simp [genBinom]

/-- Generalized binomial coefficient as a rational polynomial in the upper argument `α`. -/
noncomputable def genBinomPoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) *
    (ascPochhammer ℚ k).comp (Polynomial.X - Polynomial.C ((k : ℚ) - 1))

/-- Unfolding lemma for `genBinomPoly`. -/
theorem genBinomPoly_def (k : ℕ) :
    genBinomPoly k = Polynomial.C ((k.factorial : ℚ)⁻¹) *
      (ascPochhammer ℚ k).comp (Polynomial.X - Polynomial.C ((k : ℚ) - 1)) := by
  rfl

@[simp]
theorem genBinomPoly_eval (k : ℕ) (α : ℚ) : (genBinomPoly k).eval α = genBinom α k := by
  simp only [genBinomPoly, genBinom, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [show α - ((k : ℚ) - 1) = α - (k : ℚ) + 1 by ring, div_eq_inv_mul]

/-- Equivalence between `genBinom` and Mathlib's `Ring.choose` over `ℚ`. -/
theorem genBinom_eq_ringChoose (α : ℚ) (k : ℕ) : genBinom α k = Ring.choose α k := by
  rw [genBinom, Ring.choose_eq_smul, smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]

/-! ### Wiener-Hopf Matrix `A^(N)` and Appendix B Erratum -/

/-- The `(N + 1) × (N + 1)` lower-triangular Wiener-Hopf recursion matrix `A^(N)` over `ℚ`. -/
noncomputable def whMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ :=
  Matrix.of fun s j ↦
    if j.1 ≤ s.1 then
      (-1 : ℚ) ^ (N - s.1) *
        (ascPochhammer ℚ (s.1 - j.1)).eval ((N : ℚ) + 1 / 2 - (j.1 : ℚ)) /
        (((s.1 - j.1).factorial : ℚ) * (2 : ℚ) ^ (N + s.1 + 1 - 2 * j.1))
    else 0

/-- Entrywise unfolding lemma for `whMatrix`. -/
theorem whMatrix_def (N : ℕ) (s j : Fin (N + 1)) :
    whMatrix N s j =
      if j.1 ≤ s.1 then
        (-1 : ℚ) ^ (N - s.1) *
          (ascPochhammer ℚ (s.1 - j.1)).eval ((N : ℚ) + 1 / 2 - (j.1 : ℚ)) /
          (((s.1 - j.1).factorial : ℚ) * (2 : ℚ) ^ (N + s.1 + 1 - 2 * j.1))
      else 0 := by
  rfl

/-- Lower-triangular entry formula for `whMatrix` when `j ≤ s`. -/
theorem whMatrix_apply_of_le {N : ℕ} {s j : Fin (N + 1)} (h : j.1 ≤ s.1) :
    whMatrix N s j =
      (-1 : ℚ) ^ (N - s.1) *
        (ascPochhammer ℚ (s.1 - j.1)).eval ((N : ℚ) + 1 / 2 - (j.1 : ℚ)) /
        (((s.1 - j.1).factorial : ℚ) * (2 : ℚ) ^ (N + s.1 + 1 - 2 * j.1)) := by
  simp [whMatrix_def, h]

@[simp]
theorem whMatrix_apply_of_gt {N : ℕ} {s j : Fin (N + 1)} (h : s.1 < j.1) :
    whMatrix N s j = 0 := by
  simp [whMatrix_def, Nat.not_le_of_gt h]

@[simp]
theorem whMatrix_diag (N : ℕ) (j : Fin (N + 1)) :
    whMatrix N j j = (-1 : ℚ) ^ (N - j.1) / (2 : ℚ) ^ (N + 1 - j.1) := by
  rw [whMatrix_apply_of_le le_rfl, Nat.sub_self, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, mul_one]
  congr 2
  omega

/-- Every diagonal entry of `whMatrix N` is nonzero. -/
theorem whMatrix_diag_ne_zero (N : ℕ) (j : Fin (N + 1)) : whMatrix N j j ≠ 0 := by
  rw [whMatrix_diag]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

/-- The real-valued candidate inverse matrix with `2 ^ (N + 1 / 2 - j)` in both the diagonal
branch `s = j` and the strict lower-triangular branch `s < j`. -/
noncomputable def whMatrixInvPrinted (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j s ↦
    if j.1 < s.1 then 0
    else if s.1 = j.1 then
      (-1 : ℝ) ^ ((j.1 : ℤ) - (N : ℤ)) * (2 : ℝ) ^ ((N : ℝ) + 1 / 2 - (j.1 : ℝ))
    else
      (2 : ℝ) ^ ((N : ℝ) + 1 / 2 - (j.1 : ℝ)) * ((N : ℝ) + 1 / 2 - (s.1 : ℝ)) *
        (genBinom ((N : ℚ) - (j.1 : ℚ) - 1 / 2) (j.1 - s.1 - 1) : ℝ) /
        (((j.1 - s.1 : ℕ) : ℝ) * (2 : ℝ) ^ (j.1 - s.1) * (-1 : ℝ) ^ (N - j.1))

/-- Entrywise unfolding lemma for `whMatrixInvPrinted`. -/
theorem whMatrixInvPrinted_def (N : ℕ) (j s : Fin (N + 1)) :
    whMatrixInvPrinted N j s =
      if j.1 < s.1 then 0
      else if s.1 = j.1 then
        (-1 : ℝ) ^ ((j.1 : ℤ) - (N : ℤ)) * (2 : ℝ) ^ ((N : ℝ) + 1 / 2 - (j.1 : ℝ))
      else
        (2 : ℝ) ^ ((N : ℝ) + 1 / 2 - (j.1 : ℝ)) * ((N : ℝ) + 1 / 2 - (s.1 : ℝ)) *
          (genBinom ((N : ℚ) - (j.1 : ℚ) - 1 / 2) (j.1 - s.1 - 1) : ℝ) /
          (((j.1 - s.1 : ℕ) : ℝ) * (2 : ℝ) ^ (j.1 - s.1) * (-1 : ℝ) ^ (N - j.1)) := by
  rfl

@[simp]
theorem whMatrixInvPrinted_apply_of_lt {N : ℕ} {j s : Fin (N + 1)} (h : j.1 < s.1) :
    whMatrixInvPrinted N j s = 0 := by
  simp [whMatrixInvPrinted_def, h]

@[simp]
theorem whMatrixInvPrinted_diag (N : ℕ) (j : Fin (N + 1)) :
    whMatrixInvPrinted N j j =
      (-1 : ℝ) ^ ((j.1 : ℤ) - (N : ℤ)) * (2 : ℝ) ^ ((N : ℝ) + 1 / 2 - (j.1 : ℝ)) := by
  simp [whMatrixInvPrinted_def]

/-- Counterexample at `N = 0` showing that `whMatrixInvPrinted 0` is not the inverse of
`whMatrix 0`: their product at `(0, 0)` equals `(Real.sqrt 2)⁻¹ ≠ 1`. -/
theorem whMatrix_mul_whMatrixInvPrinted_zero_ne_one :
    ((whMatrix 0).map (algebraMap ℚ ℝ) * whMatrixInvPrinted 0) 0 0 = (Real.sqrt 2)⁻¹ ∧
      (whMatrix 0).map (algebraMap ℚ ℝ) * whMatrixInvPrinted 0 ≠ 1 := by
  have h00 : ((whMatrix 0).map (algebraMap ℚ ℝ) * whMatrixInvPrinted 0) 0 0 = (Real.sqrt 2)⁻¹ := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, whMatrix_diag,
      whMatrixInvPrinted_diag]
    norm_num [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    linarith [hsq]
  refine ⟨h00, fun h1 ↦ ?_⟩
  have heq : ((whMatrix 0).map (algebraMap ℚ ℝ) * whMatrixInvPrinted 0) 0 0 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := congrArg (fun M ↦ M 0 0) h1
  rw [h00, Matrix.one_apply_eq] at heq
  linarith [inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two]

/-! ### Repaired Exact Inverse `(A^(N))⁻¹` -/

/-- Sign identity reconciling the integer exponent `(j : ℤ) - (N : ℤ)` with `N - j : ℕ`
when `j ≤ N`. -/
theorem neg_one_zpow_sub_real (j N : ℕ) (h : j ≤ N) :
    (-1 : ℝ) ^ ((j : ℤ) - (N : ℤ)) = ((-1 : ℚ) ^ (N - j) : ℝ) := by
  have hsub : (j : ℤ) - (N : ℤ) = -((N - j : ℕ) : ℤ) := by omega
  rw [hsub, zpow_neg, zpow_natCast,
    show ((-1 : ℚ) ^ (N - j) : ℝ) = (-1 : ℝ) ^ (N - j) by norm_cast]
  rcases neg_one_pow_eq_or ℝ (N - j) with h1 | h1 <;> rw [h1] <;> norm_num

/-- The exact rational inverse `(A^(N))⁻¹` of `whMatrix N`, replacing `2 ^ (N + 1 / 2 - j)` by
`2 ^ (N + 1 - j)`. -/
noncomputable def whMatrixInv (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ :=
  Matrix.of fun j s ↦
    if j.1 < s.1 then 0
    else if s.1 = j.1 then
      (-1 : ℚ) ^ (N - j.1) * (2 : ℚ) ^ (N + 1 - j.1)
    else
      (2 : ℚ) ^ (N + 1 - j.1) * ((N : ℚ) + 1 / 2 - (s.1 : ℚ)) *
        genBinom ((N : ℚ) - (j.1 : ℚ) - 1 / 2) (j.1 - s.1 - 1) /
        (((j.1 - s.1 : ℕ) : ℚ) * (2 : ℚ) ^ (j.1 - s.1) * (-1 : ℚ) ^ (N - j.1))

/-- Entrywise unfolding lemma for `whMatrixInv`. -/
theorem whMatrixInv_def (N : ℕ) (j s : Fin (N + 1)) :
    whMatrixInv N j s =
      if j.1 < s.1 then 0
      else if s.1 = j.1 then
        (-1 : ℚ) ^ (N - j.1) * (2 : ℚ) ^ (N + 1 - j.1)
      else
        (2 : ℚ) ^ (N + 1 - j.1) * ((N : ℚ) + 1 / 2 - (s.1 : ℚ)) *
          genBinom ((N : ℚ) - (j.1 : ℚ) - 1 / 2) (j.1 - s.1 - 1) /
          (((j.1 - s.1 : ℕ) : ℚ) * (2 : ℚ) ^ (j.1 - s.1) * (-1 : ℚ) ^ (N - j.1)) := by
  rfl

@[simp]
theorem whMatrixInv_apply_of_lt {N : ℕ} {j s : Fin (N + 1)} (h : j.1 < s.1) :
    whMatrixInv N j s = 0 := by
  simp [whMatrixInv_def, h]

@[simp]
theorem whMatrixInv_diag (N : ℕ) (j : Fin (N + 1)) :
    whMatrixInv N j j = (-1 : ℚ) ^ (N - j.1) * (2 : ℚ) ^ (N + 1 - j.1) := by
  simp [whMatrixInv_def]

/-- Strict lower-triangular entry formula for `whMatrixInv` when `s < j`. -/
theorem whMatrixInv_apply_of_gt {N : ℕ} {j s : Fin (N + 1)} (h : s.1 < j.1) :
    whMatrixInv N j s =
      (2 : ℚ) ^ (N + 1 - j.1) * ((N : ℚ) + 1 / 2 - (s.1 : ℚ)) *
        genBinom ((N : ℚ) - (j.1 : ℚ) - 1 / 2) (j.1 - s.1 - 1) /
        (((j.1 - s.1 : ℕ) : ℚ) * (2 : ℚ) ^ (j.1 - s.1) * (-1 : ℚ) ^ (N - j.1)) := by
  simp [whMatrixInv_def, Nat.not_lt_of_gt h, h.ne]

/-! ### Laurent Series Proof of `whMatrix N * whMatrixInv N = 1` -/

private noncomputable def cPoly (i : ℕ) : Polynomial ℚ :=
  if i = 0 then 1
  else Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X *
    (genBinomPoly (i - 1)).comp (Polynomial.X - Polynomial.C ((i : ℚ) + 1))

private lemma cPoly_zero : cPoly 0 = 1 := rfl

private lemma cPoly_succ (r : ℕ) :
    cPoly (r + 1) = Polynomial.C (((r + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X *
      (genBinomPoly r).comp (Polynomial.X - Polynomial.C (((r + 1 : ℕ) : ℚ) + 1)) := by
  simp [cPoly]

private noncomputable def prodSumPoly (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℚ) ^ (k - i) / ((k - i).factorial : ℚ)) *
      (ascPochhammer ℚ (k - i)).comp (Polynomial.X - Polynomial.C (i : ℚ)) * cPoly i

private lemma neg_one_pow_mul_neg_one_pow_of_le {N s t i : ℕ} (hs : s ≤ N) (hti : t + i ≤ s) :
    (-1 : ℚ) ^ (N - s) * (-1 : ℚ) ^ (N - (t + i)) = (-1 : ℚ) ^ (s - t - i) := by
  rw [← pow_add, show N - s + (N - (t + i)) = 2 * (N - s) + (s - t - i) by omega, pow_add,
    pow_mul]
  norm_num

private lemma whMatrix_mul_whMatrixInv_entry_of_lt {N : ℕ} {s t : Fin (N + 1)} (h : t.1 < s.1) :
    (whMatrix N * whMatrixInv N) s t =
      ((2 : ℚ) ^ (s.1 - t.1))⁻¹ *
        (prodSumPoly (s.1 - t.1)).eval ((N : ℚ) + 1 / 2 - (t.1 : ℚ)) := by
  set k := s.1 - t.1
  set a : ℚ := (N : ℚ) + 1 / 2 - (t.1 : ℚ)
  let f : ℕ → Fin (N + 1) := fun i ↦ if hi : t.1 + i ≤ N then ⟨t.1 + i, by omega⟩ else 0
  let S : Finset (Fin (N + 1)) := (Finset.range (k + 1)).image f
  have hf_val : ∀ i ≤ k, (f i).1 = t.1 + i := fun i hi ↦ by
    have hle : t.1 + i ≤ N := by omega
    simp [f, hle]
  rw [Matrix.mul_apply]
  have hzero : ∀ j ∈ Finset.univ, j ∉ S → whMatrix N s j * whMatrixInv N j t = 0 := by
    intro j _ hj
    by_cases hlt : j.1 < t.1
    · rw [whMatrixInv_apply_of_lt hlt, mul_zero]
    · by_cases hgt : s.1 < j.1
      · rw [whMatrix_apply_of_gt hgt, zero_mul]
      · exfalso
        apply hj
        refine Finset.mem_image.mpr ⟨j.1 - t.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext; rw [hf_val (j.1 - t.1) (by omega)]; omega
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero, Finset.sum_image]
  · rw [prodSumPoly, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfi : (f i).1 = t.1 + i := hf_val i hik
    have hsN : s.1 ≤ N := Nat.lt_succ_iff.mp s.2
    rw [whMatrix_apply_of_le (by rw [hfi]; omega)]
    rcases i with _ | r
    · have hft : f 0 = t := by ext; rw [hf_val 0 (Nat.zero_le k), add_zero]
      rw [hft, whMatrixInv_diag]
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_sub, eval_X, Nat.cast_zero,
        sub_zero, cPoly_zero, mul_one, Nat.sub_zero]
      have hsign : (-1 : ℚ) ^ (N - s.1) * (-1 : ℚ) ^ (N - t.1) = (-1 : ℚ) ^ k := by
        simpa using neg_one_pow_mul_neg_one_pow_of_le hsN (show t.1 + 0 ≤ s.1 by omega)
      have h2t : (2 : ℚ) ^ (N + 1 - t.1) ≠ 0 := by positivity
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      have hkf : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [show N + s.1 + 1 - 2 * t.1 = (N + 1 - t.1) + k by omega, pow_add,
        show s.1 - t.1 = k from rfl]
      calc
        (-1 : ℚ) ^ (N - s.1) * (ascPochhammer ℚ k).eval a /
            ((k.factorial : ℚ) * ((2 : ℚ) ^ (N + 1 - t.1) * (2 : ℚ) ^ k)) *
            ((-1 : ℚ) ^ (N - t.1) * (2 : ℚ) ^ (N + 1 - t.1))
          = ((-1 : ℚ) ^ (N - s.1) * (-1 : ℚ) ^ (N - t.1)) *
              (ascPochhammer ℚ k).eval a / ((k.factorial : ℚ) * (2 : ℚ) ^ k) := by
            field_simp [h2t, h2k, hkf]
        _ = ((2 : ℚ) ^ k)⁻¹ *
              ((-1 : ℚ) ^ k / (k.factorial : ℚ) * (ascPochhammer ℚ k).eval a) := by
            rw [hsign]; ring
    · rw [whMatrixInv_apply_of_gt (by rw [hfi]; omega), hfi]
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_sub, eval_X, cPoly_succ,
        genBinomPoly_eval]
      have hsign := neg_one_pow_mul_neg_one_pow_of_le hsN (show t.1 + (r + 1) ≤ s.1 by omega)
      have hdiv_sign :
          ((-1 : ℚ) ^ (N - (t.1 + (r + 1))))⁻¹ = (-1 : ℚ) ^ (N - (t.1 + (r + 1))) := by
        rcases neg_one_pow_eq_or ℚ (N - (t.1 + (r + 1))) with h1 | h1 <;> simp [h1]
      rw [show t.1 + (r + 1) - t.1 - 1 = r by omega, show t.1 + (r + 1) - t.1 = r + 1 by omega,
        show s.1 - (t.1 + (r + 1)) = k - (r + 1) by omega,
        show (N : ℚ) + 1 / 2 - ((t.1 + (r + 1) : ℕ) : ℚ) = a - ((r + 1 : ℕ) : ℚ) by
          push_cast; simp [a]; ring,
        show (N : ℚ) - ((t.1 + (r + 1) : ℕ) : ℚ) - 1 / 2 = a - (((r + 1 : ℕ) : ℚ) + 1) by
          push_cast; simp [a]; ring,
        show N + s.1 + 1 - 2 * (t.1 + (r + 1)) =
          (N + 1 - (t.1 + (r + 1))) + (k - (r + 1)) by omega, pow_add]
      have h2a : (2 : ℚ) ^ (N + 1 - (t.1 + (r + 1))) ≠ 0 := by positivity
      have h2b : (2 : ℚ) ^ (k - (r + 1)) ≠ 0 := by positivity
      have h2c : (2 : ℚ) ^ (r + 1) ≠ 0 := by positivity
      have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hkf : (((k - (r + 1)).factorial : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (k - (r + 1))
      calc
        (-1 : ℚ) ^ (N - s.1) *
            (ascPochhammer ℚ (k - (r + 1))).eval (a - ((r + 1 : ℕ) : ℚ)) /
            (((k - (r + 1)).factorial : ℚ) *
              ((2 : ℚ) ^ (N + 1 - (t.1 + (r + 1))) * (2 : ℚ) ^ (k - (r + 1)))) *
            ((2 : ℚ) ^ (N + 1 - (t.1 + (r + 1))) * a *
              genBinom (a - (((r + 1 : ℕ) : ℚ) + 1)) r /
              (((r + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ (N - (t.1 + (r + 1)))))
          = (((-1 : ℚ) ^ (N - s.1) * ((-1 : ℚ) ^ (N - (t.1 + (r + 1))))⁻¹) *
              (ascPochhammer ℚ (k - (r + 1))).eval (a - ((r + 1 : ℕ) : ℚ)) /
              ((k - (r + 1)).factorial : ℚ)) *
              (((r + 1 : ℕ) : ℚ)⁻¹ * a * genBinom (a - (((r + 1 : ℕ) : ℚ) + 1)) r) /
              ((2 : ℚ) ^ (k - (r + 1)) * (2 : ℚ) ^ (r + 1)) := by
            field_simp [h2a, h2b, h2c, hr1, hkf]
        _ = ((2 : ℚ) ^ k)⁻¹ *
              ((-1 : ℚ) ^ (k - (r + 1)) / ((k - (r + 1)).factorial : ℚ) *
                (ascPochhammer ℚ (k - (r + 1))).eval (a - ((r + 1 : ℕ) : ℚ)) *
                (((r + 1 : ℕ) : ℚ)⁻¹ * a * genBinom (a - (((r + 1 : ℕ) : ℚ) + 1)) r)) := by
            rw [hdiv_sign, hsign, ← pow_add, ← show k = (k - (r + 1)) + (r + 1) by omega]; ring
  · intro i₁ hi₁ i₂ hi₂ heq
    have hval := congrArg Fin.val heq
    rw [hf_val i₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)),
      hf_val i₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂))] at hval
    omega

private lemma ySeries_order :
    (PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧).order = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  refine ⟨by simp [mul_add], fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  simp

private lemma derivative_ySeries :
    LaurentSeries.derivative ℚ ((PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [← PowerSeries.coe_derivative]
  congr 1
  simp only [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_one, map_add,
    smul_eq_mul, mul_one]
  ring

private lemma coeff_neg_one_ySeries_zpow_mul (n : ℤ) :
    (((PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) : ℚ⸨X⸩) ^ n *
      ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)).coeff (-1) = if n = -1 then 1 else 0 := by
  rw [← derivative_ySeries]
  exact PowerSeries.coeff_neg_one_coe_zpow_mul_derivative ySeries_order n

private lemma coe_one_add_X_zpow_neg (n : ℕ) :
    ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (-(n : ℤ)) =
      (PowerSeries.binomialSeries ℚ (-(n : ℚ)) : ℚ⸨X⸩) := by
  have hmul : ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (n : ℤ) *
      (PowerSeries.binomialSeries ℚ (-(n : ℚ)) : ℚ⸨X⸩) = 1 := by
    rw [zpow_natCast, ← PowerSeries.coe_pow,
      ← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) n, ← PowerSeries.coe_mul,
      ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero,
      PowerSeries.coe_one]
  rw [zpow_neg, inv_eq_of_mul_eq_one_right hmul]

private lemma coe_ySeries_zpow_neg (n : ℕ) :
    ((PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (-(n : ℤ)) =
      HahnSeries.single (-(n : ℤ)) 1 * (PowerSeries.binomialSeries ℚ (-(n : ℚ)) : ℚ⸨X⸩) := by
  rw [PowerSeries.coe_mul, mul_zpow, PowerSeries.coe_X, coe_one_add_X_zpow_neg]
  congr 1
  rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
    HahnSeries.inv_single, inv_one]

private lemma coeff_one_add_X_pow_mul_one_add_two_X {n i : ℕ} (hi : i ≤ n + 1) :
    PowerSeries.coeff i ((1 + PowerSeries.X : ℚ⟦X⟧) ^ n * (1 + 2 * PowerSeries.X)) =
      (cPoly i).eval ((n + i + 1 : ℕ) : ℚ) := by
  rcases i with _ | r
  · simp [cPoly_zero, mul_add]
  · simp only [cPoly_succ, eval_mul, eval_C, eval_X, eval_comp, eval_sub, genBinomPoly_eval]
    have hsplit : (1 + PowerSeries.X : ℚ⟦X⟧) ^ n * (1 + 2 * PowerSeries.X) =
        (1 + PowerSeries.X) ^ n + 2 * (PowerSeries.X * (1 + PowerSeries.X) ^ n) := by ring
    rw [hsplit, map_add, PowerSeries.coeff_ofNat_mul,
      ← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) n, ← pow_one (PowerSeries.X : ℚ⟦X⟧),
      PowerSeries.coeff_X_pow_mul, PowerSeries.binomialSeries_coeff,
      PowerSeries.binomialSeries_coeff]
    simp only [smul_eq_mul, mul_one, Ring.choose_natCast]
    have hrn : r ≤ n := by omega
    have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hchq : ((r + 1 : ℕ) : ℚ) * (n.choose (r + 1) : ℚ) =
        ((n : ℚ) - (r : ℚ)) * (n.choose r : ℚ) := by
      have hcast : ((n.choose (r + 1) * (r + 1) : ℕ) : ℚ) =
          ((n.choose r * (n - r) : ℕ) : ℚ) := by exact_mod_cast Nat.choose_succ_right_eq n r
      push_cast [hrn] at hcast ⊢
      linear_combination hcast
    rw [show ((n + (r + 1) + 1 : ℕ) : ℚ) - (((r + 1 : ℕ) : ℚ) + 1) = (n : ℚ) by
        push_cast; ring, genBinom_eq_ringChoose, Ring.choose_natCast]
    calc
      (n.choose (r + 1) : ℚ) + 2 * (n.choose r : ℚ)
        = (((n : ℚ) - (r : ℚ)) / ((r + 1 : ℕ) : ℚ) + 2) * (n.choose r : ℚ) := by
          field_simp [hr1]; linarith
      _ = ((r + 1 : ℕ) : ℚ)⁻¹ * ((n + (r + 1) + 1 : ℕ) : ℚ) * (n.choose r : ℚ) := by
          push_cast; field_simp [hr1]; ring

private lemma coeff_neg_one_one_add_X_pow_mul_ySeries_zpow {m k i : ℕ}
    (hm : 2 * k + 1 ≤ m) (hi : i ≤ k) :
    (((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ m *
      ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) *
      ((PowerSeries.X * (1 + PowerSeries.X) : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (-((i : ℤ) + 1))).coeff (-1) =
      (cPoly i).eval (m : ℚ) := by
  have hm_split : m = (m - i - 1) + (i + 1) := by omega
  rw [show -((i : ℤ) + 1) = -((i + 1 : ℕ) : ℤ) by omega, coe_ySeries_zpow_neg (i + 1)]
  have hpow : ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ m *
      (PowerSeries.binomialSeries ℚ (-((i + 1 : ℕ) : ℚ)) : ℚ⸨X⸩) =
      ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (m - i - 1) := by
    conv_lhs => rw [hm_split, pow_add, mul_assoc]
    rw [← PowerSeries.coe_pow (1 + PowerSeries.X) (i + 1),
      ← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) (i + 1), ← PowerSeries.coe_mul,
      ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero,
      PowerSeries.coe_one, mul_one]
  have hprod : ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ m *
      ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) *
      (HahnSeries.single (-((i + 1 : ℕ) : ℤ)) 1 *
        (PowerSeries.binomialSeries ℚ (-((i + 1 : ℕ) : ℚ)) : ℚ⸨X⸩)) =
      HahnSeries.single (-((i + 1 : ℕ) : ℤ)) 1 *
        (((1 + PowerSeries.X : ℚ⟦X⟧) ^ (m - i - 1) * (1 + 2 * PowerSeries.X) : ℚ⟦X⟧) :
          ℚ⸨X⸩) := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, ← hpow]; ring
  rw [hprod, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - (-((i + 1 : ℕ) : ℤ)) = (i : ℤ) by omega,
    LaurentSeries.coeff_coe_powerSeries, coeff_one_add_X_pow_mul_one_add_two_X (by omega)]
  congr 1
  exact_mod_cast (by omega : m - i - 1 + i + 1 = m)

private lemma coeff_delta_eq_zero {m k : ℕ} (hm : 2 * k + 1 ≤ m) :
    let y : ℚ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)
    let Δ : ℚ⟦X⟧ := (1 + PowerSeries.X) ^ m -
      ∑ i ∈ Finset.range (k + 1), PowerSeries.C ((cPoly i).eval (m : ℚ)) * (y ^ i)
    ∀ n ≤ k, PowerSeries.coeff n Δ = 0 := by
  intro y Δ
  have hmain : ∀ n : ℕ, n ≤ k + 1 → ∀ j < n, PowerSeries.coeff j Δ = 0 := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro hn j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjn
      · exact ih (by omega) j hjlt
      · rw [hjn]
        have hprev : ∀ l < n, PowerSeries.coeff l Δ = 0 := ih (by omega)
        let ψ : ℚ⟦X⟧ :=
          (1 + 2 * PowerSeries.X) * PowerSeries.binomialSeries ℚ (-((n + 1 : ℕ) : ℚ))
        have hψ0 : PowerSeries.coeff 0 ψ = 1 := by
          simp [ψ, PowerSeries.coeff_zero_eq_constantCoeff]
        have hmul_coeff : PowerSeries.coeff n (Δ * ψ) = PowerSeries.coeff n Δ := by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
          · rw [hψ0, mul_one]
          · intro ab hab hne
            have hsum : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            rw [hprev ab.1 (by by_contra hge; apply hne; ext <;> omega), zero_mul]
          · simp
        let L : ℚ⸨X⸩ := (Δ : ℚ⸨X⸩) * ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) *
          (y : ℚ⸨X⸩) ^ (-((n : ℤ) + 1))
        have hL1 : L.coeff (-1) = PowerSeries.coeff n Δ := by
          have hL_eq :
              L = HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 * ((Δ * ψ : ℚ⟦X⟧) : ℚ⸨X⸩) := by
            simp only [L, ψ, PowerSeries.coe_mul]
            rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by omega, coe_ySeries_zpow_neg (n + 1)]
            ring
          rw [hL_eq, HahnSeries.coeff_single_mul, one_mul,
            show (-1 : ℤ) - (-((n + 1 : ℕ) : ℤ)) = (n : ℤ) by omega,
            LaurentSeries.coeff_coe_powerSeries, hmul_coeff]
        have hL2 : L.coeff (-1) = 0 := by
          have hΔ_coe : (Δ : ℚ⸨X⸩) = ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ m -
              ∑ i ∈ Finset.range (k + 1),
                HahnSeries.C ((cPoly i).eval (m : ℚ)) * ((y : ℚ⸨X⸩) ^ i) := by
            simp only [Δ, PowerSeries.coe_sub, PowerSeries.coe_pow]
            congr 1
            rw [show (∑ i ∈ Finset.range (k + 1),
                PowerSeries.C ((cPoly i).eval (m : ℚ)) * y ^ i : ℚ⟦X⟧) =
                (HahnSeries.ofPowerSeries ℤ ℚ) (∑ i ∈ Finset.range (k + 1),
                  PowerSeries.C ((cPoly i).eval (m : ℚ)) * y ^ i) from rfl, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ((PowerSeries.C ((cPoly i).eval (m : ℚ)) * y ^ i : ℚ⟦X⟧) : ℚ⸨X⸩) = _
            rw [PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow]
          have hL_split : L =
              ((1 + PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ m *
                ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) * (y : ℚ⸨X⸩) ^ (-((n : ℤ) + 1)) -
              ∑ i ∈ Finset.range (k + 1), HahnSeries.C ((cPoly i).eval (m : ℚ)) *
                ((y : ℚ⸨X⸩) ^ ((i : ℤ) - ((n : ℤ) + 1)) *
                  ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)) := by
            simp only [L, hΔ_coe, sub_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hy_ne : (y : ℚ⸨X⸩) ≠ 0 := by
              intro hy0
              have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff (1 : ℕ)) hy0
              rw [LaurentSeries.coeff_coe_powerSeries, HahnSeries.coeff_zero] at hc
              norm_num [y, mul_add, PowerSeries.coeff_X_pow] at hc
            rw [← zpow_natCast (y : ℚ⸨X⸩) i,
              show HahnSeries.C ((cPoly i).eval (m : ℚ)) * (y : ℚ⸨X⸩) ^ (i : ℤ) *
                ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) * (y : ℚ⸨X⸩) ^ (-((n : ℤ) + 1)) =
                HahnSeries.C ((cPoly i).eval (m : ℚ)) *
                  (((y : ℚ⸨X⸩) ^ (i : ℤ) * (y : ℚ⸨X⸩) ^ (-((n : ℤ) + 1))) *
                    ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)) by ring,
              ← zpow_add₀ hy_ne, sub_eq_add_neg]
          rw [hL_split, HahnSeries.coeff_sub,
            coeff_neg_one_one_add_X_pow_mul_ySeries_zpow hm (by omega), HahnSeries.coeff_sum]
          have hsum : ∑ i ∈ Finset.range (k + 1),
              (HahnSeries.C ((cPoly i).eval (m : ℚ)) *
                ((y : ℚ⸨X⸩) ^ ((i : ℤ) - ((n : ℤ) + 1)) *
                  ((1 + 2 * PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩))).coeff (-1) =
              (cPoly n).eval (m : ℚ) := by
            rw [Finset.sum_eq_single n]
            · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
                coeff_neg_one_ySeries_zpow_mul]
              simp
            · intro i _ hine
              rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
                coeff_neg_one_ySeries_zpow_mul, ite_eq_right (by omega), mul_zero]
            · intro hn_mem
              exact False.elim (hn_mem (Finset.mem_range.mpr (by omega)))
          rw [hsum, sub_self]
        rw [← hL1, hL2]
  exact fun n hn ↦ hmain (k + 1) le_rfl n (Nat.lt_succ_of_le hn)

private lemma prodSumPoly_eval_nat {k m : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 1 ≤ m) :
    (prodSumPoly k).eval (m : ℚ) = 0 := by
  let y : ℚ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)
  let Δ : ℚ⟦X⟧ := (1 + PowerSeries.X) ^ m -
    ∑ i ∈ Finset.range (k + 1), PowerSeries.C ((cPoly i).eval (m : ℚ)) * (y ^ i)
  let invF : ℚ⟦X⟧ := PowerSeries.binomialSeries ℚ (-(m : ℚ))
  have h1 : PowerSeries.coeff k (Δ * invF) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [coeff_delta_eq_zero hm ab.1 (by omega), zero_mul]
  have hpow_inv : (1 + PowerSeries.X : ℚ⟦X⟧) ^ m * invF = 1 := by
    dsimp only [invF]
    rw [← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) m,
      ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]
  have h2 : PowerSeries.coeff k (Δ * invF) = -(prodSumPoly k).eval (m : ℚ) := by
    have hsplit : Δ * invF = 1 - ∑ i ∈ Finset.range (k + 1),
        PowerSeries.C ((cPoly i).eval (m : ℚ)) * (PowerSeries.X ^ i *
          PowerSeries.binomialSeries ℚ ((i : ℚ) - (m : ℚ))) := by
      simp only [Δ, sub_mul, hpow_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hyi : y ^ i = PowerSeries.X ^ i * PowerSeries.binomialSeries ℚ (i : ℚ) := by
        simp [y, mul_pow, PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ)]
      dsimp only [invF]
      rw [hyi, mul_assoc, mul_assoc, ← PowerSeries.binomialSeries_add,
        show (i : ℚ) + -(m : ℚ) = (i : ℚ) - (m : ℚ) by ring]
    rw [hsplit, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub, map_sum,
      prodSumPoly, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hik,
      PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      show (i : ℚ) - (m : ℚ) = -((m : ℚ) - (i : ℚ)) by ring, Ring.choose_neg,
      Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← genBinom_eq_ringChoose,
      genBinom_def]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
    rw [show (m : ℚ) - (i : ℚ) + ((k - i : ℕ) : ℚ) - 1 - ((k - i : ℕ) : ℚ) + 1 =
      (m : ℚ) - (i : ℚ) by ring]
    ring
  linarith

private lemma prodSumPoly_eq_zero {k : ℕ} (hk : 1 ≤ k) : prodSumPoly k = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  have hinj : Function.Injective (fun m : ℕ ↦ ((m + (2 * k + 1) : ℕ) : ℚ)) := fun a b hab ↦ by
    have := Nat.cast_injective hab
    omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro x ⟨m, rfl⟩
  exact prodSumPoly_eval_nat hk (by omega)

/-- Exact right inverse identity `whMatrix N * whMatrixInv N = 1` for all `N : ℕ`. -/
theorem whMatrix_mul_whMatrixInv (N : ℕ) : whMatrix N * whMatrixInv N = 1 := by
  ext s t
  rcases lt_trichotomy s.1 t.1 with hst | hst | hts
  · rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.ne_of_lt hst)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases le_or_gt j.1 s.1 with hjs | hsj
    · rw [whMatrixInv_apply_of_lt (lt_of_le_of_lt hjs hst), mul_zero]
    · rw [whMatrix_apply_of_gt hsj, zero_mul]
  · have hEq : s = t := Fin.ext hst
    subst hEq
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single s]
    · rw [whMatrix_diag, whMatrixInv_diag]
      have h2 : (2 : ℚ) ^ (N + 1 - s.1) ≠ 0 := by positivity
      have hsign : (-1 : ℚ) ^ (N - s.1) * (-1 : ℚ) ^ (N - s.1) = 1 := by
        rcases neg_one_pow_eq_or ℚ (N - s.1) with h1 | h1 <;> simp [h1]
      calc
        (-1 : ℚ) ^ (N - s.1) / (2 : ℚ) ^ (N + 1 - s.1) *
            ((-1 : ℚ) ^ (N - s.1) * (2 : ℚ) ^ (N + 1 - s.1))
          = ((-1 : ℚ) ^ (N - s.1) * (-1 : ℚ) ^ (N - s.1)) *
              ((2 : ℚ) ^ (N + 1 - s.1) / (2 : ℚ) ^ (N + 1 - s.1)) := by ring
        _ = 1 := by rw [hsign, div_self h2, mul_one]
    · intro j _ hj
      rcases lt_trichotomy j.1 s.1 with hjs | hjs | hsj
      · rw [whMatrixInv_apply_of_lt hjs, mul_zero]
      · exact False.elim (hj (Fin.ext hjs))
      · rw [whMatrix_apply_of_gt hsj, zero_mul]
    · simp
  · rw [Matrix.one_apply_ne (Fin.ne_of_lt hts).symm, whMatrix_mul_whMatrixInv_entry_of_lt hts,
      prodSumPoly_eq_zero (by omega), eval_zero, mul_zero]

/-- Exact left inverse identity `whMatrixInv N * whMatrix N = 1` for all `N : ℕ`. -/
theorem whMatrixInv_mul_whMatrix (N : ℕ) : whMatrixInv N * whMatrix N = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (N + 1)))).mp (whMatrix_mul_whMatrixInv N)

/-- Uniqueness of the solution to the Wiener-Hopf linear system `whMatrix N *ᵥ x = b`. -/
theorem whMatrix_mulVec_unique {N : ℕ} {x b : Fin (N + 1) → ℚ} (hx : whMatrix N *ᵥ x = b) :
    x = whMatrixInv N *ᵥ b := by
  calc
    x = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (whMatrixInv N * whMatrix N) *ᵥ x := by rw [whMatrixInv_mul_whMatrix]
    _ = whMatrixInv N *ᵥ (whMatrix N *ᵥ x) := (Matrix.mulVec_mulVec x _ _).symm
    _ = whMatrixInv N *ᵥ b := by rw [hx]

/-- `whMatrixInv N *ᵥ b` solves the Wiener-Hopf linear system `whMatrix N *ᵥ x = b`. -/
theorem whMatrix_mulVec_whMatrixInv (N : ℕ) (b : Fin (N + 1) → ℚ) :
    whMatrix N *ᵥ (whMatrixInv N *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, whMatrix_mul_whMatrixInv, Matrix.one_mulVec]

end Papers.arxiv_2606_09972

end
