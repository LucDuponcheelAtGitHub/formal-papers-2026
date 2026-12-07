module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. W. Hall, "Matrices with integer
   eigenvalues for all permutations of coefficients (thanks to Pythagoras!)", arXiv:2601.01083
   (v2), https://arxiv.org/abs/2601.01083. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01083.BasicEquations
public import Papers.arxiv_2601_01083.PythagoreanSolutions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Eigenvalue Formulas for Pythagorean Coefficient Permutations

This module formalizes Section "And the eigenvalues are ..." of Michael J. W. Hall, *Matrices
with integer eigenvalues for all permutations of coefficients (thanks to Pythagoras!)*
(`arXiv:2601.01083v2`, Parabola 61(3), 2025), establishing exact characteristic polynomial
factorizations and complex eigenvalue characterizations across all `24` coefficient permutations.
All results in this module are proved under standard Lean axioms.

## Main declarations

- `permRep`: the six coset representative permutations in `Equiv.Perm (Fin 4)` corresponding to
  the six displayed matrices `\eqref{perms}`.
- `perm_klein4_coset_partition` and `klein4_charpoly_partition`: partition of all `24`
  permutations into six cosets of the Klein-4 diagonal/off-diagonal swap group, preserving
  characteristic polynomials and complex eigenvalues.
- `charpoly_solQuad_permRep_0`..`charpoly_solQuad_permRep_5` and
  `hasEigenvalue_solQuad_all_perms`: exact characteristic polynomial factorizations and complex
  eigenvalues `\eqref{dadah}` for `solQuad t k l` (and `IsSolParams`).
- `permMat_smul` and `hasEigenvalue_complex_mat2_smul`: scaling bridge for integer multiples of
  `2 × 2` integer matrices.
- `charpoly_canQuad_permRep`, `hasEigenvalue_canQuad_permRep`, and
  `hasEigenvalue_canQuad_all_perms`: specialization to the canonical family `canQuad r s t` and
  concrete triples `(3, 4, 5)` and `(5, 12, 13)`.

## Source correspondence

- Six representative permutations `\eqref{perms}` and Klein-4 swap symmetry:
  `permRep`, `permMat_permRep_0`..`permMat_permRep_5`, `permMat_mul_klein4_charpoly`,
  `perm_klein4_coset_partition`, `klein4_charpoly_partition`, `klein4_hasEigenvalue_partition`.
- Eigenvalue formulas `\eqref{dadah}`: `two_dvd_t_add_sub_of_pythagoreanTriple`,
  `charpoly_solQuad_permRep_0`..`charpoly_solQuad_permRep_5`,
  `hasEigenvalue_solQuad_permRep_0`..`hasEigenvalue_solQuad_permRep_5`,
  `hasEigenvalue_solQuad_all_perms`, `isSolParams_permRep_charpoly`,
  `isSolParams_permRep_hasEigenvalue`, `hasEigenvalue_isSolParams_all_perms`.
- Independence of the first two eigenvalue pairs from `k` and `l`:
  `charpoly_solQuad_permRep_0_indep`, `charpoly_solQuad_permRep_1_indep`.
- Canonical specialization `\eqref{can}` and concrete examples `(3, 4, 5)` and `(5, 12, 13)`
  (`\eqref{ex}` and Introduction): `charpoly_canQuad_permRep`, `hasEigenvalue_canQuad_permRep`,
  `hasEigenvalue_canQuad_all_perms`, `hasEigenvalue_5_3_2_0_permRep`,
  `hasEigenvalue_5_3_2_0_all_perms`, `hasEigenvalue_12_6_7_1_permRep`,
  `hasEigenvalue_12_6_7_1_all_perms`, `hasEigenvalue_mat2_6_1_7_12`.

## Formalization Notes

None in Section "And the eigenvalues are ...".
-/

public section

namespace Papers.arxiv_2601_01083

/-! ### Coset representatives and Klein-4 partition -/

/-- The six Klein-4 coset representative permutations in `Equiv.Perm (Fin 4)` yielding
`(a,b,c,d)`, `(b,a,d,c)`, `(a,d,c,b)`, `(d,a,b,c)`, `(a,b,d,c)`, and `(b,a,c,d)`. -/
def permRep : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 1 3
  | 3 => Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
  | 4 => Equiv.swap 2 3
  | 5 => Equiv.swap 0 1

/-- Definitional unfolding of `permRep`. -/
theorem permRep_def (i : Fin 6) :
    permRep i =
      match i with
      | 0 => 1
      | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
      | 2 => Equiv.swap 1 3
      | 3 => Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
      | 4 => Equiv.swap 2 3
      | 5 => Equiv.swap 0 1 := by
  unfold permRep
  rfl

@[simp] theorem permRep_zero_apply (j : Fin 4) : permRep 0 j = j := by
  rw [permRep_def]; rfl

@[simp] theorem permRep_one_zero : permRep 1 0 = 1 := by rw [permRep_def]; decide
@[simp] theorem permRep_one_one : permRep 1 1 = 0 := by rw [permRep_def]; decide
@[simp] theorem permRep_one_two : permRep 1 2 = 3 := by rw [permRep_def]; decide
@[simp] theorem permRep_one_three : permRep 1 3 = 2 := by rw [permRep_def]; decide

@[simp] theorem permRep_two_zero : permRep 2 0 = 0 := by rw [permRep_def]; decide
@[simp] theorem permRep_two_one : permRep 2 1 = 3 := by rw [permRep_def]; decide
@[simp] theorem permRep_two_two : permRep 2 2 = 2 := by rw [permRep_def]; decide
@[simp] theorem permRep_two_three : permRep 2 3 = 1 := by rw [permRep_def]; decide

@[simp] theorem permRep_three_zero : permRep 3 0 = 3 := by rw [permRep_def]; decide
@[simp] theorem permRep_three_one : permRep 3 1 = 0 := by rw [permRep_def]; decide
@[simp] theorem permRep_three_two : permRep 3 2 = 1 := by rw [permRep_def]; decide
@[simp] theorem permRep_three_three : permRep 3 3 = 2 := by rw [permRep_def]; decide

@[simp] theorem permRep_four_zero : permRep 4 0 = 0 := by rw [permRep_def]; decide
@[simp] theorem permRep_four_one : permRep 4 1 = 1 := by rw [permRep_def]; decide
@[simp] theorem permRep_four_two : permRep 4 2 = 3 := by rw [permRep_def]; decide
@[simp] theorem permRep_four_three : permRep 4 3 = 2 := by rw [permRep_def]; decide

@[simp] theorem permRep_five_zero : permRep 5 0 = 1 := by rw [permRep_def]; decide
@[simp] theorem permRep_five_one : permRep 5 1 = 0 := by rw [permRep_def]; decide
@[simp] theorem permRep_five_two : permRep 5 2 = 2 := by rw [permRep_def]; decide
@[simp] theorem permRep_five_three : permRep 5 3 = 3 := by rw [permRep_def]; decide

/-- Matrix of representative `0`: `mat2 (q 0) (q 1) (q 2) (q 3)`. -/
@[simp]
theorem permMat_permRep_0 (q : Fin 4 → ℤ) :
    permMat q (permRep 0) = mat2 (q 0) (q 1) (q 2) (q 3) := by
  simp [permMat_def]

/-- Matrix of representative `1`: `mat2 (q 1) (q 0) (q 3) (q 2)`. -/
@[simp]
theorem permMat_permRep_1 (q : Fin 4 → ℤ) :
    permMat q (permRep 1) = mat2 (q 1) (q 0) (q 3) (q 2) := by
  simp [permMat_def]

/-- Matrix of representative `2`: `mat2 (q 0) (q 3) (q 2) (q 1)`. -/
@[simp]
theorem permMat_permRep_2 (q : Fin 4 → ℤ) :
    permMat q (permRep 2) = mat2 (q 0) (q 3) (q 2) (q 1) := by
  simp [permMat_def]

/-- Matrix of representative `3`: `mat2 (q 3) (q 0) (q 1) (q 2)`. -/
@[simp]
theorem permMat_permRep_3 (q : Fin 4 → ℤ) :
    permMat q (permRep 3) = mat2 (q 3) (q 0) (q 1) (q 2) := by
  simp [permMat_def]

/-- Matrix of representative `4`: `mat2 (q 0) (q 1) (q 3) (q 2)`. -/
@[simp]
theorem permMat_permRep_4 (q : Fin 4 → ℤ) :
    permMat q (permRep 4) = mat2 (q 0) (q 1) (q 3) (q 2) := by
  simp [permMat_def]

/-- Matrix of representative `5`: `mat2 (q 1) (q 0) (q 2) (q 3)`. -/
@[simp]
theorem permMat_permRep_5 (q : Fin 4 → ℤ) :
    permMat q (permRep 5) = mat2 (q 1) (q 0) (q 2) (q 3) := by
  simp [permMat_def]

/-- Right multiplication by any element of the Klein-4 diagonal/off-diagonal swap group
preserves the characteristic polynomial of `permMat q π`. -/
theorem permMat_mul_klein4_charpoly (q : Fin 4 → ℤ) (π τ : Equiv.Perm (Fin 4))
    (hτ : τ = 1 ∨ τ = Equiv.swap 0 3 ∨ τ = Equiv.swap 1 2 ∨
      τ = Equiv.swap 0 3 * Equiv.swap 1 2) :
    (permMat q (π * τ)).charpoly = (permMat q π).charpoly := by
  rcases hτ with rfl | rfl | rfl | rfl
  · simp
  · rw [permMat_def, permMat_def]
    simp only [Equiv.Perm.mul_apply]
    have s0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
    have s1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
    have s2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
    have s3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
    rw [s0, s1, s2, s3, charpoly_mat2_swap_diag]
  · rw [permMat_def, permMat_def]
    simp only [Equiv.Perm.mul_apply]
    have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have s1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have s2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [s0, s1, s2, s3, charpoly_mat2_swap_offdiag]
  · rw [permMat_def, permMat_def]
    simp only [Equiv.Perm.mul_apply]
    have s0 : Equiv.swap (0 : Fin 4) 3 (Equiv.swap (1 : Fin 4) 2 0) = 3 := by decide
    have s1 : Equiv.swap (0 : Fin 4) 3 (Equiv.swap (1 : Fin 4) 2 1) = 2 := by decide
    have s2 : Equiv.swap (0 : Fin 4) 3 (Equiv.swap (1 : Fin 4) 2 2) = 1 := by decide
    have s3 : Equiv.swap (0 : Fin 4) 3 (Equiv.swap (1 : Fin 4) 2 3) = 0 := by decide
    rw [s0, s1, s2, s3, charpoly_mat2_swap_both]

private def cosetRepPair : Fin 4 → Fin 4 → Fin 6
  | 0, 3 | 3, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 0, 1 | 1, 0 => 2
  | 3, 2 | 2, 3 => 3
  | 0, 2 | 2, 0 => 4
  | _, _ => 5

private theorem permRep_symm_pair (x y : Fin 4) (hxy : x ≠ y) :
    ((permRep (cosetRepPair x y)).symm x = 0 ∧
      (permRep (cosetRepPair x y)).symm y = 3) ∨
    ((permRep (cosetRepPair x y)).symm x = 3 ∧
      (permRep (cosetRepPair x y)).symm y = 0) := by
  revert x y hxy
  rw [show permRep = fun i ↦ match i with
      | 0 => 1
      | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
      | 2 => Equiv.swap 1 3
      | 3 => Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
      | 4 => Equiv.swap 2 3
      | 5 => Equiv.swap 0 1 from funext permRep_def]
  decide

private theorem perm_eq_klein4_of_images {τ : Equiv.Perm (Fin 4)}
    (h03 : (τ 0 = 0 ∧ τ 3 = 3) ∨ (τ 0 = 3 ∧ τ 3 = 0)) :
    τ = 1 ∨ τ = Equiv.swap 0 3 ∨ τ = Equiv.swap 1 2 ∨
      τ = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  have h1 : τ 1 = 1 ∨ τ 1 = 2 := by
    have h10 : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
    have h13 : τ 1 ≠ τ 3 := τ.injective.ne (by decide)
    rcases h03 with ⟨h0, h3⟩ | ⟨h0, h3⟩
    · rw [h0] at h10; rw [h3] at h13; omega
    · rw [h0] at h10; rw [h3] at h13; omega
  have h2 : τ 2 = 1 ∨ τ 2 = 2 := by
    have h20 : τ 2 ≠ τ 0 := τ.injective.ne (by decide)
    have h23 : τ 2 ≠ τ 3 := τ.injective.ne (by decide)
    rcases h03 with ⟨h0, h3⟩ | ⟨h0, h3⟩
    · rw [h0] at h20; rw [h3] at h23; omega
    · rw [h0] at h20; rw [h3] at h23; omega
  have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  rcases h03 with ⟨h0, h3⟩ | ⟨h0, h3⟩ <;> rcases h1 with h1' | h1' <;>
    rcases h2 with h2' | h2'
  · exact absurd (h1'.trans h2'.symm) h12
  · left; ext j; fin_cases j <;> simp [h0, h1', h2', h3]
  · right; right; left; ext j; fin_cases j <;>
      simp [h0, h1', h2', h3, Equiv.swap_apply_of_ne_of_ne]
  · exact absurd (h1'.trans h2'.symm) h12
  · exact absurd (h1'.trans h2'.symm) h12
  · right; left; ext j; fin_cases j <;>
      simp [h0, h1', h2', h3, Equiv.swap_apply_of_ne_of_ne]
  · right; right; right; ext j; fin_cases j <;>
      simp [h0, h1', h2', h3, Equiv.swap_apply_of_ne_of_ne]
  · exact absurd (h1'.trans h2'.symm) h12

/-- Every permutation `σ : Equiv.Perm (Fin 4)` lies in a left coset `permRep i * V₄`
of the Klein-4 subgroup `{1, swap 0 3, swap 1 2, swap 0 3 * swap 1 2}`. -/
theorem perm_klein4_coset_partition (σ : Equiv.Perm (Fin 4)) :
    ∃ i : Fin 6, ∃ τ : Equiv.Perm (Fin 4),
      (τ = 1 ∨ τ = Equiv.swap 0 3 ∨ τ = Equiv.swap 1 2 ∨
        τ = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
      σ = permRep i * τ := by
  let i := cosetRepPair (σ 0) (σ 3)
  refine ⟨i, (permRep i)⁻¹ * σ, ?_, (mul_inv_cancel_left (permRep i) σ).symm⟩
  apply perm_eq_klein4_of_images
  simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
    permRep_symm_pair (σ 0) (σ 3) (σ.injective.ne (by decide))

/-- Characteristic polynomial partition across all `24` permutations: every `σ` shares its
characteristic polynomial with one of the six representatives `permRep i` uniformly in `q`. -/
theorem klein4_charpoly_partition (σ : Equiv.Perm (Fin 4)) :
    ∃ i : Fin 6, ∀ q : Fin 4 → ℤ,
      (permMat q σ).charpoly = (permMat q (permRep i)).charpoly := by
  obtain ⟨i, τ, hτ, rfl⟩ := perm_klein4_coset_partition σ
  exact ⟨i, fun q ↦ permMat_mul_klein4_charpoly q (permRep i) τ hτ⟩

/-- Complex eigenvalue partition across all `24` permutations: every `σ` has the exact same
complex eigenvalues as one of the six representatives `permRep i` uniformly in `q`. -/
theorem klein4_hasEigenvalue_partition (σ : Equiv.Perm (Fin 4)) :
    ∃ i : Fin 6, ∀ (q : Fin 4 → ℤ) (μ : ℂ),
      Module.End.HasEigenvalue (Matrix.toLin' ((permMat q σ).map (Int.castRingHom ℂ))) μ ↔
        Module.End.HasEigenvalue
          (Matrix.toLin' ((permMat q (permRep i)).map (Int.castRingHom ℂ))) μ := by
  obtain ⟨i, hi⟩ := klein4_charpoly_partition σ
  exact ⟨i, fun q μ ↦ hasEigenvalue_complex_congr_charpoly (hi q) μ⟩

/-! ### Exact eigenvalues for the general `(t, k, l)` family -/

/-- For any Pythagorean triple `(r, s, t)`, all four integers `t ± (r ± s)` are even. -/
theorem two_dvd_t_add_sub_of_pythagoreanTriple {r s t : ℤ} (hpy : PythagoreanTriple r s t) :
    2 ∣ t + (r + s) ∧ 2 ∣ t - (r + s) ∧ 2 ∣ t + (r - s) ∧ 2 ∣ t - (r - s) := by
  rcases pythagoreanTriple_parity_dvd_four hpy with ⟨hpar, ⟨m, hm⟩⟩ | ⟨hpar, ⟨m, hm⟩⟩
  · refine ⟨⟨(t + r) / 2 + 2 * m, by omega⟩, ⟨(t - r) / 2 - 2 * m, by omega⟩,
      ⟨(t + r) / 2 - 2 * m, by omega⟩, ⟨(t - r) / 2 + 2 * m, by omega⟩⟩
  · refine ⟨⟨(t + s) / 2 + 2 * m, by omega⟩, ⟨(t - s) / 2 - 2 * m, by omega⟩,
      ⟨(t + s) / 2 + 2 * m - s, by omega⟩, ⟨(t - s) / 2 - 2 * m + s, by omega⟩⟩

private theorem hasEigenvalue_complex_mat2_of_charpoly_eq {a b c d μ₁ μ₂ : ℤ}
    (h : (mat2 a b c d).charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((mat2 a b c d).map (Int.castRingHom ℂ))) μ ↔
      μ = (μ₁ : ℂ) ∨ μ = (μ₂ : ℂ) := by
  obtain ⟨htr, hdet⟩ := (charpoly_mat2_eq_mul_iff a b c d μ₁ μ₂).mp h
  exact hasEigenvalue_complex_mat2_of_trace_det htr hdet μ

private theorem solQuad_two_mul_entries {t k l : ℤ} (hdiv : 2 ∣ t + k + l) :
    2 * solQuad t k l 0 = t + k + l ∧
    2 * solQuad t k l 1 = t + k - l ∧
    2 * solQuad t k l 2 = t - k + l ∧
    2 * solQuad t k l 3 = t - k - l := by
  obtain ⟨h1, h2, h3⟩ := two_dvd_sol_iff t k l
  have hb : 2 ∣ t + k - l := h1.mp hdiv
  have hc : 2 ∣ t - k + l := h2.mp hdiv
  have hd : 2 ∣ t - k - l := h3.mp hdiv
  simp only [solQuad_zero, solQuad_one, solQuad_two, solQuad_three]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Characteristic polynomial of `permMat (solQuad t k l) (permRep 0)`. -/
theorem charpoly_solQuad_permRep_0 {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l) :
    (permMat (solQuad t k l) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C ((t + r + s) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r + s)) / 2)) := by
  rw [permMat_permRep_0, charpoly_mat2_eq_mul_iff]
  obtain ⟨ha, hb, hc, hd⟩ := solQuad_two_mul_entries hdiv
  obtain ⟨hp, hm, _, _⟩ := two_dvd_t_add_sub_of_pythagoreanTriple hpy
  have heq : r * r + s * s = t * t := hpy.eq
  have htr : solQuad t k l 0 + solQuad t k l 3 = (t + r + s) / 2 + (t - (r + s)) / 2 := by
    omega
  have h4det : 4 * (solQuad t k l 0 * solQuad t k l 3 - solQuad t k l 1 * solQuad t k l 2) =
      4 * (((t + r + s) / 2) * ((t - (r + s)) / 2)) := by
    have h2p : 2 * ((t + r + s) / 2) = t + r + s := by omega
    have h2m : 2 * ((t - (r + s)) / 2) = t - (r + s) := by omega
    calc
      4 * (solQuad t k l 0 * solQuad t k l 3 - solQuad t k l 1 * solQuad t k l 2)
        = (2 * solQuad t k l 0) * (2 * solQuad t k l 3) -
            (2 * solQuad t k l 1) * (2 * solQuad t k l 2) := by ring
      _ = (t + k + l) * (t - k - l) - (t + k - l) * (t - k + l) := by rw [ha, hb, hc, hd]
      _ = -(2 * (2 * k * l)) := by ring
      _ = -(2 * (r * s)) := by rw [hkl]
      _ = (t + r + s) * (t - (r + s)) := by linear_combination heq
      _ = (2 * ((t + r + s) / 2)) * (2 * ((t - (r + s)) / 2)) := by rw [h2p, h2m]
      _ = 4 * (((t + r + s) / 2) * ((t - (r + s)) / 2)) := by ring
  exact ⟨htr, by linarith⟩

/-- Characteristic polynomial of `permMat (solQuad t k l) (permRep 1)`. -/
theorem charpoly_solQuad_permRep_1 {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l) :
    (permMat (solQuad t k l) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C ((t + (r - s)) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r - s)) / 2)) := by
  rw [permMat_permRep_1, charpoly_mat2_eq_mul_iff]
  obtain ⟨ha, hb, hc, hd⟩ := solQuad_two_mul_entries hdiv
  obtain ⟨_, _, hp, hm⟩ := two_dvd_t_add_sub_of_pythagoreanTriple hpy
  have heq : r * r + s * s = t * t := hpy.eq
  have htr : solQuad t k l 1 + solQuad t k l 2 = (t + (r - s)) / 2 + (t - (r - s)) / 2 := by
    omega
  have h4det : 4 * (solQuad t k l 1 * solQuad t k l 2 - solQuad t k l 0 * solQuad t k l 3) =
      4 * (((t + (r - s)) / 2) * ((t - (r - s)) / 2)) := by
    have h2p : 2 * ((t + (r - s)) / 2) = t + (r - s) := by omega
    have h2m : 2 * ((t - (r - s)) / 2) = t - (r - s) := by omega
    calc
      4 * (solQuad t k l 1 * solQuad t k l 2 - solQuad t k l 0 * solQuad t k l 3)
        = (2 * solQuad t k l 1) * (2 * solQuad t k l 2) -
            (2 * solQuad t k l 0) * (2 * solQuad t k l 3) := by ring
      _ = (t + k - l) * (t - k + l) - (t + k + l) * (t - k - l) := by rw [ha, hb, hc, hd]
      _ = 2 * (2 * k * l) := by ring
      _ = 2 * (r * s) := by rw [hkl]
      _ = (t + (r - s)) * (t - (r - s)) := by linear_combination heq
      _ = (2 * ((t + (r - s)) / 2)) * (2 * ((t - (r - s)) / 2)) := by rw [h2p, h2m]
      _ = 4 * (((t + (r - s)) / 2) * ((t - (r - s)) / 2)) := by ring
  exact ⟨htr, by linarith⟩

/-- Characteristic polynomial of `permMat (solQuad t k l) (permRep 2)`. -/
theorem charpoly_solQuad_permRep_2 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) :
    (permMat (solQuad t k l) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C k) := by
  rw [permMat_permRep_2, charpoly_mat2_eq_mul_iff]
  obtain ⟨ha, hb, hc, hd⟩ := solQuad_two_mul_entries hdiv
  constructor
  · linarith
  · have h4 : 4 * (solQuad t k l 0 * solQuad t k l 1 - solQuad t k l 2 * solQuad t k l 3) =
        4 * (t * k) := by
      calc
        4 * (solQuad t k l 0 * solQuad t k l 1 - solQuad t k l 2 * solQuad t k l 3)
          = (2 * solQuad t k l 0) * (2 * solQuad t k l 1) -
              (2 * solQuad t k l 2) * (2 * solQuad t k l 3) := by ring
        _ = (t + k + l) * (t + k - l) - (t - k + l) * (t - k - l) := by rw [ha, hb, hc, hd]
        _ = 4 * (t * k) := by ring
    linarith

/-- Characteristic polynomial of `permMat (solQuad t k l) (permRep 3)`. -/
theorem charpoly_solQuad_permRep_3 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) :
    (permMat (solQuad t k l) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-k)) := by
  rw [permMat_permRep_3, charpoly_mat2_eq_mul_iff]
  obtain ⟨ha, hb, hc, hd⟩ := solQuad_two_mul_entries hdiv
  constructor
  · linarith
  · have h4 : 4 * (solQuad t k l 3 * solQuad t k l 2 - solQuad t k l 0 * solQuad t k l 1) =
        4 * (t * (-k)) := by
      calc
        4 * (solQuad t k l 3 * solQuad t k l 2 - solQuad t k l 0 * solQuad t k l 1)
          = (2 * solQuad t k l 3) * (2 * solQuad t k l 2) -
              (2 * solQuad t k l 0) * (2 * solQuad t k l 1) := by ring
        _ = (t - k - l) * (t - k + l) - (t + k + l) * (t + k - l) := by rw [ha, hb, hc, hd]
        _ = 4 * (t * (-k)) := by ring
    linarith

/-- Characteristic polynomial of `permMat (solQuad t k l) (permRep 4)`. -/
theorem charpoly_solQuad_permRep_4 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) :
    (permMat (solQuad t k l) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C l) := by
  rw [permMat_permRep_4, charpoly_mat2_eq_mul_iff]
  obtain ⟨ha, hb, hc, hd⟩ := solQuad_two_mul_entries hdiv
  constructor
  · linarith
  · have h4 : 4 * (solQuad t k l 0 * solQuad t k l 2 - solQuad t k l 1 * solQuad t k l 3) =
        4 * (t * l) := by
      calc
        4 * (solQuad t k l 0 * solQuad t k l 2 - solQuad t k l 1 * solQuad t k l 3)
          = (2 * solQuad t k l 0) * (2 * solQuad t k l 2) -
              (2 * solQuad t k l 1) * (2 * solQuad t k l 3) := by ring
        _ = (t + k + l) * (t - k + l) - (t + k - l) * (t - k - l) := by rw [ha, hb, hc, hd]
        _ = 4 * (t * l) := by ring
    linarith

/-- Characteristic polynomial of `permMat (solQuad t k l) (permRep 5)`. -/
theorem charpoly_solQuad_permRep_5 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) :
    (permMat (solQuad t k l) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-l)) := by
  rw [permMat_permRep_5, charpoly_mat2_eq_mul_iff]
  obtain ⟨ha, hb, hc, hd⟩ := solQuad_two_mul_entries hdiv
  constructor
  · linarith
  · have h4 : 4 * (solQuad t k l 1 * solQuad t k l 3 - solQuad t k l 0 * solQuad t k l 2) =
        4 * (t * (-l)) := by
      calc
        4 * (solQuad t k l 1 * solQuad t k l 3 - solQuad t k l 0 * solQuad t k l 2)
          = (2 * solQuad t k l 1) * (2 * solQuad t k l 3) -
              (2 * solQuad t k l 0) * (2 * solQuad t k l 2) := by ring
        _ = (t + k - l) * (t - k - l) - (t + k + l) * (t - k + l) := by rw [ha, hb, hc, hd]
        _ = 4 * (t * (-l)) := by ring
    linarith

/-- Complex eigenvalues of `permMat (solQuad t k l) (permRep 0)`: `(t + r + s)/2` and
`(t - (r + s))/2`, independent of `k` and `l`. -/
theorem hasEigenvalue_solQuad_permRep_0 {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ) := by
  rw [permMat_permRep_0]
  have hcp := charpoly_solQuad_permRep_0 hpy hkl hdiv
  rw [permMat_permRep_0] at hcp
  exact hasEigenvalue_complex_mat2_of_charpoly_eq hcp μ

/-- Complex eigenvalues of `permMat (solQuad t k l) (permRep 1)`: `(t + (r - s))/2` and
`(t - (r - s))/2`, independent of `k` and `l`. -/
theorem hasEigenvalue_solQuad_permRep_1 {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ) := by
  rw [permMat_permRep_1]
  have hcp := charpoly_solQuad_permRep_1 hpy hkl hdiv
  rw [permMat_permRep_1] at hcp
  exact hasEigenvalue_complex_mat2_of_charpoly_eq hcp μ

/-- Complex eigenvalues of `permMat (solQuad t k l) (permRep 2)`: `t` and `k`. -/
theorem hasEigenvalue_solQuad_permRep_2 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (k : ℂ) := by
  rw [permMat_permRep_2]
  have hcp := charpoly_solQuad_permRep_2 hdiv
  rw [permMat_permRep_2] at hcp
  exact hasEigenvalue_complex_mat2_of_charpoly_eq hcp μ

/-- Complex eigenvalues of `permMat (solQuad t k l) (permRep 3)`: `t` and `-k`. -/
theorem hasEigenvalue_solQuad_permRep_3 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-k : ℂ) := by
  rw [permMat_permRep_3]
  have hcp := charpoly_solQuad_permRep_3 hdiv
  rw [permMat_permRep_3] at hcp
  simpa using hasEigenvalue_complex_mat2_of_charpoly_eq hcp μ

/-- Complex eigenvalues of `permMat (solQuad t k l) (permRep 4)`: `t` and `l`. -/
theorem hasEigenvalue_solQuad_permRep_4 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (l : ℂ) := by
  rw [permMat_permRep_4]
  have hcp := charpoly_solQuad_permRep_4 hdiv
  rw [permMat_permRep_4] at hcp
  exact hasEigenvalue_complex_mat2_of_charpoly_eq hcp μ

/-- Complex eigenvalues of `permMat (solQuad t k l) (permRep 5)`: `t` and `-l`. -/
theorem hasEigenvalue_solQuad_permRep_5 {t k l : ℤ} (hdiv : 2 ∣ t + k + l) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-l : ℂ) := by
  rw [permMat_permRep_5]
  have hcp := charpoly_solQuad_permRep_5 hdiv
  rw [permMat_permRep_5] at hcp
  simpa using hasEigenvalue_complex_mat2_of_charpoly_eq hcp μ

/-- Independence from `(k, l)` for the first representative `permRep 0`. -/
theorem charpoly_solQuad_permRep_0_indep {r s t k₁ l₁ k₂ l₂ : ℤ}
    (hpy : PythagoreanTriple r s t)
    (hkl₁ : 2 * k₁ * l₁ = r * s) (hdiv₁ : 2 ∣ t + k₁ + l₁)
    (hkl₂ : 2 * k₂ * l₂ = r * s) (hdiv₂ : 2 ∣ t + k₂ + l₂) :
    (permMat (solQuad t k₁ l₁) (permRep 0)).charpoly =
      (permMat (solQuad t k₂ l₂) (permRep 0)).charpoly := by
  rw [charpoly_solQuad_permRep_0 hpy hkl₁ hdiv₁, charpoly_solQuad_permRep_0 hpy hkl₂ hdiv₂]

/-- Independence from `(k, l)` for the second representative `permRep 1`. -/
theorem charpoly_solQuad_permRep_1_indep {r s t k₁ l₁ k₂ l₂ : ℤ}
    (hpy : PythagoreanTriple r s t)
    (hkl₁ : 2 * k₁ * l₁ = r * s) (hdiv₁ : 2 ∣ t + k₁ + l₁)
    (hkl₂ : 2 * k₂ * l₂ = r * s) (hdiv₂ : 2 ∣ t + k₂ + l₂) :
    (permMat (solQuad t k₁ l₁) (permRep 1)).charpoly =
      (permMat (solQuad t k₂ l₂) (permRep 1)).charpoly := by
  rw [charpoly_solQuad_permRep_1 hpy hkl₁ hdiv₁, charpoly_solQuad_permRep_1 hpy hkl₂ hdiv₂]

/-- Exact complex eigenvalue classification across all `24` permutations of `solQuad t k l`. -/
theorem hasEigenvalue_solQuad_all_perms {r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (hkl : 2 * k * l = r * s) (hdiv : 2 ∣ t + k + l)
    (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (k : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-k : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (l : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-l : ℂ)) := by
  obtain ⟨i, hi⟩ := klein4_hasEigenvalue_partition σ
  have heq : ∀ μ : ℂ,
      Module.End.HasEigenvalue
          (Matrix.toLin' ((permMat (solQuad t k l) σ).map (Int.castRingHom ℂ))) μ ↔
        Module.End.HasEigenvalue
          (Matrix.toLin' ((permMat (solQuad t k l) (permRep i)).map (Int.castRingHom ℂ))) μ :=
    hi (solQuad t k l)
  fin_cases i
  · left; intro μ; rw [heq]; exact hasEigenvalue_solQuad_permRep_0 hpy hkl hdiv μ
  · right; left; intro μ; rw [heq]; exact hasEigenvalue_solQuad_permRep_1 hpy hkl hdiv μ
  · right; right; left; intro μ; rw [heq]; exact hasEigenvalue_solQuad_permRep_2 hdiv μ
  · right; right; right; left; intro μ; rw [heq]; exact hasEigenvalue_solQuad_permRep_3 hdiv μ
  · right; right; right; right; left
    intro μ; rw [heq]; exact hasEigenvalue_solQuad_permRep_4 hdiv μ
  · right; right; right; right; right
    intro μ; rw [heq]; exact hasEigenvalue_solQuad_permRep_5 hdiv μ

/-- Exact characteristic polynomial factorizations of the six representatives for any
`(a, b, c, d)` satisfying `IsSolParams a b c d r s t k l`. -/
theorem isSolParams_permRep_charpoly {a b c d r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (h : IsSolParams a b c d r s t k l) :
    ((permMat (quad a b c d) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C ((t + r + s) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r + s)) / 2))) ∧
    ((permMat (quad a b c d) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C ((t + (r - s)) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r - s)) / 2))) ∧
    ((permMat (quad a b c d) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C k)) ∧
    ((permMat (quad a b c d) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-k))) ∧
    ((permMat (quad a b c d) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C l)) ∧
    ((permMat (quad a b c d) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-l))) := by
  obtain ⟨hq, hdiv, _, _, _⟩ := quad_eq_solQuad_of_isSolParams h
  rw [isSolParams_iff] at h
  have hkl : 2 * k * l = r * s := h.2.2.2.2
  rw [hq]
  exact ⟨charpoly_solQuad_permRep_0 hpy hkl hdiv, charpoly_solQuad_permRep_1 hpy hkl hdiv,
    charpoly_solQuad_permRep_2 hdiv, charpoly_solQuad_permRep_3 hdiv,
    charpoly_solQuad_permRep_4 hdiv, charpoly_solQuad_permRep_5 hdiv⟩

/-- Exact complex eigenvalues of the six representatives for any `(a, b, c, d)` satisfying
`IsSolParams a b c d r s t k l`. -/
theorem isSolParams_permRep_hasEigenvalue {a b c d r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (h : IsSolParams a b c d r s t k l) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (k : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-k : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (l : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-l : ℂ)) := by
  obtain ⟨hq, hdiv, _, _, _⟩ := quad_eq_solQuad_of_isSolParams h
  rw [isSolParams_iff] at h
  have hkl : 2 * k * l = r * s := h.2.2.2.2
  rw [hq]
  exact ⟨hasEigenvalue_solQuad_permRep_0 hpy hkl hdiv,
    hasEigenvalue_solQuad_permRep_1 hpy hkl hdiv,
    hasEigenvalue_solQuad_permRep_2 hdiv, hasEigenvalue_solQuad_permRep_3 hdiv,
    hasEigenvalue_solQuad_permRep_4 hdiv, hasEigenvalue_solQuad_permRep_5 hdiv⟩

/-- Exact complex eigenvalue classification across all `24` permutations for `IsSolParams`. -/
theorem hasEigenvalue_isSolParams_all_perms {a b c d r s t k l : ℤ}
    (hpy : PythagoreanTriple r s t) (h : IsSolParams a b c d r s t k l)
    (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (k : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-k : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (l : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad a b c d) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-l : ℂ)) := by
  obtain ⟨hq, hdiv, _, _, _⟩ := quad_eq_solQuad_of_isSolParams h
  rw [isSolParams_iff] at h
  rw [hq]
  exact hasEigenvalue_solQuad_all_perms hpy h.2.2.2.2 hdiv σ

/-! ### Scalar scaling bridge -/

/-- Integer scalar multiplication commutes with `permMat`. -/
theorem permMat_smul (c : ℤ) (q : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    permMat (c • q) σ = c • permMat q σ := by
  rw [permMat_def, permMat_def, mat2_smul]
  rfl

/-- Complex eigenvalue scaling bridge for integer scalar multiples of `mat2 a b c₀ d`. -/
theorem hasEigenvalue_complex_mat2_smul (c a b c₀ d : ℤ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((c • mat2 a b c₀ d).map (Int.castRingHom ℂ))) μ ↔
      ∃ μ₀ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((mat2 a b c₀ d).map (Int.castRingHom ℂ))) μ₀ ∧
        μ = (c : ℂ) * μ₀ := by
  rw [mat2_smul]
  simp only [smul_eq_mul, hasEigenvalue_complex_mat2_iff]
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, Int.cast_zero, sub_zero, add_zero, sq_eq_zero_iff]
    constructor
    · rintro rfl
      obtain ⟨μ₀, hμ₀⟩ := exists_complex_eigenvalue_mat2 a b c₀ d
      rw [hasEigenvalue_complex_mat2_iff] at hμ₀
      exact ⟨μ₀, hμ₀, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  · have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
    constructor
    · intro hμ
      refine ⟨μ / (c : ℂ), ?_, (mul_div_cancel₀ μ hc').symm⟩
      have hsq : (c : ℂ) ^ 2 *
          ((μ / (c : ℂ)) ^ 2 - ((a + d : ℤ) : ℂ) * (μ / (c : ℂ)) +
            ((a * d - b * c₀ : ℤ) : ℂ)) = 0 := by
        have hμ' : μ ^ 2 - (c : ℂ) * ((a + d : ℤ) : ℂ) * μ +
            (c : ℂ) ^ 2 * ((a * d - b * c₀ : ℤ) : ℂ) = 0 := by
          push_cast at hμ ⊢
          linear_combination hμ
        calc
          (c : ℂ) ^ 2 * ((μ / (c : ℂ)) ^ 2 - ((a + d : ℤ) : ℂ) * (μ / (c : ℂ)) +
              ((a * d - b * c₀ : ℤ) : ℂ))
            = (c : ℂ) ^ 2 * (μ ^ 2 / (c : ℂ) ^ 2) -
                (c : ℂ) * ((a + d : ℤ) : ℂ) * ((c : ℂ) * (μ / (c : ℂ))) +
                (c : ℂ) ^ 2 * ((a * d - b * c₀ : ℤ) : ℂ) := by ring
          _ = μ ^ 2 - (c : ℂ) * ((a + d : ℤ) : ℂ) * μ +
                (c : ℂ) ^ 2 * ((a * d - b * c₀ : ℤ) : ℂ) := by
              rw [mul_div_cancel₀ _ (pow_ne_zero 2 hc'), mul_div_cancel₀ _ hc']
          _ = 0 := hμ'
      exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hc')
    · rintro ⟨μ₀, hμ₀, rfl⟩
      push_cast at hμ₀ ⊢
      linear_combination (c : ℂ) ^ 2 * hμ₀

/-- Complex eigenvalue scaling bridge for `permMat (c • q) σ`. -/
theorem hasEigenvalue_complex_permMat_smul (c : ℤ) (q : Fin 4 → ℤ)
    (σ : Equiv.Perm (Fin 4)) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (c • q) σ).map (Int.castRingHom ℂ))) μ ↔
      ∃ μ₀ : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' ((permMat q σ).map (Int.castRingHom ℂ))) μ₀ ∧
        μ = (c : ℂ) * μ₀ := by
  rw [permMat_smul, permMat_def, hasEigenvalue_complex_mat2_smul]

/-! ### Canonical solution eigenvalues and concrete examples -/

/-- Exact characteristic polynomial factorizations of the six representatives for
`canQuad r s t`. -/
theorem charpoly_canQuad_permRep {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (hpar : r % 2 = t % 2) (hdvd : 4 ∣ s) :
    ((permMat (canQuad r s t) (permRep 0)).charpoly =
      (Polynomial.X - Polynomial.C ((t + r + s) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r + s)) / 2))) ∧
    ((permMat (canQuad r s t) (permRep 1)).charpoly =
      (Polynomial.X - Polynomial.C ((t + (r - s)) / 2)) *
        (Polynomial.X - Polynomial.C ((t - (r - s)) / 2))) ∧
    ((permMat (canQuad r s t) (permRep 2)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C r)) ∧
    ((permMat (canQuad r s t) (permRep 3)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-r))) ∧
    ((permMat (canQuad r s t) (permRep 4)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (s / 2))) ∧
    ((permMat (canQuad r s t) (permRep 5)).charpoly =
      (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (-(s / 2)))) := by
  obtain ⟨hdiv, hkl⟩ := canQuad_params_of_parity_dvd_four hpar hdvd
  rw [canQuad_def]
  exact ⟨charpoly_solQuad_permRep_0 hpy hkl hdiv, charpoly_solQuad_permRep_1 hpy hkl hdiv,
    charpoly_solQuad_permRep_2 hdiv, charpoly_solQuad_permRep_3 hdiv,
    charpoly_solQuad_permRep_4 hdiv, charpoly_solQuad_permRep_5 hdiv⟩

/-- Exact complex eigenvalues of the six representatives for `canQuad r s t`. -/
theorem hasEigenvalue_canQuad_permRep {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (hpar : r % 2 = t % 2) (hdvd : 4 ∣ s) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (r : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-r : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = ((s / 2 : ℤ) : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-(s / 2 : ℤ) : ℂ)) := by
  obtain ⟨hdiv, hkl⟩ := canQuad_params_of_parity_dvd_four hpar hdvd
  rw [canQuad_def]
  exact ⟨hasEigenvalue_solQuad_permRep_0 hpy hkl hdiv,
    hasEigenvalue_solQuad_permRep_1 hpy hkl hdiv,
    hasEigenvalue_solQuad_permRep_2 hdiv, hasEigenvalue_solQuad_permRep_3 hdiv,
    hasEigenvalue_solQuad_permRep_4 hdiv, hasEigenvalue_solQuad_permRep_5 hdiv⟩

/-- Exact complex eigenvalue classification across all `24` permutations of `canQuad r s t`. -/
theorem hasEigenvalue_canQuad_all_perms {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (hpar : r % 2 = t % 2) (hdvd : 4 ∣ s)
    (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + r + s) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r + s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (((t + (r - s)) / 2 : ℤ) : ℂ) ∨ μ = (((t - (r - s)) / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (r : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-r : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = ((s / 2 : ℤ) : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (canQuad r s t) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (t : ℂ) ∨ μ = (-(s / 2 : ℤ) : ℂ)) := by
  obtain ⟨hdiv, hkl⟩ := canQuad_params_of_parity_dvd_four hpar hdvd
  rw [canQuad_def]
  exact hasEigenvalue_solQuad_all_perms hpy hkl hdiv σ

/-- Exact complex eigenvalues of the six representatives for `(5, 3, 2, 0)` (from `(3, 4, 5)`). -/
theorem hasEigenvalue_5_3_2_0_permRep :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = (6 : ℂ) ∨ μ = (-1 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = (2 : ℂ) ∨ μ = (3 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (3 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (-3 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (2 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (-2 : ℂ)) := by
  have h := hasEigenvalue_canQuad_permRep pythagoreanTriple_3_4_5 (by norm_num) ⟨1, by norm_num⟩
  rw [canQuad_3_4_5] at h
  have e0a : (((5 + 3 + 4 : ℤ) / 2 : ℤ) : ℂ) = 6 := by norm_num
  have e0b : (((5 - (3 + 4) : ℤ) / 2 : ℤ) : ℂ) = -1 := by norm_num
  have e1a : (((5 + (3 - 4) : ℤ) / 2 : ℤ) : ℂ) = 2 := by norm_num
  have e1b : (((5 - (3 - 4) : ℤ) / 2 : ℤ) : ℂ) = 3 := by norm_num
  have e4b : ((4 / 2 : ℤ) : ℂ) = 2 := by norm_num
  simp only [e0a, e0b, e1a, e1b, e4b, Int.cast_ofNat] at h
  exact h

/-- Every permutation of `(5, 3, 2, 0)` has complex eigenvalue pair among `{6, -1}`, `{2, 3}`,
`{5, 3}`, `{5, -3}`, `{5, 2}`, and `{5, -2}`. -/
theorem hasEigenvalue_5_3_2_0_all_perms (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (6 : ℂ) ∨ μ = (-1 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (2 : ℂ) ∨ μ = (3 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (3 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (-3 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (2 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 5 3 2 0) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (5 : ℂ) ∨ μ = (-2 : ℂ)) := by
  have h := hasEigenvalue_canQuad_all_perms pythagoreanTriple_3_4_5 (by norm_num) ⟨1, by norm_num⟩ σ
  rw [canQuad_3_4_5] at h
  have e0a : (((5 + 3 + 4 : ℤ) / 2 : ℤ) : ℂ) = 6 := by norm_num
  have e0b : (((5 - (3 + 4) : ℤ) / 2 : ℤ) : ℂ) = -1 := by norm_num
  have e1a : (((5 + (3 - 4) : ℤ) / 2 : ℤ) : ℂ) = 2 := by norm_num
  have e1b : (((5 - (3 - 4) : ℤ) / 2 : ℤ) : ℂ) = 3 := by norm_num
  have e4b : ((4 / 2 : ℤ) : ℂ) = 2 := by norm_num
  simp only [e0a, e0b, e1a, e1b, e4b, Int.cast_ofNat] at h
  exact h

/-- Exact complex eigenvalues of the six representatives for `(12, 6, 7, 1)`
(from `(5, 12, 13)`). -/
theorem hasEigenvalue_12_6_7_1_permRep :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) (permRep 0)).map (Int.castRingHom ℂ))) μ ↔
      μ = (15 : ℂ) ∨ μ = (-2 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) (permRep 1)).map (Int.castRingHom ℂ))) μ ↔
      μ = (3 : ℂ) ∨ μ = (10 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) (permRep 2)).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (5 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) (permRep 3)).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (-5 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) (permRep 4)).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (6 : ℂ)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) (permRep 5)).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (-6 : ℂ)) := by
  have h := hasEigenvalue_canQuad_permRep pythagoreanTriple_5_12_13 (by norm_num) ⟨3, by norm_num⟩
  rw [canQuad_5_12_13] at h
  have e0a : (((13 + 5 + 12 : ℤ) / 2 : ℤ) : ℂ) = 15 := by norm_num
  have e0b : (((13 - (5 + 12) : ℤ) / 2 : ℤ) : ℂ) = -2 := by norm_num
  have e1a : (((13 + (5 - 12) : ℤ) / 2 : ℤ) : ℂ) = 3 := by norm_num
  have e1b : (((13 - (5 - 12) : ℤ) / 2 : ℤ) : ℂ) = 10 := by norm_num
  have e4b : ((12 / 2 : ℤ) : ℂ) = 6 := by norm_num
  simp only [e0a, e0b, e1a, e1b, e4b, Int.cast_ofNat] at h
  exact h

/-- Every permutation of `(12, 6, 7, 1)` has complex eigenvalue pair among `{15, -2}`, `{3, 10}`,
`{13, 5}`, `{13, -5}`, `{13, 6}`, and `{13, -6}`. -/
theorem hasEigenvalue_12_6_7_1_all_perms (σ : Equiv.Perm (Fin 4)) :
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (15 : ℂ) ∨ μ = (-2 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (3 : ℂ) ∨ μ = (10 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (5 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (-5 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (6 : ℂ)) ∨
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((permMat (quad 12 6 7 1) σ).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (-6 : ℂ)) := by
  have h :=
    hasEigenvalue_canQuad_all_perms pythagoreanTriple_5_12_13 (by norm_num) ⟨3, by norm_num⟩ σ
  rw [canQuad_5_12_13] at h
  have e0a : (((13 + 5 + 12 : ℤ) / 2 : ℤ) : ℂ) = 15 := by norm_num
  have e0b : (((13 - (5 + 12) : ℤ) / 2 : ℤ) : ℂ) = -2 := by norm_num
  have e1a : (((13 + (5 - 12) : ℤ) / 2 : ℤ) : ℂ) = 3 := by norm_num
  have e1b : (((13 - (5 - 12) : ℤ) / 2 : ℤ) : ℂ) = 10 := by norm_num
  have e4b : ((12 / 2 : ℤ) : ℂ) = 6 := by norm_num
  simp only [e0a, e0b, e1a, e1b, e4b, Int.cast_ofNat] at h
  exact h

/-- The matrix `mat2 6 1 7 12` highlighted in the introduction has exact complex eigenvalues
`13` and `5`. -/
theorem hasEigenvalue_mat2_6_1_7_12 (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((mat2 6 1 7 12).map (Int.castRingHom ℂ))) μ ↔
      μ = (13 : ℂ) ∨ μ = (5 : ℂ) := by
  have hm : permMat (quad 12 6 7 1) (permRep 2 * Equiv.swap 0 3) = mat2 6 1 7 12 := by
    rw [permMat_def]
    have h0 : (permRep 2 * Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 0 = 1 := by
      rw [permRep_def]; decide
    have h1 : (permRep 2 * Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 1 = 3 := by
      rw [permRep_def]; decide
    have h2 : (permRep 2 * Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 2 = 2 := by
      rw [permRep_def]; decide
    have h3 : (permRep 2 * Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 3 = 0 := by
      rw [permRep_def]; decide
    rw [h0, h1, h2, h3, quad_one, quad_three, quad_two, quad_zero]
  have hcp := permMat_mul_klein4_charpoly (quad 12 6 7 1) (permRep 2) (Equiv.swap 0 3)
    (Or.inr (Or.inl rfl))
  rw [hm] at hcp
  rw [hasEigenvalue_complex_congr_charpoly hcp μ]
  exact hasEigenvalue_12_6_7_1_permRep.2.2.1 μ

end Papers.arxiv_2601_01083
