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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Further Properties, Solution Families, and Conclusion Results

This module formalizes Section "Further properties and examples" and Section "Conclusion" of
Michael J. W. Hall, *Matrices with integer eigenvalues for all permutations of coefficients
(thanks to Pythagoras!)* (`arXiv:2601.01083v2`, Parabola 61(3), 2025), under standard Lean axioms.

## Main declarations

- `euclidTriple_pythagoreanTriple`, `euclidTriple_classification`, `canQuad_euclid_eq`,
  `altCanQuad`, `altCanQuad_eq_canQuad`, `canQuad_euclid_to_altCanQuad`, and
  `altCanQuad_pos_iff`: Euclid parametrization `\eqref{rep}`, alternative canonical form
  `\eqref{altcan}`, concrete examples `\eqref{ex}`, and the strict positivity condition
  $4|m| > |n| > |m|$.
- `oddHypNoncanQuad`, `oddHypNoncanQuad_params`,
  `oddHypNoncanQuad_all_perms_hasIntegerEigenvalues`: noncanonical odd-hypotenuse family
  `\eqref{altsol}` and examples `\eqref{ex2}`.
- `ratScaledQuad`, `ratScaledQuad_eq_solQuad`, `ratScaledQuad_cast_rat`,
  `ratScaledQuad_all_perms_hasIntegerEigenvalues`, `nonproportionalSeq`, and
  `nonproportionalSeq_not_proportional`: rational `(k, l)` family `\eqref{count}`, concrete
  examples `\eqref{ex3}`, and a countably infinite sequence of pairwise nonproportional solutions
  from every Pythagorean triple with nonzero hypotenuse.
- `satisfiesSixDiscriminants_zero_zero_iff`, `all_perms_hasIntegerEigenvalues_4_1_0_0`,
  `not_satisfiesSumAnsatz_perm_4_1_0_0`, `constMat3`, `constMat3_charpoly`,
  `constMat3_hasIntegerEigenvalues`, and `constMat3_perm_hasIntegerEigenvalues`: the alternative
  ansatz $c = d = 0$ disproving necessity of the sum ansatz, and the constant $3 \times 3$
  matrix family.

## Source correspondence

- Euclid representation `\eqref{rep}` and canonical simplification:
  `euclidTriple_pythagoreanTriple`, `euclidTriple_classification`, `euclidTriple_parity_dvd_four`,
  `canQuad_euclid_eq`.
- Alternative canonical form `\eqref{altcan}`, examples `\eqref{ex}`, and positivity condition:
  `altCanQuad`, `altCanQuad_eq_canQuad`, `smul_altCanQuad_eq_canQuad`,
  `altCanQuad_all_perms_hasIntegerEigenvalues`, `canQuad_euclid_to_altCanQuad`,
  `altCanQuad_1_1`, `altCanQuad_1_3`, `altCanQuad_1_3_perm`, `altCanQuad_pos_iff`.
- Noncanonical odd-hypotenuse family `\eqref{altsol}` and examples `\eqref{ex2}`:
  `oddHypNoncanQuad`, `oddHypNoncanQuad_params`,
  `oddHypNoncanQuad_all_perms_hasIntegerEigenvalues`, `oddHypNoncanQuad_3_4_5`,
  `oddHypNoncanQuad_5_12_13`.
- Rational `(k, l)` family `\eqref{count}`, examples `\eqref{ex3}`, and countable infinity:
  `two_dvd_mul_of_pythagoreanTriple`, `ratScaledQuad`, `ratScaledQuad_eq_solQuad`,
  `ratScaledQuad_cast_rat`, `ratScaledQuad_all_perms_hasIntegerEigenvalues`,
  `nonproportionalSeq`, `nonproportionalSeq_not_proportional`.
- Conclusion remarks (alternative ansatz $c = d = 0$ and constant $3 \times 3$ matrices):
  `satisfiesSixDiscriminants_zero_zero_iff`, `all_perms_hasIntegerEigenvalues_4_1_0_0`,
  `not_satisfiesSumAnsatz_perm_4_1_0_0`, `constMat3`, `constMat3_charpoly`,
  `constMat3_hasEigenvalue_iff`, `constMat3_hasIntegerEigenvalues`,
  `constMat3_perm_hasIntegerEigenvalues`.

## Formalization Notes

None formalized directly in this module; note that the prose leading into `\eqref{count}` states
`pq` as the multiplying factor whereas `\eqref{count}` itself scales `\eqref{sol}` by `2 * p * q`
(proved in `ratScaledQuad_cast_rat` and illustrated in `ratScaledQuad_3_4_5_4_1`,
`ratScaledQuad_3_4_5_9_2`).
-/

public section

namespace Papers.arxiv_2601_01083

open Polynomial

private theorem fin4_fun_eq {q₁ q₂ : Fin 4 → ℤ}
    (h0 : q₁ 0 = q₂ 0) (h1 : q₁ 1 = q₂ 1) (h2 : q₁ 2 = q₂ 2) (h3 : q₁ 3 = q₂ 3) :
    q₁ = q₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem all_perms_hasIntegerEigenvalues_smul (q : Fin 4 → ℤ) (s : ℤ)
    (hq : ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat q σ)) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (s • q) σ) := by
  intro σ
  have hm : permMat (s • q) σ = s • permMat q σ := by
    rw [permMat_def, permMat_def, mat2_smul]
    rfl
  rw [hm, permMat_def]
  exact hasIntegerEigenvalues_mat2_smul _ _ _ _ s (by simpa [permMat_def] using hq σ)

/-! ### Euclid parametrization and alternative canonical form -/

/-- Every Euclid triple `((f^2 - g^2) * h, 2 * f * g * h, (f^2 + g^2) * h)` is a Pythagorean
triple. -/
theorem euclidTriple_pythagoreanTriple (f g h : ℤ) :
    PythagoreanTriple ((f ^ 2 - g ^ 2) * h) (2 * f * g * h) ((f ^ 2 + g ^ 2) * h) := by
  rw [PythagoreanTriple]
  ring

/-- Euclid classification of Pythagorean triples: every `PythagoreanTriple r s t` has the
form `((f^2 - g^2) * h, 2 * f * g * h, (f^2 + g^2) * h)` (up to swapping `r` and `s`) with
`Int.gcd f g = 1` and `(f + g) % 2 = 1`. -/
theorem euclidTriple_classification {r s t : ℤ} (hpy : PythagoreanTriple r s t) :
    ∃ f g h : ℤ,
      Int.gcd f g = 1 ∧
      (f + g) % 2 = 1 ∧
      t = (f ^ 2 + g ^ 2) * h ∧
      ((r = (f ^ 2 - g ^ 2) * h ∧ s = 2 * f * g * h) ∨
        (r = 2 * f * g * h ∧ s = (f ^ 2 - g ^ 2) * h)) := by
  by_cases h0 : Int.gcd r s = 0
  · obtain ⟨hr0, hs0⟩ := Int.gcd_eq_zero_iff.mp h0
    have ht0 : t = 0 := by
      have hsq : t * t = 0 := by
        rw [← hpy.eq, hr0, hs0]
        norm_num
      exact mul_self_eq_zero.mp hsq
    refine ⟨1, 0, 0, by decide, by decide, by simp [ht0], Or.inl ⟨by simp [hr0], by simp [hs0]⟩⟩
  · let d : ℕ := Int.gcd r s
    have hd_pos : 0 < d := Nat.pos_of_ne_zero h0
    have hnorm : PythagoreanTriple (r / (d : ℤ)) (s / (d : ℤ)) (t / (d : ℤ)) := hpy.normalize
    have hcop : Int.gcd (r / (d : ℤ)) (s / (d : ℤ)) = 1 := Int.gcd_div_gcd_div_gcd hd_pos
    obtain ⟨m, n, hlegs, ht_cases, hmn_cop, hmn_par⟩ :=
      PythagoreanTriple.coprime_classification.mp ⟨hnorm, hcop⟩
    have hr_mul : (d : ℤ) * (r / (d : ℤ)) = r := Int.mul_ediv_cancel' (Int.gcd_dvd_left r s)
    have hs_mul : (d : ℤ) * (s / (d : ℤ)) = s := Int.mul_ediv_cancel' (Int.gcd_dvd_right r s)
    have ht_mul : (d : ℤ) * (t / (d : ℤ)) = t := Int.mul_ediv_cancel' hpy.gcd_dvd
    have hpar_mn : (m + n) % 2 = 1 := by omega
    rcases ht_cases with htp | htn
    · refine ⟨m, n, (d : ℤ), hmn_cop, hpar_mn, ?_, ?_⟩
      · rw [← ht_mul, htp]
        ring
      · rcases hlegs with ⟨hr_eq, hs_eq⟩ | ⟨hr_eq, hs_eq⟩
        · left
          refine ⟨?_, ?_⟩
          · rw [← hr_mul, hr_eq]
            ring
          · rw [← hs_mul, hs_eq]
            ring
        · right
          refine ⟨?_, ?_⟩
          · rw [← hr_mul, hr_eq]
            ring
          · rw [← hs_mul, hs_eq]
            ring
    · have hgcd_neg : Int.gcd n (-m) = 1 := by
        rw [Int.gcd_def, Int.natAbs_neg, Nat.gcd_comm]
        simpa [Int.gcd_def] using hmn_cop
      have hpar_nm : (n + -m) % 2 = 1 := by omega
      refine ⟨n, -m, -(d : ℤ), hgcd_neg, hpar_nm, ?_, ?_⟩
      · rw [← ht_mul, htn]
        ring
      · rcases hlegs with ⟨hr_eq, hs_eq⟩ | ⟨hr_eq, hs_eq⟩
        · left
          refine ⟨?_, ?_⟩
          · rw [← hr_mul, hr_eq]
            ring
          · rw [← hs_mul, hs_eq]
            ring
        · right
          refine ⟨?_, ?_⟩
          · rw [← hr_mul, hr_eq]
            ring
          · rw [← hs_mul, hs_eq]
            ring

/-- Opposite parity of `f` and `g` implies `2 ∣ f * g`, parity agreement of `(f^2 - g^2) * h` and
`(f^2 + g^2) * h`, and `4 ∣ 2 * f * g * h`. -/
theorem euclidTriple_parity_dvd_four {f g : ℤ} (hpar : (f + g) % 2 = 1) (h : ℤ) :
    2 ∣ f * g ∧ ((f ^ 2 - g ^ 2) * h) % 2 = ((f ^ 2 + g ^ 2) * h) % 2 ∧ 4 ∣ 2 * f * g * h := by
  have hdvd_fg : 2 ∣ f * g := by
    rcases Int.emod_two_eq_zero_or_one f with hf | hf
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hf) g
    · have hg : g % 2 = 0 := by omega
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hg) f
  have hdvd4 : 4 ∣ 2 * f * g * h := by
    rcases hdvd_fg with ⟨q, hq⟩
    refine ⟨q * h, ?_⟩
    calc
      2 * f * g * h = 2 * (f * g) * h := by ring
      _ = 2 * (2 * q) * h := by rw [hq]
      _ = 4 * (q * h) := by ring
  have hparity : ((f ^ 2 - g ^ 2) * h) % 2 = ((f ^ 2 + g ^ 2) * h) % 2 := by
    have hdiff : (f ^ 2 + g ^ 2) * h - (f ^ 2 - g ^ 2) * h = 2 * (g ^ 2 * h) := by ring
    omega
  exact ⟨hdvd_fg, hparity, hdvd4⟩

/-- Under opposite parities `(f + g) % 2 = 1`, the canonical quadruple of a Euclid triple reduces
to `h • quad (f^2 + f * g / 2) (f^2 - f * g / 2) (g^2 + f * g / 2) (g^2 - f * g / 2)`. -/
theorem canQuad_euclid_eq {f g : ℤ} (hpar : (f + g) % 2 = 1) (h : ℤ) :
    canQuad ((f ^ 2 - g ^ 2) * h) (2 * f * g * h) ((f ^ 2 + g ^ 2) * h) =
      h • quad (f ^ 2 + f * g / 2) (f ^ 2 - f * g / 2)
        (g ^ 2 + f * g / 2) (g ^ 2 - f * g / 2) := by
  obtain ⟨hdvd_fg, _, _⟩ := euclidTriple_parity_dvd_four hpar h
  rcases hdvd_fg with ⟨q, hq⟩
  have hq_div : f * g / 2 = q := by
    rw [hq]
    exact Int.mul_ediv_cancel_left q (by norm_num)
  have hs_div : 2 * f * g * h / 2 = 2 * q * h := by
    rw [show 2 * f * g * h = 2 * (f * g * h) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num), hq]
  rw [smul_quad]
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;>
    simp only [canQuad_zero, canQuad_one, canQuad_two, canQuad_three,
      quad_zero, quad_one, quad_two, quad_three, hs_div, hq_div]
  · rw [show (f ^ 2 + g ^ 2) * h + (f ^ 2 - g ^ 2) * h + 2 * q * h =
      2 * (h * (f ^ 2 + q)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  · rw [show (f ^ 2 + g ^ 2) * h + (f ^ 2 - g ^ 2) * h - 2 * q * h =
      2 * (h * (f ^ 2 - q)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  · rw [show (f ^ 2 + g ^ 2) * h - (f ^ 2 - g ^ 2) * h + 2 * q * h =
      2 * (h * (g ^ 2 + q)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  · rw [show (f ^ 2 + g ^ 2) * h - (f ^ 2 - g ^ 2) * h - 2 * q * h =
      2 * (h * (g ^ 2 - q)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)

/-- Alternative canonical quadruple: `(4*m^2 + m*n, 4*m^2 - m*n, n^2 + m*n, n^2 - m*n)`. -/
def altCanQuad (m n : ℤ) : Fin 4 → ℤ :=
  quad (4 * m ^ 2 + m * n) (4 * m ^ 2 - m * n) (n ^ 2 + m * n) (n ^ 2 - m * n)

/-- Definitional unfolding of `altCanQuad`. -/
theorem altCanQuad_def (m n : ℤ) :
    altCanQuad m n =
      quad (4 * m ^ 2 + m * n) (4 * m ^ 2 - m * n) (n ^ 2 + m * n) (n ^ 2 - m * n) := by
  unfold altCanQuad
  rfl

@[simp]
theorem altCanQuad_zero (m n : ℤ) : altCanQuad m n 0 = 4 * m ^ 2 + m * n := by
  simp [altCanQuad_def]

@[simp]
theorem altCanQuad_one (m n : ℤ) : altCanQuad m n 1 = 4 * m ^ 2 - m * n := by
  simp [altCanQuad_def]

@[simp]
theorem altCanQuad_two (m n : ℤ) : altCanQuad m n 2 = n ^ 2 + m * n := by
  simp [altCanQuad_def]

@[simp]
theorem altCanQuad_three (m n : ℤ) : altCanQuad m n 3 = n ^ 2 - m * n := by
  simp [altCanQuad_def]

/-- `altCanQuad m n` equals `canQuad (4*m^2 - n^2) (4*m*n) (4*m^2 + n^2)` for all `m, n : ℤ`. -/
theorem altCanQuad_eq_canQuad (m n : ℤ) :
    altCanQuad m n = canQuad (4 * m ^ 2 - n ^ 2) (4 * m * n) (4 * m ^ 2 + n ^ 2) := by
  have hs2 : 4 * m * n / 2 = 2 * m * n := by
    rw [show 4 * m * n = 2 * (2 * m * n) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;>
    simp only [altCanQuad_zero, altCanQuad_one, altCanQuad_two, altCanQuad_three,
      canQuad_zero, canQuad_one, canQuad_two, canQuad_three, hs2]
  · rw [show 4 * m ^ 2 + n ^ 2 + (4 * m ^ 2 - n ^ 2) + 2 * m * n =
      2 * (4 * m ^ 2 + m * n) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show 4 * m ^ 2 + n ^ 2 + (4 * m ^ 2 - n ^ 2) - 2 * m * n =
      2 * (4 * m ^ 2 - m * n) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show 4 * m ^ 2 + n ^ 2 - (4 * m ^ 2 - n ^ 2) + 2 * m * n =
      2 * (n ^ 2 + m * n) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show 4 * m ^ 2 + n ^ 2 - (4 * m ^ 2 - n ^ 2) - 2 * m * n =
      2 * (n ^ 2 - m * n) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm

/-- Scaled alternative canonical quadruples satisfy
`h • altCanQuad m n = canQuad ((4*m^2 - n^2) * h) (4*m*n*h) ((4*m^2 + n^2) * h)`. -/
theorem smul_altCanQuad_eq_canQuad (m n h : ℤ) :
    h • altCanQuad m n =
      canQuad ((4 * m ^ 2 - n ^ 2) * h) (4 * m * n * h) ((4 * m ^ 2 + n ^ 2) * h) := by
  have hs2 : 4 * m * n * h / 2 = 2 * m * n * h := by
    rw [show 4 * m * n * h = 2 * (2 * m * n * h) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [altCanQuad_def, smul_quad]
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;>
    simp only [quad_zero, quad_one, quad_two, quad_three,
      canQuad_zero, canQuad_one, canQuad_two, canQuad_three, hs2]
  · rw [show (4 * m ^ 2 + n ^ 2) * h + (4 * m ^ 2 - n ^ 2) * h + 2 * m * n * h =
      2 * (h * (4 * m ^ 2 + m * n)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show (4 * m ^ 2 + n ^ 2) * h + (4 * m ^ 2 - n ^ 2) * h - 2 * m * n * h =
      2 * (h * (4 * m ^ 2 - m * n)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show (4 * m ^ 2 + n ^ 2) * h - (4 * m ^ 2 - n ^ 2) * h + 2 * m * n * h =
      2 * (h * (n ^ 2 + m * n)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · rw [show (4 * m ^ 2 + n ^ 2) * h - (4 * m ^ 2 - n ^ 2) * h - 2 * m * n * h =
      2 * (h * (n ^ 2 - m * n)) by ring]
    exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm

/-- For all `m, n : ℤ`, `altCanQuad m n` satisfies `SatisfiesSixDiscriminants`. -/
theorem altCanQuad_satisfiesSixDiscriminants (m n : ℤ) :
    SatisfiesSixDiscriminants (altCanQuad m n 0) (altCanQuad m n 1)
      (altCanQuad m n 2) (altCanQuad m n 3) := by
  have hpy : PythagoreanTriple (4 * m ^ 2 - n ^ 2) (4 * m * n) (4 * m ^ 2 + n ^ 2) := by
    rw [PythagoreanTriple]
    ring
  have hpar : (4 * m ^ 2 - n ^ 2) % 2 = (4 * m ^ 2 + n ^ 2) % 2 := by
    have hdiff : (4 * m ^ 2 + n ^ 2) - (4 * m ^ 2 - n ^ 2) = 2 * n ^ 2 := by ring
    omega
  have hdvd : 4 ∣ 4 * m * n := ⟨m * n, by ring⟩
  simpa only [altCanQuad_eq_canQuad] using canQuad_satisfiesSixDiscriminants hpy hpar hdvd

/-- For all `m, n, h : ℤ`, every permutation of `h • altCanQuad m n` has integer eigenvalues. -/
theorem altCanQuad_all_perms_hasIntegerEigenvalues (m n h : ℤ) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (h • altCanQuad m n) σ) := by
  have h1 : ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (altCanQuad m n) σ) := by
    have hsix := altCanQuad_satisfiesSixDiscriminants m n
    simp only [altCanQuad_zero, altCanQuad_one, altCanQuad_two, altCanQuad_three] at hsix
    intro σ
    rw [altCanQuad_def]
    exact (all_perms_hasIntegerEigenvalues_iff _ _ _ _).mpr hsix σ
  exact all_perms_hasIntegerEigenvalues_smul (altCanQuad m n) h h1

private theorem gcd_eq_one_of_dvd_left {a b c : ℤ} (hcop : Int.gcd a b = 1) (hdvd : c ∣ a) :
    Int.gcd c b = 1 := by
  have h1 : Int.gcd c b ∣ Int.gcd a b := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right c.natAbs b.natAbs)
    exact Int.natCast_dvd.mp (dvd_trans (Int.gcd_dvd_left c b) hdvd)
  rw [hcop] at h1
  exact Nat.dvd_one.mp h1

/-- Reduction of Euclid-parametrized canonical quadruples to the alternative canonical form
`altCanQuad`: taking `(m, n) = (f / 2, g)` when `2 ∣ f` and `(g / 2, f)` otherwise yields
`Int.gcd m n = 1`, `n % 2 = 1`, and equality to `h • altCanQuad m n` up to swapping `(0, 2)` and
`(1, 3)`. -/
theorem canQuad_euclid_to_altCanQuad {f g : ℤ} (hcop : Int.gcd f g = 1)
    (hpar : (f + g) % 2 = 1) (h : ℤ) :
    ∃ m n : ℤ,
      m = (if 2 ∣ f then f / 2 else g / 2) ∧
      n = (if 2 ∣ f then g else f) ∧
      Int.gcd m n = 1 ∧
      n % 2 = 1 ∧
      (canQuad ((f ^ 2 - g ^ 2) * h) (2 * f * g * h) ((f ^ 2 + g ^ 2) * h) =
          h • altCanQuad m n ∨
        canQuad ((f ^ 2 - g ^ 2) * h) (2 * f * g * h) ((f ^ 2 + g ^ 2) * h) =
          fun i ↦ (h • altCanQuad m n)
            ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) i)) := by
  by_cases hf : 2 ∣ f
  · obtain ⟨m, rfl, hm⟩ : ∃ m : ℤ, f = 2 * m ∧ f / 2 = m := ⟨f / 2, by omega, rfl⟩
    refine ⟨m, g, by simp [hm], by simp, ?_, ?_, Or.inl ?_⟩
    · exact gcd_eq_one_of_dvd_left hcop ⟨2, by ring⟩
    · omega
    · rw [smul_altCanQuad_eq_canQuad]
      congr 1 <;> ring
  · have hg : 2 ∣ g := by omega
    obtain ⟨m, rfl, hm⟩ : ∃ m : ℤ, g = 2 * m ∧ g / 2 = m := ⟨g / 2, by omega, rfl⟩
    refine ⟨m, f, by simp [hf, hm], by simp [hf], ?_, ?_, Or.inr ?_⟩
    · rw [Int.gcd_comm] at hcop
      exact gcd_eq_one_of_dvd_left hcop ⟨2, by ring⟩
    · omega
    · rw [canQuad_euclid_eq hpar, smul_quad]
      have hfg : f * (2 * m) / 2 = f * m := by
        rw [show f * (2 * m) = 2 * (f * m) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      have hs0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 0 = 2 := by decide
      have hs1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
      have hs2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 2 = 0 := by decide
      have hs3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
      refine fin4_fun_eq ?_ ?_ ?_ ?_
      · simp only [Pi.smul_apply, smul_eq_mul, hs0, altCanQuad_two, quad_zero, hfg]
        ring
      · simp only [Pi.smul_apply, smul_eq_mul, hs1, altCanQuad_three, quad_one, hfg]
        ring
      · simp only [Pi.smul_apply, smul_eq_mul, hs2, altCanQuad_zero, quad_two, hfg]
        ring
      · simp only [Pi.smul_apply, smul_eq_mul, hs3, altCanQuad_one, quad_three, hfg]
        ring

/-- First concrete example via `altCanQuad` at `m = 1, n = 1`: `(5, 3, 2, 0)`. -/
theorem altCanQuad_1_1 : altCanQuad 1 1 = quad 5 3 2 0 := by
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp

/-- Second concrete example via `altCanQuad` at `m = 1, n = 3`: `(7, 1, 12, 6)`. -/
theorem altCanQuad_1_3 : altCanQuad 1 3 = quad 7 1 12 6 := by
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp

/-- Swapping `(0, 2)` and `(1, 3)` in `altCanQuad 1 3` recovers `(12, 6, 7, 1)`. -/
theorem altCanQuad_1_3_perm :
    (fun i ↦ altCanQuad 1 3 ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) i)) =
      quad 12 6 7 1 := by
  have hs0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hs2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 2 = 0 := by decide
  have hs3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp [hs0, hs1, hs2, hs3]

/-- Strict positivity characterization of `altCanQuad`: all four entries of `altCanQuad m n`
are positive iff `4 * |m| > |n| ∧ |n| > |m|`. -/
theorem altCanQuad_pos_iff (m n : ℤ) :
    (0 < altCanQuad m n 0 ∧ 0 < altCanQuad m n 1 ∧
      0 < altCanQuad m n 2 ∧ 0 < altCanQuad m n 3) ↔
      4 * |m| > |n| ∧ |n| > |m| := by
  simp only [altCanQuad_zero, altCanQuad_one, altCanQuad_two, altCanQuad_three]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
    · have hm_abs : |m| = m := abs_of_nonneg hm
      have hn_abs : |n| = n := abs_of_nonneg hn
      rw [hm_abs, hn_abs]
      constructor <;> nlinarith
    · have hm_abs : |m| = m := abs_of_nonneg hm
      have hn_abs : |n| = -n := abs_of_neg hn
      rw [hm_abs, hn_abs]
      constructor <;> nlinarith
    · have hm_abs : |m| = -m := abs_of_neg hm
      have hn_abs : |n| = n := abs_of_nonneg hn
      rw [hm_abs, hn_abs]
      constructor <;> nlinarith
    · have hm_abs : |m| = -m := abs_of_neg hm
      have hn_abs : |n| = -n := abs_of_neg hn
      rw [hm_abs, hn_abs]
      constructor <;> nlinarith
  · rintro ⟨h4, hgt⟩
    rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
    · have hm_abs : |m| = m := abs_of_nonneg hm
      have hn_abs : |n| = n := abs_of_nonneg hn
      rw [hm_abs, hn_abs] at h4 hgt
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hm_abs : |m| = m := abs_of_nonneg hm
      have hn_abs : |n| = -n := abs_of_neg hn
      rw [hm_abs, hn_abs] at h4 hgt
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hm_abs : |m| = -m := abs_of_neg hm
      have hn_abs : |n| = n := abs_of_nonneg hn
      rw [hm_abs, hn_abs] at h4 hgt
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hm_abs : |m| = -m := abs_of_neg hm
      have hn_abs : |n| = -n := abs_of_neg hn
      rw [hm_abs, hn_abs] at h4 hgt
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Noncanonical odd-hypotenuse family -/

/-- Noncanonical odd-hypotenuse quadruple given by `solQuad t (r * s / 2) 1`. -/
def oddHypNoncanQuad (r s t : ℤ) : Fin 4 → ℤ :=
  solQuad t (r * s / 2) 1

/-- Definitional unfolding of `oddHypNoncanQuad`. -/
theorem oddHypNoncanQuad_def (r s t : ℤ) :
    oddHypNoncanQuad r s t = solQuad t (r * s / 2) 1 := by
  unfold oddHypNoncanQuad
  rfl

@[simp]
theorem oddHypNoncanQuad_zero (r s t : ℤ) :
    oddHypNoncanQuad r s t 0 = (t + r * s / 2 + 1) / 2 := by
  simp [oddHypNoncanQuad_def]

@[simp]
theorem oddHypNoncanQuad_one (r s t : ℤ) :
    oddHypNoncanQuad r s t 1 = (t + r * s / 2 - 1) / 2 := by
  simp [oddHypNoncanQuad_def]

@[simp]
theorem oddHypNoncanQuad_two (r s t : ℤ) :
    oddHypNoncanQuad r s t 2 = (t - r * s / 2 + 1) / 2 := by
  simp [oddHypNoncanQuad_def]

@[simp]
theorem oddHypNoncanQuad_three (r s t : ℤ) :
    oddHypNoncanQuad r s t 3 = (t - r * s / 2 - 1) / 2 := by
  simp [oddHypNoncanQuad_def]

/-- For any Pythagorean triple `(r, s, t)` with odd hypotenuse `t`, we have `4 ∣ r * s`,
`2 ∣ t + r * s / 2 + 1`, and `2 * (r * s / 2) * 1 = r * s`. -/
theorem oddHypNoncanQuad_params {r s t : ℤ} (hpy : PythagoreanTriple r s t) (ht : t % 2 = 1) :
    4 ∣ r * s ∧ 2 ∣ t + r * s / 2 + 1 ∧ 2 * (r * s / 2) * 1 = r * s := by
  have hdvd4 : 4 ∣ r * s := by
    rcases pythagoreanTriple_parity_dvd_four hpy with ⟨_, hs⟩ | ⟨_, hr⟩
    · exact dvd_mul_of_dvd_right hs r
    · exact dvd_mul_of_dvd_left hr s
  rcases hdvd4 with ⟨m, hm⟩
  have hhalf : r * s / 2 = 2 * m := by
    rw [hm, show 4 * m = 2 * (2 * m) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨⟨m, hm⟩, ?_, ?_⟩
  · rw [hhalf]
    omega
  · rw [hhalf, hm]
    ring

/-- For any Pythagorean triple `(r, s, t)` with `t % 2 = 1`, `oddHypNoncanQuad r s t` satisfies
`SatisfiesSixDiscriminants`. -/
theorem oddHypNoncanQuad_satisfiesSixDiscriminants {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (ht : t % 2 = 1) :
    SatisfiesSixDiscriminants (oddHypNoncanQuad r s t 0) (oddHypNoncanQuad r s t 1)
      (oddHypNoncanQuad r s t 2) (oddHypNoncanQuad r s t 3) := by
  obtain ⟨_, hdiv, hkl⟩ := oddHypNoncanQuad_params hpy ht
  simpa only [oddHypNoncanQuad_def] using solQuad_satisfiesSixDiscriminants hpy hkl hdiv

/-- For any Pythagorean triple `(r, s, t)` with `t % 2 = 1` and any integer scalar `h`, all `24`
permutations of `h • oddHypNoncanQuad r s t` have integer eigenvalues. -/
theorem oddHypNoncanQuad_all_perms_hasIntegerEigenvalues {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (ht : t % 2 = 1) (h : ℤ) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (h • oddHypNoncanQuad r s t) σ) := by
  obtain ⟨_, hdiv, hkl⟩ := oddHypNoncanQuad_params hpy ht
  have h1 : ∀ σ : Equiv.Perm (Fin 4),
      HasIntegerEigenvalues (permMat (oddHypNoncanQuad r s t) σ) := by
    intro σ
    rw [oddHypNoncanQuad_def]
    exact solQuad_all_perms_hasIntegerEigenvalues hpy hkl hdiv σ
  exact all_perms_hasIntegerEigenvalues_smul (oddHypNoncanQuad r s t) h h1

/-- Odd-hypotenuse noncanonical example from `(3, 4, 5)`: `(6, 5, 0, -1)`. -/
theorem oddHypNoncanQuad_3_4_5 : oddHypNoncanQuad 3 4 5 = quad 6 5 0 (-1) := by
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp

/-- Odd-hypotenuse noncanonical example from `(5, 12, 13)`: `(22, 21, -8, -9)`. -/
theorem oddHypNoncanQuad_5_12_13 : oddHypNoncanQuad 5 12 13 = quad 22 21 (-8) (-9) := by
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp

/-- Every permutation of `(6, 5, 0, -1)` has integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_6_5_0_neg1 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 6 5 0 (-1)) σ) := by
  rw [← oddHypNoncanQuad_3_4_5]
  simpa only [one_smul] using
    oddHypNoncanQuad_all_perms_hasIntegerEigenvalues pythagoreanTriple_3_4_5 (by norm_num) 1

/-- Every permutation of `(22, 21, -8, -9)` has integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_22_21_neg8_neg9 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 22 21 (-8) (-9)) σ) := by
  rw [← oddHypNoncanQuad_5_12_13]
  simpa only [one_smul] using
    oddHypNoncanQuad_all_perms_hasIntegerEigenvalues pythagoreanTriple_5_12_13 (by norm_num) 1

/-! ### Rational `(k, l)` family and countable infinity -/

/-- For every Pythagorean triple `(r, s, t)`, `2 ∣ r * s`. -/
theorem two_dvd_mul_of_pythagoreanTriple {r s t : ℤ} (hpy : PythagoreanTriple r s t) :
    2 ∣ r * s := by
  rcases pythagoreanTriple_parity_dvd_four hpy with ⟨_, ⟨m, hs⟩⟩ | ⟨_, ⟨m, hr⟩⟩
  · exact ⟨r * (2 * m), by rw [hs]; ring⟩
  · exact ⟨(2 * m) * s, by rw [hr]; ring⟩

/-- Scaled rational `(k, l)` quadruple corresponding to `k = p / q` and
`l = q * r * s / (2 * p)` scaled by `2 * p * q`. -/
def ratScaledQuad (r s t p q : ℤ) : Fin 4 → ℤ :=
  quad (p * q * t + p ^ 2 + q ^ 2 * (r * s / 2))
    (p * q * t + p ^ 2 - q ^ 2 * (r * s / 2))
    (p * q * t - p ^ 2 + q ^ 2 * (r * s / 2))
    (p * q * t - p ^ 2 - q ^ 2 * (r * s / 2))

/-- Definitional unfolding of `ratScaledQuad`. -/
theorem ratScaledQuad_def (r s t p q : ℤ) :
    ratScaledQuad r s t p q =
      quad (p * q * t + p ^ 2 + q ^ 2 * (r * s / 2))
        (p * q * t + p ^ 2 - q ^ 2 * (r * s / 2))
        (p * q * t - p ^ 2 + q ^ 2 * (r * s / 2))
        (p * q * t - p ^ 2 - q ^ 2 * (r * s / 2)) := by
  unfold ratScaledQuad
  rfl

@[simp]
theorem ratScaledQuad_zero (r s t p q : ℤ) :
    ratScaledQuad r s t p q 0 = p * q * t + p ^ 2 + q ^ 2 * (r * s / 2) := by
  simp [ratScaledQuad_def]

@[simp]
theorem ratScaledQuad_one (r s t p q : ℤ) :
    ratScaledQuad r s t p q 1 = p * q * t + p ^ 2 - q ^ 2 * (r * s / 2) := by
  simp [ratScaledQuad_def]

@[simp]
theorem ratScaledQuad_two (r s t p q : ℤ) :
    ratScaledQuad r s t p q 2 = p * q * t - p ^ 2 + q ^ 2 * (r * s / 2) := by
  simp [ratScaledQuad_def]

@[simp]
theorem ratScaledQuad_three (r s t p q : ℤ) :
    ratScaledQuad r s t p q 3 = p * q * t - p ^ 2 - q ^ 2 * (r * s / 2) := by
  simp [ratScaledQuad_def]

/-- Reduction of `ratScaledQuad r s t p q` to `solQuad` on the scaled Pythagorean triple
`(2 * p * q * r, 2 * p * q * s, 2 * p * q * t)`. -/
theorem ratScaledQuad_eq_solQuad {r s t : ℤ} (hpy : PythagoreanTriple r s t) (p q : ℤ) :
    ratScaledQuad r s t p q = solQuad (2 * p * q * t) (2 * p ^ 2) (q ^ 2 * r * s) ∧
    PythagoreanTriple (2 * p * q * r) (2 * p * q * s) (2 * p * q * t) ∧
    2 ∣ 2 * p * q * t + 2 * p ^ 2 + q ^ 2 * r * s ∧
    2 * (2 * p ^ 2) * (q ^ 2 * r * s) = (2 * p * q * r) * (2 * p * q * s) := by
  obtain ⟨c, hc⟩ := two_dvd_mul_of_pythagoreanTriple hpy
  have hhalf : r * s / 2 = c := by
    rw [hc]
    exact Int.mul_ediv_cancel_left c (by norm_num)
  have hmul_rs : q ^ 2 * r * s = 2 * (q ^ 2 * c) := by
    calc
      q ^ 2 * r * s = q ^ 2 * (r * s) := by ring
      _ = q ^ 2 * (2 * c) := by rw [hc]
      _ = 2 * (q ^ 2 * c) := by ring
  refine ⟨?_, ?_, ?_, by ring⟩
  · refine fin4_fun_eq ?_ ?_ ?_ ?_ <;>
      simp only [ratScaledQuad_zero, ratScaledQuad_one, ratScaledQuad_two,
        ratScaledQuad_three, solQuad_zero, solQuad_one, solQuad_two, solQuad_three,
        hhalf, hmul_rs]
    · rw [show 2 * p * q * t + 2 * p ^ 2 + 2 * (q ^ 2 * c) =
        2 * (p * q * t + p ^ 2 + q ^ 2 * c) by ring]
      exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
    · rw [show 2 * p * q * t + 2 * p ^ 2 - 2 * (q ^ 2 * c) =
        2 * (p * q * t + p ^ 2 - q ^ 2 * c) by ring]
      exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
    · rw [show 2 * p * q * t - 2 * p ^ 2 + 2 * (q ^ 2 * c) =
        2 * (p * q * t - p ^ 2 + q ^ 2 * c) by ring]
      exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
    · rw [show 2 * p * q * t - 2 * p ^ 2 - 2 * (q ^ 2 * c) =
        2 * (p * q * t - p ^ 2 - q ^ 2 * c) by ring]
      exact (Int.mul_ediv_cancel_left _ (by norm_num)).symm
  · simpa only [mul_assoc] using hpy.mul (2 * p * q)
  · rw [hmul_rs]
    exact ⟨p * q * t + p ^ 2 + q ^ 2 * c, by ring⟩

/-- For every Pythagorean triple `(r, s, t)` and all `p, q : ℤ`, `ratScaledQuad r s t p q`
satisfies `SatisfiesSixDiscriminants`. -/
theorem ratScaledQuad_satisfiesSixDiscriminants {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (p q : ℤ) :
    SatisfiesSixDiscriminants (ratScaledQuad r s t p q 0) (ratScaledQuad r s t p q 1)
      (ratScaledQuad r s t p q 2) (ratScaledQuad r s t p q 3) := by
  obtain ⟨heq, hpy', hdiv, hkl⟩ := ratScaledQuad_eq_solQuad hpy p q
  rw [heq]
  exact solQuad_satisfiesSixDiscriminants hpy' hkl hdiv

/-- For every Pythagorean triple `(r, s, t)` and all `p, q : ℤ`, all `24` permutations of
`ratScaledQuad r s t p q` have integer eigenvalues. -/
theorem ratScaledQuad_all_perms_hasIntegerEigenvalues {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (p q : ℤ) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (ratScaledQuad r s t p q) σ) := by
  obtain ⟨heq, hpy', hdiv, hkl⟩ := ratScaledQuad_eq_solQuad hpy p q
  intro σ
  rw [heq]
  exact solQuad_all_perms_hasIntegerEigenvalues hpy' hkl hdiv σ

/-- Over `ℚ`, for `p ≠ 0` and `q ≠ 0`, `ratScaledQuad r s t p q` equals `2 * p * q` times the
rational `(t ± p / q ± q * r * s / (2 * p)) / 2` quadruple. -/
theorem ratScaledQuad_cast_rat {r s t p q : ℤ} (hpy : PythagoreanTriple r s t)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (ratScaledQuad r s t p q 0 : ℚ) =
      (2 * p * q : ℚ) * (((t : ℚ) + p / q + q * r * s / (2 * p)) / 2) ∧
    (ratScaledQuad r s t p q 1 : ℚ) =
      (2 * p * q : ℚ) * (((t : ℚ) + p / q - q * r * s / (2 * p)) / 2) ∧
    (ratScaledQuad r s t p q 2 : ℚ) =
      (2 * p * q : ℚ) * (((t : ℚ) - p / q + q * r * s / (2 * p)) / 2) ∧
    (ratScaledQuad r s t p q 3 : ℚ) =
      (2 * p * q : ℚ) * (((t : ℚ) - p / q - q * r * s / (2 * p)) / 2) := by
  obtain ⟨c, hc⟩ := two_dvd_mul_of_pythagoreanTriple hpy
  have hhalf : r * s / 2 = c := by
    rw [hc]
    exact Int.mul_ediv_cancel_left c (by norm_num)
  have hpq : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hqq : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hcq : (r : ℚ) * (s : ℚ) = 2 * (c : ℚ) := by exact_mod_cast hc
  simp only [ratScaledQuad_zero, ratScaledQuad_one, ratScaledQuad_two, ratScaledQuad_three,
    hhalf]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [mul_assoc (q : ℚ) (r : ℚ) (s : ℚ), hcq]
    field_simp

/-- First rational example: for `(3, 4, 5)` with `k = 4`, `l = 3/2`, scaling
`((t ± k ± l) / 2)` by `4` yields `(21, 15, 5, -1)`. -/
theorem ratScaled_3_4_5_ex1_rat :
    let k : ℚ := 4
    let l : ℚ := 3 / 2
    2 * k * l = (3 * 4 : ℚ) ∧
    4 * (((5 : ℚ) + k + l) / 2) = 21 ∧
    4 * (((5 : ℚ) + k - l) / 2) = 15 ∧
    4 * (((5 : ℚ) - k + l) / 2) = 5 ∧
    4 * (((5 : ℚ) - k - l) / 2) = -1 := by
  norm_num

/-- Second rational example: for `(3, 4, 5)` with `k = 9/2`, `l = 4/3`, scaling
`((t ± k ± l) / 2)` by `12` yields `(65, 49, 11, -5)`. -/
theorem ratScaled_3_4_5_ex2_rat :
    let k : ℚ := 9 / 2
    let l : ℚ := 4 / 3
    2 * k * l = (3 * 4 : ℚ) ∧
    12 * (((5 : ℚ) + k + l) / 2) = 65 ∧
    12 * (((5 : ℚ) + k - l) / 2) = 49 ∧
    12 * (((5 : ℚ) - k + l) / 2) = 11 ∧
    12 * (((5 : ℚ) - k - l) / 2) = -5 := by
  norm_num

/-- `ratScaledQuad 3 4 5 4 1` equals `2 • quad 21 15 5 (-1)`. -/
theorem ratScaledQuad_3_4_5_4_1 : ratScaledQuad 3 4 5 4 1 = 2 • quad 21 15 5 (-1) := by
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp

/-- `ratScaledQuad 3 4 5 9 2` equals `3 • quad 65 49 11 (-5)`. -/
theorem ratScaledQuad_3_4_5_9_2 : ratScaledQuad 3 4 5 9 2 = 3 • quad 65 49 11 (-5) := by
  refine fin4_fun_eq ?_ ?_ ?_ ?_ <;> simp

/-- Every permutation of `(21, 15, 5, -1)` has integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_21_15_5_neg1 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 21 15 5 (-1)) σ) := by
  rw [all_perms_hasIntegerEigenvalues_iff, satisfiesSixDiscriminants_iff]
  exact ⟨⟨28, by norm_num⟩, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩,
    ⟨36, by norm_num⟩, ⟨14, by norm_num⟩, ⟨26, by norm_num⟩⟩

/-- Every permutation of `(65, 49, 11, -5)` has integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_65_49_11_neg5 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 65 49 11 (-5)) σ) := by
  rw [all_perms_hasIntegerEigenvalues_iff, satisfiesSixDiscriminants_iff]
  exact ⟨⟨84, by norm_num⟩, ⟨12, by norm_num⟩, ⟨6, by norm_num⟩,
    ⟨114, by norm_num⟩, ⟨44, by norm_num⟩, ⟨76, by norm_num⟩⟩

/-- Countably infinite sequence of quadruples generated from a Pythagorean triple `(r, s, t)` by
taking `p = n + |r * s| + 1` and `q = 1` in `ratScaledQuad`. -/
def nonproportionalSeq (r s t : ℤ) (n : ℕ) : Fin 4 → ℤ :=
  ratScaledQuad r s t ((n : ℤ) + |r * s| + 1) 1

/-- Definitional unfolding of `nonproportionalSeq`. -/
theorem nonproportionalSeq_def (r s t : ℤ) (n : ℕ) :
    nonproportionalSeq r s t n = ratScaledQuad r s t ((n : ℤ) + |r * s| + 1) 1 := by
  unfold nonproportionalSeq
  rfl

private theorem ratScaledQuad_sum_one (r s t p : ℤ) :
    ∑ k : Fin 4, ratScaledQuad r s t p 1 k = 4 * p * t := by
  rw [Fin.sum_univ_four]
  simp only [ratScaledQuad_zero, ratScaledQuad_one, ratScaledQuad_two, ratScaledQuad_three]
  ring

private theorem ratScaledQuad_sum_sq_one (r s t p : ℤ) :
    ∑ k : Fin 4, (ratScaledQuad r s t p 1 k) ^ 2 =
      4 * (p ^ 2 * t ^ 2 + p ^ 4 + (r * s / 2) ^ 2) := by
  rw [Fin.sum_univ_four]
  simp only [ratScaledQuad_zero, ratScaledQuad_one, ratScaledQuad_two, ratScaledQuad_three]
  ring

/-- Every member of `nonproportionalSeq r s t` yields integer eigenvalues under all `24` entry
permutations. -/
theorem nonproportionalSeq_all_perms_hasIntegerEigenvalues {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (n : ℕ) :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (nonproportionalSeq r s t n) σ) := by
  rw [nonproportionalSeq_def]
  exact ratScaledQuad_all_perms_hasIntegerEigenvalues hpy _ 1

private theorem nonproportionalSeq_not_proportional_aux {t pi pj c α β : ℤ}
    (ht : t ≠ 0) (hpi_pos : 0 < pi) (hpi_ne : pi ≠ pj)
    (hpi_gt : |c| < pi) (hpj_gt : |c| < pj) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hS1 : α * (4 * pi * t) = β * (4 * pj * t))
    (hS2 : α ^ 2 * (4 * (pi ^ 2 * t ^ 2 + pi ^ 4 + c ^ 2)) =
      β ^ 2 * (4 * (pj ^ 2 * t ^ 2 + pj ^ 4 + c ^ 2))) : False := by
  have hlin : α * pi = β * pj := by
    have h4t : 4 * t ≠ 0 := mul_ne_zero (by norm_num) ht
    have hmul : (α * pi) * (4 * t) = (β * pj) * (4 * t) := by linear_combination hS1
    exact mul_right_cancel₀ h4t hmul
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    rw [hβ0, zero_mul] at hlin
    have hα0 : α = 0 := (mul_eq_zero.mp hlin).resolve_right (ne_of_gt hpi_pos)
    rcases hαβ with h | h <;> contradiction
  have hlin_sq : α ^ 2 * pi ^ 2 = β ^ 2 * pj ^ 2 := by
    linear_combination (α * pi + β * pj) * hlin
  have hreduced : α ^ 2 * (pi ^ 4 + c ^ 2) = β ^ 2 * (pj ^ 4 + c ^ 2) := by
    have h4 : 4 * (α ^ 2 * (pi ^ 4 + c ^ 2)) = 4 * (β ^ 2 * (pj ^ 4 + c ^ 2)) := by
      calc
        4 * (α ^ 2 * (pi ^ 4 + c ^ 2))
          = α ^ 2 * (4 * (pi ^ 2 * t ^ 2 + pi ^ 4 + c ^ 2)) - 4 * (α ^ 2 * pi ^ 2) * t ^ 2 := by
              ring
        _ = β ^ 2 * (4 * (pj ^ 2 * t ^ 2 + pj ^ 4 + c ^ 2)) - 4 * (β ^ 2 * pj ^ 2) * t ^ 2 := by
              rw [hS2, hlin_sq]
        _ = 4 * (β ^ 2 * (pj ^ 4 + c ^ 2)) := by ring
    linarith
  have hfactor : β ^ 2 * ((pj ^ 2 - pi ^ 2) * (pi ^ 2 * pj ^ 2 - c ^ 2)) = 0 := by
    calc
      β ^ 2 * ((pj ^ 2 - pi ^ 2) * (pi ^ 2 * pj ^ 2 - c ^ 2))
        = β ^ 2 * pi ^ 2 * (pj ^ 4 + c ^ 2) - (β ^ 2 * pj ^ 2) * (pi ^ 4 + c ^ 2) := by ring
      _ = β ^ 2 * pi ^ 2 * (pj ^ 4 + c ^ 2) - (α ^ 2 * pi ^ 2) * (pi ^ 4 + c ^ 2) := by
            rw [← hlin_sq]
      _ = pi ^ 2 * (β ^ 2 * (pj ^ 4 + c ^ 2) - α ^ 2 * (pi ^ 4 + c ^ 2)) := by ring
      _ = 0 := by rw [hreduced, sub_self, mul_zero]
  have hpj_pos : 0 < pj := lt_of_le_of_lt (abs_nonneg c) hpj_gt
  have hp_sq_diff : pj ^ 2 - pi ^ 2 ≠ 0 := by
    have hfac : pj ^ 2 - pi ^ 2 = (pj - pi) * (pj + pi) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hpi_ne.symm) (by omega)
  have hpi_sq_gt : c ^ 2 < pi ^ 2 := by
    have hpos : 0 < (pi - |c|) * (pi + |c|) :=
      mul_pos (by omega) (by have := abs_nonneg c; omega)
    have hdiff : pi ^ 2 - c ^ 2 = (pi - |c|) * (pi + |c|) := by
      calc
        pi ^ 2 - c ^ 2 = pi ^ 2 - |c| ^ 2 := by rw [sq_abs]
        _ = (pi - |c|) * (pi + |c|) := by ring
    omega
  have hpj_sq_gt : c ^ 2 < pj ^ 2 := by
    have hpos : 0 < (pj - |c|) * (pj + |c|) :=
      mul_pos (by omega) (by have := abs_nonneg c; omega)
    have hdiff : pj ^ 2 - c ^ 2 = (pj - |c|) * (pj + |c|) := by
      calc
        pj ^ 2 - c ^ 2 = pj ^ 2 - |c| ^ 2 := by rw [sq_abs]
        _ = (pj - |c|) * (pj + |c|) := by ring
    omega
  have hprod_ne : pi ^ 2 * pj ^ 2 - c ^ 2 ≠ 0 := by
    have hc_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have hpj_one : 1 ≤ pj ^ 2 := by omega
    have hle : pi ^ 2 ≤ pi ^ 2 * pj ^ 2 := le_mul_of_one_le_right (sq_nonneg pi) hpj_one
    omega
  have hβ_sq : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ_ne
  exact mul_ne_zero hβ_sq (mul_ne_zero hp_sq_diff hprod_ne) hfactor

/-- Countable infinity: for any Pythagorean triple `(r, s, t)` with `t ≠ 0`,
distinct members of `nonproportionalSeq r s t` are not proportional, even after permuting entries
by any `τ : Equiv.Perm (Fin 4)`. -/
theorem nonproportionalSeq_not_proportional {r s t : ℤ}
    (hpy : PythagoreanTriple r s t) (ht : t ≠ 0) :
    ∀ i j : ℕ, i ≠ j → ∀ (α β : ℤ) (τ : Equiv.Perm (Fin 4)), α ≠ 0 ∨ β ≠ 0 →
      ¬ (∀ k : Fin 4,
        α * nonproportionalSeq r s t i k = β * nonproportionalSeq r s t j (τ k)) := by
  intro i j hij α β τ hαβ hprop
  let pi : ℤ := (i : ℤ) + |r * s| + 1
  let pj : ℤ := (j : ℤ) + |r * s| + 1
  let c : ℤ := r * s / 2
  have hpi_pos : 0 < pi := by
    have hnn : 0 ≤ |r * s| := abs_nonneg _
    dsimp [pi]
    omega
  have hpi_ne : pi ≠ pj := by
    dsimp [pi, pj]
    omega
  have hc_abs : |c| ≤ |r * s| := by
    obtain ⟨c0, hc0⟩ := two_dvd_mul_of_pythagoreanTriple hpy
    have hc_eq : c = c0 := by
      dsimp [c]
      rw [hc0]
      exact Int.mul_ediv_cancel_left c0 (by norm_num)
    have h2 : |r * s| = 2 * |c| := by
      rw [hc0, hc_eq, abs_mul, show |(2 : ℤ)| = 2 by norm_num]
    have hcnn : 0 ≤ |c| := abs_nonneg c
    omega
  have hpi_gt : |c| < pi := by dsimp [pi]; omega
  have hpj_gt : |c| < pj := by dsimp [pj]; omega
  have hprop' :
      ∀ k : Fin 4, α * ratScaledQuad r s t pi 1 k = β * ratScaledQuad r s t pj 1 (τ k) := by
    simpa only [nonproportionalSeq_def] using hprop
  have hS1 : α * (4 * pi * t) = β * (4 * pj * t) := by
    have hsum : (∑ k : Fin 4, α * ratScaledQuad r s t pi 1 k) =
        ∑ k : Fin 4, β * ratScaledQuad r s t pj 1 (τ k) :=
      Finset.sum_congr rfl fun k _ ↦ hprop' k
    rw [← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp τ (ratScaledQuad r s t pj 1),
      ratScaledQuad_sum_one, ratScaledQuad_sum_one] at hsum
    exact hsum
  have hS2 : α ^ 2 * (4 * (pi ^ 2 * t ^ 2 + pi ^ 4 + c ^ 2)) =
      β ^ 2 * (4 * (pj ^ 2 * t ^ 2 + pj ^ 4 + c ^ 2)) := by
    have hsq : ∀ k : Fin 4,
        α ^ 2 * (ratScaledQuad r s t pi 1 k) ^ 2 =
          β ^ 2 * (ratScaledQuad r s t pj 1 (τ k)) ^ 2 := by
      intro k
      calc
        α ^ 2 * (ratScaledQuad r s t pi 1 k) ^ 2 = (α * ratScaledQuad r s t pi 1 k) ^ 2 := by ring
        _ = (β * ratScaledQuad r s t pj 1 (τ k)) ^ 2 := by rw [hprop' k]
        _ = β ^ 2 * (ratScaledQuad r s t pj 1 (τ k)) ^ 2 := by ring
    have hsum : (∑ k : Fin 4, α ^ 2 * (ratScaledQuad r s t pi 1 k) ^ 2) =
        ∑ k : Fin 4, β ^ 2 * (ratScaledQuad r s t pj 1 (τ k)) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ hsq k
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      Equiv.sum_comp τ (fun x ↦ (ratScaledQuad r s t pj 1 x) ^ 2),
      ratScaledQuad_sum_sq_one, ratScaledQuad_sum_sq_one] at hsum
    exact hsum
  exact nonproportionalSeq_not_proportional_aux ht hpi_pos hpi_ne hpi_gt hpj_gt hαβ hS1 hS2

/-! ### Conclusion results: necessity failure of the sum ansatz and constant `3 × 3` matrices -/

/-- Under the alternative ansatz `c = d = 0`, `SatisfiesSixDiscriminants a b 0 0` holds
iff `a * b` is an integer square. -/
theorem satisfiesSixDiscriminants_zero_zero_iff (a b : ℤ) :
    SatisfiesSixDiscriminants a b 0 0 ↔ ∃ m : ℤ, a * b = m ^ 2 := by
  rw [satisfiesSixDiscriminants_iff]
  constructor
  · rintro ⟨_, _, _, ⟨x, hx⟩, _⟩
    have hx_even : 2 ∣ x := by
      have hmod : (x ^ 2) % 2 = 0 := by
        rw [hx]
        ring_nf
        omega
      rcases Int.emod_two_eq_zero_or_one x with h0 | h1
      · exact Int.dvd_of_emod_eq_zero h0
      · rw [sq, Int.mul_emod, h1] at hmod
        norm_num at hmod
    rcases hx_even with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨⟨a, by ring⟩, ⟨b, by ring⟩, ⟨a - b, by ring⟩, ⟨2 * m, ?_⟩,
      ⟨a, by ring⟩, ⟨b, by ring⟩⟩
    linear_combination -4 * hm

/-- Every permutation of `(4, 1, 0, 0)` yields a matrix with integer eigenvalues. -/
theorem all_perms_hasIntegerEigenvalues_4_1_0_0 :
    ∀ σ : Equiv.Perm (Fin 4), HasIntegerEigenvalues (permMat (quad 4 1 0 0) σ) := by
  rw [all_perms_hasIntegerEigenvalues_iff, satisfiesSixDiscriminants_zero_zero_iff]
  exact ⟨2, by norm_num⟩

/-- No permutation of `(4, 1, 0, 0)` satisfies the sum ansatz `a + d = b + c = t`, proving
that the sum ansatz is sufficient but not necessary for `SatisfiesSixDiscriminants`. -/
theorem not_satisfiesSumAnsatz_perm_4_1_0_0 (σ : Equiv.Perm (Fin 4)) :
    (∀ t : ℤ, ¬ SatisfiesSumAnsatz (quad 4 1 0 0 (σ 0)) (quad 4 1 0 0 (σ 1))
      (quad 4 1 0 0 (σ 2)) (quad 4 1 0 0 (σ 3)) t) ∧
    permMat (quad 4 1 0 0) σ 0 0 + permMat (quad 4 1 0 0) σ 1 1 ≠
      permMat (quad 4 1 0 0) σ 0 1 + permMat (quad 4 1 0 0) σ 1 0 := by
  have hsum : quad 4 1 0 0 (σ 0) + quad 4 1 0 0 (σ 1) +
      quad 4 1 0 0 (σ 2) + quad 4 1 0 0 (σ 3) = 5 := by
    have h4 : (∑ k : Fin 4, quad 4 1 0 0 (σ k)) = ∑ k : Fin 4, quad 4 1 0 0 k :=
      Equiv.sum_comp σ (quad 4 1 0 0)
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h4
    simp only [quad_zero, quad_one, quad_two, quad_three] at h4
    exact h4
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [satisfiesSumAnsatz_iff] at ht
    omega
  · simp only [permMat_zero_zero, permMat_one_one, permMat_zero_one, permMat_one_zero]
    omega

/-- The constant `3 × 3` integer matrix with all `9` entries equal to `a`. -/
def constMat3 (a : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun _ _ ↦ a

/-- Definitional unfolding of `constMat3`. -/
theorem constMat3_def (a : ℤ) : constMat3 a = Matrix.of fun _ _ ↦ a := by
  unfold constMat3
  rfl

@[simp]
theorem constMat3_apply (a : ℤ) (i j : Fin 3) : constMat3 a i j = a := by
  rw [constMat3_def]
  rfl

/-- Characteristic polynomial of `constMat3 a`: $X^2 (X - 3a)$. -/
theorem constMat3_charpoly (a : ℤ) :
    (constMat3 a).charpoly = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (3 * a)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, constMat3_apply, map_mul, map_ofNat]
  ring

/-- The complex eigenvalues of `constMat3 a` are precisely `0` and `3 * a`. -/
theorem constMat3_hasEigenvalue_iff (a : ℤ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((constMat3 a).map (Int.castRingHom ℂ))) μ ↔
      μ = 0 ∨ μ = ((3 * a : ℤ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_map, constMat3_charpoly, Polynomial.IsRoot.def]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom, eval_mul, eval_pow, eval_X, eval_sub, eval_C,
    mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0), sub_eq_zero]

/-- For every `a : ℤ`, `constMat3 a` has integer eigenvalues. -/
theorem constMat3_hasIntegerEigenvalues (a : ℤ) : HasIntegerEigenvalues (constMat3 a) := by
  rw [hasIntegerEigenvalues_def]
  intro μ hμ
  rw [constMat3_hasEigenvalue_iff] at hμ
  rcases hμ with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨3 * a, rfl⟩

/-- Every permutation of the `9` coefficients of `constMat3 a` yields a `3 × 3` matrix with
integer eigenvalues. -/
theorem constMat3_perm_hasIntegerEigenvalues (a : ℤ) (σ : Equiv.Perm (Fin 3 × Fin 3)) :
    HasIntegerEigenvalues (Matrix.of fun i j ↦ constMat3 a (σ (i, j)).1 (σ (i, j)).2) := by
  have heq : (Matrix.of fun i j ↦ constMat3 a (σ (i, j)).1 (σ (i, j)).2) = constMat3 a := by
    ext i j
    simp
  rw [heq]
  exact constMat3_hasIntegerEigenvalues a

end Papers.arxiv_2601_01083
