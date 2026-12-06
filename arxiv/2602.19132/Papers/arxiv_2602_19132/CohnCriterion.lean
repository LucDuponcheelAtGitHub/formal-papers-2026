module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Reciprocal Polynomials and A. Cohn's Unit-Circle Root Criterion

This module formalizes the foundational definitions and unit-circle root criteria from the
introduction and extremal-polynomial setup of Dmitrishin, Gray, and Stokolos (`arXiv:2602.19132`),
proved in Lean with standard axioms:

1. **Reciprocal and antisymmetric-reciprocal real polynomials**: reuses
   `Polynomial.IsSelfReciprocal` (`PaperLib.Algebra.Polynomial.SelfReciprocal`) together with
   `IsAntisymmetricReciprocal` and `IsReciprocal` on `ℝ[X]`, with coefficient symmetries, real and
   complex functional equations $P(z) = \pm z^N P(1/z)$, nonvanishing at $0$, root-inversion
   symmetry $z \mapsto z^{-1}$, forced roots at $\pm 1$, product closure, and negative benchmark
   witnesses.
2. **Unit-circle and closed-unit-disk root predicates**: `AllRootsOnUnitCircle` paired with
   canonical `Polynomial.HasRootsInClosedUnitDisk`
   (`PaperLib.Analysis.Complex.UnitDiskStability`), equivalence with complex roots and
   `Polynomial.rootSet`, product/power closure, the quadratic criterion for $z^2 + 2bz + 1$
   ($|b| \le 1$), and the equivalence between closed-unit-disk and unit-circle roots for nonzero
   reciprocal polynomials.
3. **Dominant-leading-term disk bound**: `hasRootsInClosedUnitDisk_of_sum_abs_coeff_le`, proving
   that $\sum_{k=0}^{n-1} |c_k| \le |c_n|$ confines all complex zeros of a nonconstant real
   polynomial to the closed unit disk $\overline{\mathbb{D}} = \{z \in \mathbb{C} : |z| \le 1\}$.
4. **A. Cohn's criterion (1922)**:
   `allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk` and
   `cohn_unit_circle_criterion_sum`, proving that a real polynomial $P$ of degree $N \ge 1$ has
   all complex zeros on the unit circle if and only if $P$ is reciprocal and all zeros of $P'$ lie
   in the closed unit disk.
5. **Antisymmetric reciprocal carrier and introductory quadrinomials**:
   `antisymmetricReciprocalPoly`, `coeffSpacePoly`, `quadrinomialP`, and `quadrinomialQ`, with
   exact coefficient, degree, leading-coefficient, parity-evaluation, and derivative formulas.

## Main declarations

* `Papers.arxiv_2602_19132.IsAntisymmetricReciprocal`,
  `Papers.arxiv_2602_19132.IsReciprocal`
* `Papers.arxiv_2602_19132.AllRootsOnUnitCircle`
* `Papers.arxiv_2602_19132.hasRootsInClosedUnitDisk_of_sum_abs_coeff_le`
* `Papers.arxiv_2602_19132.allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk`,
  `Papers.arxiv_2602_19132.cohn_unit_circle_criterion_sum`
* `Papers.arxiv_2602_19132.antisymmetricReciprocalPoly`,
  `Papers.arxiv_2602_19132.coeffSpacePoly`,
  `Papers.arxiv_2602_19132.quadrinomialP`,
  `Papers.arxiv_2602_19132.quadrinomialQ`

## Source correspondence

* `main.tex` (`arXiv:2602.19132`):
  * Introductory quadrinomials (`main.tex` lines 59, 107): `quadrinomialP`, `quadrinomialQ`,
    `isSelfReciprocal_quadrinomialP`, `isAntisymmetricReciprocal_quadrinomialQ`,
    `quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly`,
    `allRootsOnUnitCircle_quadrinomialP_of_abs_le_one`,
    `allRootsOnUnitCircle_quadrinomialQ_of_abs_le_one`.
  * Reciprocal polynomials and root-inversion symmetry (`main.tex` line 96):
    `Polynomial.IsSelfReciprocal`, `IsAntisymmetricReciprocal`, `IsReciprocal`,
    `IsReciprocal.aeval_inv_eq_zero`, `IsReciprocal.aeval_inv_eq_zero_iff`.
  * `\label{thm1}` (`main.tex` line 104, A. Cohn's criterion):
    `allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk`,
    `cohn_unit_circle_criterion_sum`.
  * Quadratic unit-circle factor (`main.tex` line 170): `allRootsOnUnitCircle_quadratic`,
    `allRootsOnUnitCircle_quadratic_iff`.
  * `\label{eqn8}` (`main.tex` lines 421–435): `antisymmetricReciprocalPoly`, `coeffSpacePoly`,
    `coeff_antisymmetricReciprocalPoly`, `natDegree_antisymmetricReciprocalPoly`,
    `isAntisymmetricReciprocal_antisymmetricReciprocalPoly`,
    `eval_one_antisymmetricReciprocalPoly`, `eval_neg_one_antisymmetricReciprocalPoly_of_odd`,
    `eval_neg_one_antisymmetricReciprocalPoly_of_even`,
    `derivative_antisymmetricReciprocalPoly`, `hasRootsInClosedUnitDisk_of_sum_abs_coeff_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → R[X]) (k : ℕ) : (∑ i ∈ s, F i).coeff k = ∑ i ∈ s, (F i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, F i).eval x = ∑ i ∈ s, (F i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

/-! ### Section 1: Reciprocal and Antisymmetric-Reciprocal Polynomials -/

/-- A real polynomial `P : ℝ[X]` is *antisymmetric reciprocal* if `P.reverse = -P`. -/
def IsAntisymmetricReciprocal (P : ℝ[X]) : Prop := P.reverse = -P

/-- Definitional unfolding of `IsAntisymmetricReciprocal`. -/
theorem isAntisymmetricReciprocal_def (P : ℝ[X]) :
    IsAntisymmetricReciprocal P ↔ P.reverse = -P := Iff.rfl

@[simp, grind =]
theorem isAntisymmetricReciprocal_iff {P : ℝ[X]} :
    IsAntisymmetricReciprocal P ↔ P.reverse = -P := Iff.rfl

/-- Every antisymmetric reciprocal polynomial has formal reversal equal to `-P`. -/
theorem IsAntisymmetricReciprocal.reverse_eq {P : ℝ[X]} (hP : IsAntisymmetricReciprocal P) :
    P.reverse = -P := hP

/-- A real polynomial `P : ℝ[X]` is *reciprocal* if it is self-reciprocal (`P.IsSelfReciprocal`)
or antisymmetric reciprocal (`IsAntisymmetricReciprocal P`). -/
def IsReciprocal (P : ℝ[X]) : Prop :=
  P.IsSelfReciprocal ∨ IsAntisymmetricReciprocal P

/-- Definitional unfolding of `IsReciprocal`. -/
theorem isReciprocal_def (P : ℝ[X]) :
    IsReciprocal P ↔ P.IsSelfReciprocal ∨ IsAntisymmetricReciprocal P := Iff.rfl

@[simp, grind =]
theorem isReciprocal_iff {P : ℝ[X]} :
    IsReciprocal P ↔ P.reverse = P ∨ P.reverse = -P := by
  simp [IsReciprocal, Polynomial.isSelfReciprocal_iff, isAntisymmetricReciprocal_iff]

/-- Every self-reciprocal polynomial is reciprocal. -/
theorem isReciprocal_of_isSelfReciprocal {P : ℝ[X]} (hP : P.IsSelfReciprocal) :
    IsReciprocal P := Or.inl hP

/-- Every antisymmetric reciprocal polynomial is reciprocal. -/
theorem IsAntisymmetricReciprocal.isReciprocal {P : ℝ[X]} (hP : IsAntisymmetricReciprocal P) :
    IsReciprocal P := Or.inr hP

/-- For an antisymmetric reciprocal polynomial `P`, `P.coeff (P.natDegree - j) = -P.coeff j` for
all `j ≤ P.natDegree`. -/
theorem IsAntisymmetricReciprocal.coeff_natDegree_sub {P : ℝ[X]}
    (hP : IsAntisymmetricReciprocal P) {j : ℕ} (hj : j ≤ P.natDegree) :
    P.coeff (P.natDegree - j) = -P.coeff j := by
  simpa [Polynomial.coeff_reverse, Polynomial.revAt_le hj] using congr_arg (·.coeff j) hP.reverse_eq

/-- Coefficient characterization of `IsAntisymmetricReciprocal`. -/
theorem isAntisymmetricReciprocal_iff_coeff {P : ℝ[X]} :
    IsAntisymmetricReciprocal P ↔ ∀ j ≤ P.natDegree, P.coeff (P.natDegree - j) = -P.coeff j := by
  refine ⟨fun hP j hj ↦ hP.coeff_natDegree_sub hj, fun h ↦ ?_⟩
  rw [isAntisymmetricReciprocal_iff]; ext j
  by_cases hj : j ≤ P.natDegree
  · rw [Polynomial.coeff_reverse, Polynomial.revAt_le hj, h j hj, Polynomial.coeff_neg]
  · have hlt := not_le.mp hj
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_neg,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, neg_zero]

/-- For an antisymmetric reciprocal polynomial `P`, `P.coeff 0 = -P.leadingCoeff`. -/
theorem IsAntisymmetricReciprocal.coeff_zero_eq_neg_leadingCoeff {P : ℝ[X]}
    (hP : IsAntisymmetricReciprocal P) : P.coeff 0 = -P.leadingCoeff := by
  have h := congr_arg (·.coeff 0) hP.reverse_eq
  rw [Polynomial.coeff_zero_reverse, Polynomial.coeff_neg] at h
  linarith

private lemma eval₂_reflect_eq_pow_mul_eval₂_inv {S : Type*} [Field S] (f : ℝ →+* S)
    (P : ℝ[X]) {m : ℕ} (hm : P.natDegree ≤ m) {z : S} (hz : z ≠ 0) :
    (P.reflect m).eval₂ f z = z ^ m * P.eval₂ f z⁻¹ := by
  have h := P.eval₂_inv_reflect_mul_pow f (inv_ne_zero hz) hm
  rw [inv_inv, inv_pow] at h
  calc (P.reflect m).eval₂ f z
    _ = (P.reflect m).eval₂ f z * (z ^ m)⁻¹ * z ^ m := by
        rw [inv_mul_cancel_right₀ (pow_ne_zero _ hz)]
    _ = P.eval₂ f z⁻¹ * z ^ m := by rw [h]
    _ = z ^ m * P.eval₂ f z⁻¹ := mul_comm _ _

private lemma eval₂_reverse_eq_pow_mul_eval₂_inv {S : Type*} [Field S] (f : ℝ →+* S)
    (P : ℝ[X]) {z : S} (hz : z ≠ 0) :
    P.reverse.eval₂ f z = z ^ P.natDegree * P.eval₂ f z⁻¹ :=
  eval₂_reflect_eq_pow_mul_eval₂_inv f P le_rfl hz

private lemma isSelfReciprocal_aeval_eq_pow_mul_aeval_inv {P : ℝ[X]} (hP : P.IsSelfReciprocal)
    {z : ℂ} (hz : z ≠ 0) : Polynomial.aeval z P = z ^ P.natDegree * Polynomial.aeval z⁻¹ P := by
  have h := eval₂_reverse_eq_pow_mul_eval₂_inv (algebraMap ℝ ℂ) P hz
  rwa [hP.reverse_eq, ← Polynomial.aeval_def, ← Polynomial.aeval_def] at h

/-- Real functional equation for an antisymmetric reciprocal polynomial (`x ≠ 0`). -/
theorem IsAntisymmetricReciprocal.eval_eq_neg_pow_mul_eval_inv {P : ℝ[X]}
    (hP : IsAntisymmetricReciprocal P) {x : ℝ} (hx : x ≠ 0) :
    P.eval x = -x ^ P.natDegree * P.eval x⁻¹ := by
  have h := eval₂_reverse_eq_pow_mul_eval₂_inv (RingHom.id ℝ) P hx
  rw [hP.reverse_eq, Polynomial.eval₂_neg, Polynomial.eval₂_id, Polynomial.eval₂_id] at h
  linarith

/-- Complex functional equation for an antisymmetric reciprocal polynomial (`z ≠ 0`). -/
theorem IsAntisymmetricReciprocal.aeval_eq_neg_pow_mul_aeval_inv {P : ℝ[X]}
    (hP : IsAntisymmetricReciprocal P) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval z P = -z ^ P.natDegree * Polynomial.aeval z⁻¹ P := by
  have h := eval₂_reverse_eq_pow_mul_eval₂_inv (algebraMap ℝ ℂ) P hz
  rw [hP.reverse_eq, Polynomial.eval₂_neg, ← Polynomial.aeval_def, ← Polynomial.aeval_def] at h
  linear_combination -h

/-- Every nonzero reciprocal polynomial has nonzero constant coefficient. -/
theorem IsReciprocal.coeff_zero_ne_zero {P : ℝ[X]} (hP : IsReciprocal P) (hP0 : P ≠ 0) :
    P.coeff 0 ≠ 0 := by
  rcases hP with hsym | hanti
  · exact hsym.coeff_zero_ne_zero hP0
  · rw [hanti.coeff_zero_eq_neg_leadingCoeff, neg_ne_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0

/-- Every nonzero reciprocal polynomial does not vanish at `0 : ℝ`. -/
theorem IsReciprocal.eval_zero_ne_zero {P : ℝ[X]} (hP : IsReciprocal P) (hP0 : P ≠ 0) :
    P.eval 0 ≠ 0 :=
  Polynomial.coeff_zero_eq_eval_zero P ▸ hP.coeff_zero_ne_zero hP0

/-- Every nonzero reciprocal polynomial does not vanish at `0 : ℂ`. -/
theorem IsReciprocal.aeval_zero_ne_zero {P : ℝ[X]} (hP : IsReciprocal P) (hP0 : P ≠ 0) :
    Polynomial.aeval (0 : ℂ) P ≠ 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, map_ne_zero]
  exact hP.coeff_zero_ne_zero hP0

/-- Root-inversion symmetry over `ℂ`: if `z ≠ 0` is a root of a reciprocal polynomial `P`, then
`z⁻¹` is also a root of `P`. -/
theorem IsReciprocal.aeval_inv_eq_zero {P : ℝ[X]} (hP : IsReciprocal P) {z : ℂ} (hz : z ≠ 0)
    (hroot : Polynomial.aeval z P = 0) : Polynomial.aeval z⁻¹ P = 0 := by
  have hpow : z ^ P.natDegree ≠ 0 := pow_ne_zero _ hz
  rcases hP with hsym | hanti
  · exact (mul_eq_zero.mp
      ((isSelfReciprocal_aeval_eq_pow_mul_aeval_inv hsym hz).symm.trans hroot)).resolve_left hpow
  · exact (mul_eq_zero.mp ((hanti.aeval_eq_neg_pow_mul_aeval_inv hz).symm.trans hroot)).resolve_left
      (neg_ne_zero.mpr hpow)

/-- For a reciprocal polynomial `P` and `z ≠ 0`, `z⁻¹` is a complex root of `P` if and only if `z`
is a complex root of `P`. -/
theorem IsReciprocal.aeval_inv_eq_zero_iff {P : ℝ[X]} (hP : IsReciprocal P) {z : ℂ}
    (hz : z ≠ 0) : Polynomial.aeval z⁻¹ P = 0 ↔ Polynomial.aeval z P = 0 :=
  ⟨fun h ↦ inv_inv z ▸ hP.aeval_inv_eq_zero (inv_ne_zero hz) h, hP.aeval_inv_eq_zero hz⟩

/-- Root-inversion symmetry over `ℝ`: if `x ≠ 0` is a real root of a reciprocal polynomial `P`,
then `x⁻¹` is also a real root of `P`. -/
theorem IsReciprocal.eval_inv_eq_zero {P : ℝ[X]} (hP : IsReciprocal P) {x : ℝ} (hx : x ≠ 0)
    (hroot : P.eval x = 0) : P.eval x⁻¹ = 0 := by
  rcases hP with hsym | hanti
  · exact (hsym.eval_inv_eq_zero_iff hx).mp hroot
  · have hpow : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx
    exact (mul_eq_zero.mp ((hanti.eval_eq_neg_pow_mul_eval_inv hx).symm.trans hroot)).resolve_left
      (neg_ne_zero.mpr hpow)

/-- Every antisymmetric reciprocal polynomial vanishes at `1`. -/
theorem IsAntisymmetricReciprocal.eval_one {P : ℝ[X]} (hP : IsAntisymmetricReciprocal P) :
    P.eval 1 = 0 := by
  have h := hP.eval_eq_neg_pow_mul_eval_inv one_ne_zero
  rw [one_pow, inv_one] at h; linarith

/-- Every antisymmetric reciprocal polynomial vanishes at `1 : ℂ`. -/
theorem IsAntisymmetricReciprocal.aeval_one {P : ℝ[X]} (hP : IsAntisymmetricReciprocal P) :
    Polynomial.aeval (1 : ℂ) P = 0 := by
  have h := hP.aeval_eq_neg_pow_mul_aeval_inv one_ne_zero
  rw [one_pow, inv_one] at h
  linear_combination h / 2

/-- Every even-degree antisymmetric reciprocal polynomial vanishes at `-1`. -/
theorem IsAntisymmetricReciprocal.eval_neg_one_of_even {P : ℝ[X]}
    (hP : IsAntisymmetricReciprocal P) (heven : Even P.natDegree) : P.eval (-1) = 0 := by
  have h := hP.eval_eq_neg_pow_mul_eval_inv (by norm_num : (-1 : ℝ) ≠ 0)
  rw [heven.neg_one_pow, inv_neg, inv_one] at h; linarith

/-- Antisymmetric reciprocal polynomials are closed under negation. -/
theorem IsAntisymmetricReciprocal.neg {P : ℝ[X]} (hP : IsAntisymmetricReciprocal P) :
    IsAntisymmetricReciprocal (-P) := by
  rw [isAntisymmetricReciprocal_iff, Polynomial.reverse_neg, hP.reverse_eq]

/-- Reciprocal polynomials are closed under negation. -/
theorem IsReciprocal.neg {P : ℝ[X]} (hP : IsReciprocal P) : IsReciprocal (-P) :=
  hP.elim (fun h ↦ isReciprocal_of_isSelfReciprocal h.neg) (fun h ↦ h.neg.isReciprocal)

/-- The product of two antisymmetric reciprocal polynomials is self-reciprocal. -/
theorem IsAntisymmetricReciprocal.mul_antisymm {P Q : ℝ[X]} (hP : IsAntisymmetricReciprocal P)
    (hQ : IsAntisymmetricReciprocal Q) : Polynomial.IsSelfReciprocal (P * Q) := by
  rw [Polynomial.isSelfReciprocal_iff, Polynomial.reverse_mul_of_domain, hP.reverse_eq,
    hQ.reverse_eq, neg_mul_neg]

/-- The product of a self-reciprocal and an antisymmetric reciprocal polynomial is antisymmetric
reciprocal. -/
theorem isAntisymmetricReciprocal_mul_of_isSelfReciprocal {P Q : ℝ[X]} (hP : P.IsSelfReciprocal)
    (hQ : IsAntisymmetricReciprocal Q) : IsAntisymmetricReciprocal (P * Q) := by
  rw [isAntisymmetricReciprocal_iff, Polynomial.reverse_mul_of_domain, hP.reverse_eq,
    hQ.reverse_eq, mul_neg]

/-- The product of an antisymmetric and a self-reciprocal polynomial is antisymmetric reciprocal. -/
theorem IsAntisymmetricReciprocal.mul_isSelfReciprocal {P Q : ℝ[X]}
    (hP : IsAntisymmetricReciprocal P) (hQ : Q.IsSelfReciprocal) :
    IsAntisymmetricReciprocal (P * Q) := by
  rw [isAntisymmetricReciprocal_iff, Polynomial.reverse_mul_of_domain, hP.reverse_eq,
    hQ.reverse_eq, neg_mul]

/-- Reciprocal polynomials are closed under multiplication. -/
theorem IsReciprocal.mul {P Q : ℝ[X]} (hP : IsReciprocal P) (hQ : IsReciprocal Q) :
    IsReciprocal (P * Q) := by
  rcases hP with hPs | hPa <;> rcases hQ with hQs | hQa
  · exact isReciprocal_of_isSelfReciprocal (hPs.mul hQs)
  · exact (isAntisymmetricReciprocal_mul_of_isSelfReciprocal hPs hQa).isReciprocal
  · exact (hPa.mul_isSelfReciprocal hQs).isReciprocal
  · exact isReciprocal_of_isSelfReciprocal (hPa.mul_antisymm hQa)

/-- Reciprocal polynomials are closed under natural powers. -/
theorem IsReciprocal.pow {P : ℝ[X]} (hP : IsReciprocal P) (k : ℕ) : IsReciprocal (P ^ k) := by
  induction k with
  | zero => left; rw [pow_zero]; exact Polynomial.isSelfReciprocal_one
  | succ k ih => rw [pow_succ]; exact ih.mul hP

/-- Benchmark witness: `1 - X : ℝ[X]` is antisymmetric reciprocal. -/
theorem isAntisymmetricReciprocal_one_sub_X : IsAntisymmetricReciprocal (1 - Polynomial.X) := by
  have h := Polynomial.reverse_X_pow_sub_C 1 (1 : ℝ)
  rw [pow_one, Polynomial.C_1, one_mul] at h
  rw [isAntisymmetricReciprocal_iff, show (1 - Polynomial.X : ℝ[X]) = -(Polynomial.X - 1) by ring,
    Polynomial.reverse_neg, h]; ring

/-- Benchmark witness: `1 - X ^ 2 : ℝ[X]` is antisymmetric reciprocal. -/
theorem isAntisymmetricReciprocal_one_sub_X_sq :
    IsAntisymmetricReciprocal (1 - Polynomial.X ^ 2) := by
  have h := Polynomial.reverse_X_pow_sub_C 2 (1 : ℝ)
  rw [Polynomial.C_1, one_mul] at h
  rw [isAntisymmetricReciprocal_iff,
    show (1 - Polynomial.X ^ 2 : ℝ[X]) = -(Polynomial.X ^ 2 - 1) by ring,
    Polynomial.reverse_neg, h]; ring

/-- Negative benchmark witness: `X + 2 : ℝ[X]` is not reciprocal. -/
theorem not_isReciprocal_X_add_two : ¬ IsReciprocal (Polynomial.X + 2) := by
  intro h
  have heq : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C 2 := by
    rw [Polynomial.C_ofNat]
  have hc0 : (Polynomial.X + 2 : ℝ[X]).coeff 0 = 2 := by simp [heq]
  have hlc : (Polynomial.X + 2 : ℝ[X]).leadingCoeff = 1 := by
    rw [heq]; exact (Polynomial.monic_X_add_C (2 : ℝ)).leadingCoeff
  rcases h with hsym | hanti
  · linarith [hsym.coeff_zero_eq_leadingCoeff]
  · linarith [hanti.coeff_zero_eq_neg_leadingCoeff]

/-! ### Section 2: Unit-Circle Root Predicate and Closed-Disk Bridges -/

/-- A real polynomial `P : ℝ[X]` has *all roots on the unit circle* if every complex root `z : ℂ`
of `P` satisfies `‖z‖ = 1`. -/
def AllRootsOnUnitCircle (P : ℝ[X]) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = 1

/-- Definitional unfolding of `AllRootsOnUnitCircle`. -/
theorem allRootsOnUnitCircle_def (P : ℝ[X]) :
    AllRootsOnUnitCircle P ↔ ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = 1 := Iff.rfl

@[simp, grind =]
theorem allRootsOnUnitCircle_iff {P : ℝ[X]} :
    AllRootsOnUnitCircle P ↔ ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = 1 := Iff.rfl

/-- Any polynomial with all roots on the unit circle is nonzero. -/
theorem AllRootsOnUnitCircle.ne_zero {P : ℝ[X]} (hP : AllRootsOnUnitCircle P) : P ≠ 0 := by
  rintro rfl; have h := hP 0 (by simp); norm_num at h

/-- Having all roots on the unit circle implies `P.HasRootsInClosedUnitDisk`. -/
theorem AllRootsOnUnitCircle.hasRootsInClosedUnitDisk {P : ℝ[X]} (hP : AllRootsOnUnitCircle P) :
    P.HasRootsInClosedUnitDisk := fun z hz ↦ (hP z hz).le

/-- Characterization of `AllRootsOnUnitCircle P` via `Polynomial.IsRoot` on
`P.map (algebraMap ℝ ℂ)`. -/
theorem allRootsOnUnitCircle_iff_isRoot_map {P : ℝ[X]} :
    AllRootsOnUnitCircle P ↔ ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1 := by
  simp only [allRootsOnUnitCircle_iff, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

/-- Characterization of `AllRootsOnUnitCircle P` via `P.rootSet ℂ` when `P ≠ 0`. -/
theorem allRootsOnUnitCircle_iff_rootSet {P : ℝ[X]} (hP : P ≠ 0) :
    AllRootsOnUnitCircle P ↔ ∀ z ∈ P.rootSet ℂ, ‖z‖ = 1 := by
  simp only [allRootsOnUnitCircle_iff, Polynomial.mem_rootSet_of_ne hP]

/-- `AllRootsOnUnitCircle` is closed under multiplication. -/
theorem AllRootsOnUnitCircle.mul {P Q : ℝ[X]} (hP : AllRootsOnUnitCircle P)
    (hQ : AllRootsOnUnitCircle Q) : AllRootsOnUnitCircle (P * Q) :=
  fun z hz ↦ (mul_eq_zero.mp (map_mul (Polynomial.aeval z) P Q ▸ hz)).elim (hP z) (hQ z)

/-- `AllRootsOnUnitCircle` is closed under natural powers. -/
theorem AllRootsOnUnitCircle.pow {P : ℝ[X]} (hP : AllRootsOnUnitCircle P) (k : ℕ) :
    AllRootsOnUnitCircle (P ^ k) := by
  induction k with
  | zero => intro z hz; simp at hz
  | succ k ih => rw [pow_succ]; exact ih.mul hP

/-- `AllRootsOnUnitCircle` is preserved under multiplication by a nonzero real constant. -/
theorem AllRootsOnUnitCircle.C_mul {P : ℝ[X]} {c : ℝ} (hc : c ≠ 0)
    (hP : AllRootsOnUnitCircle P) : AllRootsOnUnitCircle (Polynomial.C c * P) := by
  intro z hz
  rw [map_mul, Polynomial.aeval_C, mul_eq_zero] at hz
  exact hP z (hz.resolve_left ((map_ne_zero (algebraMap ℝ ℂ)).mpr hc))

/-- All roots of `(1 - X) ^ k : ℝ[X]` lie on the unit circle. -/
theorem allRootsOnUnitCircle_one_sub_X_pow (k : ℕ) :
    AllRootsOnUnitCircle ((1 - Polynomial.X) ^ k) := by
  refine AllRootsOnUnitCircle.pow (fun z hz ↦ ?_) k
  rw [map_sub, map_one, Polynomial.aeval_X, sub_eq_zero] at hz
  rw [← hz, norm_one]

/-- All roots of `(1 + X) ^ k : ℝ[X]` lie on the unit circle. -/
theorem allRootsOnUnitCircle_one_add_X_pow (k : ℕ) :
    AllRootsOnUnitCircle ((1 + Polynomial.X) ^ k) := by
  refine AllRootsOnUnitCircle.pow (fun z hz ↦ ?_) k
  rw [map_add, map_one, Polynomial.aeval_X] at hz
  rw [show z = -1 by linear_combination hz, norm_neg, norm_one]

/-- For `|b| ≤ 1`, all complex roots of the reciprocal quadratic `X ^ 2 + C (2 * b) * X + 1` lie
on the unit circle. -/
theorem allRootsOnUnitCircle_quadratic {b : ℝ} (hb : |b| ≤ 1) :
    AllRootsOnUnitCircle (Polynomial.X ^ 2 + Polynomial.C (2 * b) * Polynomial.X + 1) := by
  intro z hz
  have hbsq : b ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg b) hb 2
    rwa [sq_abs, one_pow] at h1
  let s : ℝ := Real.sqrt (1 - b ^ 2)
  have hsq : b ^ 2 + s ^ 2 = 1 := by linarith [Real.sq_sqrt (sub_nonneg.mpr hbsq)]
  have hz' : z ^ 2 + 2 * (b : ℂ) * z + 1 = 0 := by
    simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_assoc] using hz
  have hfac :
      (z - (-(b : ℂ) + (s : ℂ) * Complex.I)) * (z - (-(b : ℂ) - (s : ℂ) * Complex.I)) = 0 := by
    have hsqC : (b : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
    calc (z - (-(b : ℂ) + (s : ℂ) * Complex.I)) * (z - (-(b : ℂ) - (s : ℂ) * Complex.I))
      _ = z ^ 2 + 2 * (b : ℂ) * z + ((b : ℂ) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = z ^ 2 + 2 * (b : ℂ) * z + ((b : ℂ) ^ 2 + (s : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = 0 := by rw [hsqC, hz']
  have hnsq : Complex.normSq z = 1 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]; simp [Complex.normSq_apply]; nlinarith [hsq]
    · rw [sub_eq_zero.mp h2]; simp [Complex.normSq_apply]; nlinarith [hsq]
  rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq, hnsq]

/-- All complex roots of `X ^ 2 + C (2 * b) * X + 1` lie on the unit circle if and only if
`|b| ≤ 1`. -/
theorem allRootsOnUnitCircle_quadratic_iff {b : ℝ} :
    AllRootsOnUnitCircle (Polynomial.X ^ 2 + Polynomial.C (2 * b) * Polynomial.X + 1) ↔
      |b| ≤ 1 := by
  refine ⟨fun h ↦ ?_, allRootsOnUnitCircle_quadratic⟩
  by_contra hgt
  rw [not_le] at hgt
  have hd0 : 0 < b ^ 2 - 1 := by
    have h1 := pow_lt_pow_left₀ hgt zero_le_one (by decide : 2 ≠ 0)
    rw [one_pow, sq_abs] at h1; exact sub_pos.mpr h1
  let s : ℝ := Real.sqrt (b ^ 2 - 1)
  have hssq : s ^ 2 = b ^ 2 - 1 := Real.sq_sqrt hd0.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hd0
  let r : ℝ := if 0 ≤ b then -b - s else -b + s
  have hr_root : Polynomial.aeval (r : ℂ)
      (Polynomial.X ^ 2 + Polynomial.C (2 * b) * Polynomial.X + 1) = 0 := by
    have hreal : r ^ 2 + 2 * b * r + 1 = 0 := by dsimp only [r]; split_ifs <;> nlinarith [hssq]
    have hC : (r : ℂ) ^ 2 + 2 * (b : ℂ) * (r : ℂ) + 1 = 0 := by exact_mod_cast hreal
    simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_assoc] using hC
  have hr_norm : |r| = 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using h (r : ℂ) hr_root
  dsimp only [r] at hr_norm
  split_ifs at hr_norm with hb0
  · rw [abs_of_nonneg hb0] at hgt; rw [abs_of_neg (by linarith)] at hr_norm; linarith
  · rw [abs_of_neg (not_le.mp hb0)] at hgt; rw [abs_of_pos (by linarith)] at hr_norm; linarith

/-- For any nonzero reciprocal polynomial `P : ℝ[X]`, all complex roots lie in the closed unit
disk (`P.HasRootsInClosedUnitDisk`) if and only if all complex roots lie on the unit circle. -/
theorem IsReciprocal.hasRootsInClosedUnitDisk_iff_allRootsOnUnitCircle {P : ℝ[X]}
    (hP : IsReciprocal P) (hP0 : P ≠ 0) :
    P.HasRootsInClosedUnitDisk ↔ AllRootsOnUnitCircle P := by
  refine ⟨fun hDisk z hz ↦ ?_, AllRootsOnUnitCircle.hasRootsInClosedUnitDisk⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hP.aeval_zero_ne_zero hP0 (h0 ▸ hz)
  have hinv_le : ‖z‖⁻¹ ≤ 1 := norm_inv z ▸ hDisk z⁻¹ (hP.aeval_inv_eq_zero hz0 hz)
  have hge : 1 ≤ ‖z‖ := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg z)
    rwa [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), mul_one] at hmul
  exact le_antisymm (hDisk z hz) hge

/-! ### Section 3: Dominant-Leading-Term Closed-Unit-Disk Root Bound -/

/-- Dominant-leading-term closed-unit-disk root bound: if a real polynomial `Q : ℝ[X]` of degree
`1 ≤ Q.natDegree` satisfies `∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| ≤ |Q.leadingCoeff|`, then
all complex roots of `Q` lie in the closed unit disk `‖z‖ ≤ 1`. -/
theorem hasRootsInClosedUnitDisk_of_sum_abs_coeff_le {Q : ℝ[X]} (hdeg : 1 ≤ Q.natDegree)
    (hsum : ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| ≤ |Q.leadingCoeff|) :
    Q.HasRootsInClosedUnitDisk := by
  intro z hz
  by_contra hgt
  rw [not_le] at hgt
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hdeg
  have hlc_pos : 0 < |Q.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  have hexp : -(Q.leadingCoeff : ℂ) * z ^ Q.natDegree =
      ∑ k ∈ Finset.range Q.natDegree, (Q.coeff k : ℂ) * z ^ k := by
    have h0 : ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k : ℂ) * z ^ k = 0 := by
      simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using hz
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at h0
    linear_combination -h0
  have hnorm_eq : |Q.leadingCoeff| * ‖z‖ ^ Q.natDegree ≤
      ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| * ‖z‖ ^ k := by
    calc |Q.leadingCoeff| * ‖z‖ ^ Q.natDegree
      _ = ‖-(Q.leadingCoeff : ℂ) * z ^ Q.natDegree‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ = ‖∑ k ∈ Finset.range Q.natDegree, (Q.coeff k : ℂ) * z ^ k‖ := by rw [hexp]
      _ ≤ ∑ k ∈ Finset.range Q.natDegree, ‖(Q.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| * ‖z‖ ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hpow_bound : ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| * ‖z‖ ^ k ≤
      |Q.leadingCoeff| * ‖z‖ ^ (Q.natDegree - 1) := by
    calc ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| * ‖z‖ ^ k
      _ ≤ ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k| * ‖z‖ ^ (Q.natDegree - 1) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hgt.le (by rw [Finset.mem_range] at hk; omega)) (abs_nonneg _)
      _ = (∑ k ∈ Finset.range Q.natDegree, |Q.coeff k|) * ‖z‖ ^ (Q.natDegree - 1) := by
          rw [Finset.sum_mul]
      _ ≤ |Q.leadingCoeff| * ‖z‖ ^ (Q.natDegree - 1) :=
          mul_le_mul_of_nonneg_right hsum (pow_nonneg (norm_nonneg z) _)
  have hlt_pow := pow_lt_pow_right₀ hgt (by omega : Q.natDegree - 1 < Q.natDegree)
  linarith [mul_lt_mul_of_pos_left hlt_pow hlc_pos]

/-! ### Section 4: A. Cohn's Unit-Circle Root Criterion -/

private lemma map_conj_map_algebraMap (P : ℝ[X]) :
    (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
  rw [Polynomial.map_map]; congr 1; ext x; exact Complex.conj_ofReal x

private lemma map_conj_multiset_prod_X_sub_C (m : Multiset ℂ) :
    ((m.map (Polynomial.X - Polynomial.C ·)).prod).map (starRingEnd ℂ) =
      (m.map fun r ↦ Polynomial.X - Polynomial.C (starRingEnd ℂ r)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r s ih => simp [ih]

private lemma reverse_multiset_prod_X_sub_C_of_norm_eq_one (m : Multiset ℂ)
    (hm : ∀ r ∈ m, ‖r‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ((m.map (Polynomial.X - Polynomial.C ·)).prod).reverse =
        Polynomial.C u * (m.map fun r ↦ Polynomial.X - Polynomial.C (starRingEnd ℂ r)).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨1, norm_one, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero,
      Polynomial.C_1, one_mul, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
  | cons r s ih =>
    have hr : ‖r‖ = 1 := hm r (Multiset.mem_cons_self r s)
    obtain ⟨u, hu1, hueq⟩ := ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    have hrc : r * starRingEnd ℂ r = 1 := by
      rw [Complex.mul_conj', hr, Complex.ofReal_one, one_pow]
    have hlin : (Polynomial.X - Polynomial.C r).reverse =
        Polynomial.C (-r) * (Polynomial.X - Polynomial.C (starRingEnd ℂ r)) := by
      have h1 := Polynomial.reverse_X_pow_sub_C 1 r
      rw [pow_one] at h1
      rw [h1, mul_sub, ← Polynomial.C_mul, neg_mul, hrc, Polynomial.C_neg, Polynomial.C_neg,
        Polynomial.C_1]
      ring
    refine ⟨-r * u, by rw [norm_mul, norm_neg, hr, hu1, one_mul], ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, hlin,
      hueq, Polynomial.C_mul]; ring

/-- Every real polynomial whose complex roots all lie on the unit circle is reciprocal. -/
theorem AllRootsOnUnitCircle.isReciprocal {P : ℝ[X]} (hP : AllRootsOnUnitCircle P) :
    IsReciprocal P := by
  have hP0 : P ≠ 0 := hP.ne_zero
  let P_C : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hdegC : P_C.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hinj P
  have hlcC : P_C.leadingCoeff = algebraMap ℝ ℂ P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective hinj P
  have hrev_map : P.reverse.map (algebraMap ℝ ℂ) = P_C.reverse := by
    rw [Polynomial.reverse, Polynomial.reverse, ← Polynomial.reflect_map, hdegC]
  have hroots_unit : ∀ r ∈ P_C.roots, ‖r‖ = 1 := fun r hr ↦ hP r <| by
    have hroot : P_C.IsRoot r := (Polynomial.mem_roots (Polynomial.map_ne_zero hP0)).mp hr
    simpa [P_C, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hroot
  obtain ⟨u, hu_norm, hu_rev⟩ := reverse_multiset_prod_X_sub_C_of_norm_eq_one P_C.roots hroots_unit
  have hsplit : P_C = Polynomial.C P_C.leadingCoeff *
      (P_C.roots.map (Polynomial.X - Polynomial.C ·)).prod :=
    (IsAlgClosed.splits P_C).eq_prod_roots
  have hconj_eq : Polynomial.C P_C.leadingCoeff *
      (P_C.roots.map fun r ↦ Polynomial.X - Polynomial.C (starRingEnd ℂ r)).prod = P_C := by
    have hm := congr_arg (Polynomial.map (starRingEnd ℂ)) hsplit
    have hconj_lc : starRingEnd ℂ P_C.leadingCoeff = P_C.leadingCoeff :=
      hlcC ▸ Complex.conj_ofReal P.leadingCoeff
    rw [map_conj_map_algebraMap P, Polynomial.map_mul, Polynomial.map_C, hconj_lc,
      map_conj_multiset_prod_X_sub_C] at hm
    exact hm.symm
  have hPC_rev : P_C.reverse = Polynomial.C u * P_C := by
    calc P_C.reverse
      _ = Polynomial.C P_C.leadingCoeff *
            ((P_C.roots.map (Polynomial.X - Polynomial.C ·)).prod).reverse := by
          conv_lhs => rw [hsplit]
          rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]
      _ = Polynomial.C u * (Polynomial.C P_C.leadingCoeff *
            (P_C.roots.map fun r ↦ Polynomial.X - Polynomial.C (starRingEnd ℂ r)).prod) := by
          rw [hu_rev]; ring
      _ = Polynomial.C u * P_C := by rw [hconj_eq]
  have hcoeff_top : (P.coeff 0 : ℂ) = u * (P.leadingCoeff : ℂ) := by
    have hc := congr_arg (·.coeff P.natDegree) (hrev_map.trans hPC_rev)
    rwa [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self,
      Polynomial.coeff_C_mul, ← hdegC, Polynomial.coeff_natDegree, hlcC] at hc
  have hlcC0 : (P.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hu_real : u = ((P.coeff 0 / P.leadingCoeff : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff hlcC0]; exact hcoeff_top.symm
  have habs : |P.coeff 0 / P.leadingCoeff| = 1 := by
    rw [hu_real, Complex.norm_real, Real.norm_eq_abs] at hu_norm
    exact hu_norm
  rcases abs_eq zero_le_one |>.mp habs with hpos | hneg
  · left; rw [Polynomial.isSelfReciprocal_iff]
    apply Polynomial.map_injective (algebraMap ℝ ℂ) hinj
    rw [hrev_map, hPC_rev, hu_real, hpos, Complex.ofReal_one, Polynomial.C_1, one_mul]
  · right; rw [isAntisymmetricReciprocal_iff]
    apply Polynomial.map_injective (algebraMap ℝ ℂ) hinj
    rw [hrev_map, hPC_rev, hu_real, hneg, Complex.ofReal_neg, Complex.ofReal_one,
      Polynomial.C_neg, Polynomial.C_1, neg_one_mul, Polynomial.map_neg]

private lemma derivative_natDegree_and_ne_zero {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree) :
    P.derivative.natDegree = P.natDegree - 1 ∧ P.derivative ≠ 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  have hcoeff : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega,
      Polynomial.coeff_natDegree]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) (by positivity)
  exact ⟨le_antisymm (Polynomial.natDegree_derivative_le P)
    (Polynomial.le_natDegree_of_ne_zero hcoeff), fun h0 ↦ hcoeff (by simp [h0])⟩

/-- Gauss-Lucas consequence on the unit circle: if `1 ≤ P.natDegree` and all complex roots of `P`
lie on the unit circle, then all complex roots of `P.derivative` lie in the closed unit disk. -/
theorem AllRootsOnUnitCircle.derivative_hasRootsInClosedUnitDisk {P : ℝ[X]}
    (hdeg : 1 ≤ P.natDegree) (hP : AllRootsOnUnitCircle P) :
    P.derivative.HasRootsInClosedUnitDisk := by
  intro z hz
  let P_C : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hdeg_pos : 0 < P_C.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; omega
  have hDmap : P_C.derivative = P.derivative.map (algebraMap ℝ ℂ) :=
    Polynomial.derivative_map P (algebraMap ℝ ℂ)
  have hz_mem : z ∈ P_C.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hDmap ▸ Polynomial.map_ne_zero (derivative_natDegree_and_ne_zero hdeg).2, ?_⟩
    rwa [Polynomial.coe_aeval_eq_eval, hDmap, Polynomial.eval_map_algebraMap]
  have hsub : P_C.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun w hw ↦ by
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval, Polynomial.eval_map_algebraMap] at hw
    simpa [Metric.mem_closedBall, dist_zero_right] using (hP w hw.2).le
  simpa [Metric.mem_closedBall, dist_zero_right] using
    (convexHull_min hsub (convex_closedBall (0 : ℂ) 1))
      (Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg_pos hz_mem)

private lemma reciprocal_euler_derivative_identity {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree)
    {ε : ℝ} (hε : P.reverse = Polynomial.C ε * P) (hε_sq : ε * ε = 1) :
    Polynomial.C (P.natDegree : ℝ) * P =
      Polynomial.X * P.derivative +
        Polynomial.C ε * P.derivative.reflect (P.natDegree - 1) := by
  let N := P.natDegree
  have hXD : ∀ k : ℕ, (Polynomial.X * P.derivative).coeff k = (k : ℝ) * P.coeff k := by
    rintro (_ | m); · simp
    rw [mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_derivative]; push_cast; ring
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, hXD k, Polynomial.coeff_C_mul,
    Polynomial.coeff_reflect]
  by_cases hk1 : k ≤ N - 1
  · have hkN : k ≤ N := by omega
    have hcoeff_rev : P.coeff (N - k) = ε * P.coeff k := by
      simpa [N, Polynomial.coeff_reverse, Polynomial.revAt_le hkN, Polynomial.coeff_C_mul] using
        congr_arg (·.coeff k) hε
    have hcast : (((N - 1 - k : ℕ) : ℝ) + 1) = (N : ℝ) - (k : ℝ) := by
      have hsub : (N - 1 - k : ℕ) + 1 = N - k := by omega
      have h1 : (((N - 1 - k : ℕ) + 1 : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) := by rw [hsub]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkN] at h1
      exact h1
    rw [Polynomial.revAt_le hk1, Polynomial.coeff_derivative,
      show N - 1 - k + 1 = N - k by omega, hcoeff_rev, hcast]
    change (N : ℝ) * P.coeff k = (k : ℝ) * P.coeff k + ε * (ε * P.coeff k * ((N : ℝ) - (k : ℝ)))
    calc (N : ℝ) * P.coeff k
      _ = (k : ℝ) * P.coeff k + ((N : ℝ) - (k : ℝ)) * ((ε * ε) * P.coeff k) := by rw [hε_sq]; ring
      _ = (k : ℝ) * P.coeff k + ε * (ε * P.coeff k * ((N : ℝ) - (k : ℝ))) := by ring
  · rw [Polynomial.revAt_eq_self_of_lt (not_le.mp hk1), Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N < k + 1), zero_mul, mul_zero, add_zero]
    rcases eq_or_lt_of_le (by omega : N ≤ k) with rfl | hkgt
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt, mul_zero, mul_zero]

private lemma norm_one_sub_conj_mul_le_norm_sub {z ζ : ℂ} (hz : 1 ≤ ‖z‖) (hζ : ‖ζ‖ ≤ 1) :
    ‖1 - starRingEnd ℂ ζ * z‖ ≤ ‖z - ζ‖ := by
  have hdiff : ‖z - ζ‖ ^ 2 - ‖1 - starRingEnd ℂ ζ * z‖ ^ 2 =
      (‖z‖ ^ 2 - 1) * (1 - ‖ζ‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]; ring
  have hge0 : 0 ≤ (‖z‖ ^ 2 - 1) * (1 - ‖ζ‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg ζ])
  nlinarith [norm_nonneg (1 - starRingEnd ℂ ζ * z), norm_nonneg (z - ζ)]

private lemma pow_card_mul_multiset_prod_inv_sub (m : Multiset ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ m.card * (m.map (z⁻¹ - ·)).prod = (m.map fun ζ ↦ 1 - ζ * z).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons ζ s ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    calc z * z ^ s.card * ((z⁻¹ - ζ) * (s.map (z⁻¹ - ·)).prod)
      _ = (z * (z⁻¹ - ζ)) * (z ^ s.card * (s.map (z⁻¹ - ·)).prod) := by ring
      _ = (1 - ζ * z) * (s.map fun ξ ↦ 1 - ξ * z).prod := by
          rw [ih, mul_sub, mul_inv_cancel₀ hz, mul_comm z ζ]

private lemma norm_multiset_prod_one_sub_conj_mul_le (m : Multiset ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hm : ∀ ζ ∈ m, ‖ζ‖ ≤ 1) :
    ‖(m.map fun ζ ↦ 1 - starRingEnd ℂ ζ * z).prod‖ ≤ ‖(m.map (z - ·)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons ζ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (norm_one_sub_conj_mul_le_norm_sub hz (hm ζ (Multiset.mem_cons_self ζ s)))
      (ih fun ξ hξ ↦ hm ξ (Multiset.mem_cons_of_mem hξ)) (norm_nonneg _) (norm_nonneg _)

private lemma norm_aeval_reflect_derivative_le {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree)
    (hD : P.derivative.HasRootsInClosedUnitDisk) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖Polynomial.aeval z (P.derivative.reflect (P.natDegree - 1))‖ ≤
      ‖Polynomial.aeval z P.derivative‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨hdegD, hD0⟩ := derivative_natDegree_and_ne_zero hdeg
  let D_C : ℂ[X] := P.derivative.map (algebraMap ℝ ℂ)
  have hsplit : D_C.Splits := IsAlgClosed.splits D_C
  have hcard : D_C.roots.card = P.natDegree - 1 := by
    rw [← hsplit.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdegD]
  have hconj_roots : D_C.roots.map (starRingEnd ℂ) = D_C.roots := by
    have hmap := hsplit.roots_map_of_injective (RingHom.injective (starRingEnd ℂ))
    rw [map_conj_map_algebraMap] at hmap
    exact hmap.symm
  have hroots_disk : ∀ ζ ∈ D_C.roots, ‖ζ‖ ≤ 1 := fun ζ hζ ↦ hD ζ <| by
    have hroot : D_C.IsRoot ζ := (Polynomial.mem_roots (Polynomial.map_ne_zero hD0)).mp hζ
    simpa [D_C, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hroot
  have hrefl : Polynomial.aeval z (P.derivative.reflect (P.natDegree - 1)) =
      D_C.leadingCoeff * (D_C.roots.map fun ζ ↦ 1 - starRingEnd ℂ ζ * z).prod := by
    have hev := eval₂_reflect_eq_pow_mul_eval₂_inv (algebraMap ℝ ℂ) P.derivative
      (Polynomial.natDegree_derivative_le P) hz0
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_def,
      ← Polynomial.eval_map_algebraMap P.derivative z⁻¹] at hev
    change Polynomial.aeval z (P.derivative.reflect (P.natDegree - 1)) =
      z ^ (P.natDegree - 1) * D_C.eval z⁻¹ at hev
    rw [hsplit.eval_eq_prod_roots] at hev
    calc Polynomial.aeval z (P.derivative.reflect (P.natDegree - 1))
      _ = D_C.leadingCoeff * (z ^ D_C.roots.card * (D_C.roots.map (z⁻¹ - ·)).prod) := by
          rw [hev, ← hcard]; ring
      _ = D_C.leadingCoeff * (D_C.roots.map fun ζ ↦ 1 - ζ * z).prod := by
          rw [pow_card_mul_multiset_prod_inv_sub D_C.roots hz0]
      _ = D_C.leadingCoeff *
            ((D_C.roots.map (starRingEnd ℂ)).map fun ζ ↦ 1 - ζ * z).prod := by
          conv_lhs => rw [← hconj_roots]
      _ = D_C.leadingCoeff * (D_C.roots.map fun ζ ↦ 1 - starRingEnd ℂ ζ * z).prod := by
          rw [Multiset.map_map]; rfl
  have hDev : Polynomial.aeval z P.derivative =
      D_C.leadingCoeff * (D_C.roots.map (z - ·)).prod := by
    rw [← Polynomial.eval_map_algebraMap]
    exact hsplit.eval_eq_prod_roots z
  rw [hrefl, hDev, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_multiset_prod_one_sub_conj_mul_le D_C.roots hz.le
    hroots_disk) (norm_nonneg _)

/-- **A. Cohn's Criterion (1922)**: for a real polynomial `P : ℝ[X]` with `1 ≤ P.natDegree`, all
complex roots of `P` lie on the unit circle if and only if `P` is reciprocal and all complex roots
of `P.derivative` lie in the closed unit disk. -/
theorem allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk {P : ℝ[X]}
    (hdeg : 1 ≤ P.natDegree) :
    AllRootsOnUnitCircle P ↔ IsReciprocal P ∧ P.derivative.HasRootsInClosedUnitDisk := by
  refine ⟨fun hP ↦ ⟨hP.isReciprocal, hP.derivative_hasRootsInClosedUnitDisk hdeg⟩, ?_⟩
  rintro ⟨hRec, hD⟩
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  rw [← hRec.hasRootsInClosedUnitDisk_iff_allRootsOnUnitCircle hP0]
  obtain ⟨ε, hε, hε_sq, hε_abs⟩ :
      ∃ ε : ℝ, P.reverse = Polynomial.C ε * P ∧ ε * ε = 1 ∧ |ε| = 1 := by
    rcases hRec with hsym | hanti
    · exact ⟨1, by rw [Polynomial.C_1, one_mul]; exact hsym.reverse_eq, by norm_num, abs_one⟩
    · exact ⟨-1, by rw [Polynomial.C_neg, Polynomial.C_1, neg_one_mul]; exact hanti.reverse_eq,
        by norm_num, by norm_num⟩
  have heuler := reciprocal_euler_derivative_identity hdeg hε hε_sq
  intro z hz
  by_contra hgt
  rw [not_le] at hgt
  have hDz_pos : 0 < ‖Polynomial.aeval z P.derivative‖ :=
    norm_pos_iff.mpr fun h0 ↦ hgt.not_ge (hD z h0)
  have hnorm_eps : ‖algebraMap ℝ ℂ ε‖ = 1 := by
    change ‖(ε : ℂ)‖ = 1; rw [Complex.norm_real, Real.norm_eq_abs, hε_abs]
  have hstrict :
      ‖Polynomial.aeval z (Polynomial.C ε * P.derivative.reflect (P.natDegree - 1))‖ <
        ‖Polynomial.aeval z (Polynomial.X * P.derivative)‖ := by
    rw [map_mul, Polynomial.aeval_C, norm_mul, hnorm_eps, one_mul, map_mul, Polynomial.aeval_X,
      norm_mul]
    have hmul := mul_lt_mul_of_pos_right hgt hDz_pos
    rw [one_mul] at hmul
    exact (norm_aeval_reflect_derivative_le hdeg hD hgt).trans_lt hmul
  have hsum0 :
      Polynomial.aeval z (Polynomial.X * P.derivative) +
        Polynomial.aeval z (Polynomial.C ε * P.derivative.reflect (P.natDegree - 1)) = 0 := by
    rw [← map_add, ← heuler, map_mul, hz, mul_zero]
  have heq_norm :
      ‖Polynomial.aeval z (Polynomial.X * P.derivative)‖ =
        ‖Polynomial.aeval z (Polynomial.C ε * P.derivative.reflect (P.natDegree - 1))‖ := by
    rw [add_eq_zero_iff_eq_neg.mp hsum0, norm_neg]
  linarith

/-- Sum-form statement of **A. Cohn's Criterion**: for `1 ≤ N`, `a : ℕ → ℝ` with `a 0 ≠ 0`, and
`P = ∑ j ∈ Finset.range (N + 1), C (a j) * X ^ (N - j)`, all complex roots of `P` lie on the unit
circle if and only if `P` is reciprocal and all complex roots of `P.derivative` lie in the closed
unit disk. -/
theorem cohn_unit_circle_criterion_sum {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) :
    let P : ℝ[X] := ∑ j ∈ Finset.range (N + 1), Polynomial.C (a j) * Polynomial.X ^ (N - j)
    AllRootsOnUnitCircle P ↔ IsReciprocal P ∧ P.derivative.HasRootsInClosedUnitDisk := by
  intro P
  have hdeg : P.natDegree = N := by
    refine le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (a j) (N - j)).trans (Nat.sub_le N j)) ?_
    apply Polynomial.le_natDegree_of_ne_zero
    change (∑ j ∈ Finset.range (N + 1), Polynomial.C (a j) * Polynomial.X ^ (N - j)).coeff N ≠ 0
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simpa using ha0
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega : ¬ N = N - j), mul_zero]
    · simp
  exact allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk (by omega)

/-! ### Section 5: Canonical Antisymmetric Reciprocal Carrier and Introductory Quadrinomials -/

/-- The antisymmetric reciprocal polynomial family
$P(z) = \sum_{j=0}^{s} (-1)^j \gamma_j (z^j - z^{N + s + 1 - j})$ over `ℝ`. -/
def antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (s + 1),
    Polynomial.C ((-1 : ℝ) ^ j * γ j) * (Polynomial.X ^ j - Polynomial.X ^ (N + s + 1 - j))

/-- Definitional unfolding of `antisymmetricReciprocalPoly`. -/
theorem antisymmetricReciprocalPoly_def (N s : ℕ) (γ : ℕ → ℝ) :
    antisymmetricReciprocalPoly N s γ =
      ∑ j ∈ Finset.range (s + 1),
        Polynomial.C ((-1 : ℝ) ^ j * γ j) *
          (Polynomial.X ^ j - Polynomial.X ^ (N + s + 1 - j)) := rfl

/-- The coefficient-space specialization of `antisymmetricReciprocalPoly` parameterized by a vector
`γ : Fin s → ℝ` for `j = 1, …, s` with normalized leading pair `γ₀ = 1`. -/
def coeffSpacePoly (N s : ℕ) (γ : Fin s → ℝ) : ℝ[X] :=
  antisymmetricReciprocalPoly N s fun j ↦
    if j = 0 then 1 else if hj : j - 1 < s then γ ⟨j - 1, hj⟩ else 0

/-- Definitional unfolding of `coeffSpacePoly`. -/
theorem coeffSpacePoly_def (N s : ℕ) (γ : Fin s → ℝ) :
    coeffSpacePoly N s γ =
      antisymmetricReciprocalPoly N s fun j ↦
        if j = 0 then 1 else if hj : j - 1 < s then γ ⟨j - 1, hj⟩ else 0 := rfl

/-- Real evaluation formula for `antisymmetricReciprocalPoly N s γ`. -/
theorem eval_antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) (x : ℝ) :
    (antisymmetricReciprocalPoly N s γ).eval x =
      ∑ j ∈ Finset.range (s + 1), (-1 : ℝ) ^ j * γ j * (x ^ j - x ^ (N + s + 1 - j)) := by
  rw [antisymmetricReciprocalPoly_def, eval_finset_sum_real]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Complex evaluation formula for `antisymmetricReciprocalPoly N s γ`. -/
theorem aeval_antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) (z : ℂ) :
    Polynomial.aeval z (antisymmetricReciprocalPoly N s γ) =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : ℂ) ^ j * (γ j : ℂ) * (z ^ j - z ^ (N + s + 1 - j)) := by
  simp [antisymmetricReciprocalPoly, map_sum]

private lemma coeff_antisymmetric_term (N s j k : ℕ) (γ : ℕ → ℝ) :
    (Polynomial.C ((-1 : ℝ) ^ j * γ j) *
      (Polynomial.X ^ j - Polynomial.X ^ (N + s + 1 - j))).coeff k =
      ((-1 : ℝ) ^ j * γ j) *
        ((if k = j then 1 else 0) - (if k = N + s + 1 - j then 1 else 0)) := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]

/-- Lower-half coefficient formula for `antisymmetricReciprocalPoly N s γ` (`s ≤ N`, `j ≤ s`). -/
theorem coeff_antisymmetricReciprocalPoly_low {N s j : ℕ} (hs : s ≤ N) (γ : ℕ → ℝ) (hj : j ≤ s) :
    (antisymmetricReciprocalPoly N s γ).coeff j = (-1 : ℝ) ^ j * γ j := by
  rw [antisymmetricReciprocalPoly_def, coeff_finset_sum, Finset.sum_eq_single j]
  · rw [coeff_antisymmetric_term, ite_eq_left rfl, ite_eq_right (by omega), sub_zero, mul_one]
  · intro i hi hij
    rw [Finset.mem_range] at hi
    rw [coeff_antisymmetric_term, ite_eq_right hij.symm, ite_eq_right (by omega), sub_zero,
      mul_zero]
  · intro hj'; rw [Finset.mem_range] at hj'; omega

/-- Upper-half coefficient formula for `antisymmetricReciprocalPoly N s γ` (`s ≤ N`, `j ≤ s`). -/
theorem coeff_antisymmetricReciprocalPoly_high {N s j : ℕ} (hs : s ≤ N) (γ : ℕ → ℝ) (hj : j ≤ s) :
    (antisymmetricReciprocalPoly N s γ).coeff (N + s + 1 - j) = -((-1 : ℝ) ^ j * γ j) := by
  rw [antisymmetricReciprocalPoly_def, coeff_finset_sum, Finset.sum_eq_single j]
  · rw [coeff_antisymmetric_term, ite_eq_right (by omega), ite_eq_left rfl, zero_sub, mul_neg_one]
  · intro i hi hij
    rw [Finset.mem_range] at hi
    rw [coeff_antisymmetric_term, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero,
      mul_zero]
  · intro hj'; rw [Finset.mem_range] at hj'; omega

/-- Middle-gap vanishing of coefficients of `antisymmetricReciprocalPoly N s γ`
(`s < k < N + 1`). -/
theorem coeff_antisymmetricReciprocalPoly_mid {N s k : ℕ} (γ : ℕ → ℝ) (hk1 : s < k)
    (hk2 : k < N + 1) : (antisymmetricReciprocalPoly N s γ).coeff k = 0 := by
  rw [antisymmetricReciprocalPoly_def, coeff_finset_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [coeff_antisymmetric_term, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero,
    mul_zero]

/-- Coefficients of `antisymmetricReciprocalPoly N s γ` vanish above degree `N + s + 1`. -/
theorem coeff_antisymmetricReciprocalPoly_gt {N s k : ℕ} (γ : ℕ → ℝ) (hk : N + s + 1 < k) :
    (antisymmetricReciprocalPoly N s γ).coeff k = 0 := by
  rw [antisymmetricReciprocalPoly_def, coeff_finset_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [coeff_antisymmetric_term, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero,
    mul_zero]

/-- Complete piecewise coefficient formula for `antisymmetricReciprocalPoly N s γ` (`s ≤ N`). -/
theorem coeff_antisymmetricReciprocalPoly {N s : ℕ} (hs : s ≤ N) (γ : ℕ → ℝ) (k : ℕ) :
    (antisymmetricReciprocalPoly N s γ).coeff k =
      if k ≤ s then (-1 : ℝ) ^ k * γ k
      else if N + 1 ≤ k ∧ k ≤ N + s + 1 then
        -((-1 : ℝ) ^ (N + s + 1 - k) * γ (N + s + 1 - k))
      else 0 := by
  split_ifs with h1 h2
  · exact coeff_antisymmetricReciprocalPoly_low hs γ h1
  · simpa [show N + s + 1 - (N + s + 1 - k) = k by omega] using
      coeff_antisymmetricReciprocalPoly_high hs γ (by omega : N + s + 1 - k ≤ s)
  · by_cases hgt : N + s + 1 < k
    · exact coeff_antisymmetricReciprocalPoly_gt γ hgt
    · exact coeff_antisymmetricReciprocalPoly_mid γ (by omega) (by omega)

private lemma coeff_top_antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) :
    (antisymmetricReciprocalPoly N s γ).coeff (N + s + 1) = -γ 0 := by
  rw [antisymmetricReciprocalPoly_def, coeff_finset_sum, Finset.sum_eq_single 0]
  · rw [coeff_antisymmetric_term, ite_eq_right (by omega), ite_eq_left (Nat.sub_zero _).symm]; ring
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    rw [coeff_antisymmetric_term, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero,
      mul_zero]
  · simp

private lemma reflect_antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) :
    (antisymmetricReciprocalPoly N s γ).reflect (N + s + 1) =
      -antisymmetricReciprocalPoly N s γ := by
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_neg, antisymmetricReciprocalPoly_def,
    coeff_finset_sum, coeff_finset_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [coeff_antisymmetric_term, coeff_antisymmetric_term]
  by_cases hk : k ≤ N + s + 1
  · rw [Polynomial.revAt_le hk]
    have heq1 : (N + s + 1 - k = j) ↔ (k = N + s + 1 - j) := by omega
    have heq2 : (N + s + 1 - k = N + s + 1 - j) ↔ (k = j) := by omega
    simp only [heq1, heq2]; ring
  · rw [Polynomial.revAt_eq_self_of_lt (not_le.mp hk), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring

/-- When `γ 0 ≠ 0`, `antisymmetricReciprocalPoly N s γ` has exact degree `N + s + 1`. -/
theorem natDegree_antisymmetricReciprocalPoly_of_ne_zero (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 ≠ 0) :
    (antisymmetricReciprocalPoly N s γ).natDegree = N + s + 1 :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ ↦
      coeff_antisymmetricReciprocalPoly_gt γ)
    (Polynomial.le_natDegree_of_ne_zero
      (coeff_top_antisymmetricReciprocalPoly N s γ ▸ neg_ne_zero.mpr hγ0))

/-- When `γ 0 = 1`, `antisymmetricReciprocalPoly N s γ` has exact degree `N + s + 1`. -/
theorem natDegree_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).natDegree = N + s + 1 :=
  natDegree_antisymmetricReciprocalPoly_of_ne_zero N s (by linarith)

/-- When `γ 0 = 1`, `antisymmetricReciprocalPoly N s γ` has leading coefficient `-1`. -/
theorem leadingCoeff_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_antisymmetricReciprocalPoly N s hγ0,
    coeff_top_antisymmetricReciprocalPoly, hγ0]

/-- When `γ 0 = 1`, `antisymmetricReciprocalPoly N s γ` is nonzero. -/
theorem antisymmetricReciprocalPoly_ne_zero (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    antisymmetricReciprocalPoly N s γ ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp
    (by rw [leadingCoeff_antisymmetricReciprocalPoly N s hγ0]; norm_num)

/-- When `γ 0 = 1`, `antisymmetricReciprocalPoly N s γ` is antisymmetric reciprocal. -/
theorem isAntisymmetricReciprocal_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) : IsAntisymmetricReciprocal (antisymmetricReciprocalPoly N s γ) := by
  rw [isAntisymmetricReciprocal_iff, Polynomial.reverse,
    natDegree_antisymmetricReciprocalPoly N s hγ0]
  exact reflect_antisymmetricReciprocalPoly N s γ

/-- `antisymmetricReciprocalPoly N s γ` always vanishes at `1`. -/
@[simp]
theorem eval_one_antisymmetricReciprocalPoly (N s : ℕ) (γ : ℕ → ℝ) :
    (antisymmetricReciprocalPoly N s γ).eval 1 = 0 := by
  simp [eval_antisymmetricReciprocalPoly]

/-- When `N - s` is odd, `antisymmetricReciprocalPoly N s γ` vanishes at `-1`. -/
theorem eval_neg_one_antisymmetricReciprocalPoly_of_odd {N s : ℕ} (hodd : Odd (N - s))
    (γ : ℕ → ℝ) : (antisymmetricReciprocalPoly N s γ).eval (-1) = 0 := by
  have hs : s ≤ N := by
    by_contra hlt; exact Nat.not_odd_zero (show N - s = 0 by omega ▸ hodd)
  obtain ⟨m, hm⟩ := hodd
  rw [eval_antisymmetricReciprocalPoly]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have heven : Even (N + s + 1) := ⟨m + s + 1, by omega⟩
  have hprod : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s + 1 - j) = 1 := by
    rw [← pow_add, show j + (N + s + 1 - j) = N + s + 1 by omega, heven.neg_one_pow]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul j).neg_one_pow]
  have hpow_eq : (-1 : ℝ) ^ (N + s + 1 - j) = (-1 : ℝ) ^ j := by
    linear_combination (-1 : ℝ) ^ j * hprod - (-1 : ℝ) ^ (N + s + 1 - j) * hsq
  rw [hpow_eq, sub_self, mul_zero]

/-- When `s ≤ N`, `N - s` is even, and `γ 0 = 1`, evaluating `antisymmetricReciprocalPoly N s γ`
at `-1` gives `2 * (1 + ∑ j ∈ Finset.Icc 1 s, γ j)`. -/
theorem eval_neg_one_antisymmetricReciprocalPoly_of_even {N s : ℕ} (hs : s ≤ N)
    (heven : Even (N - s)) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).eval (-1) =
      2 * (1 + ∑ j ∈ Finset.Icc 1 s, γ j) := by
  obtain ⟨m, hm⟩ := heven
  have hodd : Odd (N + s + 1) := ⟨m + s, by omega⟩
  have hterm : ∀ j ∈ Finset.range (s + 1),
      (-1 : ℝ) ^ j * γ j * ((-1 : ℝ) ^ j - (-1 : ℝ) ^ (N + s + 1 - j)) = 2 * γ j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hprod : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (N + s + 1 - j) = -1 := by
      rw [← pow_add, show j + (N + s + 1 - j) = N + s + 1 by omega, hodd.neg_one_pow]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, (even_two_mul j).neg_one_pow]
    have hpow_neg : (-1 : ℝ) ^ (N + s + 1 - j) = -((-1 : ℝ) ^ j) := by
      linear_combination (-1 : ℝ) ^ j * hprod - (-1 : ℝ) ^ (N + s + 1 - j) * hsq
    rw [hpow_neg]; linear_combination 2 * γ j * hsq
  have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [eval_antisymmetricReciprocalPoly, Finset.sum_congr rfl hterm, hsplit,
    Finset.sum_insert (by simp), hγ0, ← Finset.mul_sum]; ring

/-- Explicit derivative formula for `antisymmetricReciprocalPoly N s γ` when `γ 0 = 1`. -/
theorem derivative_antisymmetricReciprocalPoly (N s : ℕ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) :
    (antisymmetricReciprocalPoly N s γ).derivative =
      -(Polynomial.C ((N + s + 1 : ℕ) : ℝ)) * Polynomial.X ^ (N + s) +
        ∑ j ∈ Finset.Icc 1 s,
          Polynomial.C ((-1 : ℝ) ^ j * γ j) *
            (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1) -
              Polynomial.C ((N + s + 1 - j : ℕ) : ℝ) * Polynomial.X ^ (N + s - j)) := by
  have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [antisymmetricReciprocalPoly_def, hsplit, Finset.sum_insert (by simp),
    Polynomial.derivative_add, map_sum]
  congr 1
  · rw [pow_zero, one_mul, hγ0, Polynomial.C_1, one_mul, pow_zero, Nat.sub_zero,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
      Nat.add_sub_cancel, zero_sub, neg_mul]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_pow, show N + s + 1 - j - 1 = N + s - j by omega]

/-- Degree of `coeffSpacePoly N s γ` (`= N + s + 1`). -/
@[simp]
theorem natDegree_coeffSpacePoly (N s : ℕ) (γ : Fin s → ℝ) :
    (coeffSpacePoly N s γ).natDegree = N + s + 1 :=
  natDegree_antisymmetricReciprocalPoly N s (by simp)

/-- Leading coefficient of `coeffSpacePoly N s γ` (`= -1`). -/
@[simp]
theorem leadingCoeff_coeffSpacePoly (N s : ℕ) (γ : Fin s → ℝ) :
    (coeffSpacePoly N s γ).leadingCoeff = -1 :=
  leadingCoeff_antisymmetricReciprocalPoly N s (by simp)

/-- `coeffSpacePoly N s γ` is antisymmetric reciprocal. -/
theorem isAntisymmetricReciprocal_coeffSpacePoly (N s : ℕ) (γ : Fin s → ℝ) :
    IsAntisymmetricReciprocal (coeffSpacePoly N s γ) :=
  isAntisymmetricReciprocal_antisymmetricReciprocalPoly N s (by simp)

/-- Lower-half coefficients of `coeffSpacePoly N s γ` for `i : Fin s` when `s ≤ N`. -/
theorem coeff_coeffSpacePoly_succ {N s : ℕ} (hs : s ≤ N) (γ : Fin s → ℝ) (i : Fin s) :
    (coeffSpacePoly N s γ).coeff (i.val + 1) = (-1 : ℝ) ^ (i.val + 1) * γ i := by
  rw [coeffSpacePoly_def, coeff_antisymmetricReciprocalPoly_low hs _ (by omega : i.val + 1 ≤ s)]
  simp [i.isLt]

/-- The introductory symmetric quadrinomial $p(z) = 1 + \kappa (z + z^{N-1}) + z^N$. -/
def quadrinomialP (N : ℕ) (κ : ℝ) : ℝ[X] :=
  1 + Polynomial.C κ * (Polynomial.X + Polynomial.X ^ (N - 1)) + Polynomial.X ^ N

/-- Definitional unfolding of `quadrinomialP`. -/
theorem quadrinomialP_def (N : ℕ) (κ : ℝ) :
    quadrinomialP N κ =
      1 + Polynomial.C κ * (Polynomial.X + Polynomial.X ^ (N - 1)) + Polynomial.X ^ N := rfl

/-- The introductory antisymmetric quadrinomial $q(z) = 1 + \kappa (z - z^{N-1}) - z^N$. -/
def quadrinomialQ (N : ℕ) (κ : ℝ) : ℝ[X] :=
  1 + Polynomial.C κ * (Polynomial.X - Polynomial.X ^ (N - 1)) - Polynomial.X ^ N

/-- Definitional unfolding of `quadrinomialQ`. -/
theorem quadrinomialQ_def (N : ℕ) (κ : ℝ) :
    quadrinomialQ N κ =
      1 + Polynomial.C κ * (Polynomial.X - Polynomial.X ^ (N - 1)) - Polynomial.X ^ N := rfl

/-- Bridge expressing `quadrinomialQ (N + 2) κ` as the `s = 1` specialization of
`antisymmetricReciprocalPoly`. -/
theorem quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly (N : ℕ) (κ : ℝ) :
    quadrinomialQ (N + 2) κ =
      antisymmetricReciprocalPoly N 1 (fun j ↦ if j = 0 then 1 else -κ) := by
  rw [antisymmetricReciprocalPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
    quadrinomialQ_def]
  simp only [↓reduceIte, pow_zero, mul_one, Polynomial.C_1, one_mul, Nat.sub_zero, pow_one,
    one_ne_zero, neg_one_mul, neg_neg]
  rw [show N + 1 + 1 = N + 2 from rfl, show N + 2 - 1 = N + 1 from rfl]; ring

/-- For `3 ≤ N`, `quadrinomialP N κ` has exact degree `N`. -/
theorem natDegree_quadrinomialP {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    (quadrinomialP N κ).natDegree = N := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [quadrinomialP_def, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; ring
  · apply Polynomial.le_natDegree_of_ne_zero
    simp only [quadrinomialP_def, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
    norm_num

/-- For `3 ≤ N`, `quadrinomialQ N κ` has exact degree `N`. -/
theorem natDegree_quadrinomialQ {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    (quadrinomialQ N κ).natDegree = N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly]
  exact natDegree_antisymmetricReciprocalPoly m 1 (by simp)

/-- For `3 ≤ N`, `quadrinomialP N κ` is self-reciprocal. -/
theorem isSelfReciprocal_quadrinomialP {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    (quadrinomialP N κ).IsSelfReciprocal := by
  rw [Polynomial.isSelfReciprocal_iff, Polynomial.reverse, natDegree_quadrinomialP hN κ,
    quadrinomialP_def, Polynomial.reflect_add, Polynomial.reflect_add, Polynomial.reflect_one,
    Polynomial.reflect_C_mul, Polynomial.reflect_add, Polynomial.reflect_monomial,
    Polynomial.reflect_monomial]
  have hX1 : (Polynomial.X : ℝ[X]).reflect N = Polynomial.X ^ (N - 1) := by
    have h1 := Polynomial.reflect_monomial (R := ℝ) N 1
    rwa [pow_one, Polynomial.revAt_le (by omega : 1 ≤ N)] at h1
  rw [hX1, Polynomial.revAt_le (by omega : N - 1 ≤ N), Polynomial.revAt_le le_rfl,
    show N - (N - 1) = 1 by omega, Nat.sub_self, pow_one, pow_zero]; ring

/-- For `3 ≤ N`, `quadrinomialQ N κ` is antisymmetric reciprocal. -/
theorem isAntisymmetricReciprocal_quadrinomialQ {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    IsAntisymmetricReciprocal (quadrinomialQ N κ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [quadrinomialQ_add_two_eq_antisymmetricReciprocalPoly]
  exact isAntisymmetricReciprocal_antisymmetricReciprocalPoly m 1 (by simp)

private lemma closedUnitDisk_trinomial {m : ℕ} (hm : 1 ≤ m) {a c : ℝ} (hc : c = 1 ∨ c = -1)
    (ha : |a| ≤ 1) :
    (Polynomial.C a + Polynomial.C (c * a * ((m + 1 : ℕ) : ℝ)) * Polynomial.X ^ m +
      Polynomial.C (c * ((m + 2 : ℕ) : ℝ)) * Polynomial.X ^ (m + 1)).HasRootsInClosedUnitDisk := by
  let Q : ℝ[X] := Polynomial.C a + Polynomial.C (c * a * ((m + 1 : ℕ) : ℝ)) * Polynomial.X ^ m +
    Polynomial.C (c * ((m + 2 : ℕ) : ℝ)) * Polynomial.X ^ (m + 1)
  have hc_abs : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcoeff : ∀ k : ℕ, Q.coeff k =
      (if k = 0 then a else 0) + c * a * ((m + 1 : ℕ) : ℝ) * (if k = m then 1 else 0) +
        c * ((m + 2 : ℕ) : ℝ) * (if k = m + 1 then 1 else 0) := fun k ↦ by
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
  have hcm1 : Q.coeff (m + 1) = c * ((m + 2 : ℕ) : ℝ) := by
    rw [hcoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
  have hdeg : Q.natDegree = m + 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · refine Polynomial.le_natDegree_of_ne_zero (hcm1 ▸ mul_ne_zero ?_ (by positivity))
      exact abs_ne_zero.mp (hc_abs ▸ one_ne_zero)
  apply hasRootsInClosedUnitDisk_of_sum_abs_coeff_le (Q := Q) (by omega)
  rw [hdeg, Polynomial.leadingCoeff, hdeg, hcm1, abs_mul, hc_abs, one_mul,
    abs_of_nonneg (by positivity)]
  have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Ioo 0 m)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hmid : ∑ k ∈ Finset.Ioo 0 m, |Q.coeff k| = 0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    rw [hcoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hc0 : Q.coeff 0 = a := by
    rw [hcoeff, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hcm : Q.coeff m = c * a * ((m + 1 : ℕ) : ℝ) := by
    rw [hcoeff, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; ring
  have habs_m1 : |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := abs_of_nonneg (by positivity)
  rw [hmid, add_zero, hc0, hcm, abs_mul, abs_mul, hc_abs, one_mul, habs_m1]
  calc |a| + |a| * ((m + 1 : ℕ) : ℝ)
    _ = |a| * (((m + 1 : ℕ) : ℝ) + 1) := by ring
    _ ≤ 1 * (((m + 1 : ℕ) : ℝ) + 1) := by gcongr
    _ = ((m + 2 : ℕ) : ℝ) := by push_cast; ring

/-- Application of Cohn's criterion and the dominant-leading-term bound to `quadrinomialP`: for
`3 ≤ N` and `|κ| ≤ 1`, all complex roots of `quadrinomialP N κ` lie on the unit circle. -/
theorem allRootsOnUnitCircle_quadrinomialP_of_abs_le_one {N : ℕ} (hN : 3 ≤ N) {κ : ℝ}
    (hκ : |κ| ≤ 1) : AllRootsOnUnitCircle (quadrinomialP N κ) := by
  have hdeg := natDegree_quadrinomialP hN κ
  rw [allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk (by omega)]
  refine ⟨isReciprocal_of_isSelfReciprocal (isSelfReciprocal_quadrinomialP hN κ), ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hD : (quadrinomialP (m + 2) κ).derivative =
      Polynomial.C κ + Polynomial.C (1 * κ * ((m + 1 : ℕ) : ℝ)) * Polynomial.X ^ m +
        Polynomial.C (1 * ((m + 2 : ℕ) : ℝ)) * Polynomial.X ^ (m + 1) := by
    rw [quadrinomialP_def, show m + 2 - 1 = m + 1 from rfl, Polynomial.derivative_add,
      Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_pow, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 from rfl,
      one_mul, one_mul, Polynomial.C_mul]; ring
  rw [hD]; exact closedUnitDisk_trinomial (by omega) (Or.inl rfl) hκ

/-- Application of Cohn's criterion and the dominant-leading-term bound to `quadrinomialQ`: for
`3 ≤ N` and `|κ| ≤ 1`, all complex roots of `quadrinomialQ N κ` lie on the unit circle. -/
theorem allRootsOnUnitCircle_quadrinomialQ_of_abs_le_one {N : ℕ} (hN : 3 ≤ N) {κ : ℝ}
    (hκ : |κ| ≤ 1) : AllRootsOnUnitCircle (quadrinomialQ N κ) := by
  have hdeg := natDegree_quadrinomialQ hN κ
  rw [allRootsOnUnitCircle_iff_isReciprocal_and_derivative_closedUnitDisk (by omega)]
  refine ⟨(isAntisymmetricReciprocal_quadrinomialQ hN κ).isReciprocal, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hD : (quadrinomialQ (m + 2) κ).derivative =
      Polynomial.C κ + Polynomial.C (-1 * κ * ((m + 1 : ℕ) : ℝ)) * Polynomial.X ^ m +
        Polynomial.C (-1 * ((m + 2 : ℕ) : ℝ)) * Polynomial.X ^ (m + 1) := by
    rw [quadrinomialQ_def, show m + 2 - 1 = m + 1 from rfl, Polynomial.derivative_sub,
      Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_pow, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 from rfl]
    simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]; ring
  rw [hD]; exact closedUnitDisk_trinomial (by omega) (Or.inr rfl) hκ

end

end Papers.arxiv_2602_19132
