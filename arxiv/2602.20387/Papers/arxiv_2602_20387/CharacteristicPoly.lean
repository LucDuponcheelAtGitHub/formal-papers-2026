module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On Wagstaff primes in the
   $k$-Lucas number sequence", arXiv:2602.20387, https://arxiv.org/abs/2602.20387. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.Polynomial

/-!
# Characteristic Polynomial and Dominant Pisot Root of $k$-Generalized Lucas Numbers

This module formalizes the algebraic and analytic properties of the characteristic polynomial
$\Psi_k(X) = X^k - \sum_{j=0}^{k-1} X^j$ of the $k$-generalized Lucas (and $k$-generalized
Fibonacci) recurrence for $k \ge 2$, together with its dominant real root $\alpha(k)$, from
Herbert Batte, "On Wagstaff primes in the $k$-Lucas number sequence" (`arXiv:2602.20387v1`).

## Main declarations

* `Papers.arxiv_2602_20387.charPoly`: the monic polynomial
  $\Psi_k(X) = X^k - \sum_{j=0}^{k-1} X^j$ over an arbitrary ring `R`.
* `Papers.arxiv_2602_20387.dominantRoot`: the dominant real root $\alpha(k) \in (1, 2)$ of
  $\Psi_k$, defined as the supremum of $\{x \in [1, 2] \mid \Psi_k(x) \le 0\}$.
* `Papers.arxiv_2602_20387.X_sub_one_mul_charPoly`: the telescoping identity
  $(X - 1)\Psi_k(X) = X^{k+1} - 2X^k + 1$.
* `Papers.arxiv_2602_20387.aeval_dominantRoot_eq_zero`: $\Psi_k(\alpha(k)) = 0$ for all $k \ge 2$.
* `Papers.arxiv_2602_20387.two_mul_one_sub_inv_two_pow_lt_dominantRoot` and
  `Papers.arxiv_2602_20387.dominantRoot_lt_two`: the sharp localization bounds
  $2(1 - 2^{-k}) < \alpha(k) < 2$ for $k \ge 2$.
* `Papers.arxiv_2602_20387.eq_dominantRoot_of_aeval_eq_zero_of_one_le_norm` and
  `Papers.arxiv_2602_20387.isPisot_dominantRoot`: every complex root of $\Psi_k$ other than
  $\alpha(k)$ lies strictly inside the open unit disc, so $\alpha(k)$ is a Pisot number.
* `Papers.arxiv_2602_20387.irreducible_charPoly_rat`,
  `Papers.arxiv_2602_20387.minpoly_rat_dominantRoot`, and
  `Papers.arxiv_2602_20387.finrank_adjoin_dominantRoot`: $\Psi_k$ is irreducible over
  $\mathbb{Q}$, equals the minimal polynomial of $\alpha(k)$ over $\mathbb{Q}$, and generates a
  degree-$k$ number field $\mathbb{Q}(\alpha(k))$.

## Source correspondence

* `Wagstaff_k-Lucas_numbers.tex` (Section 1.1–Section 2.1, Eq. (2.3)):
  definition of $\Psi_k(x)$, irreducibility over $\mathbb{Q}[x]$, uniqueness of the real root
  $\alpha(k) > 1$ with all other conjugates inside the unit circle, and the localization
  inequality $2(1 - 2^{-k}) < \alpha < 2$ (Eq. (2.3)).

## Formalization notes

None.
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2602_20387

section CharacteristicPolynomial

/-- The characteristic polynomial $\Psi_k(X) = X^k - \sum_{j=0}^{k-1} X^j$ of the
$k$-generalized Lucas recurrence over a ring `R`. -/
@[expose] noncomputable def charPoly (R : Type*) [Ring R] (k : ℕ) : Polynomial R :=
  X ^ k - ∑ j ∈ Finset.range k, X ^ j

/-- Definitional unfolding of `charPoly`. -/
theorem charPoly_def (R : Type*) [Ring R] (k : ℕ) :
    charPoly R k = X ^ k - ∑ j ∈ Finset.range k, X ^ j := rfl

/-- Mapping coefficients along a ring homomorphism preserves `charPoly`. -/
@[simp] theorem map_charPoly {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) :
    (charPoly R k).map f = charPoly S k := by
  simp [charPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum]

private lemma degree_sum_X_pow_range_lt {R : Type*} [Ring R] (k : ℕ) :
    (∑ j ∈ Finset.range k, (X ^ j : Polynomial R)).degree < (k : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le (Finset.range k) (fun j ↦ (X ^ j : Polynomial R))).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦ ?_
  exact (Polynomial.degree_X_pow_le j).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))

private lemma natDegree_sum_X_pow_range_lt {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, (X ^ j : Polynomial R)).natDegree < k :=
  (Polynomial.natDegree_sum_le_of_forall_le (Finset.range k) _ (n := k - 1) fun j hj ↦
    (Polynomial.natDegree_X_pow_le j).trans (by have := Finset.mem_range.mp hj; omega)).trans_lt
      (by omega)

/-- For any `k : ℕ`, `charPoly R k` is monic. -/
theorem charPoly_monic (R : Type*) [Ring R] (k : ℕ) : (charPoly R k).Monic :=
  Polynomial.monic_X_pow_sub (degree_sum_X_pow_range_lt k)

/-- Over a nontrivial ring, `charPoly R k` has natural degree `k` for `1 ≤ k`. -/
theorem charPoly_natDegree {R : Type*} [Ring R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (charPoly R k).natDegree = k := by
  unfold charPoly
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow k
  · simpa using natDegree_sum_X_pow_range_lt (R := R) hk

/-- Over a nontrivial ring, `charPoly R k` is nonzero for any `k : ℕ`. -/
theorem charPoly_ne_zero (R : Type*) [Ring R] [Nontrivial R] (k : ℕ) :
    charPoly R k ≠ 0 := (charPoly_monic R k).ne_zero

private lemma eval_sum_X_pow {R : Type*} [Ring R] (k : ℕ) (r : R) :
    (∑ j ∈ Finset.range k, (X ^ j : Polynomial R)).eval r = ∑ j ∈ Finset.range k, r ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add,
      Polynomial.eval_X_pow, ih]

private lemma aeval_sum_X_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (k : ℕ) (a : A) :
    Polynomial.aeval a (∑ j ∈ Finset.range k, (X ^ j : Polynomial R)) =
      ∑ j ∈ Finset.range k, a ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_pow, aeval_X, ih]

private lemma aeval_charPoly_map {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (k : ℕ) (a : A) :
    Polynomial.aeval a (charPoly R k) = Polynomial.aeval a (charPoly A k) := by simp [charPoly]

private lemma ofReal_aeval {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] (p : R[X]) (x : ℝ) :
    ((Polynomial.aeval x p : ℝ) : ℂ) = Polynomial.aeval (x : ℂ) p := by
  simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R ℝ ℂ) x p).symm

/-- For `1 ≤ k`, evaluating `charPoly R k` at `0` yields `-1`. -/
theorem charPoly_eval_zero {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    (charPoly R k).eval 0 = -1 := by
  have hsum : ∑ j ∈ Finset.range k, (0 : R) ^ j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
    have hrest : ∑ j ∈ (Finset.range k).erase 0, (0 : R) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ zero_pow (Finset.mem_erase.mp hj).1
    simp [hrest]
  rw [charPoly, Polynomial.eval_sub, Polynomial.eval_X_pow, eval_sum_X_pow,
    zero_pow (by omega), hsum, zero_sub]

/-- Evaluating `charPoly R k` at `1` yields `1 - k`. -/
theorem charPoly_eval_one (R : Type*) [Ring R] (k : ℕ) :
    (charPoly R k).eval 1 = 1 - (k : R) := by
  rw [charPoly, Polynomial.eval_sub, Polynomial.eval_X_pow, eval_sum_X_pow]; simp

/-- Evaluating `charPoly R k` at `2` yields `1`. -/
theorem charPoly_eval_two (R : Type*) [Ring R] (k : ℕ) :
    (charPoly R k).eval 2 = 1 := by
  rw [charPoly, Polynomial.eval_sub, Polynomial.eval_X_pow, eval_sum_X_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ', sub_add_eq_sub_sub, two_mul, add_sub_right_comm,
      add_sub_cancel_right]
    exact ih

/-- Key telescoping identity: `(X - 1) * charPoly R k = X ^ (k + 1) - 2 * X ^ k + 1`. -/
theorem X_sub_one_mul_charPoly (R : Type*) [Ring R] (k : ℕ) :
    (X - 1) * charPoly R k = X ^ (k + 1) - 2 * X ^ k + 1 := by
  have htel : (X - 1 : Polynomial R) * ∑ j ∈ Finset.range k, X ^ j = X ^ k - 1 := by
    rw [Finset.mul_sum]
    have hcongr : ∑ j ∈ Finset.range k, (X - 1 : Polynomial R) * X ^ j =
        ∑ j ∈ Finset.range k, (X ^ (j + 1) - X ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sub_mul, one_mul, pow_succ']
    rw [hcongr]
    simpa using Finset.sum_range_sub (fun j ↦ (X ^ j : Polynomial R)) k
  calc
    (X - 1) * charPoly R k
        = (X - 1) * X ^ k - (X - 1) * ∑ j ∈ Finset.range k, X ^ j := by rw [charPoly, mul_sub]
    _ = (X ^ (k + 1) - X ^ k) - (X ^ k - 1) := by rw [htel, sub_mul, one_mul, pow_succ']
    _ = (X ^ (k + 1) - X ^ k - X ^ k) + 1 := by rw [sub_sub_eq_add_sub, add_sub_right_comm]
    _ = X ^ (k + 1) - 2 * X ^ k + 1 := by rw [sub_sub, ← two_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

/-- Evaluated form of `X_sub_one_mul_charPoly` in any `R`-algebra. -/
theorem aeval_sub_one_mul_charPoly {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (k : ℕ) (a : A) :
    (a - 1) * Polynomial.aeval a (charPoly R k) = a ^ (k + 1) - 2 * a ^ k + 1 := by
  have h := congr_arg (Polynomial.aeval a) (X_sub_one_mul_charPoly R k)
  simpa [map_mul, map_sub, map_add, map_pow, map_ofNat] using h

end CharacteristicPolynomial

section DominantRoot

/-- The dominant real root $\alpha(k)$ of $\Psi_k(X)$, defined as the supremum of
$\{x \in [1, 2] \mid \Psi_k(x) \le 0\}$. -/
@[expose] noncomputable def dominantRoot (k : ℕ) : ℝ :=
  sSup {x ∈ Set.Icc (1 : ℝ) 2 | Polynomial.aeval x (charPoly ℝ k) ≤ 0}

/-- Definitional unfolding of `dominantRoot`. -/
theorem dominantRoot_def (k : ℕ) :
    dominantRoot k = sSup {x ∈ Set.Icc (1 : ℝ) 2 | Polynomial.aeval x (charPoly ℝ k) ≤ 0} := rfl

private def rootCandidateSet (k : ℕ) : Set ℝ :=
  {x ∈ Set.Icc (1 : ℝ) 2 | Polynomial.aeval x (charPoly ℝ k) ≤ 0}

private lemma isClosed_rootCandidateSet (k : ℕ) : IsClosed (rootCandidateSet k) :=
  isClosed_Icc.inter (isClosed_le (charPoly ℝ k).continuous_aeval continuous_const)

private lemma bddAbove_rootCandidateSet (k : ℕ) : BddAbove (rootCandidateSet k) :=
  ⟨2, fun _ h ↦ h.1.2⟩

private lemma aeval_charPoly_real_pos_of_two_le (k : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    0 < Polynomial.aeval x (charPoly ℝ k) := by
  have hmul : 0 < (x - 1) * Polynomial.aeval x (charPoly ℝ k) := by
    rw [aeval_sub_one_mul_charPoly (R := ℝ),
      show x ^ (k + 1) - 2 * x ^ k + 1 = x ^ k * (x - 2) + 1 by rw [pow_succ']; ring]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ x) k]
  exact pos_of_mul_pos_right hmul (by linarith)

private lemma nat_lt_two_pow_sub_one {k : ℕ} (hk : 3 ≤ k) : k < 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have h2 : 2 ^ (3 + (m + 1) - 1) = 2 * 2 ^ (3 + m - 1) := by
      have : 3 + (m + 1) - 1 = (3 + m - 1) + 1 := by omega
      rw [this, pow_succ']
    omega

private lemma three_halves_le_lowerBound {k : ℕ} (hk : 2 ≤ k) :
    (3 / 2 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ k) := by
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hk
  linarith

private lemma aeval_charPoly_real_neg_lowerBound {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.aeval (2 * (1 - (2 : ℝ)⁻¹ ^ k)) (charPoly ℝ k) < 0 := by
  set x₀ : ℝ := 2 * (1 - (2 : ℝ)⁻¹ ^ k)
  have hx₀_ge : (3 / 2 : ℝ) ≤ x₀ := three_halves_le_lowerBound hk
  suffices hmul : (x₀ - 1) * Polynomial.aeval x₀ (charPoly ℝ k) < 0 from
    neg_of_mul_neg_right hmul (by linarith)
  rw [aeval_sub_one_mul_charPoly (R := ℝ)]
  have hident : x₀ ^ (k + 1) - 2 * x₀ ^ k + 1 = 1 - 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
    have h2sub : 2 - x₀ = 2 * (2 : ℝ)⁻¹ ^ k := by dsimp [x₀]; ring
    have hxpow : x₀ ^ k = 2 ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by dsimp [x₀]; rw [mul_pow]
    calc
      x₀ ^ (k + 1) - 2 * x₀ ^ k + 1 = 1 - (2 - x₀) * x₀ ^ k := by rw [pow_succ']; ring
      _ = 1 - 2 * ((2 : ℝ)⁻¹ ^ k * 2 ^ k) * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by rw [h2sub, hxpow]; ring
      _ = 1 - 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
  rw [hident, sub_lt_zero]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num
  · have hneg_ge : (-2 : ℝ) ≤ -((2 : ℝ)⁻¹ ^ k) := by
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
    have hbern := one_add_mul_le_pow hneg_ge k
    have hnat : (k : ℝ) < (2 : ℝ) ^ (k - 1) := by exact_mod_cast nat_lt_two_pow_sub_one hk3
    have hterm : (k : ℝ) * (2 : ℝ)⁻¹ ^ k < 1 / 2 := by
      have hpow2 : (2 : ℝ) ^ (k - 1) * (2 : ℝ)⁻¹ ^ k = 1 / 2 := by
        have hk1 : k = (k - 1) + 1 := by omega
        have hinv : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k - 1) * 2⁻¹ := by conv_lhs => rw [hk1, pow_succ]
        rw [hinv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, one_mul]
        norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]
    linarith [show (1 - (2 : ℝ)⁻¹ ^ k) ^ k = (1 + -((2 : ℝ)⁻¹ ^ k)) ^ k by ring]

private lemma lowerBound_mem_rootCandidateSet {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 - (2 : ℝ)⁻¹ ^ k) ∈ rootCandidateSet k := by
  have h1 := three_halves_le_lowerBound hk
  have hpos : 0 < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num) k
  exact ⟨⟨by linarith, by linarith⟩, (aeval_charPoly_real_neg_lowerBound hk).le⟩

private lemma dominantRoot_mem_rootCandidateSet {k : ℕ} (hk : 2 ≤ k) :
    dominantRoot k ∈ rootCandidateSet k :=
  (isClosed_rootCandidateSet k).csSup_mem
    ⟨_, lowerBound_mem_rootCandidateSet hk⟩ (bddAbove_rootCandidateSet k)

/-- For `2 ≤ k`, `dominantRoot k` lies in `[1, 2]`. -/
theorem dominantRoot_mem_Icc {k : ℕ} (hk : 2 ≤ k) : dominantRoot k ∈ Set.Icc (1 : ℝ) 2 :=
  (dominantRoot_mem_rootCandidateSet hk).1

/-- For `2 ≤ k`, `dominantRoot k` is strictly less than `2`. -/
theorem dominantRoot_lt_two {k : ℕ} (hk : 2 ≤ k) : dominantRoot k < 2 := by
  refine lt_of_le_of_ne (dominantRoot_mem_Icc hk).2 fun heq ↦ ?_
  have hnonpos := (dominantRoot_mem_rootCandidateSet hk).2
  linarith [heq ▸ aeval_charPoly_real_pos_of_two_le k le_rfl]

/-- For `2 ≤ k`, `dominantRoot k` is a root of `charPoly ℝ k`. -/
theorem aeval_dominantRoot_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.aeval (dominantRoot k) (charPoly ℝ k) = 0 := by
  have hnonpos := (dominantRoot_mem_rootCandidateSet hk).2
  refine le_antisymm hnonpos (le_of_not_gt fun hneg ↦ ?_)
  have hlt2 := dominantRoot_lt_two hk
  have hge1 := (dominantRoot_mem_Icc hk).1
  have hev : ∀ᶠ y in nhds (dominantRoot k), Polynomial.aeval y (charPoly ℝ k) < 0 :=
    (charPoly ℝ k).continuous_aeval.continuousAt.eventually_lt continuousAt_const hneg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let y : ℝ := min 2 (dominantRoot k + δ / 2)
  have hy_gt : dominantRoot k < y := lt_min hlt2 (by linarith)
  have hy_mem : y ∈ rootCandidateSet k := by
    refine ⟨⟨by linarith, min_le_left _ _⟩, (hδ ?_).le⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_right (2 : ℝ) (dominantRoot k + δ / 2)]
  exact hy_gt.not_ge (le_csSup (bddAbove_rootCandidateSet k) hy_mem)

/-- Lower bound for the dominant root: $2(1 - 2^{-k}) < \alpha(k)$ for all $k \ge 2$. -/
theorem two_mul_one_sub_inv_two_pow_lt_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 - (2 : ℝ)⁻¹ ^ k) < dominantRoot k := by
  have hle := le_csSup (bddAbove_rootCandidateSet k) (lowerBound_mem_rootCandidateSet hk)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  linarith [heq ▸ aeval_charPoly_real_neg_lowerBound hk, aeval_dominantRoot_eq_zero hk]

/-- For `2 ≤ k`, `3 / 2 < dominantRoot k`. -/
theorem three_halves_lt_dominantRoot {k : ℕ} (hk : 2 ≤ k) : (3 / 2 : ℝ) < dominantRoot k :=
  (three_halves_le_lowerBound hk).trans_lt (two_mul_one_sub_inv_two_pow_lt_dominantRoot hk)

/-- For `2 ≤ k`, `1 < dominantRoot k`. -/
theorem one_lt_dominantRoot {k : ℕ} (hk : 2 ≤ k) : 1 < dominantRoot k :=
  lt_trans (by norm_num) (three_halves_lt_dominantRoot hk)

/-- For `2 ≤ k`, `0 < dominantRoot k`. -/
theorem dominantRoot_pos {k : ℕ} (hk : 2 ≤ k) : 0 < dominantRoot k :=
  zero_lt_one.trans (one_lt_dominantRoot hk)

/-- For `2 ≤ k`, `dominantRoot k ≠ 0`. -/
theorem dominantRoot_ne_zero {k : ℕ} (hk : 2 ≤ k) : dominantRoot k ≠ 0 := (dominantRoot_pos hk).ne'

end DominantRoot

section PisotProperty

private lemma complex_eq_ofReal_norm_of_norm_add_one_eq {w : ℂ} (h : ‖w + 1‖ = ‖w‖ + 1) :
    w = (‖w‖ : ℂ) := by
  have hsq : ‖w + 1‖ ^ 2 = (‖w‖ + 1) ^ 2 := congr_arg (· ^ 2) h
  rw [Complex.sq_norm] at hsq
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, add_zero] at hsq
  have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have hsq_norm : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : w.re = ‖w‖ := by nlinarith
  have him : w.im = 0 := by nlinarith
  exact Complex.ext hre him

private lemma not_three_roots_gt_one {k : ℕ} {g : ℝ → ℝ}
    (hcrit : ∀ {a b : ℝ}, 1 ≤ a → a < b → g a = 0 → g b = 0 →
      ∃ c ∈ Set.Ioo a b, (k + 1 : ℝ) * c = 2 * (k : ℝ))
    {a b : ℝ} (ha : 1 < a) (hab : a < b) (hg1 : g 1 = 0) (hga : g a = 0) (hgb : g b = 0) :
    False := by
  obtain ⟨c₁, hc₁, heq₁⟩ := hcrit le_rfl ha hg1 hga
  obtain ⟨c₂, hc₂, heq₂⟩ := hcrit ha.le hab hga hgb
  have : c₁ = c₂ := mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) (heq₁.trans heq₂.symm)
  linarith [hc₁.2, hc₂.1]

private lemma real_root_unique_gt_one {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx1 : 1 < x)
    (hx0 : Polynomial.aeval x (charPoly ℝ k) = 0) :
    x = dominantRoot k := by
  set α : ℝ := dominantRoot k
  have hα1 : 1 < α := one_lt_dominantRoot hk
  let g : ℝ → ℝ := (id ^ (k + 1) - fun s : ℝ ↦ 2 * s ^ k) + fun _ : ℝ ↦ 1
  let g' : ℝ → ℝ := fun t ↦ (k + 1 : ℝ) * t ^ k - 2 * (k : ℝ) * t ^ (k - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (id ^ (k + 1) : ℝ → ℝ) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      convert (hasDerivAt_id t).pow (k + 1) using 1; simp
    have h2₀ : HasDerivAt (id ^ k : ℝ → ℝ) ((k : ℝ) * t ^ (k - 1)) t := by
      convert (hasDerivAt_id t).pow k using 1; simp
    have hsum : HasDerivAt g ((((k + 1 : ℕ) : ℝ) * t ^ k - 2 * ((k : ℝ) * t ^ (k - 1))) + 0) t :=
      (h1.sub (h2₀.const_mul 2)).add (hasDerivAt_const t (1 : ℝ))
    exact hsum.congr_deriv (by dsimp [g']; push_cast; ring)
  have hg1 : g 1 = 0 := by dsimp [g]; norm_num
  have hgx : g x = 0 := by
    have h := aeval_sub_one_mul_charPoly (R := ℝ) k x; rw [hx0, mul_zero] at h; exact h.symm
  have hgα : g α = 0 := by
    have h := aeval_sub_one_mul_charPoly (R := ℝ) k α
    rw [aeval_dominantRoot_eq_zero hk, mul_zero] at h; exact h.symm
  have hcrit : ∀ {a b : ℝ}, 1 ≤ a → a < b → g a = 0 → g b = 0 →
      ∃ c ∈ Set.Ioo a b, (k + 1 : ℝ) * c = 2 * (k : ℝ) := by
    intro a b ha hab hga hgb
    obtain ⟨c, hc, hgc⟩ := exists_deriv_eq_zero hab
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (hga.trans hgb.symm)
    rw [(hderiv c).deriv] at hgc
    refine ⟨c, hc, ?_⟩
    have hpow_ne : c ^ (k - 1) ≠ 0 := pow_ne_zero _ (by linarith [hc.1] : (0 : ℝ) < c).ne'
    have hk1 : k = (k - 1) + 1 := by omega
    have hpow_c : c ^ k = c * c ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
    have hfac : g' c = c ^ (k - 1) * ((k + 1 : ℝ) * c - 2 * (k : ℝ)) := by
      dsimp [g']; rw [hpow_c]; ring
    rw [hfac, mul_eq_zero, or_iff_right hpow_ne, sub_eq_zero] at hgc; exact hgc
  rcases lt_trichotomy x α with hlt | rfl | hgt
  · exact False.elim (not_three_roots_gt_one hcrit hx1 hlt hg1 hgx hgα)
  · rfl
  · exact False.elim (not_three_roots_gt_one hcrit hα1 hgt hg1 hgα hgx)

/-- Uniqueness outside the open unit disc: for `2 ≤ k`, any complex root `z` of `charPoly ℂ k`
with `1 ≤ ‖z‖` equals `dominantRoot k`. -/
theorem eq_dominantRoot_of_aeval_eq_zero_of_one_le_norm {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) (hnorm : 1 ≤ ‖z‖) :
    z = (dominantRoot k : ℂ) := by
  have hzk : z ^ k = ∑ j ∈ Finset.range k, z ^ j := by
    have h : (charPoly ℂ k).eval z = 0 := by simpa [Polynomial.aeval_def] using hz
    rw [charPoly, Polynomial.eval_sub, Polynomial.eval_X_pow, eval_sum_X_pow, sub_eq_zero] at h
    exact h
  have hsub_zero : z ^ (k + 1) - 2 * z ^ k + 1 = 0 := by
    have h := aeval_sub_one_mul_charPoly (R := ℂ) k z; rw [hz, mul_zero] at h; exact h.symm
  have h2zk : 2 * z ^ k = z ^ (k + 1) + 1 := by linear_combination -hsub_zero
  have hle_sum : ‖z‖ ^ k ≤ ∑ j ∈ Finset.range k, ‖z‖ ^ j := by
    rw [← norm_pow, hzk]; exact (norm_sum_le _ _).trans_eq (by simp [norm_pow])
  have htri : 2 * ‖z‖ ^ k ≤ ‖z‖ ^ (k + 1) + 1 := by
    have h1 : 2 * ‖z‖ ^ k = ‖z ^ (k + 1) + 1‖ := by rw [← h2zk]; simp [norm_pow]
    rw [h1]; exact (norm_add_le _ _).trans_eq (by simp [norm_pow])
  have hmul_id : (‖z‖ - 1) * (‖z‖ ^ k - ∑ j ∈ Finset.range k, ‖z‖ ^ j) =
      ‖z‖ ^ (k + 1) - 2 * ‖z‖ ^ k + 1 := by
    have h := aeval_sub_one_mul_charPoly (R := ℝ) k ‖z‖; simpa [charPoly] using h
  have hmul_nonpos : (‖z‖ - 1) * (‖z‖ ^ k - ∑ j ∈ Finset.range k, ‖z‖ ^ j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnorm) (sub_nonpos.mpr hle_sum)
  have hnorm_poly : ‖z‖ ^ (k + 1) - 2 * ‖z‖ ^ k + 1 = 0 := by linarith
  have heq_tri : ‖z ^ (k + 1) + 1‖ = ‖z ^ (k + 1)‖ + 1 := by
    have h3 : ‖z ^ (k + 1) + 1‖ = 2 * ‖z‖ ^ k := by rw [← h2zk]; simp [norm_pow]
    rw [norm_pow]; linarith
  have hzk1_real : z ^ (k + 1) = ((‖z‖ ^ (k + 1) : ℝ) : ℂ) := by
    simpa [norm_pow] using complex_eq_ofReal_norm_of_norm_add_one_eq heq_tri
  have hzk_real : z ^ k = (((‖z‖ ^ (k + 1) + 1) / 2 : ℝ) : ℂ) := by
    have h : (2 : ℂ) * z ^ k = (((‖z‖ ^ (k + 1) + 1 : ℝ)) : ℂ) := by
      rw [h2zk, hzk1_real]; push_cast; ring
    rw [show z ^ k = ((2 : ℂ) * z ^ k) / 2 by ring, h]; push_cast; ring
  have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mp (by linarith))
  have hz_real : z = (‖z‖ : ℂ) := by
    have hdiv : z = z ^ (k + 1) / z ^ k := by rw [pow_succ', mul_div_cancel_right₀ _ hzk_ne]
    have hden_ne : ((‖z‖ ^ (k + 1) + 1) / 2 : ℝ) ≠ 0 := by positivity
    have hpow_succ : ‖z‖ ^ (k + 1) = ‖z‖ * ‖z‖ ^ k := pow_succ' ‖z‖ k
    have hnorm_eq : ‖z‖ ^ (k + 1) = ‖z‖ * ((‖z‖ ^ (k + 1) + 1) / 2) := by nlinarith
    have hquot : ‖z‖ ^ (k + 1) / ((‖z‖ ^ (k + 1) + 1) / 2) = ‖z‖ :=
      (div_eq_iff hden_ne).mpr hnorm_eq
    conv_lhs => rw [hdiv, hzk1_real, hzk_real]
    exact (Complex.ofReal_div _ _).symm.trans (congr_arg Complex.ofReal hquot)
  have hnorm_ne_one : ‖z‖ ≠ 1 := by
    intro h1
    have hz1 : z = 1 := by simpa [h1] using hz_real
    have hev1 : (charPoly ℂ k).eval 1 = 0 := by rw [← hz1]; simpa [Polynomial.aeval_def] using hz
    rw [charPoly_eval_one] at hev1
    have hk_nat : k = 1 := by exact_mod_cast (sub_eq_zero.mp hev1).symm
    omega
  have haeval_norm : Polynomial.aeval ‖z‖ (charPoly ℝ k) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [ofReal_aeval, ← hz_real, aeval_charPoly_map]; exact hz
  rw [hz_real, real_root_unique_gt_one hk (lt_of_le_of_ne hnorm hnorm_ne_one.symm) haeval_norm]

/-- Every complex root of `charPoly ℂ k` different from `dominantRoot k` has norm `< 1`. -/
theorem norm_lt_one_of_aeval_eq_zero_of_ne {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : Polynomial.aeval z (charPoly ℂ k) = 0) (hne : z ≠ (dominantRoot k : ℂ)) :
    ‖z‖ < 1 :=
  lt_of_not_ge fun hge ↦ hne (eq_dominantRoot_of_aeval_eq_zero_of_one_le_norm hk hz hge)

/-- Uniqueness of the real root of `charPoly ℝ k` in `[1, ∞)` for `2 ≤ k`. -/
theorem eq_dominantRoot_of_aeval_real_eq_zero_of_one_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : Polynomial.aeval x (charPoly ℝ k) = 0) (hx1 : 1 ≤ x) :
    x = dominantRoot k := by
  have hzc : Polynomial.aeval (x : ℂ) (charPoly ℂ k) = 0 := by
    rw [← aeval_charPoly_map (R := ℝ) (A := ℂ), ← ofReal_aeval, hx, Complex.ofReal_zero]
  have hnorm : 1 ≤ ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hx1
  exact_mod_cast eq_dominantRoot_of_aeval_eq_zero_of_one_le_norm hk hzc hnorm

/-- For `2 ≤ k`, `dominantRoot k` is an algebraic integer. -/
theorem isIntegral_dominantRoot {k : ℕ} (hk : 2 ≤ k) : IsIntegral ℤ (dominantRoot k) := by
  refine ⟨charPoly ℤ k, charPoly_monic ℤ k, ?_⟩
  rw [← Polynomial.aeval_def, aeval_charPoly_map]; exact aeval_dominantRoot_eq_zero hk

/-- For `2 ≤ k`, `dominantRoot k` is a Pisot number. -/
theorem isPisot_dominantRoot {k : ℕ} (hk : 2 ≤ k) : TauCeti.IsPisot (dominantRoot k) := by
  refine TauCeti.IsPisot.of_monic (charPoly_monic ℤ k) ?_ (one_lt_dominantRoot hk) ?_
  · rw [aeval_charPoly_map]; exact aeval_dominantRoot_eq_zero hk
  · intro z hz hne
    rw [Polynomial.mem_aroots] at hz
    have hzc : Polynomial.aeval z (charPoly ℂ k) = 0 := by
      rw [← aeval_charPoly_map (R := ℤ) (A := ℂ)]; exact hz.2
    exact norm_lt_one_of_aeval_eq_zero_of_ne hk hzc hne

end PisotProperty

section Irreducibility

private lemma dominantRoot_not_rat {k : ℕ} (hk : 2 ≤ k) (q : ℚ) :
    (q : ℝ) ≠ dominantRoot k := by
  intro hq
  have hint_q : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (B := ℝ)]
    simpa [hq] using isIntegral_dominantRoot hk
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  have hreal : ((n : ℤ) : ℝ) = dominantRoot k := by
    have : ((n : ℤ) : ℚ) = q := by simpa using hn
    rw [← hq, ← this]; norm_cast
  have hn1 : (1 : ℤ) < n := by exact_mod_cast (by linarith [one_lt_dominantRoot hk] : (1 : ℝ) < n)
  have hn2 : n < (2 : ℤ) := by exact_mod_cast (by linarith [dominantRoot_lt_two hk] : (n : ℝ) < 2)
  omega

private lemma aeval_dominantRoot_ne_zero_of_dvd_of_not_dvd_cofactor {k : ℕ} (hk : 2 ≤ k)
    {f g : ℤ[X]} (hfg : f * g = charPoly ℤ k)
    (hf : Polynomial.aeval (dominantRoot k) f = 0) :
    Polynomial.aeval (dominantRoot k) g ≠ 0 := by
  intro hg
  set α : ℝ := dominantRoot k
  have hf_eval : (f.map (algebraMap ℤ ℝ)).eval α = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hf
  have hg_eval : (g.map (algebraMap ℤ ℝ)).eval α = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hg
  have hmap : charPoly ℝ k = f.map (algebraMap ℤ ℝ) * g.map (algebraMap ℤ ℝ) := by
    rw [← Polynomial.map_mul, hfg, map_charPoly]
  have hd_char : (Polynomial.derivative (charPoly ℝ k)).eval α = 0 := by
    rw [hmap, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hf_eval, hg_eval]; ring
  have hbig_deriv : (Polynomial.derivative ((X - 1 : ℝ[X]) * charPoly ℝ k)).eval α = 0 := by
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      hd_char]
    have hα0 : (charPoly ℝ k).eval α = 0 := by
      simpa [Polynomial.aeval_def] using aeval_dominantRoot_eq_zero hk
    rw [hα0]; ring
  have hrhs_deriv : Polynomial.derivative (X ^ (k + 1) - 2 * X ^ k + 1 : ℝ[X]) =
      C ((k : ℝ) + 1) * X ^ k - 2 * (C (k : ℝ) * X ^ (k - 1)) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one, add_zero,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_X_pow]; push_cast; rfl
  rw [X_sub_one_mul_charPoly ℝ k, hrhs_deriv, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X_pow, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow] at hbig_deriv
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow_α : α ^ k = α * α ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
  have hfac : ((k : ℝ) + 1) * α ^ k - 2 * ((k : ℝ) * α ^ (k - 1)) =
      α ^ (k - 1) * (((k : ℝ) + 1) * α - 2 * (k : ℝ)) := by rw [hpow_α]; ring
  rw [hfac, mul_eq_zero] at hbig_deriv
  rcases hbig_deriv with hpow0 | hlin0
  · exact pow_ne_zero _ (dominantRoot_ne_zero hk) hpow0
  · have hq : (((2 * (k : ℚ)) / ((k : ℚ) + 1) : ℚ) : ℝ) = α := by
      push_cast; exact (div_eq_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr (by linarith)
    exact dominantRoot_not_rat hk _ hq

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z ↦ ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih => simp [ih]

private lemma multiset_norm_prod_lt_one {s : Multiset ℂ} (hne : s ≠ 0)
    (hlt : ∀ z ∈ s, ‖z‖ < 1) : (s.map (fun z ↦ ‖z‖)).prod < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | @cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha1 : ‖a‖ < 1 := hlt a (Multiset.mem_cons_self a t)
    have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
    by_cases ht : t = 0
    · subst ht; simpa using ha1
    · have ht1 := ih ht (fun z hz ↦ hlt z (Multiset.mem_cons_of_mem hz))
      have ht0 : 0 ≤ (t.map (fun z ↦ ‖z‖)).prod := Multiset.prod_nonneg fun r hr ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg z
      nlinarith

private lemma not_dvd_charPoly_int_of_monic_of_aeval_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {h : ℤ[X]} (hmon : h.Monic) (hdeg : 1 ≤ h.natDegree) (hdvd : h ∣ charPoly ℤ k)
    (hne : Polynomial.aeval (dominantRoot k) h ≠ 0) : False := by
  let hc : ℂ[X] := h.map (algebraMap ℤ ℂ)
  have hc_mon : hc.Monic := hmon.map (algebraMap ℤ ℂ)
  have hsplits : hc.Splits := IsAlgClosed.splits hc
  have hcard : (h.aroots ℂ).card = h.natDegree := by
    rw [Polynomial.aroots_def, ← hsplits.natDegree_eq_card_roots, hmon.natDegree_map]
  have hprod_poly : hc = ((h.aroots ℂ).map (fun z ↦ X - C z)).prod := by
    rw [Polynomial.aroots_def]; exact hsplits.eq_prod_roots_of_monic hc_mon
  have heval0 : ((h.eval 0 : ℤ) : ℂ) = ((h.aroots ℂ).map (fun z ↦ -z)).prod := by
    have h0 : hc.eval 0 = ((h.aroots ℂ).map (fun z ↦ (X - C z).eval 0)).prod := by
      rw [hprod_poly, Polynomial.eval_multiset_prod, Multiset.map_map]; rfl
    have h0' : ((h.eval 0 : ℤ) : ℂ) = hc.eval 0 := by
      simp only [hc, Polynomial.eval_map, Polynomial.eval₂_at_zero, eq_intCast]
      exact congr_arg Int.cast (Polynomial.coeff_zero_eq_eval_zero h).symm
    rw [h0', h0]; simp
  have hnorm_eval0 : |((h.eval 0 : ℤ) : ℝ)| = ((h.aroots ℂ).map (fun z ↦ ‖z‖)).prod := by
    have h1 := congr_arg norm heval0
    rw [Complex.norm_intCast, norm_multiset_prod_eq, Multiset.map_map] at h1
    simpa [Function.comp_def, norm_neg] using h1
  have hroots_lt : ∀ z ∈ h.aroots ℂ, ‖z‖ < 1 := by
    intro z hz
    rw [Polynomial.mem_aroots] at hz
    have hdvd_c : hc ∣ charPoly ℂ k := by
      simpa [hc] using Polynomial.map_dvd (algebraMap ℤ ℂ) hdvd
    have hzc : Polynomial.aeval z (charPoly ℂ k) = 0 := by
      rw [Polynomial.aeval_def]
      refine eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_c ?_
      simpa [hc, Polynomial.aeval_def, Polynomial.eval_map] using hz.2
    have hzne : z ≠ (dominantRoot k : ℂ) := by
      intro hzeq; apply hne; apply Complex.ofReal_eq_zero.mp
      rw [ofReal_aeval, ← hzeq]; exact hz.2
    exact norm_lt_one_of_aeval_eq_zero_of_ne hk hzc hzne
  have hne_roots : h.aroots ℂ ≠ 0 := by
    intro hempty; rw [hempty, Multiset.card_zero] at hcard; omega
  have habs_lt : |((h.eval 0 : ℤ) : ℝ)| < 1 := by
    rw [hnorm_eval0]; exact multiset_norm_prod_lt_one hne_roots hroots_lt
  have heval0_zero : h.eval 0 = 0 := by
    have h1 := abs_lt.mp habs_lt
    have h2 : (-1 : ℤ) < h.eval 0 := by exact_mod_cast h1.1
    have h3 : h.eval 0 < (1 : ℤ) := by exact_mod_cast h1.2
    omega
  have hdvd0 : h.eval 0 ∣ (charPoly ℤ k).eval 0 := (Polynomial.evalRingHom (0 : ℤ)).map_dvd hdvd
  rw [heval0_zero, charPoly_eval_zero (by omega), zero_dvd_iff] at hdvd0; omega

private lemma isUnit_of_natDegree_eq_zero_of_mul_monic {f g : ℤ[X]}
    (hmon : (f * g).Monic) (hf0 : f.natDegree = 0) : IsUnit f := by
  have hmul : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul]; exact hmon.leadingCoeff
  have hlc : f.leadingCoeff = f.coeff 0 := by simp [Polynomial.leadingCoeff, hf0]
  have hu : IsUnit (f.coeff 0) := by
    rw [← hlc]; refine Int.isUnit_iff.mpr ?_
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hf0]; exact Polynomial.isUnit_C.mpr hu

/-- For `2 ≤ k`, `charPoly ℤ k` is irreducible over `ℤ`. -/
theorem irreducible_charPoly_int {k : ℕ} (hk : 2 ≤ k) : Irreducible (charPoly ℤ k) := by
  have hmon : (charPoly ℤ k).Monic := charPoly_monic ℤ k
  refine ⟨fun hu ↦ ?_, fun f g hfg ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [charPoly_natDegree (by omega)] at hdeg; omega
  · by_cases hf0 : f.natDegree = 0
    · exact Or.inl (isUnit_of_natDegree_eq_zero_of_mul_monic (hfg ▸ hmon) hf0)
    · by_cases hg0 : g.natDegree = 0
      · exact Or.inr (isUnit_of_natDegree_eq_zero_of_mul_monic (mul_comm f g ▸ hfg ▸ hmon) hg0)
      · exfalso
        let u : ℤ := f.leadingCoeff
        have hu_sq : u * u = 1 := by
          have hmul : f.leadingCoeff * g.leadingCoeff = 1 := by
            rw [← Polynomial.leadingCoeff_mul, ← hfg]; exact hmon.leadingCoeff
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            simp [u, h1]
        have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_sq
        let f₁ : ℤ[X] := C u * f
        let g₁ : ℤ[X] := C u * g
        have hf₁_mon : f₁.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]; exact hu_sq
        have hf₁g₁ : f₁ * g₁ = charPoly ℤ k := by
          calc
            f₁ * g₁ = C (u * u) * (f * g) := by dsimp [f₁, g₁]; rw [map_mul]; ring
            _ = charPoly ℤ k := by rw [hu_sq, map_one, one_mul, hfg]
        have hg₁_mon : g₁.Monic := by
          have hlead : f₁.leadingCoeff * g₁.leadingCoeff = 1 := by
            rw [← Polynomial.leadingCoeff_mul, hf₁g₁]; exact hmon.leadingCoeff
          rwa [hf₁_mon.leadingCoeff, one_mul] at hlead
        have hf₁_deg : 1 ≤ f₁.natDegree := by rw [Polynomial.natDegree_C_mul hu_ne]; omega
        have hg₁_deg : 1 ≤ g₁.natDegree := by rw [Polynomial.natDegree_C_mul hu_ne]; omega
        have haeval_prod :
            Polynomial.aeval (dominantRoot k) f₁ * Polynomial.aeval (dominantRoot k) g₁ = 0 := by
          rw [← map_mul, hf₁g₁, aeval_charPoly_map]; exact aeval_dominantRoot_eq_zero hk
        rcases mul_eq_zero.mp haeval_prod with hf₁_zero | hg₁_zero
        · exact not_dvd_charPoly_int_of_monic_of_aeval_ne_zero hk hg₁_mon hg₁_deg
            ⟨f₁, by rw [mul_comm, hf₁g₁]⟩
            (aeval_dominantRoot_ne_zero_of_dvd_of_not_dvd_cofactor hk hf₁g₁ hf₁_zero)
        · exact not_dvd_charPoly_int_of_monic_of_aeval_ne_zero hk hf₁_mon hf₁_deg
            ⟨g₁, hf₁g₁.symm⟩
            (aeval_dominantRoot_ne_zero_of_dvd_of_not_dvd_cofactor hk
              (by rw [mul_comm, hf₁g₁]) hg₁_zero)

/-- For `2 ≤ k`, `charPoly ℚ k` is irreducible over `ℚ`. -/
theorem irreducible_charPoly_rat {k : ℕ} (hk : 2 ≤ k) : Irreducible (charPoly ℚ k) := by
  rw [← map_charPoly (algebraMap ℤ ℚ) k]
  exact ((charPoly_monic ℤ k).irreducible_iff_irreducible_map_fraction_map).mp
    (irreducible_charPoly_int hk)

/-- For `2 ≤ k`, the minimal polynomial of `dominantRoot k` over `ℚ` is `charPoly ℚ k`. -/
theorem minpoly_rat_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (dominantRoot k) = charPoly ℚ k :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_charPoly_rat hk)
    (by rw [aeval_charPoly_map]; exact aeval_dominantRoot_eq_zero hk)
    (charPoly_monic ℚ k)).symm

/-- For `2 ≤ k`, the minimal polynomial of `(dominantRoot k : ℂ)` over `ℚ` is `charPoly ℚ k`. -/
theorem minpoly_rat_dominantRoot_complex {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (dominantRoot k : ℂ) = charPoly ℚ k :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_charPoly_rat hk)
    (by
      rw [aeval_charPoly_map (R := ℚ) (A := ℂ), ← aeval_charPoly_map (R := ℝ) (A := ℂ),
        ← ofReal_aeval, aeval_dominantRoot_eq_zero hk, Complex.ofReal_zero])
    (charPoly_monic ℚ k)).symm

/-- For `2 ≤ k`, the field extension `ℚ⟮dominantRoot k⟯ / ℚ` has degree `k`. -/
theorem finrank_adjoin_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℚ ℚ⟮dominantRoot k⟯ = k := by
  rw [IntermediateField.adjoin.finrank (isIntegral_dominantRoot hk).tower_top,
    minpoly_rat_dominantRoot hk, charPoly_natDegree (by omega)]

/-- For `2 ≤ k`, the field extension `ℚ⟮(dominantRoot k : ℂ)⟯ / ℚ` has degree `k`. -/
theorem finrank_adjoin_dominantRoot_complex {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℚ ℚ⟮(dominantRoot k : ℂ)⟯ = k := by
  have hint : IsIntegral ℚ (dominantRoot k : ℂ) :=
    ((isIntegral_dominantRoot hk).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)).tower_top
  rw [IntermediateField.adjoin.finrank hint, minpoly_rat_dominantRoot_complex hk,
    charPoly_natDegree (by omega)]

end Irreducibility

end Papers.arxiv_2602_20387
