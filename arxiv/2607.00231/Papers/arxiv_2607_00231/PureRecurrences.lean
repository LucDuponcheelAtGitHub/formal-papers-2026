module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.BiOrthogonalExistence
public import Papers.arxiv_2607_00231.DodgsonCondensation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pure-Degree, Mixed-Shift, and Subleading Coefficient Recurrences

Pure-degree third-order four-term recurrences, mixed $n, r$-shift polynomial identities,
norm-ratio recurrence coefficient simplifications, subleading coefficient recurrences, atomic
pure/mixed $n, r$ difference relations, and the Section 8 derivative recurrence at $z = 0$ for the
$2j-k$ bi-orthogonal polynomial system, following Gharakhloo and Witte (`arXiv:2607.00231v1`,
Sections 2 and 8). All results in this module are proved under standard Lean axioms.

## Main declarations

* `detD_two`, `recCoeffDelta_add_recCoeffEta`, `prod_recCoeffDelta_add_recCoeffEta`,
  `recCoeffBeta_add_recCoeffAlpha`, `recCoeffBeta_add_recCoeffAlpha_mul`,
  `prod_recCoeffBeta_add_recCoeffAlpha_mul`: norm-ratio simplifications and products for pure
  recurrence coefficients (Eqs. (65)--(69)).
* `polyP_succ_sub_X_mul_shift_neg`, `polyP_shift_neg_two_sub`, `polyQ_succ_sub_X_mul_shift_two`,
  `polyQ_succ_sub_X_mul_shift_one`, `polyQ_shift_one_sub`, `polyQ_shift_one_sub_norm`,
  `polyP_shift_two_sub`, `polyP_succ_sub_X_mul_shift_one`, `subLeadQ_succ_sub_shift_two`:
  mixed $n, r$-shift polynomial identities (`[GW]` (4.11), (4.14), (4.24), (4.27)).
* `polyP_pure_recurrence`, `polyP_pure_recurrence_norm`, `polyQ_pure_recurrence`,
  `polyQ_pure_recurrence_norm`, `recipPoly_polyQ_pure_recurrence`,
  `recipPoly_polyQ_pure_recurrence_norm`: Theorem 8 and Proposition
  2 (Eqs. (54)--(62)).
* `subLeadP_succ3_sub_one`--`subLeadP_succ3_sub_three`,
  `subLeadQ_succ_sub_one`--`subLeadQ_succ_sub_three`: subleading coefficient recurrences
  (Eqs. (76)--(81)).
* `subLeadP_add_two_sub`--`subLeadQ_mixed_shift_double`, `polyQ_derivative_eval_zero_recurrence`:
  atomic pure-$n$, pure-$r$, and mixed $n, r$ recurrences
  (Eqs. (95)--(102)) and Section 8 derivative
  recurrence at $z = 0$.

## Source correspondence

* Section 2 Theorem 8, Proposition 2,
  Eqs. (65)--(71), Subsection 2.1
  Eqs. (76)--(102).
* Section 8 (`GW2.tex` L4578--4579): `polyQ_derivative_eval_zero_recurrence`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_00231

/-! ### Private Pairing, Uniqueness, Reciprocal, and Coefficient Helpers -/

section Helpers

private lemma slantedPairingPQ_sum_right {R ι : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (s : Finset ι) (f : Polynomial R) (g : ι → Polynomial R) :
    slantedPairingPQ w r f (∑ i ∈ s, g i) = ∑ i ∈ s, slantedPairingPQ w r f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, slantedPairingPQ_add_right, ih]

private lemma slantedPairingPQ_X_mul_left {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w r (Polynomial.X * f) g = slantedPairingPQ w (r - 1) f g := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [mul_add, slantedPairingPQ_add_left, ihp, ihq]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm,
      slantedPairingPQ_smul_left, slantedPairingPQ_smul_left]
    congr 1
    induction g using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [slantedPairingPQ_add_right, ihp, ihq]
    | monomial i b =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        slantedPairingPQ_smul_right, ← pow_succ', slantedPairingPQ_X_pow]
      congr 2; push_cast; ring

private lemma slantedPairingPQ_X_mul_right {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (f g : Polynomial R) :
    slantedPairingPQ w r f (Polynomial.X * g) = slantedPairingPQ w (r + 2) f g := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [mul_add, slantedPairingPQ_add_right, ihp, ihq]
  | monomial i b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm,
      slantedPairingPQ_smul_right, slantedPairingPQ_smul_right]
    congr 1
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [slantedPairingPQ_add_left, ihp, ihq]
    | monomial j a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        slantedPairingPQ_smul_left, ← pow_succ', slantedPairingPQ_X_pow]
      congr 2; push_cast; ring

private lemma slantedPairingPQ_X_pow_shift_left {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (f : Polynomial R) (k : ℕ) :
    slantedPairingPQ w r f (Polynomial.X ^ k) =
      slantedPairingPQ w (r - 2) f (Polynomial.X ^ (k + 1)) := by
  rw [pow_succ', slantedPairingPQ_X_mul_right, sub_add_cancel]

private lemma slantedPairingPQ_X_pow_shift_right {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ)
    (k : ℕ) (g : Polynomial R) :
    slantedPairingPQ w r (Polynomial.X ^ k) g =
      slantedPairingPQ w (r + 1) (Polynomial.X ^ (k + 1)) g := by
  rw [pow_succ', slantedPairingPQ_X_mul_left, add_sub_cancel_right]

private lemma slantedPairingPQ_sub_sub_C_mul_left {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    (p q s : Polynomial K) (c : K) (g : Polynomial K) :
    slantedPairingPQ w r (p - q - Polynomial.C c * s) g =
      slantedPairingPQ w r p g - slantedPairingPQ w r q g - c * slantedPairingPQ w r s g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, slantedPairingPQ_add_left, slantedPairingPQ_add_left,
    ← neg_one_smul K q, ← neg_one_smul K (Polynomial.C c * s), slantedPairingPQ_smul_left,
    slantedPairingPQ_smul_left, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_left]; ring

private lemma slantedPairingPQ_sub_sub_C_mul_right {K : Type*} [Field K] (w : ℤ → K) (r : ℤ)
    (f p q s : Polynomial K) (c : K) :
    slantedPairingPQ w r f (p - q - Polynomial.C c * s) =
      slantedPairingPQ w r f p - slantedPairingPQ w r f q - c * slantedPairingPQ w r f s := by
  rw [sub_eq_add_neg, sub_eq_add_neg, slantedPairingPQ_add_right, slantedPairingPQ_add_right,
    ← neg_one_smul K q, ← neg_one_smul K (Polynomial.C c * s), slantedPairingPQ_smul_right,
    slantedPairingPQ_smul_right, ← Polynomial.smul_eq_C_mul, slantedPairingPQ_smul_right]; ring

private lemma slantedPairingPQ_one_unnormPolyQ_shift_one {R : Type*} [CommRing R] (w : ℤ → R)
    (r : ℤ) (n : ℕ) :
    slantedPairingPQ w (r + 1) 1 (unnormPolyQ w r n) = (-1 : R) ^ n * detD w (r + 1) (n + 1) := by
  let S (j : Fin (n + 1)) : R := (Matrix.of fun a b : Fin n ↦
    w (2 * ((j.succAbove a : Fin (n + 1)) : ℤ) - (b : ℤ) + r)).det
  have hQ : unnormPolyQ w r n =
      ∑ j : Fin (n + 1), ((-1 : R) ^ ((j : ℕ) + n) * S j) • Polynomial.X ^ (j : ℕ) := by
    rw [unnormPolyQ_def, Matrix.det_succ_column _ (Fin.last n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcof : ((unnormMatQ w r n).submatrix j.succAbove (Fin.last n).succAbove).det =
        Polynomial.C (S j) := by
      rw [RingHom.map_det]; congr 1; ext a b
      simp [RingHom.mapMatrix_apply, b.isLt, Fin.succAbove_last]
    rw [unnormMatQ_apply, ite_eq_right_iff.mpr (by simp [Fin.val_last]), hcof, Fin.val_last,
      Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]; ring
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k : Fin (n + 1) ↦
    if (k : ℕ) < n then w (2 * (j : ℤ) - (k : ℤ) + r) else w (2 * (j : ℤ) + (r + 1))
  have hdet : M.det = ∑ j : Fin (n + 1),
      (-1 : R) ^ ((j : ℕ) + n) * S j * w (2 * (j : ℤ) + (r + 1)) := by
    rw [Matrix.det_succ_column M (Fin.last n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : M.submatrix j.succAbove (Fin.last n).succAbove =
        Matrix.of fun a b : Fin n ↦
          w (2 * ((j.succAbove a : Fin (n + 1)) : ℤ) - (b : ℤ) + r) := by
      ext a b; simp [M, b.isLt, Fin.succAbove_last]
    rw [hsub, show M j (Fin.last n) = w (2 * (j : ℤ) + (r + 1)) by simp [M], Fin.val_last]
    simp [S]; ring
  rw [hQ, slantedPairingPQ_sum_right]
  have hcalc : (∑ j : Fin (n + 1), slantedPairingPQ w (r + 1) 1
      (((-1 : R) ^ ((j : ℕ) + n) * S j) • Polynomial.X ^ (j : ℕ))) = M.det := by
    rw [hdet]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [slantedPairingPQ_smul_right, show (1 : Polynomial R) = Polynomial.X ^ 0 by simp,
      slantedPairingPQ_X_pow]; simp
  rw [hcalc, detD_def, Matrix.det_succ_column M (Fin.last n),
    Matrix.det_succ_column_zero (momentMatD w (r + 1) (n + 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : M.submatrix j.succAbove (Fin.last n).succAbove =
      (momentMatD w (r + 1) (n + 1)).submatrix j.succAbove Fin.succ := by
    ext a b; simp [M, b.isLt, Fin.succAbove_last, momentMatD_apply]; congr 1; ring
  rw [hsub, show M j (Fin.last n) = momentMatD w (r + 1) (n + 1) j 0 by simp [M, momentMatD_apply],
    Fin.val_last, pow_add]; ring

private lemma eq_zero_of_slantedPairingPQ_left {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (hD : detD w r (n + 1) ≠ 0) {f : Polynomial K} (hf : f.natDegree ≤ n)
    (horth : ∀ k ≤ n, slantedPairingPQ w r f (Polynomial.X ^ k) = 0) : f = 0 := by
  let g : Polynomial K := polyP w r (n + 1) + f
  have hgdeg : g.natDegree ≤ n + 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (polyP_natDegree_le w r (n + 1)) (by omega))
  have hgcoeff : g.coeff (n + 1) = 1 := by
    rw [Polynomial.coeff_add, polyP_coeff_self hD,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have hgid : g = polyP w r (n + 1) := eq_polyP_of_orth hD
    (Polynomial.monic_of_natDegree_le_of_coeff_eq_one (n + 1) hgdeg hgcoeff)
    (le_antisymm hgdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hgcoeff]; exact one_ne_zero)))
    fun k hk ↦ by
      rw [show g = polyP w r (n + 1) + f from rfl, slantedPairingPQ_add_left,
        slantedPairingPQ_polyP_X_pow hD (Nat.le_of_lt hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne), horth k (Nat.lt_succ_iff.mp hk), add_zero]
  linear_combination hgid

private lemma eq_zero_of_slantedPairingPQ_right {K : Type*} [Field K] {w : ℤ → K} {r : ℤ}
    {n : ℕ} (hD : detD w r (n + 1) ≠ 0) {g : Polynomial K} (hg : g.natDegree ≤ n)
    (horth : ∀ k ≤ n, slantedPairingPQ w r (Polynomial.X ^ k) g = 0) : g = 0 := by
  let f : Polynomial K := polyQ w r (n + 1) + g
  have hfdeg : f.natDegree ≤ n + 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (polyQ_natDegree_le w r (n + 1)) (by omega))
  have hfcoeff : f.coeff (n + 1) = 1 := by
    rw [Polynomial.coeff_add, polyQ_coeff_self hD,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
  have hfid : f = polyQ w r (n + 1) := eq_polyQ_of_orth hD
    (Polynomial.monic_of_natDegree_le_of_coeff_eq_one (n + 1) hfdeg hfcoeff)
    (le_antisymm hfdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hfcoeff]; exact one_ne_zero)))
    fun k hk ↦ by
      rw [show f = polyQ w r (n + 1) + g from rfl, slantedPairingPQ_add_right,
        slantedPairingPQ_X_pow_polyQ hD (Nat.le_of_lt hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne), horth k (Nat.lt_succ_iff.mp hk), add_zero]
  linear_combination hfid

private lemma natDegree_sub_sub_le_of_monic_succ {K : Type*} [Field K] {p q s : Polynomial K}
    {n : ℕ} (hpdeg : p.natDegree ≤ n + 1) (hp1 : p.coeff (n + 1) = 1)
    (hqdeg : q.natDegree ≤ n + 1) (hq1 : q.coeff (n + 1) = 1) (hsdeg : s.natDegree ≤ n) :
    (p - q - s).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
  · rw [hp1, hq1, sub_self, Polynomial.coeff_eq_zero_of_natDegree_lt (hsdeg.trans_lt hm), sub_zero]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hpdeg.trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hqdeg.trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hsdeg.trans_lt hm), sub_zero, sub_zero]

private lemma normH_ne_zero {K : Type*} [Field K] {w : ℤ → K} {r : ℤ} {n : ℕ}
    (h0 : detD w r n ≠ 0) (h1 : detD w r (n + 1) ≠ 0) : normH w r n ≠ 0 := by
  rw [normH_def]; exact div_ne_zero h1 h0

private lemma coeff_X_pow_mul_seqSubLead {K : Type*} [Field K] (P : ℕ → Polynomial K)
    (k m j : ℕ) (hjm : j ≤ m + k) :
    (Polynomial.X ^ k * P m).coeff (m + k - j) = seqSubLead P m j := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hle : j ≤ m
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega))), seqSubLead_of_le P hle,
      show m + k - j - k = m - j by omega]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (by omega)),
      seqSubLead_of_gt P (Nat.lt_of_not_ge hle)]

private lemma coeff_X_mul_polyP {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ) :
    (Polynomial.X * polyP w r n).coeff n = subLeadP w r n 1 := by
  simpa using coeff_X_pow_mul_seqSubLead (polyP w r) 1 n 1 (by omega)

private lemma coeff_X_mul_polyQ {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ) :
    (Polynomial.X * polyQ w r n).coeff n = subLeadQ w r n 1 := by
  simpa using coeff_X_pow_mul_seqSubLead (polyQ w r) 1 n 1 (by omega)

private lemma recipPoly_X_mul_of_natDegree_le {K : Type*} [Field K] {n : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ n) : recipPoly (n + 1) (Polynomial.X * f) = recipPoly n f := by
  ext k; rw [coeff_recipPoly, coeff_recipPoly]
  by_cases hk : k ≤ n + 1
  · rw [Polynomial.revAt_le hk]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.sub_self, Polynomial.coeff_X_mul_zero,
        Polynomial.revAt_eq_self_of_lt (by omega : n < n + 1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [Polynomial.revAt_le (by omega : k ≤ n), show n + 1 - k = (n - k) + 1 by omega,
        Polynomial.coeff_X_mul]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega),
      Polynomial.revAt_eq_self_of_lt (by omega : n < k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := f)
        have := Polynomial.natDegree_X_le (R := K); omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma recipPoly_succ_of_natDegree_le {K : Type*} [Field K] {n : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ n) : recipPoly (n + 1) f = Polynomial.X * recipPoly n f := by
  ext k; rw [coeff_recipPoly]
  cases k with
  | zero => rw [Polynomial.revAt_zero, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_recipPoly]
    by_cases hk : k ≤ n
    · rw [Polynomial.revAt_le (by omega : k + 1 ≤ n + 1), Polynomial.revAt_le hk,
        show n + 1 - (k + 1) = n - k by omega]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : n + 1 < k + 1),
        Polynomial.revAt_eq_self_of_lt (by omega : n < k),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma recipPoly_of_polyQ_recurrence {K : Type*} [Field K] (w : ℤ → K) (r : ℤ) (n : ℕ)
    (c₁ c₂ c₃ : K)
    (hrec : polyQ w r (n + 3) - (Polynomial.X + Polynomial.C c₁) * polyQ w r (n + 2) +
        Polynomial.C c₂ * Polynomial.X * polyQ w r (n + 1) -
        Polynomial.C c₃ * Polynomial.X * polyQ w r n = 0) :
    recipPoly (n + 3) (polyQ w r (n + 3)) -
        (1 + Polynomial.C c₁ * Polynomial.X) * recipPoly (n + 2) (polyQ w r (n + 2)) +
        Polynomial.C c₂ * Polynomial.X * recipPoly (n + 1) (polyQ w r (n + 1)) -
        Polynomial.C c₃ * Polynomial.X ^ 2 * recipPoly n (polyQ w r n) = 0 := by
  have h := congr_arg (recipPoly (n + 3)) hrec
  have hadd : ∀ p q : Polynomial K, recipPoly (n + 3) (p + q) =
      recipPoly (n + 3) p + recipPoly (n + 3) q := fun p q ↦ by ext k; simp
  have hsub : ∀ p q : Polynomial K, recipPoly (n + 3) (p - q) =
      recipPoly (n + 3) p - recipPoly (n + 3) q := fun p q ↦ by ext k; simp
  have hC : ∀ (c : K) (p : Polynomial K), recipPoly (n + 3) (Polynomial.C c * p) =
      Polynomial.C c * recipPoly (n + 3) p := fun c p ↦ by ext k; simp
  have h2 : recipPoly (n + 3) ((Polynomial.X + Polynomial.C c₁) * polyQ w r (n + 2)) =
      (1 + Polynomial.C c₁ * Polynomial.X) * recipPoly (n + 2) (polyQ w r (n + 2)) := by
    rw [add_mul, hadd, recipPoly_X_mul_of_natDegree_le (polyQ_natDegree_le w r (n + 2)),
      hC, recipPoly_succ_of_natDegree_le (polyQ_natDegree_le w r (n + 2))]; ring
  have h1 : recipPoly (n + 3) (Polynomial.C c₂ * Polynomial.X * polyQ w r (n + 1)) =
      Polynomial.C c₂ * Polynomial.X * recipPoly (n + 1) (polyQ w r (n + 1)) := by
    rw [mul_assoc, hC,
      recipPoly_X_mul_of_natDegree_le ((polyQ_natDegree_le w r (n + 1)).trans (by omega)),
      recipPoly_succ_of_natDegree_le (polyQ_natDegree_le w r (n + 1))]; ring
  have h0 : recipPoly (n + 3) (Polynomial.C c₃ * Polynomial.X * polyQ w r n) =
      Polynomial.C c₃ * Polynomial.X ^ 2 * recipPoly n (polyQ w r n) := by
    rw [mul_assoc, hC,
      recipPoly_X_mul_of_natDegree_le ((polyQ_natDegree_le w r n).trans (by omega)),
      recipPoly_succ_of_natDegree_le ((polyQ_natDegree_le w r n).trans (by omega)),
      recipPoly_succ_of_natDegree_le (polyQ_natDegree_le w r n)]; ring
  rw [show recipPoly (n + 3) (0 : Polynomial K) = 0 by ext k; simp,
    hsub, hadd, hsub, h2, h1, h0] at h
  exact h

end Helpers

/-! ### Norm-Ratio Simplifications and Products for Recurrence Coefficients -/

section CoeffIdentities

variable {K : Type*} [Field K]

/-- Explicit $2 \times 2$ slanted determinant
`detD w r 2 = w r * w (r + 1) - w (r - 1) * w (r + 2)`. -/
theorem detD_two {R : Type*} [CommRing R] (w : ℤ → R) (r : ℤ) :
    detD w r 2 = w r * w (r + 1) - w (r - 1) * w (r + 2) := by
  rw [detD_def, Matrix.det_fin_two]
  simp [momentMatD_apply, Fin.isValue]
  ring_nf

/-- Section 2 Eq. (65):
$\delta_n^{(r)} + \eta_n^{(r-2)} = -h_{n+1}^{(r-2)} / h_n^{(r)}$. -/
theorem recCoeffDelta_add_recCoeffEta (w : ℤ → K) (r : ℤ) (n : ℕ)
    (h1 : detD w (r - 1) n ≠ 0) (h2 : detD w r (n + 1) ≠ 0)
    (h3 : detD w (r - 2) (n + 1) ≠ 0) (h4 : detD w r n ≠ 0) :
    recCoeffDelta w r n + recCoeffEta w (r - 2) n = -normH w (r - 2) (n + 1) / normH w r n := by
  have hd := detD_dodgson_corner w r n
  simp only [recCoeffDelta_def, recCoeffEta_def, normH_def, show r - 2 + 2 = r by ring,
    show r - 2 - 1 = r - 3 by ring, show r - 2 + 1 = r - 1 by ring, show n + 1 + 1 = n + 2 by omega]
  have hh : detD w r (n + 1) / detD w r n ≠ 0 := div_ne_zero h2 h4
  field_simp [h1, h2, h3, h4, hh]; linear_combination hd

/-- Telescoping product formula (`GW2.tex:1235--1237`):
$\prod_{l=0}^{n-1} (\delta_l^{(r)} + \eta_l^{(r-2)}) =
(-1)^n D_{n+1}^{(r-2)} / (w_{r-2} D_n^{(r)})$. -/
theorem prod_recCoeffDelta_add_recCoeffEta (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hw : w (r - 2) ≠ 0) (hDr : ∀ l ≤ n, detD w r l ≠ 0)
    (hDm1 : ∀ l < n, detD w (r - 1) l ≠ 0) (hDm2 : ∀ l < n, detD w (r - 2) (l + 1) ≠ 0) :
    ∏ l ∈ Finset.range n, (recCoeffDelta w r l + recCoeffEta w (r - 2) l) =
      (-1 : K) ^ n * detD w (r - 2) (n + 1) / (w (r - 2) * detD w r n) := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    have ih' := ih (fun l hl ↦ hDr l (Nat.le_succ_of_le hl))
      (fun l hl ↦ hDm1 l (Nat.lt_succ_of_lt hl)) (fun l hl ↦ hDm2 l (Nat.lt_succ_of_lt hl))
    have hstep := recCoeffDelta_add_recCoeffEta w r n (hDm1 n (Nat.lt_succ_self n))
      (hDr (n + 1) le_rfl) (hDm2 n (Nat.lt_succ_self n)) (hDr n (Nat.le_succ n))
    rw [Finset.prod_range_succ, ih', hstep, normH_def, normH_def]
    have h1 := hDr n (Nat.le_succ n); have h2 := hDr (n + 1) le_rfl
    have h3 := hDm2 n (Nat.lt_succ_self n)
    have hh : detD w r (n + 1) / detD w r n ≠ 0 := div_ne_zero h2 h1
    field_simp [hw, h1, h2, h3, hh]; rw [pow_succ]; ring

/-- Section 2 Eq. (68):
$\beta_l^{(r)} + \alpha_l^{(r+1)} = -h_{l+1}^{(r+1)} / h_l^{(r)}$. -/
theorem recCoeffBeta_add_recCoeffAlpha (w : ℤ → K) (r : ℤ) (l : ℕ)
    (h1 : detD w r l ≠ 0) (h2 : detD w r (l + 1) ≠ 0)
    (h3 : detD w (r + 1) (l + 1) ≠ 0) (h4 : detD w (r + 2) l ≠ 0) :
    recCoeffBeta w r l + recCoeffAlpha w (r + 1) l = -normH w (r + 1) (l + 1) / normH w r l := by
  have hd := detD_dodgson w (r + 1) l
  rw [show r + 1 + 1 = r + 2 by ring, show r + 1 - 1 = r by ring,
    show r + 1 + 2 = r + 3 by ring] at hd
  simp only [recCoeffBeta_def, recCoeffAlpha_def, normH_def,
    show r + 1 - 1 = r by ring, show r + 1 + 2 = r + 3 by ring, show r + 1 + 1 = r + 2 by ring,
    show l + 1 + 1 = l + 2 by omega]
  have hh : detD w r (l + 1) / detD w r l ≠ 0 := div_ne_zero h2 h1
  field_simp [h1, h2, h3, h4, hh]; linear_combination hd

/-- Section 2 Eq. (69):
$(\beta_{l+1}^{(r+1)} + \alpha_{l+1}^{(r+2)}) (\beta_l^{(r)} + \alpha_l^{(r+1)}) =
h_{l+2}^{(r+2)} / h_l^{(r)}$. -/
theorem recCoeffBeta_add_recCoeffAlpha_mul (w : ℤ → K) (r : ℤ) (l : ℕ)
    (h1 : detD w r l ≠ 0) (h2 : detD w r (l + 1) ≠ 0) (h3 : detD w (r + 1) (l + 1) ≠ 0)
    (h4 : detD w (r + 1) (l + 2) ≠ 0) (h5 : detD w (r + 2) l ≠ 0)
    (h6 : detD w (r + 2) (l + 2) ≠ 0) (h7 : detD w (r + 3) (l + 1) ≠ 0) :
    (recCoeffBeta w (r + 1) (l + 1) + recCoeffAlpha w (r + 2) (l + 1)) *
        (recCoeffBeta w r l + recCoeffAlpha w (r + 1) l) =
      normH w (r + 2) (l + 2) / normH w r l := by
  have hA := recCoeffBeta_add_recCoeffAlpha w r l h1 h2 h3 h5
  have hB := recCoeffBeta_add_recCoeffAlpha w (r + 1) (l + 1) h3 h4
    (by simpa [show r + 1 + 1 = r + 2 by ring] using h6)
    (by simpa [show r + 1 + 2 = r + 3 by ring] using h7)
  rw [show r + 1 + 1 = r + 2 by ring] at hB
  rw [hA, hB, normH_def, normH_def, normH_def]
  have hh1 : detD w (r + 1) (l + 2) / detD w (r + 1) (l + 1) ≠ 0 := div_ne_zero h4 h3
  have hh2 : detD w r (l + 1) / detD w r l ≠ 0 := div_ne_zero h2 h1
  field_simp [h1, h2, h3, h4, h6, hh1, hh2]

/-- Telescoping product formula (`GW2.tex:1259`):
$\prod_{l=0}^{n-1} (\beta_{l+1}^{(r+1)} + \alpha_{l+1}^{(r+2)})
(\beta_l^{(r)} + \alpha_l^{(r+1)}) = D_{n+2}^{(r+2)} / (D_2^{(r+2)} D_n^{(r)})$. -/
theorem prod_recCoeffBeta_add_recCoeffAlpha_mul (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr : ∀ l ≤ n, detD w r l ≠ 0) (hDr1a : ∀ l < n, detD w (r + 1) (l + 1) ≠ 0)
    (hDr1b : ∀ l < n, detD w (r + 1) (l + 2) ≠ 0) (hDr2a : ∀ l < n, detD w (r + 2) l ≠ 0)
    (hDr2b : ∀ l ≤ n, detD w (r + 2) (l + 2) ≠ 0) (hDr3 : ∀ l < n, detD w (r + 3) (l + 1) ≠ 0) :
    ∏ l ∈ Finset.range n,
        (recCoeffBeta w (r + 1) (l + 1) + recCoeffAlpha w (r + 2) (l + 1)) *
          (recCoeffBeta w r l + recCoeffAlpha w (r + 1) l) =
      detD w (r + 2) (n + 2) / (detD w (r + 2) 2 * detD w r n) := by
  induction n with
  | zero => have hD2 : detD w (r + 2) 2 ≠ 0 := hDr2b 0 le_rfl; simp [hD2]
  | succ n ih =>
    have ih' := ih (fun l hl ↦ hDr l (Nat.le_succ_of_le hl))
      (fun l hl ↦ hDr1a l (Nat.lt_succ_of_lt hl)) (fun l hl ↦ hDr1b l (Nat.lt_succ_of_lt hl))
      (fun l hl ↦ hDr2a l (Nat.lt_succ_of_lt hl)) (fun l hl ↦ hDr2b l (Nat.le_succ_of_le hl))
      (fun l hl ↦ hDr3 l (Nat.lt_succ_of_lt hl))
    have hstep := recCoeffBeta_add_recCoeffAlpha_mul w r n (hDr n (Nat.le_succ n))
      (hDr (n + 1) le_rfl) (hDr1a n (Nat.lt_succ_self n)) (hDr1b n (Nat.lt_succ_self n))
      (hDr2a n (Nat.lt_succ_self n)) (hDr2b n (Nat.le_succ n)) (hDr3 n (Nat.lt_succ_self n))
    rw [Finset.prod_range_succ, ih', hstep, normH_def, normH_def]
    have h1 := hDr2b 0 (Nat.zero_le (n + 1)); have h2 := hDr n (Nat.le_succ n)
    have h3 := hDr (n + 1) le_rfl; have h4 := hDr2b n (Nat.le_succ n)
    have hh : detD w r (n + 1) / detD w r n ≠ 0 := div_ne_zero h3 h2
    field_simp [h1, h2, h3, h4, hh]

end CoeffIdentities

/-! ### Mixed $n, r$-Shift Identities -/

section MixedShifts

variable {K : Type*} [Field K]

/-- Mixed shift identity `[GW] (4.11)`:
$P_{n+1}(z; r) - z P_n(z; r-1) = \delta_n^{(r)} P_n(z; r)$. -/
theorem polyP_succ_sub_X_mul_shift_neg (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0) (hDm : detD w (r - 1) n ≠ 0) :
    polyP w r (n + 1) - Polynomial.X * polyP w (r - 1) n =
      Polynomial.C (recCoeffDelta w r n) * polyP w r n := by
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyP w r (n + 1)) (q := Polynomial.X * polyP w (r - 1) n)
    (s := Polynomial.C (recCoeffDelta w r n) * polyP w r n)
    (polyP_natDegree_le w r (n + 1)) (polyP_coeff_self hD1) (Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_X_le (R := K); have := polyP_natDegree_le w (r - 1) n; omega))
    (by rw [Polynomial.coeff_X_mul, polyP_coeff_self hDm])
    ((Polynomial.natDegree_C_mul_le _ _).trans (polyP_natDegree_le w r n))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_left hD1 hdeg fun k hk ↦ ?_)
  rw [slantedPairingPQ_sub_sub_C_mul_left, slantedPairingPQ_X_mul_left,
    slantedPairingPQ_polyP_X_pow hD1 (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    slantedPairingPQ_polyP_X_pow hDm hk, slantedPairingPQ_polyP_X_pow hD0 hk]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, recCoeffDelta_def]
    have hh := normH_ne_zero hD0 hD1; field_simp [hh]; ring
  · simp [hkn]

/-- Pure $r$-shift identity for `polyP`:
$P_{n+1}(z; r-2) - P_{n+1}(z; r) = -(\delta_n^{(r)} + \eta_n^{(r-2)}) P_n(z; r)$. -/
theorem polyP_shift_neg_two_sub (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0)
    (hDm1 : detD w (r - 1) n ≠ 0) (hDm2 : detD w (r - 2) (n + 1) ≠ 0) :
    polyP w (r - 2) (n + 1) - polyP w r (n + 1) =
      -Polynomial.C (recCoeffDelta w r n + recCoeffEta w (r - 2) n) * polyP w r n := by
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyP w (r - 2) (n + 1)) (q := polyP w r (n + 1))
    (s := -Polynomial.C (recCoeffDelta w r n + recCoeffEta w (r - 2) n) * polyP w r n)
    (polyP_natDegree_le w (r - 2) (n + 1))
    (polyP_coeff_self hDm2) (polyP_natDegree_le w r (n + 1)) (polyP_coeff_self hD1)
    (by rw [← map_neg]; exact (Polynomial.natDegree_C_mul_le _ _).trans (polyP_natDegree_le w r n))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_left hDm2 hdeg fun k hk ↦ ?_)
  rw [← map_neg, slantedPairingPQ_sub_sub_C_mul_left,
    slantedPairingPQ_polyP_X_pow hDm2 (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rcases k with _ | k
  · have hsum := detD_delta_add_eta_ratio w r n hDm1 hD1 hDm2
    simp only [recCoeffDelta_def, recCoeffEta_def, normH_def, show r - 2 + 2 = r by ring,
      show r - 2 - 1 = r - 3 by ring, show r - 2 + 1 = r - 1 by ring]
    rw [polyP_def, polyP_def, slantedPairingPQ_smul_left, slantedPairingPQ_smul_left, pow_zero,
      slantedPairingPQ_unnormPolyP_one_shift_two, slantedPairingPQ_unnormPolyP_one_shift_two,
      pow_succ]
    have hh : detD w r (n + 1) / detD w r n ≠ 0 := div_ne_zero hD1 hD0
    field_simp [hD1, hD0, hDm1, hDm2, hh] at hsum ⊢
    linear_combination (-1 : K) ^ n * hsum
  · rw [pow_succ']
    simp_rw [slantedPairingPQ_X_mul_right, show r - 2 + 2 = r by ring]
    rw [slantedPairingPQ_polyP_X_pow hD1 (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      slantedPairingPQ_polyP_X_pow hD0 (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; ring

/-- Mixed shift identity (`[GW]` (4.24)):
$Q_{n+1}(z; r) - z Q_n(z; r+2) = \beta_n^{(r)} Q_n(z; r)$. -/
theorem polyQ_succ_sub_X_mul_shift_two (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0) (hDp2 : detD w (r + 2) n ≠ 0) :
    polyQ w r (n + 1) - Polynomial.X * polyQ w (r + 2) n =
      Polynomial.C (recCoeffBeta w r n) * polyQ w r n := by
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyQ w r (n + 1)) (q := Polynomial.X * polyQ w (r + 2) n)
    (s := Polynomial.C (recCoeffBeta w r n) * polyQ w r n)
    (polyQ_natDegree_le w r (n + 1)) (polyQ_coeff_self hD1) (Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_X_le (R := K); have := polyQ_natDegree_le w (r + 2) n; omega))
    (by rw [Polynomial.coeff_X_mul, polyQ_coeff_self hDp2])
    ((Polynomial.natDegree_C_mul_le _ _).trans (polyQ_natDegree_le w r n))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_right hD1 hdeg fun k hk ↦ ?_)
  rw [slantedPairingPQ_sub_sub_C_mul_right, slantedPairingPQ_X_mul_right,
    slantedPairingPQ_X_pow_polyQ hD1 (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    slantedPairingPQ_X_pow_polyQ hDp2 hk, slantedPairingPQ_X_pow_polyQ hD0 hk]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, recCoeffBeta_def]
    have hh := normH_ne_zero hD0 hD1; field_simp [hh]; ring
  · simp [hkn]

/-- Mixed shift identity:
$Q_{n+1}(z; r) - z Q_n(z; r+1) = -\alpha_n^{(r)} Q_n(z; r-1)$. -/
theorem polyQ_succ_sub_X_mul_shift_one (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hDp : detD w (r + 1) n ≠ 0) (hDm : detD w (r - 1) n ≠ 0) :
    polyQ w r (n + 1) - Polynomial.X * polyQ w (r + 1) n =
      -Polynomial.C (recCoeffAlpha w r n) * polyQ w (r - 1) n := by
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyQ w r (n + 1)) (q := Polynomial.X * polyQ w (r + 1) n)
    (s := -Polynomial.C (recCoeffAlpha w r n) * polyQ w (r - 1) n)
    (polyQ_natDegree_le w r (n + 1)) (polyQ_coeff_self hD1) (Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_X_le (R := K); have := polyQ_natDegree_le w (r + 1) n; omega))
    (by rw [Polynomial.coeff_X_mul, polyQ_coeff_self hDp])
    (by rw [← map_neg]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (polyQ_natDegree_le w (r - 1) n))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_right hD1 hdeg fun k hk ↦ ?_)
  rw [← map_neg, slantedPairingPQ_sub_sub_C_mul_right,
    slantedPairingPQ_X_pow_polyQ hD1 (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    zero_sub]
  rcases k with _ | k
  · have hq1 := slantedPairingPQ_one_unnormPolyQ_shift_one w (r - 1) n
    have hq2 := slantedPairingPQ_one_unnormPolyQ_shift_one w (r + 1) n
    rw [show r - 1 + 1 = r by ring] at hq1
    rw [show r + 1 + 1 = r + 2 by ring] at hq2
    rw [pow_zero, slantedPairingPQ_X_mul_right, polyQ_def, polyQ_def,
      slantedPairingPQ_smul_right, slantedPairingPQ_smul_right, hq1, hq2, recCoeffAlpha_def]
    field_simp [hD1, hDp, hDm]; ring
  · rw [slantedPairingPQ_X_mul_right, pow_succ', slantedPairingPQ_X_mul_left,
      show r + 2 - 1 = r + 1 by ring, slantedPairingPQ_X_pow_polyQ hDp (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), slantedPairingPQ_X_mul_left,
      slantedPairingPQ_X_pow_polyQ hDm (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; ring

/-- Pure $r$-shift identity for `polyQ` in recurrence-coefficient form:
$Q_{n+1}(z; r+1) - Q_{n+1}(z; r) = -(\beta_n^{(r)} + \alpha_n^{(r+1)}) Q_n(z; r)$. -/
theorem polyQ_shift_one_sub (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hDp1 : detD w (r + 1) (n + 1) ≠ 0)
    (hD0 : detD w r n ≠ 0) (hDp2 : detD w (r + 2) n ≠ 0) :
    polyQ w (r + 1) (n + 1) - polyQ w r (n + 1) =
      -Polynomial.C (recCoeffBeta w r n + recCoeffAlpha w (r + 1) n) * polyQ w r n := by
  have h1 := polyQ_succ_sub_X_mul_shift_two w r n hD1 hD0 hDp2
  have h2 := polyQ_succ_sub_X_mul_shift_one w (r + 1) n hDp1
    (by simpa [show r + 1 + 1 = r + 2 by ring] using hDp2)
    (by simpa [show r + 1 - 1 = r by ring] using hD0)
  rw [show r + 1 + 1 = r + 2 by ring, show r + 1 - 1 = r by ring] at h2
  rw [map_add]; linear_combination h2 - h1

/-- Sharp norm-ratio form of the pure $r$-shift identity for `polyQ`:
$Q_{n+1}(z; r+1) - Q_{n+1}(z; r) = (h_{n+1}^{(r+1)} / h_n^{(r)}) Q_n(z; r)$. -/
theorem polyQ_shift_one_sub_norm (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hDp1 : detD w (r + 1) (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0) :
    polyQ w (r + 1) (n + 1) - polyQ w r (n + 1) =
      Polynomial.C (normH w (r + 1) (n + 1) / normH w r n) * polyQ w r n := by
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyQ w (r + 1) (n + 1)) (q := polyQ w r (n + 1))
    (s := Polynomial.C (normH w (r + 1) (n + 1) / normH w r n) * polyQ w r n)
    (polyQ_natDegree_le w (r + 1) (n + 1)) (polyQ_coeff_self hDp1)
    (polyQ_natDegree_le w r (n + 1)) (polyQ_coeff_self hD1)
    ((Polynomial.natDegree_C_mul_le _ _).trans (polyQ_natDegree_le w r n))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_right hD1 hdeg fun k hk ↦ ?_)
  rw [slantedPairingPQ_sub_sub_C_mul_right, slantedPairingPQ_X_pow_polyQ hD1 (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), slantedPairingPQ_X_pow_shift_right,
    slantedPairingPQ_X_pow_polyQ hDp1 (by omega), slantedPairingPQ_X_pow_polyQ hD0 hk]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte]; have hh := normH_ne_zero hD0 hD1; field_simp [hh]; ring
  · simp [hkn]

/-- Forward $2$-step $r$-shift identity for `polyP` (`1 ≤ n`):
$P_n(z; r+2) - P_n(z; r) = -(h_n^{(r)} / h_{n-1}^{(r+2)}) P_{n-1}(z; r+2)$. -/
theorem polyP_shift_two_sub (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hDp2 : detD w (r + 2) n ≠ 0) (hDp2m : detD w (r + 2) (n - 1) ≠ 0) (hDr : detD w r n ≠ 0) :
    polyP w (r + 2) n - polyP w r n =
      Polynomial.C (-normH w r n / normH w (r + 2) (n - 1)) * polyP w (r + 2) (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel] at hDp2m ⊢
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyP w (r + 2) (m + 1)) (q := polyP w r (m + 1))
    (s := Polynomial.C (-normH w r (m + 1) / normH w (r + 2) m) * polyP w (r + 2) m)
    (polyP_natDegree_le w (r + 2) (m + 1)) (polyP_coeff_self hDp2)
    (polyP_natDegree_le w r (m + 1)) (polyP_coeff_self hDr)
    ((Polynomial.natDegree_C_mul_le _ _).trans (polyP_natDegree_le w (r + 2) m))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_left hDp2 hdeg fun k hk ↦ ?_)
  rw [slantedPairingPQ_sub_sub_C_mul_left, slantedPairingPQ_polyP_X_pow hDp2 (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), slantedPairingPQ_X_pow_shift_left,
    show r + 2 - 2 = r by ring, slantedPairingPQ_polyP_X_pow hDr (by omega),
    slantedPairingPQ_polyP_X_pow hDp2m hk]
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte]; have hh := normH_ne_zero hDp2m hDp2; field_simp [hh]; ring
  · simp [hkm]

/-- Mixed shift identity (`[GW]` (4.14)):
$P_{n+1}(z; r) - z P_n(z; r+1) = ((h_{n+1}^{(r)} - h_n^{(r+1)}) / h_n^{(r+2)}) P_n(z; r+2)$. -/
theorem polyP_succ_sub_X_mul_shift_one (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hDp1 : detD w (r + 1) n ≠ 0)
    (hDp21 : detD w (r + 2) (n + 1) ≠ 0) (hDp20 : detD w (r + 2) n ≠ 0) :
    polyP w r (n + 1) - Polynomial.X * polyP w (r + 1) n =
      Polynomial.C ((normH w r (n + 1) - normH w (r + 1) n) / normH w (r + 2) n) *
        polyP w (r + 2) n := by
  have hdeg := natDegree_sub_sub_le_of_monic_succ
    (p := polyP w r (n + 1)) (q := Polynomial.X * polyP w (r + 1) n)
    (s := Polynomial.C ((normH w r (n + 1) - normH w (r + 1) n) / normH w (r + 2) n) *
      polyP w (r + 2) n)
    (polyP_natDegree_le w r (n + 1)) (polyP_coeff_self hD1) (Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_X_le (R := K); have := polyP_natDegree_le w (r + 1) n; omega))
    (by rw [Polynomial.coeff_X_mul, polyP_coeff_self hDp1])
    ((Polynomial.natDegree_C_mul_le _ _).trans (polyP_natDegree_le w (r + 2) n))
  refine sub_eq_zero.mp (eq_zero_of_slantedPairingPQ_left hDp21 hdeg fun k hk ↦ ?_)
  rw [slantedPairingPQ_sub_sub_C_mul_left, slantedPairingPQ_X_mul_left,
    show r + 2 - 1 = r + 1 by ring, slantedPairingPQ_X_pow_shift_left,
    show r + 2 - 2 = r by ring, slantedPairingPQ_polyP_X_pow hD1 (by omega),
    slantedPairingPQ_polyP_X_pow hDp1 hk, slantedPairingPQ_polyP_X_pow hDp20 hk]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte]; have hh := normH_ne_zero hDp20 hDp21; field_simp [hh]; ring
  · simp [hkn]

/-- Subleading shift identity Eq. (71):
$q_{n+1,1}^{(r)} - q_{n,1}^{(r+2)} = -h_n^{(r+2)} / h_n^{(r)}$. -/
theorem subLeadQ_succ_sub_shift_two (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0) (hDp2 : detD w (r + 2) n ≠ 0) :
    subLeadQ w r (n + 1) 1 - subLeadQ w (r + 2) n 1 = -normH w (r + 2) n / normH w r n := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff n)
    (polyQ_succ_sub_X_mul_shift_two w r n hD1 hD0 hDp2)
  rw [Polynomial.coeff_sub, coeff_X_mul_polyQ, Polynomial.coeff_C_mul,
    polyQ_coeff_self hD0, mul_one, recCoeffBeta_def] at h
  rw [subLeadQ_of_le w r (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega]; exact h

end MixedShifts

/-! ### Pure-Degree Third-Order Recurrences (Theorem 8 & Proposition 2) -/

section PureDegreeRecurrences

variable {K : Type*} [Field K]

/-- Theorem 8 (Eq. (54)): third-order pure-degree
recurrence for `polyP` in terms of `recCoeffDelta` and `recCoeffEta`. -/
theorem polyP_pure_recurrence (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDm10 : detD w (r - 1) n ≠ 0)
    (hDm11 : detD w (r - 1) (n + 1) ≠ 0) (hDm12 : detD w (r - 1) (n + 2) ≠ 0)
    (hDm21 : detD w (r - 2) (n + 1) ≠ 0) :
    polyP w r (n + 3) -
        Polynomial.C (recCoeffDelta w r (n + 2) + recCoeffDelta w (r - 1) (n + 1)) *
          polyP w r (n + 2) +
        (Polynomial.C (recCoeffDelta w (r - 1) (n + 1) * recCoeffDelta w r (n + 1)) -
          Polynomial.X ^ 2) * polyP w r (n + 1) +
        Polynomial.C (recCoeffDelta w r n + recCoeffEta w (r - 2) n) *
          Polynomial.X ^ 2 * polyP w r n = 0 := by
  have hA := polyP_succ_sub_X_mul_shift_neg w r (n + 2) hDr3 hDr2 hDm12
  rw [show n + 2 + 1 = n + 3 by omega] at hA
  have hB := polyP_succ_sub_X_mul_shift_neg w (r - 1) (n + 1) hDm12 hDm11
    (by simpa [show r - 1 - 1 = r - 2 by ring] using hDm21)
  rw [show r - 1 - 1 = r - 2 by ring, show n + 1 + 1 = n + 2 by omega] at hB
  have hC := polyP_succ_sub_X_mul_shift_neg w r (n + 1) hDr2 hDr1 hDm11
  rw [show n + 1 + 1 = n + 2 by omega] at hC
  have hD := polyP_shift_neg_two_sub w r n hDr1 hDr0 hDm10 hDm21
  simp only [map_add, map_mul] at hD ⊢
  linear_combination hA + Polynomial.X * hB -
    Polynomial.C (recCoeffDelta w (r - 1) (n + 1)) * hC + Polynomial.X ^ 2 * hD

/-- Norm-ratio form of the pure-degree recurrence Eq. (60) for `polyP`. -/
theorem polyP_pure_recurrence_norm (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDm10 : detD w (r - 1) n ≠ 0)
    (hDm11 : detD w (r - 1) (n + 1) ≠ 0) (hDm12 : detD w (r - 1) (n + 2) ≠ 0)
    (hDm21 : detD w (r - 2) (n + 1) ≠ 0) :
    polyP w r (n + 3) +
        Polynomial.C (normH w (r - 1) (n + 2) / normH w r (n + 2) +
          normH w (r - 2) (n + 1) / normH w (r - 1) (n + 1)) * polyP w r (n + 2) +
        (Polynomial.C (normH w (r - 2) (n + 1) / normH w r (n + 1)) - Polynomial.X ^ 2) *
          polyP w r (n + 1) -
        Polynomial.C (normH w (r - 2) (n + 1) / normH w r n) *
          Polynomial.X ^ 2 * polyP w r n = 0 := by
  have hrec := polyP_pure_recurrence w r n hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21
  have hc1 : -(recCoeffDelta w r (n + 2) + recCoeffDelta w (r - 1) (n + 1)) =
      normH w (r - 1) (n + 2) / normH w r (n + 2) +
        normH w (r - 2) (n + 1) / normH w (r - 1) (n + 1) := by
    rw [recCoeffDelta_def, recCoeffDelta_def, show r - 1 - 1 = r - 2 by ring]; ring
  have hc1' : recCoeffDelta w r (n + 2) + recCoeffDelta w (r - 1) (n + 1) =
      -(normH w (r - 1) (n + 2) / normH w r (n + 2) +
        normH w (r - 2) (n + 1) / normH w (r - 1) (n + 1)) := by
    linear_combination -hc1
  have hc2 : recCoeffDelta w (r - 1) (n + 1) * recCoeffDelta w r (n + 1) =
      normH w (r - 2) (n + 1) / normH w r (n + 1) := by
    have hh := normH_ne_zero hDm11 hDm12
    rw [recCoeffDelta_def, recCoeffDelta_def, show r - 1 - 1 = r - 2 by ring]
    field_simp [hh]
  have hc3 := recCoeffDelta_add_recCoeffEta w r n hDm10 hDr1 hDm21 hDr0
  rw [hc1', hc2, hc3] at hrec; simp only [neg_div, map_neg] at hrec; linear_combination hrec

/-- Recurrence-coefficient form of Proposition 2 (`GW2.tex:1377`) for `polyQ`. -/
theorem polyQ_pure_recurrence (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDr11 : detD w (r + 1) (n + 1) ≠ 0)
    (hDr12 : detD w (r + 1) (n + 2) ≠ 0) (hDr20 : detD w (r + 2) n ≠ 0)
    (hDr21 : detD w (r + 2) (n + 1) ≠ 0) (hDr22 : detD w (r + 2) (n + 2) ≠ 0)
    (hDr31 : detD w (r + 3) (n + 1) ≠ 0) :
    polyQ w r (n + 3) - (Polynomial.X + Polynomial.C (recCoeffBeta w r (n + 2))) *
        polyQ w r (n + 2) +
        Polynomial.C (recCoeffBeta w r (n + 1) + recCoeffAlpha w (r + 1) (n + 1) +
          recCoeffBeta w (r + 1) (n + 1) + recCoeffAlpha w (r + 2) (n + 1)) *
          Polynomial.X * polyQ w r (n + 1) -
        Polynomial.C ((recCoeffBeta w (r + 1) (n + 1) + recCoeffAlpha w (r + 2) (n + 1)) *
          (recCoeffBeta w r n + recCoeffAlpha w (r + 1) n)) *
          Polynomial.X * polyQ w r n = 0 := by
  have hA := polyQ_succ_sub_X_mul_shift_two w r (n + 2) hDr3 hDr2 hDr22
  have hB := polyQ_shift_one_sub w (r + 1) (n + 1) hDr12
    (by simpa [show r + 1 + 1 = r + 2 by ring] using hDr22) hDr11
    (by simpa [show r + 1 + 2 = r + 3 by ring] using hDr31)
  have hC := polyQ_shift_one_sub w r (n + 1) hDr2 hDr12 hDr1 hDr21
  have hD := polyQ_shift_one_sub w r n hDr1 hDr11 hDr0 hDr20
  rw [show r + 1 + 1 = r + 2 by ring, map_add] at hB
  rw [map_add] at hC hD
  simp only [map_add, map_mul]
  linear_combination hA + Polynomial.X * hB + Polynomial.X * hC -
    (Polynomial.C (recCoeffBeta w (r + 1) (n + 1)) +
      Polynomial.C (recCoeffAlpha w (r + 2) (n + 1))) * Polynomial.X * hD

/-- Proposition 2 (Eq. (62)): norm-ratio third-order pure-degree
recurrence for `polyQ`. -/
theorem polyQ_pure_recurrence_norm (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDr11 : detD w (r + 1) (n + 1) ≠ 0)
    (hDr12 : detD w (r + 1) (n + 2) ≠ 0) (hDr20 : detD w (r + 2) n ≠ 0)
    (hDr21 : detD w (r + 2) (n + 1) ≠ 0) (hDr22 : detD w (r + 2) (n + 2) ≠ 0)
    (hDr31 : detD w (r + 3) (n + 1) ≠ 0) :
    polyQ w r (n + 3) -
        (Polynomial.X - Polynomial.C (normH w (r + 2) (n + 2) / normH w r (n + 2))) *
          polyQ w r (n + 2) -
        Polynomial.C (normH w (r + 1) (n + 2) / normH w r (n + 1) +
          normH w (r + 2) (n + 2) / normH w (r + 1) (n + 1)) *
          Polynomial.X * polyQ w r (n + 1) -
        Polynomial.C (normH w (r + 2) (n + 2) / normH w r n) *
          Polynomial.X * polyQ w r n = 0 := by
  have hrec := polyQ_pure_recurrence w r n hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31
  have hba1 := recCoeffBeta_add_recCoeffAlpha w r (n + 1) hDr1 hDr2 hDr12 hDr21
  have hba2 := recCoeffBeta_add_recCoeffAlpha w (r + 1) (n + 1) hDr11 hDr12
    (by simpa [show r + 1 + 1 = r + 2 by ring] using hDr22)
    (by simpa [show r + 1 + 2 = r + 3 by ring] using hDr31)
  rw [show r + 1 + 1 = r + 2 by ring] at hba2
  have hmul := recCoeffBeta_add_recCoeffAlpha_mul w r n hDr0 hDr1 hDr11 hDr12 hDr20 hDr22 hDr31
  rw [recCoeffBeta_def w r (n + 2), show recCoeffBeta w r (n + 1) +
      recCoeffAlpha w (r + 1) (n + 1) + recCoeffBeta w (r + 1) (n + 1) +
      recCoeffAlpha w (r + 2) (n + 1) =
      -(normH w (r + 1) (n + 2) / normH w r (n + 1) +
        normH w (r + 2) (n + 2) / normH w (r + 1) (n + 1)) by linear_combination hba1 + hba2,
    hmul] at hrec
  simp only [neg_div, map_neg] at hrec; linear_combination hrec

/-- Theorem 8 (Eq. (55)): third-order pure-degree
recurrence for the reciprocal polynomial `recipPoly n (polyQ w r n)`. -/
theorem recipPoly_polyQ_pure_recurrence (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDr11 : detD w (r + 1) (n + 1) ≠ 0)
    (hDr12 : detD w (r + 1) (n + 2) ≠ 0) (hDr20 : detD w (r + 2) n ≠ 0)
    (hDr21 : detD w (r + 2) (n + 1) ≠ 0) (hDr22 : detD w (r + 2) (n + 2) ≠ 0)
    (hDr31 : detD w (r + 3) (n + 1) ≠ 0) :
    recipPoly (n + 3) (polyQ w r (n + 3)) -
        (1 + Polynomial.C (recCoeffBeta w r (n + 2)) * Polynomial.X) *
          recipPoly (n + 2) (polyQ w r (n + 2)) +
        Polynomial.C (recCoeffBeta w r (n + 1) + recCoeffAlpha w (r + 1) (n + 1) +
          recCoeffBeta w (r + 1) (n + 1) + recCoeffAlpha w (r + 2) (n + 1)) *
          Polynomial.X * recipPoly (n + 1) (polyQ w r (n + 1)) -
        Polynomial.C ((recCoeffBeta w (r + 1) (n + 1) + recCoeffAlpha w (r + 2) (n + 1)) *
          (recCoeffBeta w r n + recCoeffAlpha w (r + 1) n)) *
          Polynomial.X ^ 2 * recipPoly n (polyQ w r n) = 0 :=
  recipPoly_of_polyQ_recurrence w r n _ _ _
    (polyQ_pure_recurrence w r n hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31)

/-- Norm-ratio form of the reciprocal pure-degree recurrence Eq. (61). -/
theorem recipPoly_polyQ_pure_recurrence_norm (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDr11 : detD w (r + 1) (n + 1) ≠ 0)
    (hDr12 : detD w (r + 1) (n + 2) ≠ 0) (hDr20 : detD w (r + 2) n ≠ 0)
    (hDr21 : detD w (r + 2) (n + 1) ≠ 0) (hDr22 : detD w (r + 2) (n + 2) ≠ 0)
    (hDr31 : detD w (r + 3) (n + 1) ≠ 0) :
    recipPoly (n + 3) (polyQ w r (n + 3)) -
        (1 - Polynomial.C (normH w (r + 2) (n + 2) / normH w r (n + 2)) * Polynomial.X) *
          recipPoly (n + 2) (polyQ w r (n + 2)) -
        Polynomial.C (normH w (r + 1) (n + 2) / normH w r (n + 1) +
          normH w (r + 2) (n + 2) / normH w (r + 1) (n + 1)) *
          Polynomial.X * recipPoly (n + 1) (polyQ w r (n + 1)) -
        Polynomial.C (normH w (r + 2) (n + 2) / normH w r n) *
          Polynomial.X ^ 2 * recipPoly n (polyQ w r n) = 0 := by
  have h := recipPoly_of_polyQ_recurrence w r n
    (-(normH w (r + 2) (n + 2) / normH w r (n + 2)))
    (-(normH w (r + 1) (n + 2) / normH w r (n + 1) +
      normH w (r + 2) (n + 2) / normH w (r + 1) (n + 1)))
    (normH w (r + 2) (n + 2) / normH w r n) (by
      have h0 := polyQ_pure_recurrence_norm w r n hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22
        hDr31
      simp only [map_neg]; linear_combination h0)
  simp only [map_neg] at h; linear_combination h

end PureDegreeRecurrences

/-! ### Subleading Coefficient Recurrences (`GW2.tex:1310--1333`) -/

section SubLeadRecurrences

variable {K : Type*} [Field K]

/-- Subleading $p_{n,1}$ recurrence Eq. (76). -/
theorem subLeadP_succ3_sub_one (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDm10 : detD w (r - 1) n ≠ 0)
    (hDm11 : detD w (r - 1) (n + 1) ≠ 0) (hDm12 : detD w (r - 1) (n + 2) ≠ 0)
    (hDm21 : detD w (r - 2) (n + 1) ≠ 0) :
    subLeadP w r (n + 3) 1 - subLeadP w r (n + 1) 1 =
      recCoeffDelta w r (n + 2) + recCoeffDelta w (r - 1) (n + 1) -
        recCoeffDelta w r n - recCoeffEta w (r - 2) n := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff (n + 2))
    (polyP_pure_recurrence w r n hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21)
  have hdeg1 : (polyP w r (n + 1)).coeff (n + 2) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((polyP_natDegree_le w r (n + 1)).trans_lt (by omega))
  have hX2 : (Polynomial.X ^ 2 * polyP w r (n + 1)).coeff (n + 2) = subLeadP w r (n + 1) 1 := by
    have := coeff_X_pow_mul_seqSubLead (polyP w r) 2 (n + 1) 1 (by omega); simp
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, sub_mul, mul_assoc, hdeg1, mul_zero, hX2,
    Polynomial.coeff_X_pow_mul, polyP_coeff_self hDr2, polyP_coeff_self hDr0, mul_one] at h
  rw [subLeadP_of_le w r (by omega : 1 ≤ n + 3), show n + 3 - 1 = n + 2 by omega]
  linear_combination h

/-- Subleading $p_{n,2}$ recurrence Eq. (77). -/
theorem subLeadP_succ3_sub_two (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDm10 : detD w (r - 1) n ≠ 0)
    (hDm11 : detD w (r - 1) (n + 1) ≠ 0) (hDm12 : detD w (r - 1) (n + 2) ≠ 0)
    (hDm21 : detD w (r - 2) (n + 1) ≠ 0) :
    subLeadP w r (n + 3) 2 - subLeadP w r (n + 1) 2 =
      (recCoeffDelta w r (n + 2) + recCoeffDelta w (r - 1) (n + 1)) * subLeadP w r (n + 2) 1 -
        recCoeffDelta w (r - 1) (n + 1) * recCoeffDelta w r (n + 1) -
        (recCoeffDelta w r n + recCoeffEta w (r - 2) n) * subLeadP w r n 1 := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff (n + 1))
    (polyP_pure_recurrence w r n hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21)
  have hX2p1 : (Polynomial.X ^ 2 * polyP w r (n + 1)).coeff (n + 1) =
      subLeadP w r (n + 1) 2 := by
    have := coeff_X_pow_mul_seqSubLead (polyP w r) 2 (n + 1) 2 (by omega)
    simpa [show n + 1 + 2 - 2 = n + 1 by omega] using this
  have hX2p0 : (Polynomial.X ^ 2 * polyP w r n).coeff (n + 1) = subLeadP w r n 1 := by
    have := coeff_X_pow_mul_seqSubLead (polyP w r) 2 n 1 (by omega)
    simpa [show n + 2 - 1 = n + 1 by omega] using this
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, sub_mul, mul_assoc, hX2p1, hX2p0, polyP_coeff_self hDr1, mul_one] at h
  rw [subLeadP_of_le w r (by omega : 2 ≤ n + 3), subLeadP_of_le w r (by omega : 1 ≤ n + 2),
    show n + 3 - 2 = n + 1 by omega, show n + 2 - 1 = n + 1 by omega]
  linear_combination h

/-- Subleading $p_{n,3}$ recurrence Eq. (78). -/
theorem subLeadP_succ3_sub_three (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDm10 : detD w (r - 1) n ≠ 0)
    (hDm11 : detD w (r - 1) (n + 1) ≠ 0) (hDm12 : detD w (r - 1) (n + 2) ≠ 0)
    (hDm21 : detD w (r - 2) (n + 1) ≠ 0) :
    subLeadP w r (n + 3) 3 - subLeadP w r (n + 1) 3 =
      (recCoeffDelta w r (n + 2) + recCoeffDelta w (r - 1) (n + 1)) * subLeadP w r (n + 2) 2 -
        recCoeffDelta w (r - 1) (n + 1) * recCoeffDelta w r (n + 1) * subLeadP w r (n + 1) 1 -
        (recCoeffDelta w r n + recCoeffEta w (r - 2) n) * subLeadP w r n 2 := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff n)
    (polyP_pure_recurrence w r n hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21)
  have hX2p1 : (Polynomial.X ^ 2 * polyP w r (n + 1)).coeff n = subLeadP w r (n + 1) 3 := by
    have := coeff_X_pow_mul_seqSubLead (polyP w r) 2 (n + 1) 3 (by omega)
    simpa [show n + 1 + 2 - 3 = n by omega] using this
  have hX2p0 : (Polynomial.X ^ 2 * polyP w r n).coeff n = subLeadP w r n 2 := by
    have := coeff_X_pow_mul_seqSubLead (polyP w r) 2 n 2 (by omega)
    simpa [show n + 2 - 2 = n by omega] using this
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, sub_mul, mul_assoc, hX2p1, hX2p0] at h
  rw [subLeadP_of_le w r (by omega : 3 ≤ n + 3), subLeadP_of_le w r (by omega : 2 ≤ n + 2),
    subLeadP_of_le w r (by omega : 1 ≤ n + 1), show n + 3 - 3 = n by omega,
    show n + 2 - 2 = n by omega, show n + 1 - 1 = n by omega]
  linear_combination h

/-- Subleading $q_{n,1}$ recurrence Eq. (79) (`1 ≤ n`). -/
theorem subLeadQ_succ_sub_one (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hDr0 : detD w r (n - 1) ≠ 0) (hDr1 : detD w r n ≠ 0) (hDr2 : detD w r (n + 1) ≠ 0)
    (hDr10 : detD w (r + 1) (n - 1) ≠ 0) (hDr11 : detD w (r + 1) n ≠ 0)
    (hDr20 : detD w (r + 2) (n - 1) ≠ 0) (hDr21 : detD w (r + 2) n ≠ 0)
    (hDr30 : detD w (r + 3) (n - 1) ≠ 0) :
    subLeadQ w r (n + 1) 1 - subLeadQ w r n 1 =
      recCoeffBeta w r n - recCoeffBeta w r (n - 1) - recCoeffAlpha w (r + 1) (n - 1) -
        recCoeffBeta w (r + 1) (n - 1) - recCoeffAlpha w (r + 2) (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel] at hDr0 hDr10 hDr20 hDr30 ⊢
  have h1 := congr_arg (fun p : Polynomial K ↦ p.coeff (m + 1))
    (polyQ_succ_sub_X_mul_shift_two w r (m + 1) hDr2 hDr1 hDr21)
  rw [Polynomial.coeff_sub, coeff_X_mul_polyQ, Polynomial.coeff_C_mul,
    polyQ_coeff_self hDr1, mul_one] at h1
  have h2 := congr_arg (fun p : Polynomial K ↦ p.coeff m)
    (polyQ_shift_one_sub w (r + 1) m hDr11 (by simpa [show r + 1 + 1 = r + 2 by ring] using hDr21)
      hDr10 (by simpa [show r + 1 + 2 = r + 3 by ring] using hDr30))
  rw [Polynomial.coeff_sub, show r + 1 + 1 = r + 2 by ring, neg_mul, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, polyQ_coeff_self hDr10, mul_one] at h2
  have h3 := congr_arg (fun p : Polynomial K ↦ p.coeff m)
    (polyQ_shift_one_sub w r m hDr1 hDr11 hDr0 hDr20)
  rw [Polynomial.coeff_sub, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
    polyQ_coeff_self hDr0, mul_one] at h3
  have hs1 := subLeadQ_of_le w (r + 2) (by omega : 1 ≤ m + 1)
  have hs2 := subLeadQ_of_le w (r + 1) (by omega : 1 ≤ m + 1)
  simp only [Nat.add_sub_cancel] at hs1 hs2
  rw [subLeadQ_of_le w r (by omega : 1 ≤ m + 1 + 1), show m + 1 + 1 - 1 = m + 1 by omega,
    subLeadQ_of_le w r (by omega : 1 ≤ m + 1), show m + 1 - 1 = m by omega]
  rw [← hs1] at h2
  rw [← hs2] at h2 h3
  linear_combination h1 + h2 + h3

/-- Subleading $q_{n,2}$ recurrence (`GW2.tex:1325`, `2 ≤ n`). -/
theorem subLeadQ_succ_sub_two (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 2 ≤ n)
    (hDr0 : detD w r (n - 2) ≠ 0) (hDr1 : detD w r (n - 1) ≠ 0) (hDr2 : detD w r n ≠ 0)
    (hDr3 : detD w r (n + 1) ≠ 0) (hDr11 : detD w (r + 1) (n - 1) ≠ 0)
    (hDr12 : detD w (r + 1) n ≠ 0) (hDr20 : detD w (r + 2) (n - 2) ≠ 0)
    (hDr21 : detD w (r + 2) (n - 1) ≠ 0) (hDr22 : detD w (r + 2) n ≠ 0)
    (hDr31 : detD w (r + 3) (n - 1) ≠ 0) :
    subLeadQ w r (n + 1) 2 - subLeadQ w r n 2 =
      recCoeffBeta w r n * subLeadQ w r n 1 -
        (recCoeffBeta w r (n - 1) + recCoeffAlpha w (r + 1) (n - 1) +
          recCoeffBeta w (r + 1) (n - 1) + recCoeffAlpha w (r + 2) (n - 1)) *
          subLeadQ w r (n - 1) 1 +
        (recCoeffBeta w (r + 1) (n - 1) + recCoeffAlpha w (r + 2) (n - 1)) *
          (recCoeffBeta w r (n - 2) + recCoeffAlpha w (r + 1) (n - 2)) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 + 1 = m + 3 by omega] at hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31 ⊢
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff (m + 1))
    (polyQ_pure_recurrence w r m hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31)
  have hX2 : (Polynomial.X * polyQ w r (m + 2)).coeff (m + 1) = subLeadQ w r (m + 2) 2 := by
    simp
  simp only [add_mul, mul_assoc, Polynomial.coeff_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, hX2, Polynomial.coeff_X_mul,
    polyQ_coeff_self hDr0, mul_one] at h
  rw [subLeadQ_of_le w r (by omega : 2 ≤ m + 3), subLeadQ_of_le w r (by omega : 1 ≤ m + 2),
    subLeadQ_of_le w r (by omega : 1 ≤ m + 1), show m + 3 - 2 = m + 1 by omega,
    show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  linear_combination h

/-- Subleading $q_{n,3}$ recurrence Eq. (81) (`2 ≤ n`). -/
theorem subLeadQ_succ_sub_three (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 2 ≤ n)
    (hDr0 : detD w r (n - 2) ≠ 0) (hDr1 : detD w r (n - 1) ≠ 0) (hDr2 : detD w r n ≠ 0)
    (hDr3 : detD w r (n + 1) ≠ 0) (hDr11 : detD w (r + 1) (n - 1) ≠ 0)
    (hDr12 : detD w (r + 1) n ≠ 0) (hDr20 : detD w (r + 2) (n - 2) ≠ 0)
    (hDr21 : detD w (r + 2) (n - 1) ≠ 0) (hDr22 : detD w (r + 2) n ≠ 0)
    (hDr31 : detD w (r + 3) (n - 1) ≠ 0) :
    subLeadQ w r (n + 1) 3 - subLeadQ w r n 3 =
      recCoeffBeta w r n * subLeadQ w r n 2 -
        (recCoeffBeta w r (n - 1) + recCoeffAlpha w (r + 1) (n - 1) +
          recCoeffBeta w (r + 1) (n - 1) + recCoeffAlpha w (r + 2) (n - 1)) *
          subLeadQ w r (n - 1) 2 +
        (recCoeffBeta w (r + 1) (n - 1) + recCoeffAlpha w (r + 2) (n - 1)) *
          (recCoeffBeta w r (n - 2) + recCoeffAlpha w (r + 1) (n - 2)) *
          subLeadQ w r (n - 2) 1 := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 + 1 = m + 3 by omega] at hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31 ⊢
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff m)
    (polyQ_pure_recurrence w r m hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31)
  have hX2 : (Polynomial.X * polyQ w r (m + 2)).coeff m = subLeadQ w r (m + 2) 3 := by
    have := coeff_X_pow_mul_seqSubLead (polyQ w r) 1 (m + 2) 3 (by omega)
    simpa [show m + 2 + 1 - 3 = m by omega] using this
  have hX1 : (Polynomial.X * polyQ w r (m + 1)).coeff m = subLeadQ w r (m + 1) 2 := by
    have := coeff_X_pow_mul_seqSubLead (polyQ w r) 1 (m + 1) 2 (by omega)
    simpa [show m + 1 + 1 - 2 = m by omega] using this
  simp only [add_mul, mul_assoc, Polynomial.coeff_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, hX2, hX1, coeff_X_mul_polyQ] at h
  rw [subLeadQ_of_le w r (by omega : 3 ≤ m + 3), subLeadQ_of_le w r (by omega : 2 ≤ m + 2),
    show m + 3 - 3 = m by omega, show m + 2 - 2 = m by omega]
  linear_combination h

end SubLeadRecurrences

/-! ### Atomic Pure/Mixed Recurrences and Section 8 Derivative Recurrence -/

section AtomicAndDeriv

variable {K : Type*} [Field K]

/-- Atomic pure-$n$ difference Eq. (95) for `subLeadP` (`1 ≤ n`). -/
theorem subLeadP_add_two_sub (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hDr0 : detD w r (n - 1) ≠ 0) (hDr1 : detD w r n ≠ 0) (hDr2 : detD w r (n + 1) ≠ 0)
    (hDr3 : detD w r (n + 2) ≠ 0) (hDm10 : detD w (r - 1) (n - 1) ≠ 0)
    (hDm11 : detD w (r - 1) n ≠ 0) (hDm12 : detD w (r - 1) (n + 1) ≠ 0)
    (hDm21 : detD w (r - 2) n ≠ 0) :
    subLeadP w r (n + 2) 1 - subLeadP w r n 1 =
      -normH w (r - 1) (n + 1) / normH w r (n + 1) -
        normH w (r - 2) n / normH w (r - 1) n + normH w (r - 2) n / normH w r (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega,
    show m + 1 + 2 = m + 3 by omega] at hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21 ⊢
  rw [subLeadP_succ3_sub_one w r m hDr0 hDr1 hDr2 hDr3 hDm10 hDm11 hDm12 hDm21,
    show recCoeffDelta w r (m + 2) + recCoeffDelta w (r - 1) (m + 1) - recCoeffDelta w r m -
        recCoeffEta w (r - 2) m =
      recCoeffDelta w r (m + 2) + recCoeffDelta w (r - 1) (m + 1) -
        (recCoeffDelta w r m + recCoeffEta w (r - 2) m) by ring,
    recCoeffDelta_add_recCoeffEta w r m hDm10 hDr1 hDm21 hDr0,
    recCoeffDelta_def, recCoeffDelta_def, show r - 1 - 1 = r - 2 by ring]; ring

/-- Atomic pure-$r$ shift Eq. (98) for `subLeadQ` (`1 ≤ n`). -/
theorem subLeadQ_shift_one_sub (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hD1 : detD w r n ≠ 0) (hDp1 : detD w (r + 1) n ≠ 0) (hD0 : detD w r (n - 1) ≠ 0) :
    subLeadQ w (r + 1) n 1 - subLeadQ w r n 1 = normH w (r + 1) n / normH w r (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel] at hD0 ⊢
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff m)
    (polyQ_shift_one_sub_norm w r m hD1 hDp1 hD0)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyQ_coeff_self hD0, mul_one] at h
  rw [subLeadQ_of_le w (r + 1) (by omega : 1 ≤ m + 1), subLeadQ_of_le w r (by omega : 1 ≤ m + 1),
    show m + 1 - 1 = m by omega]; exact h

/-- Atomic pure-$n$ difference Eq. (96) for `subLeadQ` (`1 ≤ n`). -/
theorem subLeadQ_succ_sub (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hDr0 : detD w r (n - 1) ≠ 0) (hDr1 : detD w r n ≠ 0) (hDr2 : detD w r (n + 1) ≠ 0)
    (hDr10 : detD w (r + 1) (n - 1) ≠ 0) (hDr11 : detD w (r + 1) n ≠ 0)
    (hDr21 : detD w (r + 2) n ≠ 0) :
    subLeadQ w r (n + 1) 1 - subLeadQ w r n 1 =
      -normH w (r + 2) n / normH w r n + normH w (r + 1) n / normH w r (n - 1) +
        normH w (r + 2) n / normH w (r + 1) (n - 1) := by
  have h1 := subLeadQ_succ_sub_shift_two w r n hDr2 hDr1 hDr21
  have h2 := subLeadQ_shift_one_sub w (r + 1) hn hDr11
    (by simpa [show r + 1 + 1 = r + 2 by ring] using hDr21) hDr10
  rw [show r + 1 + 1 = r + 2 by ring] at h2
  have h3 := subLeadQ_shift_one_sub w r hn hDr1 hDr11 hDr0
  linear_combination h1 + h2 + h3

/-- Atomic $2$-step pure-$r$ difference (`GW2.tex:1416`) for `subLeadP` (`1 ≤ n`). -/
theorem subLeadP_shift_two_sub (w : ℤ → K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hDp2 : detD w (r + 2) n ≠ 0) (hDp2m : detD w (r + 2) (n - 1) ≠ 0) (hDr : detD w r n ≠ 0) :
    subLeadP w (r + 2) n 1 - subLeadP w r n 1 = -normH w r n / normH w (r + 2) (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel] at hDp2m ⊢
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff m)
    (polyP_shift_two_sub w r hn hDp2 hDp2m hDr)
  simp only [Nat.add_sub_cancel] at h
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyP_coeff_self hDp2m, mul_one] at h
  rw [subLeadP_of_le w (r + 2) (by omega : 1 ≤ m + 1), subLeadP_of_le w r (by omega : 1 ≤ m + 1),
    show m + 1 - 1 = m by omega]; exact h

/-- Mixed $n, r$-shift Eq. (99) for `subLeadQ`. -/
theorem subLeadQ_mixed_shift_single (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0) (hDp2 : detD w (r + 2) n ≠ 0) :
    subLeadQ w r (n + 1) 1 - subLeadQ w (r + 2) n 1 = -normH w (r + 2) n / normH w r n :=
  subLeadQ_succ_sub_shift_two w r n hD1 hD0 hDp2

/-- Mixed $n, r$-shift Eq. (100) (`[GW]` (4.11)) for `subLeadP`. -/
theorem subLeadP_mixed_shift_single (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hD0 : detD w r n ≠ 0) (hDm : detD w (r - 1) n ≠ 0) :
    subLeadP w r (n + 1) 1 - subLeadP w (r - 1) n 1 = -normH w (r - 1) n / normH w r n := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff n)
    (polyP_succ_sub_X_mul_shift_neg w r n hD1 hD0 hDm)
  rw [Polynomial.coeff_sub, coeff_X_mul_polyP, Polynomial.coeff_C_mul, polyP_coeff_self hD0,
    mul_one, recCoeffDelta_def] at h
  rw [subLeadP_of_le w r (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega]; exact h

/-- Mixed $n, r$-shift Eq. (101) (`[GW]` (4.14)) for `subLeadP`. -/
theorem subLeadP_mixed_shift_double (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hDp1 : detD w (r + 1) n ≠ 0)
    (hDp21 : detD w (r + 2) (n + 1) ≠ 0) (hDp20 : detD w (r + 2) n ≠ 0) :
    subLeadP w r (n + 1) 1 - subLeadP w (r + 1) n 1 =
      -normH w (r + 1) n / normH w (r + 2) n + normH w r (n + 1) / normH w (r + 2) n := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff n)
    (polyP_succ_sub_X_mul_shift_one w r n hD1 hDp1 hDp21 hDp20)
  rw [Polynomial.coeff_sub, coeff_X_mul_polyP, Polynomial.coeff_C_mul, polyP_coeff_self hDp20,
    mul_one] at h
  rw [subLeadP_of_le w r (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega, h]; ring

/-- Mixed $n, r$-shift Eq. (102) (`[GW]` (4.27)) for `subLeadQ`. -/
theorem subLeadQ_mixed_shift_double (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hD1 : detD w r (n + 1) ≠ 0) (hDp : detD w (r + 1) n ≠ 0)
    (hDm0 : detD w (r - 1) n ≠ 0) (hDm1 : detD w (r - 1) (n + 1) ≠ 0) :
    subLeadQ w r (n + 1) 1 - subLeadQ w (r + 1) n 1 =
      -normH w (r + 1) n / normH w (r - 1) n + normH w r (n + 1) / normH w (r - 1) n := by
  have h := congr_arg (fun p : Polynomial K ↦ p.coeff n)
    (polyQ_succ_sub_X_mul_shift_one w r n hD1 hDp hDm0)
  rw [Polynomial.coeff_sub, coeff_X_mul_polyQ, neg_mul, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, polyQ_coeff_self hDm0, mul_one] at h
  rw [subLeadQ_of_le w r (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega, h,
    recCoeffAlpha_def, normH_def, normH_def, normH_def]
  have hd := detD_dodgson w r n
  have hh : detD w (r - 1) (n + 1) / detD w (r - 1) n ≠ 0 := div_ne_zero hDm1 hDm0
  rw [show n + 1 + 1 = n + 2 by omega]
  field_simp [hD1, hDp, hDm0, hDm1, hh]
  linear_combination -hd

/-- Section 8 (`GW2.tex:4578--4579`): differentiating `polyQ_pure_recurrence_norm` and evaluating
at `z = 0`. -/
theorem polyQ_derivative_eval_zero_recurrence (w : ℤ → K) (r : ℤ) (n : ℕ)
    (hDr0 : detD w r n ≠ 0) (hDr1 : detD w r (n + 1) ≠ 0) (hDr2 : detD w r (n + 2) ≠ 0)
    (hDr3 : detD w r (n + 3) ≠ 0) (hDr11 : detD w (r + 1) (n + 1) ≠ 0)
    (hDr12 : detD w (r + 1) (n + 2) ≠ 0) (hDr20 : detD w (r + 2) n ≠ 0)
    (hDr21 : detD w (r + 2) (n + 1) ≠ 0) (hDr22 : detD w (r + 2) (n + 2) ≠ 0)
    (hDr31 : detD w (r + 3) (n + 1) ≠ 0) :
    (polyQ w r (n + 3)).derivative.eval 0 +
        (normH w (r + 2) (n + 2) / normH w r (n + 2)) *
          (polyQ w r (n + 2)).derivative.eval 0 =
      (polyQ w r (n + 2)).eval 0 +
        (normH w (r + 1) (n + 2) / normH w r (n + 1) +
          normH w (r + 2) (n + 2) / normH w (r + 1) (n + 1)) * (polyQ w r (n + 1)).eval 0 +
        (normH w (r + 2) (n + 2) / normH w r n) * (polyQ w r n).eval 0 := by
  have h := congr_arg (fun p : Polynomial K ↦ p.derivative.eval 0)
    (polyQ_pure_recurrence_norm w r n hDr0 hDr1 hDr2 hDr3 hDr11 hDr12 hDr20 hDr21 hDr22 hDr31)
  simp only [Polynomial.derivative_zero, Polynomial.eval_zero, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    zero_mul, zero_sub, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at h
  linear_combination h

end AtomicAndDeriv

end Papers.arxiv_2607_00231
