module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht Verbeken, Arne Vanhoyweghen, Vincent
   Ginis, "Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products",
   arXiv:2610.26596, https://arxiv.org/abs/2610.26596v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26596.MainTheorem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Fuss–Catalan Product Numerators, Integer Series Convolutions, and Unit-Jump Identities

Positive-integer factorizations of scaled Fuss–Catalan product numerators, generating-series
interpretation of endpoint logarithmic series via marked positive meanders, integer sequence and
power-series convolution representations for weak and strict excursion series, and unit-downward
jump (`q = 1`) Fuss–Catalan and Raney specializations, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26596.weak_product_numerator_pos_nat`,
  `Papers.arxiv_2610_26596.strict_product_numerator_pos_nat`: scaled Fuss–Catalan product
  numerators factor into products of positive integers.
- `Papers.arxiv_2610_26596.mul_coeff_logEndpointUp_eq_card_markedPosMeander`,
  `Papers.arxiv_2610_26596.mul_coeff_logEndpointDown_eq_card_markedPosMeander`,
  `Papers.arxiv_2610_26596.two_mul_coeff_four_logEndpointUp_4_3_2`: generating-series bridge from
  `r L_r^↑(t)` and `r L_r^↓(t)` to marked positive meanders, plus the `(+4, -3)` benchmark.
- `Papers.arxiv_2610_26596.intSeqA`, `Papers.arxiv_2610_26596.intSeqD`,
  `Papers.arxiv_2610_26596.intSeriesA`, `Papers.arxiv_2610_26596.intSeriesD`,
  `Papers.arxiv_2610_26596.weakExcursionSeries_eq_sum_intSeriesA`,
  `Papers.arxiv_2610_26596.strictExcursionSeries_eq_sum_intSeriesD`: computable integer sequences
  `A_r(v)` and `D_r(v)`, formal power series `𝒜_r(z)` and `𝒟_r(z)` over `ℤ`, positivity and
  rational Fuss–Catalan identities, and partition-indexed generating-series convolutions.
- `Papers.arxiv_2610_26596.weakExcursionCount_unit_eq`,
  `Papers.arxiv_2610_26596.strictExcursionCount_unit_eq`,
  `Papers.arxiv_2610_26596.weakExcursionCount_unit_eq_fussCatalanCoeff`,
  `Papers.arxiv_2610_26596.weakExcursionCount_unit_eq_raneyCatalan`,
  `Papers.arxiv_2610_26596.strictExcursionCount_unit_eq_fussCatalanCoeff`,
  `Papers.arxiv_2610_26596.weakExcursionSeries_unit_eq_one_add_X_mul_pow`,
  `Papers.arxiv_2610_26596.strictExcursionSeries_unit_eq_X_mul_pow`: explicit binomial,
  Fuss–Catalan, Raney, and algebraic power-series identities for unit downward jump `q = 1`.

## Source correspondence

- Section 4: `weak_product_numerator_pos_nat`,
  `strict_product_numerator_pos_nat`, `mul_coeff_logEndpointUp_eq_card_markedPosMeander`,
  `mul_coeff_logEndpointDown_eq_card_markedPosMeander`, `meander43_first`, `meander43_second`,
  `posMeander_4_3_4_2_examples`, `two_mul_coeff_four_logEndpointUp_4_3_2`, `intSeqA`, `intSeqA_def`,
  `intSeqD`, `intSeqD_def`, `intSeqD_self_zero`, `intSeqA_pos`, `intSeqA_cast_eq`,
  `intSeqD_pos_of_lt`, `intSeqD_self_pos_of_pos`, `intSeqD_cast_eq_of_lt`,
  `intSeqD_self_cast_eq_of_pos`, `intSeriesA`, `intSeriesA_def`, `coeff_intSeriesA`, `intSeriesD`,
  `intSeriesD_def`, `coeff_intSeriesD`, `weakExcursionSeries_eq_sum_intSeriesA`,
  `strictExcursionSeries_eq_sum_intSeriesD`.
- Section 5:
  `weakExcursionCount_unit_eq_fussCatalanCoeff`, `weakExcursionCount_unit_eq_raneyCatalan`,
  `mul_weakExcursionCount_unit_eq`, `weakExcursionCount_unit_eq`,
  `strictExcursionCount_unit_eq_choose_div`, `strictExcursionCount_unit_eq`,
  `strictExcursionCount_unit_eq_fussCatalanCoeff`, `weakExcursionSeries_unit_eq_fussCatalanSeries`,
  `weakExcursionSeries_unit_eq_one_add_X_mul_pow`, `strictExcursionSeries_unit_eq_X_mul_pow`,
  `strictExcursionCount_unit_eq_coeff_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

open scoped PowerSeries

/-! ### Section 4: Integer Product Numerators and Marked Positive Meanders -/

/-- For any partition `μ ⊢ q` (`q > 0`) and congruence-admissible upward-step tuple `u`, the weak
product numerator `q^(partLen μ) * ∏_j C_{(p+q)/q, λ_j/q}(u_j)` factors as a product of strictly
positive integers `m_j = q * C_{(p+q)/q, λ_j/q}(u_j)`. -/
theorem weak_product_numerator_pos_nat {p q : ℕ} (hq : 0 < q) (μ : Nat.Partition q)
    {u : Fin (partLen μ) → ℕ} (hu : ∀ j : Fin (partLen μ), q ∣ p * u j + partGet μ j) :
    ∃ m : Fin (partLen μ) → ℕ,
      (∀ j : Fin (partLen μ), 0 < m j) ∧
      (∀ j : Fin (partLen μ),
        (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
          ((partGet μ j : ℚ) / (q : ℚ)) (u j) = (m j : ℚ)) ∧
      (q : ℚ) ^ (partLen μ) *
        (∏ j : Fin (partLen μ),
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
            ((partGet μ j : ℚ) / (q : ℚ)) (u j)) =
        ((∏ j : Fin (partLen μ), m j : ℕ) : ℚ) := by
  let d : Fin (partLen μ) → ℕ := fun j ↦ (p * u j + partGet μ j) / q
  let m : Fin (partLen μ) → ℕ := fun j ↦
    q * (u j + d j - 1).choose (u j) -
      (if u j = 0 then 0 else p * (u j + d j - 1).choose (u j - 1))
  have hdiff : ∀ j : Fin (partLen μ),
      (p : ℤ) * (u j : ℤ) - (q : ℤ) * (d j : ℤ) = -(partGet μ j : ℤ) := fun j ↦ by
    have hqd : q * d j = p * u j + partGet μ j := Nat.mul_div_cancel' (hu j)
    zify at hqd ⊢
    linarith
  have hm_pos : ∀ j : Fin (partLen μ), 0 < m j := fun j ↦
    (step_diff_neg_eq_nat_sub (one_le_partGet μ j) (hdiff j)).1
  have hm_eq : ∀ j : Fin (partLen μ),
      (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
        ((partGet μ j : ℚ) / (q : ℚ)) (u j) = (m j : ℚ) := fun j ↦
    (mul_fussCatalanCoeff_of_step_diff_neg hq (one_le_partGet μ j) (hdiff j)).trans
      (step_diff_neg_eq_nat_sub (one_le_partGet μ j) (hdiff j)).2
  refine ⟨m, hm_pos, hm_eq, ?_⟩
  have hpow : ((q : ℚ) ^ (partLen μ)) = ∏ _j : Fin (partLen μ), (q : ℚ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ ↦ hm_eq j, Nat.cast_prod]

/-- For any partition `μ ⊢ q` and congruence-admissible downward-step tuple `d` (`p > 0`), the
strict product numerator `p^(partLen μ) * ∏_j C_{(p+q)/p, λ_j/p}(d_j)` factors as a product of
strictly positive integers `m_j = p * C_{(p+q)/p, λ_j/p}(d_j)`. -/
theorem strict_product_numerator_pos_nat {p q : ℕ} (hp : 0 < p) (μ : Nat.Partition q)
    {d : Fin (partLen μ) → ℕ} (hd : ∀ j : Fin (partLen μ), p ∣ q * d j + partGet μ j) :
    ∃ m : Fin (partLen μ) → ℕ,
      (∀ j : Fin (partLen μ), 0 < m j) ∧
      (∀ j : Fin (partLen μ),
        (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ))
          ((partGet μ j : ℚ) / (p : ℚ)) (d j) = (m j : ℚ)) ∧
      (p : ℚ) ^ (partLen μ) *
        (∏ j : Fin (partLen μ),
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ))
            ((partGet μ j : ℚ) / (p : ℚ)) (d j)) =
        ((∏ j : Fin (partLen μ), m j : ℕ) : ℚ) := by
  let u : Fin (partLen μ) → ℕ := fun j ↦ (q * d j + partGet μ j) / p
  let m : Fin (partLen μ) → ℕ := fun j ↦
    (if u j = 0 then 0 else p * (u j + d j - 1).choose (u j - 1)) -
      q * (u j + d j - 1).choose (u j)
  have hdiff : ∀ j : Fin (partLen μ),
      (p : ℤ) * (u j : ℤ) - (q : ℤ) * (d j : ℤ) = (partGet μ j : ℤ) := fun j ↦ by
    have hpu : p * u j = q * d j + partGet μ j := Nat.mul_div_cancel' (hd j)
    zify at hpu ⊢
    linarith
  have hm_pos : ∀ j : Fin (partLen μ), 0 < m j := fun j ↦
    (step_diff_pos_eq_nat_sub (one_le_partGet μ j) (hdiff j)).1
  have hm_eq : ∀ j : Fin (partLen μ),
      (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ))
        ((partGet μ j : ℚ) / (p : ℚ)) (d j) = (m j : ℚ) := fun j ↦
    (mul_fussCatalanCoeff_of_step_diff_pos hp (one_le_partGet μ j) (hdiff j)).trans
      (step_diff_pos_eq_nat_sub (one_le_partGet μ j) (hdiff j)).2
  refine ⟨m, hm_pos, hm_eq, ?_⟩
  have hpow : ((p : ℚ) ^ (partLen μ)) = ∏ _j : Fin (partLen μ), (p : ℚ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ ↦ hm_eq j, Nat.cast_prod]

/-- Generating-series interpretation of `r L_r^↑(t)`: for `0 < p` and `0 < q`, `[t^K] (r L_r^↑(t))`
counts marked positive meanders of length `K` ending at height `r`. -/
theorem mul_coeff_logEndpointUp_eq_card_markedPosMeander {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (r K : ℕ) :
    (r : ℚ) * PowerSeries.coeff K (logEndpointUp p q r) =
      (Fintype.card (MarkedPosMeander p q K r) : ℚ) := by
  rcases K with _ | m
  · have hempty : Fintype.card (MarkedPosMeander p q 0 r) = 0 :=
      Fintype.card_eq_zero_iff.mpr
        ⟨fun x ↦ Fin.elim0 (x.2.cast (by rw [minPostHeight_def]; simp))⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logEndpointUp, mul_zero, hempty,
      Nat.cast_zero]
  · have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hrot : ((m + 1 : ℕ) : ℚ) * (Fintype.card (MarkedPosMeander p q (m + 1) r) : ℚ) =
        (r : ℚ) * (unrestrictedWalkCount p q (m + 1) (r : ℤ) : ℚ) := by
      exact_mod_cast mul_card_markedPosMeander_eq p q (m + 1) r
    rw [coeff_succ_logEndpointUp, coeff_stepLaurent_pow hp hq (m + 1) (r : ℤ)]
    apply mul_left_cancel₀ hm_ne
    rw [hrot]
    field_simp [hm_ne]

/-- Generating-series interpretation of `r L_r^↓(t)`: for `0 < p` and `0 < q`, `[t^K] (r L_r^↓(t))`
counts marked positive meanders of length `K` ending at height `r` for the reflected jumps
`+q` and `-p`. -/
theorem mul_coeff_logEndpointDown_eq_card_markedPosMeander {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (r K : ℕ) :
    (r : ℚ) * PowerSeries.coeff K (logEndpointDown p q r) =
      (Fintype.card (MarkedPosMeander q p K r) : ℚ) := by
  rw [← logEndpointUp_eq_logEndpointDown_swap]
  exact mul_coeff_logEndpointUp_eq_card_markedPosMeander hq hp r K

/-- First positive meander `(+4, +4, -3, -3)` of length `4` ending at height `2` with height
profile `(0, 4, 8, 5, 2)` and post-start minimum `2`. -/
def meander43_first : JumpWalk 4 3 4 :=
  ⟨![4, 4, -3, -3], fun i ↦ by fin_cases i <;> simp⟩

/-- Second positive meander `(+4, -3, +4, -3)` of length `4` ending at height `2` with height
profile `(0, 4, 1, 5, 2)` and post-start minimum `1`. -/
def meander43_second : JumpWalk 4 3 4 :=
  ⟨![4, -3, 4, -3], fun i ↦ by fin_cases i <;> simp⟩

/-- Verification of the two positive meanders of length `4` ending at height `2` for jumps `+4` and
`-3`, having post-start minima `2` and `1`. -/
theorem posMeander_4_3_4_2_examples :
    posMeanderCount 4 3 4 2 = 2 ∧
      IsPosMeander meander43_first ∧ walkHeight meander43_first 4 = 2 ∧
      minPostHeight meander43_first = 2 ∧
      IsPosMeander meander43_second ∧ walkHeight meander43_second 4 = 2 ∧
      minPostHeight meander43_second = 1 := by
  decide

/-- Concrete `(4, 3)` check `[t^4] (2 L_2^↑(t)) = (2 / 4) * binom(4, 2) = 3`, matching the `2 + 1`
marked positive meanders of length `4` ending at height `2`. -/
theorem two_mul_coeff_four_logEndpointUp_4_3_2 :
    (2 : ℚ) * PowerSeries.coeff 4 (logEndpointUp 4 3 2) = 3 ∧
      Fintype.card (MarkedPosMeander 4 3 4 2) = 3 := by
  refine ⟨?_, card_markedPosMeander_4_3_4_2⟩
  have h := mul_coeff_logEndpointUp_eq_card_markedPosMeander (p := 4) (q := 3)
    (by decide) (by decide) 2 4
  rw [card_markedPosMeander_4_3_4_2] at h
  simpa using h

/-! ### Integer Sequences `intSeqA`, `intSeqD` and Power-Series Convolutions -/

/-- Computable natural-number sequence `A_r(v) = r * binom((p + q) v + a_r^+, q v + k_r^+) /
((p + q) v + a_r^+)` of scaled weak Fuss–Catalan factors. -/
def intSeqA (p q r v : ℕ) : ℕ :=
  let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1).toNat
  (r * K.choose (q * v + kResidue p q r 1)) / K

/-- Explicit unfolding formula for `intSeqA`. -/
theorem intSeqA_def (p q r v : ℕ) :
    intSeqA p q r v =
      let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1).toNat
      (r * K.choose (q * v + kResidue p q r 1)) / K := by rfl

/-- Computable natural-number sequence `D_r(v)` of scaled strict Fuss–Catalan factors, with
convention `D_q(0) = 0` (`intSeqD p q q 0 = 0`) and `(r * binom(K, q v + k_r^-)) / K` for
`K = (p + q) v + a_r^-` otherwise. -/
def intSeqD (p q r v : ℕ) : ℕ :=
  if r = q ∧ v = 0 then 0
  else
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)).toNat
    (r * K.choose (q * v + kResidue p q r (-1))) / K

/-- Explicit unfolding formula for `intSeqD`. -/
theorem intSeqD_def (p q r v : ℕ) :
    intSeqD p q r v =
      if r = q ∧ v = 0 then 0
      else
        let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)).toNat
        (r * K.choose (q * v + kResidue p q r (-1))) / K := by rfl

/-- Convention `D_q(0) = 0` at `r = q` and `v = 0`. -/
@[simp, grind =]
theorem intSeqD_self_zero (p q : ℕ) : intSeqD p q q 0 = 0 := by
  simp [intSeqD_def]

private theorem intSeqA_spec {p q r : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (hr : 1 ≤ r)
    (v : ℕ) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1).toNat
    0 < intSeqA p q r v ∧
      (intSeqA p q r v : ℚ) =
        ((r : ℚ) / (K : ℚ)) * (K.choose (q * v + kResidue p q r 1) : ℚ) ∧
      (intSeqA p q r v : ℚ) =
        (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
          ((r : ℚ) / (q : ℚ)) (q * v + kResidue p q r 1) := by
  dsimp only
  obtain ⟨hK_pos, hK_cast, hfc_div⟩ := weak_shifted_factor_eq_choose hq hpq hr v
  set K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1).toNat
  set u := q * v + kResidue p q r 1
  have hqK : (q : ℤ) * (K : ℤ) = ((p + q : ℕ) : ℤ) * (u : ℤ) + (r : ℤ) := by
    rw [hK_cast]
    have hma := mul_aOffset_eq hq hpq r 1
    dsimp [u]; push_cast at hma ⊢
    linear_combination hma
  have hu_le : u ≤ K := by
    have h1 : (q : ℤ) * (u : ℤ) ≤ (q : ℤ) * (K : ℤ) := by
      rw [hqK]; push_cast
      have hpu : 0 ≤ (p : ℤ) * (u : ℤ) := by positivity
      linarith
    exact_mod_cast le_of_mul_le_mul_left h1 (Nat.cast_pos.mpr hq)
  let d := K - u
  have hud : u + d = K := Nat.add_sub_of_le hu_le
  have hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = -(r : ℤ) := by
    have hdZ : (d : ℤ) = (K : ℤ) - (u : ℤ) := Int.ofNat_sub hu_le
    rw [hdZ]; push_cast at hqK; linarith
  obtain ⟨hm_pos, hm_eq⟩ := step_diff_neg_eq_nat_sub hr hdiff
  set m := q * (u + d - 1).choose u - (if u = 0 then 0 else p * (u + d - 1).choose (u - 1))
  rw [hud] at hm_eq
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hmulQ : (r : ℚ) * (K.choose u : ℚ) = (m : ℚ) * (K : ℚ) := by
    apply mul_left_cancel₀ (inv_ne_zero hK_ne)
    calc (K : ℚ)⁻¹ * ((r : ℚ) * (K.choose u : ℚ))
        = ((r : ℚ) / (K : ℚ)) * (K.choose u : ℚ) := by ring
      _ = (m : ℚ) := hm_eq
      _ = (K : ℚ)⁻¹ * ((m : ℚ) * (K : ℚ)) := by field_simp [hK_ne]
  have hmulN : r * K.choose u = m * K := by exact_mod_cast hmulQ
  have hseq_eq : intSeqA p q r v = m := by
    rw [intSeqA_def]
    change (r * K.choose u) / K = m
    rw [hmulN, Nat.mul_div_left m hK_pos]
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfc_eq : (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u =
      ((r : ℚ) / (K : ℚ)) * (K.choose u : ℚ) := by
    apply mul_left_cancel₀ (inv_ne_zero hr_ne)
    calc (r : ℚ)⁻¹ * ((q : ℚ) *
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u)
        = ((q : ℚ) / (r : ℚ)) *
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ)) u := by ring
      _ = (K.choose u : ℚ) / (K : ℚ) := hfc_div
      _ = (r : ℚ)⁻¹ * (((r : ℚ) / (K : ℚ)) * (K.choose u : ℚ)) := by field_simp [hr_ne]
  rw [hseq_eq]
  exact ⟨hm_pos, hm_eq.symm, hm_eq.symm.trans hfc_eq.symm⟩

/-- Every entry `intSeqA p q r v` is strictly positive for `0 < q`, `Nat.Coprime p q`, and
`1 ≤ r`. -/
theorem intSeqA_pos {p q r : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (v : ℕ) :
    0 < intSeqA p q r v :=
  (intSeqA_spec hq hpq hr v).1

/-- Rational binomial and Fuss–Catalan characterizations of `intSeqA p q r v` (`v ≥ 0`). -/
theorem intSeqA_cast_eq {p q r : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (v : ℕ) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1).toNat
    (intSeqA p q r v : ℚ) =
        ((r : ℚ) / (K : ℚ)) * (K.choose (q * v + kResidue p q r 1) : ℚ) ∧
      (intSeqA p q r v : ℚ) =
        (q : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
          ((r : ℚ) / (q : ℚ)) (q * v + kResidue p q r 1) :=
  (intSeqA_spec hq hpq hr v).2

private theorem intSeqD_spec_of_index_nonneg {p q r v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q r)
    (hne : ¬ (r = q ∧ v = 0)) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)).toNat
    0 < intSeqD p q r v ∧
      (intSeqD p q r v : ℚ) =
        ((r : ℚ) / (K : ℚ)) * (K.choose (q * v + kResidue p q r (-1)) : ℚ) ∧
      (intSeqD p q r v : ℚ) =
        (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ))
          ((p : ℤ) * (v : ℤ) + bMinus p q r).toNat := by
  dsimp only
  obtain ⟨hK_pos, hK_cast, hfc1, hfc2⟩ := strict_shifted_factor_eq_choose hp hq hpq hr hd
  obtain ⟨_, hdecomp⟩ := strict_len_pos_of_index_nonneg hq hpq hr hd
  set K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)).toNat
  set u := q * v + kResidue p q r (-1)
  set d := ((p : ℤ) * (v : ℤ) + bMinus p q r).toNat
  have hd_cast : (d : ℤ) = (p : ℤ) * (v : ℤ) + bMinus p q r := Int.toNat_of_nonneg hd
  have hud : u + d = K := by
    exact_mod_cast (by rw [Nat.cast_add, hK_cast, hd_cast]; linarith :
      ((u + d : ℕ) : ℤ) = (K : ℤ))
  have hdiff : (p : ℤ) * (u : ℤ) - (q : ℤ) * (d : ℤ) = (r : ℤ) := by
    have hqb := mul_bMinus_eq hq hpq r
    rw [hd_cast]; dsimp [u]
    linear_combination -hqb
  obtain ⟨hm_pos, hm_eq⟩ := step_diff_pos_eq_nat_sub hr hdiff
  set m := (if u = 0 then 0 else p * (u + d - 1).choose (u - 1)) - q * (u + d - 1).choose u
  rw [hud] at hm_eq
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hmulQ : (r : ℚ) * (K.choose u : ℚ) = (m : ℚ) * (K : ℚ) := by
    apply mul_left_cancel₀ (inv_ne_zero hK_ne)
    calc (K : ℚ)⁻¹ * ((r : ℚ) * (K.choose u : ℚ))
        = ((r : ℚ) / (K : ℚ)) * (K.choose u : ℚ) := by ring
      _ = (m : ℚ) := hm_eq
      _ = (K : ℚ)⁻¹ * ((m : ℚ) * (K : ℚ)) := by field_simp [hK_ne]
  have hmulN : r * K.choose u = m * K := by exact_mod_cast hmulQ
  have hseq_eq : intSeqD p q r v = m := by
    rw [intSeqD_def, ite_eq_right hne]
    change (r * K.choose u) / K = m
    rw [hmulN, Nat.mul_div_left m hK_pos]
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfc_eq : (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d =
      ((r : ℚ) / (K : ℚ)) * (K.choose u : ℚ) := by
    apply mul_left_cancel₀ (inv_ne_zero hr_ne)
    calc (r : ℚ)⁻¹ * ((p : ℚ) *
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d)
        = ((p : ℚ) / (r : ℚ)) *
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d := by ring
      _ = (K.choose u : ℚ) / (K : ℚ) := hfc1.trans hfc2
      _ = (r : ℚ)⁻¹ * (((r : ℚ) / (K : ℚ)) * (K.choose u : ℚ)) := by field_simp [hr_ne]
  rw [hseq_eq]
  exact ⟨hm_pos, hm_eq.symm, hm_eq.symm.trans hfc_eq.symm⟩

/-- For `Nat.Coprime p q` and `1 ≤ r < q`, every entry `intSeqD p q r v` (`v ≥ 0`) is strictly
positive. -/
theorem intSeqD_pos_of_lt {p q r : ℕ} (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (hrq : r < q)
    (v : ℕ) :
    0 < intSeqD p q r v := by
  have hq : 0 < q := by omega
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.coprime_zero_left] at hpq; omega
    · exact hp
  have hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q r := by
    have hb := bMinus_nonneg_of_lt hpq hr hrq
    have hpv : 0 ≤ (p : ℤ) * (v : ℤ) := by positivity
    linarith
  exact (intSeqD_spec_of_index_nonneg hp hq hpq hr hd (fun h ↦ hrq.ne h.1)).1

/-- At `r = q`, every entry `intSeqD p q q v` with `v ≥ 1` is strictly positive for coprime
positive jumps `p, q > 0`. -/
theorem intSeqD_self_pos_of_pos {p q v : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Nat.Coprime p q)
    (hv : 1 ≤ v) :
    0 < intSeqD p q q v := by
  have hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q q := by
    rw [bMinus_self p hq]; nlinarith
  exact (intSeqD_spec_of_index_nonneg hp hq hpq hq hd (fun h ↦ by omega)).1

/-- Rational binomial and Fuss–Catalan characterizations of `intSeqD p q r v` for `1 ≤ r < q` and
all `v ≥ 0`. -/
theorem intSeqD_cast_eq_of_lt {p q r : ℕ} (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (hrq : r < q)
    (v : ℕ) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)).toNat
    (intSeqD p q r v : ℚ) =
        ((r : ℚ) / (K : ℚ)) * (K.choose (q * v + kResidue p q r (-1)) : ℚ) ∧
      (intSeqD p q r v : ℚ) =
        (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ))
          ((p : ℤ) * (v : ℤ) + bMinus p q r).toNat := by
  have hq : 0 < q := by omega
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.coprime_zero_left] at hpq; omega
    · exact hp
  have hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q r := by
    have hb := bMinus_nonneg_of_lt hpq hr hrq
    have hpv : 0 ≤ (p : ℤ) * (v : ℤ) := by positivity
    linarith
  exact (intSeqD_spec_of_index_nonneg hp hq hpq hr hd (fun h ↦ hrq.ne h.1)).2

/-- Rational binomial and Fuss–Catalan characterizations of `intSeqD p q q v` at `r = q` for
`v ≥ 1`. -/
theorem intSeqD_self_cast_eq_of_pos {p q v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hv : 1 ≤ v) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q q (-1)).toNat
    (intSeqD p q q v : ℚ) =
        ((q : ℚ) / (K : ℚ)) * (K.choose (q * v + kResidue p q q (-1)) : ℚ) ∧
      (intSeqD p q q v : ℚ) =
        (p : ℚ) * fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((q : ℚ) / (p : ℚ))
          ((p : ℤ) * (v : ℤ) + bMinus p q q).toNat := by
  have hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q q := by
    rw [bMinus_self p hq]; nlinarith
  exact (intSeqD_spec_of_index_nonneg hp hq hpq hq hd (fun h ↦ by omega)).2

/-- Integer formal power series `𝒜_r(z) = ∑_{v ≥ 0} A_r(v) z^v` in `ℤ⟦X⟧`. -/
noncomputable def intSeriesA (p q r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun v ↦ (intSeqA p q r v : ℤ)

/-- Explicit unfolding formula for `intSeriesA`. -/
theorem intSeriesA_def (p q r : ℕ) :
    intSeriesA p q r = PowerSeries.mk fun v ↦ (intSeqA p q r v : ℤ) := by rfl

/-- Coefficient `[z^v] 𝒜_r(z)` equals `(intSeqA p q r v : ℤ)`. -/
@[simp, grind =]
theorem coeff_intSeriesA (p q r v : ℕ) :
    PowerSeries.coeff v (intSeriesA p q r) = (intSeqA p q r v : ℤ) :=
  PowerSeries.coeff_mk v _

/-- Integer formal power series `𝒟_r(z) = ∑_{v ≥ 0} D_r(v) z^v` in `ℤ⟦X⟧` (with `D_q(0) = 0`). -/
noncomputable def intSeriesD (p q r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun v ↦ (intSeqD p q r v : ℤ)

/-- Explicit unfolding formula for `intSeriesD`. -/
theorem intSeriesD_def (p q r : ℕ) :
    intSeriesD p q r = PowerSeries.mk fun v ↦ (intSeqD p q r v : ℤ) := by rfl

/-- Coefficient `[z^v] 𝒟_r(z)` equals `(intSeqD p q r v : ℤ)`. -/
@[simp, grind =]
theorem coeff_intSeriesD (p q r v : ℕ) :
    PowerSeries.coeff v (intSeriesD p q r) = (intSeqD p q r v : ℤ) :=
  PowerSeries.coeff_mk v _

private theorem coeff_X_pow_mul {R : Type*} [CommSemiring R] (δ n : ℕ) (G : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ δ * G) =
      if δ ≤ n then PowerSeries.coeff (n - δ) G else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hle
  · rw [Finset.sum_eq_single (δ, n - δ)]
    · rw [PowerSeries.coeff_X_pow_self, one_mul]
    · rintro ⟨a, b⟩ hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      have ha : a ≠ δ := fun h ↦ hne (Prod.ext h (by omega))
      rw [PowerSeries.coeff_X_pow, ite_eq_right ha, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle)))
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    have ha : a ≠ δ := by omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right ha, zero_mul]

private theorem coeff_prod_eq_antidiagonalTuple {R : Type*} [CommSemiring R] {ℓ : ℕ} (m : ℕ)
    (F : Fin ℓ → PowerSeries R) :
    PowerSeries.coeff m (∏ j : Fin ℓ, F j) =
      ∑ v ∈ Finset.Nat.antidiagonalTuple ℓ m, ∏ j : Fin ℓ, PowerSeries.coeff (v j) (F j) := by
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun k _ j ↦ k j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple]
    exact (Finset.mem_finsuppAntidiag.mp hk).1
  · intro k₁ _ k₂ _ h
    exact Finsupp.ext (congrFun h)
  · intro v hv
    let k : Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm v
    have hk_apply : ∀ j : Fin ℓ, k j = v j := fun _ ↦ rfl
    refine ⟨k, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, funext hk_apply⟩
    simpa [hk_apply] using Finset.Nat.mem_antidiagonalTuple.mp hv

private theorem coeff_X_pow_mul_prod {R : Type*} [CommSemiring R] {ℓ : ℕ} (δ n : ℕ)
    (F : Fin ℓ → PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ δ * ∏ j : Fin ℓ, F j) =
      ∑ v ∈ tupleSumInt ℓ ((n : ℤ) - (δ : ℤ)), ∏ j : Fin ℓ, PowerSeries.coeff (v j) (F j) := by
  rw [coeff_X_pow_mul, tupleSumInt_def]
  split_ifs with h1 h2
  · exfalso; omega
  · have hsub : ((n : ℤ) - (δ : ℤ)).toNat = n - δ := by omega
    rw [hsub, coeff_prod_eq_antidiagonalTuple]
  · rw [Finset.sum_empty]
  · exfalso; omega

/-- **Integer-series convolution formula for the weak excursion generating function `E(z)`.** For
coprime positive jumps `p, q > 0`, `weakExcursionSeries p q` equals the alternating
`1 / z_μ`-weighted sum over `μ ⊢ q` of `z^(δ_μ^+) ∏_j 𝒜_{λ_j}(z)`. -/
theorem weakExcursionSeries_eq_sum_intSeriesA {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    weakExcursionSeries p q =
      ∑ μ : Nat.Partition q,
        PowerSeries.C ((-1 : ℚ) ^ (partLen μ - 1) / (centralizerZ μ : ℚ)) *
          PowerSeries.X ^ (deltaShift p q μ 1) *
          ∏ j : Fin (partLen μ),
            PowerSeries.map (Int.castRingHom ℚ) (intSeriesA p q (partGet μ j)) := by
  ext n
  rw [coeff_weakExcursionSeries, weakExcursionCount_eq_shifted_fussCatalan hp hq hpq n, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_prod]
  have hpow : ((q : ℚ) ^ (partLen μ)) = ∏ _j : Fin (partLen μ), (q : ℚ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_eq :
      (q : ℚ) ^ (partLen μ) *
        (∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
          ∏ j : Fin (partLen μ),
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
              ((partGet μ j : ℚ) / (q : ℚ)) (q * v j + kResidue p q (partGet μ j) 1)) =
      ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
        ∏ j : Fin (partLen μ),
          PowerSeries.coeff (v j)
            (PowerSeries.map (Int.castRingHom ℚ) (intSeriesA p q (partGet μ j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hc : PowerSeries.coeff (v j)
        (PowerSeries.map (Int.castRingHom ℚ) (intSeriesA p q (partGet μ j))) =
        (intSeqA p q (partGet μ j) (v j) : ℚ) := by simp
    rw [hc, (intSeqA_cast_eq hq hpq (one_le_partGet μ j) (v j)).2]
  calc ((-1 : ℚ) ^ (partLen μ - 1) * (q : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
        (∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
          ∏ j : Fin (partLen μ),
            fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
              ((partGet μ j : ℚ) / (q : ℚ)) (q * v j + kResidue p q (partGet μ j) 1))
      = ((-1 : ℚ) ^ (partLen μ - 1) / (centralizerZ μ : ℚ)) *
          ((q : ℚ) ^ (partLen μ) *
            ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
              ∏ j : Fin (partLen μ),
                fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
                  ((partGet μ j : ℚ) / (q : ℚ)) (q * v j + kResidue p q (partGet μ j) 1)) := by ring
    _ = ((-1 : ℚ) ^ (partLen μ - 1) / (centralizerZ μ : ℚ)) *
          ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
            ∏ j : Fin (partLen μ),
              PowerSeries.coeff (v j)
                (PowerSeries.map (Int.castRingHom ℚ) (intSeriesA p q (partGet μ j))) := by
        rw [hsum_eq]

/-- **Integer-series convolution formula for the strict excursion generating function `T(z)`.** For
coprime positive jumps `p, q > 0`, `strictExcursionSeries p q` equals the `1 / z_μ`-weighted sum
over `μ ⊢ q` of `z^(δ_μ^-) ∏_j 𝒟_{λ_j}(z)` (using `D_q(0) = 0` at `n = 0`). -/
theorem strictExcursionSeries_eq_sum_intSeriesD {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    strictExcursionSeries p q =
      ∑ μ : Nat.Partition q,
        PowerSeries.C (1 / (centralizerZ μ : ℚ)) *
          PowerSeries.X ^ (deltaShift p q μ (-1)) *
          ∏ j : Fin (partLen μ),
            PowerSeries.map (Int.castRingHom ℚ) (intSeriesD p q (partGet μ j)) := by
  ext n
  rw [coeff_strictExcursionSeries, map_sum]
  rcases n with _ | m
  · rw [strictExcursionCount_zero, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_prod, Nat.cast_zero]
    suffices h0 : (∑ v ∈ tupleSumInt (partLen μ) ((0 : ℤ) - (deltaShift p q μ (-1) : ℤ)),
        ∏ j : Fin (partLen μ),
          PowerSeries.coeff (v j)
            (PowerSeries.map (Int.castRingHom ℚ) (intSeriesD p q (partGet μ j)))) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_sum := mem_tupleSumInt.mp hv
    have hv_nonneg : 0 ≤ ∑ j : Fin (partLen μ), (v j : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hdel0 : deltaShift p q μ (-1) = 0 := by omega
    have hv0_sum : ∑ j : Fin (partLen μ), v j = 0 := by
      exact_mod_cast (by omega : ∑ j : Fin (partLen μ), (v j : ℤ) = 0)
    have hv0 : ∀ j : Fin (partLen μ), v j = 0 := fun j ↦
      Nat.eq_zero_of_le_zero (hv0_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j))
    let j₀ : Fin (partLen μ) := ⟨0, partLen_pos hq μ⟩
    have hk_sum : ∑ j : Fin (partLen μ), kResidue p q (partGet μ j) (-1) = 0 := by
      have hm := mul_deltaShift_eq hq hpq μ (-1)
      rw [hdel0, Nat.mul_zero] at hm
      exact hm.symm
    have hkj₀ : kResidue p q (partGet μ j₀) (-1) = 0 := by
      have hle := Finset.single_le_sum (f := fun j ↦ kResidue p q (partGet μ j) (-1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      omega
    have hj₀_eq : partGet μ j₀ = q := by
      rcases lt_or_eq_of_le (partGet_le μ j₀) with hlt | heq
      · have hkpos := kResidue_pos_neg_one_of_lt hpq (one_le_partGet μ j₀) hlt
        omega
      · exact heq
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [PowerSeries.coeff_map, coeff_intSeriesD, hj₀_eq, hv0 j₀, intSeqD_self_zero,
      Nat.cast_zero, map_zero]
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rw [strictExcursionCount_eq_shifted_fussCatalan hp hq hpq hn]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_prod]
    have hpow : ((p : ℚ) ^ (partLen μ)) = ∏ _j : Fin (partLen μ), (p : ℚ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_eq :
        (p : ℚ) ^ (partLen μ) *
          (∑ v ∈ tupleSumInt (partLen μ) (((m + 1 : ℕ) : ℤ) - (deltaShift p q μ (-1) : ℤ)),
            ∏ j : Fin (partLen μ),
              fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ))
                ((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat) =
        ∑ v ∈ tupleSumInt (partLen μ) (((m + 1 : ℕ) : ℤ) - (deltaShift p q μ (-1) : ℤ)),
          ∏ j : Fin (partLen μ),
            PowerSeries.coeff (v j)
              (PowerSeries.map (Int.castRingHom ℚ) (intSeriesD p q (partGet μ j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hc : PowerSeries.coeff (v j)
          (PowerSeries.map (Int.castRingHom ℚ) (intSeriesD p q (partGet μ j))) =
          (intSeqD p q (partGet μ j) (v j) : ℚ) := by simp
      rw [hc]
      rcases lt_or_eq_of_le (partGet_le μ j) with hlt | heq
      · exact (intSeqD_cast_eq_of_lt hpq (one_le_partGet μ j) hlt (v j)).2.symm
      · have hnn := strict_shifted_index_nonneg hp hpq hn μ hv j
        rw [heq, bMinus_self p hq] at hnn
        have hvj : 1 ≤ v j := by
          rcases Nat.eq_zero_or_pos (v j) with h0 | hpos
          · rw [h0] at hnn; simp at hnn
          · exact hpos
        rw [heq]
        exact (intSeqD_self_cast_eq_of_pos hp hq hpq hvj).2.symm
    calc ((p : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
          (∑ v ∈ tupleSumInt (partLen μ) (((m + 1 : ℕ) : ℤ) - (deltaShift p q μ (-1) : ℤ)),
            ∏ j : Fin (partLen μ),
              fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ))
                ((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat)
        = (1 / (centralizerZ μ : ℚ)) *
            ((p : ℚ) ^ (partLen μ) *
              ∑ v ∈ tupleSumInt (partLen μ) (((m + 1 : ℕ) : ℤ) - (deltaShift p q μ (-1) : ℤ)),
                ∏ j : Fin (partLen μ),
                  fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ))
                    ((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat) := by ring
      _ = (1 / (centralizerZ μ : ℚ)) *
            ∑ v ∈ tupleSumInt (partLen μ) (((m + 1 : ℕ) : ℤ) - (deltaShift p q μ (-1) : ℤ)),
              ∏ j : Fin (partLen μ),
                PowerSeries.coeff (v j)
                  (PowerSeries.map (Int.castRingHom ℚ) (intSeriesD p q (partGet μ j))) := by
          rw [hsum_eq]

/-! ### Section 5: Unit Downward Jump `q = 1` Fuss–Catalan and Raney Identities -/

private theorem partLen_unit (μ : Nat.Partition 1) : partLen μ = 1 :=
  (weakExcursionCount_zero_partition_unique Nat.zero_lt_one μ).mp fun _ ↦ one_dvd _

private theorem partGet_unit (μ : Nat.Partition 1) (j : Fin (partLen μ)) :
    partGet μ j = 1 := by
  have h1 := one_le_partGet μ j
  have h2 := partGet_le μ j
  omega

private theorem partMultFactProd_unit (μ : Nat.Partition 1) : partMultFactProd μ = 1 := by
  rw [partMultFactProd_def, Finset.Icc_self, Finset.prod_singleton]
  have hle : partMult μ 1 ≤ 1 := by
    rw [partMult_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (by simp [partLen_unit μ])
  rcases h : partMult μ 1 with _ | _ | k
  · rfl
  · rfl
  · omega

private theorem centralizerZ_unit (μ : Nat.Partition 1) : centralizerZ μ = 1 := by
  rw [centralizerZ_eq_prod_partGet_mul_partMultFactProd, partMultFactProd_unit, mul_one]
  exact Finset.prod_eq_one fun j _ ↦ partGet_unit μ j

private theorem deltaShift_unit (p : ℕ) (μ : Nat.Partition 1) (σ : ℤ) :
    deltaShift p 1 μ σ = 0 := by
  simp [deltaShift_def, kResidue_one_right]

private theorem sum_tupleSumInt_one {R : Type*} [AddCommMonoid R] {ℓ : ℕ} (hℓ : ℓ = 1) (n : ℕ)
    (g : (Fin ℓ → ℕ) → R) :
    ∑ v ∈ tupleSumInt ℓ (n : ℤ), g v = g (fun _ ↦ n) := by
  subst hℓ
  rw [Finset.sum_eq_single (fun _ ↦ n)]
  · intro v hv hne
    exfalso; apply hne
    have hsum := mem_tupleSumInt.mp hv
    rw [Fin.sum_univ_one] at hsum
    ext j; fin_cases j
    exact_mod_cast hsum
  · intro hnot
    exfalso; apply hnot
    rw [mem_tupleSumInt, Fin.sum_univ_one]

private theorem prod_fin_eq_one {M : Type*} [CommMonoid M] {ℓ : ℕ} (hℓ : ℓ = 1) (f : Fin ℓ → M) :
    (∏ j : Fin ℓ, f j) = f ⟨0, by omega⟩ := by
  subst hℓ
  exact Fin.prod_univ_one f

/-- For unit downward jump `q = 1` and `0 < p`, the weak excursion count `E_n^{(p, 1)}` equals the
Fuss–Catalan coefficient `C_{p + 1, 1}(n)`. -/
theorem weakExcursionCount_unit_eq_fussCatalanCoeff {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (weakExcursionCount p 1 n : ℚ) = fussCatalanCoeff ((p + 1 : ℕ) : ℚ) 1 n := by
  let μ₀ : Nat.Partition 1 := default
  rw [weakExcursionCount_eq_shifted_fussCatalan hp Nat.zero_lt_one (Nat.coprime_one_right p) n,
    Fintype.sum_unique, deltaShift_unit, Nat.cast_zero, sub_zero,
    sum_tupleSumInt_one (partLen_unit μ₀) n, centralizerZ_unit μ₀,
    prod_fin_eq_one (partLen_unit μ₀), partGet_unit μ₀, kResidue_one_right]
  dsimp only
  rw [partLen_unit μ₀]
  norm_num

/-- For unit downward jump `q = 1` and `0 < p`, `weakExcursionCount p 1 n` equals the natural
Fuss–Catalan number `Nat.raneyCatalan (p + 1) n`. -/
theorem weakExcursionCount_unit_eq_raneyCatalan {p : ℕ} (hp : 0 < p) (n : ℕ) :
    weakExcursionCount p 1 n = Nat.raneyCatalan (p + 1) n := by
  exact_mod_cast (weakExcursionCount_unit_eq_fussCatalanCoeff hp n).trans
    (fussCatalanCoeff_nat_one (p + 1) n)

/-- Natural-number form `(p * n + 1) * weakExcursionCount p 1 n = ((p + 1) * n).choose n` of the
unit-jump Fuss–Catalan formula for `0 < p` and `n ≥ 0`. -/
theorem mul_weakExcursionCount_unit_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p * n + 1) * weakExcursionCount p 1 n = ((p + 1) * n).choose n := by
  rw [weakExcursionCount_unit_eq_raneyCatalan hp n]
  have hran := Nat.mul_raneyCatalan_eq_choose (p + 1) n
  have hstep : (p * n + 1) * (((p + 1) * n + 1).choose n) =
      ((p + 1) * n + 1) * (((p + 1) * n).choose n) := by
    have hsplit : (p + 1) * n = p * n + n := Nat.succ_mul p n
    have h1 : ((p + 1) * n + 1).choose n = ((p + 1) * n + 1).choose (p * n + 1) := by
      rw [show (p + 1) * n + 1 = (p * n + 1) + n by omega]
      exact Nat.choose_symm_add.symm
    have h2 : ((p + 1) * n).choose n = ((p + 1) * n).choose (p * n) := by
      rw [hsplit]
      exact Nat.choose_symm_add.symm
    rw [h1, h2, mul_comm (p * n + 1), ← Nat.add_one_mul_choose_eq ((p + 1) * n) (p * n),
      mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos ((p + 1) * n))
  calc ((p + 1) * n + 1) * ((p * n + 1) * Nat.raneyCatalan (p + 1) n)
      = (p * n + 1) * (((p + 1) * n + 1) * Nat.raneyCatalan (p + 1) n) := by ring
    _ = (p * n + 1) * (((p + 1) * n + 1).choose n) := by rw [hran]
    _ = ((p + 1) * n + 1) * (((p + 1) * n).choose n) := hstep

/-- **Unit-jump weak excursion binomial formula:** for `0 < p` and `n ≥ 0`,
`E_n^{(p, 1)} = (1 / (p n + 1)) * binom((p + 1) n, n)`. -/
theorem weakExcursionCount_unit_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (weakExcursionCount p 1 n : ℚ) =
      (1 / ((p * n + 1 : ℕ) : ℚ)) * (((p + 1) * n).choose n : ℚ) := by
  have hne : ((p * n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmul : ((p * n + 1 : ℕ) : ℚ) * (weakExcursionCount p 1 n : ℚ) =
      (((p + 1) * n).choose n : ℚ) := by
    exact_mod_cast mul_weakExcursionCount_unit_eq hp n
  apply mul_left_cancel₀ hne
  rw [hmul, ← mul_assoc, mul_one_div_cancel hne, one_mul]

private theorem choose_unit_strict_eq {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    ((p + 1) * n - 1).choose n = p * (((p + 1) * n - 1).choose (n - 1)) := by
  rcases n with _ | m
  · omega
  · let a := p * (m + 1) - 1
    have ha1 : a + 1 = p * (m + 1) := by
      have hp1 : 1 ≤ p * (m + 1) := Nat.mul_pos hp (Nat.succ_pos m)
      dsimp [a]; omega
    have hL : (p + 1) * (m + 1) - 1 = a + m + 1 := by
      have hmul : (p + 1) * (m + 1) = (a + m + 1) + 1 := by
        calc (p + 1) * (m + 1) = p * (m + 1) + (m + 1) := Nat.succ_mul p (m + 1)
          _ = (a + 1) + (m + 1) := by rw [ha1]
          _ = (a + m + 1) + 1 := by omega
      rw [hmul, Nat.add_sub_cancel]
    rw [hL, Nat.add_sub_cancel]
    have h1 := Nat.add_one_mul_choose_eq (a + m) m
    have h2 := Nat.add_one_mul_choose_eq (a + m) a
    have hsym_mid : (a + m).choose a = (a + m).choose m :=
      Nat.choose_symm_add (a := a) (b := m)
    have hsym_top : (a + m + 1).choose (a + 1) = (a + m + 1).choose m := by
      rw [show a + m + 1 = (a + 1) + m by omega]
      exact Nat.choose_symm_add (a := a + 1) (b := m)
    rw [hsym_mid, hsym_top] at h2
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
    calc (a + m + 1).choose (m + 1) * (m + 1)
        = (a + m + 1) * (a + m).choose m := h1.symm
      _ = (a + m + 1).choose m * (a + 1) := h2
      _ = (a + m + 1).choose m * (p * (m + 1)) := by rw [ha1]
      _ = (p * (a + m + 1).choose m) * (m + 1) := by ring

/-- Equivalent binomial forms of the unit-jump strict excursion count (`0 < p`, `1 ≤ n`):
`T_n^{(p, 1)} = (1 / ((p + 1) n - 1)) * binom((p + 1) n - 1, n) =
(p / ((p + 1) n - 1)) * binom((p + 1) n - 1, n - 1)`. -/
theorem strictExcursionCount_unit_eq_choose_div {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    (strictExcursionCount p 1 n : ℚ) =
        (1 / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose n : ℚ) ∧
      (1 / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose n : ℚ) =
        ((p : ℚ) / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose (n - 1) : ℚ) := by
  let μ₀ : Nat.Partition 1 := default
  have h1 : (strictExcursionCount p 1 n : ℚ) =
      (1 / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose n : ℚ) := by
    rw [strictExcursionCount_eq_shifted_binomial hp Nat.zero_lt_one (Nat.coprime_one_right p) hn,
      Fintype.sum_unique, deltaShift_unit, Nat.cast_zero, sub_zero,
      sum_tupleSumInt_one (partLen_unit μ₀) n, partMultFactProd_unit μ₀,
      prod_fin_eq_one (partLen_unit μ₀), partGet_unit μ₀,
      aOffset_self_neg_one p Nat.zero_lt_one, kResidue_one_right]
    have hK : (((p + 1 : ℕ) : ℤ) * (n : ℤ) + -1).toNat = (p + 1) * n - 1 := by omega
    simp only [Nat.cast_one, div_one, one_mul, add_zero, hK]
    ring
  have h2 : (1 / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose n : ℚ) =
      ((p : ℚ) / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose (n - 1) : ℚ) := by
    rw [choose_unit_strict_eq hp hn, Nat.cast_mul]
    ring
  exact ⟨h1, h2⟩

/-- **Unit-jump strict excursion binomial formula:** for `0 < p` and `1 ≤ n`,
`T_n^{(p, 1)} = (p / ((p + 1) n - 1)) * binom((p + 1) n - 1, n - 1)`. -/
theorem strictExcursionCount_unit_eq {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    (strictExcursionCount p 1 n : ℚ) =
      ((p : ℚ) / (((p + 1) * n - 1 : ℕ) : ℚ)) * (((p + 1) * n - 1).choose (n - 1) : ℚ) :=
  (strictExcursionCount_unit_eq_choose_div hp hn).1.trans
    (strictExcursionCount_unit_eq_choose_div hp hn).2

/-- For unit downward jump `q = 1`, `0 < p`, and `1 ≤ n`, `strictExcursionCount p 1 n` equals the
shifted Raney coefficient `C_{p + 1, p}(n - 1)`. -/
theorem strictExcursionCount_unit_eq_fussCatalanCoeff {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    (strictExcursionCount p 1 n : ℚ) = fussCatalanCoeff ((p + 1 : ℕ) : ℚ) (p : ℚ) (n - 1) := by
  have hge2 : 2 ≤ (p + 1) * n := by nlinarith
  have hK_pos : 0 < (p + 1) * n - 1 := by omega
  have harg : ((p + 1 : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) + (p : ℚ) =
      (((p + 1) * n - 1 : ℕ) : ℚ) := by
    have hnat : (p + 1) * (n - 1) + p = (p + 1) * n - 1 := by
      have : (p + 1) * n = (p + 1) * (n - 1) + (p + 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        exact Nat.mul_succ (p + 1) (n - 1)
      omega
    exact_mod_cast hnat
  rw [strictExcursionCount_unit_eq hp hn, fussCatalanCoeff_eq_nat_choose hK_pos harg]

private theorem binomialSeries_one :
    PowerSeries.binomialSeries ℚ (1 : ℚ) = 1 + PowerSeries.X := by
  ext k
  rcases k with _ | _ | d
  · simp
  · rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_one_right,
      map_add, PowerSeries.coeff_one, ite_eq_right Nat.one_ne_zero, zero_add, PowerSeries.coeff_X,
      ite_eq_left rfl]
  · rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, map_add, PowerSeries.coeff_one,
      ite_eq_right (by omega), zero_add, PowerSeries.coeff_X, ite_eq_right (by omega)]
    have hsmul := Ring.choose_smul_choose (1 : ℚ) (by omega : 1 ≤ d + 2)
    rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one, sub_self,
      show d + 2 - 1 = d + 1 from rfl, ← Nat.cast_zero, Ring.choose_natCast,
      Nat.choose_zero_succ, Nat.cast_zero, mul_zero] at hsmul
    have hne : ((d + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hne (hsmul.trans (mul_zero _).symm)

private theorem fussCatalanSeriesPow_nat (α : ℚ) (m : ℕ) :
    fussCatalanSeriesPow α (m : ℚ) = (fussCatalanSeries α) ^ m := by
  have hs : PowerSeries.HasSubst (fussCatalanSeries α - 1) :=
    .of_constantCoeff_zero' (by rw [map_sub, constantCoeff_fussCatalanSeries, map_one, sub_self])
  have h1 : (1 + PowerSeries.X : PowerSeries ℚ).subst (fussCatalanSeries α - 1) =
      fussCatalanSeries α := by
    rw [← PowerSeries.coe_substAlgHom hs, map_add, map_one, PowerSeries.substAlgHom_X,
      add_sub_cancel]
  induction m with
  | zero =>
    rw [Nat.cast_zero, pow_zero, fussCatalanSeriesPow_def, PowerSeries.binomialSeries_zero,
      ← PowerSeries.coe_substAlgHom hs, map_one]
  | succ m ih =>
    rw [fussCatalanSeriesPow_def, Nat.cast_add, Nat.cast_one, PowerSeries.binomialSeries_add,
      binomialSeries_one, ← PowerSeries.coe_substAlgHom hs, map_mul, PowerSeries.coe_substAlgHom,
      ← fussCatalanSeriesPow_def, ih, h1, pow_succ]

/-- For unit downward jump `q = 1` and `0 < p`, the weak excursion generating function `E(z)`
equals `fussCatalanSeries (p + 1)`. -/
theorem weakExcursionSeries_unit_eq_fussCatalanSeries {p : ℕ} (hp : 0 < p) :
    weakExcursionSeries p 1 = fussCatalanSeries ((p + 1 : ℕ) : ℚ) := by
  ext n
  have h1 : fussCatalanSeries ((p + 1 : ℕ) : ℚ) = fussCatalanSeriesPow ((p + 1 : ℕ) : ℚ) 1 := by
    simpa using (fussCatalanSeriesPow_nat ((p + 1 : ℕ) : ℚ) 1).symm
  rw [coeff_weakExcursionSeries, weakExcursionCount_unit_eq_fussCatalanCoeff hp n, h1,
    coeff_fussCatalanSeriesPow (by positivity) zero_lt_one n]

/-- Functional equation `E(z) = 1 + z E(z)^(p + 1)` for the weak excursion generating function at
unit downward jump `q = 1` (`0 < p`). -/
theorem weakExcursionSeries_unit_eq_one_add_X_mul_pow {p : ℕ} (hp : 0 < p) :
    weakExcursionSeries p 1 = 1 + PowerSeries.X * (weakExcursionSeries p 1) ^ (p + 1) := by
  rw [weakExcursionSeries_unit_eq_fussCatalanSeries hp]
  conv_lhs => rw [fussCatalanSeries_eq_one_add_X_mul_pow]
  rw [fussCatalanSeriesPow_nat]

/-- Generating-function identity `T(z) = z E(z)^p` relating strict and weak excursion series at
unit downward jump `q = 1` (`0 < p`). -/
theorem strictExcursionSeries_unit_eq_X_mul_pow {p : ℕ} (hp : 0 < p) :
    strictExcursionSeries p 1 = PowerSeries.X * (weakExcursionSeries p 1) ^ p := by
  ext n
  rcases n with _ | m
  · simp
  · rw [coeff_strictExcursionSeries, PowerSeries.coeff_succ_X_mul,
      strictExcursionCount_unit_eq_fussCatalanCoeff hp (by omega),
      show m.succ - 1 = m from rfl,
      weakExcursionSeries_unit_eq_fussCatalanSeries hp, ← fussCatalanSeriesPow_nat,
      coeff_fussCatalanSeriesPow (by positivity) (Nat.cast_pos.mpr hp) m]

/-- Coefficient extraction `T_n^{(p, 1)} = [z^(n - 1)] E(z)^p` for `0 < p` and `1 ≤ n` at unit
downward jump `q = 1`. -/
theorem strictExcursionCount_unit_eq_coeff_pow {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    (strictExcursionCount p 1 n : ℚ) =
      PowerSeries.coeff (n - 1) ((weakExcursionSeries p 1) ^ p) := by
  rcases n with _ | m
  · omega
  · have h := congrArg (PowerSeries.coeff (m + 1)) (strictExcursionSeries_unit_eq_X_mul_pow hp)
    simpa [PowerSeries.coeff_succ_X_mul] using h

end Papers.arxiv_2610_26596
