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

public import Papers.arxiv_2610_26596.Factorization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuss–Catalan Product Formulas and Shifted Binomial Convolutions

Main product identities expressing weak and strict rational Dyck excursion counts as weighted sums
of generalized Fuss–Catalan products indexed by integer partitions of the downward jump `q`, along
with positivity of strict summands, exchanged-jump `min(p, q)` specializations, worked
small-parameter evaluations, and congruence-reindexed shifted Fuss–Catalan and ordinary binomial
convolution formulas, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26596.weakExcursionCount_eq_sum_fussCatalan`,
  `Papers.arxiv_2610_26596.strictExcursionCount_eq_sum_fussCatalan`: main Fuss–Catalan product
  identities for `E_n^{(p, q)}` (`n ≥ 0`) and `T_n^{(p, q)}` (`n ≥ 1`).
- `Papers.arxiv_2610_26596.weak_fussCatalan_factor_spec`,
  `Papers.arxiv_2610_26596.strict_fussCatalan_factor_spec`,
  `Papers.arxiv_2610_26596.strict_partition_summand_pos`: positive rational parameters, positive
  integer upper binomial arguments, ordinary binomial representations, and strict positivity of
  every allowed summand in the strict formula.
- `Papers.arxiv_2610_26596.weakExcursionCount_eq_sum_min_partitions`,
  `Papers.arxiv_2610_26596.strictExcursionCount_eq_sum_min_partitions`: exchanged-jump formulas
  summing over partitions of `min p q`.
- `Papers.arxiv_2610_26596.strict_shifted_index_nonneg`,
  `Papers.arxiv_2610_26596.weak_shifted_len_pos`,
  `Papers.arxiv_2610_26596.strict_shifted_len_pos`: index nonnegativity and positive step-length
  guards for all shifted partition summands.
- `Papers.arxiv_2610_26596.weakExcursionCount_eq_shifted_fussCatalan`,
  `Papers.arxiv_2610_26596.strictExcursionCount_eq_shifted_fussCatalan`,
  `Papers.arxiv_2610_26596.weakExcursionCount_eq_shifted_binomial`,
  `Papers.arxiv_2610_26596.strictExcursionCount_eq_shifted_binomial`: congruence-eliminated
  shifted Fuss–Catalan and ordinary binomial convolution formulas.

## Source correspondence

- Section 2:
  `weakExcursionCount_eq_sum_fussCatalan`, `strictExcursionCount_eq_sum_fussCatalan`,
  `weak_fussCatalan_factor_spec`, `strict_fussCatalan_factor_spec`, `strict_partition_summand_pos`,
  `weakExcursionCount_eq_sum_min_partitions`, `strictExcursionCount_eq_sum_min_partitions`,
  `strict_example_4_3_1_two_one`, `strictExcursionCount_4_3_1`, `fussCatalanCoeff_7_3_1_3_2`,
  `weakExcursionCount_zero_partition_unique`.
- Subsection 3.2: proofs of
  `weakExcursionCount_eq_sum_fussCatalan` and `strictExcursionCount_eq_sum_fussCatalan`.
- Subsection 3.3: `residues_4_3_examples`, `kResidue_one_right`,
  `kResidue_eq_of_lt_dvd`, `strict_shifted_index_nonneg`, `weak_shifted_len_pos`,
  `strict_shifted_len_pos`, `weakExcursionCount_eq_shifted_fussCatalan`,
  `strictExcursionCount_eq_shifted_fussCatalan`, `weak_shifted_factor_eq_choose`,
  `strict_shifted_factor_eq_choose`, `weakExcursionCount_eq_shifted_binomial`,
  `strictExcursionCount_eq_shifted_binomial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

open scoped PowerSeries

/-! ### Fuss–Catalan Product Formulas and Factor Positivity -/

private theorem prod_div_partGet_mul_inv_fact {q : ℕ} (c : ℚ) (μ : Nat.Partition q) :
    (1 / (partMultFactProd μ : ℚ)) * (∏ j : Fin (partLen μ), c / (partGet μ j : ℚ)) =
      c ^ (partLen μ) / (centralizerZ μ : ℚ) := by
  have hprod_ne : (∏ j : Fin (partLen μ), (partGet μ j : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Nat.cast_ne_zero.mpr (by have := one_le_partGet μ j; omega)
  have hfac_ne : (partMultFactProd μ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (partMultFactProd_pos μ).ne'
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    centralizerZ_eq_prod_partGet_mul_partMultFactProd, Nat.cast_mul, Nat.cast_prod]
  field_simp [hprod_ne, hfac_ne]

private theorem weak_index_finset_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (μ : Nat.Partition q) (n : ℕ) :
    (Fintype.piFinset fun _ : Fin (partLen μ) ↦ Finset.range ((p + q) * n + 2)).filter
        (fun u ↦ (∀ j : Fin (partLen μ), q ∣ p * u j + partGet μ j) ∧
          ∑ j : Fin (partLen μ), ((p + q) * u j + partGet μ j) / q = (p + q) * n + 1) =
      (Finset.Nat.antidiagonalTuple (partLen μ) (q * n)).filter
        (fun u ↦ ∀ j : Fin (partLen μ), q ∣ p * u j + partGet μ j) := by
  ext u
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.Nat.mem_antidiagonalTuple]
  have hsum_equiv : (∀ j : Fin (partLen μ), q ∣ p * u j + partGet μ j) →
      (∑ j : Fin (partLen μ), ((p + q) * u j + partGet μ j) / q = (p + q) * n + 1 ↔
        ∑ j : Fin (partLen μ), u j = q * n) := fun hdvd ↦ by
    have hmul_j : ∀ j : Fin (partLen μ),
        q * (((p + q) * u j + partGet μ j) / q) = (p + q) * u j + partGet μ j := fun j ↦ by
      apply Nat.mul_div_cancel'
      rw [show (p + q) * u j + partGet μ j = q * u j + (p * u j + partGet μ j) by ring]
      exact dvd_add (dvd_mul_right q (u j)) (hdvd j)
    have hsum_q : q * ∑ j : Fin (partLen μ), ((p + q) * u j + partGet μ j) / q =
        (p + q) * (∑ j : Fin (partLen μ), u j) + q := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hmul_j j, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_partGet_eq μ]
    have hrhs_q : q * ((p + q) * n + 1) = (p + q) * (q * n) + q := by ring
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hsum_q
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + q) (by omega)
    · apply Nat.eq_of_mul_eq_mul_left hq
      rw [hsum_q, h, hrhs_q]
  constructor
  · rintro ⟨_, hdvd, hlen⟩
    exact ⟨(hsum_equiv hdvd).mp hlen, hdvd⟩
  · rintro ⟨hsum, hdvd⟩
    refine ⟨fun j ↦ ?_, hdvd, (hsum_equiv hdvd).mpr hsum⟩
    have huj : u j ≤ q * n :=
      hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hqn : q * n ≤ (p + q) * n := Nat.mul_le_mul_right n (by omega)
    omega

private theorem strict_index_finset_eq {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 1 ≤ n)
    (μ : Nat.Partition q) :
    (Fintype.piFinset fun _ : Fin (partLen μ) ↦ Finset.range (((p + q) * n - 1) + 1)).filter
        (fun d ↦ (∀ j : Fin (partLen μ), p ∣ q * d j + partGet μ j) ∧
          ∑ j : Fin (partLen μ), ((p + q) * d j + partGet μ j) / p = (p + q) * n - 1) =
      (Finset.Nat.antidiagonalTuple (partLen μ) (p * n - 1)).filter
        (fun d ↦ ∀ j : Fin (partLen μ), p ∣ q * d j + partGet μ j) := by
  ext d
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.Nat.mem_antidiagonalTuple]
  have hpn : 1 ≤ p * n := Nat.mul_pos hp hn
  have hpqn : 1 ≤ (p + q) * n := Nat.mul_pos (by omega) hn
  have hsum_equiv : (∀ j : Fin (partLen μ), p ∣ q * d j + partGet μ j) →
      (∑ j : Fin (partLen μ), ((p + q) * d j + partGet μ j) / p = (p + q) * n - 1 ↔
        ∑ j : Fin (partLen μ), d j = p * n - 1) := fun hdvd ↦ by
    have hmul_j : ∀ j : Fin (partLen μ),
        p * (((p + q) * d j + partGet μ j) / p) = (p + q) * d j + partGet μ j := fun j ↦ by
      apply Nat.mul_div_cancel'
      rw [show (p + q) * d j + partGet μ j = p * d j + (q * d j + partGet μ j) by ring]
      exact dvd_add (dvd_mul_right p (d j)) (hdvd j)
    have hsum_p : p * ∑ j : Fin (partLen μ), ((p + q) * d j + partGet μ j) / p =
        (p + q) * (∑ j : Fin (partLen μ), d j) + q := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hmul_j j, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_partGet_eq μ]
    have hrhs_p : p * ((p + q) * n - 1) = (p + q) * (p * n - 1) + q := by
      zify [hpqn, hpn]; ring
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hsum_p
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + q) (by omega)
    · apply Nat.eq_of_mul_eq_mul_left hp
      rw [hsum_p, h, hrhs_p]
  constructor
  · rintro ⟨_, hdvd, hlen⟩
    exact ⟨(hsum_equiv hdvd).mp hlen, hdvd⟩
  · rintro ⟨hsum, hdvd⟩
    refine ⟨fun j ↦ ?_, hdvd, (hsum_equiv hdvd).mpr hsum⟩
    have hdj : d j ≤ p * n - 1 :=
      hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hle : p * n ≤ (p + q) * n := Nat.mul_le_mul_right n (by omega)
    omega

/-- **Weak rational Dyck excursion Fuss–Catalan product formula.** For positive jump magnitudes
`p, q > 0` and any size `n ≥ 0`, `E_n^{(p, q)}` equals the alternating weighted sum over integer
partitions `μ ⊢ q` of congruence-filtered Fuss–Catalan products of length `partLen μ`. -/
theorem weakExcursionCount_eq_sum_fussCatalan {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (weakExcursionCount p q n : ℚ) =
      ∑ μ : Nat.Partition q,
        ((-1 : ℚ) ^ (partLen μ - 1) * (q : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
          ∑ u ∈ (Finset.Nat.antidiagonalTuple (partLen μ) (q * n)).filter
              (fun u ↦ ∀ j : Fin (partLen μ), q ∣ p * u j + partGet μ j),
            ∏ j : Fin (partLen μ),
              fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
                ((partGet μ j : ℚ) / (q : ℚ)) (u j) := by
  rw [weakExcursionCount_eq_neg_coeff_exp_logEndpointDown hp hq n,
    ← neg_one_smul (PowerSeries ℚ) (∑ r ∈ Finset.Icc 1 q, _),
    coeff_exp_sum_eq_sum_partitions q (-1 : PowerSeries ℚ) (logEndpointDown p q),
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hlen_pos : 0 < partLen μ := partLen_pos hq μ
  have hpow_neg : (-1 : PowerSeries ℚ) ^ (partLen μ) = PowerSeries.C ((-1 : ℚ) ^ (partLen μ)) := by
    rw [← map_one (PowerSeries.C (R := ℚ)), ← map_neg, ← map_pow]
  have hsign : -((-1 : ℚ) ^ (partLen μ)) = (-1 : ℚ) ^ (partLen μ - 1) := by
    conv_lhs => rw [show partLen μ = (partLen μ - 1) + 1 by omega, pow_succ, mul_neg_one, neg_neg]
  rw [hpow_neg, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ← map_mul, PowerSeries.coeff_C_mul,
    coeff_prod_logEndpointDown hp hq (one_le_partGet μ) ((p + q) * n + 1),
    weak_index_finset_eq hp hq μ n]
  have hw := prod_div_partGet_mul_inv_fact (q : ℚ) μ
  set S : ℚ := ∑ u ∈ (Finset.Nat.antidiagonalTuple (partLen μ) (q * n)).filter
      (fun u ↦ ∀ j : Fin (partLen μ), q ∣ p * u j + partGet μ j),
    ∏ j : Fin (partLen μ),
      fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((partGet μ j : ℚ) / (q : ℚ)) (u j)
  calc -((1 / (partMultFactProd μ : ℚ) * (-1 : ℚ) ^ partLen μ) *
        ((∏ j : Fin (partLen μ), (q : ℚ) / (partGet μ j : ℚ)) * S))
      = (-((-1 : ℚ) ^ partLen μ)) *
          ((1 / (partMultFactProd μ : ℚ)) *
            (∏ j : Fin (partLen μ), (q : ℚ) / (partGet μ j : ℚ))) * S := by ring
    _ = ((-1 : ℚ) ^ (partLen μ - 1) * (q : ℚ) ^ partLen μ / (centralizerZ μ : ℚ)) * S := by
        rw [hsign, hw]; ring

/-- **Strict rational Dyck excursion Fuss–Catalan product formula.** For positive jump magnitudes
`p, q > 0` and any positive size `n ≥ 1`, `T_n^{(p, q)}` equals the positive weighted sum over
integer partitions `μ ⊢ q` of congruence-filtered Fuss–Catalan products of length `partLen μ`. -/
theorem strictExcursionCount_eq_sum_fussCatalan {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) :
    (strictExcursionCount p q n : ℚ) =
      ∑ μ : Nat.Partition q,
        ((p : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
          ∑ d ∈ (Finset.Nat.antidiagonalTuple (partLen μ) (p * n - 1)).filter
              (fun d ↦ ∀ j : Fin (partLen μ), p ∣ q * d j + partGet μ j),
            ∏ j : Fin (partLen μ),
              fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ))
                ((partGet μ j : ℚ) / (p : ℚ)) (d j) := by
  rw [strictExcursionCount_eq_coeff_exp_logEndpointUp hp hq hn,
    ← one_smul (PowerSeries ℚ) (∑ r ∈ Finset.Icc 1 q, _),
    coeff_exp_sum_eq_sum_partitions q (1 : PowerSeries ℚ) (logEndpointUp p q), map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [one_pow, mul_one, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_C_mul,
    coeff_prod_logEndpointUp hp hq (one_le_partGet μ) ((p + q) * n - 1),
    strict_index_finset_eq hp hq hn μ, ← mul_assoc, prod_div_partGet_mul_inv_fact (p : ℚ) μ]

/-- Parameter positivity, positive integer upper binomial argument `K = ((p + q) * u + λ_j) / q`,
ordinary binomial expression, and strict positivity of each weak Fuss–Catalan factor under
`q ∣ p * u + λ_j`. -/
theorem weak_fussCatalan_factor_spec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (μ : Nat.Partition q) (j : Fin (partLen μ)) {u : ℕ} (hdvd : q ∣ p * u + partGet μ j) :
    let K := ((p + q) * u + partGet μ j) / q
    0 < ((p + q : ℕ) : ℚ) / (q : ℚ) ∧
      0 < (partGet μ j : ℚ) / (q : ℚ) ∧
      0 < K ∧
      u ≤ K ∧
      (((p + q : ℕ) : ℚ) / (q : ℚ)) * (u : ℚ) + (partGet μ j : ℚ) / (q : ℚ) = (K : ℚ) ∧
      fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((partGet μ j : ℚ) / (q : ℚ)) u =
        ((partGet μ j : ℚ) / ((q : ℚ) * (K : ℚ))) * (K.choose u : ℚ) ∧
      0 < fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((partGet μ j : ℚ) / (q : ℚ)) u := by
  dsimp only
  have hr : 1 ≤ partGet μ j := one_le_partGet μ j
  have hdvd_tot : q ∣ (p + q) * u + partGet μ j := by
    rw [show (p + q) * u + partGet μ j = q * u + (p * u + partGet μ j) by ring]
    exact dvd_add (dvd_mul_right q u) hdvd
  have hmul : q * (((p + q) * u + partGet μ j) / q) = (p + q) * u + partGet μ j :=
    Nat.mul_div_cancel' hdvd_tot
  have hK_pos : 0 < ((p + q) * u + partGet μ j) / q := by
    rcases hK : ((p + q) * u + partGet μ j) / q with _ | K'
    · rw [hK, Nat.mul_zero] at hmul; omega
    · exact Nat.succ_pos K'
  have hu_le : u ≤ ((p + q) * u + partGet μ j) / q := by nlinarith
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have harg : (((p + q : ℕ) : ℚ) / (q : ℚ)) * (u : ℚ) + (partGet μ j : ℚ) / (q : ℚ) =
      ((((p + q) * u + partGet μ j) / q : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hq_ne
    have hmulQ : (q : ℚ) * ((((p + q) * u + partGet μ j) / q : ℕ) : ℚ) =
        ((p + q : ℕ) : ℚ) * (u : ℚ) + (partGet μ j : ℚ) := by exact_mod_cast hmul
    rw [hmulQ]; field_simp [hq_ne]
  have hfc : fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((partGet μ j : ℚ) / (q : ℚ)) u =
      ((partGet μ j : ℚ) / ((q : ℚ) * ((((p + q) * u + partGet μ j) / q : ℕ) : ℚ))) *
        ((((p + q) * u + partGet μ j) / q).choose u : ℚ) := by
    rw [fussCatalanCoeff_eq_nat_choose hK_pos harg, div_div]
  have hch_pos : 0 < (((p + q) * u + partGet μ j) / q).choose u := Nat.choose_pos hu_le
  refine ⟨by positivity, by positivity, hK_pos, hu_le, harg, hfc, ?_⟩
  rw [hfc]; positivity

/-- Parameter positivity, positive integer upper binomial argument `K = ((p + q) * d + λ_j) / p`,
ordinary binomial expression, and strict positivity of each strict Fuss–Catalan factor under
`p ∣ q * d + λ_j`. -/
theorem strict_fussCatalan_factor_spec {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (μ : Nat.Partition q) (j : Fin (partLen μ)) {d : ℕ} (hdvd : p ∣ q * d + partGet μ j) :
    let K := ((p + q) * d + partGet μ j) / p
    0 < ((p + q : ℕ) : ℚ) / (p : ℚ) ∧
      0 < (partGet μ j : ℚ) / (p : ℚ) ∧
      0 < K ∧
      d ≤ K ∧
      (((p + q : ℕ) : ℚ) / (p : ℚ)) * (d : ℚ) + (partGet μ j : ℚ) / (p : ℚ) = (K : ℚ) ∧
      fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ)) d =
        ((partGet μ j : ℚ) / ((p : ℚ) * (K : ℚ))) * (K.choose d : ℚ) ∧
      0 < fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ)) d := by
  dsimp only
  have hr : 1 ≤ partGet μ j := one_le_partGet μ j
  have hdvd_tot : p ∣ (p + q) * d + partGet μ j := by
    rw [show (p + q) * d + partGet μ j = p * d + (q * d + partGet μ j) by ring]
    exact dvd_add (dvd_mul_right p d) hdvd
  have hmul : p * (((p + q) * d + partGet μ j) / p) = (p + q) * d + partGet μ j :=
    Nat.mul_div_cancel' hdvd_tot
  have hK_pos : 0 < ((p + q) * d + partGet μ j) / p := by
    rcases hK : ((p + q) * d + partGet μ j) / p with _ | K'
    · rw [hK, Nat.mul_zero] at hmul; omega
    · exact Nat.succ_pos K'
  have hd_le : d ≤ ((p + q) * d + partGet μ j) / p := by nlinarith
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have harg : (((p + q : ℕ) : ℚ) / (p : ℚ)) * (d : ℚ) + (partGet μ j : ℚ) / (p : ℚ) =
      ((((p + q) * d + partGet μ j) / p : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hp_ne
    have hmulQ : (p : ℚ) * ((((p + q) * d + partGet μ j) / p : ℕ) : ℚ) =
        ((p + q : ℕ) : ℚ) * (d : ℚ) + (partGet μ j : ℚ) := by exact_mod_cast hmul
    rw [hmulQ]; field_simp [hp_ne]
  have hfc : fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ)) d =
      ((partGet μ j : ℚ) / ((p : ℚ) * ((((p + q) * d + partGet μ j) / p : ℕ) : ℚ))) *
        ((((p + q) * d + partGet μ j) / p).choose d : ℚ) := by
    rw [fussCatalanCoeff_eq_nat_choose hK_pos harg, div_div]
  have hch_pos : 0 < (((p + q) * d + partGet μ j) / p).choose d := Nat.choose_pos hd_le
  refine ⟨by positivity, by positivity, hK_pos, hd_le, harg, hfc, ?_⟩
  rw [hfc]; positivity

/-- Every congruence-admissible summand in `strictExcursionCount_eq_sum_fussCatalan` is strictly
positive. -/
theorem strict_partition_summand_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (μ : Nat.Partition q) {d : Fin (partLen μ) → ℕ}
    (hd : ∀ j : Fin (partLen μ), p ∣ q * d j + partGet μ j) :
    0 < ((p : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
        ∏ j : Fin (partLen μ),
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ)) (d j) := by
  have hz : 0 < (centralizerZ μ : ℚ) := Nat.cast_pos.mpr (centralizerZ_pos μ)
  have hprod : 0 < ∏ j : Fin (partLen μ),
      fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ)) (d j) :=
    Finset.prod_pos fun j _ ↦ (strict_fussCatalan_factor_spec hp hq μ j (hd j)).2.2.2.2.2.2
  positivity

/-- Exchanged-jump symmetry allows indexing `weakExcursionCount p q n` by partitions of `min p q`
with at most `min p q` Fuss–Catalan factors per product. -/
theorem weakExcursionCount_eq_sum_min_partitions {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    let m := min p q
    let M := max p q
    (∀ μ : Nat.Partition m, partLen μ ≤ m) ∧
      (weakExcursionCount p q n : ℚ) =
        ∑ μ : Nat.Partition m,
          ((-1 : ℚ) ^ (partLen μ - 1) * (m : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
            ∑ u ∈ (Finset.Nat.antidiagonalTuple (partLen μ) (m * n)).filter
                (fun u ↦ ∀ j : Fin (partLen μ), m ∣ M * u j + partGet μ j),
              ∏ j : Fin (partLen μ),
                fussCatalanCoeff (((M + m : ℕ) : ℚ) / (m : ℚ))
                  ((partGet μ j : ℚ) / (m : ℚ)) (u j) := by
  dsimp only
  have hlen : ∀ μ : Nat.Partition (min p q), partLen μ ≤ min p q := fun μ ↦ by
    have hsum := sum_partGet_eq μ
    have hge : ∑ _j : Fin (partLen μ), 1 ≤ ∑ j : Fin (partLen μ), partGet μ j :=
      Finset.sum_le_sum fun j _ ↦ one_le_partGet μ j
    simpa [hsum] using hge
  refine ⟨hlen, ?_⟩
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq, weakExcursionCount_comm p q n]
    exact weakExcursionCount_eq_sum_fussCatalan hq hp n
  · rw [min_eq_right hqp, max_eq_left hqp]
    exact weakExcursionCount_eq_sum_fussCatalan hp hq n

/-- Exchanged-jump symmetry allows indexing `strictExcursionCount p q n` (`n ≥ 1`) by partitions of
`min p q` with at most `min p q` Fuss–Catalan factors per product. -/
theorem strictExcursionCount_eq_sum_min_partitions {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) :
    let m := min p q
    let M := max p q
    (∀ μ : Nat.Partition m, partLen μ ≤ m) ∧
      (strictExcursionCount p q n : ℚ) =
        ∑ μ : Nat.Partition m,
          ((M : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
            ∑ d ∈ (Finset.Nat.antidiagonalTuple (partLen μ) (M * n - 1)).filter
                (fun d ↦ ∀ j : Fin (partLen μ), M ∣ m * d j + partGet μ j),
              ∏ j : Fin (partLen μ),
                fussCatalanCoeff (((M + m : ℕ) : ℚ) / (M : ℚ))
                  ((partGet μ j : ℚ) / (M : ℚ)) (d j) := by
  dsimp only
  have hlen : ∀ μ : Nat.Partition (min p q), partLen μ ≤ min p q :=
    (weakExcursionCount_eq_sum_min_partitions hp hq n).1
  refine ⟨hlen, ?_⟩
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq, strictExcursionCount_comm p q n]
    exact strictExcursionCount_eq_sum_fussCatalan hq hp hn
  · rw [min_eq_right hqp, max_eq_left hqp]
    exact strictExcursionCount_eq_sum_fussCatalan hp hq hn

/-- Worked strict partition contribution for `(p, q, n) = (4, 3, 1)` and `λ = (2, 1)`: the unique
congruence-admissible pair `(d_1, d_2) = (2, 1)` contributes `8 * (3 / 4) * (1 / 4) = 3 / 2`. -/
theorem strict_example_4_3_1_two_one :
    fussCatalanCoeff (7 / 4) (1 / 2) 2 = 3 / 4 ∧
      fussCatalanCoeff (7 / 4) (1 / 4) 1 = 1 / 4 ∧
      (8 : ℚ) * fussCatalanCoeff (7 / 4) (1 / 2) 2 * fussCatalanCoeff (7 / 4) (1 / 4) 1 =
        3 / 2 := by
  have h1 : fussCatalanCoeff (7 / 4) (1 / 2) 2 = 3 / 4 := by
    rw [fussCatalanCoeff_eq_nat_choose (K := 4) (by decide) (by norm_num),
      (show Nat.choose 4 2 = 6 by decide)]
    norm_num
  have h2 : fussCatalanCoeff (7 / 4) (1 / 4) 1 = 1 / 4 := by
    rw [fussCatalanCoeff_eq_nat_choose (K := 2) (by decide) (by norm_num),
      (show Nat.choose 2 1 = 2 by decide)]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Total strict excursion count `T_1^{(4, 3)} = 5`. -/
theorem strictExcursionCount_4_3_1 : strictExcursionCount 4 3 1 = 5 := by decide

/-- Worked fractional weak factor `C_{7/3, 1/3}(2) = 2 / 3` corresponding to `(4, 3)`, `λ_j = 1`,
and `u = 2` (`K = 5`, `binom(5, 2) = 10`). -/
theorem fussCatalanCoeff_7_3_1_3_2 : fussCatalanCoeff (7 / 3) (1 / 3) 2 = 2 / 3 := by
  rw [fussCatalanCoeff_eq_nat_choose (K := 5) (by decide) (by norm_num),
    (show Nat.choose 5 2 = 10 by decide)]
  norm_num

/-- At `n = 0` in the weak formula, `u = 0` satisfies `∀ j, q ∣ λ_j` if and only if `μ` is the
one-part partition `(q)`. -/
theorem weakExcursionCount_zero_partition_unique {q : ℕ} (hq : 0 < q) (μ : Nat.Partition q) :
    (∀ j : Fin (partLen μ), q ∣ partGet μ j) ↔ partLen μ = 1 := by
  refine ⟨fun hdvd ↦ ?_, fun h1 j ↦ ?_⟩
  · have hsum := sum_partGet_eq μ
    have hge : ∑ _j : Fin (partLen μ), q ≤ ∑ j : Fin (partLen μ), partGet μ j :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_of_dvd (one_le_partGet μ j) (hdvd j)
    have hpos := partLen_pos hq μ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hge
    nlinarith
  · have hsum := sum_partGet_eq μ
    have huniq : ∀ i : Fin (partLen μ), i = j := fun i ↦ Fin.ext (by omega)
    rw [Finset.sum_eq_single j (fun i _ hne ↦ absurd (huniq i) hne) (by simp)] at hsum
    rw [hsum]

/-! ### Congruence Reindexing and Shifted Binomial Convolutions -/

/-- When `q = 1`, all congruence remainders `kResidue p 1 r σ` vanish. -/
@[simp, grind =]
theorem kResidue_one_right (p r : ℕ) (σ : ℤ) : kResidue p 1 r σ = 0 := by
  have hlt := kResidue_lt (p := p) Nat.zero_lt_one r σ; omega

/-- Evaluation helper for `kResidue`: if `Nat.Coprime p q`, `k < q`, and `q ∣ p * k + σ * r` in
`ℤ`, then `kResidue p q r σ = k`. -/
theorem kResidue_eq_of_lt_dvd {p q r : ℕ} {σ : ℤ} {k : ℕ} (hpq : Nat.Coprime p q)
    (hk : k < q) (hdvd : (q : ℤ) ∣ (p : ℤ) * (k : ℤ) + σ * (r : ℤ)) :
    kResidue p q r σ = k :=
  (eq_kResidue_of_dvd hpq hk hdvd).symm

/-- Worked congruence remainders and offsets for `(p, q) = (4, 3)`: `k_1^+ = 2`, `a_1^+ = 5`,
`δ_{(1,1,1)}^+ = 2`, `k_1^- = 1`, and `b_1 = 1`. -/
theorem residues_4_3_examples :
    kResidue 4 3 1 1 = 2 ∧
      aOffset 4 3 1 1 = 5 ∧
      deltaShift 4 3 (Nat.Partition.ofSums 3 {1, 1, 1} rfl) 1 = 2 ∧
      kResidue 4 3 1 (-1) = 1 ∧
      bMinus 4 3 1 = 1 := by
  have hk1 : kResidue 4 3 1 1 = 2 :=
    kResidue_eq_of_lt_dvd (by decide) (by decide) ⟨3, by decide⟩
  have ha1 : aOffset 4 3 1 1 = 5 := by rw [aOffset_def, hk1]; decide
  have hk2 : kResidue 4 3 1 (-1) = 1 :=
    kResidue_eq_of_lt_dvd (by decide) (by decide) ⟨1, by decide⟩
  have hb1 : bMinus 4 3 1 = 1 := by rw [bMinus_def, hk2]; decide
  let μ : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 1, 1} rfl
  have hlen : partLen μ = 3 := by rw [partLen_eq_card_parts]; decide
  have hget : ∀ j : Fin (partLen μ), partGet μ j = 1 := fun j ↦ by
    have hmem : partGet μ j ∈ μ.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.get_mem (partList μ) j)
    change partGet μ j ∈ ({1, 1, 1} : Multiset ℕ) at hmem
    simpa using hmem
  have hdel : deltaShift 4 3 μ 1 = 2 := by
    rw [deltaShift_def, Finset.sum_congr rfl fun j _ ↦ by rw [hget j, hk1], Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hlen]
    decide
  exact ⟨hk1, ha1, hdel, hk2, hb1⟩

private theorem partLen_eq_one_of_partGet_eq {q : ℕ} (μ : Nat.Partition q)
    {j : Fin (partLen μ)} (hj : partGet μ j = q) : partLen μ = 1 := by
  by_contra hne
  have hpos : 0 < partLen μ := Nat.zero_lt_of_lt j.2
  have hgt1 : 1 < partLen μ := by omega
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin (partLen μ), i ≠ j := by
    by_cases h0 : (⟨0, hpos⟩ : Fin (partLen μ)) = j
    · exact ⟨⟨1, hgt1⟩, fun h ↦ by have := Fin.mk.inj (h0.trans h.symm); omega⟩
    · exact ⟨⟨0, hpos⟩, h0⟩
  have hsum := sum_partGet_eq μ
  have hpair : partGet μ j + partGet μ i ≤ ∑ k : Fin (partLen μ), partGet μ k := by
    rw [← Finset.sum_pair hi_ne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  have hi_pos := one_le_partGet μ i
  omega

/-- For coprime `p, q > 0`, `n ≥ 1`, `μ ⊢ q`, and any `v ∈ tupleSumInt (partLen μ) (n - δ_μ^-)`,
every shifted strict Fuss–Catalan index `p * v_j + b_{λ_j}` is nonnegative (including the one-part
partition `μ = (q)` where `v_0 = n ≥ 1` and `p * n - 1 ≥ 0`). -/
theorem strict_shifted_index_nonneg {p q n : ℕ} (hp : 0 < p) (hpq : Nat.Coprime p q)
    (hn : 1 ≤ n) (μ : Nat.Partition q) {v : Fin (partLen μ) → ℕ}
    (hv : v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ (-1) : ℤ)))
    (j : Fin (partLen μ)) :
    0 ≤ (p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j) := by
  rcases lt_or_eq_of_le (partGet_le μ j) with hlt | heq
  · have hb := bMinus_nonneg_of_lt hpq (one_le_partGet μ j) hlt
    nlinarith
  · have hq : 0 < q := heq ▸ one_le_partGet μ j
    have hlen1 : partLen μ = 1 := partLen_eq_one_of_partGet_eq μ heq
    have huniq : ∀ i : Fin (partLen μ), i = j := fun i ↦ Fin.ext (by omega)
    have hdel0 : deltaShift p q μ (-1) = 0 := by
      rw [deltaShift_def, Finset.sum_eq_single j (fun i _ hne ↦ absurd (huniq i) hne) (by simp),
        heq, kResidue_self_neg_one, Nat.zero_div]
    have hv_sum := mem_tupleSumInt.mp hv
    rw [hdel0, Nat.cast_zero, sub_zero,
      Finset.sum_eq_single j (fun i _ hne ↦ absurd (huniq i) hne) (by simp)] at hv_sum
    rw [heq, bMinus_self p hq, hv_sum]
    nlinarith

/-- For coprime `p, q > 0`, `μ ⊢ q`, and any `v : Fin (partLen μ) → ℕ`, every shifted weak
step-length `(p + q) * v_j + a_{λ_j}^+` is strictly positive. -/
theorem weak_shifted_len_pos {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (μ : Nat.Partition q) (v : Fin (partLen μ) → ℕ) (j : Fin (partLen μ)) :
    0 < ((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) 1 := by
  have ha := aOffset_pos_one hq hpq (one_le_partGet μ j)
  have h1 : 0 ≤ ((p + q : ℕ) : ℤ) * (v j : ℤ) := by positivity
  linarith

/-- Whenever `0 < q`, `Nat.Coprime p q`, `1 ≤ r`, and `0 ≤ p * v + b_r`, the shifted strict
step-length `(p + q) * v + a_r^-` is strictly positive and equals
`(p * v + b_r) + (q * v + k_r^-)`. -/
theorem strict_len_pos_of_index_nonneg {p q r v : ℕ} (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q r) :
    0 < ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1) ∧
      ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1) =
        ((p : ℤ) * (v : ℤ) + bMinus p q r) + ((q * v + kResidue p q r (-1) : ℕ) : ℤ) := by
  have hdecomp : ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1) =
      ((p : ℤ) * (v : ℤ) + bMinus p q r) + ((q * v + kResidue p q r (-1) : ℕ) : ℤ) := by
    rw [bMinus_eq_sub hq r]; push_cast; ring
  refine ⟨?_, hdecomp⟩
  have hqv : 0 ≤ ((q * v + kResidue p q r (-1) : ℕ) : ℤ) := Nat.cast_nonneg _
  by_contra hle
  have h0 : ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1) = 0 := by linarith
  have hd0 : (p : ℤ) * (v : ℤ) + bMinus p q r = 0 := by linarith
  have hqv0 : q * v + kResidue p q r (-1) = 0 := by omega
  have hv0 : v = 0 := by nlinarith
  have hk0 : kResidue p q r (-1) = 0 := by omega
  have hb0 : bMinus p q r = 0 := by subst hv0; simpa using hd0
  have hmb := mul_bMinus_eq hq hpq r
  rw [hb0, hk0] at hmb; omega

/-- For coprime `p, q > 0`, `n ≥ 1`, `μ ⊢ q`, and any `v ∈ tupleSumInt (partLen μ) (n - δ_μ^-)`,
every shifted strict step-length `(p + q) * v_j + a_{λ_j}^-` is strictly positive. -/
theorem strict_shifted_len_pos {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Nat.Coprime p q)
    (hn : 1 ≤ n) (μ : Nat.Partition q) {v : Fin (partLen μ) → ℕ}
    (hv : v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ (-1) : ℤ)))
    (j : Fin (partLen μ)) :
    0 < ((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) (-1) :=
  (strict_len_pos_of_index_nonneg hq hpq (one_le_partGet μ j)
    (strict_shifted_index_nonneg hp hpq hn μ hv j)).1

/-- **Shifted Fuss–Catalan weak excursion formula.** Incorporating the modulo-`q` congruences into
`u_j = q v_j + k_{λ_j}^+` rewrites `weakExcursionCount p q n` over tuples `v` summing to
`n - δ_μ^+`. -/
theorem weakExcursionCount_eq_shifted_fussCatalan {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (n : ℕ) :
    (weakExcursionCount p q n : ℚ) =
      ∑ μ : Nat.Partition q,
        ((-1 : ℚ) ^ (partLen μ - 1) * (q : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
          ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
            ∏ j : Fin (partLen μ),
              fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ))
                ((partGet μ j : ℚ) / (q : ℚ)) (q * v j + kResidue p q (partGet μ j) 1) := by
  rw [weakExcursionCount_eq_sum_fussCatalan hp hq n]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg _ ?_
  symm
  refine Finset.sum_bij (fun v _ j ↦ q * v j + kResidue p q (partGet μ j) 1) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro v hv
    have hv_sum := mem_tupleSumInt.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_, fun j ↦ ?_⟩
    · have hsum_u : ∑ j : Fin (partLen μ), (q * v j + kResidue p q (partGet μ j) 1) =
          q * (∑ j : Fin (partLen μ), v j) + q * deltaShift p q μ 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_deltaShift_eq hq hpq μ 1]
      zify at hsum_u ⊢
      rw [hsum_u, hv_sum]; ring
    · rw [dvd_add_iff_mod_eq_kResidue hq hpq (partGet μ j)]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (kResidue_lt hq (partGet μ j) 1)]
  · intro v₁ _ v₂ _ h
    ext j
    have hj := congrFun h j
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_sum, hdvd⟩
    have hu_tot := Finset.Nat.mem_antidiagonalTuple.mp hu_sum
    have hu_eq : ∀ j : Fin (partLen μ),
        u j = q * (u j / q) + kResidue p q (partGet μ j) 1 := fun j ↦
      (dvd_add_iff_eq_mul_add_kResidue hq hpq (partGet μ j)).mp (hdvd j)
    refine ⟨fun j ↦ u j / q, mem_tupleSumInt.mpr ?_, funext fun j ↦ (hu_eq j).symm⟩
    have h1 : ∑ j : Fin (partLen μ), u j =
        q * (∑ j : Fin (partLen μ), u j / q) + q * deltaShift p q μ 1 := by
      conv_lhs => rw [Finset.sum_congr rfl fun j _ ↦ hu_eq j]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_deltaShift_eq hq hpq μ 1]
    rw [hu_tot] at h1
    have hnat : ∑ j : Fin (partLen μ), u j / q + deltaShift p q μ 1 = n :=
      Nat.eq_of_mul_eq_mul_left hq (by linarith)
    have hnatZ : ((∑ j : Fin (partLen μ), u j / q + deltaShift p q μ 1 : ℕ) : ℤ) = (n : ℤ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_add, Nat.cast_sum] at hnatZ
    linarith

/-- **Shifted Fuss–Catalan strict excursion formula.** Incorporating the downward-step congruences
into `d_j = p v_j + b_{λ_j}` rewrites `strictExcursionCount p q n` (`n ≥ 1`) over tuples `v`
summing to `n - δ_μ^-`. -/
theorem strictExcursionCount_eq_shifted_fussCatalan {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hn : 1 ≤ n) :
    (strictExcursionCount p q n : ℚ) =
      ∑ μ : Nat.Partition q,
        ((p : ℚ) ^ (partLen μ) / (centralizerZ μ : ℚ)) *
          ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ (-1) : ℤ)),
            ∏ j : Fin (partLen μ),
              fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ))
                ((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat := by
  rw [strictExcursionCount_eq_sum_fussCatalan hp hq hn]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg _ ?_
  have hpn : 1 ≤ p * n := Nat.mul_pos hp hn
  symm
  refine Finset.sum_bij
    (fun v _ j ↦ ((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro v hv
    have hnn : ∀ j : Fin (partLen μ), 0 ≤ (p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j) :=
      strict_shifted_index_nonneg hp hpq hn μ hv
    have hcast : ∀ j : Fin (partLen μ),
        ((((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat : ℕ) : ℤ) =
          (p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j) := fun j ↦ Int.toNat_of_nonneg (hnn j)
    refine Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_, fun j ↦ ?_⟩
    · zify [hpn]
      rw [Finset.sum_congr rfl fun j _ ↦ hcast j, Finset.sum_add_distrib, ← Finset.mul_sum,
        mem_tupleSumInt.mp hv, sum_bMinus_eq hq hpq μ]
      ring
    · exact (dvd_mul_add_iff_exists_bMinus hq hpq (partGet μ j)).mpr ⟨v j, hcast j⟩
  · intro v₁ hv₁ v₂ hv₂ h
    ext j
    have h1 := Int.toNat_of_nonneg (strict_shifted_index_nonneg hp hpq hn μ hv₁ j)
    have h2 := Int.toNat_of_nonneg (strict_shifted_index_nonneg hp hpq hn μ hv₂ j)
    have hj : (((p : ℤ) * (v₁ j : ℤ) + bMinus p q (partGet μ j)).toNat : ℤ) =
        (((p : ℤ) * (v₂ j : ℤ) + bMinus p q (partGet μ j)).toNat : ℤ) :=
      congrArg Nat.cast (congrFun h j)
    rw [h1, h2] at hj
    have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hmul_eq : (p : ℤ) * (v₁ j : ℤ) = (p : ℤ) * (v₂ j : ℤ) := by linarith
    exact_mod_cast mul_left_cancel₀ hpZ hmul_eq
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_sum, hdvd⟩
    have hex : ∀ j : Fin (partLen μ),
        ∃ v : ℕ, (d j : ℤ) = (p : ℤ) * (v : ℤ) + bMinus p q (partGet μ j) := fun j ↦
      (dvd_mul_add_iff_exists_bMinus hq hpq (partGet μ j)).mp (hdvd j)
    let v : Fin (partLen μ) → ℕ := fun j ↦ Classical.choose (hex j)
    have hv_spec : ∀ j : Fin (partLen μ),
        (d j : ℤ) = (p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j) := fun j ↦
      Classical.choose_spec (hex j)
    refine ⟨v, mem_tupleSumInt.mpr ?_, funext fun j ↦ ?_⟩
    · have htot : ∑ j : Fin (partLen μ), (d j : ℤ) = ((p * n - 1 : ℕ) : ℤ) := by
        exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp hd_sum
      rw [Finset.sum_congr rfl fun j _ ↦ hv_spec j, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_bMinus_eq hq hpq μ, Nat.cast_sub hpn, Nat.cast_mul, Nat.cast_one] at htot
      have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      exact mul_left_cancel₀ hpZ (by linarith)
    · rw [← hv_spec j, Int.toNat_natCast]

/-- Single-factor ordinary binomial identity for the weak shifted Fuss–Catalan factor:
`(q / r) C_{(p+q)/q, r/q}(q v + k_r^+) = binom((p+q)v + a_r^+, q v + k_r^+) / ((p+q)v + a_r^+)`. -/
theorem weak_shifted_factor_eq_choose {p q r : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (hr : 1 ≤ r) (v : ℕ) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1).toNat
    0 < K ∧
      (K : ℤ) = ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1 ∧
      ((q : ℚ) / (r : ℚ)) *
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((r : ℚ) / (q : ℚ))
            (q * v + kResidue p q r 1) =
        (K.choose (q * v + kResidue p q r 1) : ℚ) / (K : ℚ) := by
  dsimp only
  set Kz : ℤ := ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r 1
  have hKz_pos : 0 < Kz := by
    have ha := aOffset_pos_one hq hpq hr
    have h1 : 0 ≤ ((p + q : ℕ) : ℤ) * (v : ℤ) := by positivity
    linarith
  have hK_cast : (Kz.toNat : ℤ) = Kz := Int.toNat_of_nonneg hKz_pos.le
  have hK_pos : 0 < Kz.toNat := by omega
  have hqZ : (q : ℤ) * (Kz.toNat : ℤ) =
      ((p + q : ℕ) : ℤ) * ((q * v + kResidue p q r 1 : ℕ) : ℤ) + (r : ℤ) := by
    rw [hK_cast]; dsimp [Kz]
    have hma := mul_aOffset_eq hq hpq r 1
    push_cast at hma ⊢
    linear_combination hma
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (((p + q : ℕ) : ℚ) / (q : ℚ)) * ((q * v + kResidue p q r 1 : ℕ) : ℚ) +
      (r : ℚ) / (q : ℚ) = (Kz.toNat : ℚ) := by
    apply mul_left_cancel₀ hq_ne
    have hqQ : (q : ℚ) * (Kz.toNat : ℚ) =
        ((p + q : ℕ) : ℚ) * ((q * v + kResidue p q r 1 : ℕ) : ℚ) + (r : ℚ) := by
      exact_mod_cast hqZ
    rw [hqQ]; field_simp [hq_ne]
  refine ⟨hK_pos, hK_cast, ?_⟩
  rw [fussCatalanCoeff_eq_nat_choose hK_pos harg]
  field_simp [hq_ne, hr_ne, (Nat.cast_ne_zero.mpr hK_pos.ne' : (Kz.toNat : ℚ) ≠ 0)]

/-- Single-factor ordinary binomial identities for the strict shifted Fuss–Catalan factor:
`(p / r) C_{(p+q)/p, r/p}(p v + b_r) = binom(K, p v + b_r) / K = binom(K, q v + k_r^-) / K` with
`K = (p + q) v + a_r^- > 0` whenever `0 ≤ p v + b_r`. -/
theorem strict_shifted_factor_eq_choose {p q r v : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hr : 1 ≤ r) (hd : 0 ≤ (p : ℤ) * (v : ℤ) + bMinus p q r) :
    let K := (((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)).toNat
    let d := ((p : ℤ) * (v : ℤ) + bMinus p q r).toNat
    0 < K ∧
      (K : ℤ) = ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1) ∧
      ((p : ℚ) / (r : ℚ)) *
          fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((r : ℚ) / (p : ℚ)) d =
        (K.choose d : ℚ) / (K : ℚ) ∧
      (K.choose d : ℚ) / (K : ℚ) = (K.choose (q * v + kResidue p q r (-1)) : ℚ) / (K : ℚ) := by
  dsimp only
  obtain ⟨hKz_pos, hdecomp⟩ := strict_len_pos_of_index_nonneg hq hpq hr hd
  set Kz : ℤ := ((p + q : ℕ) : ℤ) * (v : ℤ) + aOffset p q r (-1)
  set dz : ℤ := (p : ℤ) * (v : ℤ) + bMinus p q r
  have hK_cast : (Kz.toNat : ℤ) = Kz := Int.toNat_of_nonneg hKz_pos.le
  have hd_cast : (dz.toNat : ℤ) = dz := Int.toNat_of_nonneg hd
  have hK_pos : 0 < Kz.toNat := by omega
  have hK_add : Kz.toNat = dz.toNat + (q * v + kResidue p q r (-1)) := by
    exact_mod_cast (by rw [Nat.cast_add, hK_cast, hd_cast]; exact hdecomp :
      (Kz.toNat : ℤ) = ((dz.toNat + (q * v + kResidue p q r (-1)) : ℕ) : ℤ))
  have hpZ : (p : ℤ) * (Kz.toNat : ℤ) = ((p + q : ℕ) : ℤ) * (dz.toNat : ℤ) + (r : ℤ) := by
    have hqb := mul_bMinus_eq hq hpq r
    have hqd : (q : ℤ) * dz = (p : ℤ) * ((q * v + kResidue p q r (-1) : ℕ) : ℤ) - (r : ℤ) := by
      dsimp [dz]; linear_combination hqb
    rw [hK_cast, hd_cast, hdecomp]
    push_cast at hqd ⊢
    linear_combination -hqd
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (((p + q : ℕ) : ℚ) / (p : ℚ)) * (dz.toNat : ℚ) + (r : ℚ) / (p : ℚ) =
      (Kz.toNat : ℚ) := by
    apply mul_left_cancel₀ hp_ne
    have hpQ : (p : ℚ) * (Kz.toNat : ℚ) = ((p + q : ℕ) : ℚ) * (dz.toNat : ℚ) + (r : ℚ) := by
      exact_mod_cast hpZ
    rw [hpQ]; field_simp [hp_ne]
  have hsymm : Kz.toNat.choose dz.toNat = Kz.toNat.choose (q * v + kResidue p q r (-1)) := by
    rw [hK_add]; exact Nat.choose_symm_add
  refine ⟨hK_pos, hK_cast, ?_, by rw [hsymm]⟩
  rw [fussCatalanCoeff_eq_nat_choose hK_pos harg]
  field_simp [hp_ne, hr_ne, (Nat.cast_ne_zero.mpr hK_pos.ne' : (Kz.toNat : ℚ) ≠ 0)]

/-- **Ordinary-binomial weak excursion convolution formula.** For coprime `p, q > 0` and `n ≥ 0`,
`E_n^{(p, q)}` equals the partition-weighted sum of products of
`binom((p + q) v_j + a_{λ_j}^+, q v_j + k_{λ_j}^+) / ((p + q) v_j + a_{λ_j}^+)`. -/
theorem weakExcursionCount_eq_shifted_binomial {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (n : ℕ) :
    (weakExcursionCount p q n : ℚ) =
      ∑ μ : Nat.Partition q,
        ((-1 : ℚ) ^ (partLen μ - 1) / (partMultFactProd μ : ℚ)) *
          ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ 1 : ℤ)),
            ∏ j : Fin (partLen μ),
              (let K := (((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) 1).toNat
              (K.choose (q * v j + kResidue p q (partGet μ j) 1) : ℚ) / (K : ℚ)) := by
  rw [weakExcursionCount_eq_shifted_fussCatalan hp hq hpq n]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hw := prod_div_partGet_mul_inv_fact (q : ℚ) μ
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfac : ∀ j : Fin (partLen μ),
      fussCatalanCoeff (((p + q : ℕ) : ℚ) / (q : ℚ)) ((partGet μ j : ℚ) / (q : ℚ))
          (q * v j + kResidue p q (partGet μ j) 1) =
        ((partGet μ j : ℚ) / (q : ℚ)) *
          (let K := (((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) 1).toNat
          (K.choose (q * v j + kResidue p q (partGet μ j) 1) : ℚ) / (K : ℚ)) := fun j ↦ by
    have hr := one_le_partGet μ j
    have hr_ne : (partGet μ j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := (weak_shifted_factor_eq_choose hq hpq hr (v j)).2.2
    dsimp only at h ⊢
    rw [← h]; field_simp [hq_ne, hr_ne]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hinv : (∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (q : ℚ)) *
      (∏ j : Fin (partLen μ), (q : ℚ) / (partGet μ j : ℚ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hr_ne : (partGet μ j : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := one_le_partGet μ j; omega)
    field_simp [hq_ne, hr_ne]
  set P : ℚ := ∏ j : Fin (partLen μ),
    (let K := (((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) 1).toNat
    (K.choose (q * v j + kResidue p q (partGet μ j) 1) : ℚ) / (K : ℚ))
  calc ((-1 : ℚ) ^ (partLen μ - 1) * (q : ℚ) ^ partLen μ / (centralizerZ μ : ℚ)) *
        ((∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (q : ℚ)) * P)
      = (-1 : ℚ) ^ (partLen μ - 1) * ((q : ℚ) ^ partLen μ / (centralizerZ μ : ℚ)) *
          (∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (q : ℚ)) * P := by ring
    _ = (-1 : ℚ) ^ (partLen μ - 1) * (1 / (partMultFactProd μ : ℚ)) *
          ((∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (q : ℚ)) *
            (∏ j : Fin (partLen μ), (q : ℚ) / (partGet μ j : ℚ))) * P := by
        rw [← hw]; ring
    _ = ((-1 : ℚ) ^ (partLen μ - 1) / (partMultFactProd μ : ℚ)) * P := by rw [hinv]; ring

/-- **Ordinary-binomial strict excursion convolution formula.** For coprime `p, q > 0` and `n ≥ 1`,
`T_n^{(p, q)}` equals the partition-weighted sum of products of
`binom((p + q) v_j + a_{λ_j}^-, q v_j + k_{λ_j}^-) / ((p + q) v_j + a_{λ_j}^-)`. -/
theorem strictExcursionCount_eq_shifted_binomial {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hn : 1 ≤ n) :
    (strictExcursionCount p q n : ℚ) =
      ∑ μ : Nat.Partition q,
        (1 / (partMultFactProd μ : ℚ)) *
          ∑ v ∈ tupleSumInt (partLen μ) ((n : ℤ) - (deltaShift p q μ (-1) : ℤ)),
            ∏ j : Fin (partLen μ),
              (let K := (((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) (-1)).toNat
              (K.choose (q * v j + kResidue p q (partGet μ j) (-1)) : ℚ) / (K : ℚ)) := by
  rw [strictExcursionCount_eq_shifted_fussCatalan hp hq hpq hn]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hw := prod_div_partGet_mul_inv_fact (p : ℚ) μ
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hfac : ∀ j : Fin (partLen μ),
      fussCatalanCoeff (((p + q : ℕ) : ℚ) / (p : ℚ)) ((partGet μ j : ℚ) / (p : ℚ))
          ((p : ℤ) * (v j : ℤ) + bMinus p q (partGet μ j)).toNat =
        ((partGet μ j : ℚ) / (p : ℚ)) *
          (let K := (((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) (-1)).toNat
          (K.choose (q * v j + kResidue p q (partGet μ j) (-1)) : ℚ) / (K : ℚ)) := fun j ↦ by
    have hr := one_le_partGet μ j
    have hr_ne : (partGet μ j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd := strict_shifted_index_nonneg hp hpq hn μ hv j
    obtain ⟨_, _, h1, h2⟩ := strict_shifted_factor_eq_choose hp hq hpq hr hd
    dsimp only at h1 h2 ⊢
    rw [← h2, ← h1]; field_simp [hp_ne, hr_ne]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hinv : (∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (p : ℚ)) *
      (∏ j : Fin (partLen μ), (p : ℚ) / (partGet μ j : ℚ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hr_ne : (partGet μ j : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := one_le_partGet μ j; omega)
    field_simp [hp_ne, hr_ne]
  set P : ℚ := ∏ j : Fin (partLen μ),
    (let K := (((p + q : ℕ) : ℤ) * (v j : ℤ) + aOffset p q (partGet μ j) (-1)).toNat
    (K.choose (q * v j + kResidue p q (partGet μ j) (-1)) : ℚ) / (K : ℚ))
  calc ((p : ℚ) ^ partLen μ / (centralizerZ μ : ℚ)) *
        ((∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (p : ℚ)) * P)
      = (1 / (partMultFactProd μ : ℚ)) *
          ((∏ j : Fin (partLen μ), (partGet μ j : ℚ) / (p : ℚ)) *
            (∏ j : Fin (partLen μ), (p : ℚ) / (partGet μ j : ℚ))) * P := by
        rw [← hw]; ring
    _ = (1 / (partMultFactProd μ : ℚ)) * P := by rw [hinv]; ring

end Papers.arxiv_2610_26596
