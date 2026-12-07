module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.LSeries.Classical
public import Papers.arxiv_2609_03961.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 1 Coprimality and Sharpness Remarks

This module formalizes Remarks 1.1 and 1.2 of Nicolas Robles, Alexandru Zaharescu, and Dirk
Zeindler, *On the exponential sum over squarefree integers* (`arXiv:2609.03961v1`) in Lean with
standard axioms:

- **Geometric progression cap**: `norm_sum_Icc_stdExp_le_halfDistCap`.
- **Rational-point asymptotics and classification**: `exists_norm_sqfreeExpSum_rat_sub_le`,
  `tendsto_sqfreeExpSum_rat_div`, `tsum_moebius_div_sq_of_prime_cube_dvd`, and
  `tsum_moebius_div_sq_of_sq_mul_squarefree`.
- **Coprimality remark**: `exists_norm_sqfreeExpSum_half_sub_le` and
  `not_sqfreeExpSum_bound_without_coprime`, showing that dropping $(a, q) = 1$ allows $S(1/2; N)
  \sim -(2/\pi^2) N$ to defeat any $(N/q + q) \log^5(2N)$ bound with $q = 2\lfloor \frac{1}{2}
  \sqrt{N}\rfloor$ and $a = q/2$.
- **Sharpness of the $q$ and $N / q$ terms**: `exists_sqfreeExpSum_inv_even_lower`,
  `norm_sqfreeExpSum_inv_prime_sq_sub_le`, and `exists_sqfreeExpSum_inv_prime_sq_lower`.

## Main declarations

- `Papers.arxiv_2609_03961.norm_sum_Icc_stdExp_le_halfDistCap`
- `Papers.arxiv_2609_03961.exists_norm_sqfreeExpSum_rat_sub_le`
- `Papers.arxiv_2609_03961.tendsto_sqfreeExpSum_rat_div`
- `Papers.arxiv_2609_03961.tsum_moebius_div_sq_of_prime_cube_dvd`
- `Papers.arxiv_2609_03961.tsum_moebius_div_sq_of_sq_mul_squarefree`
- `Papers.arxiv_2609_03961.exists_norm_sqfreeExpSum_half_sub_le`
- `Papers.arxiv_2609_03961.not_sqfreeExpSum_bound_without_coprime`
- `Papers.arxiv_2609_03961.exists_sqfreeExpSum_inv_even_lower`
- `Papers.arxiv_2609_03961.norm_sqfreeExpSum_inv_prime_sq_sub_le`
- `Papers.arxiv_2609_03961.exists_sqfreeExpSum_inv_prime_sq_lower`

## Source correspondence

- Section 1 (Remark `rem:coprime`): `exists_norm_sqfreeExpSum_half_sub_le`,
  `not_sqfreeExpSum_bound_without_coprime`.
- Section 1 (Remark `rem:sharp`): `exists_sqfreeExpSum_inv_even_lower`,
  `norm_sqfreeExpSum_inv_prime_sq_sub_le`, `exists_sqfreeExpSum_inv_prime_sq_lower`,
  `exists_norm_sqfreeExpSum_rat_sub_le`, `tendsto_sqfreeExpSum_rat_div`,
  `tsum_moebius_div_sq_of_prime_cube_dvd`, `tsum_moebius_div_sq_of_sq_mul_squarefree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open scoped ArithmeticFunction.Moebius BigOperators

private lemma norm_mul_le_of_le_one {a b : ℂ} {C : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ C) :
    ‖a * b‖ ≤ C := by
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_right ha (norm_nonneg b)).trans (by simpa using hb)

/-! ### Geometric progression cap and rational-point asymptotics -/

section RationalAndCoprime

/-- Geometric-progression bound $\bigl|\sum_{m=1}^{K} e(\beta m)\bigr| \le
\min(K, (2\|\beta\|)^{-1})$. -/
theorem norm_sum_Icc_stdExp_le_halfDistCap (K : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 K, CircleMethod.stdExp (β * m)‖ ≤ halfDistCap K β := by
  have htriv : ‖∑ m ∈ Finset.Icc 1 K, CircleMethod.stdExp (β * m)‖ ≤ (K : ℝ) :=
    (norm_sum_le _ _).trans (by simp)
  by_cases h0 : Real.distInt β = 0
  · rwa [halfDistCap_of_distInt_eq_zero h0]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    rw [halfDistCap_of_distInt_pos hpos]; refine le_min htriv ?_
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β
    have hne1 : CircleMethod.stdExp β ≠ 1 := fun heq ↦ by
      rw [heq, sub_self, norm_zero] at h4; linarith
    have hsum : ∑ m ∈ Finset.Icc 1 K, CircleMethod.stdExp (β * m) =
        CircleMethod.stdExp β * ∑ j ∈ Finset.range K, CircleMethod.stdExp β ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun m ↦ m - 1) (fun j ↦ j + 1)
        (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
        (fun _ hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
        (fun _ hm ↦ by simp only [Finset.mem_Icc] at hm; omega) (fun _ _ ↦ by omega)
        fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm
          rw [← pow_succ', show m - 1 + 1 = m by omega, ← CircleMethod.stdExp_nat_mul]
          congr 1; ring
    rw [hsum, geom_sum_eq hne1, norm_mul, CircleMethod.norm_stdExp, one_mul, norm_div]
    have hnum : ‖CircleMethod.stdExp β ^ K - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow])
    calc ‖CircleMethod.stdExp β ^ K - 1‖ / ‖CircleMethod.stdExp β - 1‖
        ≤ 2 / (4 * Real.distInt β) := div_le_div₀ zero_le_two hnum (by positivity) h4
      _ = (2 * Real.distInt β)⁻¹ := by field_simp; ring

private lemma tsum_moebius_div_sq_filter_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑' n : ℕ, if n ≠ 0 ∧ ∀ p ∈ s, ¬ p ∣ n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) =
      (6 / Real.pi ^ 2) * ∏ p ∈ s, ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.prod_empty,
      mul_one]
    rw [← tsum_moebius_div_sq]; congr 1; ext n; by_cases hn : n = 0 <;> simp [hn]
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    let f_s : ℕ → ℝ := fun n ↦ if n ≠ 0 ∧ ∀ q ∈ s, ¬ q ∣ n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
    let f_ins : ℕ → ℝ :=
      fun n ↦ if n ≠ 0 ∧ ∀ q ∈ insert p s, ¬ q ∣ n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
    let f_dvd : ℕ → ℝ :=
      fun n ↦ if n ≠ 0 ∧ (p ∣ n ∧ ∀ q ∈ s, ¬ q ∣ n) then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
    have hsplit : ∀ n, f_s n = f_ins n + f_dvd n := fun n ↦ by
      dsimp [f_s, f_ins, f_dvd]; simp only [Finset.mem_insert, forall_eq_or_imp]
      by_cases hn : n = 0 <;> by_cases hpn : p ∣ n <;> by_cases hqn : ∀ q ∈ s, ¬ q ∣ n <;>
        simp [hn, hpn, hqn]
    have htsum_split : ∑' n, f_s n = (∑' n, f_ins n) + ∑' n, f_dvd n := by
      rw [funext hsplit, (summable_moebius_div_sq_pred _).tsum_add (summable_moebius_div_sq_pred _)]
    have hdvd_eval : ∑' n, f_dvd n = -(1 / (p : ℝ) ^ 2) * ∑' k, f_ins k := by
      have hinj : Function.Injective (fun k : ℕ ↦ p * k) := mul_right_injective₀ hp.ne_zero
      have hsupp : Function.support f_dvd ⊆ Set.range (fun k : ℕ ↦ p * k) := fun n hn ↦ by
        rw [Function.mem_support] at hn; by_contra hnr; apply hn; dsimp [f_dvd]
        split_ifs with h
        · obtain ⟨k, hk⟩ := h.2.1; exact (hnr ⟨k, hk.symm⟩).elim
        · rfl
      rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]; congr 1; ext k; dsimp [f_dvd, f_ins]
      by_cases hk0 : k = 0
      · simp [hk0]
      have hiff_s : (∀ q ∈ s, ¬ q ∣ p * k) ↔ (∀ q ∈ s, ¬ q ∣ k) := by
        refine forall₂_congr fun q hq ↦ ?_
        have hqprime := hs' q hq
        rw [hqprime.dvd_mul, not_or]
        have hndvd : ¬ q ∣ p := fun hdvd ↦
          hps ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp hdvd ▸ hq)
        simp [hndvd]
      by_cases hpk_dvd : p ∣ k
      · have hnot_sq : ¬ Squarefree (p * k) := fun hsq ↦
          hp.not_isUnit (hsq p (mul_dvd_mul_left p hpk_dvd))
        simp [hpk_dvd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
      · have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk_dvd
        have hmu : μ (p * k) = -μ k := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
        by_cases hqs : ∀ q ∈ s, ¬ q ∣ k
        · have hpins : ∀ q ∈ insert p s, ¬ q ∣ k := by
            simp only [Finset.mem_insert, forall_eq_or_imp]; exact ⟨hpk_dvd, hqs⟩
          rw [ite_eq_left ⟨mul_ne_zero hp.ne_zero hk0, ⟨dvd_mul_right p k, hiff_s.mpr hqs⟩⟩,
            ite_eq_left ⟨hk0, hpins⟩, hmu]
          push_cast; ring
        · have hqs' : ¬ ∀ q ∈ s, ¬ q ∣ p * k := fun h ↦ hqs (hiff_s.mp h)
          have hpins : ¬ ∀ q ∈ insert p s, ¬ q ∣ k := fun h ↦
            hqs fun q hq ↦ h q (Finset.mem_insert_of_mem hq)
          rw [ite_eq_right (fun h ↦ hqs' h.2.2), ite_eq_right (fun h ↦ hpins h.2), mul_zero]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (p : ℝ) ^ 2 ≠ 0 := by positivity
    have hfac1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have heq2 : ∑' n, f_ins n = ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) * ∑' n, f_s n := by
      have heq1 : ∑' n, f_s n = (1 - 1 / (p : ℝ) ^ 2) * ∑' n, f_ins n := by
        rw [htsum_split, hdvd_eval]; ring
      rw [heq1]; field_simp [hp0, hfac1]
    change ∑' n, f_ins n = _
    rw [heq2, show ∑' n, f_s n = (6 / Real.pi ^ 2) * ∏ q ∈ s, ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1))
      from ih hs', Finset.prod_insert hps]
    ring

private lemma tsum_even_moebius_div_sq :
    (∑' n : ℕ, if n ≠ 0 ∧ Even n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) = -(2 / Real.pi ^ 2) := by
  let f_all : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ 2
  let f_even : ℕ → ℝ := fun n ↦ if n ≠ 0 ∧ Even n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
  let f_odd : ℕ → ℝ := fun n ↦ if n ≠ 0 ∧ ¬ 2 ∣ n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
  have hsplit : ∀ n, f_all n = f_even n + f_odd n := fun n ↦ by
    dsimp [f_all, f_even, f_odd]
    by_cases hn : n = 0
    · simp [hn]
    · by_cases he : Even n
      · simp [hn, he, even_iff_two_dvd.mp he]
      · simp [hn, he, even_iff_two_dvd.not.mp he]
  have hall : (∑' n, f_all n) = (∑' n, f_even n) + ∑' n, f_odd n := by
    rw [funext hsplit, (summable_moebius_div_sq_pred _).tsum_add (summable_moebius_div_sq_pred _)]
  have hodd_val : ∑' n, f_odd n = 8 / Real.pi ^ 2 := by
    have h := tsum_moebius_div_sq_filter_primes {2} fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp; exact hp ▸ Nat.prime_two
    simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, Nat.cast_ofNat] at h
    rw [h]; ring
  have h6 : ∑' n, f_all n = 6 / Real.pi ^ 2 := tsum_moebius_div_sq
  rw [hall, hodd_val] at h6
  have hsub : ∑' n, f_even n = 6 / Real.pi ^ 2 - 8 / Real.pi ^ 2 := by linarith
  change ∑' n, f_even n = -(2 / Real.pi ^ 2)
  rw [hsub]; ring

private lemma distInt_intCast_div_ge_of_not_dvd {q : ℕ} (hq : 1 ≤ q) {n : ℤ}
    (hndvd : ¬ (q : ℤ) ∣ n) : 1 / (q : ℝ) ≤ Real.distInt ((n : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((n : ℝ) / q)
  rw [hk]
  have hnum_ne : n - k * (q : ℤ) ≠ 0 := fun h ↦ hndvd ⟨k, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((n - k * (q : ℤ) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hnum_ne
  rw [show (n : ℝ) / q - (k : ℝ) = ((n - k * (q : ℤ) : ℤ) : ℝ) / q by
      push_cast; field_simp [hq0.ne'], abs_div, abs_of_pos hq0]
  exact div_le_div_of_nonneg_right h1 hq0.le

private lemma norm_sum_Icc_stdExp_rat_le {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hndvd : ¬ (q : ℤ) ∣ n)
    (K : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 K, CircleMethod.stdExp (((n : ℝ) / q) * m)‖ ≤ (q : ℝ) / 2 := by
  have hd := distInt_intCast_div_ge_of_not_dvd hq hndvd
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd_pos : 0 < Real.distInt ((n : ℝ) / q) := lt_of_lt_of_le (one_div_pos.mpr hq0) hd
  refine (norm_sum_Icc_stdExp_le_halfDistCap K ((n : ℝ) / q)).trans
    ((halfDistCap_le_inv_two_mul_distInt hd_pos).trans ?_)
  rw [show (q : ℝ) / 2 = (2 * (1 / (q : ℝ)))⁻¹ by field_simp [hq0.ne']]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hd zero_le_two)

private lemma norm_sum_Icc_stdExp_sq_not_dvd_le {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : IsCoprime a (q : ℤ)) {N : ℝ} :
    ‖∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N⌋₊).filter (fun d ↦ ¬ q ∣ d ^ 2),
        (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
          CircleMethod.stdExp ((a : ℝ) / q * (d : ℝ) ^ 2 * m)‖ ≤
      ((q : ℝ) / 2) * Real.sqrt N := by
  let M : ℕ := ⌊Real.sqrt N⌋₊
  calc ‖_‖ ≤ ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ q ∣ d ^ 2), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ q ∣ d ^ 2), ((q : ℝ) / 2) :=
        Finset.sum_le_sum fun d hd ↦ by
          rw [Finset.mem_filter] at hd
          have hmu : ‖(μ d : ℂ)‖ ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hnot_dvd : ¬ (q : ℤ) ∣ a * (d : ℤ) ^ 2 := fun hdvd ↦
            hd.2 (Int.ofNat_dvd.mp (by simpa using hcop.symm.dvd_of_dvd_mul_left hdvd))
          have hgeom := norm_sum_Icc_stdExp_rat_le hq hnot_dvd ⌊N / (d : ℝ) ^ 2⌋₊
          have hrew : ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
              CircleMethod.stdExp ((a : ℝ) / q * (d : ℝ) ^ 2 * m) =
              ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
                CircleMethod.stdExp ((((a * (d : ℤ) ^ 2 : ℤ) : ℝ) / q) * m) :=
            Finset.sum_congr rfl fun m _ ↦ by congr 1; push_cast; ring
          exact hrew ▸ norm_mul_le_of_le_one hmu hgeom
    _ ≤ (M : ℝ) * ((q : ℝ) / 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
    _ ≤ ((q : ℝ) / 2) * Real.sqrt N := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg N))
          (by positivity)

/-- Quantitative asymptotic at a reduced rational $a / q$:
$S(a/q; N) = N \sum_{q \mid d^2} \mu(d) / d^2 + O(q N^{1/2})$. -/
theorem exists_norm_sqfreeExpSum_rat_sub_le :
    ∃ C > 0, ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ), IsCoprime a (q : ℤ) → ∀ N : ℝ, 2 ≤ N →
      ‖sqfreeExpSum ((a : ℝ) / q) N -
          ((N * ∑' d : ℕ, if d ≠ 0 ∧ q ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 : ℝ) : ℂ)‖ ≤
        C * (q : ℝ) * Real.sqrt N := by
  refine ⟨4, by norm_num, fun q hq a hcop N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [sqfreeExpSum_eq_sum_moebius_mul_geom ((a : ℝ) / q) (by linarith)]
  let M : ℕ := ⌊Real.sqrt N⌋₊
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun d ↦ q ∣ d ^ 2)]
  have hndvd_bd := norm_sum_Icc_stdExp_sq_not_dvd_le hq hcop (N := N)
  have hdvd_eq :
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ q ∣ d ^ 2),
        (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
          CircleMethod.stdExp ((a : ℝ) / q * (d : ℝ) ^ 2 * m) =
      ((∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ q ∣ d ^ 2),
          (μ d : ℝ) * (⌊N / (d : ℝ) ^ 2⌋₊ : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hd).2
    have hterms : ∀ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
        CircleMethod.stdExp ((a : ℝ) / q * (d : ℝ) ^ 2 * m) = 1 := fun m _ ↦ by
      have hdR : ((d : ℝ) ^ 2) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      rw [hdR, show (a : ℝ) / q * (q * (k : ℝ)) * m = ((a * (k : ℤ) * (m : ℤ) : ℤ) : ℝ) by
        field_simp [hq0.ne']; push_cast; ring, CircleMethod.stdExp_intCast]
    rw [Finset.sum_congr rfl hterms, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]
    push_cast; rfl
  have hdvd_bd :
      ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ q ∣ d ^ 2),
          (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
            CircleMethod.stdExp ((a : ℝ) / q * (d : ℝ) ^ 2 * m) -
        ((N * ∑' d : ℕ, if d ≠ 0 ∧ q ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 : ℝ) : ℂ)‖ ≤
      3 * Real.sqrt N := by
    rw [hdvd_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hbd := abs_sum_Icc_moebius_floor_div_sub_le (fun d ↦ q ∣ d ^ 2) (N := N) (c := 1)
      zero_lt_one hN1
    simpa [M, div_one, one_mul] using hbd
  rw [add_sub_right_comm]
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq_nn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  exact (norm_add_le _ _).trans (by nlinarith)

/-- Limiting normalized value $\lim_{N \to \infty} S(a/q; N) / N =
\sum_{q \mid d^2} \mu(d) / d^2$ for reduced rationals $a / q$. -/
theorem tendsto_sqfreeExpSum_rat_div {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : IsCoprime a (q : ℤ)) :
    Filter.Tendsto (fun N : ℝ ↦ sqfreeExpSum ((a : ℝ) / q) N / (N : ℂ))
      Filter.atTop
      (nhds ((∑' d : ℕ, if d ≠ 0 ∧ q ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 : ℝ) : ℂ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_sqfreeExpSum_rat_sub_le
  let limVal : ℝ := ∑' d : ℕ, if d ≠ 0 ∧ q ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 2 ((C * q / ε) ^ 2 + 1), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsqrt_gt : C * q / ε < Real.sqrt N := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C * q / ε)]
    exact Real.sqrt_lt_sqrt (by positivity)
      (lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hN))
  have hdiff : sqfreeExpSum ((a : ℝ) / q) N / (N : ℂ) - (limVal : ℂ) =
      (sqfreeExpSum ((a : ℝ) / q) N - ((N * limVal : ℝ) : ℂ)) / (N : ℂ) := by
    have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
    dsimp [limVal]; push_cast; field_simp [hNC]
  rw [Complex.dist_eq, hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hdivN : Real.sqrt N / N = (Real.sqrt N)⁻¹ := by
    have hsqN : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN0.le).symm
    conv_lhs => rhs; rw [hsqN]
    field_simp [hsqrt_pos.ne']
  calc ‖sqfreeExpSum ((a : ℝ) / q) N - ((N * limVal : ℝ) : ℂ)‖ / N
      ≤ (C * (q : ℝ) * Real.sqrt N) / N := div_le_div_of_nonneg_right (hbd q hq a ha N hN2) hN0.le
    _ = C * (q : ℝ) / Real.sqrt N := by rw [mul_div_assoc, hdivN, div_eq_mul_inv]
    _ < ε := by rw [div_lt_iff₀ hsqrt_pos]; rw [div_lt_iff₀ hε] at hsqrt_gt; linarith

/-- Vanishing of the limit series $\sum_{q \mid d^2} \mu(d) / d^2$ whenever $q$ is divisible by
the cube of a prime. -/
theorem tsum_moebius_div_sq_of_prime_cube_dvd {q p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ q) :
    (∑' d : ℕ, if d ≠ 0 ∧ q ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) = 0 := by
  have hzero : ∀ d : ℕ, (if d ≠ 0 ∧ q ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) = 0 := fun d ↦ by
    split_ifs with h
    · have hnot : ¬ Squarefree d := fun hsq ↦ by
        have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.ne_zero)
          (pow_ne_zero 2 h.1)).mpr (hp3.trans h.2) p
        rw [hp.factorization_pow, Nat.factorization_pow] at hfac
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hfac
        have hd1 := hsq.natFactorization_le_one p; omega
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot]
    · rfl
  simp_rw [hzero, tsum_zero]

/-- Exact evaluation of $\sum_{q \mid d^2} \mu(d) / d^2$ for cube-free $q = q_1 q_2^2$ with
$q_1, q_2$ squarefree and coprime. -/
theorem tsum_moebius_div_sq_of_sq_mul_squarefree {q₁ q₂ : ℕ} (hq₁ : Squarefree q₁)
    (hq₂ : Squarefree q₂) (hcop : Nat.Coprime q₁ q₂) :
    (∑' d : ℕ, if d ≠ 0 ∧ (q₁ * q₂ ^ 2) ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      (6 / Real.pi ^ 2) * (μ (q₁ * q₂) : ℝ) *
        ∏ p ∈ (q₁ * q₂).primeFactors, (1 / ((p : ℝ) ^ 2 - 1)) := by
  let r : ℕ := q₁ * q₂
  have hr_sq : Squarefree r := (Nat.squarefree_mul hcop).mpr ⟨hq₁, hq₂⟩
  have hr0 : r ≠ 0 := hr_sq.ne_zero
  have hd_iff : ∀ d : ℕ, Squarefree d → ((q₁ * q₂ ^ 2) ∣ d ^ 2 ↔ r ∣ d) := fun d hd_sq ↦ by
    refine ⟨fun hdvd ↦ hcop.mul_dvd_of_dvd_of_dvd ?_
        ((Nat.pow_dvd_pow_iff (by norm_num)).mp ((dvd_mul_left (q₂ ^ 2) q₁).trans hdvd)),
      fun hrd ↦ (show q₁ * q₂ ^ 2 ∣ r ^ 2 from ⟨q₁, by dsimp [r]; ring⟩).trans
        (pow_dvd_pow_of_dvd hrd 2)⟩
    rw [← Nat.factorization_le_iff_dvd hq₁.ne_zero hd_sq.ne_zero]; intro p
    have hp_le := hq₁.natFactorization_le_one p
    rcases Nat.eq_or_lt_of_le (Nat.zero_le (q₁.factorization p)) with h0 | hpos
    · omega
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors
        (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hpos.ne')
      have hpd : p ∣ d := hp.dvd_of_dvd_pow
        ((Nat.dvd_of_factorization_pos (by omega)).trans ((dvd_mul_right q₁ (q₂ ^ 2)).trans hdvd))
      have hd1 := hp.factorization_pos_of_dvd hd_sq.ne_zero hpd; omega
  have hrew : (∑' d : ℕ, if d ≠ 0 ∧ (q₁ * q₂ ^ 2) ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      ∑' d : ℕ, if d ≠ 0 ∧ r ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 := by
    congr 1; ext d; by_cases hsq : Squarefree d
    · simp [hd_iff d hsq]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  rw [hrew]
  have hinj : Function.Injective (fun e : ℕ ↦ r * e) := mul_right_injective₀ hr0
  have hsupp : Function.support (fun d : ℕ ↦ if d ≠ 0 ∧ r ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) ⊆
      Set.range (fun e : ℕ ↦ r * e) := fun d hd ↦ by
    rw [Function.mem_support] at hd; by_contra hnr; apply hd; split_ifs with h
    · obtain ⟨e, he⟩ := h.2; exact (hnr ⟨e, he.symm⟩).elim
    · rfl
  rw [← hinj.tsum_eq hsupp]
  have hfactor : ∀ e : ℕ, (if r * e ≠ 0 ∧ r ∣ r * e then (μ (r * e) : ℝ) / ((r * e : ℕ) : ℝ) ^ 2
      else 0) = ((μ r : ℝ) / (r : ℝ) ^ 2) *
        (if e ≠ 0 ∧ ∀ p ∈ r.primeFactors, ¬ p ∣ e then (μ e : ℝ) / (e : ℝ) ^ 2 else 0) := fun e ↦ by
    by_cases he0 : e = 0
    · simp [he0]
    have hcop_iff : Nat.Coprime r e ↔ ∀ p ∈ r.primeFactors, ¬ p ∣ e :=
      ⟨fun h p hp hpe ↦ by
          have hdiv1 : p ∣ 1 := h ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpe
          exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hdiv1,
       fun h ↦ by
         rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
         obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
         exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_left r e), hr0⟩)
           (hpdvd.trans (Nat.gcd_dvd_right r e))⟩
    by_cases hcop_re : Nat.Coprime r e
    · rw [ite_eq_left ⟨mul_ne_zero hr0 he0, dvd_mul_right r e⟩,
        ite_eq_left ⟨he0, hcop_iff.mp hcop_re⟩,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_re]
      push_cast; ring
    · have hps : ¬ ∀ p ∈ r.primeFactors, ¬ p ∣ e := fun h ↦ hcop_re (hcop_iff.mpr h)
      have hps' := hps; push Not at hps'
      obtain ⟨p, hp, hpe⟩ := hps'
      have hmu0 : μ (r * e) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦
        (Nat.prime_of_mem_primeFactors hp).not_isUnit
          (hsq p (mul_dvd_mul (Nat.dvd_of_mem_primeFactors hp) hpe))
      rw [hmu0]; conv_rhs => rw [ite_eq_right (fun h ↦ hps h.2)]
      simp
  simp_rw [hfactor, tsum_mul_left]
  rw [tsum_moebius_div_sq_filter_primes r.primeFactors
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)]
  have hr_prod : (r : ℝ) ^ 2 = ∏ p ∈ r.primeFactors, (p : ℝ) ^ 2 := by
    conv_lhs => rw [(Nat.prod_primeFactors_of_squarefree hr_sq).symm]
    push_cast; rw [Finset.prod_pow]
  rw [show (μ r : ℝ) / (r : ℝ) ^ 2 *
      ((6 / Real.pi ^ 2) * ∏ p ∈ r.primeFactors, ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))) =
      (6 / Real.pi ^ 2) * (μ r : ℝ) *
        ((∏ p ∈ r.primeFactors, ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))) /
          ∏ p ∈ r.primeFactors, (p : ℝ) ^ 2) by rw [← hr_prod]; ring]
  congr 1; rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hp0]

/-- Exact asymptotic $S(1/2; N) = -\frac{2}{\pi^2} N + O(N^{1/2})$ for $N \ge 2$. -/
theorem exists_norm_sqfreeExpSum_half_sub_le :
    ∃ C > 0, ∀ N : ℝ, 2 ≤ N →
      ‖sqfreeExpSum (1 / 2) N - ((-(2 / Real.pi ^ 2) * N : ℝ) : ℂ)‖ ≤ C * Real.sqrt N := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_sqfreeExpSum_rat_sub_le
  refine ⟨2 * C, by positivity, fun N hN ↦ ?_⟩
  have h := hbd 2 (by norm_num) 1 isCoprime_one_left N hN
  have htsum : (∑' d : ℕ, if d ≠ 0 ∧ 2 ∣ d ^ 2 then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      -(2 / Real.pi ^ 2) := by
    rw [← tsum_even_moebius_div_sq]
    congr 1; ext d
    have hdvd : 2 ∣ d ^ 2 ↔ Even d :=
      ⟨fun h2 ↦ even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2),
       fun he ↦ (even_iff_two_dvd.mp he).trans (dvd_pow_self d two_ne_zero)⟩
    simp only [hdvd]
  rw [htsum] at h
  simpa [mul_comm N (-(2 / Real.pi ^ 2)), mul_assoc] using h.trans_eq (by ring)

private lemma poly12_domination {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : (A + B + 1) * 5 < x) : A * x ^ 11 + B * x ^ 6 < (1 / 5 : ℝ) * x ^ 12 := by
  have hx1 : 1 ≤ x := by linarith
  have h6 : x ^ 6 ≤ x ^ 11 := pow_le_pow_right₀ hx1 (by norm_num)
  have hsum : A * x ^ 11 + B * x ^ 6 ≤ (A + B) * x ^ 11 := by
    nlinarith [pow_nonneg (zero_le_one.trans hx1) 6]
  have hlt : (A + B) * x ^ 11 < (x / 5) * x ^ 11 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith [show (x / 5) * x ^ 11 = (1 / 5 : ℝ) * x ^ 12 by ring]

/-- Failure of the rational-approximation bound when $(a, q) = 1$ is omitted: taking
$\alpha = 1/2$, $q = 2\lfloor \frac{1}{2}\sqrt{N}\rfloor$, and $a = q/2$, one has
$|\alpha - a/q| \le q^{-2}$ while $|S(1/2; N)| \gg N$ dominates $C (N/q + q)(\log 2N)^5$. -/
theorem not_sqfreeExpSum_bound_without_coprime :
    ∀ C : ℝ, ∃ N : ℝ, ∃ q : ℕ, ∃ a : ℤ,
      2 ≤ N ∧ q = 2 * ⌊(1 / 2 : ℝ) * Real.sqrt N⌋₊ ∧ a = (q : ℤ) / 2 ∧
        1 ≤ q ∧ Even q ∧ |(1 / 2 : ℝ) - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 ∧
          C * ((N / (q : ℝ) + q) * (logScale N) ^ 5) < ‖sqfreeExpSum (1 / 2) N‖ := by
  intro C
  obtain ⟨C₀, hC₀, hS⟩ := exists_norm_sqfreeExpSum_half_sub_le
  let A : ℝ := max C 0 * (3 * (13 : ℝ) ^ 5)
  obtain ⟨M, hM⟩ := exists_nat_gt ((A + C₀ + 1) * 5)
  let m : ℕ := M + 2
  let x : ℝ := ((2 * m : ℕ) : ℝ)
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 2 ≤ 2 * m)
  let N : ℝ := x ^ 12
  have hN2 : 2 ≤ N := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx2 12)
  have hsqrt : Real.sqrt N = x ^ 6 := by
    dsimp [N]; rw [show x ^ 12 = (x ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  let q : ℕ := 2 * ⌊(1 / 2 : ℝ) * Real.sqrt N⌋₊
  have hq_eq : q = (2 * m) ^ 6 := by
    have hfl : ⌊(1 / 2 : ℝ) * Real.sqrt N⌋₊ = 2 ^ 5 * m ^ 6 := by
      rw [hsqrt, show x = ((2 * m : ℕ) : ℝ) from rfl,
        show (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) ^ 6 = ((2 ^ 5 * m ^ 6 : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    dsimp [q]; rw [hfl]; ring
  have hq_even : Even q := ⟨⌊(1 / 2 : ℝ) * Real.sqrt N⌋₊, by ring⟩
  have hq1 : 1 ≤ q := by rw [hq_eq]; exact one_le_pow₀ (by omega)
  let a : ℤ := (q : ℤ) / 2
  have ha_eq : (a : ℝ) / q = 1 / 2 := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have ha2 : 2 * a = (q : ℤ) := by obtain ⟨k, hk⟩ := hq_even; dsimp [a]; omega
    have ha2R : 2 * (a : ℝ) = (q : ℝ) := by exact_mod_cast ha2
    field_simp [hq_pos.ne']; linarith
  have happrox : |(1 / 2 : ℝ) - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [ha_eq, sub_self, abs_zero]; positivity
  have hlog : logScale N ≤ 13 * x := by
    have hle : 2 * N ≤ x ^ 13 := by
      dsimp [N]; calc 2 * x ^ 12 ≤ x * x ^ 12 := by gcongr
        _ = x ^ 13 := by ring
    calc logScale N = Real.log (2 * N) := logScale_def N
      _ ≤ Real.log (x ^ 13) := Real.log_le_log (by positivity) hle
      _ = 13 * Real.log x := by rw [Real.log_pow]; norm_num
      _ ≤ 13 * (x - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 13 * x := by linarith
  have hNq : N / (q : ℝ) + (q : ℝ) = 2 * x ^ 6 := by
    have hqR : (q : ℝ) = x ^ 6 := by dsimp [x]; exact_mod_cast hq_eq
    dsimp [N]; rw [hqR]; have hpos : (0 : ℝ) < x ^ 6 := by positivity
    field_simp [hpos.ne']; ring
  have hrhs_bound : C * ((N / (q : ℝ) + q) * (logScale N) ^ 5) ≤ A * x ^ 11 := by
    have hlog_pos : 0 ≤ logScale N := (logScale_pos (by linarith)).le
    have h1 : C * ((N / (q : ℝ) + q) * (logScale N) ^ 5) ≤
        max C 0 * ((N / (q : ℝ) + q) * (logScale N) ^ 5) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have hpow5 : (logScale N) ^ 5 ≤ (13 : ℝ) ^ 5 * x ^ 5 :=
      (pow_le_pow_left₀ hlog_pos hlog 5).trans_eq (by ring)
    have h2 : (N / (q : ℝ) + q) * (logScale N) ^ 5 ≤ 3 * (13 : ℝ) ^ 5 * x ^ 11 := by
      rw [hNq]
      calc 2 * x ^ 6 * (logScale N) ^ 5 ≤ 2 * x ^ 6 * ((13 : ℝ) ^ 5 * x ^ 5) := by gcongr
        _ = 2 * (13 : ℝ) ^ 5 * x ^ 11 := by ring
        _ ≤ 3 * (13 : ℝ) ^ 5 * x ^ 11 := by gcongr; norm_num
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (le_max_right C 0)).trans_eq (by dsimp [A]; ring))
  have hlhs_lb : (2 / Real.pi ^ 2) * N - C₀ * Real.sqrt N ≤ ‖sqfreeExpSum (1 / 2) N‖ := by
    have htri := norm_sub_norm_le ((-(2 / Real.pi ^ 2) * N : ℝ) : ℂ) (sqfreeExpSum (1 / 2) N)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2), abs_of_nonneg (by linarith)] at htri
    linarith [hS N hN2]
  have hpi10 : (1 / 5 : ℝ) * N ≤ (2 / Real.pi ^ 2) * N := by
    have := Real.pi_lt_d2; have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (by linarith)) (by linarith)
  have hx_big : (A + C₀ + 1) * 5 < x := by
    have hmR : (M : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : M < m)
    have : (m : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
    linarith
  have hdom := poly12_domination (by dsimp [A]; positivity) hC₀.le hx_big
  rw [← hsqrt] at hdom
  exact ⟨N, q, a, hN2, rfl, rfl, hq1, hq_even, happrox,
    hrhs_bound.trans_lt (by linarith [hdom, hpi10, hlhs_lb])⟩

end RationalAndCoprime

/-! ### Sharpness of the rational-approximation terms -/

section SharpnessRemark

private lemma abel_summation_Icc {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, (a n : ℂ) * f n =
      ((∑ j ∈ Finset.Icc 1 M, a j : ℝ) : ℂ) * f M -
        ∑ k ∈ Finset.Ico 1 M, ((∑ j ∈ Finset.Icc 1 k, a j : ℝ) : ℂ) * (f (k + 1) - f k) := by
  let E : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, a j
  have ha : ∀ n ∈ Finset.Icc 1 M, a n = E n - E (n - 1) := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; dsimp [E]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]; ring
  have hsum1 : ∑ n ∈ Finset.Icc 1 M, (E n : ℂ) * f n =
      (E M : ℂ) * f M + ∑ k ∈ Finset.Ico 1 M, (E k : ℂ) * f k := by
    rw [show Finset.Icc 1 M = insert M (Finset.Ico 1 M) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have hsum2 : ∑ n ∈ Finset.Icc 1 M, (E (n - 1) : ℂ) * f n =
      ∑ k ∈ Finset.Ico 1 M, (E k : ℂ) * f (k + 1) := by
    have hbij : ∑ n ∈ Finset.Icc 1 M, (E (n - 1) : ℂ) * f n =
        ∑ k ∈ Finset.Ico 0 M, (E k : ℂ) * f (k + 1) :=
      Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1)
        (fun _ hn ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hn ↦ by simp only [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ by omega)
        fun n hn ↦ by simp only [Finset.mem_Icc] at hn; rw [show n - 1 + 1 = n by omega]
    rw [hbij, Finset.sum_eq_sum_Ico_succ_bot hM, show E 0 = 0 by simp [E], Complex.ofReal_zero,
      zero_mul, zero_add]
  have hsplit : ∑ n ∈ Finset.Icc 1 M, (a n : ℂ) * f n =
      (∑ n ∈ Finset.Icc 1 M, (E n : ℂ) * f n) - ∑ n ∈ Finset.Icc 1 M, (E (n - 1) : ℂ) * f n := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ha n hn, Complex.ofReal_sub, sub_mul]
  rw [hsplit, hsum1, hsum2, add_sub_assoc, sub_eq_add_neg ((E M : ℂ) * f M)]
  congr 1; rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_Icc_stdExp_div_even_norm_ge {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m : ℕ) : ℝ) / Real.pi ≤
      ‖∑ n ∈ Finset.Icc 1 (3 * m), CircleMethod.stdExp ((n : ℝ) / (2 * m : ℕ))‖ := by
  let q : ℕ := 2 * m
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let z : ℂ := CircleMethod.stdExp (1 / (q : ℝ))
  have hz_ne1 : z ≠ 1 := fun h ↦ by
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one (1 / (q : ℝ))
    rw [show z = CircleMethod.stdExp (1 / (q : ℝ)) from rfl] at h
    rw [h, sub_self, norm_zero] at h4
    obtain ⟨k, hk⟩ := Real.distInt_eq_zero_iff.mp
      (le_antisymm (by linarith) (Real.distInt_nonneg _))
    have hmul1 : (1 : ℤ) = k * (q : ℤ) := by
      exact_mod_cast (show (1 : ℝ) = (k : ℝ) * q by rw [← hk]; field_simp [hq0.ne'])
    have hk_abs : 1 = k.natAbs * q := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul1
    have hq_le1 : q ≤ 1 := Nat.le_of_dvd zero_lt_one ⟨k.natAbs, by linarith⟩
    omega
  have hgeom : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 K, CircleMethod.stdExp ((n : ℝ) / q) =
      z * ∑ j ∈ Finset.range K, z ^ j := fun K ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun n ↦ n - 1) (fun j ↦ j + 1)
      (fun _ hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
      (fun _ hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun _ hm ↦ by simp only [Finset.mem_Icc] at hm; omega) (fun _ _ ↦ by omega)
      fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        rw [← pow_succ', show n - 1 + 1 = n by omega]; dsimp [z]
        rw [← CircleMethod.stdExp_nat_mul]; congr 1; ring
  have hfull : ∑ n ∈ Finset.Icc 1 q, CircleMethod.stdExp ((n : ℝ) / q) = 0 := by
    rw [hgeom q, geom_sum_eq hz_ne1, show z ^ q = 1 by
      dsimp [z]; rw [← CircleMethod.stdExp_nat_mul, mul_one_div_cancel hq0.ne',
        CircleMethod.stdExp_one], sub_self, zero_div, mul_zero]
  have hsplit : ∑ n ∈ Finset.Icc 1 (3 * m), CircleMethod.stdExp ((n : ℝ) / q) =
      (∑ n ∈ Finset.Icc 1 q, CircleMethod.stdExp ((n : ℝ) / q)) +
        ∑ k ∈ Finset.Icc 1 m, CircleMethod.stdExp ((k : ℝ) / q) := by
    have hsub : Finset.Icc 1 (3 * m) = Finset.Icc 1 q ∪ Finset.Icc (q + 1) (q + m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp [q]; omega
    have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) (q + m)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hshift : ∑ k ∈ Finset.Icc (q + 1) (q + m), CircleMethod.stdExp ((k : ℝ) / q) =
        ∑ k ∈ Finset.Icc 1 m, CircleMethod.stdExp ((k : ℝ) / q) :=
      Finset.sum_nbij' (fun k ↦ k - q) (fun k ↦ k + q)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
        fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          have hk_eq : (k : ℝ) = ((k - q : ℕ) : ℝ) + (q : ℝ) := by
            exact_mod_cast (by omega : k = (k - q) + q)
          rw [show (k : ℝ) / q = ((k - q : ℕ) : ℝ) / q + ((1 : ℤ) : ℝ) by
            rw [hk_eq, add_div, div_self hq0.ne', Int.cast_one], CircleMethod.stdExp_add_intCast]
    rw [hsub, Finset.sum_union hdisj, hshift]
  have hzm : z ^ m = -1 := by
    dsimp [z]; rw [← CircleMethod.stdExp_nat_mul m (1 / (q : ℝ)),
      show (m : ℝ) * (1 / (q : ℝ)) = 1 / 2 by dsimp [q]; push_cast; field_simp,
      CircleMethod.stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [hsplit, hfull, zero_add, hgeom m, geom_sum_eq hz_ne1, norm_mul, CircleMethod.norm_stdExp,
    one_mul, norm_div, hzm, show ‖(-1 : ℂ) - 1‖ = 2 by norm_num]
  have hden_le : ‖z - 1‖ ≤ 2 * Real.pi / (q : ℝ) := by
    have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (1 / (q : ℝ)) 0
    simp only [CircleMethod.stdExp_zero, sub_zero, abs_of_pos (one_div_pos.mpr hq0)] at hlip
    simpa [z, div_eq_mul_inv] using hlip
  calc (q : ℝ) / Real.pi = 2 / (2 * Real.pi / (q : ℝ)) := by field_simp [Real.pi_ne_zero, hq0.ne']
    _ ≤ 2 / ‖z - 1‖ :=
        div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1)) hden_le

/-- Sharpness of the $q$ term: for all sufficiently large even $q$,
$|S(1/q; 3q/2)| \gg q$. -/
theorem exists_sqfreeExpSum_inv_even_lower :
    ∃ c > 0, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Even q →
      c * (q : ℝ) ≤ ‖sqfreeExpSum (1 / (q : ℝ)) (3 * (q : ℝ) / 2)‖ := by
  obtain ⟨C, hC, hcount⟩ := exists_sqfreeCount_sub_le_sqrt
  let C₁ : ℝ := C * (Real.sqrt 2 + 3 * Real.pi * Real.sqrt (3 / 2))
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((C₁ * Real.pi ^ 3 / 3) ^ 2 + 2)
  refine ⟨3 / Real.pi ^ 3, by positivity, k₀ + 2, fun q hq hq_even ↦ ?_⟩
  obtain ⟨m, hm⟩ := hq_even
  have hm1 : 1 ≤ m := by omega
  have hq_eq : q = 2 * m := by omega
  have hN_eq : 3 * (q : ℝ) / 2 = ((3 * m : ℕ) : ℝ) := by rw [hq_eq]; push_cast; ring
  let M : ℕ := 3 * m
  have hM1 : 1 ≤ M := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hS_rewrite : sqfreeExpSum (1 / (q : ℝ)) (3 * (q : ℝ) / 2) -
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, CircleMethod.stdExp ((n : ℝ) / q) =
      ∑ n ∈ Finset.Icc 1 M,
        ((((μ n : ℝ) ^ 2 - 6 / Real.pi ^ 2 : ℝ) : ℂ)) * CircleMethod.stdExp ((n : ℝ) / q) := by
    rw [sqfreeExpSum_def, show ⌊3 * (q : ℝ) / 2⌋₊ = M from hN_eq ▸ Nat.floor_natCast M,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (1 / (q : ℝ)) * (n : ℝ) = (n : ℝ) / q by ring]; push_cast; ring
  have hE_bd : ∀ k ∈ Finset.Icc 1 M,
      |(∑ j ∈ Finset.Icc 1 k, ((μ j : ℝ) ^ 2 - 6 / Real.pi ^ 2))| ≤ C * Real.sqrt k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hsum_eq : ∑ j ∈ Finset.Icc 1 k, ((μ j : ℝ) ^ 2 - 6 / Real.pi ^ 2) =
        (∑ j ∈ Finset.Icc 1 k, (μ j : ℝ) ^ 2) - (6 / Real.pi ^ 2) * k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    rw [hsum_eq]; simpa [Nat.floor_natCast] using hcount k (by exact_mod_cast hk.1)
  have hM_eq_N : (M : ℝ) = 3 * (q : ℝ) / 2 := hN_eq.symm
  have herr_bd : ‖sqfreeExpSum (1 / (q : ℝ)) (3 * (q : ℝ) / 2) -
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, CircleMethod.stdExp ((n : ℝ) / q)‖ ≤
      C₁ * Real.sqrt q := by
    rw [hS_rewrite, abel_summation_Icc hM1 _ _]
    have ht1 : ‖((∑ j ∈ Finset.Icc 1 M, ((μ j : ℝ) ^ 2 - 6 / Real.pi ^ 2) : ℝ) : ℂ) *
        CircleMethod.stdExp ((M : ℝ) / q)‖ ≤ C * Real.sqrt 2 * Real.sqrt q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one]
      calc |_| ≤ C * Real.sqrt M := hE_bd M (Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩)
        _ ≤ C * Real.sqrt (2 * q) := by gcongr; rw [hM_eq_N]; linarith
        _ = C * Real.sqrt 2 * Real.sqrt q := by rw [Real.sqrt_mul zero_le_two]; ring
    have ht2 : ‖∑ k ∈ Finset.Ico 1 M,
        ((∑ j ∈ Finset.Icc 1 k, ((μ j : ℝ) ^ 2 - 6 / Real.pi ^ 2) : ℝ) : ℂ) *
          (CircleMethod.stdExp (((k + 1 : ℕ) : ℝ) / q) -
            CircleMethod.stdExp ((k : ℝ) / q))‖ ≤
        C * (3 * Real.pi * Real.sqrt (3 / 2)) * Real.sqrt q := by
      calc ‖_‖ ≤ ∑ k ∈ Finset.Ico 1 M, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Ico 1 M, (C * Real.sqrt (3 * (q : ℝ) / 2)) * (2 * Real.pi / q) :=
            Finset.sum_le_sum fun k hk ↦ by
              rw [Finset.mem_Ico] at hk; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hE' := (hE_bd k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)).trans
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
                  ((Nat.cast_le.mpr hk.2.le).trans_eq hM_eq_N)) hC.le)
              have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (((k + 1 : ℕ) : ℝ) / q)
                ((k : ℝ) / q)
              rw [show |(((k + 1 : ℕ) : ℝ) / q) - (k : ℝ) / q| = 1 / (q : ℝ) by
                push_cast; rw [show ((k : ℝ) + 1) / q - (k : ℝ) / q = 1 / (q : ℝ) by ring,
                  abs_of_pos (one_div_pos.mpr hq0)], mul_one_div] at hlip
              exact mul_le_mul hE' hlip (norm_nonneg _) (by positivity)
        _ = ((M - 1 : ℕ) : ℝ) * ((C * Real.sqrt (3 * (q : ℝ) / 2)) * (2 * Real.pi / q)) := by simp
        _ ≤ (3 * (q : ℝ) / 2) * ((C * Real.sqrt (3 * (q : ℝ) / 2)) * (2 * Real.pi / q)) := by
            gcongr; exact (Nat.cast_le.mpr (Nat.sub_le M 1)).trans_eq hM_eq_N
        _ = C * (3 * Real.pi * Real.sqrt (3 / 2)) * Real.sqrt q := by
            rw [show 3 * (q : ℝ) / 2 = (3 / 2) * q by ring, Real.sqrt_mul (by norm_num)]
            field_simp [hq0.ne']
    exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [C₁]; ring))
  have hmain_lb : (6 / Real.pi ^ 3) * (q : ℝ) ≤
      ‖((6 / Real.pi ^ 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, CircleMethod.stdExp ((n : ℝ) / q)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 6 / Real.pi ^ 2)]
    have hsum_lb := sum_Icc_stdExp_div_even_norm_ge hm1
    calc (6 / Real.pi ^ 3) * (q : ℝ) = (6 / Real.pi ^ 2) * ((q : ℝ) / Real.pi) := by ring
      _ ≤ (6 / Real.pi ^ 2) * ‖∑ n ∈ Finset.Icc 1 M, CircleMethod.stdExp ((n : ℝ) / q)‖ := by
          gcongr; simpa [hq_eq, M] using hsum_lb
  have hsqrt_le : C₁ * Real.sqrt q ≤ (3 / Real.pi ^ 3) * (q : ℝ) := by
    have hk₀_lt : (C₁ * Real.pi ^ 3 / 3) ^ 2 < (q : ℝ) := by
      have hk_le : (k₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : k₀ ≤ q)
      linarith
    have hsq : C₁ * Real.pi ^ 3 / 3 < Real.sqrt q := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C₁ * Real.pi ^ 3 / 3)]
      exact Real.sqrt_lt_sqrt (by positivity) hk₀_lt
    have hC1_le : C₁ ≤ (3 / Real.pi ^ 3) * Real.sqrt q := by
      calc C₁ = (C₁ * Real.pi ^ 3 / 3) * (3 / Real.pi ^ 3) := by field_simp [Real.pi_ne_zero]
        _ ≤ Real.sqrt q * (3 / Real.pi ^ 3) := by gcongr
        _ = (3 / Real.pi ^ 3) * Real.sqrt q := mul_comm _ _
    calc C₁ * Real.sqrt q ≤ ((3 / Real.pi ^ 3) * Real.sqrt q) * Real.sqrt q :=
          mul_le_mul_of_nonneg_right hC1_le (Real.sqrt_nonneg q)
      _ = (3 / Real.pi ^ 3) * (q : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hq0.le]
  have htri := norm_sub_norm_le
    (((6 / Real.pi ^ 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, CircleMethod.stdExp ((n : ℝ) / q))
    (sqfreeExpSum (1 / (q : ℝ)) (3 * (q : ℝ) / 2))
  rw [norm_sub_rev] at htri
  calc (3 / Real.pi ^ 3) * (q : ℝ) = (6 / Real.pi ^ 3) * (q : ℝ) - (3 / Real.pi ^ 3) * (q : ℝ) := by
        ring
    _ ≤ ‖((6 / Real.pi ^ 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, CircleMethod.stdExp ((n : ℝ) / q)‖ -
          ‖sqfreeExpSum (1 / (q : ℝ)) (3 * (q : ℝ) / 2) -
            ((6 / Real.pi ^ 2 : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M,
              CircleMethod.stdExp ((n : ℝ) / q)‖ :=
        sub_le_sub hmain_lb (herr_bd.trans hsqrt_le)
    _ ≤ ‖sqfreeExpSum (1 / (q : ℝ)) (3 * (q : ℝ) / 2)‖ := by linarith [htri]

private lemma tsum_coprime_prime_moebius_div_sq {p : ℕ} (hp : p.Prime) :
    (∑' m : ℕ, if m ≠ 0 ∧ ¬ p ∣ m then (μ m : ℝ) / (m : ℝ) ^ 2 else 0) =
      (6 / Real.pi ^ 2) * ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
  simpa using tsum_moebius_div_sq_filter_primes {p} fun q hq ↦ by
    simp only [Finset.mem_singleton] at hq; exact hq ▸ hp

/-- Asymptotic at $\alpha = 1 / p^2$ for any prime $p$ (in particular odd primes) and
$N \ge 1$. -/
theorem norm_sqfreeExpSum_inv_prime_sq_sub_le {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 ≤ N) :
    ‖sqfreeExpSum (1 / (p : ℝ) ^ 2) N -
        ((-(6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * N : ℝ) : ℂ)‖ ≤
      ((p : ℝ) ^ 2 / 2 + 3 / (p : ℝ)) * Real.sqrt N := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp0
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [sqfreeExpSum_eq_sum_moebius_mul_geom (1 / (p : ℝ) ^ 2) hN0]
  let M : ℕ := ⌊Real.sqrt N⌋₊
  have hM_le : (M : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun d ↦ p ∣ d)]
  have hndvd_bd : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ p ∣ d),
      (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
        CircleMethod.stdExp (1 / (p : ℝ) ^ 2 * (d : ℝ) ^ 2 * m)‖ ≤
      ((p : ℝ) ^ 2 / 2) * Real.sqrt N := by
    have hfilt : (Finset.Icc 1 M).filter (fun d ↦ ¬ p ∣ d) =
        (Finset.Icc 1 M).filter (fun d ↦ ¬ p ^ 2 ∣ d ^ 2) :=
      Finset.filter_congr fun d _ ↦ by rw [Nat.pow_dvd_pow_iff two_ne_zero]
    rw [hfilt]
    simpa using norm_sum_Icc_stdExp_sq_not_dvd_le (Nat.one_le_pow 2 p hp.pos) isCoprime_one_left
  let M' : ℕ := ⌊Real.sqrt N / p⌋₊
  have hdvd_eq :
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ p ∣ d),
        (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
          CircleMethod.stdExp (1 / (p : ℝ) ^ 2 * (d : ℝ) ^ 2 * m) =
      -((∑ k ∈ (Finset.Icc 1 M').filter (fun k ↦ ¬ p ∣ k),
          (μ k : ℝ) * (⌊N / ((p : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) : ℝ) : ℂ) := by
    conv_rhs => rw [Finset.sum_filter, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun d ↦ d / p) (fun k ↦ p * k)
      (fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        obtain ⟨⟨_, hdM⟩, k, hk⟩ := hd
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk; omega
        rw [hk, Nat.mul_div_cancel_left _ hp.pos]
        refine ⟨hk1, Nat.le_floor ((le_div_iff₀ hp0).mpr ?_)⟩
        have : ((p * k : ℕ) : ℝ) ≤ Real.sqrt N := hk ▸ (Nat.cast_le.mpr hdM).trans hM_le
        simpa [mul_comm] using this)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
        have hkR := (Nat.cast_le.mpr hk.2).trans
          (Nat.floor_le (div_nonneg (Real.sqrt_nonneg N) hp0.le))
        rw [le_div_iff₀ hp0] at hkR
        exact ⟨⟨Nat.mul_pos hp.pos hk.1, Nat.le_floor (by push_cast; linarith)⟩, dvd_mul_right p k⟩)
      (fun d hd ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2)
      (fun k _ ↦ Nat.mul_div_cancel_left k hp.pos)
      fun d hd ↦ by
        simp only [Finset.mem_filter] at hd; obtain ⟨k, hk⟩ := hd.2
        rw [hk, Nat.mul_div_cancel_left k hp.pos]
        have hterms : ∀ m ∈ Finset.Icc 1 ⌊N / ((p * k : ℕ) : ℝ) ^ 2⌋₊,
            CircleMethod.stdExp (1 / (p : ℝ) ^ 2 * ((p * k : ℕ) : ℝ) ^ 2 * m) = 1 := fun m _ ↦ by
          rw [show 1 / (p : ℝ) ^ 2 * ((p * k : ℕ) : ℝ) ^ 2 * m = ((k ^ 2 * m : ℕ) : ℝ) by
            push_cast; field_simp [hp0.ne'], CircleMethod.stdExp_natCast]
        rw [Finset.sum_congr rfl hterms, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_one, show ((p * k : ℕ) : ℝ) ^ 2 = (p : ℝ) ^ 2 * (k : ℝ) ^ 2 by push_cast; ring]
        by_cases hpk : p ∣ k
        · have hnot : ¬ Squarefree (p * k) := fun hsq ↦
            hp.not_isUnit (hsq p (mul_dvd_mul_left p hpk))
          simp [hpk, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot]
        · have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
          rw [ite_eq_left hpk, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp]
          push_cast; ring
  have hdvd_bd :
      ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ p ∣ d),
          (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
            CircleMethod.stdExp (1 / (p : ℝ) ^ 2 * (d : ℝ) ^ 2 * m) -
        ((-(6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * N : ℝ) : ℂ)‖ ≤
      (3 / (p : ℝ)) * Real.sqrt N := by
    let S_sum := ∑ k ∈ (Finset.Icc 1 M').filter (fun k ↦ ¬ p ∣ k),
      (μ k : ℝ) * (⌊N / ((p : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ)
    rw [hdvd_eq, show -(S_sum : ℂ) - ((-(6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * N : ℝ) : ℂ) =
        ((6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1)) * N - S_sum : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    let S_all : ℝ := ∑' m : ℕ, if m ≠ 0 ∧ ¬ p ∣ m then (μ m : ℝ) / (m : ℝ) ^ 2 else 0
    have hmain_eq : (6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * N = (N / (p : ℝ) ^ 2) * S_all := by
      dsimp [S_all]; rw [tsum_coprime_prime_moebius_div_sq hp]
      have hfac : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [Real.pi_ne_zero, hp0.ne', hfac]
    by_cases hN_small : (p : ℝ) ^ 2 ≤ N
    · have hbd := abs_sum_Icc_moebius_floor_div_sub_le (fun k ↦ ¬ p ∣ k) (N := N) (c := (p : ℝ) ^ 2)
        hp2_pos hN_small
      rw [show ⌊Real.sqrt (N / (p : ℝ) ^ 2)⌋₊ = M' by rw [Real.sqrt_div hN0, Real.sqrt_sq hp0.le],
        ← hmain_eq, abs_sub_comm] at hbd
      calc |_| ≤ 3 * Real.sqrt (N / (p : ℝ) ^ 2) := hbd
        _ = (3 / (p : ℝ)) * Real.sqrt N := by
            rw [Real.sqrt_div hN0, Real.sqrt_sq hp0.le]; ring
    · push Not at hN_small
      have hsq_lt : Real.sqrt N / p < 1 := (div_lt_one hp0).mpr ((Real.sqrt_lt' hp0).mpr hN_small)
      have hM'0 : M' = 0 := Nat.floor_eq_zero.mpr hsq_lt
      have hS0 : S_sum = 0 := by simp [S_sum, hM'0]
      rw [hS0, sub_zero, hmain_eq, abs_mul, abs_of_nonneg (div_nonneg hN0 hp2_pos.le)]
      have hsq_le : N / (p : ℝ) ^ 2 ≤ Real.sqrt N / p := by
        rw [show N / (p : ℝ) ^ 2 = (Real.sqrt N / p) * (Real.sqrt N / p) by
          rw [div_mul_div_comm, Real.mul_self_sqrt hN0, sq]]
        exact mul_le_of_le_one_right (div_nonneg (Real.sqrt_nonneg N) hp0.le) hsq_lt.le
      calc (N / (p : ℝ) ^ 2) * |S_all| ≤ (N / (p : ℝ) ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (abs_tsum_moebius_div_sq_pred_le _)
              (div_nonneg hN0 hp2_pos.le)
        _ ≤ (Real.sqrt N / p) * 2 := mul_le_mul_of_nonneg_right hsq_le zero_le_two
        _ = (2 / (p : ℝ)) * Real.sqrt N := by ring
        _ ≤ (3 / (p : ℝ)) * Real.sqrt N := by gcongr; norm_num
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

/-- Sharpness of the $N / q$ term at $q = p^2$ for every odd prime $p$ and $N = p^{10}$. -/
theorem exists_sqfreeExpSum_inv_prime_sq_lower :
    ∃ c > 0, ∀ p : ℕ, p.Prime → Odd p →
      c * (((p : ℝ) ^ 10) / ((p : ℝ) ^ 2)) ≤
        ‖sqfreeExpSum (1 / ((p : ℝ) ^ 2)) ((p : ℝ) ^ 10)‖ := by
  refine ⟨1 / 3, by norm_num, fun p hp hp_odd ↦ ?_⟩
  have hp3 : 3 ≤ p := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | _
    · exfalso; subst h2; exact absurd hp_odd (by decide)
    · have := hp.two_le; omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  have hsqrt : Real.sqrt ((p : ℝ) ^ 10) = (p : ℝ) ^ 5 := by
    rw [show (p : ℝ) ^ 10 = ((p : ℝ) ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hN1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ (n := 10) (by linarith)
  have hasymp := norm_sqfreeExpSum_inv_prime_sq_sub_le hp hN1
  rw [hsqrt] at hasymp
  have herr_le : ((p : ℝ) ^ 2 / 2 + 3 / (p : ℝ)) * (p : ℝ) ^ 5 ≤ (11 / 54 : ℝ) * (p : ℝ) ^ 8 := by
    have h3p : 3 / (p : ℝ) ≤ (p : ℝ) ^ 2 / 9 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; nlinarith
    have hp9 : (p : ℝ) ^ 7 ≤ (p : ℝ) ^ 8 / 3 := by
      have : (p : ℝ) ^ 7 * 3 ≤ (p : ℝ) ^ 7 * p := mul_le_mul_of_nonneg_left hpR (by positivity)
      linarith [show (p : ℝ) ^ 7 * p = (p : ℝ) ^ 8 by ring]
    calc ((p : ℝ) ^ 2 / 2 + 3 / (p : ℝ)) * (p : ℝ) ^ 5
        ≤ ((p : ℝ) ^ 2 / 2 + (p : ℝ) ^ 2 / 9) * (p : ℝ) ^ 5 := by gcongr
      _ = (11 / 18 : ℝ) * (p : ℝ) ^ 7 := by ring
      _ ≤ (11 / 18 : ℝ) * ((p : ℝ) ^ 8 / 3) := by gcongr
      _ = (11 / 54 : ℝ) * (p : ℝ) ^ 8 := by ring
  have hmain_ge : (3 / 5 : ℝ) * (p : ℝ) ^ 8 ≤
      ‖((-(6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * (p : ℝ) ^ 10 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (div_pos (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos) (by nlinarith))),
      abs_of_nonneg (by positivity)]
    have hpi10 : Real.pi ^ 2 < 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
    have hp_le : (p : ℝ) ^ 2 - 1 ≤ (p : ℝ) ^ 2 := by linarith
    have hdenom : Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) ≤ 10 * (p : ℝ) ^ 2 := by
      nlinarith [Real.pi_pos]
    calc (3 / 5 : ℝ) * (p : ℝ) ^ 8 = (6 / (10 * (p : ℝ) ^ 2)) * (p : ℝ) ^ 10 := by
          field_simp [hp0.ne']; ring
      _ ≤ (6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * (p : ℝ) ^ 10 := by
          gcongr; exact mul_pos (sq_pos_of_pos Real.pi_pos) (by nlinarith)
  have htri := norm_sub_norm_le
    (((-(6 / (Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1))) * (p : ℝ) ^ 10 : ℝ) : ℂ))
    (sqfreeExpSum (1 / ((p : ℝ) ^ 2)) ((p : ℝ) ^ 10))
  rw [norm_sub_rev] at htri
  have hp8_nn : 0 ≤ (p : ℝ) ^ 8 := by positivity
  rw [show (p : ℝ) ^ 10 / (p : ℝ) ^ 2 = (p : ℝ) ^ 8 by field_simp [hp0.ne']]
  linarith

end SharpnessRemark

end Papers.arxiv_2609_03961
