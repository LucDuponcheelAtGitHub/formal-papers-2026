module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.ProbabilityLimits

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample to Monotonicity and Convergence of Expected Mismatched Density

Constructs an explicit binary channel-metric pair `(altChannel, altMetric)` under standard Lean
axioms with strictly positive metric bounded by `1` and uniform integrability (`IsNormMismatchUI`)
for every input distribution sequence, whose maximized normalized expected mismatched information
density equals `0` at odd blocklengths and at least `log 2 / 2` at positive even blocklengths,
refuting the monotonicity and convergence claim in Corollary 1 (`TIT_vsub.tex`, line 555).

## Main declarations

- `Papers.arxiv_2604_17964.corExp_sup_seq_not_monotone_and_not_convergent`.

## Source correspondence

In `TIT_vsub.tex`:
- Corollary 1 (proof claim at line 555):
  `corExp_sup_seq_not_monotone_and_not_convergent`.

## Formalization Notes

- The proof of Corollary 1 (`TIT_vsub.tex`, line 555) asserts that
  `sup_{P_{X^n}} (1/n) E[i_{q^n}(X^n, Y^n)]` is non-decreasing in `n` and hence converges.
  `corExp_sup_seq_not_monotone_and_not_convergent` exhibits a general channel-metric sequence
  satisfying all standing hypotheses (including uniform integrability) on which the supremum
  alternates between `0` (odd `n`) and `≥ log 2 / 2` (even `n ≥ 2`), so it is neither monotone
  nor convergent.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

section Helpers

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_eq_ennreal_log : (Real.log 2 : EReal) = ENNReal.log (2 : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_ofNat, ENNReal.log_ofReal_of_pos (by norm_num)]

private lemma log_four_eq_ennreal_log : (Real.log 4 : EReal) = ENNReal.log (4 : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_ofNat, ENNReal.log_ofReal_of_pos (by norm_num)]

end Helpers

/-! ### Alternating channel-metric counterexample for Corollary 1 -/

section CorExpMonotonicity

private noncomputable def altChannel : ChannelSeq Bool Bool
  | n => if Even n then fun x ↦ PMF.pure x
         else fun _ ↦ PMF.pure (fun _ ↦ false)

private noncomputable def altMetric : MetricSeq Bool Bool
  | n => if Even n then fun x y ↦ if x = y then 1 else (4 : ℝ≥0)⁻¹ ^ n
         else fun _ _ ↦ 1

private lemma altMetric_pos (n : ℕ) (x y : Fin n → Bool) : 0 < altMetric n x y := by
  by_cases hn : Even n
  · by_cases hxy : x = y
    · simp [altMetric, hn, hxy]
    · simp [altMetric, hn, hxy]
  · simp [altMetric, hn]

private lemma altMetric_le_one (n : ℕ) (x y : Fin n → Bool) : altMetric n x y ≤ 1 := by
  by_cases hn : Even n
  · by_cases hxy : x = y
    · simp [altMetric, hn, hxy]
    · simp only [altMetric, hn, hxy, ↓reduceIte]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by norm_num))
  · simp [altMetric, hn]

private lemma altMetric_ge_four_inv_pow (n : ℕ) (x y : Fin n → Bool) :
    (4 : ℝ≥0)⁻¹ ^ n ≤ altMetric n x y := by
  have hle : (4 : ℝ≥0)⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by norm_num))
  by_cases hn : Even n
  · by_cases hxy : x = y
    · simpa [altMetric, hn, hxy] using hle
    · simp [altMetric, hn, hxy]
  · simpa [altMetric, hn] using hle

private lemma altMetric_ge_four_inv_pow_ennreal (n : ℕ) (x y : Fin n → Bool) :
    (4 : ℝ≥0∞)⁻¹ ^ n ≤ (altMetric n x y : ℝ≥0∞) := by
  simpa [ENNReal.inv_pow] using ENNReal.coe_le_coe.mpr (altMetric_ge_four_inv_pow n x y)

private lemma altMetric_mismatchedDenom_ge (n : ℕ) (P : PMF (Fin n → Bool))
    (y : Fin n → Bool) :
    ((4 : ℝ≥0∞)⁻¹ ^ n) ≤ mismatchedDenom P (altMetric n) y := by
  rw [mismatchedDenom_def]
  have hle : ∀ x, P x * ((4 : ℝ≥0∞)⁻¹ ^ n) ≤ P x * (altMetric n x y : ℝ≥0∞) := fun x ↦
    mul_le_mul_of_nonneg_left (altMetric_ge_four_inv_pow_ennreal n x y) zero_le
  calc ((4 : ℝ≥0∞)⁻¹ ^ n) = (∑' x, P x) * ((4 : ℝ≥0∞)⁻¹ ^ n) := by rw [P.tsum_coe, one_mul]
    _ = ∑' x, P x * ((4 : ℝ≥0∞)⁻¹ ^ n) := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' x, P x * (altMetric n x y : ℝ≥0∞) := tsum_le_tsum hle

private lemma altMetric_mismatchedDenom_le_one (n : ℕ) (P : PMF (Fin n → Bool))
    (y : Fin n → Bool) : mismatchedDenom P (altMetric n) y ≤ 1 := by
  rw [mismatchedDenom_def]
  calc ∑' x, P x * (altMetric n x y : ℝ≥0∞)
      ≤ ∑' x, P x * 1 := tsum_le_tsum fun x ↦
        mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr (altMetric_le_one n x y)) zero_le
    _ = 1 := by simp only [mul_one]; exact P.tsum_coe

private lemma altMetric_density_abs_le (n : ℕ) (hn : 1 ≤ n) (P : PMF (Fin n → Bool))
    (x y : Fin n → Bool) :
    |(n : ℝ)⁻¹ * (mismatchedInfoDensity P (altMetric n) x y).toReal| ≤ Real.log 4 := by
  have hden_ge : (4 : ℝ≥0∞)⁻¹ ^ n ≤ mismatchedDenom P (altMetric n) y :=
    altMetric_mismatchedDenom_ge n P y
  have hden_le : mismatchedDenom P (altMetric n) y ≤ 1 :=
    altMetric_mismatchedDenom_le_one n P y
  have hq_ge : (4 : ℝ≥0∞)⁻¹ ^ n ≤ (altMetric n x y : ℝ≥0∞) :=
    altMetric_ge_four_inv_pow_ennreal n x y
  have hq_le : (altMetric n x y : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr (altMetric_le_one n x y)
  have hlow : (4 : ℝ≥0∞)⁻¹ ^ n ≤
      (altMetric n x y : ℝ≥0∞) / mismatchedDenom P (altMetric n) y := by
    calc (4 : ℝ≥0∞)⁻¹ ^ n = (4 : ℝ≥0∞)⁻¹ ^ n / 1 := (div_one _).symm
      _ ≤ (altMetric n x y : ℝ≥0∞) / mismatchedDenom P (altMetric n) y :=
        ENNReal.div_le_div hq_ge hden_le
  have hhigh : (altMetric n x y : ℝ≥0∞) / mismatchedDenom P (altMetric n) y ≤
      (4 : ℝ≥0∞) ^ n := by
    calc (altMetric n x y : ℝ≥0∞) / mismatchedDenom P (altMetric n) y
        ≤ 1 / ((4 : ℝ≥0∞)⁻¹ ^ n) := ENNReal.div_le_div hq_le hden_ge
      _ = (4 : ℝ≥0∞) ^ n := by simp [ENNReal.inv_pow]
  have hlog_ge : -(n : ℝ) * Real.log 4 ≤
      (mismatchedInfoDensity P (altMetric n) x y).toReal := by
    have hlog := ENNReal.log_le_log hlow
    rw [ENNReal.log_pow, ENNReal.log_inv, ← log_four_eq_ennreal_log] at hlog
    have hfin_bot : ((-(n : ℝ) * Real.log 4 : ℝ) : EReal) ≤
        mismatchedInfoDensity P (altMetric n) x y := by
      rw [mismatchedInfoDensity_def]
      simpa [← EReal.coe_natCast, EReal.coe_mul, EReal.coe_neg, neg_mul] using hlog
    have hne_top : mismatchedInfoDensity P (altMetric n) x y ≠ ⊤ := by
      rw [mismatchedInfoDensity_def]
      refine ne_of_lt ((ENNReal.log_le_log hhigh).trans_lt ?_)
      rw [ENNReal.log_pow, ← log_four_eq_ennreal_log, ← EReal.coe_natCast, ← EReal.coe_mul]
      exact EReal.coe_lt_top _
    have hne_bot : mismatchedInfoDensity P (altMetric n) x y ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hfin_bot)
    exact EReal.coe_le_coe_iff.mp
      (by simpa [EReal.coe_toReal hne_top hne_bot] using hfin_bot)
  have hlog_le : (mismatchedInfoDensity P (altMetric n) x y).toReal ≤
      (n : ℝ) * Real.log 4 := by
    have hlog := ENNReal.log_le_log hhigh
    rw [ENNReal.log_pow, ← log_four_eq_ennreal_log] at hlog
    have hfin_top : mismatchedInfoDensity P (altMetric n) x y ≤
        (((n : ℝ) * Real.log 4 : ℝ) : EReal) := by
      rw [mismatchedInfoDensity_def]
      simpa [← EReal.coe_natCast, EReal.coe_mul] using hlog
    have hne_top : mismatchedInfoDensity P (altMetric n) x y ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hfin_top (EReal.coe_lt_top _))
    have hne_bot : mismatchedInfoDensity P (altMetric n) x y ≠ ⊥ := by
      rw [mismatchedInfoDensity_def, ne_eq, ENNReal.log_eq_bot_iff, ENNReal.div_eq_zero_iff]
      refine not_or.mpr ⟨(by exact_mod_cast (altMetric_pos n x y).ne'), ?_⟩
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hden_le
    exact EReal.coe_le_coe_iff.mp
      (by simpa [EReal.coe_toReal hne_top hne_bot] using hfin_top)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_le_iff₀ hn_pos, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma alt_isNormMismatchUI (P : InputDistSeq Bool) :
    IsNormMismatchUI altChannel altMetric P := by
  rw [isNormMismatchUI_def]
  refine ⟨fun n _ x y _ ↦ ⟨(altMetric_pos n x y).ne', ?_⟩, ?_⟩
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (altMetric_mismatchedDenom_le_one n (P n) y)
  · rw [isPMFSeqUniformIntegrable_def]
    intro ε hε
    refine ⟨max (Real.log 4 + 1) 1, by positivity, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [normMismatchDensityReal_def, hε.le]
    · have h0 : ∀ z : (Fin n → Bool) × (Fin n → Bool),
          ¬ max (Real.log 4 + 1) 1 ≤ |normMismatchDensityReal altMetric P n z| := fun z ↦ by
        rw [normMismatchDensityReal_def]
        exact not_le_of_gt ((altMetric_density_abs_le n hn (P n) z.1 z.2).trans_lt
          (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)))
      simp [h0, hε.le]

private lemma alt_odd_eval (m : ℕ) (P : PMF (Fin (2 * m + 1) → Bool)) :
    ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑' z,
      (channelJointPMF P (altChannel (2 * m + 1)) z).toReal *
        (mismatchedInfoDensity P (altMetric (2 * m + 1)) z.1 z.2).toReal = 0 := by
  have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  have hq : ∀ x y, altMetric (2 * m + 1) x y = 1 := fun x y ↦ by simp [altMetric, hodd]
  have hden : ∀ y, mismatchedDenom P (altMetric (2 * m + 1)) y = 1 := fun y ↦ by
    simp only [mismatchedDenom_def, hq, ENNReal.coe_one, mul_one]
    exact P.tsum_coe
  have hd : ∀ x y, mismatchedInfoDensity P (altMetric (2 * m + 1)) x y = 0 := fun x y ↦ by
    simp [mismatchedInfoDensity_def, hq, hden]
  simp [hd]

private lemma alt_even_unif_lower {m : ℕ} (hm : 1 ≤ m) :
    Real.log 2 / 2 ≤ ((2 * m : ℕ) : ℝ)⁻¹ *
      ∑' z, (channelJointPMF (PMF.uniformFintype (Fin (2 * m) → Bool))
          (altChannel (2 * m)) z).toReal *
        (mismatchedInfoDensity (PMF.uniformFintype (Fin (2 * m) → Bool))
          (altMetric (2 * m)) z.1 z.2).toReal := by
  set n := 2 * m
  have hn2 : 2 ≤ n := by omega
  have hev : Even n := even_two_mul m
  set P := PMF.uniformFintype (Fin n → Bool)
  have hW : altChannel n = fun x ↦ PMF.pure x := by simp [altChannel, hev]
  have hden : ∀ x : Fin n → Bool,
      mismatchedDenom P (altMetric n) x ≤ 2 * (2 ^ n : ℝ≥0∞)⁻¹ := fun x ↦ by
    rw [mismatchedDenom_def, tsum_fintype]
    have hterm : ∀ x' : Fin n → Bool,
        P x' * (altMetric n x' x : ℝ≥0∞) ≤
          (2 ^ n : ℝ≥0∞)⁻¹ * (if x' = x then (1 : ℝ≥0∞) else (4 : ℝ≥0∞)⁻¹ ^ n) :=
      fun x' ↦ by
        rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        by_cases hx' : x' = x <;> simp [altMetric, hev, hx', ENNReal.inv_pow]
    calc ∑ x' : Fin n → Bool, P x' * (altMetric n x' x : ℝ≥0∞)
        ≤ ∑ x' : Fin n → Bool,
            (2 ^ n : ℝ≥0∞)⁻¹ * (if x' = x then (1 : ℝ≥0∞) else (4 : ℝ≥0∞)⁻¹ ^ n) :=
          Finset.sum_le_sum fun x' _ ↦ hterm x'
      _ = (2 ^ n : ℝ≥0∞)⁻¹ *
            ∑ x' : Fin n → Bool, (if x' = x then (1 : ℝ≥0∞) else (4 : ℝ≥0∞)⁻¹ ^ n) := by
          rw [Finset.mul_sum]
      _ ≤ (2 ^ n : ℝ≥0∞)⁻¹ * (1 + ∑ _x' : Fin n → Bool, (4 : ℝ≥0∞)⁻¹ ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc ∑ x' : Fin n → Bool, (if x' = x then (1 : ℝ≥0∞) else (4 : ℝ≥0∞)⁻¹ ^ n)
              ≤ ∑ x' : Fin n → Bool,
                  ((if x' = x then (1 : ℝ≥0∞) else 0) + (4 : ℝ≥0∞)⁻¹ ^ n) :=
                Finset.sum_le_sum fun x' _ ↦ by split_ifs <;> simp
            _ = 1 + ∑ _x' : Fin n → Bool, (4 : ℝ≥0∞)⁻¹ ^ n := by
                simp [Finset.sum_add_distrib]
      _ = (2 ^ n : ℝ≥0∞)⁻¹ * (1 + (2 : ℝ≥0∞)⁻¹ ^ n) := by
          congr 2
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h4eq : (4 : ℝ≥0∞)⁻¹ ^ n = (2 : ℝ≥0∞)⁻¹ ^ n * (2 : ℝ≥0∞)⁻¹ ^ n := by
            rw [← mul_pow, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
          rw [h4eq, ← mul_assoc, ← mul_pow,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
      _ ≤ (2 ^ n : ℝ≥0∞)⁻¹ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have h2le : (2 : ℝ≥0∞)⁻¹ ^ n ≤ 1 :=
            pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          exact (add_le_add le_rfl h2le).trans_eq (by norm_num : (1 : ℝ≥0∞) + 1 = 2)
      _ = 2 * (2 ^ n : ℝ≥0∞)⁻¹ := mul_comm _ _
  have hlog : ∀ x : Fin n → Bool,
      ((n : ℝ) - 1) * Real.log 2 ≤
        (mismatchedInfoDensity P (altMetric n) x x).toReal := fun x ↦ by
    have hqxx : (altMetric n x x : ℝ≥0∞) = 1 := by simp [altMetric, hev]
    have hratio : (2 : ℝ≥0∞) ^ (n - 1) ≤
        (altMetric n x x : ℝ≥0∞) / mismatchedDenom P (altMetric n) x := by
      rw [hqxx]
      have hmul : 2 * (2 ^ n : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ (n - 1))⁻¹ := by
        have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs =>
          rw [hn1, pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
            (Or.inl (by norm_num)), mul_comm ((2 : ℝ≥0∞) ^ (n - 1))⁻¹, ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      calc (2 : ℝ≥0∞) ^ (n - 1) = (1 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (n - 1))⁻¹ := by simp
        _ = (1 : ℝ≥0∞) / (2 * (2 ^ n : ℝ≥0∞)⁻¹) := by rw [hmul]
        _ ≤ 1 / mismatchedDenom P (altMetric n) x := ENNReal.div_le_div_left (hden x) 1
    have hle := ENNReal.log_le_log hratio
    have hden_ne_top : mismatchedDenom P (altMetric n) x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (altMetric_mismatchedDenom_le_one n P x)
    have hfin_ne_top : mismatchedInfoDensity P (altMetric n) x x ≠ ⊤ :=
      mismatchedInfoDensity_ne_top_of_pos P (altMetric n) x (by simp [P])
    have hfin_ne_bot : mismatchedInfoDensity P (altMetric n) x x ≠ ⊥ := by
      rw [mismatchedInfoDensity_def, ne_eq, ENNReal.log_eq_bot_iff, ENNReal.div_eq_zero_iff]
      rintro (h0 | htop)
      · simp [hqxx] at h0
      · exact hden_ne_top htop
    rw [ENNReal.log_pow, ← log_two_eq_ennreal_log, ← EReal.coe_natCast,
      ← mismatchedInfoDensity_def, ← EReal.coe_toReal hfin_ne_top hfin_ne_bot,
      ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub] at hle
    exact hle
  rw [tsum_fintype, Fintype.sum_prod_type]
  have hrow : ∀ x : Fin n → Bool,
      ∑ y : Fin n → Bool, (channelJointPMF P (altChannel n) (x, y)).toReal *
        (mismatchedInfoDensity P (altMetric n) x y).toReal =
      (P x).toReal * (mismatchedInfoDensity P (altMetric n) x x).toReal := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp [hW]
    · intro y _ hy
      simp [hW, PMF.pure_apply, hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hrow]
  have hsum_ge : ((n : ℝ) - 1) * Real.log 2 ≤
      ∑ x : Fin n → Bool,
        (P x).toReal * (mismatchedInfoDensity P (altMetric n) x x).toReal := by
    calc ((n : ℝ) - 1) * Real.log 2
        = (∑ x : Fin n → Bool, (P x).toReal) * (((n : ℝ) - 1) * Real.log 2) := by
          rw [P.sum_toReal_eq_one, one_mul]
      _ = ∑ x : Fin n → Bool, (P x).toReal * (((n : ℝ) - 1) * Real.log 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ x : Fin n → Bool,
            (P x).toReal * (mismatchedInfoDensity P (altMetric n) x x).toReal :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hlog x) ENNReal.toReal_nonneg
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : Real.log 2 / 2 ≤ (n : ℝ)⁻¹ * (((n : ℝ) - 1) * Real.log 2) := by
    rw [le_inv_mul_iff₀ hn_pos]
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [log_two_pos]
  exact h1.trans (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le))

/-- Explicit counterexample (Corollary 1 proof claim): there exist a binary channel
sequence `W` and metric sequence `q` with `0 < q n x y ≤ 1` and uniform integrability
`IsNormMismatchUI W q P` for every input distribution sequence `P`, such that the maximized
normalized expected mismatched information density equals `0` at every odd blocklength `2 * m + 1`
and at least `Real.log 2 / 2` at every even blocklength `2 * m` (`m ≥ 1`), so it is neither
monotone nor convergent. -/
theorem corExp_sup_seq_not_monotone_and_not_convergent :
    ∃ (W : ChannelSeq Bool Bool) (q : MetricSeq Bool Bool),
      (∀ n x y, 0 < q n x y) ∧ (∀ n x y, q n x y ≤ 1) ∧
      (∀ P : InputDistSeq Bool, IsNormMismatchUI W q P) ∧
      let E_sup : ℕ → ℝ := fun n ↦
        ⨆ P : PMF (Fin n → Bool),
          (n : ℝ)⁻¹ * ∑' z, (channelJointPMF P (W n) z).toReal *
            (mismatchedInfoDensity P (q n) z.1 z.2).toReal
      (∀ m : ℕ, 1 ≤ m → Real.log 2 / 2 ≤ E_sup (2 * m)) ∧
        (∀ m : ℕ, E_sup (2 * m + 1) = 0) ∧
        ¬ Monotone (fun k ↦ E_sup (k + 1)) ∧
        ¬ ∃ L : ℝ, Tendsto E_sup atTop (𝓝 L) := by
  refine ⟨altChannel, altMetric, altMetric_pos, altMetric_le_one, alt_isNormMismatchUI, ?_⟩
  intro E_sup
  have hbdd : ∀ n, 1 ≤ n → BddAbove (Set.range fun P : PMF (Fin n → Bool) ↦
      (n : ℝ)⁻¹ * ∑' z, (channelJointPMF P (altChannel n) z).toReal *
        (mismatchedInfoDensity P (altMetric n) z.1 z.2).toReal) := fun n hn ↦ by
    refine ⟨Real.log 4, ?_⟩
    rintro _ ⟨P, rfl⟩
    dsimp only
    rw [tsum_fintype, Finset.mul_sum]
    calc ∑ z : (Fin n → Bool) × (Fin n → Bool),
          (n : ℝ)⁻¹ * ((channelJointPMF P (altChannel n) z).toReal *
            (mismatchedInfoDensity P (altMetric n) z.1 z.2).toReal)
        ≤ ∑ z : (Fin n → Bool) × (Fin n → Bool),
            (channelJointPMF P (altChannel n) z).toReal * Real.log 4 := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (le_abs_self _).trans (altMetric_density_abs_le n hn P z.1 z.2)
      _ = Real.log 4 := by
          rw [← Finset.sum_mul, (channelJointPMF P (altChannel n)).sum_toReal_eq_one, one_mul]
  have heven : ∀ m : ℕ, 1 ≤ m → Real.log 2 / 2 ≤ E_sup (2 * m) := fun m hm ↦
    (alt_even_unif_lower hm).trans
      (le_ciSup (hbdd (2 * m) (by omega)) (PMF.uniformFintype (Fin (2 * m) → Bool)))
  have hodd : ∀ m : ℕ, E_sup (2 * m + 1) = 0 := fun m ↦ by
    dsimp only [E_sup]
    simp_rw [alt_odd_eval m]
    exact ciSup_const
  have hnot_mono : ¬ Monotone (fun k ↦ E_sup (k + 1)) := fun hmono ↦ by
    have hle := hmono (by omega : 1 ≤ 2)
    have h2 : Real.log 2 / 2 ≤ E_sup (1 + 1) := heven 1 le_rfl
    have h3 : E_sup (2 + 1) = 0 := hodd 1
    linarith [log_two_pos]
  have hnot_conv : ¬ ∃ L : ℝ, Tendsto E_sup atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hL0 : Tendsto (fun m ↦ E_sup (2 * m + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    simp_rw [hodd] at hL0
    have hL_eq0 : L = 0 := tendsto_nhds_unique hL0 tendsto_const_nhds
    have hLe : Tendsto (fun m ↦ E_sup (2 * (m + 1))) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    have hge : Real.log 2 / 2 ≤ L :=
      ge_of_tendsto hLe (Eventually.of_forall fun m ↦ heven (m + 1) (by omega))
    linarith [log_two_pos]
  exact ⟨heven, hodd, hnot_mono, hnot_conv⟩

end CorExpMonotonicity

end Papers.arxiv_2604_17964
