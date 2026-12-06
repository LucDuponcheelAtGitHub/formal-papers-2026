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
# Counterexample to Expectation Upper Bound Without Uniform Integrability

Constructs an explicit binary channel-metric pair `(uiCounterChannel, uiCounterMetric)` under
standard Lean axioms with strictly positive metric bounded by `1`, such that
`mismatchCapacity ≥ log 2` while `liminf (1/n) E[i_{q^n}] ≤ log 2 / 2` for every input
distribution sequence `P`, showing that Proposition 1 / Corollary 1 fail when the uniform
integrability hypothesis is omitted.

## Main declarations

- `Papers.arxiv_2604_17964.corExp_without_ui_false`.

## Source correspondence

In `TIT_vsub.tex`:
- Proposition 1, Corollary 1 (necessity of uniform integrability):
  `corExp_without_ui_false`.

## Formalization Notes

- Corollary 1 (`TIT_vsub.tex`, lines 545–556) omits the uniform
  integrability assumption from Proposition 1 in its statement. Without
  uniform integrability, `corExp_without_ui_false` shows that `mismatchCapacity W q ≥ log 2`
  even though every input sequence satisfies `liminf (1/n) E[i_{q^n}] ≤ log 2 / 2`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

section Helpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (by norm_num) h

private lemma one_lt_log_four : 1 < Real.log 4 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h2 : (1 / 4 : ℝ) < Real.exp (-1 : ℝ) := by
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ < (Real.exp (-1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = Real.exp (-1 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 < 4 := by
    calc Real.exp 1 = (Real.exp (-1 : ℝ))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ < (1 / 4 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) h2
      _ = 4 := by norm_num
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) h3

private lemma negMulLog_le_one {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (Real.exp 1 * x))
  rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp] at hle
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : -Real.log x ≤ (Real.exp 1 * x)⁻¹) hx_pos.le
  rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hx_pos.ne', mul_one] at hmul
  rw [mul_neg] at hmul
  simp only [Real.negMulLog_def]
  linarith [inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)]

private lemma negMulLog_le_of_le_inv_four {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a)
    (ha : a ≤ (4 : ℝ)⁻¹) : Real.negMulLog p ≤ Real.negMulLog a := by
  rcases eq_or_lt_of_le (hp.trans hpa) with ha0 | ha_pos
  · have hp0 : p = 0 := le_antisymm (hpa.trans ha0.symm.le) hp
    simp [hp0, ← ha0]
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [Real.negMulLog_zero]
    exact Real.negMulLog_nonneg ha_pos.le (ha.trans (by norm_num))
  have hlog_a : Real.log a ≤ -1 := by
    calc Real.log a ≤ Real.log (4 : ℝ)⁻¹ := Real.log_le_log ha_pos ha
      _ = -Real.log 4 := Real.log_inv 4
      _ ≤ -1 := by linarith [one_lt_log_four]
  have h1 : p * Real.log (a / p) ≤ a - p := by
    simpa [mul_sub, mul_div_cancel₀ _ hp_pos.ne'] using
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha_pos hp_pos)) hp_pos.le
  have h2 : a - p ≤ (a - p) * (-Real.log a) :=
    le_mul_of_one_le_right (sub_nonneg.mpr hpa) (by linarith)
  have h3 := h1.trans h2
  rw [Real.log_div ha_pos.ne' hp_pos.ne'] at h3
  simp only [Real.negMulLog_def]; linarith

private lemma liminf_real_le_of_eventually_le {u : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, u n ≤ C) : Filter.liminf u atTop ≤ C := by
  rw [Filter.liminf_eq]
  by_cases hne : ({a : ℝ | ∀ᶠ n in atTop, a ≤ u n}).Nonempty
  · refine csSup_le hne fun a ha ↦ ?_
    obtain ⟨n, hn1, hn2⟩ := (Filter.Eventually.and ha h).exists
    exact hn1.trans hn2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hC

private noncomputable def equivFinPowTwo (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private lemma codeRate_pow_two {n : ℕ} (hn : 1 ≤ n) :
    codeRate n (2 ^ n) = Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [codeRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc,
    inv_mul_cancel₀ hn0, one_mul]

private lemma liminf_codeRate_pow_two :
    Filter.liminf (fun n ↦ (codeRate n (2 ^ n) : EReal)) atTop = (Real.log 2 : EReal) := by
  have hev : ∀ᶠ n in atTop, (codeRate n (2 ^ n) : EReal) = (Real.log 2 : EReal) :=
    Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ congrArg _ (codeRate_pow_two hn)
  rw [Filter.liminf_congr hev, Filter.liminf_const]

end Helpers

/-! ### Failure of expectation upper bound without uniform integrability -/

section CorExpWithoutUI

private noncomputable def badWeight (n : ℕ) : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)⁻¹

private noncomputable def badMainWeight (n : ℕ) : ℝ≥0 := 1 - badWeight n

private lemma badWeight_le_one (n : ℕ) : badWeight n ≤ 1 :=
  inv_le_one_of_one_le₀ (by norm_cast; omega)

private lemma badWeight_add (n : ℕ) : badMainWeight n + badWeight n = 1 :=
  tsub_add_cancel_of_le (badWeight_le_one n)

private def trueWord (n : ℕ) (x : Fin n → Bool) : Fin n → Bool × Bool :=
  fun i ↦ (true, x i)

private def falseWord (n : ℕ) (x : Fin n → Bool) : Fin n → Bool × Bool :=
  fun i ↦ (false, x i)

private lemma trueWord_injective (n : ℕ) : Function.Injective (trueWord n) :=
  fun _ _ h ↦ funext fun i ↦ congrArg Prod.snd (congrFun h i)

private lemma falseWord_injective (n : ℕ) : Function.Injective (falseWord n) :=
  fun _ _ h ↦ funext fun i ↦ congrArg Prod.snd (congrFun h i)

private lemma trueWord_ne_falseWord {n : ℕ} (hn : 1 ≤ n) (x z : Fin n → Bool) :
    trueWord n x ≠ falseWord n z := fun h ↦ by
  have h0 := congrArg Prod.fst (congrFun h ⟨0, hn⟩)
  simp [trueWord, falseWord] at h0

private noncomputable def uiCounterChannel : ChannelSeq Bool (Bool × Bool)
  | n, x => (PMF.pure (trueWord n x)).mix (badWeight_add n)
      ((PMF.uniformFintype (Fin n → Bool)).map (falseWord n))

private noncomputable def uiCounterMetric : MetricSeq Bool (Bool × Bool)
  | n, x, y =>
    if y = trueWord n x ∨ y = falseWord n x then 1
    else (Real.exp (-(4 : ℝ) ^ n)).toNNReal

private lemma uiCounterMetric_pos (n : ℕ) (x : Fin n → Bool) (y : Fin n → Bool × Bool) :
    0 < uiCounterMetric n x y := by
  dsimp only [uiCounterMetric]; split_ifs
  · exact zero_lt_one
  · exact Real.toNNReal_pos.mpr (Real.exp_pos _)

private lemma uiCounterMetric_le_one (n : ℕ) (x : Fin n → Bool) (y : Fin n → Bool × Bool) :
    uiCounterMetric n x y ≤ 1 := by
  dsimp only [uiCounterMetric]; split_ifs
  · exact le_rfl
  · exact Real.toNNReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma uiCounterMetric_ge_exp (n : ℕ) (x : Fin n → Bool) (y : Fin n → Bool × Bool) :
    (Real.exp (-(4 : ℝ) ^ n)).toNNReal ≤ uiCounterMetric n x y := by
  dsimp only [uiCounterMetric]; split_ifs
  · exact Real.toNNReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  · exact le_rfl

private lemma uiCounterChannel_trueWord {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    uiCounterChannel n x (trueWord n x) = (badMainWeight n : ℝ≥0∞) := by
  rw [uiCounterChannel, PMF.mix_apply, PMF.pure_apply_self, mul_one, PMF.map_apply]
  simp [trueWord_ne_falseWord hn x]

private lemma uiCounterChannel_falseWord {n : ℕ} (hn : 1 ≤ n) (x z : Fin n → Bool) :
    uiCounterChannel n x (falseWord n z) = (badWeight n : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  have hne_tf : falseWord n z ≠ trueWord n x := (trueWord_ne_falseWord hn x z).symm
  simp only [uiCounterChannel, PMF.mix_apply, PMF.pure_apply, hne_tf, ↓reduceIte, mul_zero,
    zero_add, PMF.map_apply]
  rw [tsum_eq_single z]
  · simp [PMF.uniformFintype_apply]
  · intro z' hz'
    have hne : falseWord n z ≠ falseWord n z' := fun h ↦ hz' (falseWord_injective n h).symm
    simp [hne]

private lemma uiCounterChannel_other {n : ℕ} (x : Fin n → Bool) {y : Fin n → Bool × Bool}
    (h1 : y ≠ trueWord n x) (h2 : ∀ z, y ≠ falseWord n z) :
    uiCounterChannel n x y = 0 := by
  simp [uiCounterChannel, PMF.mix_apply, PMF.pure_apply, h1, PMF.map_apply, h2]

private lemma uiCounter_capacity_ge_log_two :
    (Real.log 2 : EReal) ≤ mismatchCapacity uiCounterChannel uiCounterMetric := by
  rw [mismatchCapacity_def]
  refine le_sSup ⟨Real.log 2, ?_, rfl⟩
  rw [Set.mem_ofPred_eq, isStochAchievableRate_def]
  let M : ℕ → ℕ := fun n ↦ 2 ^ n
  have hM : ∀ n, 0 < M n := fun n ↦ pow_pos (by norm_num) n
  let C : ∀ n, StochasticCode Bool n (M n) := fun n ↦ ⟨equivFinPowTwo n⟩
  refine ⟨log_two_pos.le, M, hM, C, liminf_codeRate_pow_two.ge, ?_⟩
  have hbound : ∀ n, 1 ≤ n → stochErrorProb (uiCounterChannel n) (uiCounterMetric n)
      (hM n) (C n).encoder ≤
      1 - (badMainWeight n : ℝ) * (1 + (2 ^ n : ℝ) * Real.exp (-(4 : ℝ) ^ n))⁻¹ := fun n hn ↦ by
    rw [stochErrorProb_def, stochCorrectProb_def]
    refine sub_le_sub_left ?_ 1
    have hpt : ∀ m : Fin (M n),
        (badMainWeight n : ℝ≥0∞) * (1 + (2 ^ n : ℝ≥0∞) *
            ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞))⁻¹ ≤
          ∑' y : Fin n → Bool × Bool, uiCounterChannel n ((C n).encoder m) y *
            stochDecoderProb (uiCounterMetric n) (C n).encoder m y := fun m ↦ by
      set x := (C n).encoder m
      refine le_trans ?_ (le_tsum (fun y ↦ uiCounterChannel n x y *
        stochDecoderProb (uiCounterMetric n) (C n).encoder m y) (trueWord n x))
      rw [uiCounterChannel_trueWord hn x]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [stochDecoderProb_def]
      have hq1 : (uiCounterMetric n x (trueWord n x) : ℝ≥0∞) = 1 := by simp [uiCounterMetric]
      have hden_le : (stochDecoderDenom (uiCounterMetric n) (C n).encoder (trueWord n x) :
            ℝ≥0∞) ≤ 1 + (2 ^ n : ℝ≥0∞) * ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞) := by
        rw [stochDecoderDenom_def, ENNReal.ofNNReal_finsetSum]
        calc ∑ m' : Fin (M n), (uiCounterMetric n ((C n).encoder m') (trueWord n x) : ℝ≥0∞)
            ≤ ∑ m' : Fin (M n), ((if m' = m then (1 : ℝ≥0∞) else 0) +
                ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞)) := by
              refine Finset.sum_le_sum fun m' _ ↦ ?_
              by_cases hm' : m' = m
              · subst hm'; simp [uiCounterMetric, x]
              · have hne : (C n).encoder m' ≠ x := fun h ↦ hm' ((equivFinPowTwo n).injective h)
                have hnot : ¬ (trueWord n x = trueWord n ((C n).encoder m') ∨
                    trueWord n x = falseWord n ((C n).encoder m')) :=
                  not_or.mpr ⟨fun h ↦ hne (trueWord_injective n h.symm),
                    trueWord_ne_falseWord hn _ _⟩
                simp [uiCounterMetric, hnot, hm']
          _ = 1 + (2 ^ n : ℝ≥0∞) * ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞) := by
              simp [Finset.sum_add_distrib, M]
      rw [hq1, one_div]
      exact ENNReal.inv_le_inv.mpr hden_le
    have hsum : (M n : ℝ≥0∞) * ((badMainWeight n : ℝ≥0∞) *
          (1 + (2 ^ n : ℝ≥0∞) * ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞))⁻¹) ≤
        ∑ m : Fin (M n), ∑' y, uiCounterChannel n ((C n).encoder m) y *
          stochDecoderProb (uiCounterMetric n) (C n).encoder m y :=
      calc _ = ∑ _m : Fin (M n), (badMainWeight n : ℝ≥0∞) *
              (1 + (2 ^ n : ℝ≥0∞) * ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞))⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hpt m
    have henn : (badMainWeight n : ℝ≥0∞) *
          (1 + (2 ^ n : ℝ≥0∞) * ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞))⁻¹ ≤
        (M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y, uiCounterChannel n ((C n).encoder m) y *
          stochDecoderProb (uiCounterMetric n) (C n).encoder m y := by
      calc _ = (M n : ℝ≥0∞)⁻¹ * ((M n : ℝ≥0∞) * _) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne')
              (ENNReal.natCast_ne_top _), one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum zero_le
    have htop : (M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y, uiCounterChannel n ((C n).encoder m) y *
          stochDecoderProb (uiCounterMetric n) (C n).encoder m y ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      have h1 : ∀ m, ∑' y, uiCounterChannel n ((C n).encoder m) y *
            stochDecoderProb (uiCounterMetric n) (C n).encoder m y ≤ 1 := fun m ↦
        (tsum_le_tsum fun y ↦
          mul_le_mul_of_nonneg_left (stochDecoderProb_le_one _ _ _ _) zero_le).trans_eq
          (by simp only [mul_one]; exact (uiCounterChannel n _).tsum_coe)
      calc _ ≤ (M n : ℝ≥0∞)⁻¹ * ∑ _m : Fin (M n), (1 : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ h1 m) zero_le
        _ = 1 := by simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne')
            (ENNReal.natCast_ne_top _)]
    have htr := ENNReal.toReal_mono htop henn
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_add
      ENNReal.one_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        ENNReal.coe_ne_top), ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_pos _).le] at htr
    exact htr
  have hdecay : Tendsto (fun n ↦ (2 ^ n : ℝ) * Real.exp (-(4 : ℝ) ^ n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0))
    have hexp_ge : (4 : ℝ) ^ n ≤ Real.exp ((4 : ℝ) ^ n) := by
      linarith [Real.add_one_lt_exp (pow_ne_zero n (by norm_num) : (4 : ℝ) ^ n ≠ 0)]
    calc (2 ^ n : ℝ) * Real.exp (-(4 : ℝ) ^ n)
        = (2 ^ n : ℝ) * (Real.exp ((4 : ℝ) ^ n))⁻¹ := by rw [Real.exp_neg]
      _ ≤ (2 ^ n : ℝ) * ((4 : ℝ) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp_ge) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ n := by
          rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n from by rw [← mul_pow]; norm_num,
            mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow]
  have hwt : Tendsto (fun n ↦ (badMainWeight n : ℝ)) atTop (𝓝 1) := by
    have hbw : Tendsto (fun n : ℕ ↦ (badWeight n : ℝ)) atTop (𝓝 0) := by
      have hbw_eq : (fun n : ℕ ↦ (badWeight n : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ :=
        funext fun n ↦ by simp [badWeight]
      rw [hbw_eq]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : (fun n : ℕ ↦ (badMainWeight n : ℝ)) = fun n ↦ 1 - (badWeight n : ℝ) :=
      funext fun n ↦ by simp [badMainWeight, NNReal.coe_sub (badWeight_le_one n)]
    simpa [hsub] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbw
  have hrhs : Tendsto (fun n ↦ 1 - (badMainWeight n : ℝ) *
      (1 + (2 ^ n : ℝ) * Real.exp (-(4 : ℝ) ^ n))⁻¹) atTop (𝓝 0) := by
    have hinv := (tendsto_const_nhds.add hdecay).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hwt.mul hinv)
  exact squeeze_zero' (Eventually.of_forall fun n ↦ stochErrorProb_nonneg _ _ _ _)
    (Filter.Eventually.mono (eventually_ge_atTop 1) hbound) hrhs

private lemma uiCounter_mismatchedDenom_bounds (n : ℕ) (P : PMF (Fin n → Bool))
    (y : Fin n → Bool × Bool) :
    ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞) ≤ mismatchedDenom P (uiCounterMetric n) y ∧
      mismatchedDenom P (uiCounterMetric n) y ≤ 1 := by
  rw [mismatchedDenom_def]
  constructor
  · calc ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞)
        = ∑' x, P x * ((Real.exp (-(4 : ℝ) ^ n)).toNNReal : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
      _ ≤ ∑' x, P x * (uiCounterMetric n x y : ℝ≥0∞) := tsum_le_tsum fun x ↦ by
          gcongr; exact uiCounterMetric_ge_exp n x y
  · calc ∑' x, P x * (uiCounterMetric n x y : ℝ≥0∞)
        ≤ ∑' x, P x * 1 := tsum_le_tsum fun x ↦ by
          gcongr; exact ENNReal.coe_le_one_iff.mpr (uiCounterMetric_le_one n x y)
      _ = 1 := by simp only [mul_one]; exact P.tsum_coe

private lemma uiCounter_infoDensity_le_of_denom_ge {n : ℕ} (P : PMF (Fin n → Bool))
    {x : Fin n → Bool} {y : Fin n → Bool × Bool} {r : ℝ} (hr : 0 < r)
    (hden : ENNReal.ofReal r ≤ mismatchedDenom P (uiCounterMetric n) y) :
    (mismatchedInfoDensity P (uiCounterMetric n) x y).toReal ≤
      Real.log ((uiCounterMetric n x y : ℝ) / r) := by
  have hden_ne_top : mismatchedDenom P (uiCounterMetric n) y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (uiCounter_mismatchedDenom_bounds n P y).2
  have hq_pos : 0 < (uiCounterMetric n x y : ℝ≥0∞) := by
    exact_mod_cast uiCounterMetric_pos n x y
  have hq_nn : (0 : ℝ) < (uiCounterMetric n x y : ℝ) := uiCounterMetric_pos n x y
  have hratio : (uiCounterMetric n x y : ℝ≥0∞) / mismatchedDenom P (uiCounterMetric n) y ≤
      ENNReal.ofReal ((uiCounterMetric n x y : ℝ) / r) := by
    calc (uiCounterMetric n x y : ℝ≥0∞) / mismatchedDenom P (uiCounterMetric n) y
        ≤ (uiCounterMetric n x y : ℝ≥0∞) / ENNReal.ofReal r := ENNReal.div_le_div_left hden _
      _ = ENNReal.ofReal (uiCounterMetric n x y : ℝ) / ENNReal.ofReal r := by
          rw [ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal ((uiCounterMetric n x y : ℝ) / r) :=
          (ENNReal.ofReal_div_of_pos hr).symm
  have hlog := ENNReal.log_le_log hratio
  rw [ENNReal.log_ofReal_of_pos (div_pos hq_nn hr)] at hlog
  have hne_top : mismatchedInfoDensity P (uiCounterMetric n) x y ≠ ⊤ := by
    rw [mismatchedInfoDensity_def]
    exact ne_of_lt (lt_of_le_of_lt hlog (EReal.coe_lt_top _))
  have hne_bot : mismatchedInfoDensity P (uiCounterMetric n) x y ≠ ⊥ := by
    rw [mismatchedInfoDensity_def, ne_eq, ENNReal.log_eq_bot_iff, ENNReal.div_eq_zero_iff]
    exact not_or.mpr ⟨hq_pos.ne', hden_ne_top⟩
  rw [← mismatchedInfoDensity_def, ← EReal.coe_toReal hne_top hne_bot,
    EReal.coe_le_coe_iff] at hlog
  exact hlog

private lemma uiCounter_infoDensity_nonpos_of_ne {n : ℕ} (hn : 1 ≤ n)
    (P : PMF (Fin n → Bool)) {x z : Fin n → Bool} (hxz : x ≠ z) :
    (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal ≤ 0 := by
  have h1 : falseWord n z ≠ trueWord n x := (trueWord_ne_falseWord hn x z).symm
  have h2 : falseWord n z ≠ falseWord n x := fun h ↦ hxz (falseWord_injective n h).symm
  have hq : uiCounterMetric n x (falseWord n z) = (Real.exp (-(4 : ℝ) ^ n)).toNNReal := by
    simp [uiCounterMetric, h1, h2]
  have hr : 0 < Real.exp (-(4 : ℝ) ^ n) := Real.exp_pos _
  have hden : ENNReal.ofReal (Real.exp (-(4 : ℝ) ^ n)) ≤
      mismatchedDenom P (uiCounterMetric n) (falseWord n z) := by
    conv_lhs => rw [← Real.coe_toNNReal _ hr.le, ENNReal.ofReal_coe_nnreal]
    exact (uiCounter_mismatchedDenom_bounds n P (falseWord n z)).1
  have hle := uiCounter_infoDensity_le_of_denom_ge P (x := x) hr hden
  rw [hq, Real.coe_toNNReal _ hr.le, div_self hr.ne', Real.log_one] at hle
  exact hle

private lemma uiCounter_infoDensity_le_negMulLog_of_one {n : ℕ} (P : PMF (Fin n → Bool))
    {x : Fin n → Bool} {y : Fin n → Bool × Bool} (hq : uiCounterMetric n x y = 1) :
    (P x).toReal * (mismatchedInfoDensity P (uiCounterMetric n) x y).toReal ≤
      Real.negMulLog (P x).toReal := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P x)) with hp0 | hp_pos
  · simp [← hp0]
  have hden : ENNReal.ofReal (P x).toReal ≤ mismatchedDenom P (uiCounterMetric n) y := by
    rw [ENNReal.ofReal_toReal (P.apply_ne_top x), mismatchedDenom_def]
    calc P x = P x * (uiCounterMetric n x y : ℝ≥0∞) := by simp [hq]
      _ ≤ ∑' x', P x' * (uiCounterMetric n x' y : ℝ≥0∞) :=
        le_tsum (fun x' ↦ P x' * (uiCounterMetric n x' y : ℝ≥0∞)) x
  have hle := uiCounter_infoDensity_le_of_denom_ge P (x := x) hp_pos hden
  rw [hq, NNReal.coe_one, one_div, Real.log_inv] at hle
  calc (P x).toReal * (mismatchedInfoDensity P (uiCounterMetric n) x y).toReal
      ≤ (P x).toReal * -Real.log (P x).toReal := mul_le_mul_of_nonneg_left hle hp_pos.le
    _ = Real.negMulLog (P x).toReal := by rw [Real.negMulLog_def]; ring

private lemma uiCounter_offdiag_heavy_le {n : ℕ} (hn : 2 ≤ n) (P : PMF (Fin n → Bool))
    {x z : Fin n → Bool} (hxz : x ≠ z) (hz : (2 : ℝ)⁻¹ ^ (2 * n) ≤ (P z).toReal) :
    (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal ≤
      -(4 : ℝ) ^ n / 2 := by
  have hn1 : 1 ≤ n := by omega
  have h1 : falseWord n z ≠ trueWord n x := (trueWord_ne_falseWord hn1 x z).symm
  have h2 : falseWord n z ≠ falseWord n x := fun h ↦ hxz (falseWord_injective n h).symm
  have hq : uiCounterMetric n x (falseWord n z) = (Real.exp (-(4 : ℝ) ^ n)).toNNReal := by
    simp [uiCounterMetric, h1, h2]
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * n) := by positivity
  have hden : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * n)) ≤
      mismatchedDenom P (uiCounterMetric n) (falseWord n z) := by
    have hqz : uiCounterMetric n z (falseWord n z) = 1 := by simp [uiCounterMetric]
    calc ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * n))
        ≤ ENNReal.ofReal (P z).toReal := ENNReal.ofReal_le_ofReal hz
      _ = P z := ENNReal.ofReal_toReal (P.apply_ne_top z)
      _ = P z * (uiCounterMetric n z (falseWord n z) : ℝ≥0∞) := by simp [hqz]
      _ ≤ mismatchedDenom P (uiCounterMetric n) (falseWord n z) := by
          rw [mismatchedDenom_def]
          exact le_tsum (fun x' ↦ P x' * (uiCounterMetric n x' (falseWord n z) : ℝ≥0∞)) z
  have hle := uiCounter_infoDensity_le_of_denom_ge P (x := x) hr hden
  rw [hq, Real.coe_toNNReal _ (Real.exp_pos _).le, inv_pow, div_inv_eq_mul,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hle
  have h2to4 : ((2 : ℝ) ^ (2 * n)) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
  have hind : ∀ k : ℕ, 2 ≤ k → (k : ℝ) * 2 ≤ (4 : ℝ) ^ k / 2 := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have hlt4 : Real.log 4 ≤ 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h : (4 : ℝ) < Real.exp 2 := calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← Real.log_exp 2]
    exact (Real.log_lt_log (by norm_num) h).le
  have hlog4 : Real.log ((4 : ℝ) ^ n) ≤ (4 : ℝ) ^ n / 2 := by
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left hlt4 (Nat.cast_nonneg n)).trans (hind n hn)
  rw [h2to4] at hle
  linarith

private lemma two_pow_ge_four_mul {n : ℕ} (hn : 10 ≤ n) :
    (4 : ℝ) * n * (n + 2) ≤ (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

private lemma uiCounter_row_decomp {n : ℕ} (hn : 1 ≤ n) (P : PMF (Fin n → Bool)) :
    ∑' z, (channelJointPMF P (uiCounterChannel n) z).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) z.1 z.2).toReal =
      (badMainWeight n : ℝ) * ∑ x : Fin n → Bool, (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (trueWord n x)).toReal +
        (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n x)).toReal +
        (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
          if x = z then 0 else (P x).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  have hrow : ∀ x : Fin n → Bool,
      ∑ y : Fin n → Bool × Bool, (channelJointPMF P (uiCounterChannel n) (x, y)).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x y).toReal =
        (badMainWeight n : ℝ) * ((P x).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x (trueWord n x)).toReal) +
          (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, (P x).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal := fun x ↦ by
    let S_y : Finset (Fin n → Bool × Bool) :=
      insert (trueWord n x) (Finset.univ.image (falseWord n))
    have hsub : ∑ y : Fin n → Bool × Bool,
          (channelJointPMF P (uiCounterChannel n) (x, y)).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x y).toReal =
        ∑ y ∈ S_y, (channelJointPMF P (uiCounterChannel n) (x, y)).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x y).toReal := by
      refine (Finset.sum_subset (Finset.subset_univ S_y) fun y _ hy ↦ ?_).symm
      have h1 : y ≠ trueWord n x := fun h ↦ hy (by simp [S_y, h])
      have h2 : ∀ z, y ≠ falseWord n z := fun z h ↦ hy (by simp [S_y, h])
      simp [uiCounterChannel_other x h1 h2]
    have hnot_mem : trueWord n x ∉ Finset.univ.image (falseWord n) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun z h ↦ trueWord_ne_falseWord hn x z h.symm
    rw [hsub, Finset.sum_insert hnot_mem,
      Finset.sum_image (fun a _ b _ h ↦ falseWord_injective n h)]
    have ht : (channelJointPMF P (uiCounterChannel n) (x, trueWord n x)).toReal =
        (badMainWeight n : ℝ) * (P x).toReal := by
      rw [channelJointPMF_apply_prod, ENNReal.toReal_mul, uiCounterChannel_trueWord hn x,
        ENNReal.coe_toReal, mul_comm]
    have hf : ∀ z : Fin n → Bool,
        (channelJointPMF P (uiCounterChannel n) (x, falseWord n z)).toReal =
          (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * (P x).toReal := fun z ↦ by
      rw [channelJointPMF_apply_prod, ENNReal.toReal_mul, uiCounterChannel_falseWord hn x z,
        ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, inv_pow, mul_comm (P x).toReal]
    rw [ht, mul_assoc]
    congr 1
    simp_rw [hf, mul_assoc, ← Finset.mul_sum]
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsplit : ∀ x : Fin n → Bool,
      ∑ z : Fin n → Bool, (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal =
        (P x).toReal * (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n x)).toReal +
          ∑ z : Fin n → Bool, if x = z then 0 else (P x).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal := fun x ↦ by
    have hsum_add : ∑ z : Fin n → Bool, (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal =
        ∑ z : Fin n → Bool, ((if z = x then (P x).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal else 0) +
          (if x = z then 0 else (P x).toReal *
            (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal)) :=
      Finset.sum_congr rfl fun z _ ↦ by by_cases h : x = z <;> simp [h, eq_comm]
    rw [hsum_add, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm]
  ring

private lemma uiCounter_entropy_bound_small {n : ℕ} (hn : 1 ≤ n) (P : PMF (Fin n → Bool))
    (S : Finset (Fin n → Bool))
    (hS : S = Finset.univ.filter fun x ↦ (2 : ℝ)⁻¹ ^ (2 * n) ≤ (P x).toReal)
    (hcard : S.card ^ 2 ≤ 2 ^ n) :
    pmfShannonEntropyReal P ≤
      1 + (n : ℝ) / 2 * Real.log 2 + (2 : ℝ)⁻¹ ^ n * (2 * n * Real.log 2) := by
  rw [pmfShannonEntropyReal_def, ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hS_sum : ∑ x ∈ S, Real.negMulLog (P x).toReal ≤ 1 + (n : ℝ) / 2 * Real.log 2 := by
    by_cases hSne : S.Nonempty
    · let s : ℝ := ∑ x ∈ S, (P x).toReal
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hs1 : s ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq P.sum_toReal_eq_one
      have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
      have hj := Real.concaveOn_negMulLog.le_map_sum
        (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := fun x ↦ (P x).toReal)
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, mul_inv_cancel₀ hcard_pos.ne'])
        (fun _ _ ↦ ENNReal.toReal_nonneg)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have hj2 : ∑ x ∈ S, Real.negMulLog (P x).toReal ≤
          (S.card : ℝ) * Real.negMulLog ((S.card : ℝ)⁻¹ * s) :=
        calc _ = (S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, Real.negMulLog (P x).toReal) := by
              rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hj hcard_pos.le
      have hlog_card : Real.log S.card ≤ (n : ℝ) / 2 * Real.log 2 := by
        have hcard_r : (S.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard
        have hlog := Real.log_le_log (by positivity) hcard_r
        rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · have h0 : (S.card : ℝ) * Real.negMulLog ((S.card : ℝ)⁻¹ * s) = 0 := by simp [← hs_zero]
        rw [h0] at hj2; have := log_two_pos; exact hj2.trans (by positivity)
      · have hexp : (S.card : ℝ) * Real.negMulLog ((S.card : ℝ)⁻¹ * s) =
            Real.negMulLog s + s * Real.log S.card := by
          simp only [Real.negMulLog_def]
          rw [Real.log_mul (inv_ne_zero hcard_pos.ne') hs_pos.ne', Real.log_inv]
          field_simp [hcard_pos.ne']; ring
        have hlog_nn : 0 ≤ Real.log (S.card : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hSne.card_pos)
        calc ∑ x ∈ S, Real.negMulLog (P x).toReal
            ≤ Real.negMulLog s + s * Real.log S.card := hj2.trans_eq hexp
          _ ≤ 1 + 1 * ((n : ℝ) / 2 * Real.log 2) := by gcongr; exact negMulLog_le_one hs0
          _ = 1 + (n : ℝ) / 2 * Real.log 2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      have := log_two_pos; positivity
  have hcomp_sum : ∑ x ∈ Finset.univ \ S, Real.negMulLog (P x).toReal ≤
      (2 : ℝ)⁻¹ ^ n * (2 * n * Real.log 2) := by
    have ha : (2 : ℝ)⁻¹ ^ (2 * n) ≤ (4 : ℝ)⁻¹ := by
      calc (2 : ℝ)⁻¹ ^ (2 * n) = (4 : ℝ)⁻¹ ^ n := by rw [pow_mul]; norm_num
        _ ≤ (4 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hn
        _ = (4 : ℝ)⁻¹ := pow_one _
    have hpt : ∀ x ∈ Finset.univ \ S,
        Real.negMulLog (P x).toReal ≤ (2 : ℝ)⁻¹ ^ (2 * n) * (2 * n * Real.log 2) := fun x hx ↦ by
      have hx' := (Finset.mem_sdiff.mp hx).2
      rw [hS, Finset.mem_filter] at hx'
      have hnot : ¬ (2 : ℝ)⁻¹ ^ (2 * n) ≤ (P x).toReal := fun h ↦ hx' ⟨Finset.mem_univ x, h⟩
      refine (negMulLog_le_of_le_inv_four ENNReal.toReal_nonneg (not_le.mp hnot).le ha).trans_eq
        ?_
      simp only [Real.negMulLog_def, Real.log_pow, Real.log_inv, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have h4 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (2 * n) = (2 : ℝ)⁻¹ ^ n := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow,
        one_mul]
    calc ∑ x ∈ Finset.univ \ S, Real.negMulLog (P x).toReal
        ≤ ∑ _x ∈ Finset.univ \ S, ((2 : ℝ)⁻¹ ^ (2 * n) * (2 * n * Real.log 2)) :=
          Finset.sum_le_sum hpt
      _ = ((Finset.univ \ S).card : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * n) * (2 * n * Real.log 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ (2 * n) * (2 * n * Real.log 2)) := by
          gcongr; exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
      _ = (2 : ℝ)⁻¹ ^ n * (2 * n * Real.log 2) := by rw [← mul_assoc, h4]
  linarith

private lemma uiCounter_heavy_tail_le {n : ℕ} (hn : 2 ≤ n) (P : PMF (Fin n → Bool))
    {S : Finset (Fin n → Bool)}
    (hS : S = Finset.univ.filter fun x ↦ (2 : ℝ)⁻¹ ^ (2 * n) ≤ (P x).toReal)
    (hS_ge2 : 2 ≤ S.card) :
    (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
        (if x = z then (0 : ℝ) else (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal) ≤
      -((n + 2 : ℝ)⁻¹ * (2 : ℝ) ^ n / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hoff_nonpos : ∀ z x : Fin n → Bool,
      (if x = z then (0 : ℝ) else (P x).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal) ≤ 0 :=
    fun z x ↦ by
      split_ifs with hxz
      · exact le_rfl
      · exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
          (uiCounter_infoDensity_nonpos_of_ne hn1 P hxz)
  have hS_off : ∀ z ∈ S, ∑ x : Fin n → Bool,
      (if x = z then (0 : ℝ) else (P x).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal) ≤
      (1 - (P z).toReal) * (-(4 : ℝ) ^ n / 2) := fun z hz ↦ by
    have hz_heavy : (2 : ℝ)⁻¹ ^ (2 * n) ≤ (P z).toReal := by
      rw [hS] at hz; exact (Finset.mem_filter.mp hz).2
    have hpt : ∀ x : Fin n → Bool,
        (if x = z then (0 : ℝ) else (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal) ≤
        (if x = z then (0 : ℝ) else (P x).toReal * (-(4 : ℝ) ^ n / 2)) := fun x ↦ by
      split_ifs with hxz
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left (uiCounter_offdiag_heavy_le hn P hxz hz_heavy)
          ENNReal.toReal_nonneg
    refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq ?_
    have hsub : ∑ x : Fin n → Bool, (if x = z then (0 : ℝ) else (P x).toReal) =
        1 - (P z).toReal := by
      have hadd : ∑ x : Fin n → Bool, ((if x = z then (0 : ℝ) else (P x).toReal) +
          (if x = z then (P x).toReal else 0)) = 1 := by
        rw [← P.sum_toReal_eq_one]
        exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : x = z <;> simp [h]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hadd
      simp only [Finset.mem_univ, ↓reduceIte] at hadd; linarith
    calc ∑ x : Fin n → Bool, (if x = z then (0 : ℝ) else (P x).toReal * (-(4 : ℝ) ^ n / 2))
        = (∑ x : Fin n → Bool, if x = z then (0 : ℝ) else (P x).toReal) *
            (-(4 : ℝ) ^ n / 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = (1 - (P z).toReal) * (-(4 : ℝ) ^ n / 2) := by rw [hsub]
  have hS_sum : ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
      (if x = z then (0 : ℝ) else (P x).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal) ≤
      -(4 : ℝ) ^ n / 2 := by
    have htot_ge1 : (1 : ℝ) ≤ ∑ z ∈ S, (1 - (P z).toReal) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hP_le1 : ∑ z ∈ S, (P z).toReal ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq P.sum_toReal_eq_one
      have hS_ge2r : (2 : ℝ) ≤ S.card := by exact_mod_cast hS_ge2
      linarith
    have hneg_rhs : -(4 : ℝ) ^ n / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    calc ∑ z : Fin n → Bool, ∑ x : Fin n → Bool, _
        ≤ ∑ z ∈ S, ∑ x : Fin n → Bool, _ :=
          Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ S)
            fun z _ _ ↦ Finset.sum_nonpos fun x _ ↦ hoff_nonpos z x
      _ ≤ ∑ z ∈ S, (1 - (P z).toReal) * (-(4 : ℝ) ^ n / 2) := Finset.sum_le_sum hS_off
      _ = (∑ z ∈ S, (1 - (P z).toReal)) * (-(4 : ℝ) ^ n / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (-(4 : ℝ) ^ n / 2) := mul_le_mul_of_nonpos_right htot_ge1 hneg_rhs
      _ = -(4 : ℝ) ^ n / 2 := one_mul _
  refine (mul_le_mul_of_nonneg_left hS_sum
    (by positivity : 0 ≤ (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n)).trans_eq ?_
  have hbw : (badWeight n : ℝ) = (n + 2 : ℝ)⁻¹ := by simp [badWeight]
  rw [hbw, show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n from by rw [← mul_pow]; norm_num,
    inv_pow]
  field_simp

private lemma uiCounter_expectation_le {n : ℕ} (hn : 10 ≤ n) (P : PMF (Fin n → Bool)) :
    (n : ℝ)⁻¹ * ∑' z, (channelJointPMF P (uiCounterChannel n) z).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) z.1 z.2).toReal ≤
      Real.log 2 / 2 + (n : ℝ)⁻¹ + 2 * (2 : ℝ)⁻¹ ^ n * Real.log 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [uiCounter_row_decomp hn1 P]
  have hdiag : ∀ f : (Fin n → Bool) → (Fin n → Bool × Bool),
      (∀ x, uiCounterMetric n x (f x) = 1) →
      ∑ x : Fin n → Bool, (P x).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) x (f x)).toReal ≤
        pmfShannonEntropyReal P := fun f hf ↦ by
    rw [pmfShannonEntropyReal_def]
    exact Finset.sum_le_sum fun x _ ↦ uiCounter_infoDensity_le_negMulLog_of_one P (hf x)
  have ht1 := hdiag (trueWord n) fun x ↦ by simp [uiCounterMetric]
  have ht2 := hdiag (falseWord n) fun x ↦ by simp [uiCounterMetric]
  have hpos_sum : (badMainWeight n : ℝ) * ∑ x : Fin n → Bool, (P x).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) x (trueWord n x)).toReal +
      (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (P x).toReal *
        (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n x)).toReal ≤
      pmfShannonEntropyReal P := by
    have hadd : (badMainWeight n : ℝ) + (badWeight n : ℝ) = 1 := by exact_mod_cast badWeight_add n
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc _ ≤ (badMainWeight n : ℝ) * pmfShannonEntropyReal P +
          (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * pmfShannonEntropyReal P := by gcongr
      _ = ((badMainWeight n : ℝ) + (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n) *
          pmfShannonEntropyReal P := by ring
      _ ≤ ((badMainWeight n : ℝ) + (badWeight n : ℝ) * 1) * pmfShannonEntropyReal P := by
          gcongr; exact pmfShannonEntropyReal_nonneg P
      _ = pmfShannonEntropyReal P := by rw [mul_one, hadd, one_mul]
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x ↦ (2 : ℝ)⁻¹ ^ (2 * n) ≤ (P x).toReal
  by_cases hcard : S.card ^ 2 ≤ 2 ^ n
  · have hoff_le0 : (badWeight n : ℝ) * (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
        (if x = z then (0 : ℝ) else (P x).toReal *
          (mismatchedInfoDensity P (uiCounterMetric n) x (falseWord n z)).toReal) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by
          split_ifs with hxz
          · exact le_rfl
          · exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
              (uiCounter_infoDensity_nonpos_of_ne hn1 P hxz))
    have hent := uiCounter_entropy_bound_small hn1 P S rfl hcard
    calc (n : ℝ)⁻¹ * _
        ≤ (n : ℝ)⁻¹ * (1 + (n : ℝ) / 2 * Real.log 2 +
            (2 : ℝ)⁻¹ ^ n * (2 * n * Real.log 2)) :=
          mul_le_mul_of_nonneg_left ((add_le_add hpos_sum hoff_le0).trans (by linarith))
            (inv_nonneg.mpr hn_pos.le)
      _ = Real.log 2 / 2 + (n : ℝ)⁻¹ + 2 * (2 : ℝ)⁻¹ ^ n * Real.log 2 := by
          field_simp [hn_pos.ne']; ring
  · have hent_log : pmfShannonEntropyReal P ≤ (n : ℝ) * Real.log 2 := by
      calc pmfShannonEntropyReal P ≤ Real.log (Fintype.card (Fin n → Bool)) :=
            pmfShannonEntropyReal_le_log_card P
        _ = (n : ℝ) * Real.log 2 := by simp [Real.log_pow]
    have hS_ge2 : 2 ≤ S.card := by
      by_contra hlt
      have hcard1 : S.card ≤ 1 := by omega
      have h2pow : 2 ≤ 2 ^ n :=
        (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hn1)
      have hsq : S.card ^ 2 ≤ 1 := by nlinarith
      exact hcard (hsq.trans (by omega))
    have hoff_neg := uiCounter_heavy_tail_le hn2 P (S := S) rfl hS_ge2
    have htotal : (n : ℝ)⁻¹ * _ ≤ Real.log 2 - (2 : ℝ) ^ n / (2 * n * (n + 2)) :=
      (mul_le_mul_of_nonneg_left (add_le_add (hpos_sum.trans hent_log) hoff_neg)
        (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne']; ring)
    have hbig : (2 : ℝ) ≤ (2 : ℝ) ^ n / (2 * n * (n + 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith [two_pow_ge_four_mul hn]
    have hrhs_pos : 0 ≤ Real.log 2 / 2 + (n : ℝ)⁻¹ + 2 * (2 : ℝ)⁻¹ ^ n * Real.log 2 := by
      have := log_two_pos; positivity
    linarith [log_two_lt_one, htotal, hbig, hrhs_pos]

/-- Explicit counterexample (Proposition 1 and Corollary 1 without uniform
integrability): there exist a binary channel sequence `W` and metric sequence `q` with
`0 < q n x y ≤ 1` and `Real.log 2 ≤ mismatchCapacity W q`, yet every input distribution sequence
`P` satisfies `liminf (1/n) E[i_{q^n}] ≤ Real.log 2 / 2`, refuting the expectation upper bound
when uniform integrability is omitted. -/
theorem corExp_without_ui_false :
    ∃ (W : ChannelSeq Bool (Bool × Bool)) (q : MetricSeq Bool (Bool × Bool)),
      (∀ n x y, 0 < q n x y) ∧ (∀ n x y, q n x y ≤ 1) ∧
      (Real.log 2 : EReal) ≤ mismatchCapacity W q ∧
      (∀ P : InputDistSeq Bool,
        Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          ∑' z, (channelJointPMF (P n) (W n) z).toReal *
            (mismatchedInfoDensity (P n) (q n) z.1 z.2).toReal) atTop ≤ Real.log 2 / 2) ∧
      ¬ (mismatchCapacity W q ≤
        ⨆ P : InputDistSeq Bool, ((Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          ∑' z, (channelJointPMF (P n) (W n) z).toReal *
            (mismatchedInfoDensity (P n) (q n) z.1 z.2).toReal) atTop : ℝ) : EReal)) := by
  refine ⟨uiCounterChannel, uiCounterMetric, uiCounterMetric_pos, uiCounterMetric_le_one,
    uiCounter_capacity_ge_log_two, ?_⟩
  have hliminf : ∀ P : InputDistSeq Bool,
      Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑' z, (channelJointPMF (P n) (uiCounterChannel n) z).toReal *
          (mismatchedInfoDensity (P n) (uiCounterMetric n) z.1 z.2).toReal) atTop ≤
        Real.log 2 / 2 := fun P ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have herr0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + 2 * (2 : ℝ)⁻¹ ^ n * Real.log 2)
        atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
        ((tendsto_const_nhds.mul hp).mul tendsto_const_nhds)
    have hev_err : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ + 2 * (2 : ℝ)⁻¹ ^ n * Real.log 2 ≤ ε :=
      Filter.Eventually.mono ((tendsto_order.1 herr0).2 ε hε)
        fun (n : ℕ) (hn : (n : ℝ)⁻¹ + 2 * (2 : ℝ)⁻¹ ^ n * Real.log 2 < ε) ↦ hn.le
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ *
        ∑' z, (channelJointPMF (P n) (uiCounterChannel n) z).toReal *
          (mismatchedInfoDensity (P n) (uiCounterMetric n) z.1 z.2).toReal ≤
        Real.log 2 / 2 + ε :=
      Filter.Eventually.mono (Filter.Eventually.and (eventually_ge_atTop 10) hev_err)
        fun n ⟨hn, herr⟩ ↦ (uiCounter_expectation_le hn (P n)).trans (by linarith)
    have := log_two_pos
    exact liminf_real_le_of_eventually_le (by positivity) hev
  refine ⟨hliminf, fun hle ↦ ?_⟩
  have hsup : (⨆ P : InputDistSeq Bool, ((Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑' z, (channelJointPMF (P n) (uiCounterChannel n) z).toReal *
        (mismatchedInfoDensity (P n) (uiCounterMetric n) z.1 z.2).toReal) atTop : ℝ) : EReal)) ≤
      (Real.log 2 / 2 : EReal) := iSup_le fun P ↦ EReal.coe_le_coe_iff.mpr (hliminf P)
  have hcmp' := EReal.coe_le_coe_iff.mp (uiCounter_capacity_ge_log_two.trans (hle.trans hsup))
  linarith [log_two_pos]

end CorExpWithoutUI

end Papers.arxiv_2604_17964
