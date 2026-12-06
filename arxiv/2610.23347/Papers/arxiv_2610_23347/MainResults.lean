module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23347.DeltaBound
public import Papers.arxiv_2610_23347.Witness

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Section 3: Main Theorems and Remarks

Formalization of Section 3 (`\label{sec:main}`, lines 196–256) and Remark 4.1
(`\label{rem:rate-lost}`, lines 432–450) of Carles Rovira,
*"Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence is
preserved"* (`arXiv:2610.23347`):

1. **Theorem 3.1 (`\label{thm:main-bound}`, `theorem_main_bound` and
   `theorem_main_bound_of_approx`)**: for every `λ > 0` and `q > 0`, there exist `C > 0` and `n₀`
   such that for all `n ≥ n₀`,
   `P(max_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > C √(log n) ((log n)^{5/2} / √n + n^{-λ/2}))
   ≤ n^{-q}`, proved under `IsUniformTransportApprox` (`theorem_main_bound`), unconditionally from
   any Brownian sheet on a measure-preserving extension (`exists_main_bound_of_isBrownianSheet`),
   and conditionally under **(H1)–(H3)** alone (`theorem_main_bound_of_approx`, Remark 4.1).
2. **Theorem 3.2 (`\label{thm:main-rate}`, `theorem_main_rate` and
   `theorem_main_rate_of_approx`)**: for any `λ ≥ 1`:
   - (`theorem_main_rate_tail`) for every `q > 0`, there exist `α > 0` and `n₀` such that for all
     `n ≥ n₀`, `P(max_{[0, 1]^2} |W_n - W| > α n^{-1/2} (log n)^3) ≤ n^{-q}`;
   - (`theorem_main_rate_ae_isBigO`) almost surely,
     `max_{[0, 1]^2} |W_n - W| = O(n^{-1/2} (log n)^3)` (proved via Borel–Cantelli at `q = 2`);
   - (`theorem_main_rate_ae_tendsto`) almost surely, `max_{[0, 1]^2} |W_n - W| → 0` as `n → ∞`.
   Also proved directly from any Brownian sheet (`exists_main_rate_of_isBrownianSheet`) via the
   Skorohod uniform transport construction.
3. **Remark 3.1 (`\label{rem:rate-comparison}`, `rate_comparison_isLittleO`)**: the rate
   `n^{-1/2} (log n)^3` is `o(n^{-β})` for every `β < 1 / 2` (in particular every `β < 1 / 10`).
4. **Joint non-vacuity and Remark 4.1 (`\label{rem:rate-lost}`,
   `exists_witness_satisfying_main_theorems`)**: for every `λ ≥ 1` (well outside `(0, 1 / 5)`),
   there exists a genuine non-trivial Brownian sheet (`Var[W(1, 1); P] = 1`) together with a
   genuine Skorohod uniform transport approximation (`IsUniformTransportApprox`) satisfying all
   conclusions of Theorems 3.1 and 3.2.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Theorem 3.1 (`\label{thm:main-bound}`) -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Theorem 3.1, conditional `(H1)–(H3)` form (`\label{thm:main-bound}` and Remark 4.1
`\label{rem:rate-lost}`)**: for every `λ > 0` and `q > 0`, assuming only `(H1)–(H3)`
(`IsOneParamTransportApprox`), there exist constants `C > 0` and `n₀` such that for all `n ≥ n₀`,
`P(sup_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > C √(log n) ((log n)^{5/2} / √n + n^{-λ/2}))
≤ n^{-q}`. -/
theorem theorem_main_bound_of_approx {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam q : ℝ} (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀,
      P.real {ω | C * Real.sqrt (Real.log (n : ℝ)) *
          ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
          unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
        (n : ℝ) ^ (-q) := by
  have := hW.isProbabilityMeasure
  obtain ⟨CΔ, nΔ, hCΔ_pos, _, hΔ13⟩ := prob_max_boundaryError_gt_le_thirteen hW h hlam hq
  set m := ∫ ω', unitSquareSupAbs W ω' ∂P
  have hm_nonneg : 0 ≤ m := hW.integral_unitSquareSupAbs_nonneg
  let CZ : ℝ := m + Real.sqrt (2 * (q + lam + 1)) + 1
  have hCZ_pos : 0 < CZ := by
    have : 0 ≤ Real.sqrt (2 * (q + lam + 1)) := Real.sqrt_nonneg _
    dsimp only [CZ]
    linarith
  let C : ℝ := max CΔ (2 * CZ)
  have hC_pos : 0 < C := lt_of_lt_of_le hCΔ_pos (le_max_left _ _)
  let n₀ : ℕ := max nΔ 17
  refine ⟨C, n₀, hC_pos, fun n hn ↦ ?_⟩
  have hn_nΔ : nΔ ≤ n := le_trans (le_max_left _ _) hn
  have hn17 : 17 ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_log_natCast hn3
  have hsqrt_log_ge : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hlog_ge
  set L := stripCount lam n
  set I := Finset.Icc 0 L
  have hI : I.Nonempty := nonempty_Icc_zero_stripCount lam n
  set EΔ : Set Ω := {ω | CΔ * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) <
    I.sup' hI (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω)}
  set EZ : Set Ω := {ω | CZ * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) <
    I.sup' hI (fun l ↦ stripOscillation W lam n l ω)}
  have hEΔ : P.real EΔ ≤ 13 * (n : ℝ) ^ (-q - 1) := hΔ13 n hn_nΔ
  have hEZ : P.real EZ ≤ 4 * (n : ℝ) ^ (-q - 1) := by
    have hZ_sub : EZ ⊆ {ω | (n : ℝ) ^ (-(lam / 2)) *
        (m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ))) <
        I.sup' hI (fun l ↦ stripOscillation W lam n l ω)} := by
      intro ω hω
      have hmul : m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ)) ≤
          CZ * Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.sqrt_mul (by positivity)]
        have h1 : m ≤ m * Real.sqrt (Real.log (n : ℝ)) :=
          le_mul_of_one_le_right hm_nonneg hsqrt_log_ge
        have h2 : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
        dsimp only [CZ]
        nlinarith
      have hle : (n : ℝ) ^ (-(lam / 2)) *
          (m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ))) ≤
          CZ * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) := by
        calc (n : ℝ) ^ (-(lam / 2)) *
              (m + Real.sqrt (2 * (q + lam + 1) * Real.log (n : ℝ)))
            ≤ (n : ℝ) ^ (-(lam / 2)) * (CZ * Real.sqrt (Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = CZ * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) := by ring
      exact hle.trans_lt hω
    exact (measureReal_mono hZ_sub (measure_ne_top P _)).trans
      (hW.prob_max_stripOscillation_gt_le_four hlam hq hn2)
  have hsub : {ω | C * Real.sqrt (Real.log (n : ℝ)) *
      ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
      unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ⊆
      EΔ ∪ EZ := by
    intro ω hω
    by_contra hnot
    have hnΔ : ¬ CΔ * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) <
        I.sup' hI (fun l ↦ unitIntervalSupAbs (boundaryError W wtWn lam n l) ω) :=
      fun hlt ↦ hnot (Or.inl hlt)
    have hnZ : ¬ CZ * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) <
        I.sup' hI (fun l ↦ stripOscillation W lam n l ω) :=
      fun hlt ↦ hnot (Or.inr hlt)
    have hΔ_le := not_lt.mp hnΔ
    have hZ_le := not_lt.mp hnZ
    have hred := hW.unitSquareSupAbs_sheetApprox_sub_le h hn_pos_nat ω
    have hterm1 : CΔ * oneParamRate n * Real.sqrt (Real.log (n : ℝ)) ≤
        C * Real.sqrt (Real.log (n : ℝ)) *
          ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by
      rw [← oneParamRate_eq_div_sqrt]
      have h1 : CΔ ≤ C := le_max_left _ _
      have h2 : 0 ≤ oneParamRate n * Real.sqrt (Real.log (n : ℝ)) :=
        mul_nonneg (oneParamRate_pos hn2).le (Real.sqrt_nonneg _)
      calc CΔ * oneParamRate n * Real.sqrt (Real.log (n : ℝ))
          = CΔ * (oneParamRate n * Real.sqrt (Real.log (n : ℝ))) := by ring
        _ ≤ C * (oneParamRate n * Real.sqrt (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = C * Real.sqrt (Real.log (n : ℝ)) * oneParamRate n := by ring
    have hterm2 : 2 * (CZ * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ))) ≤
        C * Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) ^ (-(lam / 2)) := by
      have h1 : 2 * CZ ≤ C := le_max_right _ _
      have h2 : 0 ≤ (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)) := by positivity
      calc 2 * (CZ * (n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ)))
          = (2 * CZ) * ((n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ))) := by ring
        _ ≤ C * ((n : ℝ) ^ (-(lam / 2)) * Real.sqrt (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = C * Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) ^ (-(lam / 2)) := by ring
    have hbound : unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω ≤
        C * Real.sqrt (Real.log (n : ℝ)) *
          ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) := by
      rw [mul_add]
      linarith
    exact not_lt_of_ge hbound hω
  have h17le : 17 * (n : ℝ) ^ (-q - 1) ≤ (n : ℝ) ^ (-q) := by
    have hsplit : (n : ℝ) ^ (-q - 1) = (n : ℝ) ^ (-q) * (n : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    rw [hsplit]
    have hdiv : 17 * (n : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hn_pos, one_mul]
      exact_mod_cast hn17
    calc 17 * ((n : ℝ) ^ (-q) * (n : ℝ)⁻¹)
        = (n : ℝ) ^ (-q) * (17 * (n : ℝ)⁻¹) := by ring
      _ ≤ (n : ℝ) ^ (-q) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (n : ℝ) ^ (-q) := mul_one _
  calc P.real {ω | C * Real.sqrt (Real.log (n : ℝ)) *
          ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
          unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω}
      ≤ P.real (EΔ ∪ EZ) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real EΔ + P.real EZ := measureReal_union_le _ _
    _ ≤ 13 * (n : ℝ) ^ (-q - 1) + 4 * (n : ℝ) ^ (-q - 1) := add_le_add hEΔ hEZ
    _ = 17 * (n : ℝ) ^ (-q - 1) := by ring
    _ ≤ (n : ℝ) ^ (-q) := h17le

/-- **Theorem 3.1 (`\label{thm:main-bound}`, Section 3, lines 202–211)**:
for every `λ > 0`, every `q > 0`, and any uniform transport approximation `wtWn` satisfying
`IsUniformTransportApprox` (genuine `HasUniformTransportLaw` strips plus `(H1)–(H3)`), there exist
constants `C > 0` and `n₀` such that for all `n ≥ n₀`,
`P(sup_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > C √(log n) ((log n)^{5/2} / √n + n^{-λ/2}))
≤ n^{-q}`. -/
theorem theorem_main_bound {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam q : ℝ} (hW : IsBrownianSheet W P) (h : IsUniformTransportApprox W wtWn lam P)
    (hlam : 0 < lam) (hq : 0 < q) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀,
      P.real {ω | C * Real.sqrt (Real.log (n : ℝ)) *
          ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
          unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
        (n : ℝ) ^ (-q) :=
  theorem_main_bound_of_approx hW h.toIsOneParamTransportApprox hlam hq

/-! ### 2. Theorem 3.2 (`\label{thm:main-rate}`) -/

private lemma sqrt_log_mul_rpow_five_halves {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (Real.log (n : ℝ)) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_natCast hn)
  have hlog3 : Real.sqrt (Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) =
      (Real.log (n : ℝ)) ^ (3 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog_pos,
      show (1 / 2 : ℝ) + (5 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hsqrt_n : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  calc Real.sqrt (Real.log (n : ℝ)) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ))
      = (Real.sqrt (n : ℝ))⁻¹ *
          (Real.sqrt (Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ (5 / 2 : ℝ)) := by ring
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ) := by rw [hsqrt_n, hlog3]

/-- **Theorem 3.2, tail bound under `(H1)–(H3)` (`\label{thm:main-rate}`, Remark 4.1)**:
for any `λ ≥ 1`, every `q > 0`, and any `IsOneParamTransportApprox`, there exist `α > 0` and `n₀`
such that for all `n ≥ n₀`,
`P(sup_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > α n^{-1/2} (log n)^3) ≤ n^{-q}`. -/
theorem theorem_main_rate_tail_of_approx {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam q : ℝ} (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 1 ≤ lam) (hq : 0 < q) :
    ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧ ∀ n ≥ n₀,
      P.real {ω | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
          unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
        (n : ℝ) ^ (-q) := by
  have := hW.isProbabilityMeasure
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨C, n₁, hC_pos, hbound⟩ := theorem_main_bound_of_approx hW h hlam_pos hq
  refine ⟨2 * C, max n₁ 3, by positivity, fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := one_le_log_natCast hn3
  have hlam_le_rn : (n : ℝ) ^ (-(lam / 2)) ≤
      (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
    have h1 : (n : ℝ) ^ (-(lam / 2)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, ← one_div]
    have h3 : 1 ≤ (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hlog_ge1 (by norm_num)
    calc (n : ℝ) ^ (-(lam / 2))
        ≤ 1 / Real.sqrt (n : ℝ) := h1.trans_eq h2
      _ ≤ (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hthresh : C * Real.sqrt (Real.log (n : ℝ)) *
      ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) ≤
      (2 * C) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) := by
    have hsqrt_nonneg : 0 ≤ C * Real.sqrt (Real.log (n : ℝ)) := by positivity
    calc C * Real.sqrt (Real.log (n : ℝ)) *
          ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2)))
        ≤ C * Real.sqrt (Real.log (n : ℝ)) *
            (2 * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hsqrt_nonneg
      _ = (2 * C) * (Real.sqrt (Real.log (n : ℝ)) *
            ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ))) := by ring
      _ = (2 * C) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) := by
          rw [sqrt_log_mul_rpow_five_halves hn3]
  have hsub : {ω | (2 * C) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
      unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ⊆
      {ω | C * Real.sqrt (Real.log (n : ℝ)) *
        ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
        unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} :=
    fun _ hω ↦ hthresh.trans_lt hω
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hbound n hn1)

/-- **Theorem 3.2, tail bound (`\label{thm:main-rate}`, Section 3, lines 215–220)**:
for any `λ ≥ 1`, every `q > 0`, and any `IsUniformTransportApprox`, there exist `α > 0` and
`n₀` such that for all `n ≥ n₀`,
`P(sup_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > α n^{-1/2} (log n)^3) ≤ n^{-q}`. -/
theorem theorem_main_rate_tail {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam q : ℝ} (hW : IsBrownianSheet W P) (h : IsUniformTransportApprox W wtWn lam P)
    (hlam : 1 ≤ lam) (hq : 0 < q) :
    ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧ ∀ n ≥ n₀,
      P.real {ω | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
          unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
        (n : ℝ) ^ (-q) :=
  theorem_main_rate_tail_of_approx hW h.toIsOneParamTransportApprox hlam hq

/-- **Theorem 3.2, almost sure `O(n^{-1/2} (log n)^3)` bound under `(H1)–(H3)`
(`\label{thm:main-rate}`, Remark 4.1)**: for any `λ ≥ 1`, by Borel–Cantelli applied at `q = 2`,
`max_{[0, 1]^2} |W_n - W| = O(n^{-1/2} (log n)^3)` almost surely. -/
theorem theorem_main_rate_ae_isBigO_of_approx {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ} (hW : IsBrownianSheet W P)
    (h : IsOneParamTransportApprox W wtWn lam P) (hlam : 1 ≤ lam) :
    ∀ᵐ ω ∂P,
      (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨α, n₀, hα_pos, htail⟩ := theorem_main_rate_tail_of_approx hW h hlam (q := 2) (by norm_num)
  let A : ℕ → Set Ω := fun n ↦
    {ω | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
      unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω}
  have hsum_ne_top : ∑' n : ℕ, P (A n) ≠ ∞ := by
    let b : ℕ → ℝ := fun n ↦ if n < n₀ then 1 else ((n : ℝ) ^ (2 : ℕ))⁻¹
    have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦ by
      dsimp only [b]
      split_ifs <;> positivity
    have hb_summable : Summable b := by
      have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
        Real.summable_nat_pow_inv.mpr one_lt_two
      have hdom : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ +
          if n < n₀ then (1 : ℝ) else 0) :=
        hbase.add (summable_of_ne_finset_zero (s := Finset.range n₀) fun n hn ↦ by
          have : ¬ n < n₀ := by simpa [Finset.mem_range] using hn
          simp [this])
      refine Summable.of_nonneg_of_le hb_nonneg (fun n ↦ ?_) hdom
      dsimp only [b]
      split_ifs <;> linarith [show (0 : ℝ) ≤ ((n : ℝ) ^ (2 : ℕ))⁻¹ by positivity]
    have hP_le : ∀ n, P (A n) ≤ ENNReal.ofReal (b n) := fun n ↦ by
      by_cases hlt : n < n₀
      · simp only [b, hlt, ↓reduceIte, ENNReal.ofReal_one]
        exact prob_le_one
      · have hge : n₀ ≤ n := not_lt.mp hlt
        simp only [b, hlt, ↓reduceIte]
        have hEq : P (A n) = ENNReal.ofReal (P.real (A n)) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        rw [hEq]
        refine ENNReal.ofReal_le_ofReal ?_
        have ht := htail n hge
        have hpow : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
          rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
        rwa [hpow] at ht
    have hlt : ∑' n : ℕ, P (A n) < ∞ :=
      calc ∑' n : ℕ, P (A n)
          ≤ ∑' n : ℕ, ENNReal.ofReal (b n) := tsum_le_tsum hP_le
        _ = ENNReal.ofReal (∑' n : ℕ, b n) :=
            (ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_summable).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    exact hlt.ne
  have hbc : P (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
    have hmem : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by
      rw [ae_iff]
      simpa using hbc
    filter_upwards [hmem] with ω hω
    have hnot : ¬ ∃ᶠ n in atTop, ω ∈ A n := by
      intro hfreq
      exact hω (Filter.mem_limsup_iff_frequently_mem.mpr hfreq)
    exact Filter.not_frequently.mp hnot
  filter_upwards [hae] with ω hω
  rw [Asymptotics.isBigO_iff]
  refine ⟨α, ?_⟩
  filter_upwards [hω, Filter.eventually_ge_atTop 2] with n hnA hn2
  have hle : unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω ≤
      α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) :=
    not_lt.mp hnA
  have hcont : Continuous (fun p ↦ sheetApprox wtWn lam n p ω - W p ω) :=
    (h.continuous_sheetApprox (by omega) ω).sub (hW.continuous ω)
  have hsup_nonneg : 0 ≤ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω :=
    unitSquareSupAbs_nonneg hcont
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hrate_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg, abs_of_nonneg hrate_nonneg]
  exact hle

/-- **Theorem 3.2, almost sure `O(n^{-1/2} (log n)^3)` bound (`\label{thm:main-rate}`, lines
221 and 230–238)**: for any `λ ≥ 1` and `IsUniformTransportApprox`,
`max_{[0, 1]^2} |W_n - W| = O(n^{-1/2} (log n)^3)` almost surely. -/
theorem theorem_main_rate_ae_isBigO {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam : ℝ} (hW : IsBrownianSheet W P) (h : IsUniformTransportApprox W wtWn lam P)
    (hlam : 1 ≤ lam) :
    ∀ᵐ ω ∂P,
      (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) :=
  theorem_main_rate_ae_isBigO_of_approx hW h.toIsOneParamTransportApprox hlam

/-- The rate `n^{-1/2} (log n)^3` tends to `0` as `n → ∞`, and more generally
`(n^{-1/2} (log n)^3) / n^{-β} → 0` for every `β < 1 / 2` (Remark 3.1, lines 240–245). -/
theorem tendsto_rate_div_rpow_neg {β : ℝ} (hβ : β < 1 / 2) :
    Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) / (n : ℝ) ^ (-β))
      atTop (𝓝 0) := by
  have hδ : 0 < (1 / 2 - β) / 3 := by linarith
  have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ ((1 / 2 - β) / 3)) :=
    isLittleO_log_rpow_atTop hδ
  have hlog_tendsto : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 / 2 - β) / 3)) atTop (𝓝 0) :=
    hlog_o.tendsto_div_nhds_zero
  have hcube : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ ((1 / 2 - β) / 3)) ^ (3 : ℕ))
      atTop (𝓝 (0 ^ (3 : ℕ))) :=
    hlog_tendsto.pow 3
  rw [zero_pow (by norm_num)] at hcube
  have hnat : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ ((1 / 2 - β) / 3)) ^ (3 : ℕ))
      atTop (𝓝 0) :=
    hcube.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 2 - β) / 3)) 3,
    ← Real.rpow_mul hn_pos.le, show (1 / 2 - β) / 3 * (3 : ℕ) = 1 / 2 - β by push_cast; ring]
  have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) / (n : ℝ) ^ (-β) = ((n : ℝ) ^ (1 / 2 - β))⁻¹ := by
    rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1; ring
  calc (Real.log (n : ℝ)) ^ (3 : ℕ) / (n : ℝ) ^ (1 / 2 - β)
      = ((n : ℝ) ^ (1 / 2 - β))⁻¹ * (Real.log (n : ℝ)) ^ (3 : ℕ) := by rw [div_eq_inv_mul]
    _ = ((n : ℝ) ^ (-(1 / 2 : ℝ)) / (n : ℝ) ^ (-β)) * (Real.log (n : ℝ)) ^ (3 : ℕ) := by rw [hpow]
    _ = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) / (n : ℝ) ^ (-β) := by
        rw [div_mul_eq_mul_div]

/-- The rate `n^{-1/2} (log n)^3` converges to `0` as `n → ∞`. -/
theorem tendsto_main_rate_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ))
      atTop (𝓝 0) := by
  have h := tendsto_rate_div_rpow_neg (β := 0) (by norm_num)
  simpa using h

/-- **Theorem 3.2, almost sure uniform convergence under `(H1)–(H3)` (`\label{thm:main-rate}`,
Remark 4.1)**: for any `λ ≥ 1`, `max_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| → 0` almost
surely as `n → ∞`. -/
theorem theorem_main_rate_ae_tendsto_of_approx {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ} (hW : IsBrownianSheet W P)
    (h : IsOneParamTransportApprox W wtWn lam P) (hlam : 1 ≤ lam) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω)
        atTop (𝓝 0) := by
  filter_upwards [theorem_main_rate_ae_isBigO_of_approx hW h hlam] with ω hO
  exact hO.trans_tendsto tendsto_main_rate_zero

/-- **Theorem 3.2, almost sure uniform convergence (`\label{thm:main-rate}`, line 222)**:
for any `λ ≥ 1` and `IsUniformTransportApprox`,
`max_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| → 0` almost surely as `n → ∞`. -/
theorem theorem_main_rate_ae_tendsto {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam : ℝ} (hW : IsBrownianSheet W P) (h : IsUniformTransportApprox W wtWn lam P)
    (hlam : 1 ≤ lam) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω)
        atTop (𝓝 0) :=
  theorem_main_rate_ae_tendsto_of_approx hW h.toIsOneParamTransportApprox hlam

/-- **Theorem 3.2 under `(H1)–(H3)` (`\label{thm:main-rate}`, Remark 4.1)**:
for any `λ ≥ 1` and any `IsOneParamTransportApprox`:
1. for every `q > 0` there exist `α > 0` and `n₀` such that for all `n ≥ n₀`,
   `P(max_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > α n^{-1/2} (log n)^3) ≤ n^{-q}`;
2. `max_{[0, 1]^2} |W_n - W| = O(n^{-1/2} (log n)^3)` almost surely;
3. `max_{[0, 1]^2} |W_n - W| → 0` almost surely. -/
theorem theorem_main_rate_of_approx {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam : ℝ} (hW : IsBrownianSheet W P) (h : IsOneParamTransportApprox W wtWn lam P)
    (hlam : 1 ≤ lam) :
    (∀ q : ℝ, 0 < q →
      ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧ ∀ n ≥ n₀,
        P.real {ω | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
            unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
          (n : ℝ) ^ (-q)) ∧
    (∀ᵐ ω ∂P,
      (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ))) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω)
        atTop (𝓝 0)) :=
  ⟨fun _ hq ↦ theorem_main_rate_tail_of_approx hW h hlam hq,
   theorem_main_rate_ae_isBigO_of_approx hW h hlam,
   theorem_main_rate_ae_tendsto_of_approx hW h hlam⟩

/-- **Theorem 3.2 (`\label{thm:main-rate}`, Section 3, lines 215–223)**:
for any `λ ≥ 1` and any `IsUniformTransportApprox`:
1. for every `q > 0` there exist `α > 0` and `n₀` such that for all `n ≥ n₀`,
   `P(max_{(s, t) ∈ [0, 1]^2} |W_n(s, t) - W(s, t)| > α n^{-1/2} (log n)^3) ≤ n^{-q}`;
2. `max_{[0, 1]^2} |W_n - W| = O(n^{-1/2} (log n)^3)` almost surely;
3. `max_{[0, 1]^2} |W_n - W| → 0` almost surely (almost sure uniform convergence on `[0, 1]^2`). -/
theorem theorem_main_rate {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} {wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    {lam : ℝ} (hW : IsBrownianSheet W P) (h : IsUniformTransportApprox W wtWn lam P)
    (hlam : 1 ≤ lam) :
    (∀ q : ℝ, 0 < q →
      ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧ ∀ n ≥ n₀,
        P.real {ω | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
            unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
          (n : ℝ) ^ (-q)) ∧
    (∀ᵐ ω ∂P,
      (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ))) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω)
        atTop (𝓝 0)) :=
  theorem_main_rate_of_approx hW h.toIsOneParamTransportApprox hlam

end MainTheorems

/-! ### 3. Unconditional Realization from Any Brownian Sheet -/

section RealizationFromBrownianSheet

universe u

/-- **Unconditional Theorem 3.1 from any Brownian sheet**: given any Brownian sheet `W` on `(Ω, P)`
and any `λ > 0`, adjoining independent `Exp(2 n^2)` stopping clocks realizes a measure-preserving
extension `(Ω', P', proj)` carrying `wtWn` satisfying `IsUniformTransportApprox` (including
`HasUniformTransportLaw` and `(H1)–(H3)`) together with the concentration bound of Theorem 3.1 for
every `q > 0`. -/
theorem exists_main_bound_of_isBrownianSheet {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (proj : Ω' → Ω)
      (wtWn : ℕ → ℕ → ℝ≥0 → Ω' → ℝ),
      MeasurePreserving proj P' P ∧
      IsBrownianSheet (fun p ω' ↦ W p (proj ω')) P' ∧
      IsUniformTransportApprox (fun p ω' ↦ W p (proj ω')) wtWn lam P' ∧
      ∀ q : ℝ, 0 < q →
        ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀,
          P'.real {ω' | C * Real.sqrt (Real.log (n : ℝ)) *
              ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
              unitSquareSupAbs
                (fun p ω'' ↦ sheetApprox wtWn lam n p ω'' - W p (proj ω'')) ω'} ≤
            (n : ℝ) ^ (-q) := by
  obtain ⟨Ω', _, P', proj, wtWn, hproj, hW', happrox⟩ :=
    exists_isUniformTransportApprox_of_isBrownianSheet hW hlam
  exact ⟨Ω', inferInstance, P', proj, wtWn, hproj, hW', happrox,
    fun _ hq ↦ theorem_main_bound hW' happrox hlam hq⟩

/-- **Unconditional Theorem 3.2 from any Brownian sheet**: given any Brownian sheet `W` on `(Ω, P)`
and any `λ ≥ 1`, adjoining independent `Exp(2 n^2)` stopping clocks realizes a measure-preserving
extension `(Ω', P', proj)` carrying `wtWn` satisfying `IsUniformTransportApprox` (`(H1)–(H3)` and
`HasUniformTransportLaw`) together with all three conclusions of Theorem 3.2. -/
theorem exists_main_rate_of_isBrownianSheet {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hW : IsBrownianSheet W P) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (proj : Ω' → Ω)
      (wtWn : ℕ → ℕ → ℝ≥0 → Ω' → ℝ),
      MeasurePreserving proj P' P ∧
      IsBrownianSheet (fun p ω' ↦ W p (proj ω')) P' ∧
      IsUniformTransportApprox (fun p ω' ↦ W p (proj ω')) wtWn lam P' ∧
      (∀ q : ℝ, 0 < q →
        ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧ ∀ n ≥ n₀,
          P'.real {ω' | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
              unitSquareSupAbs
                (fun p ω'' ↦ sheetApprox wtWn lam n p ω'' - W p (proj ω'')) ω'} ≤
            (n : ℝ) ^ (-q)) ∧
      (∀ᵐ ω' ∂P',
        (fun n : ℕ ↦
            unitSquareSupAbs
              (fun p ω'' ↦ sheetApprox wtWn lam n p ω'' - W p (proj ω'')) ω') =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ))) ∧
      (∀ᵐ ω' ∂P',
        Tendsto
          (fun n : ℕ ↦
            unitSquareSupAbs
              (fun p ω'' ↦ sheetApprox wtWn lam n p ω'' - W p (proj ω'')) ω')
          atTop (𝓝 0)) := by
  obtain ⟨Ω', _, P', proj, wtWn, hproj, hW', happrox⟩ :=
    exists_isUniformTransportApprox_of_isBrownianSheet hW (lt_of_lt_of_le zero_lt_one hlam)
  obtain ⟨htail, hO, hto⟩ := theorem_main_rate hW' happrox hlam
  exact ⟨Ω', inferInstance, P', proj, wtWn, hproj, hW', happrox, htail, hO, hto⟩

end RealizationFromBrownianSheet

/-! ### 4. Remark 3.1 (`\label{rem:rate-comparison}`) and Joint Non-Vacuity (Remark 4.1) -/

/-- **Remark 3.1 (`\label{rem:rate-comparison}`, Section 3, lines 240–245)**:
the preserved rate `n^{-1/2} (log n)^3` of Theorem 3.2 is strictly faster (`o(n^{-β})`) than every
polynomial rate `n^{-β}` with `β < 1 / 2`, and in particular every rate `β < 1 / 10` from
Rovira (2020). -/
theorem rate_comparison_isLittleO {β : ℝ} (hβ : β < 1 / 2) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-β)) :=
  Asymptotics.isLittleO_of_tendsto'
    (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact absurd hzero (Real.rpow_pos_of_pos hn_pos (-β)).ne')
    (tendsto_rate_div_rpow_neg hβ)

/-- **Joint non-vacuity and Remark 4.1 (`\label{rem:rate-lost}`, Section 4, lines 432–450)**:
for every `λ ≥ 1` (in particular outside the former `(0, 1 / 5)` restriction), there exist a
probability space `(Ω, P)`, a genuine non-trivial Brownian sheet `W` (`Var[W(1, 1); P] = 1`), and
a genuine Skorohod uniform transport approximation family `wtWn` satisfying
`IsUniformTransportApprox W wtWn lam P` (both `(H1)–(H3)` and `HasUniformTransportLaw`), so that
all conclusions of Theorem 3.1 and Theorem 3.2 hold non-vacuously. -/
theorem exists_witness_satisfying_main_theorems {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ),
      IsBrownianSheet W P ∧
      Var[W (1, 1); P] = 1 ∧
      IsUniformTransportApprox W wtWn lam P ∧
      (∀ q : ℝ, 0 < q →
        ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀,
          P.real {ω | C * Real.sqrt (Real.log (n : ℝ)) *
              ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) + (n : ℝ) ^ (-(lam / 2))) <
              unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
            (n : ℝ) ^ (-q)) ∧
      (∀ q : ℝ, 0 < q →
        ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧ ∀ n ≥ n₀,
          P.real {ω | α * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ)) <
              unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω} ≤
            (n : ℝ) ^ (-q)) ∧
      (∀ᵐ ω ∂P,
        (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω)
          =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (3 : ℕ))) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ unitSquareSupAbs (fun p ω' ↦ sheetApprox wtWn lam n p ω' - W p ω') ω)
          atTop (𝓝 0)) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  obtain ⟨Ω, _, P, W, wtWn, hW, hvar, h⟩ :=
    exists_isBrownianSheet_and_isUniformTransportApprox hlam_pos
  obtain ⟨htail, hO, hto⟩ := theorem_main_rate hW h hlam
  exact ⟨Ω, inferInstance, P, W, wtWn, hW, hvar, h,
    fun _ hq ↦ theorem_main_bound hW h hlam_pos hq, htail, hO, hto⟩

end Papers.arxiv_2610_23347
