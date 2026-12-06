module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.ModerateColdBins

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moderate-to-Cold Regime Analysis and Proposition 8 (Section 5.2, Lemmas 14–15 & Section 3)

This module formalizes the second half of Section 5.2 (`52_REM_moderate_proof_body.tex`, lines
712–1849) and Section 3 Proposition 8 (`3_REM_results.tex`, lines 168–180) of arXiv:2607.04047
under standard Lean axioms:

1. **Deterministic Laplace-maximum sandwiches**: `remLowerSum_sandwich_half_beta_sq`,
   `remLowerSum_sandwich_cold`, `abs_log_remTruncMinus_sub_half_beta_sq_le`, and
   `abs_log_remTruncMinus_sub_cold_le` giving non-asymptotic two-sided bounds on
   $\log I_-$ on the empirical concentration event $A_\epsilon$ via the $(2K + 1)$-term Laplace
   maximum sandwich on $I_-^\#$.
2. **Lemma 14 (`lem:I:minus:beta:smaller`)**: `lem_I_minus_beta_smaller` for $\beta \in (0, x_0]$.
3. **Lemma 15 (`lem:I:minus:beta:larger`)**: `lem_I_minus_beta_larger` for $\beta > x_0$.
4. **Proposition 8 (`prop:moderate:cold`)**: `prop_moderate_cold` and `prop_moderate_cold_ge`
   with universal constants $C, c > 0$ independent of the scaling parameters, the lower bound
   $\beta_0$, the probability space, and $\epsilon \in (0, 1)$.

## Source correspondence & errata

* Lemma 14: `52_REM_moderate_proof_body.tex:714-1128`; Lemma 15: `:1134-1591`;
  Proposition 8: `3_REM_results.tex:168-180` and `52_REM_moderate_proof_body.tex:1597-1848`.
* Source discrepancies: None (both Lemma 14 and Lemma 15 hold verbatim via the elementary $(2K +
  1)$-term
  Laplace maximum sandwich on $I_-^\#$ without requiring $\Delta_\# = o(1)$ at exact bin ties).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. Deterministic Laplace-Maximum Sandwich for `remLowerSum` and `log (remTruncMinus ...)` -/

section LaplaceSandwich

private lemma log_natCast_pos_reg {m : ℕ} (hm : 2 ≤ m) : 0 < log (m : ℝ) :=
  log_pos (by exact_mod_cast hm)

private lemma remBinProb_le_one_reg {m n N : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y) (B : Set ℝ) :
    remBinProb n N P Y B ≤ 1 := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rw [remBinProb_of_pos hm]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma card_Icc_neg_nat (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * (K : ℝ) + 1 := by
  have hcard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]; omega
  rw [hcard]; push_cast; ring

private lemma remBinEndpointNeg_nonpos_of_nonpos {m n N K : ℕ} (hm : 2 ≤ m) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) {j : ℤ} (hj : j ≤ 0) :
    remBinEndpointNeg m n N K x₀ j ≤ 0 := by
  rw [remBinEndpointNeg_def]
  have hnum : 2 * (j : ℝ) - 1 ≤ 0 := by exact_mod_cast (by omega : 2 * j - 1 ≤ 0)
  have hdiv : (2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hfac : 0 ≤ x₀ * remBeta m n N * log (m : ℝ) :=
    mul_nonneg (mul_nonneg hx₀ (remBeta_nonneg m n N)) (log_natCast_pos_reg hm).le
  simpa only [mul_assoc] using mul_nonpos_of_nonpos_of_nonneg hdiv hfac

private lemma log_one_add_le_div {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    0 ≤ log (1 + ε) ∧ log (1 + ε) ≤ ε / (1 - ε) := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε.2
  refine ⟨log_nonneg (by linarith [hε.1]), (log_le_sub_one_of_pos (by linarith [hε.1])).trans ?_⟩
  rw [add_sub_cancel_left, le_div_iff₀ h1]; nlinarith [hε.1, hε.2]

private lemma neg_div_le_log_one_sub {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    -(ε / (1 - ε)) ≤ log (1 - ε) ∧ log (1 - ε) ≤ 0 := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε.2
  refine ⟨?_, log_nonpos h1.le (by linarith [hε.1])⟩
  have hinv := log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at hinv
  have heq : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp [h1.ne']; ring
  linarith

private lemma neg_u_sq_eq_endpoint_sq {m n N K : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (x₀ : ℝ) (j : ℤ) :
    -(((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀) ^ 2 / 2 * log (m : ℝ) =
      -(remBinEndpointNeg m n N K x₀ j) ^ 2 / (2 * remBeta m n N ^ 2 * log (m : ℝ)) := by
  rw [remBinEndpointNeg_def]
  field_simp [(remBeta_pos hm hn hN).ne', (log_natCast_pos_reg hm).ne']

/-- **Non-asymptotic Laplace-maximum sandwich for $I_-^\#$ in the moderate regime**:
using the single dominant bin $j^\#$ for the lower bound and the uniform quadratic-maximum bound
across all $2K + 1$ bins for the upper bound,
$\exp(-\delta_\#^2/2 + \beta^2 (\log m)/2 - \eta) \le I_-^\# \le
(2K + 1) \exp(\beta^2 (\log m)/2 + \eta)$. -/
theorem remLowerSum_sandwich_half_beta_sq {m n N K : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hK : 1 ≤ K) {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 ≤ η) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y)
    (hpos : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
        remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η)) :
    exp (-remDeltaSharp m n N K x₀ ^ 2 / 2 + remBeta m n N ^ 2 * log (m : ℝ) / 2 - η) ≤
        remLowerSum n N K x₀ P Y ∧
      remLowerSum n N K x₀ P Y ≤
        (2 * (K : ℝ) + 1) * exp (remBeta m n N ^ 2 * log (m : ℝ) / 2 + η) := by
  have hlog_pos := log_natCast_pos_reg hm
  have hβ_pos := remBeta_pos hm hn hN
  set β := remBeta m n N
  set jS := remDomIdx K x₀ β
  constructor
  · have hjS_mem := remDomIdx_mem K x₀ β
    have hjS_ge1 : (1 : ℤ) ≤ jS := one_le_remDomIdx hK hx₀ hβ_pos
    have hjS_leK : jS ≤ (K : ℤ) := (Finset.mem_Icc.mp hjS_mem).2
    have hterm_le : remBinProb n N P Y (remBin x₀ K jS) * exp (remBinEndpointNeg m n N K x₀ jS) ≤
        remLowerSum n N K x₀ P Y := by
      rw [remLowerSum_def]
      exact Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (remBinProb_nonneg n N P Y _) (exp_pos _).le) hjS_mem
    have hp_lo := (hpos jS hjS_ge1 hjS_leK).1
    rw [neg_u_sq_eq_endpoint_sq hm hn hN x₀ jS] at hp_lo
    have hmul := mul_le_mul_of_nonneg_right hp_lo (exp_pos (remBinEndpointNeg m n N K x₀ jS)).le
    rw [← exp_add] at hmul
    have hsq := remBinEndpointNeg_domIdx_complete_square hm hn hN K x₀
    refine (exp_le_exp.mpr ?_).trans (hmul.trans hterm_le)
    dsimp [β, jS] at hsq ⊢; linarith
  · rw [remLowerSum_def]
    have hbound : ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        remBinProb n N P Y (remBin x₀ K j) * exp (remBinEndpointNeg m n N K x₀ j) ≤
          exp (β ^ 2 * log (m : ℝ) / 2 + η) := by
      intro j hj
      by_cases hj1 : 1 ≤ j
      · have hp_hi := (hpos j hj1 (Finset.mem_Icc.mp hj).2).2
        rw [neg_u_sq_eq_endpoint_sq hm hn hN x₀ j] at hp_hi
        have hmul := mul_le_mul_of_nonneg_right hp_hi (exp_pos (remBinEndpointNeg m n N K x₀ j)).le
        rw [← exp_add] at hmul
        have hsq := remBinEndpointNeg_complete_square hm hn hN K x₀ j
        have hquad : 0 ≤ (remBinEndpointNeg m n N K x₀ j - β ^ 2 * log (m : ℝ)) ^ 2 /
            (2 * β ^ 2 * log (m : ℝ)) := by positivity
        refine hmul.trans (exp_le_exp.mpr ?_)
        dsimp [β] at hsq hquad ⊢; simp only [neg_div] at hsq ⊢; linarith
      · have hj0 : j ≤ 0 := by omega
        have h1 : remBinProb n N P Y (remBin x₀ K j) * exp (remBinEndpointNeg m n N K x₀ j) ≤ 1 :=
          (mul_le_mul (remBinProb_le_one_reg (by omega) hY _)
            (exp_le_one_iff.mpr (remBinEndpointNeg_nonpos_of_nonpos hm hx₀.le hj0))
            (exp_pos _).le zero_le_one).trans_eq (one_mul 1)
        exact h1.trans (one_le_exp (by positivity))
    calc
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          remBinProb n N P Y (remBin x₀ K j) * exp (remBinEndpointNeg m n N K x₀ j) ≤
        ∑ _j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), exp (β ^ 2 * log (m : ℝ) / 2 + η) :=
          Finset.sum_le_sum hbound
      _ = (2 * (K : ℝ) + 1) * exp (β ^ 2 * log (m : ℝ) / 2 + η) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg_nat]

/-- **Non-asymptotic Laplace-maximum sandwich for $I_-^\#$ in the cold regime** ($x_0 < \beta$):
letting $u_K = \frac{2K-1}{2K+1} x_0$, the exponent $g(u) = -u^2/2 + \beta u$ is maximized at
$j = K$, giving $\exp(g(u_K)\log m - \eta) \le I_-^\# \le (2K + 1)\exp(g(u_K)\log m + \eta)$. -/
theorem remLowerSum_sandwich_cold {m n N K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) {x₀ η : ℝ}
    (hx₀ : 0 < x₀) (hη : 0 ≤ η) (hgt : x₀ < remBeta m n N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y)
    (hpos : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
        remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η)) :
    let u_K : ℝ := ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
    exp ((-u_K ^ 2 / 2 + remBeta m n N * u_K) * log (m : ℝ) - η) ≤
        remLowerSum n N K x₀ P Y ∧
      remLowerSum n N K x₀ P Y ≤
        (2 * (K : ℝ) + 1) * exp ((-u_K ^ 2 / 2 + remBeta m n N * u_K) * log (m : ℝ) + η) := by
  have hlog_pos := log_natCast_pos_reg hm
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  set β := remBeta m n N
  set u_K : ℝ := ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
  have huK_pos : 0 < u_K := by
    have h2K1 : (0 : ℝ) < 2 * (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK; linarith
    exact mul_pos (div_pos h2K1 hden_pos) hx₀
  have huK_le : u_K ≤ x₀ := by
    have hdiv : (2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    nlinarith
  have hgK_pos : 0 < (-u_K ^ 2 / 2 + β * u_K) * log (m : ℝ) :=
    mul_pos (by nlinarith) hlog_pos
  constructor
  · have hK_mem : (K : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hterm_le : remBinProb n N P Y (remBin x₀ K (K : ℤ)) *
          exp (remBinEndpointNeg m n N K x₀ (K : ℤ)) ≤ remLowerSum n N K x₀ P Y := by
      rw [remLowerSum_def]
      exact Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (remBinProb_nonneg n N P Y _) (exp_pos _).le) hK_mem
    have hp_lo := (hpos (K : ℤ) (by omega) le_rfl).1
    have hmul :=
      mul_le_mul_of_nonneg_right hp_lo (exp_pos (remBinEndpointNeg m n N K x₀ (K : ℤ))).le
    rw [← exp_add] at hmul
    refine (exp_le_exp.mpr ?_).trans (hmul.trans hterm_le)
    rw [remBinEndpointNeg_def]; push_cast; dsimp [u_K, β]; linarith
  · rw [remLowerSum_def]
    have hbound : ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        remBinProb n N P Y (remBin x₀ K j) * exp (remBinEndpointNeg m n N K x₀ j) ≤
          exp ((-u_K ^ 2 / 2 + β * u_K) * log (m : ℝ) + η) := by
      intro j hj
      by_cases hj1 : 1 ≤ j
      · have hjK : j ≤ (K : ℤ) := (Finset.mem_Icc.mp hj).2
        set u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
        have huj_le : u_j ≤ u_K := by
          have hnum : 2 * (j : ℝ) - 1 ≤ 2 * (K : ℝ) - 1 := by
            exact_mod_cast (by omega : 2 * j - 1 ≤ 2 * (K : ℤ) - 1)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hden_pos.le) hx₀.le
        have hg_le : -u_j ^ 2 / 2 + β * u_j ≤ -u_K ^ 2 / 2 + β * u_K := by
          have hdiff : (-u_K ^ 2 / 2 + β * u_K) - (-u_j ^ 2 / 2 + β * u_j) =
              (u_K - u_j) * (β - (u_K + u_j) / 2) := by ring
          have hpos_f : 0 ≤ (u_K - u_j) * (β - (u_K + u_j) / 2) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hp_hi := (hpos j hj1 hjK).2
        have hmul :=
          mul_le_mul_of_nonneg_right hp_hi (exp_pos (remBinEndpointNeg m n N K x₀ j)).le
        rw [← exp_add] at hmul
        refine hmul.trans (exp_le_exp.mpr ?_)
        have hexp_eq : -u_j ^ 2 / 2 * log (m : ℝ) + η + remBinEndpointNeg m n N K x₀ j =
            (-u_j ^ 2 / 2 + β * u_j) * log (m : ℝ) + η := by
          rw [remBinEndpointNeg_def]; dsimp [u_j, β]; ring
        rw [hexp_eq]
        linarith [mul_le_mul_of_nonneg_right hg_le hlog_pos.le]
      · have hj0 : j ≤ 0 := by omega
        have h1 : remBinProb n N P Y (remBin x₀ K j) * exp (remBinEndpointNeg m n N K x₀ j) ≤ 1 :=
          (mul_le_mul (remBinProb_le_one_reg (by omega) hY _)
            (exp_le_one_iff.mpr (remBinEndpointNeg_nonpos_of_nonpos hm hx₀.le hj0))
            (exp_pos _).le zero_le_one).trans_eq (one_mul 1)
        exact h1.trans (one_le_exp (by linarith))
    calc
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          remBinProb n N P Y (remBin x₀ K j) * exp (remBinEndpointNeg m n N K x₀ j) ≤
        ∑ _j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          exp ((-u_K ^ 2 / 2 + β * u_K) * log (m : ℝ) + η) := Finset.sum_le_sum hbound
      _ = (2 * (K : ℝ) + 1) * exp ((-u_K ^ 2 / 2 + β * u_K) * log (m : ℝ) + η) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg_nat]

private lemma log_remTruncMinus_sandwich_of_lowerSum {m n N K : ℕ} (hm : 2 ≤ m) {x₀ ε a b : ℝ}
    (hx₀ : 0 < x₀) (hε : ε ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {ω : Ω} (hω : ω ∈ remEventAEps n N K x₀ ε P Y)
    (hlo : exp a ≤ remLowerSum n N K x₀ P Y)
    (hhi : remLowerSum n N K x₀ P Y ≤ (2 * (K : ℝ) + 1) * exp b) :
    -(ε / (1 - ε)) + a ≤ log (remTruncMinus n N x₀ Y ω) ∧
      log (remTruncMinus n N x₀ Y ω) ≤
        ε / (1 - ε) + log (2 * (K : ℝ) + 1) + b +
          2 * x₀ * remBeta m n N * log (m : ℝ) / (2 * (K : ℝ) + 1) := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1p : 0 < 1 + ε := by linarith [hε.1]
  have h2K : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have hls_pos : 0 < remLowerSum n N K x₀ P Y := (exp_pos a).trans_le hlo
  obtain ⟨hI_lo, hI_hi⟩ := remTruncMinus_sandwich_on_remEventAEps hm n N K hx₀.le ε P Y hω
  rw [remUpperSum_eq_remLowerSum_mul_exp] at hI_hi
  have hI_pos : 0 < remTruncMinus n N x₀ Y ω := (mul_pos h1m hls_pos).trans_le hI_lo
  have hlog_lo : a ≤ log (remLowerSum n N K x₀ P Y) := by
    simpa [log_exp] using log_le_log (exp_pos a) hlo
  have hlog_hi : log (remLowerSum n N K x₀ P Y) ≤ log (2 * (K : ℝ) + 1) + b := by
    have h := log_le_log hls_pos hhi
    rwa [log_mul h2K.ne' (exp_pos b).ne', log_exp] at h
  have hlog_I_lo := log_le_log (mul_pos h1m hls_pos) hI_lo
  rw [log_mul h1m.ne' hls_pos.ne'] at hlog_I_lo
  have hlog_I_hi := log_le_log hI_pos hI_hi
  rw [log_mul h1p.ne' (mul_pos hls_pos (exp_pos _)).ne',
    log_mul hls_pos.ne' (exp_pos _).ne', log_exp] at hlog_I_hi
  exact ⟨by linarith [(neg_div_le_log_one_sub hε).1],
    by linarith [(log_one_add_le_div hε).2]⟩

/-- **Non-asymptotic two-sided bound on $\log I_- - \frac{\beta^2}{2}\log m$ on $A_\epsilon$**:
valid for every $\epsilon \in (0, 1)$ under uniform positive-bin bounds. -/
theorem abs_log_remTruncMinus_sub_half_beta_sq_le {m n N K : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hN : 2 ≤ N) (hK : 1 ≤ K) {x₀ η ε : ℝ} (hx₀ : 0 < x₀) (hη : 0 ≤ η)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y)
    (hpos : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
        remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η))
    {ω : Ω} (hω : ω ∈ remEventAEps n N K x₀ ε P Y) :
    |log (remTruncMinus n N x₀ Y ω) - remBeta m n N ^ 2 * log (m : ℝ) / 2| ≤
      ε / (1 - ε) + log (2 * (K : ℝ) + 1) + remDeltaSharp m n N K x₀ ^ 2 / 2 + η +
        2 * x₀ * remBeta m n N * log (m : ℝ) / (2 * (K : ℝ) + 1) := by
  obtain ⟨hlo, hhi⟩ := remLowerSum_sandwich_half_beta_sq hm hn hN hK hx₀ hη hY hpos
  obtain ⟨hI_lo, hI_hi⟩ := log_remTruncMinus_sandwich_of_lowerSum hm hx₀ hε hω hlo hhi
  have hlogK_nn : 0 ≤ log (2 * (K : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hwidth_nn : 0 ≤ 2 * x₀ * remBeta m n N * log (m : ℝ) / (2 * (K : ℝ) + 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (remBeta_nonneg m n N))
      (log_natCast_pos_reg hm).le) (by positivity)
  have hδ_nn : 0 ≤ remDeltaSharp m n N K x₀ ^ 2 / 2 := by positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Non-asymptotic two-sided bound on $\log I_- - (x_0 \beta - x_0^2/2)\log m$ on $A_\epsilon$**
in the cold regime $x_0 < \beta$: valid for every $\epsilon \in (0, 1)$ under uniform positive-bin
bounds. -/
theorem abs_log_remTruncMinus_sub_cold_le {m n N K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) {x₀ η ε : ℝ}
    (hx₀ : 0 < x₀) (hη : 0 ≤ η) (hgt : x₀ < remBeta m n N) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : IsIIDLogChiSq n P Y)
    (hpos : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
        remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η))
    {ω : Ω} (hω : ω ∈ remEventAEps n N K x₀ ε P Y) :
    |log (remTruncMinus n N x₀ Y ω) -
        (x₀ * remBeta m n N * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ))| ≤
      ε / (1 - ε) + log (2 * (K : ℝ) + 1) + η +
        2 * x₀ * remBeta m n N * log (m : ℝ) / (2 * (K : ℝ) + 1) := by
  have hlog_pos := log_natCast_pos_reg hm
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  set β := remBeta m n N
  set u_K : ℝ := ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
  obtain ⟨hlo, hhi⟩ := remLowerSum_sandwich_cold hm hK hx₀ hη hgt hY hpos
  obtain ⟨hI_lo, hI_hi⟩ := log_remTruncMinus_sandwich_of_lowerSum hm hx₀ hε hω hlo hhi
  have hlogK_nn : 0 ≤ log (2 * (K : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have huK_pos : 0 < u_K := by
    have h2K1 : (0 : ℝ) < 2 * (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK; linarith
    exact mul_pos (div_pos h2K1 hden_pos) hx₀
  have hsub_uK : x₀ - u_K = 2 * x₀ / (2 * (K : ℝ) + 1) := by
    dsimp [u_K]; field_simp [hden_pos.ne']; ring
  have huK_lt : u_K < x₀ := by
    have : 0 < 2 * x₀ / (2 * (K : ℝ) + 1) := div_pos (by linarith) hden_pos
    linarith
  set D : ℝ := (x₀ * β * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ)) -
    (-u_K ^ 2 / 2 + β * u_K) * log (m : ℝ)
  have hD_eq : D = (x₀ - u_K) * (β - (x₀ + u_K) / 2) * log (m : ℝ) := by dsimp [D]; ring
  have hD_nn : 0 ≤ D := by
    rw [hD_eq]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hlog_pos.le
  have hD_le : D ≤ 2 * x₀ * β * log (m : ℝ) / (2 * (K : ℝ) + 1) := by
    rw [hD_eq, hsub_uK]
    have hfac : β - (x₀ + u_K) / 2 ≤ β := by linarith
    have h2x0_nn : 0 ≤ 2 * x₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hfac (div_nonneg h2x0_nn hden_pos.le)
    exact (mul_le_mul_of_nonneg_right hmul hlog_pos.le).trans_eq (by ring)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end LaplaceSandwich

/-! ### 2. Scaling Helpers and Lemmas 14 & 15 -/

section Lemmas14And15

private lemma rpow_quarter_pows {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 2 = sqrt x ∧
      (x ^ ((1 : ℝ) / 4)) ^ 3 = x ^ ((3 : ℝ) / 4) ∧
      (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_mul hx, sqrt_eq_rpow]; norm_num
  · rw [← rpow_natCast, ← rpow_mul hx]; norm_num
  · rw [← rpow_natCast, ← rpow_mul hx]; norm_num

private lemma quarter_div_log_le {x : ℝ} (hL_ge1 : 1 ≤ x ^ ((1 : ℝ) / 4)) (hx : 0 < x) :
    x ^ ((1 : ℝ) / 4) / x ≤ 1 / x ^ ((1 : ℝ) / 4) ∧
      (x ^ ((1 : ℝ) / 4)) ^ 2 / x ≤ 1 / x ^ ((1 : ℝ) / 4) := by
  set L := x ^ ((1 : ℝ) / 4)
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have hL4 : L ^ 4 = x := (rpow_quarter_pows hx.le).2.2
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge1]
  have hL4_eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  refine ⟨?_, ?_⟩ <;> rw [← hL4, div_le_div_iff₀ (by positivity) hL_pos] <;>
    nlinarith only [hL_ge1, hL2, hL4_eq]

private lemma tendsto_log_rpow_quarter_atTop {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m l atTop) :
    Tendsto (fun k ↦ log (m k : ℝ) ^ ((1 : ℝ) / 4)) l atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))

private lemma isLittleO_K_sqrt_log_of_theta {ι : Type*} {l : Filter ι} {m K : ι → ℕ}
    (hm : Tendsto m l atTop) {d₂ : ℝ}
    (hK_hi : ∀ᶠ k in l, (K k : ℝ) ≤ d₂ * log (m k : ℝ) ^ ((1 : ℝ) / 4)) :
    (fun k ↦ (K k : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))) := by
  have hL_top := tendsto_log_rpow_quarter_atTop hm
  have hL_o : (fun k ↦ log (m k : ℝ) ^ ((1 : ℝ) / 4)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))) := by
    rw [isLittleO_iff_tendsto']
    · refine (tendsto_inv_atTop_zero.comp hL_top).congr'
        ((hm.eventually (eventually_ge_atTop 2)).mono fun k hmk ↦ ?_)
      have hlog_pos := log_natCast_pos_reg hmk
      have hL_pos : 0 < log (m k : ℝ) ^ ((1 : ℝ) / 4) := rpow_pos_of_pos hlog_pos _
      dsimp only [Function.comp_def]
      rw [← (rpow_quarter_pows hlog_pos.le).1]
      field_simp [hL_pos.ne']
    · exact (hm.eventually (eventually_ge_atTop 2)).mono fun _ hmk h0 ↦
        absurd h0 (sqrt_pos.mpr (log_natCast_pos_reg hmk)).ne'
  refine (IsBigO.of_bound d₂ ?_).trans_isLittleO hL_o
  filter_upwards [hK_hi, hm.eventually (eventually_ge_atTop 2)] with k hKk hmk
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (rpow_pos_of_pos (log_natCast_pos_reg hmk) _)]
  exact hKk

/-- **Lemma 14 (`lem:I:minus:beta:smaller`)** (`52_REM_moderate_proof_body.tex:714-725`):
under the standing scaling hypotheses, $x_0 = \Theta(1)$, $K = \Theta((\log m)^{1/4})$, and
$\beta \le x_0$, on the concentration event $A_\epsilon$ ($\epsilon \in (0, 1)$),
$\big|\frac{2 \log I_-}{\beta^2 \log m} - 1\big| \le
C \big(\frac{\epsilon}{(1 - \epsilon) \log m} + \frac{1}{(\log m)^{1/4}}\big)$. -/
theorem lem_I_minus_beta_smaller {ι : Type*} {l : Filter ι}
    {m n N K : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hβ_lo : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k))
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hK : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ᶠ k in l,
      d₁ * log (m k : ℝ) ^ ((1 : ℝ) / 4) ≤ (K k : ℝ) ∧
        (K k : ℝ) ≤ d₂ * log (m k : ℝ) ^ ((1 : ℝ) / 4))
    (hβ_le : ∀ᶠ k in l, remBeta (m k) (n k) (N k) ≤ x₀ k)
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in l, ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
      ∀ {ω : Ω k}, ω ∈ remEventAEps (n k) (N k) (K k) (x₀ k) ε (P k) (Y k) →
        |2 * log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) /
            (remBeta (m k) (n k) (N k) ^ 2 * log (m k : ℝ)) - 1| ≤
          C * (ε / ((1 - ε) * log (m k : ℝ)) + 1 / log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨β₀, hβ₀, hβ_ev⟩ := hβ_lo
  obtain ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ := hx₀
  obtain ⟨d₁, d₂, hd₁, hd₂, hK_ev⟩ := hK
  have hK_o := isLittleO_K_sqrt_log_of_theta hm (hK_ev.mono fun _ h ↦ h.2)
  obtain ⟨η, hη_nn, hη_o, _, hbins⟩ :=
    remBinProb_bounds_uniform hm hn hN hmN hNn ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ hK_o hY
  have hL_top := tendsto_log_rpow_quarter_atTop hm
  set C₁ : ℝ := 2 / β₀ ^ 2
  set C₂ : ℝ := 2 * (2 * d₂ + 1) / β₀ ^ 2 + c₂ ^ 2 / (d₁ ^ 2 * β₀ ^ 2) +
    2 / β₀ ^ 2 + 2 * c₂ / (β₀ * d₁)
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 2), hL_top.eventually (eventually_ge_atTop (max 1 (1 / d₁))),
    hβ_ev, hx₀_ev, hK_ev, hβ_le, hbins, hη_o.bound zero_lt_one, hY] with
    k hmk hnk hNk hLk hβk hx0k hKk hβlek hbk hηk hYk ε hε ω hω
  have hlog_pos := log_natCast_pos_reg hmk
  set L := log (m k : ℝ) ^ ((1 : ℝ) / 4)
  have hL_ge1 : 1 ≤ L := (le_max_left 1 (1 / d₁)).trans hLk
  have hL_pos : 0 < L := by linarith
  have hL2 : L ^ 2 = sqrt (log (m k : ℝ)) := (rpow_quarter_pows hlog_pos.le).1
  have hK_ge1 : 1 ≤ K k := by
    have hmul : 1 ≤ d₁ * L := by
      simpa only [mul_one_div_cancel hd₁.ne'] using
        mul_le_mul_of_nonneg_left ((le_max_right 1 (1 / d₁)).trans hLk) hd₁.le
    exact_mod_cast hmul.trans hKk.1
  set β := remBeta (m k) (n k) (N k)
  have hβ_pos : 0 < β := hβ₀.trans_le hβk
  have hx0_pos : 0 < x₀ k := hc₁.trans_le hx0k.1
  have hden_pos : 0 < β ^ 2 * log (m k : ℝ) := by positivity
  have habs := abs_log_remTruncMinus_sub_half_beta_sq_le hmk hnk hNk hK_ge1 hx0_pos (hη_nn k) hε
    hYk hbk.1 hω
  rw [show |2 * log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) / (β ^ 2 * log (m k : ℝ)) - 1| =
      (2 / (β ^ 2 * log (m k : ℝ))) *
        |log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) - β ^ 2 * log (m k : ℝ) / 2| by
    rw [show 2 * log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) / (β ^ 2 * log (m k : ℝ)) - 1 =
        (2 / (β ^ 2 * log (m k : ℝ))) *
          (log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) - β ^ 2 * log (m k : ℝ) / 2) by
        field_simp [hden_pos.ne'], abs_mul, abs_of_pos (div_pos two_pos hden_pos)]]
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have hβ2_ge : β₀ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ₀.le hβk 2
  have h2K_lo : 2 * d₁ * L ≤ 2 * (K k : ℝ) + 1 := by linarith [hKk.1]
  have h2K_hi : 2 * (K k : ℝ) + 1 ≤ (2 * d₂ + 1) * L := by nlinarith [hKk.2]
  obtain ⟨hL_div_log, hsq_div_log⟩ := quarter_div_log_le hL_ge1 hlog_pos
  have ht1 : (2 / (β ^ 2 * log (m k : ℝ))) * (ε / (1 - ε)) ≤
      C₁ * (ε / ((1 - ε) * log (m k : ℝ))) := by
    rw [show (2 / (β ^ 2 * log (m k : ℝ))) * (ε / (1 - ε)) =
        (2 / β ^ 2) * (ε / ((1 - ε) * log (m k : ℝ))) by
      field_simp [hβ_pos.ne', hlog_pos.ne', h1m.ne']]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hβ2_ge)
      (div_nonneg hε.1.le (mul_nonneg h1m.le hlog_pos.le))
  have ht2 : (2 / (β ^ 2 * log (m k : ℝ))) * log (2 * (K k : ℝ) + 1) ≤
      (2 * (2 * d₂ + 1) / β₀ ^ 2) * (1 / L) := by
    have hlogK : log (2 * (K k : ℝ) + 1) ≤ (2 * d₂ + 1) * L :=
      (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc (2 / (β ^ 2 * log (m k : ℝ))) * log (2 * (K k : ℝ) + 1) ≤
          (2 / (β₀ ^ 2 * log (m k : ℝ))) * ((2 * d₂ + 1) * L) :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hβ2_ge hlog_pos.le)) hlogK
          (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (K k)])) (by positivity)
      _ = (2 * (2 * d₂ + 1) / β₀ ^ 2) * (L / log (m k : ℝ)) := by ring
      _ ≤ (2 * (2 * d₂ + 1) / β₀ ^ 2) * (1 / L) :=
        mul_le_mul_of_nonneg_left hL_div_log (by positivity)
  have ht3 : (2 / (β ^ 2 * log (m k : ℝ))) *
      (remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k) ^ 2 / 2) ≤
      (c₂ ^ 2 / (d₁ ^ 2 * β₀ ^ 2)) * (1 / L) := by
    have hδ_le : remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k) ≤ (c₂ / d₁) * L := by
      refine (remDeltaSharp_le_of_le hmk hnk hNk hx0_pos hβlek).trans ?_
      rw [← hL2, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by linarith [hx0k.2]) (sq_nonneg L)).trans
        ((show 2 * c₂ * L ^ 2 = (c₂ / d₁) * L * (2 * d₁ * L) by field_simp [hd₁.ne']).trans_le
          (mul_le_mul_of_nonneg_left h2K_lo (by positivity)))
    have hδ2 : remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k) ^ 2 ≤ (c₂ / d₁) ^ 2 * L ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (remDeltaSharp_nonneg _ _ _ _ _) hδ_le 2
    calc (2 / (β ^ 2 * log (m k : ℝ))) * (remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k) ^ 2 / 2) =
          remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k) ^ 2 / (β ^ 2 * log (m k : ℝ)) := by ring
      _ ≤ ((c₂ / d₁) ^ 2 * L ^ 2) / (β₀ ^ 2 * log (m k : ℝ)) :=
        div_le_div₀ (by positivity) hδ2 (by positivity)
          (mul_le_mul_of_nonneg_right hβ2_ge hlog_pos.le)
      _ = (c₂ ^ 2 / (d₁ ^ 2 * β₀ ^ 2)) * (L ^ 2 / log (m k : ℝ)) := by ring
      _ ≤ (c₂ ^ 2 / (d₁ ^ 2 * β₀ ^ 2)) * (1 / L) :=
        mul_le_mul_of_nonneg_left hsq_div_log (by positivity)
  have ht4 : (2 / (β ^ 2 * log (m k : ℝ))) * η k ≤ (2 / β₀ ^ 2) * (1 / L) := by
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (hη_nn k),
      abs_of_nonneg (sqrt_nonneg _), ← hL2] at hηk
    calc (2 / (β ^ 2 * log (m k : ℝ))) * η k ≤ (2 / (β₀ ^ 2 * log (m k : ℝ))) * L ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hβ2_ge hlog_pos.le)) hηk (hη_nn k) (by positivity)
      _ = (2 / β₀ ^ 2) * (L ^ 2 / log (m k : ℝ)) := by ring
      _ ≤ (2 / β₀ ^ 2) * (1 / L) := mul_le_mul_of_nonneg_left hsq_div_log (by positivity)
  have ht5 : (2 / (β ^ 2 * log (m k : ℝ))) *
      (2 * x₀ k * β * log (m k : ℝ) / (2 * (K k : ℝ) + 1)) ≤ (2 * c₂ / (β₀ * d₁)) * (1 / L) := by
    rw [show (2 / (β ^ 2 * log (m k : ℝ))) *
          (2 * x₀ k * β * log (m k : ℝ) / (2 * (K k : ℝ) + 1)) =
        4 * x₀ k / (β * (2 * (K k : ℝ) + 1)) by field_simp [hβ_pos.ne', hlog_pos.ne']; ring,
      show (2 * c₂ / (β₀ * d₁)) * (1 / L) = 4 * c₂ / (β₀ * (2 * d₁ * L)) by
        field_simp [hβ₀.ne', hd₁.ne', hL_pos.ne']; ring]
    exact div_le_div₀ (by positivity) (by linarith [hx0k.2]) (by positivity)
      (mul_le_mul hβk h2K_lo (by positivity) hβ_pos.le)
  have hsum : (2 / (β ^ 2 * log (m k : ℝ))) *
      |log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) - β ^ 2 * log (m k : ℝ) / 2| ≤
      C₁ * (ε / ((1 - ε) * log (m k : ℝ))) + C₂ * (1 / L) := by
    have hmul := mul_le_mul_of_nonneg_left habs (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le)
    simp only [mul_add] at hmul
    have hC2_split : C₂ * (1 / L) = (2 * (2 * d₂ + 1) / β₀ ^ 2) * (1 / L) +
        (c₂ ^ 2 / (d₁ ^ 2 * β₀ ^ 2)) * (1 / L) + (2 / β₀ ^ 2) * (1 / L) +
        (2 * c₂ / (β₀ * d₁)) * (1 / L) := by dsimp [C₂]; ring
    linarith only [hmul, ht1, ht2, ht3, ht4, ht5, hC2_split]
  refine hsum.trans ?_
  nlinarith only [(show 0 ≤ C₁ by positivity), (show 0 ≤ C₂ by positivity),
    div_nonneg hε.1.le (mul_nonneg h1m.le hlog_pos.le), div_nonneg zero_le_one hL_pos.le]

/-- **Lemma 15 (`lem:I:minus:beta:larger`)** (`52_REM_moderate_proof_body.tex:1134-1149`):
under the standing scaling hypotheses, $x_0 = \Theta(1)$, $K = \Theta((\log m)^{1/4})$, and
$x_0 < \beta$, on the concentration event $A_\epsilon$ ($\epsilon \in (0, 1)$),
$\big|\frac{\log I_-}{x_0 \beta \log m - \frac{x_0^2}{2}\log m} - 1\big| \le
C \big(\frac{\epsilon}{(1 - \epsilon) \log m} + \frac{1}{(\log m)^{1/4}}\big)$. -/
theorem lem_I_minus_beta_larger {ι : Type*} {l : Filter ι}
    {m n N K : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hK : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ᶠ k in l,
      d₁ * log (m k : ℝ) ^ ((1 : ℝ) / 4) ≤ (K k : ℝ) ∧
        (K k : ℝ) ≤ d₂ * log (m k : ℝ) ^ ((1 : ℝ) / 4))
    (hβ_gt : ∀ᶠ k in l, x₀ k < remBeta (m k) (n k) (N k))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in l, ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
      ∀ {ω : Ω k}, ω ∈ remEventAEps (n k) (N k) (K k) (x₀ k) ε (P k) (Y k) →
        |log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) /
            (x₀ k * remBeta (m k) (n k) (N k) * log (m k : ℝ) -
              (x₀ k) ^ 2 / 2 * log (m k : ℝ)) - 1| ≤
          C * (ε / ((1 - ε) * log (m k : ℝ)) + 1 / log (m k : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ := hx₀
  obtain ⟨d₁, d₂, hd₁, hd₂, hK_ev⟩ := hK
  have hK_o := isLittleO_K_sqrt_log_of_theta hm (hK_ev.mono fun _ h ↦ h.2)
  obtain ⟨η, hη_nn, hη_o, _, hbins⟩ :=
    remBinProb_bounds_uniform hm hn hN hmN hNn ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ hK_o hY
  have hL_top := tendsto_log_rpow_quarter_atTop hm
  set C₁ : ℝ := 2 / c₁ ^ 2
  set C₂ : ℝ := 2 * (2 * d₂ + 1) / c₁ ^ 2 + 2 / c₁ ^ 2 + 2 / d₁
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2),
    hL_top.eventually (eventually_ge_atTop (max 1 (1 / d₁))),
    hx₀_ev, hK_ev, hβ_gt, hbins, hη_o.bound zero_lt_one, hY] with
    k hmk hLk hx0k hKk hβgtk hbk hηk hYk ε hε ω hω
  have hlog_pos := log_natCast_pos_reg hmk
  set L := log (m k : ℝ) ^ ((1 : ℝ) / 4)
  have hL_ge1 : 1 ≤ L := (le_max_left 1 (1 / d₁)).trans hLk
  have hL_pos : 0 < L := by linarith
  have hL2 : L ^ 2 = sqrt (log (m k : ℝ)) := (rpow_quarter_pows hlog_pos.le).1
  have hK_ge1 : 1 ≤ K k := by
    have hmul : 1 ≤ d₁ * L := by
      simpa only [mul_one_div_cancel hd₁.ne'] using
        mul_le_mul_of_nonneg_left ((le_max_right 1 (1 / d₁)).trans hLk) hd₁.le
    exact_mod_cast hmul.trans hKk.1
  set β := remBeta (m k) (n k) (N k)
  have hx0_pos : 0 < x₀ k := hc₁.trans_le hx0k.1
  have hβ_pos : 0 < β := hx0_pos.trans hβgtk
  set D := x₀ k * β * log (m k : ℝ) - (x₀ k) ^ 2 / 2 * log (m k : ℝ)
  have hD_ge_half : (1 / 2 : ℝ) * (x₀ k * β * log (m k : ℝ)) ≤ D := by
    have h1 := mul_le_mul_of_nonneg_right
      (show (x₀ k) ^ 2 / 2 ≤ (1 / 2 : ℝ) * (x₀ k * β) by nlinarith only [hx0_pos, hβgtk])
      hlog_pos.le
    dsimp [D]; linarith only [h1]
  have hD_ge_c1 : (1 / 2 : ℝ) * (c₁ ^ 2 * log (m k : ℝ)) ≤ D :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show c₁ ^ 2 ≤ x₀ k * β by nlinarith only [hc₁, hx0k.1, hβgtk]) hlog_pos.le)
      (by norm_num)).trans (by simpa [mul_assoc] using hD_ge_half)
  have hD_pos : 0 < D := (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (c₁ ^ 2 * log (m k : ℝ))).trans_le
    hD_ge_c1
  have habs := abs_log_remTruncMinus_sub_cold_le hmk hK_ge1 hx0_pos (hη_nn k) hβgtk hε hYk hbk.1 hω
  rw [show |log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) / D - 1| =
      |log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) - D| / D by
    rw [show log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) / D - 1 =
        (log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) - D) / D by field_simp [hD_pos.ne'],
      abs_div, abs_of_pos hD_pos]]
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have h2K_lo : 2 * d₁ * L ≤ 2 * (K k : ℝ) + 1 := by linarith only [hKk.1]
  have h2K_hi : 2 * (K k : ℝ) + 1 ≤ (2 * d₂ + 1) * L := by nlinarith only [hKk.2, hL_ge1]
  obtain ⟨hL_div_log, hsq_div_log⟩ := quarter_div_log_le hL_ge1 hlog_pos
  have hinv_D_c1 : 1 / D ≤ 2 / (c₁ ^ 2 * log (m k : ℝ)) := by
    rw [show 2 / (c₁ ^ 2 * log (m k : ℝ)) = 1 / ((1 / 2 : ℝ) * (c₁ ^ 2 * log (m k : ℝ))) by ring]
    exact one_div_le_one_div_of_le (by positivity) hD_ge_c1
  have hinv_D_xβ : 1 / D ≤ 2 / (x₀ k * β * log (m k : ℝ)) := by
    rw [show 2 / (x₀ k * β * log (m k : ℝ)) = 1 / ((1 / 2 : ℝ) * (x₀ k * β * log (m k : ℝ))) by
      ring]
    exact one_div_le_one_div_of_le (by positivity) hD_ge_half
  have ht1 : (ε / (1 - ε)) / D ≤ C₁ * (ε / ((1 - ε) * log (m k : ℝ))) := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hinv_D_c1 (div_nonneg hε.1.le h1m.le)).trans_eq ?_
    dsimp [C₁]; field_simp [hc₁.ne', hlog_pos.ne', h1m.ne']
  have ht2 : log (2 * (K k : ℝ) + 1) / D ≤ (2 * (2 * d₂ + 1) / c₁ ^ 2) * (1 / L) := by
    have hlogK : log (2 * (K k : ℝ) + 1) ≤ (2 * d₂ + 1) * L :=
      (log_le_sub_one_of_pos (by positivity)).trans (by linarith only [h2K_hi])
    rw [div_eq_mul_one_div]
    calc log (2 * (K k : ℝ) + 1) * (1 / D) ≤
          ((2 * d₂ + 1) * L) * (2 / (c₁ ^ 2 * log (m k : ℝ))) :=
        mul_le_mul hlogK hinv_D_c1 (by positivity) (by positivity)
      _ = (2 * (2 * d₂ + 1) / c₁ ^ 2) * (L / log (m k : ℝ)) := by ring
      _ ≤ (2 * (2 * d₂ + 1) / c₁ ^ 2) * (1 / L) :=
        mul_le_mul_of_nonneg_left hL_div_log (by positivity)
  have ht3 : η k / D ≤ (2 / c₁ ^ 2) * (1 / L) := by
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (hη_nn k),
      abs_of_nonneg (sqrt_nonneg _), ← hL2] at hηk
    rw [div_eq_mul_one_div]
    calc η k * (1 / D) ≤ L ^ 2 * (2 / (c₁ ^ 2 * log (m k : ℝ))) :=
        mul_le_mul hηk hinv_D_c1 (by positivity) (by positivity)
      _ = (2 / c₁ ^ 2) * (L ^ 2 / log (m k : ℝ)) := by ring
      _ ≤ (2 / c₁ ^ 2) * (1 / L) := mul_le_mul_of_nonneg_left hsq_div_log (by positivity)
  have ht4 : (2 * x₀ k * β * log (m k : ℝ) / (2 * (K k : ℝ) + 1)) / D ≤ (2 / d₁) * (1 / L) := by
    rw [div_eq_mul_one_div]
    have h1 := mul_le_mul_of_nonneg_left hinv_D_xβ
      (show 0 ≤ 2 * x₀ k * β * log (m k : ℝ) / (2 * (K k : ℝ) + 1) by positivity)
    rw [show (2 * x₀ k * β * log (m k : ℝ) / (2 * (K k : ℝ) + 1)) *
        (2 / (x₀ k * β * log (m k : ℝ))) = 4 / (2 * (K k : ℝ) + 1) by
      field_simp [hx0_pos.ne', hβ_pos.ne', hlog_pos.ne']; ring] at h1
    refine h1.trans ?_
    rw [show (2 / d₁) * (1 / L) = 4 / (2 * d₁ * L) by field_simp [hd₁.ne', hL_pos.ne']; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2K_lo
  have hsum : |log (remTruncMinus (n k) (N k) (x₀ k) (Y k) ω) - D| / D ≤
      C₁ * (ε / ((1 - ε) * log (m k : ℝ))) + C₂ * (1 / L) := by
    have hdiv := div_le_div_of_nonneg_right habs hD_pos.le
    simp only [add_div] at hdiv
    have hC2_split : C₂ * (1 / L) = (2 * (2 * d₂ + 1) / c₁ ^ 2) * (1 / L) +
        (2 / c₁ ^ 2) * (1 / L) + (2 / d₁) * (1 / L) := by dsimp [C₂]; ring
    linarith only [hdiv, ht1, ht2, ht3, ht4, hC2_split]
  refine hsum.trans ?_
  nlinarith only [(show 0 ≤ C₁ by positivity), (show 0 ≤ C₂ by positivity),
    div_nonneg hε.1.le (mul_nonneg h1m.le hlog_pos.le), div_nonneg zero_le_one hL_pos.le]

end Lemmas14And15

/-! ### 3. Proposition 8 (`prop:moderate:cold`) -/

section Proposition8

private lemma nullMeasurableSet_remEventAPlus {m n N : ℕ} (x₀ : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : IsIIDLogChiSq n P Y) :
    NullMeasurableSet (remEventAPlus n N x₀ Y) P := by
  rw [show remEventAPlus n N x₀ Y =
      ⋂ i : Fin m, (fun ω ↦ |remEnergy n N Y i ω|) ⁻¹' Iic (x₀ * sqrt (log (m : ℝ))) by
    ext ω; simp [remEventAPlus_def]]
  exact NullMeasurableSet.iInter fun i ↦
    (continuous_abs.measurable.comp_aemeasurable (hY.aemeasurable_remEnergy i)).nullMeasurable
      measurableSet_Iic

private lemma nullMeasurableSet_remEventAEps {m n N K : ℕ} (x₀ ε : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : IsIIDLogChiSq n P Y) :
    NullMeasurableSet (remEventAEps n N K x₀ ε P Y) P := by
  rw [show remEventAEps n N K x₀ ε P Y =
      ⋂ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (fun ω ↦ |remEmpMeasure n N Y (remBin x₀ K j) ω -
          remBinProb n N P Y (remBin x₀ K j)|) ⁻¹'
          Iic (ε * remBinProb n N P Y (remBin x₀ K j)) by ext ω; simp [remEventAEps_def]]
  refine NullMeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_
  have hF_ae : AEMeasurable (remEmpMeasure n N Y (remBin x₀ K j)) P := by
    rw [show remEmpMeasure n N Y (remBin x₀ K j) = fun ω ↦ (1 / (m : ℝ)) *
        ∑ i : Fin m, (remBin x₀ K j).indicator (fun _ ↦ (1 : ℝ))
          (-remEnergy n N Y i ω / sqrt (log (m : ℝ))) from
      funext (remEmpMeasure_def n N Y (remBin x₀ K j))]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul (1 / (m : ℝ))
    exact ((measurable_const.indicator (measurableSet_remBin x₀ K j)).comp
      (measurable_id.neg.div_const _)).comp_aemeasurable (hY.aemeasurable_remEnergy i)
  exact (continuous_abs.measurable.comp_aemeasurable (hF_ae.sub aemeasurable_const)).nullMeasurable
    measurableSet_Iic

private lemma measureReal_compl_eq_one_sub_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    P.real sᶜ = 1 - P.real s := by
  have hsum := measure_add_measure_compl₀ (μ := P) hs
  rw [measure_univ] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ), ENNReal.toReal_one] at hreal
  change P.real s + P.real sᶜ = 1 at hreal
  linarith

private lemma natCast_mul_sqrt_eq_rpow_three_halves_reg (n : ℕ) :
    (n : ℝ) * sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [sqrt_eq_rpow, ← rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num

private lemma isLittleO_one_iff_zero_reg {ι : Type*} {l : Filter ι} {f : ι → ℝ} :
    f =o[l] (fun _ ↦ (1 : ℝ)) ↔ Tendsto f l (𝓝 0) := by
  simpa only [div_one] using isLittleO_iff_tendsto (𝕜 := ℝ) fun _ h ↦ absurd h one_ne_zero

private lemma isLittleO_const_of_atTop_reg {ι : Type*} {l : Filter ι} {g : ι → ℝ} (c : ℝ)
    (hg : Tendsto g l atTop) : (fun _ : ι ↦ c) =o[l] g :=
  isLittleO_const_left.mpr <| Or.inr <| by
    simpa only [Function.comp_def, norm_eq_abs] using tendsto_atTop_mono (fun _ ↦ le_abs_self _) hg

private lemma prop7_scaling_limits {ι : Type*} {l : Filter ι} {m n N : ι → ℕ} {x₀ : ι → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀_ev : ∀ᶠ k in l, sqrt 2 ≤ x₀ k ∧ x₀ k ≤ 2) :
    let M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
    Tendsto (fun k ↦ sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) ∧
      Tendsto (fun k ↦ M k / (n k : ℝ)) l (𝓝 0) ∧
      (M =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6))) ∧
      ((fun k ↦ 2 * M k + 6) =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))) ∧
      Tendsto (fun k ↦ (1 + (2 * M k + 6) ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ)) l (𝓝 0) ∧
      Tendsto (fun k ↦ (1 + M k ^ 3) / sqrt (N k : ℝ)) l (𝓝 0) ∧
      ((fun k ↦ M k * (1 + M k) / (n k : ℝ) +
          (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) =o[l]
        (fun k ↦ sqrt (log (m k : ℝ)))) ∧
      ((fun k ↦ log (4 * sqrt (2 * Real.pi) * (M k + 1))) =o[l]
        (fun k ↦ sqrt (log (m k : ℝ)))) := by
  set M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
  have hsqlog_top : Tendsto (fun k ↦ sqrt (log (m k : ℝ))) l atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))).congr fun _ ↦ by
        simp [sqrt_eq_rpow]
  have hN_top : Tendsto (fun k ↦ (N k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN1_top : Tendsto (fun k ↦ ((N k - 1 : ℕ) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.mpr fun b ↦
      (tendsto_atTop.mp hN (b + 1)).mono fun _ hk ↦ by omega
  have hratio_zero : Tendsto (fun k ↦ sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) :=
    (by simpa only [Function.comp_def, sqrt_zero] using
      continuous_sqrt.continuousAt.tendsto.comp hNn.tendsto_div_nhds_zero :
      Tendsto (fun k ↦ sqrt ((N k : ℝ) / (n k : ℝ) ^ 3)) l (𝓝 0)).congr' <|
      (hn.eventually (eventually_ge_atTop 1)).mono fun k _ ↦ by
        dsimp only; rw [sqrt_div (Nat.cast_nonneg _), ← natCast_mul_sqrt_eq_rpow_three_halves_reg]
        congr 1; rw [show (n k : ℝ) ^ 3 = (n k : ℝ) ^ 2 * (n k : ℝ) by ring,
          sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]
  have hsqlog_o_N6 : (fun k ↦ sqrt (log (m k : ℝ))) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [isLittleO_iff_tendsto']
    · exact (by simpa only [Function.comp_def, sqrt_zero] using
        continuous_sqrt.continuousAt.tendsto.comp hmN.tendsto_div_nhds_zero :
        Tendsto (fun k ↦ sqrt (log (m k : ℝ) / (N k : ℝ) ^ ((1 : ℝ) / 3))) l (𝓝 0)).congr'
        ((hN.eventually (eventually_ge_atTop 1)).mono fun k _ ↦ by
          dsimp only; rw [sqrt_div' _ (rpow_nonneg (Nat.cast_nonneg _) _),
            sqrt_eq_rpow ((N k : ℝ) ^ ((1 : ℝ) / 3)), ← rpow_mul (Nat.cast_nonneg _)]; norm_num)
    · exact (hN.eventually (eventually_ge_atTop 1)).mono fun k hNk h0 ↦
        absurd h0 (rpow_pos_of_pos (Nat.cast_pos.mpr hNk) _).ne'
  have hM_O_sqlog : M =O[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    IsBigO.of_bound 2 <| hx₀_ev.mono fun k hk ↦ by
      rw [norm_eq_abs, norm_eq_abs, abs_mul,
        abs_of_pos ((sqrt_pos.mpr two_pos).trans_le hk.1), abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hk.2 (sqrt_nonneg _)
  have hM_o_N6 := hM_O_sqlog.trans_isLittleO hsqlog_o_N6
  have hM_o_N1_6 : M =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    hM_o_N6.trans_isBigO <| IsBigO.of_bound 2 <| (hN.eventually (eventually_ge_atTop 2)).mono
      fun k hNk ↦ by
        rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),
          abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
        exact (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show N k ≤ 2 * (N k - 1) by
            omega) : (N k : ℝ) ≤ 2 * ((N k - 1 : ℕ) : ℝ)) (by norm_num)).trans <|
          (mul_rpow (by norm_num) (Nat.cast_nonneg _)).trans_le <| mul_le_mul_of_nonneg_right
            ((rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (rpow_one 2))
            (rpow_nonneg (Nat.cast_nonneg _) _)
  have h2M6_o : (fun k ↦ 2 * M k + 6) =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    (hM_o_N1_6.const_mul_left 2).add <| isLittleO_const_of_atTop_reg 6
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hN1_top)
  have hcr_of {f g : ι → ℝ} (hg : Tendsto g l atTop) (hfg : f =o[l] (fun k ↦ g k ^ ((1 : ℝ) / 6)))
      (hg_nn : ∀ᶠ k in l, 0 ≤ g k) : Tendsto (fun k ↦ (1 + f k ^ 3) / sqrt (g k)) l (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 / sqrt (g k)) l (𝓝 0) := by
      simpa only [Function.comp_def, one_div, sqrt_eq_rpow] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hg)
    have h2 : Tendsto (fun k ↦ f k ^ 3 / sqrt (g k)) l (𝓝 0) :=
      (by simpa only [zero_pow (by decide : 3 ≠ 0)] using hfg.tendsto_div_nhds_zero.pow 3 :
        Tendsto (fun k ↦ (f k / g k ^ ((1 : ℝ) / 6)) ^ 3) l (𝓝 0)).congr'
        (hg_nn.mono fun k hgk ↦ by
          dsimp only; rw [div_pow, ← rpow_mul_natCast hgk, sqrt_eq_rpow]; norm_num)
    simpa only [add_zero, add_div] using h1.add h2
  have hM_div_n : Tendsto (fun k ↦ M k / (n k : ℝ)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [Function.comp_def, one_div, sqrt_eq_rpow] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hn)))
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hM_o_N6.bound zero_lt_one,
      hNn.bound zero_lt_one, hx₀_ev] with k hnk hMNk hNnk hx0k
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hM_nn : 0 ≤ M k := mul_nonneg ((sqrt_nonneg 2).trans hx0k.1) (sqrt_nonneg _)
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg hM_nn,
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hMNk
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)] at hNnk
    have hM_sn : M k ≤ sqrt (n k : ℝ) :=
      (hMNk.trans (rpow_le_rpow (Nat.cast_nonneg _) hNnk (by norm_num))).trans_eq <| by
        rw [← rpow_natCast (n k : ℝ) 3, ← rpow_mul hnk_pos.le, sqrt_eq_rpow]; norm_num
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg hM_nn hnk_pos.le)]
    exact (div_le_div_of_nonneg_right hM_sn hnk_pos.le).trans_eq <| by
      rw [← one_div (2 : ℝ), ← sqrt_eq_rpow]
      field_simp [(sqrt_pos.mpr hnk_pos).ne', hnk_pos.ne']; linarith [mul_self_sqrt hnk_pos.le]
  have h1M_O : (fun k ↦ 1 + M k) =O[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    (isLittleO_const_of_atTop_reg 1 hsqlog_top).isBigO.add hM_O_sqlog
  have hη₀_o : (fun k ↦ M k * (1 + M k) / (n k : ℝ) +
      (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    (show (fun k ↦ M k * (1 + M k) / (n k : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))) by
      simpa only [one_mul, mul_div_right_comm] using
        (isLittleO_one_iff_zero_reg.mpr hM_div_n).mul_isBigO h1M_O).add
    (show (fun k ↦ (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) =o[l]
        (fun k ↦ sqrt (log (m k : ℝ))) by
      simpa only [mul_one, mul_div_assoc] using
        h1M_O.mul_isLittleO (isLittleO_one_iff_zero_reg.mpr hratio_zero))
  have hlogM_o : (fun k ↦ log (4 * sqrt (2 * Real.pi) * (M k + 1))) =o[l]
      (fun k ↦ sqrt (log (m k : ℝ))) := by
    have hM1_top : Tendsto (fun k ↦ 4 * sqrt (2 * Real.pi) * (M k + 1)) l atTop :=
      Tendsto.const_mul_atTop (by positivity) <|
        (tendsto_atTop_mono' l (hx₀_ev.mono fun k hk ↦ mul_le_mul_of_nonneg_right hk.1
          (sqrt_nonneg _)) (hsqlog_top.const_mul_atTop (sqrt_pos.mpr two_pos))).atTop_add
            tendsto_const_nhds
    have hM1_O := (h1M_O.congr' (Eventually.of_forall fun _ ↦ add_comm _ _)
      EventuallyEq.rfl).const_mul_left (4 * sqrt (2 * Real.pi))
    exact (isLittleO_log_id_atTop.comp_tendsto hM1_top).trans_isBigO hM1_O
  exact ⟨hratio_zero, hM_div_n, hM_o_N6, h2M6_o,
    hcr_of hN1_top h2M6_o (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    hcr_of hN_top hM_o_N6 (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), hη₀_o, hlogM_o⟩

private lemma prop7_pointwise_bound {m n N K : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hK : 2 ≤ K) {β₀ η ε : ℝ} (hβ₀ : 0 < β₀) (hβ_ge : β₀ ≤ remBeta m n N) (hη : 0 ≤ η)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hL_ge4 : 4 ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (h2Km1 : log (m : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (K : ℝ) - 1)
    (hsmall_err : (1 + log (2 * (K : ℝ) + 1) +
        (2 * (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) * sqrt (log (m : ℝ)) /
          (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) / (β₀ * log (m : ℝ)) ≤
        1 / log (m : ℝ) ^ ((1 : ℝ) / 4))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : IsIIDLogChiSq n P Y)
    (hpos : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let x₀ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
        remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η))
    {ω : Ω} (hAplus : ω ∈ remEventAPlus n N (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) Y)
    (hAeps : ω ∈ remEventAEps n N K (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1))
      (min ε (1 / 2)) P Y) :
    |remLogPartition Y ω - remBarE m n N| / (remBeta m n N ^ 2 * log (m : ℝ)) ≤
      12 * (ε / ((1 - ε) * remBeta m n N * log (m : ℝ)) +
        1 / (remBeta m n N * log (m : ℝ) ^ ((1 : ℝ) / 4))) := by
  have hlog_pos := log_natCast_pos_reg hm
  set L := log (m : ℝ) ^ ((1 : ℝ) / 4)
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  set β := remBeta m n N
  have hβ_pos : 0 < β := hβ₀.trans_le hβ_ge
  set x₀ : ℝ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h2K_sub_pos : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith only [hK_ge2]
  have h2K_add_ge : L ≤ 2 * (K : ℝ) + 1 := by linarith only [h2Km1]
  have hsq2_ge1 : (1 : ℝ) ≤ sqrt 2 := one_le_sqrt.mpr (by norm_num)
  have hsq2_le : sqrt 2 ≤ 3 / 2 := by rw [sqrt_le_iff]; norm_num
  have hx₀_gt_sq2 : sqrt 2 < x₀ := by
    dsimp [x₀]; rw [lt_div_iff₀ h2K_sub_pos]; nlinarith [sqrt_pos.mpr two_pos]
  have hx₀_le2 : x₀ ≤ 2 := by
    dsimp [x₀]; rw [div_le_iff₀ h2K_sub_pos]; nlinarith only [hK_ge2, hsq2_le]
  have hx₀_pos : 0 < x₀ := (sqrt_pos.mpr two_pos).trans hx₀_gt_sq2
  have hx₀_sub_le : x₀ - sqrt 2 ≤ 2 / L := by
    have hsub : x₀ - sqrt 2 = sqrt 2 / (2 * (K : ℝ) - 1) := by
      dsimp [x₀]; field_simp [h2K_sub_pos.ne']; ring
    rw [hsub]; exact div_le_div₀ (by norm_num) (by linarith only [hsq2_le]) hL_pos h2Km1
  set ε' := min ε (1 / 2)
  have hε'_mem : ε' ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε.1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hε'_ratio : ε' / (1 - ε') ≤ 1 := by
    have hle : ε' ≤ 1 / 2 := min_le_right _ _
    rw [div_le_one (by linarith only [hle])]; linarith only [hle]
  have hlogI_eq : log (remTruncMinus n N x₀ Y ω) =
      remLogPartition Y ω - 2 * ((N - 1 : ℕ) : ℝ) * remMu n := by
    rw [← exp_remLogPartition_sub_eq_remTruncMinus_of_mem_remEventAPlus hm hn hN hAplus, log_exp]
  have hwidth_le : 2 * x₀ / (2 * (K : ℝ) + 1) ≤ 4 / L :=
    div_le_div₀ (by norm_num) (by linarith only [hx₀_le2]) hL_pos h2K_add_ge
  have herr_β : (1 + log (2 * (K : ℝ) + 1) +
        (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) / (β * log (m : ℝ)) ≤
      1 / L :=
    (div_le_div_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg (by norm_num)
        (log_nonneg (by linarith only [hK_ge2]))) (by positivity)) hη)
      (mul_pos hβ₀ hlog_pos) (mul_le_mul_of_nonneg_right hβ_ge hlog_pos.le)).trans hsmall_err
  have h14 : 1 / L + 4 / L = 5 / L := by ring
  have hmain : |remLogPartition Y ω - remBarE m n N| / (β * log (m : ℝ)) ≤ 12 / L := by
    by_cases hβ_le_x0 : β ≤ x₀
    · have habs := abs_log_remTruncMinus_sub_half_beta_sq_le hm hn hN (by omega) hx₀_pos hη
        hε'_mem hY hpos hAeps
      have hδ := remDeltaSharp_le_of_le (K := K) hm hn hN hx₀_pos hβ_le_x0
      have hδ2 : remDeltaSharp m n N K x₀ ^ 2 / 2 ≤
          (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (remDeltaSharp_nonneg _ _ _ _ _) hδ 2) (by norm_num)
      have hbase : |log (remTruncMinus n N x₀ Y ω) - β ^ 2 * log (m : ℝ) / 2| /
          (β * log (m : ℝ)) ≤ 5 / L := by
        have h1 : |log (remTruncMinus n N x₀ Y ω) - β ^ 2 * log (m : ℝ) / 2| ≤
            (1 + log (2 * (K : ℝ) + 1) +
              (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) +
              2 * x₀ * β * log (m : ℝ) / (2 * (K : ℝ) + 1) := by
          linarith only [habs, hε'_ratio, hδ2]
        have h2 := div_le_div_of_nonneg_right h1 (mul_pos hβ_pos hlog_pos).le
        rw [add_div, show (2 * x₀ * β * log (m : ℝ) / (2 * (K : ℝ) + 1)) / (β * log (m : ℝ)) =
            2 * x₀ / (2 * (K : ℝ) + 1) by field_simp [hβ_pos.ne', hlog_pos.ne']] at h2
        linarith only [h2, herr_β, hwidth_le, h14]
      by_cases hβ_le_sq2 : β ≤ sqrt 2
      · have hE : remLogPartition Y ω - remBarE m n N =
            log (remTruncMinus n N x₀ Y ω) - β ^ 2 * log (m : ℝ) / 2 := by
          rw [hlogI_eq, remBarE_eq_conj_form hm hn N, ite_eq_left hβ_le_sq2]; ring
        rw [hE]
        exact hbase.trans (div_le_div_of_nonneg_right (by norm_num) hL_pos.le)
      · have hsq2_lt_β : sqrt 2 < β := lt_of_not_ge hβ_le_sq2
        have hE : remLogPartition Y ω - remBarE m n N =
            (log (remTruncMinus n N x₀ Y ω) - β ^ 2 * log (m : ℝ) / 2) +
              (β - sqrt 2) ^ 2 / 2 * log (m : ℝ) := by
          rw [hlogI_eq, remBarE_eq_conj_form hm hn N, ite_eq_right hβ_le_sq2]
          have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
          nlinarith
        have htri : |remLogPartition Y ω - remBarE m n N| / (β * log (m : ℝ)) ≤
            |log (remTruncMinus n N x₀ Y ω) - β ^ 2 * log (m : ℝ) / 2| / (β * log (m : ℝ)) +
              (β - sqrt 2) ^ 2 / (2 * β) := by
          rw [hE]
          have hpos2 : 0 ≤ (β - sqrt 2) ^ 2 / 2 * log (m : ℝ) := by positivity
          have h1 := (abs_add_le (log (remTruncMinus n N x₀ Y ω) - β ^ 2 * log (m : ℝ) / 2)
            ((β - sqrt 2) ^ 2 / 2 * log (m : ℝ))).trans_eq (by rw [abs_of_nonneg hpos2])
          have h2 := div_le_div_of_nonneg_right h1 (mul_pos hβ_pos hlog_pos).le
          rw [add_div, show ((β - sqrt 2) ^ 2 / 2 * log (m : ℝ)) / (β * log (m : ℝ)) =
              (β - sqrt 2) ^ 2 / (2 * β) by field_simp [hβ_pos.ne', hlog_pos.ne']] at h2
          exact h2
        have hquad_le : (β - sqrt 2) ^ 2 / (2 * β) ≤ 2 / L := by
          have hsq_b : (β - sqrt 2) ^ 2 ≤ (2 / L) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hsq2_lt_β])
              (by linarith only [hβ_le_x0, hx₀_sub_le]) 2
          have h1 : (β - sqrt 2) ^ 2 / (2 * β) ≤ (2 / L) ^ 2 / 2 :=
            div_le_div₀ (by positivity) hsq_b two_pos (by linarith only [hsq2_ge1, hsq2_lt_β])
          have h2 : (2 / L) ^ 2 / 2 ≤ 2 / L := by
            rw [show (2 / L) ^ 2 / 2 = 2 / L ^ 2 by ring, div_le_div_iff₀ (by positivity) hL_pos]
            nlinarith only [hL_ge4]
          exact h1.trans h2
        have h52 : 5 / L + 2 / L ≤ 12 / L := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
        linarith only [htri, hbase, hquad_le, h52]
    · have hgt : x₀ < β := lt_of_not_ge hβ_le_x0
      have hsq2_lt_β : sqrt 2 < β := hx₀_gt_sq2.trans hgt
      have habs := abs_log_remTruncMinus_sub_cold_le hm (by omega) hx₀_pos hη hgt hε'_mem
        hY hpos hAeps
      have hbase : |log (remTruncMinus n N x₀ Y ω) -
            (x₀ * β * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ))| / (β * log (m : ℝ)) ≤ 5 / L := by
        have hq_nn : 0 ≤ (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 := by positivity
        have h1 : |log (remTruncMinus n N x₀ Y ω) -
              (x₀ * β * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ))| ≤
            (1 + log (2 * (K : ℝ) + 1) +
              (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) +
              2 * x₀ * β * log (m : ℝ) / (2 * (K : ℝ) + 1) := by
          linarith only [habs, hε'_ratio, hq_nn]
        have h2 := div_le_div_of_nonneg_right h1 (mul_pos hβ_pos hlog_pos).le
        rw [add_div, show (2 * x₀ * β * log (m : ℝ) / (2 * (K : ℝ) + 1)) / (β * log (m : ℝ)) =
            2 * x₀ / (2 * (K : ℝ) + 1) by field_simp [hβ_pos.ne', hlog_pos.ne']] at h2
        linarith only [h2, herr_β, hwidth_le, h14]
      have hE : remLogPartition Y ω - remBarE m n N =
          (log (remTruncMinus n N x₀ Y ω) - (x₀ * β * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ))) +
            ((x₀ - sqrt 2) * β - (x₀ ^ 2 / 2 - 1)) * log (m : ℝ) := by
        rw [hlogI_eq, remBarE_eq_conj_form hm hn N, ite_eq_right (not_le.mpr hsq2_lt_β)]; ring
      have htri : |remLogPartition Y ω - remBarE m n N| / (β * log (m : ℝ)) ≤
          |log (remTruncMinus n N x₀ Y ω) - (x₀ * β * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ))| /
              (β * log (m : ℝ)) +
            |(x₀ - sqrt 2) - (x₀ ^ 2 / 2 - 1) / β| := by
        rw [hE]
        have h1 := div_le_div_of_nonneg_right
          (abs_add_le (log (remTruncMinus n N x₀ Y ω) -
              (x₀ * β * log (m : ℝ) - x₀ ^ 2 / 2 * log (m : ℝ)))
            (((x₀ - sqrt 2) * β - (x₀ ^ 2 / 2 - 1)) * log (m : ℝ)))
          (mul_pos hβ_pos hlog_pos).le
        rw [add_div] at h1
        have h2 : |((x₀ - sqrt 2) * β - (x₀ ^ 2 / 2 - 1)) * log (m : ℝ)| / (β * log (m : ℝ)) =
            |(x₀ - sqrt 2) - (x₀ ^ 2 / 2 - 1) / β| := by
          rw [← abs_of_pos (mul_pos hβ_pos hlog_pos), ← abs_div]
          congr 1; field_simp [hβ_pos.ne', hlog_pos.ne']
        rwa [h2] at h1
      have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
      have hx2_le : (x₀ ^ 2 / 2 - 1) / β ≤ 4 / L := by
        have hnum : x₀ ^ 2 / 2 - 1 = (x₀ - sqrt 2) * (x₀ + sqrt 2) / 2 := by nlinarith only [hsq2]
        have hnum_le : x₀ ^ 2 / 2 - 1 ≤ 2 * (x₀ - sqrt 2) := by
          rw [hnum]; nlinarith only [hx₀_gt_sq2, hx₀_le2, hsq2_le]
        have h22 : 2 * (2 / L) = 4 / L := by ring
        have hstep1 := (div_le_div_of_nonneg_right hnum_le hβ_pos.le).trans
          (div_le_self (by linarith only [hx₀_gt_sq2]) (hsq2_ge1.trans hsq2_lt_β.le))
        linarith only [hstep1, hx₀_sub_le, h22]
      have hx2_nn : 0 ≤ (x₀ ^ 2 / 2 - 1) / β :=
        div_nonneg (by nlinarith only [hsq2, hx₀_gt_sq2, hsq2_ge1]) hβ_pos.le
      have hdiff_le : |(x₀ - sqrt 2) - (x₀ ^ 2 / 2 - 1) / β| ≤ 6 / L := by
        have h1 := abs_sub (x₀ - sqrt 2) ((x₀ ^ 2 / 2 - 1) / β)
        rw [abs_of_pos (sub_pos.mpr hx₀_gt_sq2), abs_of_nonneg hx2_nn] at h1
        have h24 : 2 / L + 4 / L = 6 / L := by ring
        linarith only [h1, hx₀_sub_le, hx2_le, h24]
      have h56 : 5 / L + 6 / L ≤ 12 / L := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
      linarith only [htri, hbase, hdiff_le, h56]
  have hdiv := div_le_div_of_nonneg_right hmain hβ_pos.le
  rw [show |remLogPartition Y ω - remBarE m n N| / (β * log (m : ℝ)) / β =
      |remLogPartition Y ω - remBarE m n N| / (β ^ 2 * log (m : ℝ)) by ring,
    show 12 / L / β = 12 * (1 / (β * L)) by ring] at hdiv
  have heps_nn : 0 ≤ ε / ((1 - ε) * β * log (m : ℝ)) :=
    div_nonneg hε.1.le (mul_nonneg (mul_nonneg (sub_pos.mpr hε.2).le hβ_pos.le) hlog_pos.le)
  exact hdiv.trans (by linarith only [heps_nn])

private lemma prop7_exponents_and_err {m K : ℕ} (hm : 2 ≤ m) {β₀ η : ℝ} (hβ₀ : 0 < β₀)
    (hL_ge4 : 4 ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hL_ge12β : 12 / β₀ ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hL_ge3l2 : 3 * log 2 ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hL_ge8l48 : 8 * log 48 ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hL_ge12 : 12 ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hK_le : (K : ℝ) ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hL_lt_K1 : log (m : ℝ) ^ ((1 : ℝ) / 4) < (K : ℝ) + 1)
    (hη_le : η ≤ sqrt (log (m : ℝ))) :
    let L := log (m : ℝ) ^ ((1 : ℝ) / 4)
    let x₀ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
    log 2 ≤ x₀ ^ 2 * log (m : ℝ) / (5 * (K : ℝ)) ∧
      (1 + log (2 * (K : ℝ) + 1) +
        (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) / (β₀ * log (m : ℝ)) ≤
        1 / L ∧
      1 - x₀ ^ 2 / 2 ≤ -(1 / (2 * L)) ∧
      (2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2) - 1 ≤ -(1 / (3 * L)) ∧
      η ≤ (1 / 12 : ℝ) * L ^ 3 ∧
      24 * exp (-(1 / 8 : ℝ) * L ^ 3) ≤ 1 / 2 := by
  have hlog_pos := log_natCast_pos_reg hm
  set L := log (m : ℝ) ^ ((1 : ℝ) / 4)
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  have hL2 : L ^ 2 = sqrt (log (m : ℝ)) := (rpow_quarter_pows hlog_pos.le).1
  have hL4 : L ^ 4 = log (m : ℝ) := (rpow_quarter_pows hlog_pos.le).2.2
  have hL_le_L3 : L ≤ L ^ 3 := by
    nlinarith only [hL_pos, show 1 ≤ L ^ 2 by nlinarith only [hL_ge4],
      show L ^ 3 = L * L ^ 2 by ring]
  have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by linarith only [hL_ge4, hL_lt_K1]
  have h2Km1_pos : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith only [hK_ge3]
  have h2Kp1_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by linarith only [hK_ge3]
  have h2Km1_ge : L ≤ 2 * (K : ℝ) - 1 := by linarith only [hL_ge4, hL_lt_K1]
  have h2Kp1_le : 2 * (K : ℝ) + 1 ≤ 3 * L := by linarith only [hK_le, hL_ge4]
  have h2Km1_le : 2 * (K : ℝ) - 1 ≤ 2 * L := by linarith only [hK_le]
  set x₀ : ℝ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsq2_le : sqrt 2 ≤ 3 / 2 := by rw [sqrt_le_iff]; norm_num
  have hx0_ge : sqrt 2 ≤ x₀ := by
    dsimp [x₀]; rw [le_div_iff₀ h2Km1_pos]; nlinarith [sqrt_pos.mpr two_pos]
  have hx0_le : x₀ ≤ 2 := by
    dsimp [x₀]; rw [div_le_iff₀ h2Km1_pos]; nlinarith only [hK_ge3, hsq2_le]
  have hx0_sq_eq : x₀ ^ 2 / 2 = (2 * (K : ℝ)) ^ 2 / (2 * (K : ℝ) - 1) ^ 2 := by
    dsimp [x₀]; rw [div_pow, mul_pow, hsq2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hK_pos : (0 : ℝ) < K := by linarith only [hK_ge3]
    rw [le_div_iff₀ (by positivity)]
    have h2_le_x02 : 2 ≤ x₀ ^ 2 := by
      simpa only [hsq2] using pow_le_pow_left₀ (sqrt_nonneg 2) hx0_ge 2
    have hlog2_pos : 0 < log 2 := log_pos one_lt_two
    have hL3_ge : 3 * log 2 ≤ L ^ 3 := by linarith only [hL_ge3l2, hL_le_L3]
    calc log 2 * (5 * (K : ℝ)) ≤ log 2 * (5 * L) :=
          mul_le_mul_of_nonneg_left (by linarith only [hK_le]) hlog2_pos.le
      _ ≤ 2 * (3 * log 2) * L := by nlinarith only [hlog2_pos, hL_pos]
      _ ≤ 2 * L ^ 3 * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3_ge (by norm_num)) hL_pos.le
      _ = 2 * log (m : ℝ) := by rw [← hL4]; ring
      _ ≤ x₀ ^ 2 * log (m : ℝ) := mul_le_mul_of_nonneg_right h2_le_x02 hlog_pos.le
  · have hlogK : log (2 * (K : ℝ) + 1) ≤ 3 * L :=
      (log_le_sub_one_of_pos h2Kp1_pos).trans (by linarith only [h2Kp1_le])
    have hq_le : (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 ≤ 8 * L ^ 2 := by
      have hfrac : 2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1) ≤ 4 * L := by
        rw [← hL2, div_le_iff₀ h2Kp1_pos]
        exact (mul_le_mul_of_nonneg_right (show 2 * x₀ ≤ 4 by linarith only [hx0_le])
          (sq_nonneg L)).trans (by nlinarith only [hL_pos, h2Km1_ge])
      linarith only [pow_le_pow_left₀ (by positivity) hfrac 2,
        show (4 * L) ^ 2 = 16 * L ^ 2 by ring]
    have hnum : 1 + log (2 * (K : ℝ) + 1) +
        (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 + η ≤ 12 * L ^ 2 := by
      have hη_L2 : η ≤ L ^ 2 := by rwa [hL2]
      nlinarith only [hL_ge4, hlogK, hq_le, hη_L2]
    rw [div_le_div_iff₀ (by positivity) hL_pos, one_mul]
    have hβL : 12 ≤ β₀ * L := by
      simpa only [mul_div_cancel₀ _ hβ₀.ne'] using mul_le_mul_of_nonneg_left hL_ge12β hβ₀.le
    calc (1 + log (2 * (K : ℝ) + 1) +
            (2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) * L ≤
          (12 * L ^ 2) * L := mul_le_mul_of_nonneg_right hnum hL_pos.le
      _ = 12 * L ^ 3 := by ring
      _ ≤ (β₀ * L) * L ^ 3 := mul_le_mul_of_nonneg_right hβL (by positivity)
      _ = β₀ * log (m : ℝ) := by rw [← hL4]; ring
  · rw [hx0_sq_eq, show 1 - (2 * (K : ℝ)) ^ 2 / (2 * (K : ℝ) - 1) ^ 2 =
        -(4 * (K : ℝ) - 1) / (2 * (K : ℝ) - 1) ^ 2 by field_simp [h2Km1_pos.ne']; ring,
      neg_div, neg_le_neg_iff]
    refine (one_div_le_one_div_of_le h2Km1_pos h2Km1_le).trans ?_
    rw [div_le_div_iff₀ h2Km1_pos (sq_pos_of_pos h2Km1_pos)]; nlinarith only [hK_ge3]
  · rw [show (2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2) - 1 =
        -(4 * (K : ℝ) + 1) / (2 * (K : ℝ) + 1) ^ 2 by
        dsimp [x₀]; rw [div_pow, mul_pow, hsq2]; field_simp [h2Km1_pos.ne', h2Kp1_pos.ne']; ring,
      neg_div, neg_le_neg_iff]
    refine (one_div_le_one_div_of_le h2Kp1_pos h2Kp1_le).trans ?_
    rw [div_le_div_iff₀ h2Kp1_pos (sq_pos_of_pos h2Kp1_pos)]; nlinarith only [hK_ge3]
  · have hη_L2 : η ≤ L ^ 2 := by rwa [hL2]
    nlinarith only [hη_L2, hL_ge12, sq_nonneg L]
  · have h1 := (exp_le_exp.mpr (by linarith only [hL_ge8l48, hL_le_L3] :
        -(1 / 8 : ℝ) * L ^ 3 ≤ -log 48)).trans_eq
      (by rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 48)])
    linarith only [h1]

private lemma prop7_prob_bound_at_k {m n N K : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hK : 2 ≤ K) {β₀ η ε : ℝ} (hβ₀ : 0 < β₀) (hβk : β₀ ≤ remBeta m n N) (hη_nn : 0 ≤ η)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hL_ge4 : 4 ≤ log (m : ℝ) ^ ((1 : ℝ) / 4))
    (h2Km1_ge : log (m : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (K : ℝ) - 1)
    (hstep : log 2 ≤ (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) ^ 2 * log (m : ℝ) / (5 * (K : ℝ)))
    (hsmall_err : (1 + log (2 * (K : ℝ) + 1) +
        (2 * (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) * sqrt (log (m : ℝ)) /
          (2 * (K : ℝ) + 1)) ^ 2 / 2 + η) / (β₀ * log (m : ℝ)) ≤
        1 / log (m : ℝ) ^ ((1 : ℝ) / 4))
    (hAplus_exp : 1 - (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) ^ 2 / 2 ≤
      -(1 / (2 * log (m : ℝ) ^ ((1 : ℝ) / 4))))
    (hAeps_exp : (2 * (K : ℝ) - 1) ^ 2 * (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) ^ 2 /
        (2 * (2 * (K : ℝ) + 1) ^ 2) - 1 ≤ -(1 / (3 * log (m : ℝ) ^ ((1 : ℝ) / 4))))
    (hη_le_L3 : η ≤ (1 / 12 : ℝ) * (log (m : ℝ) ^ ((1 : ℝ) / 4)) ^ 3)
    (h24_exp : 24 * exp (-(1 / 8 : ℝ) * (log (m : ℝ) ^ ((1 : ℝ) / 4)) ^ 3) ≤ 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : IsIIDLogChiSq n P Y)
    (hAplus_bd : 1 - P.real (remEventAPlus n N (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) Y) ≤
      2 * (m : ℝ) * exp (-(sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) ^ 2 / 2 * log (m : ℝ) + η))
    (hpos_k : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let x₀ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
        remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η))
    (hneg_k : ∀ j : ℤ, -(K : ℤ) ≤ j → j ≤ -1 →
      let x₀ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
      let v_j : ℝ := ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-v_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j))
    (hzero_k : (1 / 2 : ℝ) ≤
      remBinProb n N P Y (remBin (sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)) K 0)) :
    P.real {ω | |remLogPartition Y ω - remBarE m n N| / (remBeta m n N ^ 2 * log (m : ℝ)) >
        12 * (ε / ((1 - ε) * remBeta m n N * log (m : ℝ)) +
          1 / (remBeta m n N * log (m : ℝ) ^ ((1 : ℝ) / 4)))} ≤
      (1 + ε ^ (-2 : ℝ)) * exp (-(1 / 8 : ℝ) * log (m : ℝ) ^ ((3 : ℝ) / 4)) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog_pos := log_natCast_pos_reg hm
  set L := log (m : ℝ) ^ ((1 : ℝ) / 4)
  change η ≤ (1 / 12 : ℝ) * L ^ 3 at hη_le_L3
  change 24 * exp (-(1 / 8 : ℝ) * L ^ 3) ≤ 1 / 2 at h24_exp
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  have hL3 : L ^ 3 = log (m : ℝ) ^ ((3 : ℝ) / 4) := (rpow_quarter_pows hlog_pos.le).2.1
  have hL4 : L ^ 4 = log (m : ℝ) := (rpow_quarter_pows hlog_pos.le).2.2
  set x₀ := sqrt 2 * (2 * (K : ℝ)) / (2 * (K : ℝ) - 1)
  have hx0_pos : 0 < x₀ := by
    have h2K : (0 : ℝ) < 2 * (K : ℝ) - 1 := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith only [hK2]
    exact div_pos (mul_pos (sqrt_pos.mpr two_pos) (by positivity)) h2K
  set ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε.1 (by norm_num)
  have hε_nn : 0 ≤ ε ^ (-2 : ℝ) := rpow_nonneg hε.1.le _
  have hsub : {ω | |remLogPartition Y ω - remBarE m n N| / (remBeta m n N ^ 2 * log (m : ℝ)) >
        12 * (ε / ((1 - ε) * remBeta m n N * log (m : ℝ)) + 1 / (remBeta m n N * L))} ⊆
      (remEventAPlus n N x₀ Y)ᶜ ∪ (remEventAEps n N K x₀ ε' P Y)ᶜ := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    exact not_lt_of_ge (prop7_pointwise_bound hm hn hN hK hβ₀ hβk hη_nn hε hL_ge4 h2Km1_ge
      hsmall_err hY hpos_k hnot.1 hnot.2) hω
  have hP_le : P.real {ω | |remLogPartition Y ω - remBarE m n N| /
        (remBeta m n N ^ 2 * log (m : ℝ)) >
      12 * (ε / ((1 - ε) * remBeta m n N * log (m : ℝ)) + 1 / (remBeta m n N * L))} ≤
      (1 - P.real (remEventAPlus n N x₀ Y)) + (1 - P.real (remEventAEps n N K x₀ ε' P Y)) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [measureReal_compl_eq_one_sub_of_nullMeasurable (nullMeasurableSet_remEventAPlus _ hY),
      measureReal_compl_eq_one_sub_of_nullMeasurable (nullMeasurableSet_remEventAEps _ _ hY)]
  have hP1 : 1 - P.real (remEventAPlus n N x₀ Y) ≤ (1 / 2 : ℝ) * exp (-(1 / 8 : ℝ) * L ^ 3) := by
    have hrew : 2 * (m : ℝ) * exp (-x₀ ^ 2 / 2 * log (m : ℝ) + η) =
        2 * exp ((1 - x₀ ^ 2 / 2) * log (m : ℝ) + η) := by
      conv_lhs => rw [mul_assoc]; arg 2; arg 1; rw [← exp_log hm_pos]
      rw [← exp_add]; congr 2; ring
    rw [hrew] at hAplus_bd
    have hexp_le : (1 - x₀ ^ 2 / 2) * log (m : ℝ) + η ≤ -(1 / 4 : ℝ) * L ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hAplus_exp hlog_pos.le
      rw [show -(1 / (2 * L)) * log (m : ℝ) = -(1 / 2 : ℝ) * L ^ 3 by
        rw [← hL4]; field_simp [hL_pos.ne']] at h1
      linarith only [h1, hη_le_L3, pow_nonneg hL_pos.le 3]
    have h2 : 2 * exp (-(1 / 4 : ℝ) * L ^ 3) ≤ (1 / 2 : ℝ) * exp (-(1 / 8 : ℝ) * L ^ 3) := by
      rw [show -(1 / 4 : ℝ) * L ^ 3 = -(1 / 8 : ℝ) * L ^ 3 + -(1 / 8 : ℝ) * L ^ 3 by ring, exp_add]
      nlinarith only [h24_exp, exp_pos (-(1 / 8 : ℝ) * L ^ 3)]
    exact hAplus_bd.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) (by norm_num)).trans
      h2)
  have hP2 : 1 - P.real (remEventAEps n N K x₀ ε' P Y) ≤
      (1 / 2 : ℝ) * (1 + ε ^ (-2 : ℝ)) * exp (-(1 / 8 : ℝ) * L ^ 3) := by
    have hraw := one_sub_measureReal_remEventAEps_le_nonasymptotic hm (by omega) hx0_pos
      hη_nn hstep hY (fun j hj1 hjK ↦ (hpos_k j hj1 hjK).1) hneg_k hzero_k hε'_pos
    have hε'_rpow : ε' ^ (-2 : ℝ) ≤ 4 * (1 + ε ^ (-2 : ℝ)) := by
      by_cases hle : ε ≤ 1 / 2
      · rw [show ε' = ε from min_eq_left hle]; linarith only [hε_nn]
      · rw [show ε' = 1 / 2 from min_eq_right (le_of_not_ge hle),
          show ((1 / 2 : ℝ) ^ (-2 : ℝ)) = 4 by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
            norm_num]
        linarith only [hε_nn]
    have hm_inv : (m : ℝ) ^ (-1 : ℝ) *
        exp (((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ) + η) =
        exp (((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2) - 1) *
          log (m : ℝ) + η) := by
      rw [rpow_def_of_pos hm_pos, ← exp_add]; congr 1; ring
    rw [mul_assoc (6 * ε' ^ (-2 : ℝ)), hm_inv] at hraw
    have hexp_le : ((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2) - 1) *
        log (m : ℝ) + η ≤ -(1 / 4 : ℝ) * L ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right hAeps_exp hlog_pos.le
      rw [show -(1 / (3 * L)) * log (m : ℝ) = -(1 / 3 : ℝ) * L ^ 3 by
        rw [← hL4]; field_simp [hL_pos.ne']] at h1
      linarith only [h1, hη_le_L3]
    calc 1 - P.real (remEventAEps n N K x₀ ε' P Y) ≤
          6 * (4 * (1 + ε ^ (-2 : ℝ))) * exp (-(1 / 4 : ℝ) * L ^ 3) :=
        hraw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hε'_rpow (by norm_num))
          (exp_le_exp.mpr hexp_le) (exp_pos _).le (by linarith only [hε_nn]))
      _ = (1 + ε ^ (-2 : ℝ)) * (24 * exp (-(1 / 8 : ℝ) * L ^ 3)) * exp (-(1 / 8 : ℝ) * L ^ 3) := by
        rw [show -(1 / 4 : ℝ) * L ^ 3 = -(1 / 8 : ℝ) * L ^ 3 + -(1 / 8 : ℝ) * L ^ 3 by ring,
          exp_add]; ring
      _ ≤ (1 + ε ^ (-2 : ℝ)) * (1 / 2 : ℝ) * exp (-(1 / 8 : ℝ) * L ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h24_exp (by linarith only [hε_nn]))
          (exp_pos _).le
      _ = (1 / 2 : ℝ) * (1 + ε ^ (-2 : ℝ)) * exp (-(1 / 8 : ℝ) * L ^ 3) := by ring
  rw [← hL3]
  have he : 0 < exp (-(1 / 8 : ℝ) * L ^ 3) := exp_pos _
  exact hP_le.trans ((add_le_add hP1 hP2).trans (by nlinarith only [hε_nn, he]))

/-- **Proposition 8 (`prop:moderate:cold`)** (`3_REM_results.tex:168-180` and
`52_REM_moderate_proof_body.tex:1597-1848`):
in the moderate-to-cold regime $\beta = \Omega(1)$ with $\log m = o(N^{1/3})$ and $N = o(n^3)$,
there exist universal constants $C, c > 0$ such that eventually, uniformly over all probability
spaces $(\Omega, P)$ and i.i.d. $\frac{1}{2}\log(\frac{1}{n}\chi^2_n)$ arrays $Y$ and every
$\epsilon \in (0, 1)$,
$$\mathbb{P}\!\left(\frac{|\mathcal{E} - \bar{\mathcal{E}}|}{\beta^2 \log m} >
  C \left(\frac{\epsilon}{(1 - \epsilon) \beta \log m} +
    \frac{1}{\beta (\log m)^{1/4}}\right)\right) \le
  (1 + \epsilon^{-2}) e^{-c (\log m)^{3/4}}.$$ -/
theorem prop_moderate_cold :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop →
        Tendsto n l atTop →
        Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {Y : Fin (m k) → Fin (N k - 1) → Ω → ℝ},
            IsIIDLogChiSq (n k) P Y →
            ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
              P.real {ω | |remLogPartition Y ω - remBarE (m k) (n k) (N k)| /
                  (remBeta (m k) (n k) (N k) ^ 2 * log (m k : ℝ)) >
                C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * log (m k : ℝ)) +
                  1 / (remBeta (m k) (n k) (N k) * log (m k : ℝ) ^ ((1 : ℝ) / 4)))} ≤
                (1 + ε ^ (-2 : ℝ)) * exp (-c * log (m k : ℝ) ^ ((3 : ℝ) / 4)) := by
  refine ⟨12, 1 / 8, by norm_num, by norm_num, fun {ι} {l} {m} {n} {N} hm hn hN hβ_lo hmN hNn ↦ ?_⟩
  obtain ⟨β₀, hβ₀, hβ_ev⟩ := hβ_lo
  obtain ⟨A₁, a₁, _, ha₁, hpos_na⟩ := remBinProb_pos_bounds_nonasymptotic
  obtain ⟨A₂, a₂, _, ha₂, hneg_na⟩ := remBinProb_neg_bounds_nonasymptotic
  obtain ⟨A₃, a₃, a'₃, C₁₃, C₂₃, _, ha₃, ha'₃, _, _, hzero_na⟩ :=
    remBinProb_zero_lower_nonasymptotic
  obtain ⟨a'₄, C₁₄, C₂₄, ha'₄, _, _, hAplus_na⟩ :=
    one_sub_measureReal_remEventAPlus_le_nonasymptotic
  let L : ι → ℝ := fun k ↦ log (m k : ℝ) ^ ((1 : ℝ) / 4)
  let K : ι → ℕ := fun k ↦ max 2 ⌊L k⌋₊
  let x₀ : ι → ℝ := fun k ↦ sqrt 2 * (2 * (K k : ℝ)) / (2 * (K k : ℝ) - 1)
  have hL_top : Tendsto L l atTop := tendsto_log_rpow_quarter_atTop hm
  have hx₀_bounds : ∀ k, sqrt 2 ≤ x₀ k ∧ x₀ k ≤ 2 := fun k ↦ by
    have hK2 : (2 : ℝ) ≤ (K k : ℝ) := by exact_mod_cast le_max_left 2 ⌊L k⌋₊
    have h2K : (0 : ℝ) < 2 * (K k : ℝ) - 1 := by linarith only [hK2]
    have hsq2_le : sqrt 2 ≤ 3 / 2 := by rw [sqrt_le_iff]; norm_num
    refine ⟨?_, ?_⟩
    · dsimp only [x₀]; rw [le_div_iff₀ h2K]; nlinarith [sqrt_pos.mpr two_pos]
    · dsimp only [x₀]; rw [div_le_iff₀ h2K]; nlinarith only [hK2, hsq2_le]
  obtain ⟨hratio_zero, hM_div_n, hM_o_N6, h2M6_o, hcr1, hcr2, hη₀_o, hlogM_o⟩ :=
    prop7_scaling_limits hm hn hN hmN hNn (Eventually.of_forall hx₀_bounds)
  let M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
  let w : ι → ℝ := fun k ↦ M k / (2 * (K k : ℝ) + 1)
  let C₁max : ℝ := max 78 (max C₁₃ C₁₄)
  let η : ι → ℝ := fun k ↦ max 0 (C₁max * (M k * (1 + M k) / (n k : ℝ) +
    (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) +
    log (4 * sqrt (2 * Real.pi) * (M k + 1)))
  have hη_nn : ∀ k, 0 ≤ η k := fun _ ↦ le_max_left _ _
  have hη_o : η =o[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    (IsBigO.of_bound 1 <| Eventually.of_forall fun k ↦ by
      rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hη_nn k)]
      exact max_le (abs_nonneg _) (le_abs_self _)).trans_isLittleO
      ((hη₀_o.const_mul_left C₁max).add hlogM_o)
  have hΔ_zero : Tendsto (fun k ↦ M k / (n k : ℝ) +
      6 * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) := by
    have h6 : Tendsto (fun k ↦ 6 * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) := by
      simpa only [mul_zero] using (hratio_zero.const_mul 6).congr fun _ ↦ (mul_div_assoc _ _ _).symm
    simpa only [M, add_zero] using hM_div_n.add h6
  have h3_le_exp2 : exp (-2) ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ exp 2 := by
      nlinarith [add_one_le_exp (1 : ℝ), show exp 2 = exp 1 * exp 1 by rw [← exp_add]; norm_num]
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
  let amin := min a₁ (min a₂ a₃); let Amax := max A₁ (max A₂ A₃)
  let a'min := min a'₃ a'₄; let C₂max := max C₂₃ C₂₄
  have hcrA : Tendsto (fun k ↦ Amax * ((1 + (2 * M k + 6) ^ 3) /
      sqrt ((N k - 1 : ℕ) : ℝ))) l (𝓝 0) := by simpa only [mul_zero] using hcr1.const_mul Amax
  have hcrC2 : Tendsto (fun k ↦ C₂max * ((1 + M k ^ 3) / sqrt (N k : ℝ))) l (𝓝 0) := by
    simpa only [mul_zero] using hcr2.const_mul C₂max
  let L₀ : ℝ := max 12 (max (12 / β₀) (max (3 * log 2) (8 * log 48)))
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 2), hL_top.eventually (eventually_ge_atTop L₀),
    hβ_ev, hratio_zero.eventually (Iio_mem_nhds zero_lt_one),
    hΔ_zero.eventually (Iio_mem_nhds zero_lt_one),
    h2M6_o.bound (lt_min ha₁ (lt_min ha₂ ha₃)), hM_o_N6.bound (lt_min ha'₃ ha'₄),
    hcrA.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hcrC2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hη_o.bound zero_lt_one] with
    k hmk hnk hNk hLk hβk hsm hΔk h2Mk hMa'k hcrAk hcrC2k hηk
  have hlog_pos := log_natCast_pos_reg hmk
  have hL2 : L k ^ 2 = sqrt (log (m k : ℝ)) := (rpow_quarter_pows hlog_pos.le).1
  have hL_ge12 : 12 ≤ L k := (le_max_left _ _).trans hLk
  have hL_ge4 : 4 ≤ L k := by linarith only [hL_ge12]
  have hL_ge12β : 12 / β₀ ≤ L k := ((le_max_left _ _).trans (le_max_right _ _)).trans hLk
  have hL_ge3l2 : 3 * log 2 ≤ L k :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLk
  have hL_ge8l48 : 8 * log 48 ≤ L k :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLk
  have hL_pos : 0 < L k := by linarith only [hL_ge4]
  have hfl_ge4 : 4 ≤ ⌊L k⌋₊ := Nat.le_floor (by exact_mod_cast hL_ge4)
  have hK_eq_fl : K k = ⌊L k⌋₊ := max_eq_right (by omega)
  have hK_ge2 : 2 ≤ K k := by omega
  have hK_le_L : (K k : ℝ) ≤ L k := by rw [hK_eq_fl]; exact Nat.floor_le hL_pos.le
  have hL_lt_K1 : L k < (K k : ℝ) + 1 := by rw [hK_eq_fl]; exact Nat.lt_floor_add_one (L k)
  have h2Km1_ge : L k ≤ 2 * (K k : ℝ) - 1 := by linarith only [hL_ge4, hL_lt_K1]
  obtain ⟨hx0_ge, _⟩ := hx₀_bounds k
  have hx0_pos : 0 < x₀ k := (sqrt_pos.mpr two_pos).trans_le hx0_ge
  have hM_nn : 0 ≤ M k := mul_nonneg hx0_pos.le (sqrt_nonneg _)
  have hw_ge4 : 4 ≤ w k := by
    dsimp only [w, M]; rw [← hL2, le_div_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ x₀ k := (one_le_sqrt.mpr (by norm_num)).trans hx0_ge
    nlinarith only [hL_ge12, h1,
      show 2 * (K k : ℝ) + 1 ≤ 3 * L k by linarith only [hK_le_L, hL_ge4]]
  have hΔ_le_w : M k / (n k : ℝ) + 6 * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) ≤ w k / 2 :=
    by linarith only [(hΔk : M k / (n k : ℝ) + 6 * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) < 1),
      hw_ge4]
  have hgapk : exp (-(w k ^ 2 / 2)) ≤ 1 / 3 :=
    (exp_le_exp.mpr (by nlinarith only [hw_ge4])).trans h3_le_exp2
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith only [hM_nn]),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at h2Mk
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hM_nn,
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hMa'k
  rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (hη_nn k),
    abs_of_nonneg (sqrt_nonneg _)] at hηk
  obtain ⟨hstep, hsmall_err, hAplus_exp, hAeps_exp, hη_le_L3, h24_exp⟩ :=
    prop7_exponents_and_err hmk hβ₀ hL_ge4 hL_ge12β hL_ge3l2 hL_ge8l48 hL_ge12 hK_le_L hL_lt_K1 hηk
  have hc_of {a₀ : ℝ} (h : amin ≤ a₀) :=
    h2Mk.trans (mul_le_mul_of_nonneg_right h (rpow_nonneg (Nat.cast_nonneg _) _))
  have ha'_of {a₀ : ℝ} (h : a'min ≤ a₀) :=
    hMa'k.trans (mul_le_mul_of_nonneg_right h (rpow_nonneg (Nat.cast_nonneg _) _))
  have hA_of {A₀ : ℝ} (h : A₀ ≤ Amax) :
      A₀ * (1 + (2 * M k + 6) ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (sqrt_nonneg _)).trans (by simpa only [mul_div_assoc] using hcrAk.le)
  have hC2_of {C₀ : ℝ} (h : C₀ ≤ C₂max) : C₀ * (1 + M k ^ 3) / sqrt (N k : ℝ) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (sqrt_nonneg _)).trans (by simpa only [mul_div_assoc] using hcrC2k.le)
  have hbase_nn : 0 ≤ M k * (1 + M k) / (n k : ℝ) +
      (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) :=
    add_nonneg (by positivity) (div_nonneg (by positivity) (rpow_nonneg (Nat.cast_nonneg _) _))
  have hlogC_nn : 0 ≤ log (4 * sqrt (2 * Real.pi) * (M k + 1)) :=
    log_nonneg (by nlinarith [one_le_sqrt.mpr (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * π)])
  have hη_ge78 : 78 * (M k * (1 + M k) / (n k : ℝ) +
      (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) +
      log (4 * sqrt (2 * Real.pi) * (M k + 1)) ≤ η k :=
    (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left 78 _) hbase_nn) _).trans
      (le_max_right 0 _)
  have hη_geC14 : C₁₄ * (M k * (1 + M k) / (n k : ℝ) +
      (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) ≤ η k :=
    ((mul_le_mul_of_nonneg_right ((le_max_right C₁₃ C₁₄).trans (le_max_right 78 _)) hbase_nn).trans
      (by linarith only [hlogC_nn])).trans (le_max_right 0 _)
  intro Ω _ P Y hY ε hε
  have hAplus_bd : 1 - P.real (remEventAPlus (n k) (N k) (x₀ k) Y) ≤
      2 * (m k : ℝ) * exp (-(x₀ k) ^ 2 / 2 * log (m k : ℝ) + η k) := by
    refine (hAplus_na hmk hNk hsm.le hx0_pos.le (ha'_of (min_le_right _ _))
      (hC2_of (le_max_right _ _)) hY).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (by positivity))
    dsimp only [M] at hη_geC14; linarith only [hη_geC14]
  have hpos_k : ∀ j : ℤ, 1 ≤ j → j ≤ (K k : ℤ) →
      let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K k : ℝ) + 1)) * x₀ k
      exp (-u_j ^ 2 / 2 * log (m k : ℝ) - η k) ≤
          remBinProb (n k) (N k) P Y (remBin (x₀ k) (K k) j) ∧
        remBinProb (n k) (N k) P Y (remBin (x₀ k) (K k) j) ≤
          exp (-u_j ^ 2 / 2 * log (m k : ℝ) + η k) := fun j hj1 hjK ↦ by
    obtain ⟨hlo, hhi⟩ := hpos_na hmk hNk (by omega) hsm.le hx0_pos hΔ_le_w
      (hc_of (min_le_left _ _)) (hA_of (le_max_left _ _)) hgapk hY hj1 hjK
    exact ⟨(exp_le_exp.mpr (by linarith only [hη_ge78])).trans hlo,
      hhi.trans (exp_le_exp.mpr (by linarith only [hη_ge78]))⟩
  have hneg_k : ∀ j : ℤ, -(K k : ℤ) ≤ j → j ≤ -1 →
      let v_j : ℝ := ((2 * (j : ℝ) + 1) / (2 * (K k : ℝ) + 1)) * x₀ k
      exp (-v_j ^ 2 / 2 * log (m k : ℝ) - η k) ≤
        remBinProb (n k) (N k) P Y (remBin (x₀ k) (K k) j) := fun j hjK hj1 ↦ by
    obtain ⟨hlo, _⟩ := hneg_na hmk hNk (by omega) hsm.le hx0_pos hΔ_le_w
      (hc_of ((min_le_right _ _).trans (min_le_left _ _)))
      (hA_of ((le_max_left _ _).trans (le_max_right _ _))) hgapk hY hjK hj1
    exact (exp_le_exp.mpr (by linarith only [hη_ge78])).trans hlo
  have hzero_k : (1 / 2 : ℝ) ≤ remBinProb (n k) (N k) P Y (remBin (x₀ k) (K k) 0) := by
    obtain ⟨_, hz2⟩ := hzero_na (K := K k) hmk hNk hsm.le hx0_pos hΔ_le_w
      (hc_of ((min_le_right _ _).trans (min_le_right _ _)))
      (hA_of ((le_max_right _ _).trans (le_max_right _ _))) (ha'_of (min_le_left _ _))
      (hC2_of (le_max_left _ _)) hY
    linarith only [hz2, (exp_le_exp.mpr (by nlinarith only [hw_ge4]) :
      exp (-(w k ^ 2 / 8)) ≤ exp (-2)).trans h3_le_exp2]
  simpa only [neg_div] using prop7_prob_bound_at_k hmk hnk hNk hK_ge2 hβ₀ hβk (hη_nn k) hε hL_ge4
    h2Km1_ge hstep hsmall_err hAplus_exp hAeps_exp hη_le_L3 h24_exp hY hAplus_bd hpos_k hneg_k
    hzero_k

/-- Complementary high-probability form of Proposition 8 (`prop:moderate:cold`):
$\mathbb{P}\!\left(\frac{|\mathcal{E} - \bar{\mathcal{E}}|}{\beta^2 \log m} \le
  C \left(\frac{\epsilon}{(1 - \epsilon) \beta \log m} +
    \frac{1}{\beta (\log m)^{1/4}}\right)\right) \ge
  1 - (1 + \epsilon^{-2}) e^{-c (\log m)^{3/4}}$. -/
theorem prop_moderate_cold_ge :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ι : Type*} {l : Filter ι} {m n N : ι → ℕ},
        Tendsto m l atTop → Tendsto n l atTop → Tendsto N l atTop →
        (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ k in l, β₀ ≤ remBeta (m k) (n k) (N k)) →
        (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)) →
        (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3) →
        ∀ᶠ k in l,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {Y : Fin (m k) → Fin (N k - 1) → Ω → ℝ},
            IsIIDLogChiSq (n k) P Y →
            ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 →
              1 - (1 + ε ^ (-2 : ℝ)) * exp (-c * log (m k : ℝ) ^ ((3 : ℝ) / 4)) ≤
                P.real {ω | |remLogPartition Y ω - remBarE (m k) (n k) (N k)| /
                    (remBeta (m k) (n k) (N k) ^ 2 * log (m k : ℝ)) ≤
                  C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * log (m k : ℝ)) +
                    1 / (remBeta (m k) (n k) (N k) * log (m k : ℝ) ^ ((1 : ℝ) / 4)))} := by
  obtain ⟨C, c, hC, hc, hprop⟩ := prop_moderate_cold
  refine ⟨C, c, hC, hc, fun {ι} {l} {m} {n} {N} hm hn hN hβ_lo hmN hNn ↦ ?_⟩
  filter_upwards [hprop hm hn hN hβ_lo hmN hNn] with k hk Ω _ P Y hY ε hε
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  set S : Set Ω := {ω | |remLogPartition Y ω - remBarE (m k) (n k) (N k)| /
    (remBeta (m k) (n k) (N k) ^ 2 * log (m k : ℝ)) ≤
    C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * log (m k : ℝ)) +
      1 / (remBeta (m k) (n k) (N k) * log (m k : ℝ) ^ ((1 : ℝ) / 4)))}
  have hS_null : NullMeasurableSet S P :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((AEMeasurable.remLogPartition fun i j ↦ hY.aemeasurable i j).sub
        aemeasurable_const)).div_const _).nullMeasurable measurableSet_Iic
  have h1 := measureReal_compl_eq_one_sub_of_nullMeasurable hS_null
  rw [show Sᶜ = {ω | |remLogPartition Y ω - remBarE (m k) (n k) (N k)| /
      (remBeta (m k) (n k) (N k) ^ 2 * log (m k : ℝ)) >
      C * (ε / ((1 - ε) * remBeta (m k) (n k) (N k) * log (m k : ℝ)) +
        1 / (remBeta (m k) (n k) (N k) * log (m k : ℝ) ^ ((1 : ℝ) / 4)))} by ext ω; simp [S]] at h1
  linarith only [hk hY hε, h1]

end Proposition8

end Papers.arxiv_2607_04047

end
