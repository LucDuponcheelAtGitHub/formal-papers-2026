module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.JointMeasurability
public import Papers.arxiv_2602_12534.GradientSamplerBounds
public import Papers.arxiv_2602_12534.GradientSamplerSecondMoment
public import Papers.arxiv_2602_12534.PerturbedNLLCloseness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Phase II Parameter Schedules, Monotonicity, and Block Independence

Shared parameter schedules, assumption monotonicity lemmas, `iIndepFun` slice combinators, and
explicit complexity / threshold bounds used in `PhaseTwoPSGD`, `ReductionTheorem` (`thm:reduction`),
`MainTheorem` (`thm:main`), and `GaussianAndKnownSet` (`cor:Gaussian`, `cor:knownSurvivalSet`) of
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved
under standard Lean axioms:

1. **Assumption monotonicity & log/rpow helpers**: `HasFeatureMomentBounds.mono`,
   `HasIdentifiableObsSecondMoment.mono`, `HasSurvivalMass.mono`, `one_add_log_mul_le_of_four_mul`,
   `one_add_log_inv_mul_rpow_eighth_le`, `norm_gradPerturbedNLL_wStar_le_of_radius_rpow`, and
   `norm_wStar_sub_isMinOn_le_of_radius_rpow`.
2. **Block independence plumbing**: `iIndepFun_sumElim`, `iIndepFun_of_disjoint_slices`, and
   `hasLaw_gradientSamplerSeed_of_indep`.
3. **Explicit parameter schedules & bounds**: `olsWarmStartSampleSize`, `psgdBoosterReps`,
   `psgdSecondMomentSq`, `psgdMuG`, `psgdBetaGCoeff`, `psgdHorizon`, `psgdBaseEpsReq`,
   `psgdStepCap`, and `reductionEpsReq`, together with explicit complexity inequalities.

## Main declarations

- `Papers.«arxiv-2602.12534».HasFeatureMomentBounds.mono`
- `Papers.«arxiv-2602.12534».HasIdentifiableObsSecondMoment.mono`
- `Papers.«arxiv-2602.12534».iIndepFun_sumElim`
- `Papers.«arxiv-2602.12534».iIndepFun_of_disjoint_slices`
- `Papers.«arxiv-2602.12534».olsWarmStartSampleSize`, `Papers.«arxiv-2602.12534».psgdBoosterReps`
- `Papers.«arxiv-2602.12534».psgdHorizon`, `Papers.«arxiv-2602.12534».psgdBaseEpsReq`
- `Papers.«arxiv-2602.12534».psgdStepCap`, `Papers.«arxiv-2602.12534».reductionEpsReq`
- `Papers.«arxiv-2602.12534».reductionEpsReq_ge_exp_poly`

## Source correspondence

- `thm:reduction` (`main.tex` L1550--1615, L2766--2802), `alg:wStar` (`main.tex` L392--509).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Assumption monotonicity and elementary log / rpow bounds -/

section MonotonicityAndBounds

/-- Monotonicity of `HasFeatureMomentBounds` in the second and fourth moment bounds. -/
theorem HasFeatureMomentBounds.mono {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ Λ' M M' : ℝ} (hmom : HasFeatureMomentBounds D Λ M) (hΛ : Λ ≤ Λ') (hM : M ≤ M') :
    HasFeatureMomentBounds D Λ' M' := by
  have hΛ0 := hmom.1; have hM0 := hmom.2.1
  refine ⟨hΛ0.trans hΛ, hM0.trans hM, hmom.2.2.1, hmom.2.2.2.1, fun v hv ↦ ?_⟩
  obtain ⟨h2, h4⟩ := hmom.2.2.2.2 v hv
  exact ⟨h2.trans (pow_le_pow_left₀ hΛ0 hΛ 2), h4.trans (pow_le_pow_left₀ hM0 hM 4)⟩

/-- Antitonicity of `HasIdentifiableObsSecondMoment` in the lower eigenvalue threshold
$\rho > 0$. -/
theorem HasIdentifiableObsSecondMoment.mono {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {ρ ρ' : ℝ}
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ ρ) :
    HasIdentifiableObsSecondMoment D wStar SStar ρ' := by
  refine ⟨hρ'0, fun v ↦ ?_⟩
  have h1 : ρ' ^ 2 * ‖v‖ ^ 2 ≤ ρ ^ 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ'0.le hρ' 2) (sq_nonneg _)
  exact h1.trans (hcons.2 v)

/-- Antitonicity of `HasSurvivalMass` in $\alpha \in (0, 1]$. -/
theorem HasSurvivalMass.mono {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α α' : ℝ}
    (hmass : HasSurvivalMass D wStar SStar α) (hα'0 : 0 < α') (hα' : α' ≤ α) :
    HasSurvivalMass D wStar SStar α' :=
  ⟨hα'0, hα'.trans hmass.2.1, hα'.trans hmass.2.2⟩

/-- Elementary log-linear horizon inequality: if $B \ge 1$ and $4 B (1 + \log(4 B)) \le T$, then
$B (1 + \log T) \le T$. -/
theorem one_add_log_mul_le_of_four_mul {B T : ℝ} (hB : 1 ≤ B)
    (hT : 4 * B * (1 + Real.log (4 * B)) ≤ T) :
    B * (1 + Real.log T) ≤ T := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have h4B1 : 1 ≤ 4 * B := by linarith
  have hlog4B : 0 ≤ Real.log (4 * B) := Real.log_nonneg h4B1
  set L₀ := 1 + Real.log (4 * B)
  have hL₀1 : 1 ≤ L₀ := by dsimp [L₀]; linarith
  set T₀ := 4 * B * L₀
  have hT₀_pos : 0 < T₀ := by positivity
  have hT_pos : 0 < T := hT₀_pos.trans_le hT
  have hlog_L₀ : Real.log L₀ ≤ Real.log (4 * B) :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL₀1)).trans_eq (by dsimp [L₀]; ring)
  have hlog_T₀ : 1 + Real.log T₀ ≤ 2 * L₀ := by
    dsimp only [T₀]
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hL₀1).ne']
    dsimp only [L₀] at *; linarith
  have hlog_div : Real.log (T / T₀) ≤ T / T₀ :=
    (Real.log_le_sub_one_of_pos (div_pos hT_pos hT₀_pos)).trans (by linarith)
  have hlog_T : 1 + Real.log T ≤ 2 * L₀ + T / T₀ := by
    conv_lhs =>
      rw [show T = T₀ * (T / T₀) by field_simp [hT₀_pos.ne'],
        Real.log_mul hT₀_pos.ne' (div_pos hT_pos hT₀_pos).ne']
    linarith
  have h1 : B * (2 * L₀) = T₀ / 2 := by dsimp [T₀]; ring
  have h2 : B * (T / T₀) ≤ T / 4 := by
    rw [show B * (T / T₀) = T * (B / (4 * B * L₀)) by dsimp [T₀]; ring]
    have hdiv : B / (4 * B * L₀) ≤ 1 / 4 := by
      rw [show B / (4 * B * L₀) = (1 / 4) / L₀ by field_simp [hB0.ne']]
      exact div_le_self (by norm_num) hL₀1
    nlinarith
  calc B * (1 + Real.log T) ≤ B * (2 * L₀ + T / T₀) := mul_le_mul_of_nonneg_left hlog_T hB0.le
    _ = B * (2 * L₀) + B * (T / T₀) := by ring
    _ ≤ T / 2 + T / 4 := by linarith
    _ ≤ T := by linarith

/-- Bound $(1 + \log(1/\varepsilon)) \varepsilon^{1/8} \le 9$ for $\varepsilon \in (0, 1]$. -/
theorem one_add_log_inv_mul_rpow_eighth_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 + Real.log (1 / ε)) * ε ^ (1 / 8 : ℝ) ≤ 9 := by
  have hlog := Real.log_le_rpow_div (one_div_nonneg.mpr hε0.le) (by norm_num : (0 : ℝ) < 1 / 8)
  rw [one_div, Real.inv_rpow hε0.le] at hlog
  have hlog' : Real.log (1 / ε) ≤ 8 * (ε ^ (1 / 8 : ℝ))⁻¹ := by
    rw [one_div]; linarith
  have hmul : Real.log (1 / ε) * ε ^ (1 / 8 : ℝ) ≤ 8 := by
    calc Real.log (1 / ε) * ε ^ (1 / 8 : ℝ)
        ≤ (8 * (ε ^ (1 / 8 : ℝ))⁻¹) * ε ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog' (Real.rpow_nonneg hε0.le _)
      _ = 8 := by rw [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hε0 _).ne', mul_one]
  have hpow : ε ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  linarith

private lemma rpow_one_six_mul_sqrt_log_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (1 / ε)) ≤ 3 * ε ^ (1 / 24 : ℝ) := by
  have hlog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hlog := Real.log_le_rpow_div (one_div_nonneg.mpr hε0.le) (by norm_num : (0 : ℝ) < 1 / 6)
  rw [one_div, Real.inv_rpow hε0.le] at hlog
  have hsqrt : Real.sqrt (Real.log (1 / ε)) ≤ Real.sqrt 6 * (ε ^ (1 / 12 : ℝ))⁻¹ := by
    have h1 : Real.log (1 / ε) ≤ 6 * ((ε ^ (1 / 12 : ℝ))⁻¹) ^ 2 := by
      have heq : 6 * ((ε ^ (1 / 12 : ℝ))⁻¹) ^ 2 = (ε ^ (1 / 6 : ℝ))⁻¹ / (1 / 6) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
        norm_num; ring
      rw [one_div, heq]
      exact hlog
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (inv_nonneg.mpr (Real.rpow_nonneg hε0.le _))]
  have h6 : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul : ε ^ (1 / 6 : ℝ) * (ε ^ (1 / 12 : ℝ))⁻¹ = ε ^ (1 / 12 : ℝ) := by
    have hsplit : ε ^ (1 / 6 : ℝ) = ε ^ (1 / 12 : ℝ) * ε ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hε0]; norm_num
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hε0 _).ne', mul_one]
  have h12_24 : ε ^ (1 / 12 : ℝ) ≤ ε ^ (1 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  calc ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (1 / ε))
      ≤ ε ^ (1 / 6 : ℝ) * (Real.sqrt 6 * (ε ^ (1 / 12 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hε0.le _)
    _ = Real.sqrt 6 * (ε ^ (1 / 6 : ℝ) * (ε ^ (1 / 12 : ℝ))⁻¹) := by ring
    _ = Real.sqrt 6 * ε ^ (1 / 12 : ℝ) := by rw [hmul]
    _ ≤ 3 * ε ^ (1 / 24 : ℝ) := mul_le_mul h6 h12_24 (Real.rpow_nonneg hε0.le _) (by norm_num)

/-- Radius-decoupled gradient norm bound at $w^\star$ when $R_S^2 \varepsilon^{1/4} \le 1$. -/
theorem norm_gradPerturbedNLL_wStar_le_of_radius_rpow {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ε R_S : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hR_S : 0 ≤ R_S) (hS_bdd : S ⊆ Set.Icc (-R_S) R_S)
    (hε_pos : 0 < ε) (hε_lt : ε < α ^ 3 / 8)
    (hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε) :
    ‖gradPerturbedNLL D wStar SStar S wStar‖ ≤
      144 * (Λ / α) * Real.sqrt d * ε ^ (1 / 24 : ℝ) := by
  have hα := hmass.1; have hα1 := hmass.2.1; have hΛ := hmom.1
  have hε1 : ε ≤ 1 := by
    have hα3 : α ^ 3 ≤ 1 := pow_le_one₀ hα.le hα1
    linarith
  have hbase := norm_gradPerturbedNLL_wStar_le hS hSStar hSS hmass hmom hR_S hS_bdd hε_pos hε_lt
    hS_close
  have hRS_18 : R_S * ε ^ (1 / 8 : ℝ) ≤ 1 := by
    have hsq : (R_S * ε ^ (1 / 8 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ (1 / 8 : ℝ)), ← Real.rpow_mul hε_pos.le]
      norm_num at *; exact hR_S_eps
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hsq
  have ht_RS : ε ^ (1 / 6 : ℝ) * R_S ≤ ε ^ (1 / 24 : ℝ) := by
    have hsplit : ε ^ (1 / 6 : ℝ) = ε ^ (1 / 8 : ℝ) * ε ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_add hε_pos]; norm_num
    calc ε ^ (1 / 6 : ℝ) * R_S = (R_S * ε ^ (1 / 8 : ℝ)) * ε ^ (1 / 24 : ℝ) := by
          rw [hsplit]; ring
      _ ≤ 1 * ε ^ (1 / 24 : ℝ) := mul_le_mul_of_nonneg_right hRS_18 (Real.rpow_nonneg hε_pos.le _)
      _ = ε ^ (1 / 24 : ℝ) := one_mul _
  have hlogα : Real.log (2 / α) ≤ 2 / α := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / α)]
  have hlogα_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα).mpr (by linarith))
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε1)
  have hsqrt_split : Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) ≤
      Real.sqrt ((1 / α) * Real.log (2 / α)) + Real.sqrt ((1 / α) * Real.log (1 / ε)) := by
    rw [show 2 / (α * ε) = (2 / α) * (1 / ε) by ring,
      Real.log_mul (by positivity) (one_div_pos.mpr hε_pos).ne', mul_add]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith [mul_nonneg (Real.sqrt_nonneg ((1 / α) * Real.log (2 / α)))
        (Real.sqrt_nonneg ((1 / α) * Real.log (1 / ε)))]⟩
  have hs1 : Real.sqrt ((1 / α) * Real.log (2 / α)) ≤ 2 / α :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have h1 : (1 / α) * Real.log (2 / α) ≤ 2 / α ^ 2 :=
        (mul_le_mul_of_nonneg_left hlogα (by positivity)).trans_eq (by ring)
      have h24 : 2 / α ^ 2 ≤ (2 / α) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      exact h1.trans h24⟩
  have hinv_sqrt_α : Real.sqrt (1 / α) ≤ 1 / α :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hα) (by nlinarith)⟩
  have h16_24 : ε ^ (1 / 6 : ℝ) ≤ ε ^ (1 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
  have ht_log : ε ^ (1 / 6 : ℝ) * Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) ≤
      (5 / α) * ε ^ (1 / 24 : ℝ) := by
    calc ε ^ (1 / 6 : ℝ) * Real.sqrt ((1 / α) * Real.log (2 / (α * ε)))
        ≤ ε ^ (1 / 6 : ℝ) * (2 / α + (1 / α) * Real.sqrt (Real.log (1 / ε))) := by
          refine mul_le_mul_of_nonneg_left (hsqrt_split.trans (add_le_add hs1 ?_))
            (Real.rpow_nonneg hε_pos.le _)
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_right hinv_sqrt_α (Real.sqrt_nonneg _)
      _ = (2 / α) * ε ^ (1 / 6 : ℝ) +
            (1 / α) * (ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (1 / ε))) := by ring
      _ ≤ (2 / α) * ε ^ (1 / 24 : ℝ) + (1 / α) * (3 * ε ^ (1 / 24 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h16_24 (by positivity))
            (mul_le_mul_of_nonneg_left (rpow_one_six_mul_sqrt_log_le hε_pos hε1) (by positivity))
      _ = (5 / α) * ε ^ (1 / 24 : ℝ) := by ring
  have h56 : (5 / α + 1) * ε ^ (1 / 24 : ℝ) ≤ (6 / α) * ε ^ (1 / 24 : ℝ) := by
    have h1α : (1 : ℝ) ≤ 1 / α := (one_le_div hα).mpr hα1
    have h56' : 5 / α + 1 ≤ 6 / α := (by linarith : 5 / α + 1 ≤ 5 / α + 1 / α).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right h56' (Real.rpow_nonneg hε_pos.le _)
  have hcomb : ε ^ (1 / 6 : ℝ) * (Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) + R_S) ≤
      (6 / α) * ε ^ (1 / 24 : ℝ) := by
    rw [mul_add]; linarith
  calc ‖gradPerturbedNLL D wStar SStar S wStar‖
      ≤ 24 * Λ * Real.sqrt d *
          (ε ^ (1 / 6 : ℝ) * (Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) + R_S)) :=
        hbase.trans_eq (by ring)
    _ ≤ 24 * Λ * Real.sqrt d * ((6 / α) * ε ^ (1 / 24 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = 144 * (Λ / α) * Real.sqrt d * ε ^ (1 / 24 : ℝ) := by ring

/-- Radius-decoupled minimizer closeness bound when $R_S^2 \varepsilon^{1/4} \le 1$. -/
theorem norm_wStar_sub_isMinOn_le_of_radius_rpow {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat wMin : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ρ ε R_S : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hΛ : 0 < Λ) (hM : 0 < M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hR_S : 0 ≤ R_S)
    (hS_bdd : S ⊆ Set.Icc (-R_S) R_S) (hwStar : wStar ∈ projectionBall wHat Λ ρ α)
    (hwMin_mem : wMin ∈ projectionBall wHat Λ ρ α)
    (hwMin_min : IsMinOn (perturbedNLL D wStar SStar S) (projectionBall wHat Λ ρ α) wMin)
    (hε_pos : 0 < ε) (hε_lt : ε < α ^ 3 / 8) (hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))) :
    ‖wStar - wMin‖ ≤
      144 * (Λ / α) * Real.sqrt d * ε ^ (1 / 24 : ℝ) / psgdLocalSCModulus α Λ M ρ := by
  have hκ_pos := psgdLocalSCModulus_pos M hmass.1 hΛ hcons.1
  have hsc : StrongConvexOn (projectionBall wHat Λ ρ α) (psgdLocalSCModulus α Λ M ρ)
      (perturbedNLL D wStar SStar S) :=
    strongConvexOn_perturbedNLL_closedBall hS hSStar hSS hmass hmom hΛ hM hcons hwStar hε_pos
      hS_close hε_le
  exact (norm_wStar_sub_isMinOn_le_div hS hSStar hSS hmom (convex_closedBall _ _) hκ_pos hsc
    hwStar hwMin_mem hwMin_min).trans
    (div_le_div_of_nonneg_right (norm_gradPerturbedNLL_wStar_le_of_radius_rpow hS hSStar hSS hmass
      hmom hR_S hS_bdd hε_pos hε_lt hR_S_eps hS_close) hκ_pos.le)

end MonotonicityAndBounds

/-! ### Section 2: `iIndepFun` sum, slice, and gradient-sampler seed combinators -/

section IndependenceCombinators

private lemma sumElim_split_inter {Ω ι₁ ι₂ α₁ α₂ : Type*}
    {X : ι₁ → Ω → α₁} {Y : ι₂ → Ω → α₂} (s : Finset (ι₁ ⊕ ι₂))
    (sets : (ι₁ ⊕ ι₂) → Set (α₁ ⊕ α₂)) :
    (⋂ p ∈ s, Sum.elim (fun i ω ↦ Sum.inl (X i ω)) (fun j ω ↦ Sum.inr (Y j ω)) p ⁻¹' sets p) =
      ((fun ω (i : ι₁) ↦ X i ω) ⁻¹'
          (s.preimage Sum.inl Sum.inl_injective.injOn : Set ι₁).pi
            (fun i ↦ Sum.inl ⁻¹' sets (.inl i))) ∩
        ((fun ω (j : ι₂) ↦ Y j ω) ⁻¹'
          (s.preimage Sum.inr Sum.inr_injective.injOn : Set ι₂).pi
            (fun j ↦ Sum.inr ⁻¹' sets (.inr j))) := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · exact h (.inl i) (Finset.mem_preimage.mp hi)
    · exact h (.inr j) (Finset.mem_preimage.mp hj)
  · rintro ⟨h1, h2⟩ p hp
    cases p with
    | inl i => exact h1 i (Finset.mem_preimage.mpr hp)
    | inr j => exact h2 j (Finset.mem_preimage.mpr hp)

/-- Combining two independent `iIndepFun` families `X` and `Y` into an `iIndepFun` family on
`ι₁ ⊕ ι₂` valued in `α₁ ⊕ α₂`. -/
theorem iIndepFun_sumElim {Ω ι₁ ι₂ α₁ α₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂]
    {P : Measure Ω} {X : ι₁ → Ω → α₁} {Y : ι₂ → Ω → α₂}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    iIndepFun (Sum.elim (fun i ω ↦ Sum.inl (X i ω)) (fun j ω ↦ Sum.inr (Y j ω))) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  let s₁ : Finset ι₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ : Finset ι₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  let sets₁ : ι₁ → Set α₁ := fun i ↦ Sum.inl ⁻¹' sets (.inl i)
  let sets₂ : ι₂ → Set α₂ := fun j ↦ Sum.inr ⁻¹' sets (.inr j)
  have hs1_m : MeasurableSet ((s₁ : Set ι₁).pi sets₁) :=
    MeasurableSet.pi s₁.countable_toSet fun i hi ↦
      measurable_inl (hs (.inl i) (Finset.mem_preimage.mp hi))
  have hs2_m : MeasurableSet ((s₂ : Set ι₂).pi sets₂) :=
    MeasurableSet.pi s₂.countable_toSet fun j hj ↦
      measurable_inr (hs (.inr j) (Finset.mem_preimage.mp hj))
  rw [sumElim_split_inter]
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp hXY) _ _ hs1_m hs2_m
  rw [hind]
  have hA : P ((fun ω i ↦ X i ω) ⁻¹' (s₁ : Set ι₁).pi sets₁) =
      ∏ i ∈ s₁, P (X i ⁻¹' sets₁ i) := by
    rw [show ((fun ω i ↦ X i ω) ⁻¹' (s₁ : Set ι₁).pi sets₁) =
        ⋂ i ∈ s₁, X i ⁻¹' sets₁ i by ext ω; simp]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) s₁
      fun i hi ↦ measurable_inl (hs (.inl i) (Finset.mem_preimage.mp hi))
  have hB : P ((fun ω j ↦ Y j ω) ⁻¹' (s₂ : Set ι₂).pi sets₂) =
      ∏ j ∈ s₂, P (Y j ⁻¹' sets₂ j) := by
    rw [show ((fun ω j ↦ Y j ω) ⁻¹' (s₂ : Set ι₂).pi sets₂) =
        ⋂ j ∈ s₂, Y j ⁻¹' sets₂ j by ext ω; simp]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY) s₂
      fun j hj ↦ measurable_inr (hs (.inr j) (Finset.mem_preimage.mp hj))
  rw [hA, hB]
  have hs_disj : Disjoint (s₁.image Sum.inl) (s₂.image Sum.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    cases h
  have hs_eq : s = s₁.image Sum.inl ∪ s₂.image Sum.inr := by
    ext p; cases p with
    | inl i => simp [s₁]
    | inr j => simp [s₂]
  conv_rhs => rw [hs_eq, Finset.prod_union hs_disj,
    Finset.prod_image (fun a _ b _ h ↦ Sum.inl_injective h),
    Finset.prod_image (fun a _ b _ h ↦ Sum.inr_injective h)]
  rfl

/-- Functions evaluated on pairwise disjoint index slices of an `iIndepFun` family are mutually
independent (`iIndepFun`). -/
theorem iIndepFun_of_disjoint_slices {Ω ι κ : Type*} {β : ι → Type*} {γ : κ → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] [∀ j, MeasurableSpace (γ j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ∀ i, Ω → β i}
    (hW : iIndepFun W P) (hW_m : ∀ i, Measurable (W i))
    {S : κ → Set ι} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {φ : ∀ j : κ, (Π i : S j, β i.1) → γ j} (hφ : ∀ j, Measurable (φ j)) :
    iIndepFun (fun j ω ↦ φ j (fun i : S j ↦ W i.1 ω)) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro t
  induction t using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert j t' hj ih =>
    intro sets hsets
    rw [Finset.set_biInter_insert, Finset.prod_insert hj]
    let T' : Set ι := ⋃ k ∈ t', S k
    have hdisj_jT : Disjoint (S j) T' :=
      Set.disjoint_iUnion₂_right.mpr fun k hk ↦ hdisj (fun heq ↦ hj (heq ▸ hk))
    have hind := hW.indepFun_set (S j) T' hdisj_jT hW_m
    let A : Set (Π i : S j, β i.1) := φ j ⁻¹' sets j
    have hA_m : MeasurableSet A := (hφ j) (hsets j (Finset.mem_insert_self j t'))
    let B_mem : κ → Set (Π i : T', β i.1) := fun k ↦
      if hk : k ∈ t' then
        {v : Π i : T', β i.1 | φ k (fun i : S k ↦ v ⟨i.1, Set.mem_biUnion hk i.2⟩) ∈ sets k}
      else Set.univ
    let B : Set (Π i : T', β i.1) := ⋂ k ∈ (t' : Set κ), B_mem k
    have hB_m : MeasurableSet B := by
      refine MeasurableSet.biInter t'.countable_toSet fun k hk ↦ ?_
      have hk' : k ∈ t' := hk
      dsimp only [B_mem]
      rw [dite_eq_left hk']
      have hproj : Measurable (fun v : Π i : T', β i.1 ↦ fun i : S k ↦
          v ⟨i.1, Set.mem_biUnion hk' i.2⟩) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      exact ((hφ k).comp hproj) (hsets k (Finset.mem_insert_of_mem hk'))
    have hA_pre : (fun ω (i : S j) ↦ W i.1 ω) ⁻¹' A =
        (fun ω ↦ φ j (fun i : S j ↦ W i.1 ω)) ⁻¹' sets j := rfl
    have hB_pre : (fun ω (i : T') ↦ W i.1 ω) ⁻¹' B =
        ⋂ k ∈ t', (fun ω ↦ φ k (fun i : S k ↦ W i.1 ω)) ⁻¹' sets k := by
      ext ω
      simp only [B, B_mem, Set.mem_preimage, Set.mem_iInter, Finset.mem_coe]
      refine forall₂_congr fun k hk ↦ ?_
      simp [hk]
    rw [← hA_pre, ← hB_pre, (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) A B hA_m hB_m,
      hA_pre, hB_pre]
    congr 1
    exact ih fun k hk ↦ hsets k (Finset.mem_insert_of_mem hk)

/-- Grouping `(xy1, (xy2.1, u))` from three mutually independent variables gives exact law
`gradientSamplerSeedMeasure D wStar SStar`. -/
theorem hasLaw_gradientSamplerSeed_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))} [SFinite D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {xy1 xy2 : Ω → EuclideanSpace ℝ (Fin d) × ℝ} {u : Ω → Set.Ioo (0 : ℝ) 1}
    (h1_law : HasLaw xy1 (truncatedModelMeasure D wStar SStar) P)
    (h2_law : HasLaw xy2 (truncatedModelMeasure D wStar SStar) P)
    (hu_law : HasLaw u unifIooMeasure P)
    (h1_m : Measurable xy1) (h2_m : Measurable xy2) (hu_m : Measurable u)
    (h1_2u : IndepFun xy1 (fun ω ↦ (xy2 ω, u ω)) P) (h2_u : IndepFun xy2 u P) :
    HasLaw (fun ω ↦ (xy1 ω, ((xy2 ω).1, u ω)))
      (gradientSamplerSeedMeasure D wStar SStar) P := by
  have hx2_law : HasLaw (fun ω ↦ (xy2 ω).1) (obsFeatureMeasure D wStar SStar) P := by
    have h := (hasLaw_fst_truncatedModelMeasure D wStar SStar).comp h2_law
    simpa only [Function.comp_def] using h
  have hx2_m : Measurable (fun ω ↦ (xy2 ω).1) := measurable_fst.comp h2_m
  have hx2_u : IndepFun (fun ω ↦ (xy2 ω).1) u P := h2_u.comp measurable_fst measurable_id
  have htail_m : Measurable (fun ω ↦ ((xy2 ω).1, u ω)) := hx2_m.prodMk hu_m
  have htail_law : HasLaw (fun ω ↦ ((xy2 ω).1, u ω))
      ((obsFeatureMeasure D wStar SStar).prod unifIooMeasure) P := by
    refine ⟨htail_m.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx2_m.aemeasurable
      hu_m.aemeasurable).mp hx2_u, hx2_law.map_eq, hu_law.map_eq]
  have h1_tail : IndepFun xy1 (fun ω ↦ ((xy2 ω).1, u ω)) P :=
    h1_2u.comp measurable_id ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  refine ⟨(h1_m.prodMk htail_m).aemeasurable, ?_⟩
  rw [gradientSamplerSeedMeasure_def,
    (indepFun_iff_map_prod_eq_prod_map_map h1_m.aemeasurable htail_m.aemeasurable).mp h1_tail,
    h1_law.map_eq, htail_law.map_eq]

end IndependenceCombinators

/-! ### Section 3: Explicit parameter schedules and complexity bounds -/

section ParameterSchedules

/-- OLS warm-start sample count (`eq:initialPointSampleComplexity`, `alg:wStar` L398) guaranteeing
`wStar ∈ projectionBall wHat (max Λ 1) (min ρ 1) α` with probability at least `1 - δ_init`. -/
@[expose] def olsWarmStartSampleSize (d : ℕ) (α Λ ρ σ μ_bd W_bd δ_init : ℝ) : ℕ :=
  let _ := Λ
  let ρ' := min ρ 1
  let K := 48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)
  let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2
  let ζm := ρ' ^ 2 / (2 * (1 + W_bd))
  let nVec := ((48 * K) ^ 2 * (d : ℝ) / (ρ' ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ' ^ 2) *
    Real.log (2 * max (d : ℝ) 1 / (δ_init / 2))
  let nMat := ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
    ((d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2)))
  Nat.ceil (max nVec nMat) + 1

theorem olsWarmStartSampleSize_def (d : ℕ) (α Λ ρ σ μ_bd W_bd δ_init : ℝ) :
    olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd δ_init =
      (let _ := Λ
      let ρ' := min ρ 1
      let K := 48 * (1 + W_bd) * (σ ^ 2 * (1 + Real.log (1 / α)) + μ_bd ^ 2)
      let Kmat := 4 * (σ * Real.sqrt (1 + Real.log (1 / α)) + μ_bd) ^ 2
      let ζm := ρ' ^ 2 / (2 * (1 + W_bd))
      let nVec := ((48 * K) ^ 2 * (d : ℝ) / (ρ' ^ 2) ^ 2 + 48 * K * Real.sqrt d / ρ' ^ 2) *
        Real.log (2 * max (d : ℝ) 1 / (δ_init / 2))
      let nMat := ((96 * Kmat) ^ 2 / ζm ^ 2 + 96 * Kmat / ζm) *
        ((d : ℝ) * Real.log 81 + Real.log (2 / (δ_init / 2)))
      Nat.ceil (max nVec nMat) + 1) := rfl

theorem olsWarmStartSampleSize_pos (d : ℕ) (α Λ ρ σ μ_bd W_bd δ_init : ℝ) :
    1 ≤ olsWarmStartSampleSize d α Λ ρ σ μ_bd W_bd δ_init :=
  Nat.le_add_left 1 _

/-- Number of independent PSGD repetitions for majority-ball boosting
(`cor:psgdHighProbability`). -/
@[expose] def psgdBoosterReps (δ_psgd : ℝ) : ℕ :=
  Nat.ceil (300 * Real.log (2 / δ_psgd)) + 1

theorem psgdBoosterReps_def (δ_psgd : ℝ) :
    psgdBoosterReps δ_psgd = Nat.ceil (300 * Real.log (2 / δ_psgd)) + 1 := rfl

theorem psgdBoosterReps_pos (δ_psgd : ℝ) : 1 ≤ psgdBoosterReps δ_psgd :=
  Nat.le_add_left 1 _

theorem psgdBoosterReps_le {δ_psgd : ℝ} (hδ0 : 0 < δ_psgd) (hδ1 : δ_psgd ≤ 1) :
    (psgdBoosterReps δ_psgd : ℝ) ≤ 300 * Real.log (2 / δ_psgd) + 2 := by
  have hlog : 0 ≤ Real.log (2 / δ_psgd) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  rw [psgdBoosterReps_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 300 * Real.log (2 / δ_psgd))]

/-- Uniform gradient second-moment bound $\mu_g^2$ (`lem:gradientSecondMomentBound`) when
$R_S^2 \varepsilon^{1/4} \le 1$, free of $C_R$ and $R^4$ blowup. -/
@[expose] def psgdSecondMomentSq (d : ℕ) (α Λ M ρ σ μ_bd W_bd : ℝ) : ℝ :=
  let Λ' := max Λ 1
  let M' := max M 1
  let ρ' := min ρ 1
  45000 * ((d : ℝ) + 1) * (1 + W_bd) ^ 2 * (1 + Real.log (1 / α)) ^ 2 *
    (σ + μ_bd) ^ 4 * Λ' ^ 4 * M' ^ 4 / (ρ' ^ 4 * α ^ 3)

theorem psgdSecondMomentSq_def (d : ℕ) (α Λ M ρ σ μ_bd W_bd : ℝ) :
    psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd =
      (let Λ' := max Λ 1
      let M' := max M 1
      let ρ' := min ρ 1
      45000 * ((d : ℝ) + 1) * (1 + W_bd) ^ 2 * (1 + Real.log (1 / α)) ^ 2 *
        (σ + μ_bd) ^ 4 * Λ' ^ 4 * M' ^ 4 / (ρ' ^ 4 * α ^ 3)) := rfl

theorem psgdSecondMomentSq_ge_one (d : ℕ) (Λ M : ℝ) {α ρ σ μ_bd W_bd : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd) :
    45000 ≤ psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd := by
  rw [psgdSecondMomentSq_def]
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
  have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hW1 : 1 ≤ (1 + W_bd) ^ 2 := one_le_pow₀ (by linarith)
  have hL1 : 1 ≤ (1 + Real.log (1 / α)) ^ 2 := one_le_pow₀ (by linarith)
  have hS1 : 1 ≤ (σ + μ_bd) ^ 4 := one_le_pow₀ (by linarith)
  have hΛ1 : 1 ≤ (max Λ 1) ^ 4 := one_le_pow₀ (le_max_right _ 1)
  have hM1 : 1 ≤ (max M 1) ^ 4 := one_le_pow₀ (le_max_right _ 1)
  have hρ'0 : 0 < min ρ 1 := lt_min hρ0 zero_lt_one
  have hρ'1 : min ρ 1 ≤ 1 := min_le_right ρ 1
  have hden_pos : 0 < (min ρ 1) ^ 4 * α ^ 3 := by positivity
  have hden_le : (min ρ 1) ^ 4 * α ^ 3 ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg hα0.le 3) (pow_le_one₀ hρ'0.le hρ'1)).trans
      (pow_le_one₀ hα0.le hα1)
  have hnum : (45000 : ℝ) ≤ 45000 * ((d : ℝ) + 1) * (1 + W_bd) ^ 2 *
      (1 + Real.log (1 / α)) ^ 2 * (σ + μ_bd) ^ 4 * (max Λ 1) ^ 4 * (max M 1) ^ 4 := by
    calc (45000 : ℝ) = 45000 * 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ 45000 * ((d : ℝ) + 1) * (1 + W_bd) ^ 2 * (1 + Real.log (1 / α)) ^ 2 *
          (σ + μ_bd) ^ 4 * (max Λ 1) ^ 4 * (max M 1) ^ 4 := by gcongr
  exact hnum.trans (le_div_self (by positivity) hden_pos hden_le)

/-- Effective gradient norm bound $\mu_g = \sqrt{\mu_g^2}$. -/
@[expose] def psgdMuG (d : ℕ) (α Λ M ρ σ μ_bd W_bd : ℝ) : ℝ :=
  Real.sqrt (psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd)

theorem psgdMuG_def (d : ℕ) (α Λ M ρ σ μ_bd W_bd : ℝ) :
    psgdMuG d α Λ M ρ σ μ_bd W_bd =
      Real.sqrt (psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd) := rfl

theorem psgdMuG_nonneg (d : ℕ) (α Λ M ρ σ μ_bd W_bd : ℝ) :
    0 ≤ psgdMuG d α Λ M ρ σ μ_bd W_bd :=
  Real.sqrt_nonneg _

theorem psgdMuG_le_secondMomentSq (d : ℕ) {α Λ M ρ σ μ_bd W_bd : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd) :
    psgdMuG d α Λ M ρ σ μ_bd W_bd ≤ psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd := by
  have hge := psgdSecondMomentSq_ge_one d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0
  rw [psgdMuG_def]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Coefficient of $\varepsilon^{1/8}$ in the gradient-sampler bias bound $\beta_g$ when
$R_S^2 \varepsilon^{1/4} \le 1$. -/
@[expose] def psgdBetaGCoeff (d : ℕ) (α Λ σ μ_bd W_bd : ℝ) : ℝ :=
  let Λ' := max Λ 1
  230 * (1 + W_bd) * (1 + Real.log (1 / α)) * (σ + μ_bd) ^ 2 *
    (Λ' ^ 2 / α ^ 2) * Real.sqrt d

theorem psgdBetaGCoeff_def (d : ℕ) (α Λ σ μ_bd W_bd : ℝ) :
    psgdBetaGCoeff d α Λ σ μ_bd W_bd =
      (let Λ' := max Λ 1
      230 * (1 + W_bd) * (1 + Real.log (1 / α)) * (σ + μ_bd) ^ 2 *
        (Λ' ^ 2 / α ^ 2) * Real.sqrt d) := rfl

/-- Horizon $T$ of a single PSGD trajectory (`cor:psgdBounds`). -/
@[expose] def psgdHorizon (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ : ℝ) : ℕ :=
  let Λ' := max Λ 1
  let M' := max M 1
  let ρ' := min ρ 1
  let κ := psgdLocalSCModulus α Λ' M' ρ'
  let μ_g := psgdMuG d α Λ M ρ σ μ_bd W_bd
  let D_diam := 12 * Λ' / (ρ' ^ 2 * α)
  let B := max (3000 * μ_g ^ 2 / (κ ^ 2 * ζ ^ 2)) 1
  let T_lin := 12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2)
  let T_log := 4 * B * (1 + Real.log (4 * B))
  Nat.ceil (max T_lin T_log) + 1

theorem psgdHorizon_def (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ : ℝ) :
    psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ =
      (let Λ' := max Λ 1
      let M' := max M 1
      let ρ' := min ρ 1
      let κ := psgdLocalSCModulus α Λ' M' ρ'
      let μ_g := psgdMuG d α Λ M ρ σ μ_bd W_bd
      let D_diam := 12 * Λ' / (ρ' ^ 2 * α)
      let B := max (3000 * μ_g ^ 2 / (κ ^ 2 * ζ ^ 2)) 1
      let T_lin := 12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2)
      let T_log := 4 * B * (1 + Real.log (4 * B))
      Nat.ceil (max T_lin T_log) + 1) := rfl

theorem psgdHorizon_pos (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ : ℝ) :
    1 ≤ psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ :=
  Nat.le_add_left 1 _

/-- Explicit complexity upper bound on `psgdHorizon`:
$$T \le \frac{288000\,\Lambda'}{\rho'^2 \alpha \kappa \zeta^2} \mu_g^2
  + 4 B (1 + \log(4 B)) + 2.$$ -/
theorem psgdHorizon_le_exp_poly {d : ℕ} {α Λ M ρ σ μ_bd W_bd ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ : 0 < ζ) :
    let Λ' := max Λ 1
    let M' := max M 1
    let ρ' := min ρ 1
    let κ := psgdLocalSCModulus α Λ' M' ρ'
    let μ_g2 := psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd
    let B := max (3000 * μ_g2 / (κ ^ 2 * ζ ^ 2)) 1
    (psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ : ℝ) ≤
      (288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2) * μ_g2 +
        4 * B * (1 + Real.log (4 * B))) + 2 := by
  intro Λ' M' ρ' κ μ_g2 B
  have hΛ1 : 1 ≤ Λ' := le_max_right Λ 1; have hM1 : 1 ≤ M' := le_max_right M 1
  have hρ'0 : 0 < ρ' := lt_min hρ0 zero_lt_one
  have hκ_pos : 0 < κ := psgdLocalSCModulus_pos M' hα0 (zero_lt_one.trans_le hΛ1) hρ'0
  have hμ_g_le : psgdMuG d α Λ M ρ σ μ_bd W_bd ≤ μ_g2 :=
    psgdMuG_le_secondMomentSq d hα0 hα1 hρ0 hσ1 hμ0 hW0
  have hμ_g2_nn : 0 ≤ μ_g2 :=
    (by norm_num : (0 : ℝ) ≤ 45000).trans
      (psgdSecondMomentSq_ge_one d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0)
  have hμ_g_sq : (psgdMuG d α Λ M ρ σ μ_bd W_bd) ^ 2 = μ_g2 := by
    rw [psgdMuG_def, Real.sq_sqrt hμ_g2_nn]
  have h1 : 12000 * (2 * psgdMuG d α Λ M ρ σ μ_bd W_bd) * (12 * Λ' / (ρ' ^ 2 * α)) /
      (κ * ζ ^ 2) ≤ 288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2) * μ_g2 := by
    calc 12000 * (2 * psgdMuG d α Λ M ρ σ μ_bd W_bd) * (12 * Λ' / (ρ' ^ 2 * α)) / (κ * ζ ^ 2)
        = (288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2)) * psgdMuG d α Λ M ρ σ μ_bd W_bd := by ring
      _ ≤ (288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2)) * μ_g2 :=
          mul_le_mul_of_nonneg_left hμ_g_le (by positivity)
  have hB1 : 1 ≤ B := le_max_right _ 1
  have hlogB : 0 ≤ Real.log (4 * B) := Real.log_nonneg (by linarith)
  have h2_nn : 0 ≤ 4 * B * (1 + Real.log (4 * B)) := by positivity
  have h1_nn : 0 ≤ 12000 * (2 * psgdMuG d α Λ M ρ σ μ_bd W_bd) *
      (12 * Λ' / (ρ' ^ 2 * α)) / (κ * ζ ^ 2) := by
    have := psgdMuG_nonneg d α Λ M ρ σ μ_bd W_bd; positivity
  have hmax : max (12000 * (2 * psgdMuG d α Λ M ρ σ μ_bd W_bd) * (12 * Λ' / (ρ' ^ 2 * α)) /
      (κ * ζ ^ 2)) (4 * B * (1 + Real.log (4 * B))) ≤
      288000 * Λ' / (ρ' ^ 2 * α * κ * ζ ^ 2) * μ_g2 + 4 * B * (1 + Real.log (4 * B)) :=
    max_le (h1.trans (le_add_of_nonneg_right h2_nn)) (le_add_of_nonneg_left (by positivity))
  rw [psgdHorizon_def]
  dsimp only
  rw [Nat.cast_add, Nat.cast_one, hμ_g_sq]
  have hceil := Nat.ceil_lt_add_one (le_max_of_le_right h2_nn :
    0 ≤ max (12000 * (2 * psgdMuG d α Λ M ρ σ μ_bd W_bd) * (12 * Λ' / (ρ' ^ 2 * α)) /
      (κ * ζ ^ 2)) (4 * B * (1 + Real.log (4 * B))))
  linarith

/-- Upper threshold on the set-learning error $\varepsilon$ ensuring simultaneously strong
convexity (`cor:strongConvexity`), minimizer closeness $\|w_{\min} - w^\star\| \le \zeta / 2$
(`lem:closeness`), and negligible gradient bias (`cor:psgdBounds`) under
$R_S^2 \varepsilon^{1/4} \le 1$. -/
@[expose] def psgdBaseEpsReq (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ : ℝ) : ℝ :=
  let Λ' := max Λ 1
  let M' := max M 1
  let ρ' := min ρ 1
  let κ := psgdLocalSCModulus α Λ' M' ρ'
  let D_diam := 12 * Λ' / (ρ' ^ 2 * α)
  let μ_g := psgdMuG d α Λ M ρ σ μ_bd W_bd
  let c_β := psgdBetaGCoeff d α Λ σ μ_bd W_bd
  let ε_sc := (1 / 3456 : ℝ) * (α ^ 17 * ρ' ^ 30 / (Λ' ^ 26 * M' ^ 4)) *
    Real.exp (-(4320 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)))
  let ε_grad := α ^ 3 / 16
  let ε_min := (ζ * κ * α / (288 * Λ' * Real.sqrt (max (d : ℝ) 1))) ^ 24
  let ε_bias := (κ * ζ ^ 2 / (6000 * max (c_β * D_diam) 1)) ^ 8
  let ε_bm := (μ_g / max c_β 1) ^ 8
  min ε_sc (min ε_grad (min ε_min (min ε_bias ε_bm)))

theorem psgdBaseEpsReq_def (d : ℕ) (α Λ M ρ σ μ_bd W_bd ζ : ℝ) :
    psgdBaseEpsReq d α Λ M ρ σ μ_bd W_bd ζ =
      (let Λ' := max Λ 1
      let M' := max M 1
      let ρ' := min ρ 1
      let κ := psgdLocalSCModulus α Λ' M' ρ'
      let D_diam := 12 * Λ' / (ρ' ^ 2 * α)
      let μ_g := psgdMuG d α Λ M ρ σ μ_bd W_bd
      let c_β := psgdBetaGCoeff d α Λ σ μ_bd W_bd
      let ε_sc := (1 / 3456 : ℝ) * (α ^ 17 * ρ' ^ 30 / (Λ' ^ 26 * M' ^ 4)) *
        Real.exp (-(4320 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)))
      let ε_grad := α ^ 3 / 16
      let ε_min := (ζ * κ * α / (288 * Λ' * Real.sqrt (max (d : ℝ) 1))) ^ 24
      let ε_bias := (κ * ζ ^ 2 / (6000 * max (c_β * D_diam) 1)) ^ 8
      let ε_bm := (μ_g / max c_β 1) ^ 8
      min ε_sc (min ε_grad (min ε_min (min ε_bias ε_bm)))) := rfl

theorem psgdBaseEpsReq_pos (d : ℕ) {α Λ M ρ σ μ_bd W_bd ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ : 0 < ζ) :
    0 < psgdBaseEpsReq d α Λ M ρ σ μ_bd W_bd ζ := by
  rw [psgdBaseEpsReq_def]
  have hΛ1 : 1 ≤ max Λ 1 := le_max_right Λ 1
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have hρ'0 : 0 < min ρ 1 := lt_min hρ0 zero_lt_one
  have hκ : 0 < psgdLocalSCModulus α (max Λ 1) (max M 1) (min ρ 1) :=
    psgdLocalSCModulus_pos _ hα0 (zero_lt_one.trans_le hΛ1) hρ'0
  have hμg_pos : 0 < psgdMuG d α Λ M ρ σ μ_bd W_bd := by
    rw [psgdMuG_def]
    exact Real.sqrt_pos.mpr
      ((by norm_num : (0 : ℝ) < 45000).trans_le
        (psgdSecondMomentSq_ge_one d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0))
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))

/-- Constructive per-step DGT19 upper bound matching `cor:gradientSamplerRuntime`. -/
@[expose] def psgdStepCap (d kS : ℕ) (α Λ ρ σ W_bd ε ζ_grad η : ℝ) : ℝ :=
  let Λ' := max Λ 1
  let ρ' := min ρ 1
  let q := 2 + 2 * Real.log (2 / α) + 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)
  let K_sg := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α)
  let E := 4 + 2 * q + 32 * (W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) * K_sg ^ 2 *
    (2 * (d : ℝ) + q + Real.log (4 / η))
  let _ := ε
  80 * ((kS : ℝ) ^ 2 + 1) * (1 + E + max 0 (Real.log (1 / ζ_grad)))

theorem psgdStepCap_def (d kS : ℕ) (α Λ ρ σ W_bd ε ζ_grad η : ℝ) :
    psgdStepCap d kS α Λ ρ σ W_bd ε ζ_grad η =
      (let Λ' := max Λ 1
      let ρ' := min ρ 1
      let q := 2 + 2 * Real.log (2 / α) + 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)
      let K_sg := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α)
      let E := 4 + 2 * q + 32 * (W_bd ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) * K_sg ^ 2 *
        (2 * (d : ℝ) + q + Real.log (4 / η))
      80 * ((kS : ℝ) ^ 2 + 1) * (1 + E + max 0 (Real.log (1 / ζ_grad)))) := rfl

/-- Required set-learning error $\varepsilon$ for `thm:reduction` (`main.tex` L1554--1568) given
the support-radius constant $C_R \ge 0$, ensuring both `psgdBaseEpsReq` and
$R_S^2 \varepsilon^{1/4} \le 1$. -/
@[expose] def reductionEpsReq (d : ℕ) (α Λ M ρ σ μ_bd W_bd C_R ζ : ℝ) : ℝ :=
  let Λ' := max Λ 1
  let A := 64 * C_R ^ 2 * (1 + Real.log (1 / α)) * (1 + W_bd) ^ 2 * (μ_bd + σ + Λ' / α) ^ 2
  let ε_rs := 1 / (9 * max A 1) ^ 8
  min (psgdBaseEpsReq d α Λ M ρ σ μ_bd W_bd ζ) (min ε_rs 1)

theorem reductionEpsReq_def (d : ℕ) (α Λ M ρ σ μ_bd W_bd C_R ζ : ℝ) :
    reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ =
      (let Λ' := max Λ 1
      let A := 64 * C_R ^ 2 * (1 + Real.log (1 / α)) * (1 + W_bd) ^ 2 * (μ_bd + σ + Λ' / α) ^ 2
      let ε_rs := 1 / (9 * max A 1) ^ 8
      min (psgdBaseEpsReq d α Λ M ρ σ μ_bd W_bd ζ) (min ε_rs 1)) := rfl

theorem reductionEpsReq_pos (d : ℕ) {α Λ M ρ σ μ_bd W_bd C_R ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hζ : 0 < ζ) :
    0 < reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ := by
  rw [reductionEpsReq_def]
  exact lt_min (psgdBaseEpsReq_pos d hα0 hα1 hρ0 hσ1 hμ0 hW0 hζ)
    (lt_min (by positivity) zero_lt_one)

/-- Any positive $\varepsilon \le \mathrm{reductionEpsReq}$ together with the
`thm:setLearningGuarantee` radius bound on $R_S$ ensures $R_S^2 \varepsilon^{1/4} \le 1$. -/
theorem sq_mul_rpow_quarter_le_one_of_le_reductionEpsReq {d : ℕ}
    {α Λ M ρ σ μ_bd W_bd C_R ζ ε R_S : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hR_S0 : 0 ≤ R_S)
    (hR_S_bd : R_S ≤ 8 * C_R * Real.sqrt (1 + Real.log (1 / α)) * (1 + W_bd) *
      (μ_bd + σ + max Λ 1 / α) * Real.sqrt (Real.log (1 / ε)))
    (hε0 : 0 < ε) (hε_le : ε ≤ reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ) :
    R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1 := by
  rw [reductionEpsReq_def] at hε_le
  set Λ' := max Λ 1
  set A := 64 * C_R ^ 2 * (1 + Real.log (1 / α)) * (1 + W_bd) ^ 2 * (μ_bd + σ + Λ' / α) ^ 2
  have hε1 : ε ≤ 1 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_rs : ε ≤ 1 / (9 * max A 1) ^ 8 :=
    hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1α : 0 ≤ 1 + Real.log (1 / α) := by
    have := Real.log_nonneg ((one_le_div hα0).mpr hα1); linarith
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hRS_sq : R_S ^ 2 ≤ A * Real.log (1 / ε) := by
    calc R_S ^ 2
        ≤ (8 * C_R * Real.sqrt (1 + Real.log (1 / α)) * (1 + W_bd) *
            (μ_bd + σ + Λ' / α) * Real.sqrt (Real.log (1 / ε))) ^ 2 :=
          pow_le_pow_left₀ hR_S0 hR_S_bd 2
      _ = 64 * C_R ^ 2 * (Real.sqrt (1 + Real.log (1 / α))) ^ 2 * (1 + W_bd) ^ 2 *
            (μ_bd + σ + Λ' / α) ^ 2 * (Real.sqrt (Real.log (1 / ε))) ^ 2 := by ring
      _ = A * Real.log (1 / ε) := by
          rw [Real.sq_sqrt h1α, Real.sq_sqrt hlogε]
  have hA_max : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hε_18 : ε ^ (1 / 8 : ℝ) ≤ 1 / (9 * max A 1) := by
    have h1 := Real.rpow_le_rpow hε0.le
      (hε_rs.trans_eq (by rw [one_div_pow] : (1 : ℝ) / (9 * max A 1) ^ 8 = (1 / (9 * max A 1)) ^ 8))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (1 / (9 * max A 1)), ← Real.rpow_mul (by positivity),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hlog_18 : Real.log (1 / ε) * ε ^ (1 / 8 : ℝ) ≤ 9 := by
    have h1 := one_add_log_inv_mul_rpow_eighth_le hε0 hε1
    have hpow0 : 0 ≤ ε ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε0.le _
    nlinarith
  have hsplit : ε ^ (1 / 4 : ℝ) = ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hε0]; norm_num
  have hA18 : A * ε ^ (1 / 8 : ℝ) ≤ 1 / 9 := by
    calc A * ε ^ (1 / 8 : ℝ) ≤ max A 1 * (1 / (9 * max A 1)) :=
          mul_le_mul (le_max_left A 1) hε_18 (Real.rpow_nonneg hε0.le _)
            (zero_le_one.trans (le_max_right A 1))
      _ = 1 / 9 := by field_simp [hA_max.ne']
  rw [hsplit]
  calc R_S ^ 2 * (ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ))
      ≤ (A * Real.log (1 / ε)) * (ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ)) := by gcongr
    _ = (A * ε ^ (1 / 8 : ℝ)) * (Real.log (1 / ε) * ε ^ (1 / 8 : ℝ)) := by ring
    _ ≤ (1 / 9 : ℝ) * 9 := by
        exact mul_le_mul hA18 hlog_18 (mul_nonneg hlogε (Real.rpow_nonneg hε0.le _)) (by norm_num)
    _ = 1 := by norm_num

private lemma mul4_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 := by
  have hb1 := ha1.trans h1
  have hb2 := ha2.trans h2
  have hb3 := ha3.trans h3
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 ha2 hb1) h3 ha3 (mul_nonneg hb1 hb2))
    h4 ha4 (mul_nonneg (mul_nonneg hb1 hb2) hb3)

private lemma mul3_le {a1 a2 a3 b1 b2 b3 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 * a2 * a3 ≤ b1 * b2 * b3 := by
  have hb1 := ha1.trans h1
  have hb2 := ha2.trans h2
  exact mul_le_mul (mul_le_mul h1 h2 ha2 hb1) h3 ha3 (mul_nonneg hb1 hb2)

private lemma mul12_le
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7) (ha8 : 0 ≤ a8)
    (ha9 : 0 ≤ a9) (ha10 : 0 ≤ a10) (ha11 : 0 ≤ a11) (ha12 : 0 ≤ a12)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8)
    (h9 : a9 ≤ b9) (h10 : a10 ≤ b10) (h11 : a11 ≤ b11) (h12 : a12 ≤ b12) :
    (a1 * a2 * a3 * a4) * (a5 * a6 * a7 * a8) * (a9 * a10 * a11 * a12) ≤
      (b1 * b2 * b3 * b4) * (b5 * b6 * b7 * b8) * (b9 * b10 * b11 * b12) :=
  mul3_le (by positivity) (by positivity) (by positivity)
    (mul4_le ha1 ha2 ha3 ha4 h1 h2 h3 h4)
    (mul4_le ha5 ha6 ha7 ha8 h5 h6 h7 h8)
    (mul4_le ha9 ha10 ha11 ha12 h9 h10 h11 h12)

private def redLowCore (c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 : ℝ) : ℝ :=
  (c109 * ce96 * E ^ 24 * α ^ 144) *
    (ρ' ^ 240 * (1 / Λ' ^ 216) * (1 / M' ^ 4) * ζ1 ^ 24) *
    ((1 / D1 ^ 12) * (1 / W ^ 16) * (1 / S_sm ^ 16) * (1 / C1 ^ 16))

private lemma reductionEpsReq_ge_exp_poly_core (d : ℕ)
    {α Λ M ρ σ μ_bd W_bd C_R ζ c109 ce96 E Λ' M' ρ' D1 S_sm W C1 ζ1 : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hC_R : 0 ≤ C_R) (hζ : 0 < ζ)
    (hΛ'_eq : Λ' = max Λ 1) (hM'_eq : M' = max M 1) (hρ'_eq : ρ' = min ρ 1)
    (hD1_eq : D1 = (d : ℝ) + 1) (hS_eq : S_sm = σ + μ_bd) (hW_eq : W = 1 + W_bd)
    (hC1_eq : C1 = C_R + 1) (hζ1_eq : ζ1 = min ζ 1)
    (hc109_eq : c109 = (1 / (10 ^ 9 : ℝ)) ^ 24)
    (hce96_eq : ce96 = Real.exp (-96))
    (hE_eq : E = Real.exp (-(1440 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)))) :
    redLowCore c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 ≤
      reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ := by
  have hΛ1 : 1 ≤ Λ' := hΛ'_eq ▸ le_max_right Λ 1
  have hM1 : 1 ≤ M' := hM'_eq ▸ le_max_right M 1
  have hρ'0 : 0 < ρ' := hρ'_eq ▸ lt_min hρ0 zero_lt_one
  have hρ'1 : ρ' ≤ 1 := hρ'_eq ▸ min_le_right ρ 1
  have hD1 : 1 ≤ D1 := by linarith [hD1_eq, Nat.cast_nonneg (α := ℝ) d]
  have hS1 : 1 ≤ S_sm := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hC1 : 1 ≤ C1 := by linarith
  have hζ0 : 0 < ζ1 := hζ1_eq ▸ lt_min hζ zero_lt_one
  have hζ1 : ζ1 ≤ 1 := hζ1_eq ▸ min_le_right ζ 1
  have h1α_log : Real.log (1 / α) ≤ 1 / α := by
    linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hα0)]
  have hE0 : 0 < E := hE_eq ▸ Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE_eq, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hc109_0 : 0 ≤ c109 := hc109_eq ▸ by positivity
  have hc109_le1 : c109 ≤ 1 := hc109_eq ▸ pow_le_one₀ (by positivity) (by norm_num)
  have hce96_0 : 0 ≤ ce96 := hce96_eq ▸ (Real.exp_pos _).le
  have hce96_le1 : ce96 ≤ 1 := hce96_eq ▸ Real.exp_le_one_iff.mpr (by norm_num)
  have hE24_le1 : E ^ 24 ≤ 1 := pow_le_one₀ hE0.le hE1
  have hα144_le1 : α ^ 144 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hρ240_le1 : ρ' ^ 240 ≤ 1 := pow_le_one₀ hρ'0.le hρ'1
  have hΛ216_le1 : 1 / Λ' ^ 216 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hΛ1) (by positivity)
  have hM4_le1 : 1 / M' ^ 4 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hM1) (by positivity)
  have hζ24_le1 : ζ1 ^ 24 ≤ 1 := pow_le_one₀ hζ0.le hζ1
  have hD12_le1 : 1 / D1 ^ 12 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hD1) (by positivity)
  have hW16_le1 : 1 / W ^ 16 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hW1) (by positivity)
  have hS16_le1 : 1 / S_sm ^ 16 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hS1) (by positivity)
  have hC16_le1 : 1 / C1 ^ 16 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hC1) (by positivity)
  have hE_ge : ∀ m : ℕ, m ≤ 24 → E ^ 24 ≤ E ^ m := fun m hm ↦ pow_le_pow_of_le_one hE0.le hE1 hm
  have hα_ge : ∀ m : ℕ, m ≤ 144 → α ^ 144 ≤ α ^ m := fun m hm ↦
    pow_le_pow_of_le_one hα0.le hα1 hm
  have hρ_ge : ∀ m : ℕ, m ≤ 240 → ρ' ^ 240 ≤ ρ' ^ m := fun m hm ↦
    pow_le_pow_of_le_one hρ'0.le hρ'1 hm
  have hΛ_ge : ∀ m : ℕ, m ≤ 216 → (1 / Λ' ^ 216) ≤ 1 / Λ' ^ m := fun m hm ↦
    one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hΛ1) _) (pow_le_pow_right₀ hΛ1 hm)
  have hζ_ge : ∀ m : ℕ, m ≤ 24 → ζ1 ^ 24 ≤ ζ1 ^ m := fun m hm ↦
    pow_le_pow_of_le_one hζ0.le hζ1 hm
  rw [reductionEpsReq_def, psgdBaseEpsReq_def, ← hΛ'_eq, ← hM'_eq, ← hρ'_eq]
  refine le_min (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))) (le_min ?_ ?_)
  · -- 1. `ε_sc`
    have h1 : c109 ≤ 1 / 3456 := by
      rw [hc109_eq]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 1 ≤ 24)).trans
        (by rw [pow_one]; norm_num)
    have h3 : E ^ 24 ≤ Real.exp (-(4320 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) := by
      rw [show -(4320 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)) =
        (3 : ℕ) * (-(1440 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) by push_cast; ring,
        Real.exp_nat_mul, ← hE_eq]
      exact hE_ge 3 (by norm_num)
    refine (mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) h1 hce96_le1 h3 (hα_ge 17 (by norm_num))
      (hρ_ge 30 (by norm_num)) (hΛ_ge 26 (by norm_num)) le_rfl hζ24_le1
      hD12_le1 hW16_le1 hS16_le1 hC16_le1).trans_eq ?_
    ring
  · -- 2. `ε_grad`
    have h1 : c109 ≤ 1 / 16 := by
      rw [hc109_eq]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 1 ≤ 24)).trans
        (by rw [pow_one]; norm_num)
    refine (mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) h1 hce96_le1 hE24_le1 (hα_ge 3 (by norm_num))
      hρ240_le1 hΛ216_le1 hM4_le1 hζ24_le1 hD12_le1 hW16_le1 hS16_le1 hC16_le1).trans_eq ?_
    ring
  · -- 3. `ε_min`
    have hmaxd : max (d : ℝ) 1 ≤ D1 := max_le (by linarith) hD1
    have hd_sq : (Real.sqrt (max (d : ℝ) 1)) ^ 24 ≤ D1 ^ 12 := by
      rw [show (24 : ℕ) = 2 * 12 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      exact pow_le_pow_left₀ (by positivity) hmaxd 12
    have hκ_eq : psgdLocalSCModulus α Λ' M' ρ' =
        (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ' ^ 10 / Λ' ^ 8) * E := by
      rw [psgdLocalSCModulus_def, ← hE_eq]
    have h109_6912 : c109 ≤ (1 / (6912 : ℝ)) ^ 24 := by
      rw [hc109_eq]; exact pow_le_pow_left₀ (by positivity) (by norm_num) 24
    have hL_le : redLowCore c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 ≤
        ((1 / (6912 : ℝ)) ^ 24 * ce96 * E ^ 24 * α ^ 144) *
          (ρ' ^ 240 * (1 / Λ' ^ 216) * 1 * ζ1 ^ 24) *
          ((1 / (Real.sqrt (max (d : ℝ) 1)) ^ 24) * 1 * 1 * 1) :=
      mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) h109_6912 le_rfl le_rfl le_rfl le_rfl le_rfl
        hM4_le1 le_rfl (one_div_le_one_div_of_le (by positivity) hd_sq) hW16_le1 hS16_le1 hC16_le1
    refine hL_le.trans ?_
    have hpow : ((1 / (6912 : ℝ)) ^ 24 * ce96 * E ^ 24 * α ^ 144) *
          (ρ' ^ 240 * (1 / Λ' ^ 216) * 1 * ζ1 ^ 24) *
          ((1 / (Real.sqrt (max (d : ℝ) 1)) ^ 24) * 1 * 1 * 1) =
        (ζ1 * psgdLocalSCModulus α Λ' M' ρ' * α / (288 * Λ' * Real.sqrt (max (d : ℝ) 1))) ^ 24 := by
      rw [hκ_eq, hce96_eq]
      have hexp : Real.exp (-96) = (Real.exp (-4)) ^ 24 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp]
      ring
    rw [hpow]
    have hposκ : 0 < psgdLocalSCModulus α Λ' M' ρ' :=
      psgdLocalSCModulus_pos M' hα0 (zero_lt_one.trans_le hΛ1) hρ'0
    refine pow_le_pow_left₀ (by positivity) ?_ 24
    have := hζ1_eq ▸ min_le_left ζ 1
    gcongr
  · -- 4. `ε_bias`
    have hc_bd : psgdBetaGCoeff d α Λ σ μ_bd W_bd * (12 * Λ' / (ρ' ^ 2 * α)) ≤
        5520 * (Λ' ^ 3 / (ρ' ^ 2 * α ^ 4)) * W * S_sm ^ 2 * D1 := by
      rw [psgdBetaGCoeff_def, ← hΛ'_eq]
      have h1_α2 : 1 + Real.log (1 / α) ≤ 2 / α :=
        (add_le_add ((one_le_div hα0).mpr hα1) h1α_log).trans_eq (by ring)
      have hsd : Real.sqrt d ≤ D1 := by
        have hd_le : (d : ℝ) ≤ D1 := by rw [hD1_eq]; linarith only []
        have hD1_sq : D1 ≤ D1 ^ 2 := by nlinarith only [hD1]
        exact (Real.sqrt_le_sqrt hd_le).trans (Real.sqrt_le_iff.mpr ⟨by positivity, hD1_sq⟩)
      rw [← hW_eq, ← hS_eq]
      calc 230 * W * (1 + Real.log (1 / α)) * S_sm ^ 2 * (Λ' ^ 2 / α ^ 2) * Real.sqrt d *
            (12 * Λ' / (ρ' ^ 2 * α))
          ≤ 230 * W * (2 / α) * S_sm ^ 2 * (Λ' ^ 2 / α ^ 2) * D1 *
              (12 * Λ' / (ρ' ^ 2 * α)) := by gcongr
        _ = 5520 * (Λ' ^ 3 / (ρ' ^ 2 * α ^ 4)) * W * S_sm ^ 2 * D1 := by ring
    have hden_ge1 : 1 ≤ 5520 * (Λ' ^ 3 / (ρ' ^ 2 * α ^ 4)) * W * S_sm ^ 2 * D1 := by
      have hfrac : 1 ≤ Λ' ^ 3 / (ρ' ^ 2 * α ^ 4) :=
        (one_le_div (by positivity)).mpr
          ((mul_le_of_le_one_left (pow_nonneg hα0.le 4) (pow_le_one₀ hρ'0.le hρ'1)).trans
            ((pow_le_one₀ hα0.le hα1).trans (one_le_pow₀ hΛ1)))
      have : (1 : ℝ) ≤ 5520 * 1 * 1 * 1 * 1 := by norm_num
      have h1S2 : 1 ≤ S_sm ^ 2 := one_le_pow₀ hS1
      exact this.trans (by gcongr)
    have hmax_bd : max (psgdBetaGCoeff d α Λ σ μ_bd W_bd * (12 * Λ' / (ρ' ^ 2 * α))) 1 ≤
        5520 * (Λ' ^ 3 / (ρ' ^ 2 * α ^ 4)) * W * S_sm ^ 2 * D1 := max_le hc_bd hden_ge1
    have hκ_eq : psgdLocalSCModulus α Λ' M' ρ' =
        (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ' ^ 10 / Λ' ^ 8) * E := by
      rw [psgdLocalSCModulus_def, ← hE_eq]
    have h109_8 : c109 ≤ (1 / (794880000 : ℝ)) ^ 8 := by
      rw [hc109_eq]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 8 ≤ 24)).trans
        (pow_le_pow_left₀ (by positivity) (by norm_num) 8)
    have he32 : ce96 ≤ Real.exp (-32) := by rw [hce96_eq]; exact Real.exp_le_exp.mpr (by norm_num)
    have hD8 : 1 / D1 ^ 12 ≤ 1 / D1 ^ 8 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hD1 (by norm_num))
    have hW8 : 1 / W ^ 16 ≤ 1 / W ^ 8 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hW1 (by norm_num))
    have hL_le : redLowCore c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 ≤
        ((1 / (794880000 : ℝ)) ^ 8 * Real.exp (-32) * E ^ 8 * α ^ 72) *
          (ρ' ^ 96 * (1 / Λ' ^ 88) * 1 * ζ1 ^ 16) *
          ((1 / D1 ^ 8) * (1 / W ^ 8) * (1 / S_sm ^ 16) * 1) :=
      mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) h109_8 he32 (hE_ge 8 (by norm_num))
        (hα_ge 72 (by norm_num)) (hρ_ge 96 (by norm_num)) (hΛ_ge 88 (by norm_num))
        hM4_le1 (hζ_ge 16 (by norm_num)) hD8 hW8 le_rfl hC16_le1
    refine hL_le.trans ?_
    have hpow : ((1 / (794880000 : ℝ)) ^ 8 * Real.exp (-32) * E ^ 8 * α ^ 72) *
          (ρ' ^ 96 * (1 / Λ' ^ 88) * 1 * ζ1 ^ 16) *
          ((1 / D1 ^ 8) * (1 / W ^ 8) * (1 / S_sm ^ 16) * 1) =
        (psgdLocalSCModulus α Λ' M' ρ' * ζ1 ^ 2 /
          (6000 * (5520 * (Λ' ^ 3 / (ρ' ^ 2 * α ^ 4)) * W * S_sm ^ 2 * D1))) ^ 8 := by
      rw [hκ_eq]
      have hc : (1 / (794880000 : ℝ)) ^ 8 = ((1 / 24 : ℝ) / (6000 * 5520)) ^ 8 := by norm_num
      have hexp : Real.exp (-32) = (Real.exp (-4)) ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hc, hexp]
      field_simp [hα0.ne', hρ'0.ne', (zero_lt_one.trans_le hΛ1).ne',
        (zero_lt_one.trans_le hW1).ne', (zero_lt_one.trans_le hS1).ne',
        (zero_lt_one.trans_le hD1).ne']
    rw [hpow]
    have hposκ : 0 < psgdLocalSCModulus α Λ' M' ρ' :=
      psgdLocalSCModulus_pos M' hα0 (zero_lt_one.trans_le hΛ1) hρ'0
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    have hζ_le : ζ1 ≤ ζ := hζ1_eq ▸ min_le_left ζ 1
    have hmax_pos : 0 < max (psgdBetaGCoeff d α Λ σ μ_bd W_bd * (12 * Λ' / (ρ' ^ 2 * α))) 1 :=
      lt_max_iff.mpr (Or.inr zero_lt_one)
    gcongr
  · -- 5. `ε_bm`
    have hμg_pos : 0 < psgdMuG d α Λ M ρ σ μ_bd W_bd := by
      rw [psgdMuG_def]
      exact Real.sqrt_pos.mpr
        ((by norm_num : (0 : ℝ) < 45000).trans_le
          (psgdSecondMomentSq_ge_one d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0))
    have hμg_ge200 : 200 ≤ psgdMuG d α Λ M ρ σ μ_bd W_bd := by
      rw [psgdMuG_def]
      exact Real.le_sqrt_of_sq_le
        ((by norm_num : (200 : ℝ) ^ 2 ≤ 45000).trans
          (psgdSecondMomentSq_ge_one d Λ M hα0 hα1 hρ0 hσ1 hμ0 hW0))
    have hμg_low : 200 * Real.sqrt d * W * (1 + Real.log (1 / α)) * S_sm ^ 2 * Λ' ^ 2 /
        (α * Real.sqrt α) ≤ psgdMuG d α Λ M ρ σ μ_bd W_bd := by
      rw [psgdMuG_def]
      refine Real.le_sqrt_of_sq_le ?_
      rw [psgdSecondMomentSq_def, ← hΛ'_eq, ← hM'_eq, ← hρ'_eq, ← hW_eq, ← hS_eq]
      have hdsq : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have hαsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα0.le
      have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith only []
      have hM4 : 1 ≤ M' ^ 4 := one_le_pow₀ hM1
      have hρ4 : ρ' ^ 4 ≤ 1 := pow_le_one₀ hρ'0.le hρ'1
      have h40 : (200 : ℝ) ^ 2 ≤ 45000 := by norm_num
      have h1Lα : 0 ≤ 1 + Real.log (1 / α) := by
        have := Real.log_nonneg ((one_le_div hα0).mpr hα1); linarith only [this]
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hdsq, hαsq]
      rw [show (200 : ℝ) ^ 2 * (d : ℝ) * W ^ 2 * (1 + Real.log (1 / α)) ^ 2 * (S_sm ^ 2) ^ 2 *
            (Λ' ^ 2) ^ 2 / (α ^ 2 * α) =
          (200 : ℝ) ^ 2 * (d : ℝ) * W ^ 2 * (1 + Real.log (1 / α)) ^ 2 * S_sm ^ 4 * Λ' ^ 4 * 1 /
            (1 * α ^ 3) by ring]
      calc (200 : ℝ) ^ 2 * (d : ℝ) * W ^ 2 * (1 + Real.log (1 / α)) ^ 2 * S_sm ^ 4 * Λ' ^ 4 * 1 /
            (1 * α ^ 3)
          ≤ 45000 * ((d : ℝ) + 1) * W ^ 2 * (1 + Real.log (1 / α)) ^ 2 * S_sm ^ 4 * Λ' ^ 4 * 1 /
              (1 * α ^ 3) := by gcongr
        _ ≤ 45000 * ((d : ℝ) + 1) * W ^ 2 * (1 + Real.log (1 / α)) ^ 2 * S_sm ^ 4 * Λ' ^ 4 *
              M' ^ 4 / (ρ' ^ 4 * α ^ 3) := by gcongr
    have hcβ_le : psgdBetaGCoeff d α Λ σ μ_bd W_bd ≤
        (230 / 200) * (1 / Real.sqrt α) * psgdMuG d α Λ M ρ σ μ_bd W_bd := by
      rw [psgdBetaGCoeff_def, ← hΛ'_eq, ← hW_eq, ← hS_eq]
      calc 230 * W * (1 + Real.log (1 / α)) * S_sm ^ 2 * (Λ' ^ 2 / α ^ 2) * Real.sqrt d
          = (230 / 200) * (1 / Real.sqrt α) *
              (200 * Real.sqrt d * W * (1 + Real.log (1 / α)) * S_sm ^ 2 * Λ' ^ 2 /
                (α * Real.sqrt α)) *
              (α * Real.sqrt α * Real.sqrt α / α ^ 2) := by
            have hrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
            field_simp [hα0.ne', hrt.ne']
        _ = (230 / 200) * (1 / Real.sqrt α) *
              (200 * Real.sqrt d * W * (1 + Real.log (1 / α)) * S_sm ^ 2 * Λ' ^ 2 /
                (α * Real.sqrt α)) := by
            rw [mul_assoc (α : ℝ) (Real.sqrt α) (Real.sqrt α), Real.mul_self_sqrt hα0.le,
              show α * α / α ^ 2 = 1 by field_simp [hα0.ne'], mul_one]
        _ ≤ (230 / 200) * (1 / Real.sqrt α) * psgdMuG d α Λ M ρ σ μ_bd W_bd := by gcongr
    have hmax_cβ : max (psgdBetaGCoeff d α Λ σ μ_bd W_bd) 1 ≤
        (230 / 200) * (1 / Real.sqrt α) * psgdMuG d α Λ M ρ σ μ_bd W_bd := by
      refine max_le hcβ_le ?_
      have h1rt : 1 ≤ 1 / Real.sqrt α :=
        (one_le_div (Real.sqrt_pos.mpr hα0)).mpr (Real.sqrt_le_one.mpr hα1)
      calc (1 : ℝ) ≤ (230 / 200) * 1 * 200 := by norm_num
        _ ≤ (230 / 200) * (1 / Real.sqrt α) * psgdMuG d α Λ M ρ σ μ_bd W_bd := by gcongr
    have hratio : α / 2 ≤ psgdMuG d α Λ M ρ σ μ_bd W_bd /
        max (psgdBetaGCoeff d α Λ σ μ_bd W_bd) 1 := by
      have h200 : α / 2 ≤ (200 / 230) * Real.sqrt α := by
        have hα_sq_le : α ^ 2 ≤ α := by nlinarith only [hα0, hα1]
        have hsq : α ≤ Real.sqrt α := by
          calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα0.le).symm
            _ ≤ Real.sqrt α := Real.sqrt_le_sqrt hα_sq_le
        linarith only [hsq, hα0]
      refine h200.trans ((le_div_iff₀ (by positivity)).mpr ?_)
      have hrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
      calc (200 / 230 : ℝ) * Real.sqrt α * max (psgdBetaGCoeff d α Λ σ μ_bd W_bd) 1
          ≤ (200 / 230 : ℝ) * Real.sqrt α *
              ((230 / 200) * (1 / Real.sqrt α) * psgdMuG d α Λ M ρ σ μ_bd W_bd) := by gcongr
        _ = psgdMuG d α Λ M ρ σ μ_bd W_bd := by field_simp [hrt.ne']
    have h1 : c109 ≤ (1 / 2 : ℝ) ^ 8 := by
      rw [hc109_eq]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 8 ≤ 24)).trans
        (pow_le_pow_left₀ (by positivity) (by norm_num) 8)
    refine (mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) h1 hce96_le1 hE24_le1 (hα_ge 8 (by norm_num))
      hρ240_le1 hΛ216_le1 hM4_le1 hζ24_le1 hD12_le1 hW16_le1 hS16_le1 hC16_le1).trans ?_
    rw [show ((1 / 2 : ℝ) ^ 8 * 1 * 1 * α ^ 8) * (1 * 1 * 1 * 1) * (1 * 1 * 1 * 1) =
        (α / 2) ^ 8 by ring]
    exact pow_le_pow_left₀ (by positivity) hratio 8
  · -- 6. `ε_rs`
    set A := 64 * C_R ^ 2 * (1 + Real.log (1 / α)) * W ^ 2 * (μ_bd + σ + Λ' / α) ^ 2
    have h1α_nn : 0 ≤ 1 + Real.log (1 / α) := by
      have := Real.log_nonneg ((one_le_div hα0).mpr hα1); linarith only [this]
    have hA_le : A ≤ 512 * (Λ' ^ 2 / α ^ 3) * C1 ^ 2 * W ^ 2 * S_sm ^ 2 := by
      have h1_α : 1 + Real.log (1 / α) ≤ 2 / α :=
        (add_le_add ((one_le_div hα0).mpr hα1) h1α_log).trans_eq (by ring)
      have hC_le : C_R ≤ C1 := by linarith only [hC1_eq]
      have hms_le : μ_bd + σ + Λ' / α ≤ 2 * S_sm * (Λ' / α) := by
        have h1 : 1 ≤ Λ' / α := (one_le_div hα0).mpr (hα1.trans hΛ1)
        have h2 : μ_bd + σ ≤ S_sm * (Λ' / α) := by
          rw [show μ_bd + σ = S_sm by rw [hS_eq]; ring]
          exact le_mul_of_one_le_right (zero_le_one.trans hS1) h1
        have h3 : Λ' / α ≤ S_sm * (Λ' / α) := le_mul_of_one_le_left (by positivity) hS1
        linarith only [h2, h3]
      calc A ≤ 64 * C1 ^ 2 * (2 / α) * W ^ 2 * (2 * S_sm * (Λ' / α)) ^ 2 := by
            dsimp [A]; gcongr
        _ = 512 * (Λ' ^ 2 / α ^ 3) * C1 ^ 2 * W ^ 2 * S_sm ^ 2 := by ring
    have hden_ge1 : 1 ≤ 512 * (Λ' ^ 2 / α ^ 3) * C1 ^ 2 * W ^ 2 * S_sm ^ 2 := by
      have h1_Lα : 1 ≤ Λ' ^ 2 / α ^ 3 :=
        (one_le_div (pow_pos hα0 3)).mpr ((pow_le_one₀ hα0.le hα1).trans (one_le_pow₀ hΛ1))
      have h1C2 : 1 ≤ C1 ^ 2 := one_le_pow₀ hC1
      have h1W2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
      have h1S2 : 1 ≤ S_sm ^ 2 := one_le_pow₀ hS1
      have : (1 : ℝ) ≤ 512 * 1 * 1 * 1 * 1 := by norm_num
      exact this.trans (by gcongr)
    have hmaxA : max A 1 ≤ 512 * (Λ' ^ 2 / α ^ 3) * C1 ^ 2 * W ^ 2 * S_sm ^ 2 :=
      max_le hA_le hden_ge1
    have h109_8 : c109 ≤ (1 / (4608 : ℝ)) ^ 8 := by
      rw [hc109_eq]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 8 ≤ 24)).trans
        (pow_le_pow_left₀ (by positivity) (by norm_num) 8)
    have hL_le : redLowCore c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 ≤
        ((1 / (4608 : ℝ)) ^ 8 * 1 * 1 * α ^ 24) *
          (1 * (1 / Λ' ^ 16) * 1 * 1) * (1 * (1 / W ^ 16) * (1 / S_sm ^ 16) * (1 / C1 ^ 16)) :=
      mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) h109_8 hce96_le1 hE24_le1 (hα_ge 24 (by norm_num))
        hρ240_le1 (hΛ_ge 16 (by norm_num)) hM4_le1 hζ24_le1 hD12_le1 le_rfl le_rfl le_rfl
    refine hL_le.trans ?_
    have hpow : ((1 / (4608 : ℝ)) ^ 8 * 1 * 1 * α ^ 24) *
          (1 * (1 / Λ' ^ 16) * 1 * 1) * (1 * (1 / W ^ 16) * (1 / S_sm ^ 16) * (1 / C1 ^ 16)) =
        1 / (9 * (512 * (Λ' ^ 2 / α ^ 3) * C1 ^ 2 * W ^ 2 * S_sm ^ 2)) ^ 8 := by
      have hc : (1 / (4608 : ℝ)) ^ 8 = (1 / (9 * 512 : ℝ)) ^ 8 := by norm_num
      rw [hc]
      field_simp [(zero_lt_one.trans_le hΛ1).ne', hα0.ne', (zero_lt_one.trans_le hC1).ne',
        (zero_lt_one.trans_le hW1).ne', (zero_lt_one.trans_le hS1).ne']
    rw [hpow, ← hW_eq]
    have hmulA : 9 * max A 1 ≤ 9 * (512 * (Λ' ^ 2 / α ^ 3) * C1 ^ 2 * W ^ 2 * S_sm ^ 2) :=
      mul_le_mul_of_nonneg_left hmaxA (by norm_num)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hmulA 8)
  · -- 7. `1`
    refine (mul12_le hc109_0 hce96_0 (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hc109_le1 hce96_le1 hE24_le1 hα144_le1
      hρ240_le1 hΛ216_le1 hM4_le1 hζ24_le1 hD12_le1 hW16_le1 hS16_le1 hC16_le1).trans_eq ?_
    ring

private lemma redLowCore_eq_prod (c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 : ℝ) :
    c109 * (ce96 * E ^ 24) * (α ^ 144 * ρ' ^ 240 / (Λ' ^ 216 * M' ^ 4)) *
        (ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * C1 ^ 16)) =
      redLowCore c109 ce96 E α ρ' Λ' M' ζ1 D1 W S_sm C1 := by
  rw [redLowCore]; ring

/-- Explicit `exp(-poly(Λ, M, 1/ρ, 1/α)) * poly(ζ, 1/d, 1/(σ+μ_bd), 1/(1+W_bd), 1/(C_R+1))`
lower bound on `reductionEpsReq`, matching `thm:reduction` (`main.tex` L1554--1568). -/
theorem reductionEpsReq_ge_exp_poly (d : ℕ) {α Λ M ρ σ μ_bd W_bd C_R ζ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hσ1 : 1 ≤ σ) (hμ0 : 0 ≤ μ_bd) (hW0 : 0 ≤ W_bd)
    (hC_R : 0 ≤ C_R) (hζ : 0 < ζ) :
    let Λ' := max Λ 1
    let M' := max M 1
    let ρ' := min ρ 1
    let D1 := (d : ℝ) + 1
    let S_sm := σ + μ_bd
    let W := 1 + W_bd
    let C1 := C_R + 1
    let ζ1 := min ζ 1
    (1 / (10 ^ 9 : ℝ)) ^ 24 *
        Real.exp (-(96 + 34560 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) *
        (α ^ 144 * ρ' ^ 240 / (Λ' ^ 216 * M' ^ 4)) *
        (ζ1 ^ 24 / (D1 ^ 12 * W ^ 16 * S_sm ^ 16 * C1 ^ 16)) ≤
      reductionEpsReq d α Λ M ρ σ μ_bd W_bd C_R ζ := by
  intro Λ' M' ρ' D1 S_sm W C1 ζ1
  have hcore := reductionEpsReq_ge_exp_poly_core d (α := α) (Λ := Λ) (M := M) (ρ := ρ)
    (σ := σ) (μ_bd := μ_bd) (W_bd := W_bd) (C_R := C_R) (ζ := ζ)
    (c109 := (1 / (10 ^ 9 : ℝ)) ^ 24) (ce96 := Real.exp (-96))
    (E := Real.exp (-(1440 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))))
    (Λ' := Λ') (M' := M') (ρ' := ρ') (D1 := D1) (S_sm := S_sm) (W := W) (C1 := C1) (ζ1 := ζ1)
    hα0 hα1 hρ0 hσ1 hμ0 hW0 hC_R hζ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine le_trans (le_of_eq ?_) hcore
  have hexp : Real.exp (-(96 + 34560 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) =
      Real.exp (-96) * (Real.exp (-(1440 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3)))) ^ 24 := by
    rw [neg_add, Real.exp_add, ← Real.exp_nat_mul]
    congr 1; congr 1; push_cast; ring
  rw [hexp]
  exact redLowCore_eq_prod _ _ _ _ _ _ _ _ _ _ _ _

end ParameterSchedules

end Papers.arxiv_2602_12534

end
