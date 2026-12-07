module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. S. Behmanush, M. Küçükaslan, "A
   generalization of the Lebesgue density theorem via modulus density", arXiv:2604.13626v1,
   https://arxiv.org/abs/2604.13626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13626.ModulusDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexample to Converse Density, Descriptive Complexity, Operator Laws, and $\psi$-Density

This module formalizes the remaining results of Section 1 (Example 1, Propositions 2–4,
Theorems 5–6, and Corollary 1) of H. S. Behmanush and M. Küçükaslan, *A generalization of the
Lebesgue density theorem via modulus density* (`arXiv:2604.13626v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_13626.logModulus`, `Papers.arxiv_2604_13626.dyadicGapSet`,
  `Papers.arxiv_2604_13626.zero_mem_lebesgueDensityPoints_dyadicGapSet`,
  `Papers.arxiv_2604_13626.zero_notMem_modulusDensityPoints_dyadicGapSet`: Example 1 showing
  that a Lebesgue density point need not be a $\gamma$-density point.
* `Papers.arxiv_2604_13626.mem_modulusDensityPoints_iff_tendsto_nat`: sequential characterization
  of $\gamma$-density points along $\alpha_n = 1/(n+1)$ (Proposition 2).
* `Papers.arxiv_2604_13626.IsFSigmaDelta`,
  `Papers.arxiv_2604_13626.isFSigmaDelta_modulusDensityPoints`,
  `Papers.arxiv_2604_13626.measurableSet_modulusDensityPoints`: $F_{\sigma\delta}$ complexity and
  Borel/Lebesgue measurability of $\mathcal{D}_\gamma(A)$, $\mathcal{D}_\gamma^+(A)$, and
  $\mathcal{D}_\gamma^-(A)$ (Proposition 3).
* `Papers.arxiv_2604_13626.modulusDensityPoints_add_const`: translation equivariance
  $\mathcal{D}_\gamma(A + z) = \mathcal{D}_\gamma(A) + z$ (Proposition 4).
* `Papers.arxiv_2604_13626.modulusDensityPoints_empty`,
  `Papers.arxiv_2604_13626.modulusDensityPoints_univ`,
  `Papers.arxiv_2604_13626.modulusDensityPoints_mono`,
  `Papers.arxiv_2604_13626.modulusDensityPoints_congr_ae`,
  `Papers.arxiv_2604_13626.modulusDensityPoints_inter`: operator axioms for $\mathcal{D}_\gamma$
  (Theorem 5).
* `Papers.arxiv_2604_13626.IsLowerDensityOperator`,
  `Papers.arxiv_2604_13626.isLowerDensityOperator_modulusDensityPoints_of_conditionA`:
  lower-density operator property under Condition (A) (Corollary 1).
* `Papers.arxiv_2604_13626.PsiFunction`, `Papers.arxiv_2604_13626.psiDensityPoints`,
  `Papers.arxiv_2604_13626.modulusOfPsi`,
  `Papers.arxiv_2604_13626.psiDensityPoints_subset_modulusDensityPoints`: comparison between
  $\psi$-density points and $\gamma$-density points (Theorem 6).

## Source correspondence

* `main.tex` (`arXiv:2604.13626v1`, Section 1):
  * Example 1 (lines 257–325): `logModulus`, `dyadicGapSet`,
    `zero_mem_lebesgueDensityPoints_dyadicGapSet`,
    `zero_notMem_modulusDensityPoints_dyadicGapSet`.
  * Proposition 2 (lines 385–427): `mem_modulusDensityPoints_iff_tendsto_nat`.
  * Proposition 3 (lines 428–457): `IsFSigmaDelta`, `isFSigmaDelta_modulusDensityPoints`,
    `isFSigmaDelta_rightModulusDensityPoints`, `isFSigmaDelta_leftModulusDensityPoints`,
    `measurableSet_modulusDensityPoints`, `measurableSet_rightModulusDensityPoints`,
    `measurableSet_leftModulusDensityPoints`.
  * Proposition 4 (lines 458–474): `modulusDensityPoints_add_const`.
  * Theorem 5 (lines 476–578): `modulusDensityPoints_empty`,
    `modulusDensityPoints_univ`, `modulusDensityPoints_mono`, `modulusDensityPoints_congr_ae`,
    `modulusDensityPoints_inter`.
  * Corollary 1 (lines 580–585): `IsLowerDensityOperator`,
    `isLowerDensityOperator_modulusDensityPoints_of_conditionA`.
  * Theorem 6 (lines 587–677): `PsiFunction`, `psiDensityPoints`,
    `modulusOfPsi`, `psiDensityPoints_subset_modulusDensityPoints`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_13626

/-! ### Example 1: Logarithmic modulus and dyadic gap set -/

section Example17

/-- Raw formula for the logarithmic modulus function in Example 1:
`0` for `t ≤ 0`, `1 / log(e / t)` for `0 < t ≤ exp (-1)`, and `(e / 4) * t + 1 / 4` for
`t > exp (-1)`. -/
noncomputable def logModulusRaw (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ Real.exp (-1) then 1 / Real.log (Real.exp 1 / t)
  else Real.exp 1 / 4 * t + 1 / 4

private lemma log_exp_div_eq {t : ℝ} (ht : 0 < t) :
    Real.log (Real.exp 1 / t) = 1 - Real.log t := by
  rw [Real.log_div (Real.exp_ne_zero 1) ht.ne', Real.log_exp]

private lemma two_le_log_exp_div {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.exp (-1)) :
    2 ≤ Real.log (Real.exp 1 / t) := by
  rw [log_exp_div_eq ht0]
  have hlog : Real.log t ≤ -1 := by
    calc
      Real.log t ≤ Real.log (Real.exp (-1)) := Real.log_le_log ht0 ht1
      _ = -1 := Real.log_exp (-1)
  linarith

private lemma logModulusRaw_at_exp_neg_one :
    logModulusRaw (Real.exp (-1)) = 1 / 2 := by
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  simp only [logModulusRaw, not_le.2 hpos, le_rfl, ↓reduceIte, log_exp_div_eq hpos, Real.log_exp]
  norm_num

lemma logModulusRaw_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ logModulusRaw t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [logModulusRaw]
  · simp only [logModulusRaw, not_le.2 ht0, ↓reduceIte]
    split_ifs with h1
    · have hden := two_le_log_exp_div ht0 h1
      positivity
    · have he : 0 < Real.exp 1 := Real.exp_pos 1
      positivity

lemma logModulusRaw_monotoneOn : MonotoneOn logModulusRaw (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp only [logModulusRaw, le_rfl, ↓reduceIte]
    exact logModulusRaw_nonneg hb
  · have hb0 : 0 < b := ha0.trans_le hab
    simp only [logModulusRaw, not_le.2 ha0, not_le.2 hb0, ↓reduceIte]
    split_ifs with ha1 hb1 hb1
    · have hden_b : 0 < Real.log (Real.exp 1 / b) := by linarith [two_le_log_exp_div hb0 hb1]
      have hden_le : Real.log (Real.exp 1 / b) ≤ Real.log (Real.exp 1 / a) := by
        rw [log_exp_div_eq ha0, log_exp_div_eq hb0]
        linarith [Real.log_le_log ha0 hab]
      exact one_div_le_one_div_of_le hden_b hden_le
    · push Not at hb1
      have hleft : 1 / Real.log (Real.exp 1 / a) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (two_le_log_exp_div ha0 ha1)
      have hright : 1 / 2 ≤ Real.exp 1 / 4 * b + 1 / 4 := by
        have hmul : 1 ≤ Real.exp 1 * b := by
          calc
            1 = Real.exp 1 * Real.exp (-1) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ Real.exp 1 * b := mul_le_mul_of_nonneg_left hb1.le (Real.exp_pos 1).le
        linarith
      exact hleft.trans hright
    · exact False.elim (ha1 (hab.trans hb1))
    · have he : 0 < Real.exp 1 := Real.exp_pos 1
      linarith [mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ Real.exp 1 / 4)]

lemma logModulusRaw_div_antitone : AntitoneOn (fun t : ℝ ↦ logModulusRaw t / t) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := mem_Ioi.1 ha
  have hb0 : 0 < b := mem_Ioi.1 hb
  simp only [logModulusRaw, not_le.2 ha0, not_le.2 hb0, ↓reduceIte]
  split_ifs with hb1 ha1 ha1
  · have hda : 0 < a * Real.log (Real.exp 1 / a) :=
      mul_pos ha0 (by linarith [two_le_log_exp_div ha0 ha1])
    rw [div_div, div_div]
    refine one_div_le_one_div_of_le
      (mul_pos (by linarith [two_le_log_exp_div ha0 ha1]) ha0) ?_
    rw [log_exp_div_eq ha0, log_exp_div_eq hb0]
    set u := -Real.log a
    set v := -Real.log b
    have hv1 : 1 ≤ v := by
      have : Real.log b ≤ -1 := by
        calc
          Real.log b ≤ Real.log (Real.exp (-1)) := Real.log_le_log hb0 hb1
          _ = -1 := Real.log_exp (-1)
      dsimp [v]; linarith
    have hvu : v ≤ u := by
      dsimp [u, v]; linarith [Real.log_le_log ha0 hab]
    have ha_eq : a = Real.exp (-u) := by
      dsimp [u]; rw [neg_neg, Real.exp_log ha0]
    have hb_eq : b = Real.exp (-v) := by
      dsimp [v]; rw [neg_neg, Real.exp_log hb0]
    rw [ha_eq, hb_eq, Real.log_exp, Real.log_exp]
    have hsub1 : 1 - -u = 1 + u := by ring
    have hsub2 : 1 - -v = 1 + v := by ring
    rw [hsub1, hsub2]
    have h1v : 0 < 1 + v := by linarith
    have hstep1 : (1 + u) / (1 + v) ≤ Real.exp (u - v) := by
      calc
        (1 + u) / (1 + v) = (u - v) / (1 + v) + 1 := by field_simp [h1v.ne']; ring
        _ ≤ Real.exp ((u - v) / (1 + v)) := Real.add_one_le_exp _
        _ ≤ Real.exp (u - v) := by
            apply Real.exp_le_exp.2
            exact div_le_self (sub_nonneg.2 hvu) (by linarith)
    have hmul : (1 + u) ≤ Real.exp (u - v) * (1 + v) := (div_le_iff₀ h1v).1 hstep1
    calc
      (1 + u) * Real.exp (-u)
        ≤ (Real.exp (u - v) * (1 + v)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (1 + v) * (Real.exp (-u) * Real.exp (u - v)) := by ring
      _ = (1 + v) * Real.exp (-v) := by
          rw [← Real.exp_add]
          ring_nf
  · exact False.elim (ha1 (hab.trans hb1))
  · push Not at hb1
    have h_mid : 1 / 2 / Real.exp (-1) ≤ (1 / Real.log (Real.exp 1 / a)) / a := by
      have ha_mid : a * Real.log (Real.exp 1 / a) ≤ Real.exp (-1) * 2 := by
        rw [log_exp_div_eq ha0]
        set u := -Real.log a
        have hu1 : 1 ≤ u := by
          have : Real.log a ≤ -1 := by
            calc
              Real.log a ≤ Real.log (Real.exp (-1)) := Real.log_le_log ha0 ha1
              _ = -1 := Real.log_exp (-1)
          dsimp [u]; linarith
        have ha_eq : a = Real.exp (-u) := by dsimp [u]; rw [neg_neg, Real.exp_log ha0]
        rw [ha_eq, Real.log_exp]
        have hsub1 : 1 - -u = 1 + u := by ring
        rw [hsub1]
        have h12 : (1 + u) / 2 ≤ Real.exp (u - 1) := by
          calc
            (1 + u) / 2 = (u - 1) / 2 + 1 := by ring
            _ ≤ Real.exp ((u - 1) / 2) := Real.add_one_le_exp _
            _ ≤ Real.exp (u - 1) := Real.exp_le_exp.2 (by linarith)
        have hmul : 1 + u ≤ Real.exp (u - 1) * 2 := (div_le_iff₀ (by norm_num)).1 h12
        calc
          Real.exp (-u) * (1 + u)
            ≤ Real.exp (-u) * (Real.exp (u - 1) * 2) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
          _ = (Real.exp (-u) * Real.exp (u - 1)) * 2 := by ring
          _ = Real.exp (-1) * 2 := by rw [← Real.exp_add]; ring_nf
      rw [div_div, div_div]
      exact one_div_le_one_div_of_le
        (mul_pos (by linarith [two_le_log_exp_div ha0 ha1]) ha0) (by linarith [ha_mid])
    have h_right : (Real.exp 1 / 4 * b + 1 / 4) / b ≤ 1 / 2 / Real.exp (-1) := by
      have h1 : (Real.exp 1 / 4 * b + 1 / 4) / b = Real.exp 1 / 4 + 1 / (4 * b) := by
        field_simp [hb0.ne']
      have h2 : 1 / 2 / Real.exp (-1) = Real.exp 1 / 2 := by
        rw [Real.exp_neg]
        field_simp
      rw [h1, h2]
      have hb_inv : 1 / (4 * b) ≤ Real.exp 1 / 4 := by
        have hmul : 1 ≤ Real.exp 1 * b := by
          calc
            1 = Real.exp 1 * Real.exp (-1) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ Real.exp 1 * b := mul_le_mul_of_nonneg_left hb1.le (Real.exp_pos 1).le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    exact h_right.trans h_mid
  · have h1 : (Real.exp 1 / 4 * b + 1 / 4) / b = Real.exp 1 / 4 + 1 / (4 * b) := by
      field_simp [hb0.ne']
    have h2 : (Real.exp 1 / 4 * a + 1 / 4) / a = Real.exp 1 / 4 + 1 / (4 * a) := by
      field_simp [ha0.ne']
    rw [h1, h2]
    gcongr

lemma logModulusRaw_subadditive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logModulusRaw (a + b) ≤ logModulusRaw a + logModulusRaw b := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp [logModulusRaw]
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp [logModulusRaw]
  have hab0 : 0 < a + b := add_pos ha0 hb0
  have h1 : logModulusRaw (a + b) / (a + b) ≤ logModulusRaw a / a :=
    logModulusRaw_div_antitone ha0 hab0 (by linarith)
  have h2 : logModulusRaw (a + b) / (a + b) ≤ logModulusRaw b / b :=
    logModulusRaw_div_antitone hb0 hab0 (by linarith)
  have hm1 : a * logModulusRaw (a + b) ≤ logModulusRaw a * (a + b) := by
    have := (div_le_div_iff₀ hab0 ha0).1 h1
    linarith
  have hm2 : b * logModulusRaw (a + b) ≤ logModulusRaw b * (a + b) := by
    have := (div_le_div_iff₀ hab0 hb0).1 h2
    linarith
  have hsum : (a + b) * logModulusRaw (a + b) ≤ (logModulusRaw a + logModulusRaw b) * (a + b) := by
    linarith
  nlinarith

/-- The logarithmic modulus function `γ` of Example 1:
`γ(0) = 0`, `γ(t) = 1 / log(e / t)` for `0 < t ≤ e⁻¹`, and `γ(t) = (e / 4) t + 1 / 4` for
`t > e⁻¹`. -/
noncomputable def logModulus : ModulusFunction where
  toFun := logModulusRaw
  nonneg' _ ha := logModulusRaw_nonneg ha
  eq_zero_iff' t ht := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [logModulusRaw, h0]⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · rfl
    · exfalso
      simp only [logModulusRaw, not_le.2 ht0, ↓reduceIte] at h0
      split_ifs at h0 with h1
      · have hden := two_le_log_exp_div ht0 h1
        have hpos : 0 < 1 / Real.log (Real.exp 1 / t) := by positivity
        linarith
      · have he : 0 < Real.exp 1 := Real.exp_pos 1
        have hpos : 0 < Real.exp 1 / 4 * t + 1 / 4 := by positivity
        linarith
  subadditive' _ _ ha hb := logModulusRaw_subadditive ha hb
  continuousWithinAt_zero' := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ := min (Real.exp (-1)) (Real.exp (1 - 2 / ε))
    have hδ : 0 < δ := lt_min (Real.exp_pos _) (Real.exp_pos _)
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
    simp only [logModulusRaw, le_rfl, ↓reduceIte, sub_zero, Real.dist_eq]
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa using hε
    · have ht_le_e : t ≤ Real.exp (-1) := hdist.le.trans (min_le_left _ _)
      have ht_lt_2 : t < Real.exp (1 - 2 / ε) := hdist.trans_le (min_le_right _ _)
      simp only [not_le.2 ht0, ht_le_e, ↓reduceIte]
      have hden_pos : 0 < Real.log (Real.exp 1 / t) := by linarith [two_le_log_exp_div ht0 ht_le_e]
      rw [abs_of_nonneg (by positivity)]
      have hlog_gt : 2 / ε < Real.log (Real.exp 1 / t) := by
        rw [log_exp_div_eq ht0]
        have hlt : Real.log t < 1 - 2 / ε := by
          calc
            Real.log t < Real.log (Real.exp (1 - 2 / ε)) := Real.log_lt_log ht0 ht_lt_2
            _ = 1 - 2 / ε := Real.log_exp _
        linarith
      calc
        1 / Real.log (Real.exp 1 / t) < 1 / (2 / ε) :=
          one_div_lt_one_div_of_lt (by positivity) hlog_gt
        _ = ε / 2 := by field_simp [hε.ne']
        _ < ε := half_lt_self hε
  monotoneOn' := logModulusRaw_monotoneOn

theorem logModulus_apply_of_pos_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.exp (-1)) :
    logModulus t = 1 / Real.log (Real.exp 1 / t) := by
  change logModulusRaw t = _
  simp [logModulusRaw, not_le.2 ht0, ht1]

/-- Dyadic sequence `t_n = 2 ^ (-(n + 1))` (`n = 0, 1, 2, ...`, indexing `2⁻¹, 2⁻², ...`). -/
noncomputable def dyadicSeq (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ))

/-- Dyadic gap lengths `δ_n = t_n ^ 2 - t_{n+1} ^ 2`. -/
noncomputable def dyadicDelta (n : ℕ) : ℝ := dyadicSeq n ^ 2 - dyadicSeq (n + 1) ^ 2

/-- Open intervals `I_n = (t_{n+1}, t_{n+1} + δ_n / 2)` from Example 1. -/
@[expose] noncomputable def dyadicGapInterval (n : ℕ) : Set ℝ :=
  Ioo (dyadicSeq (n + 1)) (dyadicSeq (n + 1) + dyadicDelta n / 2)

/-- The symmetric union of dyadic gap intervals `Bᶜ = ⋃ n, (I_n ∪ -I_n)` in Example 1. -/
@[expose] noncomputable def dyadicGapCompl : Set ℝ :=
  ⋃ n : ℕ, dyadicGapInterval n ∪ Neg.neg '' dyadicGapInterval n

/-- The Borel set `B = ℝ \ Bᶜ` of Example 1. -/
@[expose] noncomputable def dyadicGapSet : Set ℝ := dyadicGapComplᶜ

private lemma dyadicSeq_pos (n : ℕ) : 0 < dyadicSeq n := zpow_pos (by norm_num) _

private lemma dyadicSeq_eq_two_mul_succ (n : ℕ) : dyadicSeq n = 2 * dyadicSeq (n + 1) := by
  simp only [dyadicSeq]
  have hexp : -(n + 1 : ℤ) = 1 + -((n + 1 : ℕ) + 1 : ℤ) := by omega
  rw [hexp, zpow_add₀ (by norm_num), zpow_one]

private lemma dyadicDelta_eq (n : ℕ) : dyadicDelta n = 3 * dyadicSeq (n + 1) ^ 2 := by
  rw [dyadicDelta, dyadicSeq_eq_two_mul_succ n]
  ring

private lemma dyadicDelta_pos (n : ℕ) : 0 < dyadicDelta n := by
  rw [dyadicDelta_eq]
  have := dyadicSeq_pos (n + 1)
  positivity

private lemma dyadicGapInterval_subset_Ioo (n : ℕ) :
    dyadicGapInterval n ⊆ Ioo (dyadicSeq (n + 1)) (dyadicSeq n) := by
  intro x hx
  refine ⟨hx.1, hx.2.trans_le ?_⟩
  rw [dyadicDelta_eq, dyadicSeq_eq_two_mul_succ n]
  have hpos : 0 < dyadicSeq (n + 1) := dyadicSeq_pos (n + 1)
  have hle : dyadicSeq (n + 1) ≤ 1 / 2 := by
    simp only [dyadicSeq]
    calc
      (2 : ℝ) ^ (-(n + 1 + 1 : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  nlinarith

private lemma neg_image_dyadicGapInterval (n : ℕ) :
    Neg.neg '' dyadicGapInterval n =
      Ioo (-(dyadicSeq (n + 1) + dyadicDelta n / 2)) (-dyadicSeq (n + 1)) := by
  ext x
  simp only [dyadicGapInterval, mem_image, mem_Ioo]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro hx
    exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩

private lemma measurableSet_dyadicGapPiece (n : ℕ) :
    MeasurableSet (dyadicGapInterval n ∪ Neg.neg '' dyadicGapInterval n) := by
  refine measurableSet_Ioo.union ?_
  rw [neg_image_dyadicGapInterval]
  exact measurableSet_Ioo

private lemma measurableSet_dyadicGapSet : MeasurableSet dyadicGapSet :=
  (MeasurableSet.iUnion measurableSet_dyadicGapPiece).compl

private lemma volume_dyadicGapPiece (n : ℕ) :
    volume (dyadicGapInterval n ∪ Neg.neg '' dyadicGapInterval n) =
      ENNReal.ofReal (dyadicDelta n) := by
  have himg := neg_image_dyadicGapInterval n
  have hdisj : Disjoint (dyadicGapInterval n) (Neg.neg '' dyadicGapInterval n) := by
    rw [himg, disjoint_left]
    intro x hx1 hx2
    have h1 : 0 < x := (dyadicSeq_pos (n + 1)).trans hx1.1
    have h2 : x < 0 := hx2.2.trans (neg_lt_zero.2 (dyadicSeq_pos (n + 1)))
    linarith
  rw [measure_union hdisj (by rw [himg]; exact measurableSet_Ioo), himg,
    dyadicGapInterval, Real.volume_Ioo, Real.volume_Ioo]
  have hlen : dyadicSeq (n + 1) + dyadicDelta n / 2 - dyadicSeq (n + 1) = dyadicDelta n / 2 := by
    ring
  have hlen2 : -dyadicSeq (n + 1) - -(dyadicSeq (n + 1) + dyadicDelta n / 2) =
      dyadicDelta n / 2 := by
    ring
  have hhalf : 0 ≤ dyadicDelta n / 2 := by
    have := dyadicDelta_pos n
    linarith
  rw [hlen, hlen2, ← ENNReal.ofReal_add hhalf hhalf]
  ring_nf

private lemma tsum_dyadicDelta (k : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (dyadicDelta (k + m))) = ENNReal.ofReal (dyadicSeq k ^ 2) := by
  have hsumm : Summable (fun m : ℕ ↦ dyadicDelta (k + m)) := by
    have hgeom : Summable (fun m : ℕ ↦ (3 * dyadicSeq (k + 1) ^ 2) * ((1 / 4 : ℝ) ^ m)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.congr fun m ↦ ?_
    rw [dyadicDelta_eq (k + m)]
    have hpow : dyadicSeq (k + m + 1) = dyadicSeq (k + 1) * ((1 / 2 : ℝ) ^ m) := by
      simp only [dyadicSeq]
      have hexp : -((k + m + 1 : ℕ) + 1 : ℤ) = -((k + 1 : ℕ) + 1 : ℤ) + -(m : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow, mul_pow]
    have hquarter : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hquarter]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (dyadicDelta_pos _).le) hsumm]
  congr 1
  have htele : HasSum (fun m : ℕ ↦ dyadicSeq (k + m) ^ 2 - dyadicSeq (k + m + 1) ^ 2)
      (dyadicSeq (k + 0) ^ 2 - 0) := by
    refine hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ (dyadicDelta_pos (k + m)).le) _ |>.2 ?_
    have hpart : ∀ N : ℕ,
        ∑ i ∈ Finset.range N, (dyadicSeq (k + i) ^ 2 - dyadicSeq (k + i + 1) ^ 2) =
          dyadicSeq k ^ 2 - dyadicSeq (k + N) ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : k + N + 1 = k + (N + 1) := by omega
        rw [this]
        ring
    simp only [dyadicDelta, hpart]
    have hlim : Tendsto (fun N : ℕ ↦ dyadicSeq (k + N) ^ 2) atTop (𝓝 0) := by
      have hseq : Tendsto (fun N : ℕ ↦ dyadicSeq (k + N)) atTop (𝓝 0) := by
        have heq : (fun N : ℕ ↦ dyadicSeq (k + N)) =
            fun N : ℕ ↦ dyadicSeq k * ((1 / 2 : ℝ) ^ N) := by
          ext N
          simp only [dyadicSeq]
          have hexp : -((k + N : ℕ) + 1 : ℤ) = -(k + 1 : ℤ) + -(N : ℤ) := by omega
          rw [hexp, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [heq]
        have hpow0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using tendsto_const_nhds.mul hpow0
      simpa using hseq.pow 2
    simpa using tendsto_const_nhds.sub hlim
  simpa [dyadicDelta] using htele.tsum_eq

private lemma dyadicGapCompl_measure_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    h ^ 2 / 4 ≤ volume.real (Ioo (-h) h ∩ dyadicGapCompl) ∧
      volume.real (Ioo (-h) h ∩ dyadicGapCompl) ≤ 4 * h ^ 2 := by
  have hex : ∃ k : ℕ, dyadicSeq (k + 1) < h ∧ h ≤ dyadicSeq k := by
    have hlim : Tendsto dyadicSeq atTop (𝓝 0) := by
      have heq : dyadicSeq = fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
        ext n
        simp only [dyadicSeq]
        have hexp : -(n + 1 : ℤ) = (-1 : ℤ) + -(n : ℤ) := by omega
        rw [hexp, zpow_add₀ (by norm_num), zpow_neg]
        simp only [one_div, inv_pow]
        norm_num
      rw [heq]
      have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.mul hpow0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim h hh0
    have hN_lt : dyadicSeq N < h := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (dyadicSeq_pos N)] at this
      exact this
    let P : ℕ → Prop := fun m ↦ dyadicSeq m < h
    have hP_ex : ∃ m, P m := ⟨N, hN_lt⟩
    classical
    let m₀ := Nat.find hP_ex
    have hm₀_lt : dyadicSeq m₀ < h := Nat.find_spec hP_ex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      simp only [not_lt, nonpos_iff_eq_zero] at h0
      have hd0 : dyadicSeq 0 = 1 / 2 := by simp [dyadicSeq]
      rw [h0, hd0] at hm₀_lt
      linarith
    refine ⟨m₀ - 1, ?_, ?_⟩
    · have : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
      rwa [this]
    · by_contra hgt
      push Not at hgt
      exact Nat.find_min hP_ex (Nat.sub_lt hm₀_pos zero_lt_one) hgt
  obtain ⟨k, hk_low, hk_high⟩ := hex
  let piece : ℕ → Set ℝ := fun n ↦ dyadicGapInterval n ∪ Neg.neg '' dyadicGapInterval n
  have hpiece_meas : ∀ n, MeasurableSet (piece n) := measurableSet_dyadicGapPiece
  have hpiece_disj : Pairwise fun i j ↦ Disjoint (piece i) (piece j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    rw [disjoint_left]
    intro x hxi hxj
    have hsub_i : piece i ⊆ Ioo (dyadicSeq (i + 1)) (dyadicSeq i) ∪
        Ioo (-dyadicSeq i) (-dyadicSeq (i + 1)) := by
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact Or.inl (dyadicGapInterval_subset_Ioo i hy)
      · have hz' := dyadicGapInterval_subset_Ioo i hz
        exact Or.inr ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
    have hsub_j : piece j ⊆ Ioo (dyadicSeq (j + 1)) (dyadicSeq j) ∪
        Ioo (-dyadicSeq j) (-dyadicSeq (j + 1)) := by
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact Or.inl (dyadicGapInterval_subset_Ioo j hy)
      · have hz' := dyadicGapInterval_subset_Ioo j hz
        exact Or.inr ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
    have hj_le_i1 : dyadicSeq j ≤ dyadicSeq (i + 1) := by
      simp only [dyadicSeq]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    cases hsub_i hxi with
    | inl hi1 =>
      cases hsub_j hxj with
      | inl hj1 => linarith [hi1.1, hi1.2, hj1.1, hj1.2]
      | inr hj2 =>
        linarith [hi1.1, hi1.2, hj2.1, hj2.2, dyadicSeq_pos (i + 1), dyadicSeq_pos (j + 1)]
    | inr hi2 =>
      cases hsub_j hxj with
      | inl hj1 =>
        linarith [hi2.1, hi2.2, hj1.1, hj1.2, dyadicSeq_pos (i + 1), dyadicSeq_pos (j + 1)]
      | inr hj2 => linarith [hi2.1, hi2.2, hj2.1, hj2.2]
  have hlow_sub : (⋃ m : ℕ, piece (k + 1 + m)) ⊆ Ioo (-h) h ∩ dyadicGapCompl := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    refine ⟨?_, mem_iUnion.2 ⟨k + 1 + m, hm⟩⟩
    have hsub : piece (k + 1 + m) ⊆
        Ioo (dyadicSeq (k + 1 + m + 1)) (dyadicSeq (k + 1 + m)) ∪
          Ioo (-dyadicSeq (k + 1 + m)) (-dyadicSeq (k + 1 + m + 1)) := by
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact Or.inl (dyadicGapInterval_subset_Ioo _ hy)
      · have hz' := dyadicGapInterval_subset_Ioo _ hz
        exact Or.inr ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
    have hd_le : dyadicSeq (k + 1 + m) ≤ dyadicSeq (k + 1) := by
      simp only [dyadicSeq]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hd_pos : 0 < dyadicSeq (k + 1 + m + 1) := dyadicSeq_pos _
    cases hsub hm with
    | inl h1 => exact ⟨by linarith [h1.1], lt_trans h1.2 (hd_le.trans_lt hk_low)⟩
    | inr h2 => exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hhigh_sub : Ioo (-h) h ∩ dyadicGapCompl ⊆ ⋃ m : ℕ, piece (k + m) := by
    rintro x ⟨hxI, hxC⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hxC
    by_cases hnk : k ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
      exact mem_iUnion.2 ⟨m, hn⟩
    · exfalso
      push Not at hnk
      have hk_le_n1 : dyadicSeq k ≤ dyadicSeq (n + 1) := by
        simp only [dyadicSeq]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hsub : piece n ⊆ Ioo (dyadicSeq (n + 1)) (dyadicSeq n) ∪
          Ioo (-dyadicSeq n) (-dyadicSeq (n + 1)) := by
        rintro y (hy | ⟨z, hz, rfl⟩)
        · exact Or.inl (dyadicGapInterval_subset_Ioo n hy)
        · have hz' := dyadicGapInterval_subset_Ioo n hz
          exact Or.inr ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
      cases hsub hn with
      | inl h1 => linarith [hxI.1, hxI.2, h1.1]
      | inr h2 => linarith [hxI.1, hxI.2, h2.2]
  have hlow_vol : volume (⋃ m : ℕ, piece (k + 1 + m)) = ENNReal.ofReal (dyadicSeq (k + 1) ^ 2) := by
    rw [measure_iUnion (fun i j hij ↦ hpiece_disj (by omega)) (fun m ↦ hpiece_meas _)]
    have hvol_eq : (fun m : ℕ ↦ volume (piece (k + 1 + m))) =
        fun m : ℕ ↦ ENNReal.ofReal (dyadicDelta (k + 1 + m)) :=
      funext fun m ↦ volume_dyadicGapPiece _
    rw [hvol_eq]
    exact tsum_dyadicDelta (k + 1)
  have hhigh_vol : volume (⋃ m : ℕ, piece (k + m)) = ENNReal.ofReal (dyadicSeq k ^ 2) := by
    rw [measure_iUnion (fun i j hij ↦ hpiece_disj (by omega)) (fun m ↦ hpiece_meas _)]
    have hvol_eq : (fun m : ℕ ↦ volume (piece (k + m))) =
        fun m : ℕ ↦ ENNReal.ofReal (dyadicDelta (k + m)) :=
      funext fun m ↦ volume_dyadicGapPiece _
    rw [hvol_eq]
    exact tsum_dyadicDelta k
  have hvol_low : dyadicSeq (k + 1) ^ 2 ≤ volume.real (Ioo (-h) h ∩ dyadicGapCompl) := by
    have hle : volume (⋃ m : ℕ, piece (k + 1 + m)) ≤ volume (Ioo (-h) h ∩ dyadicGapCompl) :=
      measure_mono hlow_sub
    rw [hlow_vol] at hle
    have hsub_left : Ioo (-h) h ∩ dyadicGapCompl ⊆ Ioo (-h) h := inter_subset_left
    have := ENNReal.toReal_mono (by
      have hfin : volume (Ioo (-h) h ∩ dyadicGapCompl) < ∞ :=
        (measure_mono hsub_left : volume _ ≤ volume _).trans_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      exact hfin.ne) hle
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at this
    exact this
  have hvol_high : volume.real (Ioo (-h) h ∩ dyadicGapCompl) ≤ dyadicSeq k ^ 2 := by
    have hle : volume (Ioo (-h) h ∩ dyadicGapCompl) ≤ volume (⋃ m : ℕ, piece (k + m)) :=
      measure_mono hhigh_sub
    rw [hhigh_vol] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at this
    exact this
  refine ⟨?_, ?_⟩
  · have hsq : h ^ 2 / 4 ≤ dyadicSeq (k + 1) ^ 2 := by
      have : h ≤ 2 * dyadicSeq (k + 1) := hk_high.trans_eq (dyadicSeq_eq_two_mul_succ k)
      nlinarith [dyadicSeq_pos (k + 1)]
    exact hsq.trans hvol_low
  · have hsq : dyadicSeq k ^ 2 ≤ 4 * h ^ 2 := by
      have : dyadicSeq k ≤ 2 * h := by
        rw [dyadicSeq_eq_two_mul_succ k]
        linarith
      nlinarith [dyadicSeq_pos k]
    exact hvol_high.trans hsq

/-- **Example 1 (Part 1)**: `0` is a Lebesgue density point of `dyadicGapSet`. -/
theorem zero_mem_lebesgueDensityPoints_dyadicGapSet :
    (0 : ℝ) ∈ TauCeti.essentialInterior volume dyadicGapSet := by
  rw [← modulusDensityPoints_idModulus_eq_essentialInterior
    measurableSet_dyadicGapSet.nullMeasurableSet, mem_modulusDensityPoints]
  have h2h : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ (2 : ℝ) * h) (𝓝 (0 : ℝ)) (𝓝 ((2 : ℝ) * 0)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_id
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2h
    (Eventually.of_forall fun α ↦ ?_) ?_
  · by_cases hα : 0 ≤ α
    · exact div_nonneg measureReal_nonneg (idModulus.nonneg (by linarith))
    · have hemp : Ioo (-α) α = ∅ := Ioo_eq_empty (by linarith)
      simp only [zero_sub, zero_add, hemp, empty_inter, measureReal_empty,
        ModulusFunction.apply_zero, zero_div, le_rfl]
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h ⟨hh0, hh1⟩
  have hcomp : Ioo (0 - h) (0 + h) ∩ dyadicGapSetᶜ = Ioo (-h) h ∩ dyadicGapCompl := by
    simp [dyadicGapSet]
  simp only [idModulus_apply, hcomp]
  have hbound := (dyadicGapCompl_measure_bounds hh0 hh1.le).2
  have hpos2h : 0 < 2 * h := by linarith
  rw [div_le_iff₀ hpos2h]
  nlinarith

/-- **Example 1 (Part 2)**: `0` is not a `logModulus`-density point of `dyadicGapSet`,
establishing that the converse of Theorem 2 fails in general. -/
theorem zero_notMem_modulusDensityPoints_dyadicGapSet :
    (0 : ℝ) ∉ modulusDensityPoints logModulus dyadicGapSet := by
  rw [mem_modulusDensityPoints]
  intro hlim
  have hconst_lim : ∀ c : ℝ, 0 < c →
      Tendsto (fun h : ℝ ↦ logModulus (c * h ^ 2) / logModulus (2 * h)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    intro c hc
    have hδ : 0 < min (Real.exp (-1) / 2) (Real.sqrt (Real.exp (-1) / c)) :=
      lt_min (half_pos (Real.exp_pos _)) (Real.sqrt_pos.2 (div_pos (Real.exp_pos _) hc))
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        logModulus (c * h ^ 2) / logModulus (2 * h) =
          (1 - Real.log 2 - Real.log h) / (1 - Real.log c - 2 * Real.log h) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
      have hh_e1 : 2 * h ≤ Real.exp (-1) := by
        have := hhδ.le.trans (min_le_left _ _)
        linarith
      have hh_e2 : c * h ^ 2 ≤ Real.exp (-1) := by
        have hsq : h ^ 2 ≤ Real.exp (-1) / c := by
          have := hhδ.le.trans (min_le_right _ _)
          have := (Real.le_sqrt (by positivity) (by positivity)).1 this
          nlinarith
        exact (mul_le_mul_of_nonneg_left hsq hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
      rw [logModulus_apply_of_pos_le (by positivity) hh_e2,
        logModulus_apply_of_pos_le (by positivity) hh_e1,
        log_exp_div_eq (by positivity), log_exp_div_eq (by positivity),
        Real.log_mul hc.ne' (pow_ne_zero 2 hh0.ne'), Real.log_pow,
        Real.log_mul (by norm_num) hh0.ne']
      have hden1 : 0 < 1 - Real.log c - 2 * Real.log h := by
        have := two_le_log_exp_div (by positivity : 0 < c * h ^ 2) hh_e2
        rw [log_exp_div_eq (by positivity), Real.log_mul hc.ne' (pow_ne_zero 2 hh0.ne'),
          Real.log_pow] at this
        push_cast at this
        linarith
      have hden2 : 0 < 1 - Real.log 2 - Real.log h := by
        have := two_le_log_exp_div (by positivity : 0 < 2 * h) hh_e1
        rw [log_exp_div_eq (by positivity), Real.log_mul (by norm_num) hh0.ne'] at this
        linarith
      push_cast
      have hnum_eq : 1 - (Real.log 2 + Real.log h) = 1 - Real.log 2 - Real.log h := by ring
      have hden_eq : 1 - (Real.log c + 2 * Real.log h) = 1 - Real.log c - 2 * Real.log h := by ring
      rw [hnum_eq, hden_eq]
      field_simp [hden1.ne', hden2.ne']
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hlog_neg_inf : Tendsto (fun h : ℝ ↦ Real.log h) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero
    have hinv_zero : Tendsto (fun h : ℝ ↦ (Real.log h)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp hlog_neg_inf
    have hnum_lim : Tendsto (fun h : ℝ ↦ (1 - Real.log 2) * (Real.log h)⁻¹ - 1)
        (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds.mul hinv_zero).sub tendsto_const_nhds
    have hden_lim : Tendsto (fun h : ℝ ↦ (1 - Real.log c) * (Real.log h)⁻¹ - 2)
        (𝓝[>] 0) (𝓝 (-2)) := by
      simpa using (tendsto_const_nhds.mul hinv_zero).sub tendsto_const_nhds
    have hquot : Tendsto (fun h : ℝ ↦
        ((1 - Real.log 2) * (Real.log h)⁻¹ - 1) / ((1 - Real.log c) * (Real.log h)⁻¹ - 2))
        (𝓝[>] 0) (𝓝 ((-1 : ℝ) / (-2 : ℝ))) :=
      hnum_lim.div hden_lim (by norm_num)
    have hhalf : (-1 : ℝ) / (-2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h ⟨hh0, hh1⟩
    have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh0 (by linarith)).ne
    field_simp [hlog_ne]
  have hsqz : Tendsto (fun h : ℝ ↦
      logModulus (volume.real (Ioo (0 - h) (0 + h) ∩ dyadicGapSetᶜ)) / logModulus (2 * h))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst_lim (1 / 4) (by norm_num))
      (hconst_lim 4 (by norm_num)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h ⟨hh0, hh1⟩
      have hcomp : Ioo (0 - h) (0 + h) ∩ dyadicGapSetᶜ = Ioo (-h) h ∩ dyadicGapCompl := by
        simp [dyadicGapSet]
      rw [hcomp]
      have hlow : 1 / 4 * h ^ 2 ≤ volume.real (Ioo (-h) h ∩ dyadicGapCompl) := by
        linarith [(dyadicGapCompl_measure_bounds hh0 hh1.le).1]
      exact div_le_div_of_nonneg_right
        (logModulus.mono (by positivity) hlow) (logModulus.nonneg (by linarith))
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h ⟨hh0, hh1⟩
      have hcomp : Ioo (0 - h) (0 + h) ∩ dyadicGapSetᶜ = Ioo (-h) h ∩ dyadicGapCompl := by
        simp [dyadicGapSet]
      rw [hcomp]
      exact div_le_div_of_nonneg_right
        (logModulus.mono measureReal_nonneg (dyadicGapCompl_measure_bounds hh0 hh1.le).2)
        (logModulus.nonneg (by linarith))
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hlim hsqz
  norm_num at heq

end Example17

/-! ### Proposition 2: Sequential characterization of modulus density points -/

private lemma tendsto_nhdsWithin_zero_of_seq {g : ℝ → ℝ}
    (hg_nonneg : ∀ α : ℝ, 0 ≤ g α)
    (hseq : Tendsto (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) atTop (𝓝 0))
    (hbound : ∀ (n : ℕ) (α : ℝ), 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ α →
      α ≤ 1 / ((n : ℝ) + 1) → g α ≤ 2 * g (1 / ((n : ℝ) + 1))) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hseq (ε / 2) (half_pos hε)
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun α hα0 hdist ↦ ?_⟩
  have hα_pos : 0 < α := mem_Ioi.1 hα0
  have hα_lt : α < 1 / ((N : ℝ) + 1) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist
    exact hdist
  classical
  let P : ℕ → Prop := fun m ↦ 1 / α < (m : ℝ)
  have hP_ex : ∃ m, P m := exists_nat_gt (1 / α)
  let m := Nat.find hP_ex
  have hm : 1 / α < (m : ℝ) := Nat.find_spec hP_ex
  have hN1_lt_inv : (N : ℝ) + 1 < 1 / α := by
    rw [lt_div_iff₀ hα_pos, mul_comm]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).1 hα_lt
  have hN2_le_m : N + 2 ≤ m := by
    have hlt_real : (N : ℝ) + 1 < (m : ℝ) := hN1_lt_inv.trans hm
    have hlt_nat : N + 1 < m := by exact_mod_cast hlt_real
    omega
  have hm_min : ((m - 1 : ℕ) : ℝ) ≤ 1 / α := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hP_ex (Nat.sub_lt (by omega) zero_lt_one) hgt
  let n : ℕ := m - 2
  have hn_succ : ((n + 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    dsimp [n]
    have h1 : m - 2 + 1 + 1 = m := by omega
    exact_mod_cast h1
  have hn1_eq_m1 : (n : ℝ) + 1 = (m : ℝ) - 1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    ring
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_le_n : α ≤ 1 / ((n : ℝ) + 1) := by
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hm1_cast] at hm_min
    rw [hn1_eq_m1, le_div_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 1), mul_comm]
    exact (le_div_iff₀ hα_pos).1 hm_min
  have hk_le_α : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ α := by
    rw [hn_succ, div_le_iff₀ hm_real_pos, mul_comm]
    exact ((div_lt_iff₀ hα_pos).1 hm).le
  have hN_le_n : N ≤ n := by omega
  have hN_bound := hN n hN_le_n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg _)] at hN_bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg _)]
  calc
    g α ≤ 2 * g (1 / ((n : ℝ) + 1)) := hbound n α hk_le_α hα_le_n
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hN_bound (by norm_num)
    _ = ε := by ring

private lemma modulusDensity_ratio_bound (γ : ModulusFunction) (A : Set ℝ) (x : ℝ)
    (n : ℕ) {α : ℝ} (hk_le_α : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ α)
    (hα_le_n : α ≤ 1 / ((n : ℝ) + 1)) :
    γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α) ≤
      2 * (γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
        γ (2 / ((n : ℝ) + 1))) := by
  let k : ℕ := n + 1
  have hk_succ : (k : ℝ) + 1 = (n : ℝ) + 2 := by dsimp [k]; push_cast; ring
  have hk_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  have hα_pos : 0 < α := hk_pos.trans_le hk_le_α
  have hsub : Ioo (x - α) (x + α) ∩ Aᶜ ⊆
      Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ :=
    inter_subset_inter_left Aᶜ (Ioo_subset_Ioo (by linarith) (by linarith))
  have hnum : γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) ≤
      γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) :=
    γ.mono measureReal_nonneg
      (ENNReal.toReal_mono (volume_Ioo_inter_ne_top x (1 / ((n : ℝ) + 1)) Aᶜ) (measure_mono hsub))
  have h2k_le : 2 / ((k : ℝ) + 1) ≤ 2 * α := by
    have : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    linarith
  have hden_ge : γ (2 / ((k : ℝ) + 1)) ≤ γ (2 * α) :=
    γ.mono (by positivity) h2k_le
  have hden_double : γ (2 / ((n : ℝ) + 1)) ≤ 2 * γ (2 / ((k : ℝ) + 1)) := by
    have hsplit : 2 / ((n : ℝ) + 1) =
        2 / ((k : ℝ) + 1) + 2 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) := by
      rw [hk_succ]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn1, hn2]; ring
    have hpart2 : 2 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) ≤ 2 / ((k : ℝ) + 1) := by
      gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      γ (2 / ((n : ℝ) + 1))
        = γ (2 / ((k : ℝ) + 1) + 2 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) := by rw [hsplit]
      _ ≤ γ (2 / ((k : ℝ) + 1)) + γ (2 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) :=
          γ.subadditive (by positivity) (by positivity)
      _ ≤ γ (2 / ((k : ℝ) + 1)) + γ (2 / ((k : ℝ) + 1)) :=
          add_le_add_right (γ.mono (by positivity) hpart2) _
      _ = 2 * γ (2 / ((k : ℝ) + 1)) := by ring
  have hg_n : 0 < γ (2 / ((n : ℝ) + 1)) := γ.pos_of_pos (by positivity)
  have hg_k : 0 < γ (2 / ((k : ℝ) + 1)) := γ.pos_of_pos (by positivity)
  have hg_α : 0 < γ (2 * α) := γ.pos_of_pos (by linarith)
  calc
    γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α)
      ≤ γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
          γ (2 * α) := div_le_div_of_nonneg_right hnum hg_α.le
    _ ≤ γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
          γ (2 / ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (γ.nonneg measureReal_nonneg) hg_k hden_ge
    _ ≤ 2 * (γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
          γ (2 / ((n : ℝ) + 1))) := by
        rw [mul_div_assoc', div_le_div_iff₀ hg_k hg_n]
        nlinarith [γ.nonneg (measureReal_nonneg (μ := volume)
          (s := Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ))]

/-- **Proposition 2**: `x` is a `γ`-density point of `A` if and only if the density ratio
along the sequence `α_n = 1 / (n + 1)` tends to `0` as `n → ∞`. -/
theorem mem_modulusDensityPoints_iff_tendsto_nat (γ : ModulusFunction) (A : Set ℝ) (x : ℝ) :
    x ∈ modulusDensityPoints γ A ↔
      Tendsto (fun n : ℕ ↦
        γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
          γ (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  rw [mem_modulusDensityPoints]
  constructor
  · intro h
    refine (h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ mem_Ioi.2 (by positivity)⟩)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    ring_nf
  · intro hseq
    refine tendsto_nhdsWithin_zero_of_seq (fun α ↦ ?_) ?_ fun n α hk hα ↦ ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by linarith))
      · have hemp : Ioo (x - α) (x + α) = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · refine hseq.congr fun n ↦ ?_
      ring_nf
    · have h2n : 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
      rw [h2n]
      exact modulusDensity_ratio_bound γ A x n hk hα

/-! ### Proposition 3: $F_{\sigma\delta}$ complexity and measurability -/

/-- A subset `S ⊆ ℝ` is an **$F_{\sigma\delta}$ set** if it can be written as a countable
intersection of countable unions of closed sets: `S = ⋂ m, ⋃ N, ⋂ n ≥ N, F m n`. -/
@[expose] def IsFSigmaDelta (S : Set ℝ) : Prop :=
  ∃ F : ℕ → ℕ → Set ℝ, (∀ m n : ℕ, IsClosed (F m n)) ∧
    S = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, F m n

/-- Every $F_{\sigma\delta}$ subset of `ℝ` is Borel measurable (`MeasurableSet`). -/
theorem IsFSigmaDelta.measurableSet {S : Set ℝ} (hS : IsFSigmaDelta S) : MeasurableSet S := by
  obtain ⟨F, hF_closed, rfl⟩ := hS
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦ ?_
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ (hF_closed m n).measurableSet

private lemma lipschitzWith_volume_real_Ioo_inter (r : ℝ) (S : Set ℝ) :
    LipschitzWith 2 (fun x : ℝ ↦ volume.real (Ioo (x - r) (x + r) ∩ S)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
  rcases le_or_gt r 0 with hr | hr
  · have hemp : ∀ z : ℝ, Ioo (z - r) (z + r) = ∅ := fun z ↦ Ioo_eq_empty (by linarith)
    simp only [hemp, empty_inter, measureReal_empty, sub_self, abs_zero, NNReal.coe_ofNat]
    linarith
  · have hdiff_le : ∀ a b : ℝ, max a b - min a b ≤ y - x →
        volume.real (Ioo (a - r) (a + r) ∩ S) - volume.real (Ioo (b - r) (b + r) ∩ S) ≤
          2 * (y - x) := by
      intro a b hab_yx
      have hsub : (Ioo (a - r) (a + r) ∩ S) \ (Ioo (b - r) (b + r) ∩ S) ⊆
          Icc (min a b - r) (max a b - r) ∪ Icc (min a b + r) (max a b + r) := by
        rintro z ⟨⟨hza, hzS⟩, hzb⟩
        have hnot : ¬(b - r < z ∧ z < b + r) := fun h ↦ hzb ⟨h, hzS⟩
        rcases le_or_gt z (b - r) with hle1 | hgt1
        · exact Or.inl ⟨by linarith [min_le_left a b, hza.1],
            hle1.trans (by linarith [le_max_right a b])⟩
        · have hge2 : b + r ≤ z := not_lt.1 fun hlt2 ↦ hnot ⟨hgt1, hlt2⟩
          have hmin : min a b + r ≤ b + r := by linarith [min_le_right a b]
          exact Or.inr ⟨hmin.trans hge2, by linarith [le_max_left a b, hza.2]⟩
      have hmeas_union : volume (Icc (min a b - r) (max a b - r) ∪
          Icc (min a b + r) (max a b + r)) ≤ ENNReal.ofReal (2 * (max a b - min a b)) := by
        refine (measure_union_le _ _).trans ?_
        rw [Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_add (by linarith [min_le_max (a := a) (b := b)])
            (by linarith [min_le_max (a := a) (b := b)])]
        apply ENNReal.ofReal_le_ofReal
        linarith
      have hvol_diff : volume (Ioo (a - r) (a + r) ∩ S) ≤
          volume (Ioo (b - r) (b + r) ∩ S) + ENNReal.ofReal (2 * (max a b - min a b)) := by
        calc
          volume (Ioo (a - r) (a + r) ∩ S)
            ≤ volume ((Ioo (b - r) (b + r) ∩ S) ∪
                ((Ioo (a - r) (a + r) ∩ S) \ (Ioo (b - r) (b + r) ∩ S))) := by
              refine measure_mono fun z hz ↦ ?_
              by_cases hzb : z ∈ Ioo (b - r) (b + r) ∩ S
              · exact Or.inl hzb
              · exact Or.inr ⟨hz, hzb⟩
          _ ≤ volume (Ioo (b - r) (b + r) ∩ S) +
                volume ((Ioo (a - r) (a + r) ∩ S) \ (Ioo (b - r) (b + r) ∩ S)) :=
              measure_union_le _ _
          _ ≤ volume (Ioo (b - r) (b + r) ∩ S) + ENNReal.ofReal (2 * (max a b - min a b)) :=
              add_le_add_right ((measure_mono hsub).trans hmeas_union) _
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨volume_Ioo_inter_ne_top b r S, ENNReal.ofReal_ne_top⟩) hvol_diff
      rw [ENNReal.toReal_add (volume_Ioo_inter_ne_top b r S) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith [min_le_max (a := a) (b := b)])] at hreal
      simp only [measureReal_def]
      linarith
    rw [abs_le]
    push_cast
    refine ⟨?_, ?_⟩
    · have h1 := hdiff_le y x (by rw [max_eq_left hxy, min_eq_right hxy])
      linarith
    · exact hdiff_le x y (by rw [max_eq_right hxy, min_eq_left hxy])

private lemma lipschitzWith_volume_real_Ioo_right (r : ℝ) (S : Set ℝ) :
    LipschitzWith 2 (fun x : ℝ ↦ volume.real (Ioo x (x + r) ∩ S)) := by
  have heq : (fun x : ℝ ↦ volume.real (Ioo x (x + r) ∩ S)) =
      fun x : ℝ ↦ volume.real (Ioo ((x + r / 2) - r / 2) ((x + r / 2) + r / 2) ∩ S) := by
    ext x; congr 2; ring_nf
  rw [heq]
  have hshift : LipschitzWith 1 (fun x : ℝ ↦ x + r / 2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
  have hcomp := (lipschitzWith_volume_real_Ioo_inter (r / 2) S).comp hshift
  simpa [Function.comp_def] using hcomp

private lemma lipschitzWith_volume_real_Ioo_left (r : ℝ) (S : Set ℝ) :
    LipschitzWith 2 (fun x : ℝ ↦ volume.real (Ioo (x - r) x ∩ S)) := by
  have heq : (fun x : ℝ ↦ volume.real (Ioo (x - r) x ∩ S)) =
      fun x : ℝ ↦ volume.real (Ioo ((x - r / 2) - r / 2) ((x - r / 2) + r / 2) ∩ S) := by
    ext x; congr 2; ring_nf
  rw [heq]
  have hshift : LipschitzWith 1 (fun x : ℝ ↦ x - r / 2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
  have hcomp := (lipschitzWith_volume_real_Ioo_inter (r / 2) S).comp hshift
  simpa [Function.comp_def] using hcomp

private lemma isFSigmaDelta_of_tendsto_nat {S : Set ℝ} {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ n : ℕ, Continuous (g n))
    (hg_nonneg : ∀ (n : ℕ) (x : ℝ), 0 ≤ g n x)
    (hchar : ∀ x : ℝ, x ∈ S ↔ Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 0)) :
    IsFSigmaDelta S := by
  let F : ℕ → ℕ → Set ℝ := fun m n ↦ {x : ℝ | g n x ≤ 1 / ((m : ℝ) + 1)}
  refine ⟨F, fun m n ↦ isClosed_le (hg_cont n) continuous_const, ?_⟩
  ext x
  rw [hchar x]
  simp only [mem_iInter, mem_iUnion, F, mem_ofPred_eq]
  constructor
  · intro ht m
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg n x)] at this
    exact this.le
  · intro hall
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN⟩ := hall m
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg n x)]
    calc
      g n x ≤ 1 / ((m : ℝ) + 1) := hN n hn
      _ < 1 / (1 / ε) := one_div_lt_one_div_of_lt (one_div_pos.2 hε) (by linarith)
      _ = ε := one_div_one_div ε

/-- **Proposition 3 (Part 1)**: For any `A : Set ℝ` and `γ : ModulusFunction`,
$\mathcal{D}_\gamma(A)$ is an $F_{\sigma\delta}$ subset of `ℝ`. -/
theorem isFSigmaDelta_modulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) :
    IsFSigmaDelta (modulusDensityPoints γ A) := by
  refine isFSigmaDelta_of_tendsto_nat
    (g := fun n x ↦
      γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
        γ (2 / ((n : ℝ) + 1)))
    (fun n ↦ (γ.continuousOn_Ici.comp_continuous
      (lipschitzWith_volume_real_Ioo_inter _ Aᶜ).continuous
      fun _ ↦ measureReal_nonneg).div_const _)
    (fun n _ ↦ div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by positivity)))
    (fun x ↦ mem_modulusDensityPoints_iff_tendsto_nat γ A x)

/-- **Proposition 3 (Part 2)**: For any `A : Set ℝ` and `γ : ModulusFunction`,
$\mathcal{D}_\gamma^+(A)$ is an $F_{\sigma\delta}$ subset of `ℝ`. -/
theorem isFSigmaDelta_rightModulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) :
    IsFSigmaDelta (rightModulusDensityPoints γ A) := by
  refine isFSigmaDelta_of_tendsto_nat
    (g := fun n x ↦
      γ (volume.real (Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) / γ (1 / ((n : ℝ) + 1)))
    (fun n ↦ (γ.continuousOn_Ici.comp_continuous
      (lipschitzWith_volume_real_Ioo_right _ Aᶜ).continuous
      fun _ ↦ measureReal_nonneg).div_const _)
    (fun n _ ↦ div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by positivity)))
    fun x ↦ ?_
  rw [mem_rightModulusDensityPoints]
  constructor
  · intro h
    refine (h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ mem_Ioi.2 (by positivity)⟩)).congr fun n ↦ rfl
  · intro hseq
    refine tendsto_nhdsWithin_zero_of_seq (fun α ↦ ?_) hseq fun n α hk_le_α hα_le_n ↦ ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg hα)
      · have hemp : Ioo x (x + α) = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · let k : ℕ := n + 1
      have hk_succ : (k : ℝ) + 1 = (n : ℝ) + 2 := by dsimp [k]; push_cast; ring
      have hα_pos : 0 < α :=
        (by positivity : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1)).trans_le hk_le_α
      have hsub : Ioo x (x + α) ∩ Aᶜ ⊆ Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ :=
        inter_subset_inter_left Aᶜ (Ioo_subset_Ioo_right (by linarith))
      have hnum : γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) ≤
          γ (volume.real (Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) := by
        refine γ.mono measureReal_nonneg (ENNReal.toReal_mono ?_ (measure_mono hsub))
        exact ((measure_mono inter_subset_left).trans_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
      have hden_ge : γ (1 / ((k : ℝ) + 1)) ≤ γ α := γ.mono (by positivity) hk_le_α
      have hden_double : γ (1 / ((n : ℝ) + 1)) ≤ 2 * γ (1 / ((k : ℝ) + 1)) := by
        have hsplit : 1 / ((n : ℝ) + 1) =
            1 / ((k : ℝ) + 1) + 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) := by
          rw [hk_succ]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hn1, hn2]; ring
        have hpart2 : 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc
          γ (1 / ((n : ℝ) + 1))
            = γ (1 / ((k : ℝ) + 1) + 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) := by rw [hsplit]
          _ ≤ γ (1 / ((k : ℝ) + 1)) + γ (1 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) :=
              γ.subadditive (by positivity) (by positivity)
          _ ≤ γ (1 / ((k : ℝ) + 1)) + γ (1 / ((k : ℝ) + 1)) :=
              add_le_add_right (γ.mono (by positivity) hpart2) _
          _ = 2 * γ (1 / ((k : ℝ) + 1)) := by ring
      have hg_n : 0 < γ (1 / ((n : ℝ) + 1)) := γ.pos_of_pos (by positivity)
      have hg_k : 0 < γ (1 / ((k : ℝ) + 1)) := γ.pos_of_pos (by positivity)
      have hg_α : 0 < γ α := γ.pos_of_pos hα_pos
      calc
        γ (volume.real (Ioo x (x + α) ∩ Aᶜ)) / γ α
          ≤ γ (volume.real (Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) / γ α :=
            div_le_div_of_nonneg_right hnum hg_α.le
        _ ≤ γ (volume.real (Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) / γ (1 / ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (γ.nonneg measureReal_nonneg) hg_k hden_ge
        _ ≤ 2 * (γ (volume.real (Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ)) /
              γ (1 / ((n : ℝ) + 1))) := by
            rw [mul_div_assoc', div_le_div_iff₀ hg_k hg_n]
            nlinarith [γ.nonneg (measureReal_nonneg (μ := volume)
              (s := Ioo x (x + 1 / ((n : ℝ) + 1)) ∩ Aᶜ))]

/-- **Proposition 3 (Part 3)**: For any `A : Set ℝ` and `γ : ModulusFunction`,
$\mathcal{D}_\gamma^-(A)$ is an $F_{\sigma\delta}$ subset of `ℝ`. -/
theorem isFSigmaDelta_leftModulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) :
    IsFSigmaDelta (leftModulusDensityPoints γ A) := by
  refine isFSigmaDelta_of_tendsto_nat
    (g := fun n x ↦
      γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ)) / γ (1 / ((n : ℝ) + 1)))
    (fun n ↦ (γ.continuousOn_Ici.comp_continuous
      (lipschitzWith_volume_real_Ioo_left _ Aᶜ).continuous
      fun _ ↦ measureReal_nonneg).div_const _)
    (fun n _ ↦ div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by positivity)))
    fun x ↦ ?_
  rw [mem_leftModulusDensityPoints]
  constructor
  · intro h
    refine (h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ mem_Ioi.2 (by positivity)⟩)).congr fun n ↦ rfl
  · intro hseq
    refine tendsto_nhdsWithin_zero_of_seq (fun α ↦ ?_) hseq fun n α hk_le_α hα_le_n ↦ ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg hα)
      · have hemp : Ioo (x - α) x = ∅ := Ioo_eq_empty (by linarith)
        simp [hemp]
    · let k : ℕ := n + 1
      have hk_succ : (k : ℝ) + 1 = (n : ℝ) + 2 := by dsimp [k]; push_cast; ring
      have hα_pos : 0 < α :=
        (by positivity : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1)).trans_le hk_le_α
      have hsub : Ioo (x - α) x ∩ Aᶜ ⊆ Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ :=
        inter_subset_inter_left Aᶜ (Ioo_subset_Ioo_left (by linarith))
      have hnum : γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) ≤
          γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ)) := by
        refine γ.mono measureReal_nonneg (ENNReal.toReal_mono ?_ (measure_mono hsub))
        exact ((measure_mono inter_subset_left).trans_lt
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
      have hden_ge : γ (1 / ((k : ℝ) + 1)) ≤ γ α := γ.mono (by positivity) hk_le_α
      have hden_double : γ (1 / ((n : ℝ) + 1)) ≤ 2 * γ (1 / ((k : ℝ) + 1)) := by
        have hsplit : 1 / ((n : ℝ) + 1) =
            1 / ((k : ℝ) + 1) + 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) := by
          rw [hk_succ]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hn1, hn2]; ring
        have hpart2 : 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc
          γ (1 / ((n : ℝ) + 1))
            = γ (1 / ((k : ℝ) + 1) + 1 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) := by rw [hsplit]
          _ ≤ γ (1 / ((k : ℝ) + 1)) + γ (1 / (((n : ℝ) + 1) * ((k : ℝ) + 1))) :=
              γ.subadditive (by positivity) (by positivity)
          _ ≤ γ (1 / ((k : ℝ) + 1)) + γ (1 / ((k : ℝ) + 1)) :=
              add_le_add_right (γ.mono (by positivity) hpart2) _
          _ = 2 * γ (1 / ((k : ℝ) + 1)) := by ring
      have hg_n : 0 < γ (1 / ((n : ℝ) + 1)) := γ.pos_of_pos (by positivity)
      have hg_k : 0 < γ (1 / ((k : ℝ) + 1)) := γ.pos_of_pos (by positivity)
      have hg_α : 0 < γ α := γ.pos_of_pos hα_pos
      calc
        γ (volume.real (Ioo (x - α) x ∩ Aᶜ)) / γ α
          ≤ γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ)) / γ α :=
            div_le_div_of_nonneg_right hnum hg_α.le
        _ ≤ γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ)) / γ (1 / ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (γ.nonneg measureReal_nonneg) hg_k hden_ge
        _ ≤ 2 * (γ (volume.real (Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ)) /
              γ (1 / ((n : ℝ) + 1))) := by
            rw [mul_div_assoc', div_le_div_iff₀ hg_k hg_n]
            nlinarith [γ.nonneg (measureReal_nonneg (μ := volume)
              (s := Ioo (x - 1 / ((n : ℝ) + 1)) x ∩ Aᶜ))]

/-- $\mathcal{D}_\gamma(A)$ is Borel measurable (and hence Lebesgue measurable) for every
`A : Set ℝ`. -/
theorem measurableSet_modulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) :
    MeasurableSet (modulusDensityPoints γ A) :=
  (isFSigmaDelta_modulusDensityPoints γ A).measurableSet

/-- $\mathcal{D}_\gamma^+(A)$ is Borel measurable for every `A : Set ℝ`. -/
theorem measurableSet_rightModulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) :
    MeasurableSet (rightModulusDensityPoints γ A) :=
  (isFSigmaDelta_rightModulusDensityPoints γ A).measurableSet

/-- $\mathcal{D}_\gamma^-(A)$ is Borel measurable for every `A : Set ℝ`. -/
theorem measurableSet_leftModulusDensityPoints (γ : ModulusFunction) (A : Set ℝ) :
    MeasurableSet (leftModulusDensityPoints γ A) :=
  (isFSigmaDelta_leftModulusDensityPoints γ A).measurableSet

/-! ### Proposition 4: Translation equivariance -/

/-- **Proposition 4**: For any `A : Set ℝ`, `γ : ModulusFunction`, and `z : ℝ`,
$\mathcal{D}_\gamma(A + z) = \mathcal{D}_\gamma(A) + z$. -/
theorem modulusDensityPoints_add_const (γ : ModulusFunction) (A : Set ℝ) (z : ℝ) :
    modulusDensityPoints γ ((· + z) '' A) = (· + z) '' modulusDensityPoints γ A := by
  ext x
  simp only [mem_modulusDensityPoints, mem_image]
  have hshift : ∀ α : ℝ,
      volume.real (Ioo (x - α) (x + α) ∩ ((· + z) '' A)ᶜ) =
        volume.real (Ioo ((x - z) - α) ((x - z) + α) ∩ Aᶜ) := by
    intro α
    have hpre : (· + z) ⁻¹' (Ioo (x - α) (x + α) ∩ ((· + z) '' A)ᶜ) =
        Ioo ((x - z) - α) ((x - z) + α) ∩ Aᶜ := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_image, add_left_inj,
        exists_eq_right]
      constructor
      · rintro ⟨⟨hy1, hy2⟩, hyA⟩
        exact ⟨⟨by linarith, by linarith⟩, hyA⟩
      · rintro ⟨⟨hy1, hy2⟩, hyA⟩
        exact ⟨⟨by linarith, by linarith⟩, hyA⟩
    rw [← hpre]
    simp only [measureReal_def, MeasureTheory.measure_preimage_add_right]
  simp_rw [hshift]
  constructor
  · intro hx
    exact ⟨x - z, hx, sub_add_cancel x z⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_right] using hy

/-! ### Theorem 5 and Corollary 1: Operator axioms and lower-density property -/

/-- **Theorem 5 (1a)**: $\mathcal{D}_\gamma(\varnothing) = \varnothing$. -/
@[simp] theorem modulusDensityPoints_empty (γ : ModulusFunction) :
    modulusDensityPoints γ ∅ = ∅ := by
  ext x
  simp only [mem_modulusDensityPoints, mem_empty_iff_false, iff_false, compl_empty, inter_univ]
  intro ht
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      γ (volume.real (Ioo (x - α) (x + α))) / γ (2 * α) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [measureReal_def, Real.volume_Ioo]
    have hlen : x + α - (x - α) = 2 * α := by ring
    rw [hlen, ENNReal.toReal_ofReal (by linarith), div_self (γ.pos_of_pos (by linarith)).ne']
  have h1 : Tendsto (fun α : ℝ ↦ γ (volume.real (Ioo (x - α) (x + α))) / γ (2 * α))
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact zero_ne_one (tendsto_nhds_unique ht h1)

/-- **Theorem 5 (1b)**: $\mathcal{D}_\gamma(\mathbb{R}) = \mathbb{R}$. -/
@[simp] theorem modulusDensityPoints_univ (γ : ModulusFunction) :
    modulusDensityPoints γ univ = univ := by
  ext x
  simp only [mem_modulusDensityPoints, mem_univ, iff_true, compl_univ, inter_empty,
    measureReal_empty, ModulusFunction.apply_zero, zero_div]
  exact tendsto_const_nhds

/-- **Theorem 5 (2)**: Monotonicity of $\mathcal{D}_\gamma$. -/
theorem modulusDensityPoints_mono (γ : ModulusFunction) {A B : Set ℝ} (hAB : A ⊆ B) :
    modulusDensityPoints γ A ⊆ modulusDensityPoints γ B := by
  intro x hx
  rw [mem_modulusDensityPoints] at hx ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun α ↦ ?_) ?_
  · by_cases hα : 0 ≤ α
    · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by linarith))
    · have hemp : Ioo (x - α) (x + α) = ∅ := Ioo_eq_empty (by linarith)
      simp [hemp]
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hsub : Ioo (x - α) (x + α) ∩ Bᶜ ⊆ Ioo (x - α) (x + α) ∩ Aᶜ :=
      inter_subset_inter_right _ (compl_subset_compl.2 hAB)
    have hnum : γ (volume.real (Ioo (x - α) (x + α) ∩ Bᶜ)) ≤
        γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) :=
      γ.mono measureReal_nonneg
        (ENNReal.toReal_mono (volume_Ioo_inter_ne_top x α Aᶜ) (measure_mono hsub))
    exact div_le_div_of_nonneg_right hnum (γ.nonneg (by linarith))

/-- **Theorem 5 (3)**: Invariance of $\mathcal{D}_\gamma$ under null-set equivalence `A ~ B`. -/
theorem modulusDensityPoints_congr_ae (γ : ModulusFunction) {A B : Set ℝ}
    (hAB : A =ᵐ[volume] B) :
    modulusDensityPoints γ A = modulusDensityPoints γ B := by
  have hcompl : Aᶜ =ᵐ[volume] Bᶜ := hAB.compl
  have hvol : ∀ x α : ℝ,
      volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) = volume.real (Ioo (x - α) (x + α) ∩ Bᶜ) := by
    intro x α
    simp only [measureReal_def]
    congr 1
    exact measure_congr (EventuallyEqSet.rfl.inter hcompl)
  ext x
  simp only [mem_modulusDensityPoints, hvol]

/-- **Theorem 5 (4)**: Distribution of $\mathcal{D}_\gamma$ over binary intersections. -/
theorem modulusDensityPoints_inter (γ : ModulusFunction) (A B : Set ℝ) :
    modulusDensityPoints γ (A ∩ B) = modulusDensityPoints γ A ∩ modulusDensityPoints γ B := by
  refine Subset.antisymm
    (subset_inter (modulusDensityPoints_mono γ inter_subset_left)
      (modulusDensityPoints_mono γ inter_subset_right)) ?_
  rintro x ⟨hxA, hxB⟩
  rw [mem_modulusDensityPoints] at hxA hxB ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hxA.add hxB) (Eventually.of_forall fun α ↦ ?_) ?_
  · by_cases hα : 0 ≤ α
    · exact div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by linarith))
    · have hemp : Ioo (x - α) (x + α) = ∅ := Ioo_eq_empty (by linarith)
      simp [hemp]
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hunion : Ioo (x - α) (x + α) ∩ (A ∩ B)ᶜ =
        (Ioo (x - α) (x + α) ∩ Aᶜ) ∪ (Ioo (x - α) (x + α) ∩ Bᶜ) := by
      rw [compl_inter, inter_union_distrib_left]
    have hmeas_le : volume.real (Ioo (x - α) (x + α) ∩ (A ∩ B)ᶜ) ≤
        volume.real (Ioo (x - α) (x + α) ∩ Aᶜ) + volume.real (Ioo (x - α) (x + α) ∩ Bᶜ) := by
      rw [hunion]
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨volume_Ioo_inter_ne_top x α Aᶜ, volume_Ioo_inter_ne_top x α Bᶜ⟩)
        (measure_union_le (Ioo (x - α) (x + α) ∩ Aᶜ) (Ioo (x - α) (x + α) ∩ Bᶜ))
      rwa [ENNReal.toReal_add (volume_Ioo_inter_ne_top x α Aᶜ)
        (volume_Ioo_inter_ne_top x α Bᶜ)] at h1
    have hnum : γ (volume.real (Ioo (x - α) (x + α) ∩ (A ∩ B)ᶜ)) ≤
        γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) +
          γ (volume.real (Ioo (x - α) (x + α) ∩ Bᶜ)) :=
      (γ.mono measureReal_nonneg hmeas_le).trans
        (γ.subadditive measureReal_nonneg measureReal_nonneg)
    calc
      γ (volume.real (Ioo (x - α) (x + α) ∩ (A ∩ B)ᶜ)) / γ (2 * α)
        ≤ (γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) +
            γ (volume.real (Ioo (x - α) (x + α) ∩ Bᶜ))) / γ (2 * α) :=
          div_le_div_of_nonneg_right hnum (γ.nonneg (by linarith))
      _ = γ (volume.real (Ioo (x - α) (x + α) ∩ Aᶜ)) / γ (2 * α) +
            γ (volume.real (Ioo (x - α) (x + α) ∩ Bᶜ)) / γ (2 * α) := add_div _ _ _

/-- An operator `D : Set ℝ → Set ℝ` is a **lower-density operator** on the Lebesgue measurable
sets $\mathcal{L}$ if `D(∅) = ∅`, `D(ℝ) = ℝ`, `D` is monotone, invariant under `A ~ B`,
distributes over finite intersections, and satisfies `D(A) ~ A` for every `A ∈ ℒ`. -/
@[expose] def IsLowerDensityOperator (D : Set ℝ → Set ℝ) : Prop :=
  D ∅ = ∅ ∧
  D univ = univ ∧
  (∀ A B : Set ℝ, NullMeasurableSet A volume → NullMeasurableSet B volume → A ⊆ B → D A ⊆ D B) ∧
  (∀ A B : Set ℝ, NullMeasurableSet A volume → NullMeasurableSet B volume →
    A =ᵐ[volume] B → D A = D B) ∧
  (∀ A B : Set ℝ, NullMeasurableSet A volume → NullMeasurableSet B volume →
    D (A ∩ B) = D A ∩ D B) ∧
  (∀ A : Set ℝ, NullMeasurableSet A volume → D A =ᵐ[volume] A)

/-- **Corollary 1**: If `γ` satisfies Condition (A), then $\mathcal{D}_\gamma$ is a
lower-density operator on $\mathcal{L}$. -/
theorem isLowerDensityOperator_modulusDensityPoints_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) : IsLowerDensityOperator (modulusDensityPoints γ) := by
  refine ⟨modulusDensityPoints_empty γ, modulusDensityPoints_univ γ,
    fun _ _ _ _ hAB ↦ modulusDensityPoints_mono γ hAB,
    fun _ _ _ _ hAB ↦ modulusDensityPoints_congr_ae γ hAB,
    fun A B _ _ ↦ modulusDensityPoints_inter γ A B, fun A hA ↦ ?_⟩
  rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA]
  exact HasClosedBallLebesgueDensity.essentialInterior_ae_eq hA

/-! ### Theorem 6: Comparison with $\psi$-density points -/

/-- A function `ψ : ℝ → ℝ` in the Terepeta–Wagner-Bojakowska class $\mathcal{C}$: positive,
continuous, and non-decreasing on `(0, ∞)`, with right-hand limit `0` at `0`. -/
structure PsiFunction where
  /-- Underlying real-valued function. -/
  toFun : ℝ → ℝ
  /-- Strict positivity on `(0, ∞)`. -/
  pos' : ∀ t : ℝ, 0 < t → 0 < toFun t
  /-- Continuity on `(0, ∞)`. -/
  continuousOn' : ContinuousOn toFun (Ioi 0)
  /-- Non-decreasingness on `(0, ∞)`. -/
  monotoneOn' : MonotoneOn toFun (Ioi 0)
  /-- Right-hand limit `0` at `0`. -/
  tendsto_zero' : Tendsto toFun (𝓝[>] 0) (𝓝 0)

instance instCoeFunPsiFunction : CoeFun PsiFunction (fun _ ↦ ℝ → ℝ) where
  coe := PsiFunction.toFun

/-- The set $\Phi_\psi(A)$ of **`ψ`-density points** of `A`, i.e., points `x : ℝ` such that
`|(x - h, x + h) ∩ Aᶜ| / (2h · ψ(2h)) → 0` as `h → 0⁺`. -/
@[expose] def psiDensityPoints (ψ : PsiFunction) (A : Set ℝ) : Set ℝ :=
  {x : ℝ | Tendsto (fun h : ℝ ↦ volume.real (Ioo (x - h) (x + h) ∩ Aᶜ) / (2 * h * ψ (2 * h)))
    (𝓝[>] 0) (𝓝 0)}

/-- Membership characterization of `psiDensityPoints`. -/
@[simp, grind =] theorem mem_psiDensityPoints {ψ : PsiFunction} {A : Set ℝ} {x : ℝ} :
    x ∈ psiDensityPoints ψ A ↔
      Tendsto (fun h : ℝ ↦ volume.real (Ioo (x - h) (x + h) ∩ Aᶜ) / (2 * h * ψ (2 * h)))
        (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- **Theorem 6 (Part 1)**: A subadditive function `ψ ∈ 𝒞` induces a modulus function
`γ(0) = 0`, `γ(t) = ψ(t)` (`t > 0`). -/
@[expose] noncomputable def modulusOfPsi (ψ : PsiFunction)
    (hsub : ∀ a b : ℝ, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b) : ModulusFunction where
  toFun t := if 0 < t then ψ t else 0
  nonneg' t _ := by
    split_ifs with ht
    · exact (ψ.pos' t ht).le
    · exact le_rfl
  eq_zero_iff' t ht := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h] at h0
      exact False.elim ((ψ.pos' t ht0).ne' h0)
  subadditive' a b ha hb := by
    rcases eq_or_lt_of_le ha with rfl | ha0
    · simp
    rcases eq_or_lt_of_le hb with rfl | hb0
    · simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_pos ha0 hb0) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb0 h]
    exact hsub a b ha0 hb0
  continuousWithinAt_zero' := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.1 ψ.tendsto_zero' ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simpa using hε
    · rw [ite_eq_left_iff.mpr fun (h : ¬ 0 < t) ↦ absurd ht0 h,
        ite_eq_right_iff.mpr fun (h : 0 < (0 : ℝ)) ↦ absurd h (lt_irrefl 0)]
      simpa [ite_eq_left_iff.mpr fun (h : ¬ 0 < t) ↦ absurd ht0 h] using hδ_bound ht0 hdist
  monotoneOn' a ha b hb hab := by
    have ha' : 0 ≤ a := ha
    dsimp only
    rcases eq_or_lt_of_le ha' with rfl | ha0
    · rw [ite_eq_right_iff.mpr fun (h : 0 < (0 : ℝ)) ↦ absurd h (lt_irrefl 0)]
      split_ifs with hb0
      · exact (ψ.pos' b hb0).le
      · exact le_rfl
    · have hb0 : 0 < b := ha0.trans_le hab
      rw [ite_eq_left_iff.mpr fun (h : ¬ 0 < a) ↦ absurd ha0 h,
        ite_eq_left_iff.mpr fun (h : ¬ 0 < b) ↦ absurd hb0 h]
      exact ψ.monotoneOn' ha0 hb0 hab

@[simp] theorem modulusOfPsi_apply_of_pos (ψ : PsiFunction)
    (hsub : ∀ a b : ℝ, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b) {t : ℝ} (ht : 0 < t) :
    modulusOfPsi ψ hsub t = ψ t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- **Theorem 6 (Part 2)**: If `ψ ∈ 𝒞` is subadditive and `limsup_{t → 0⁺} ψ(t) / t < ∞`, then
every `ψ`-density point of `A` is a `γ`-density point of `A` for `γ = modulusOfPsi ψ hsub`. -/
theorem psiDensityPoints_subset_modulusDensityPoints (ψ : PsiFunction)
    (hsub : ∀ a b : ℝ, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun t : ℝ ↦ ψ t / t)) (A : Set ℝ) :
    psiDensityPoints ψ A ⊆ modulusDensityPoints (modulusOfPsi ψ hsub) A := by
  intro x hx
  rw [mem_psiDensityPoints] at hx
  rw [mem_modulusDensityPoints]
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [eventually_map, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀
  obtain ⟨δ, hδ, hC_bound⟩ := hC₀
  have hlim_rhs : Tendsto (fun h : ℝ ↦
      (2 * C * h) * (volume.real (Ioo (x - h) (x + h) ∩ Aᶜ) / (2 * h * ψ (2 * h))))
      (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun h : ℝ ↦ 2 * C * h) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ (2 * C) * h) (𝓝 (0 : ℝ)) (𝓝 ((2 * C) * 0)) :=
        (tendsto_const_nhds (x := 2 * C)).mul tendsto_id
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using hlin.mul hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun h ↦ ?_) ?_
  · by_cases hh : 0 ≤ h
    · exact div_nonneg ((modulusOfPsi ψ hsub).nonneg measureReal_nonneg)
        ((modulusOfPsi ψ hsub).nonneg (by linarith))
    · have hemp : Ioo (x - h) (x + h) = ∅ := Ioo_eq_empty (by linarith)
      simp [hemp]
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with h ⟨hh0, hhδ⟩
    have h2h_pos : 0 < 2 * h := by linarith
    have h2h_lt : 2 * h < δ := by linarith
    set m := volume.real (Ioo (x - h) (x + h) ∩ Aᶜ)
    have hm_le : m ≤ 2 * h := volume_real_Ioo_inter_le x h hh0 Aᶜ
    have hγm_le : modulusOfPsi ψ hsub m ≤ C * m := by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume)
        (s := Ioo (x - h) (x + h) ∩ Aᶜ)) with hm0 | hmpos
      · have hm0' : m = 0 := hm0.symm
        simp [hm0']
      · rw [modulusOfPsi_apply_of_pos ψ hsub hmpos]
        have hdist_m : dist m 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hmpos]
          exact hm_le.trans_lt h2h_lt
        have hdiv_le : ψ m / m ≤ C := (hC_bound hdist_m hmpos).trans (le_max_left _ _)
        exact (div_le_iff₀ hmpos).1 hdiv_le
    rw [modulusOfPsi_apply_of_pos ψ hsub h2h_pos]
    have hψ2h : 0 < ψ (2 * h) := ψ.pos' (2 * h) h2h_pos
    calc
      modulusOfPsi ψ hsub m / ψ (2 * h)
        ≤ (C * m) / ψ (2 * h) := div_le_div_of_nonneg_right hγm_le hψ2h.le
      _ = (2 * C * h) * (m / (2 * h * ψ (2 * h))) := by
          field_simp [hh0.ne', hψ2h.ne']

/-- Non-vacuity witness for Theorem 6: the identity function `ψ(t) = t` belongs to `PsiFunction`,
is subadditive on `(0, ∞)`, and satisfies `limsup_{t → 0⁺} ψ(t) / t < ∞`. -/
@[expose] def idPsiFunction : PsiFunction where
  toFun := id
  pos' _ ht := ht
  continuousOn' := continuous_id.continuousOn
  monotoneOn' _ _ _ _ hab := hab
  tendsto_zero' := continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Joint non-vacuity witness for all hypotheses of Theorem 6 (`PsiFunction`, subadditivity,
and boundedness of `ψ(t) / t` near `0⁺`). -/
theorem exists_psiFunction_subadditive_bdd :
    ∃ ψ : PsiFunction, (∀ a b : ℝ, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun t : ℝ ↦ ψ t / t) := by
  refine ⟨idPsiFunction, fun _ _ _ _ ↦ le_rfl, ⟨1, eventually_nhdsWithin_of_forall fun t ht ↦ ?_⟩⟩
  change idPsiFunction t / t ≤ 1
  rw [show idPsiFunction t = t from rfl, div_self (mem_Ioi.1 ht).ne']

end Papers.arxiv_2604_13626
