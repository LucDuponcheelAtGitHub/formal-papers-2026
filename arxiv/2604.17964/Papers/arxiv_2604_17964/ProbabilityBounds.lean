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
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Finite-Blocklength Error Probability Bounds and Spectral Rate Inequalities

Formalizes the spectral mismatch-vs.-matched rate inequalities (Lemma 1, Appendix A),
tilted mismatched information densities and Feinstein-type random-coding achievability bounds
(Theorem 1, Eq. (25), Eq. (27)), the mismatched
Verdú–Han-type converse, and the deterministic matched specializations
(Section 3, Observation 1) from Molina and Guillén i Fàbregas,
*Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.spectralInfMismatchRate_le_spectralInfInfoRate`,
  `Papers.arxiv_2604_17964.spectralSupMismatchRate_le_spectralSupInfoRate`,
  `Papers.arxiv_2604_17964.spectralSupMismatchRateHan_le_spectralSupInfoRateHan`.
- `Papers.arxiv_2604_17964.tiltedMismatchDenom`,
  `Papers.arxiv_2604_17964.tiltedMismatchInfoDensity`,
  `Papers.arxiv_2604_17964.normTiltedMismatchDensity`,
  `Papers.arxiv_2604_17964.ensembleStochErrorProb`,
  `Papers.arxiv_2604_17964.exists_code_rcu_s`,
  `Papers.arxiv_2604_17964.exists_code_feinstein_s`,
  `Papers.arxiv_2604_17964.exists_code_feinstein_s_ensemble`,
  `Papers.arxiv_2604_17964.exists_code_feinstein_s_seq`,
  `Papers.arxiv_2604_17964.exists_code_feinstein_s_ensemble_seq`,
  `Papers.arxiv_2604_17964.exists_code_pe_achiev`,
  `Papers.arxiv_2604_17964.exists_code_pe_achiev_ensemble`.
- `Papers.arxiv_2604_17964.pe_converse_oneShot`,
  `Papers.arxiv_2604_17964.pe_converse`.
- `Papers.arxiv_2604_17964.exists_det_code_feinstein`,
  `Papers.arxiv_2604_17964.det_pe_converse`.

## Source correspondence

In `TIT_vsub.tex`:
- Lemma 1, Appendix A:
  `spectralInfMismatchRate_le_spectralInfInfoRate`,
  `spectralSupMismatchRate_le_spectralSupInfoRate`,
  `spectralSupMismatchRateHan_le_spectralSupInfoRateHan`.
- Eqs. (25)–(27), Theorem 1:
  `ensembleStochErrorProb`, `exists_code_rcu_s`, `exists_code_feinstein_s`,
  `exists_code_feinstein_s_ensemble`, `exists_code_feinstein_s_seq`,
  `exists_code_feinstein_s_ensemble_seq`, `exists_code_pe_achiev`,
  `exists_code_pe_achiev_ensemble`.
- Theorem 2: `pe_converse_oneShot`, `pe_converse`.
- Section 3 Observation 1: `exists_det_code_feinstein`, `det_pe_converse`.

## Formalization Notes

- In Theorem 1, the random-coding union bound Eq. (25) divides by
  `q(x, y)^s`, which requires `q(x, y) ≠ 0` on the joint support `P(x) W(y | x) ≠ 0`
  (`exists_code_rcu_s`), whereas the Feinstein-type bounds (`exists_code_feinstein_s`,
  `exists_code_pe_achiev`) hold unconditionally for all `q` since `q(x, y) = 0` yields `i_q = ⊥`.
- In the proof of Theorem 2, the decomposition assumes `ξ > 0` in prose while
  applying `ξ = R_n - γ`; `pe_converse_oneShot` holds for arbitrary `ξ : ℝ`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

/-! ### Common `EReal` scaling and `PMF.toOuterMeasure` helpers -/

section Helpers

private lemma inv_nat_mul_le_coe_iff {n : ℕ} (hn : 1 ≤ n) {x : EReal} {r : ℝ} :
    ((n : ℝ)⁻¹ : EReal) * x ≤ (r : EReal) ↔ x ≤ (((n : ℝ) * r : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  rw [← EReal.coe_inv (n : ℝ)]
  induction x using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hinv_pos)]
    exact ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hinv_pos)]
    simp only [top_le_iff, EReal.coe_ne_top]
  | coe y =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by
      calc y = (n : ℝ) * ((n : ℝ)⁻¹ * y) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_left h hn_pos.le,
      fun h ↦ by
      calc (n : ℝ)⁻¹ * y ≤ (n : ℝ)⁻¹ * ((n : ℝ) * r) := mul_le_mul_of_nonneg_left h hinv_pos.le
        _ = r := by field_simp [hn_pos.ne']⟩

private lemma coe_le_inv_nat_mul_iff {n : ℕ} (hn : 1 ≤ n) {x : EReal} {r : ℝ} :
    (r : EReal) ≤ ((n : ℝ)⁻¹ : EReal) * x ↔ (((n : ℝ) * r : ℝ) : EReal) ≤ x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  rw [← EReal.coe_inv (n : ℝ)]
  induction x using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hinv_pos)]
    simp only [le_bot_iff, EReal.coe_ne_bot]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hinv_pos)]
    exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
  | coe y =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by
      calc (n : ℝ) * r ≤ (n : ℝ) * ((n : ℝ)⁻¹ * y) := mul_le_mul_of_nonneg_left h hn_pos.le
        _ = y := by field_simp [hn_pos.ne'],
      fun h ↦ by
      calc r = (n : ℝ)⁻¹ * ((n : ℝ) * r) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * y := mul_le_mul_of_nonneg_left h hinv_pos.le⟩

private lemma ereal_coe_le_of_forall_sub_pos_le {α : ℝ} {x : EReal}
    (h : ∀ ε > 0, ((α - ε : ℝ) : EReal) ≤ x) : (α : EReal) ≤ x := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hyx, hyα⟩ := EReal.exists_between_coe_real hlt
  have hyα' : y < α := EReal.coe_lt_coe_iff.mp hyα
  have hlt' : ((α - (α - y) / 2 : ℝ) : EReal) ≤ (y : EReal) :=
    le_trans (h ((α - y) / 2) (by linarith)) hyx.le
  rw [EReal.coe_le_coe_iff] at hlt'
  linarith

private lemma le_ereal_coe_of_forall_le_add_pos {β : ℝ} {x : EReal}
    (h : ∀ ε > 0, x ≤ ((β + ε : ℝ) : EReal)) : x ≤ (β : EReal) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hβy, hyx⟩ := EReal.exists_between_coe_real hlt
  have hβy' : β < y := EReal.coe_lt_coe_iff.mp hβy
  have hlt' : (y : EReal) ≤ ((β + (y - β) / 2 : ℝ) : EReal) :=
    le_trans hyx.le (h ((y - β) / 2) (by linarith))
  rw [EReal.coe_le_coe_iff] at hlt'
  linarith

private lemma pmf_outer_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun x ↦ Set.indicator_le_self _ _ x).trans_eq μ.tsum_coe)

private lemma toOuterMeasure_le_of_support_subset {α : Type*} (μ : PMF α) {s t : Set α}
    (h : ∀ x, μ x ≠ 0 → x ∈ s → x ∈ t) : μ.toOuterMeasure s ≤ μ.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hxs : x ∈ s
  · by_cases hx0 : μ x = 0
    · simp [hxs, hx0]
    · simp [hxs, h x hx0 hxs]
  · simp [hxs]

private lemma toReal_toOuterMeasure_le_union_of_support {α : Type*} (μ : PMF α)
    {s t₁ t₂ : Set α} (h : ∀ x, μ x ≠ 0 → x ∈ s → x ∈ t₁ ∪ t₂) :
    (μ.toOuterMeasure s).toReal ≤
      (μ.toOuterMeasure t₁).toReal + (μ.toOuterMeasure t₂).toReal :=
  (ENNReal.toReal_mono (pmf_outer_ne_top μ (t₁ ∪ t₂))
    (toOuterMeasure_le_of_support_subset μ h)).trans (toReal_toOuterMeasure_union_le μ t₁ t₂)

private lemma ennreal_ofReal_exp_sub_log {a : ℝ} {M : ℕ} (hM : 0 < M) :
    ENNReal.ofReal (Real.exp (a - Real.log (M : ℝ))) =
      ENNReal.ofReal (Real.exp a) / (M : ℝ≥0∞) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Real.exp_sub, Real.exp_log hMpos, ENNReal.ofReal_div_of_pos hMpos, ENNReal.ofReal_natCast]

end Helpers

/-! ### Spectral mismatch-vs.-matched inequalities (`lemma:Iq`, Appendix A) -/

section SpectralMismatchInequality

variable {X Y : Type*}

private def mismatchRatio (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X)
    (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : ℝ≥0∞ :=
  ((q n x y : ℝ≥0∞) * channelOutputPMF (P n) (W n) y) /
    (W n x y * mismatchedDenom (P n) (q n) y)

private lemma tsum_channelJointPMF_mul_mismatchRatio (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) (n : ℕ) :
    (∑' z : (Fin n → X) × (Fin n → Y),
        channelJointPMF (P n) (W n) z * mismatchRatio W q P n z.1 z.2) ≤ 1 := by
  have hpt : ∀ (x : Fin n → X) (y : Fin n → Y),
      channelJointPMF (P n) (W n) (x, y) * mismatchRatio W q P n x y ≤
        P n x * (((q n x y : ℝ≥0∞) * channelOutputPMF (P n) (W n) y) /
          mismatchedDenom (P n) (q n) y) := fun x y ↦ by
    rw [channelJointPMF_apply, mismatchRatio, mul_assoc]
    by_cases hp0 : P n x = 0
    · simp [hp0]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hw0 : W n x y = 0
    · simp [hw0]
    by_cases hq0 : q n x y = 0
    · simp [hq0]
    by_cases hden_top : mismatchedDenom (P n) (q n) y = ⊤
    · simp [hden_top, ENNReal.mul_top hw0]
    have hwtop : W n x y ≠ ⊤ := (W n x).apply_ne_top y
    rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hw0 hwtop]
  calc ∑' z : (Fin n → X) × (Fin n → Y),
        channelJointPMF (P n) (W n) z * mismatchRatio W q P n z.1 z.2
      = ∑' x : Fin n → X, ∑' y : Fin n → Y,
          channelJointPMF (P n) (W n) (x, y) * mismatchRatio W q P n x y := tsum_prod'
    _ ≤ ∑' x : Fin n → X, ∑' y : Fin n → Y,
          P n x * (((q n x y : ℝ≥0∞) * channelOutputPMF (P n) (W n) y) /
            mismatchedDenom (P n) (q n) y) :=
        tsum_le_tsum fun x ↦ tsum_le_tsum fun y ↦ hpt x y
    _ = ∑' y : Fin n → Y, ∑' x : Fin n → X,
          (P n x * (q n x y : ℝ≥0∞)) *
            (channelOutputPMF (P n) (W n) y / mismatchedDenom (P n) (q n) y) := by
        rw [tsum_comm]
        refine tsum_congr fun y ↦ tsum_congr fun x ↦ ?_
        rw [mul_div_assoc, ← mul_assoc]
    _ = ∑' y : Fin n → Y, mismatchedDenom (P n) (q n) y *
          (channelOutputPMF (P n) (W n) y / mismatchedDenom (P n) (q n) y) := by
        refine tsum_congr fun y ↦ ?_
        rw [ENNReal.tsum_mul_right, ← mismatchedDenom_def]
    _ ≤ ∑' y : Fin n → Y, channelOutputPMF (P n) (W n) y :=
        tsum_le_tsum fun _ ↦ ENNReal.mul_div_le
    _ = 1 := (channelOutputPMF (P n) (W n)).tsum_coe

private lemma prob_mismatchRatio_ge_le (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) {n : ℕ} (_hn : 1 ≤ n) {ε : ℝ} :
    ((channelJointPMF (P n) (W n)).toOuterMeasure
        {z | ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) ≤ mismatchRatio W q P n z.1 z.2}).toReal ≤
      Real.exp (-(n : ℝ) * ε) := by
  let c := ENNReal.ofReal (Real.exp ((n : ℝ) * ε))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmk := toReal_toOuterMeasure_ge_le_of_markov (channelJointPMF (P n) (W n))
    (fun z ↦ mismatchRatio W q P n z.1 z.2) hc0 hctop
    (tsum_channelJointPMF_mul_mismatchRatio W q P n) ENNReal.one_ne_top
  refine hmk.trans_eq ?_
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_neg]
  ring_nf

private lemma mismatch_eq_matched_add_log_ratio (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) {n : ℕ} {x : Fin n → X} {y : Fin n → Y}
    (hp : P n x ≠ 0) (hw : W n x y ≠ 0)
    (_hq : q n x y ≠ 0) (_hden : mismatchedDenom (P n) (q n) y ≠ ⊤) :
    mismatchedInfoDensity (P n) (q n) x y =
      matchedInfoDensity (P n) (W n) x y + ENNReal.log (mismatchRatio W q P n x y) := by
  have hpy0 : channelOutputPMF (P n) (W n) y ≠ 0 := by
    intro h0
    have hle : P n x * W n x y ≤ channelOutputPMF (P n) (W n) y := by
      rw [channelOutputPMF_def, PMF.bind_apply]
      exact Summable.le_tsum (f := fun x' ↦ P n x' * W n x' y)
        CompleteLattice.summable x fun _ _ ↦ zero_le
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.elim hp hw
  have hwtop : W n x y ≠ ⊤ := (W n x).apply_ne_top y
  have hpytop : channelOutputPMF (P n) (W n) y ≠ ⊤ :=
    (channelOutputPMF (P n) (W n)).apply_ne_top y
  rw [mismatchedInfoDensity_def, matchedInfoDensity_def, ← ENNReal.log_mul_add]
  congr 1
  rw [mismatchRatio, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc (q n x y : ℝ≥0∞) * (mismatchedDenom (P n) (q n) y)⁻¹
      = ((q n x y : ℝ≥0∞) * (mismatchedDenom (P n) (q n) y)⁻¹) *
          ((W n x y * (W n x y)⁻¹) * (channelOutputPMF (P n) (W n) y *
            (channelOutputPMF (P n) (W n) y)⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hw hwtop,
            ENNReal.mul_inv_cancel hpy0 hpytop, mul_one, mul_one]
    _ = (W n x y * (channelOutputPMF (P n) (W n) y)⁻¹) *
          (((q n x y : ℝ≥0∞) * channelOutputPMF (P n) (W n) y) *
            ((W n x y)⁻¹ * (mismatchedDenom (P n) (q n) y)⁻¹)) := by ring
    _ = (W n x y * (channelOutputPMF (P n) (W n) y)⁻¹) *
          (((q n x y : ℝ≥0∞) * channelOutputPMF (P n) (W n) y) *
            (W n x y * mismatchedDenom (P n) (q n) y)⁻¹) := by
          rw [ENNReal.mul_inv (Or.inl hw) (Or.inl hwtop)]

private lemma probLe_normMatched_le_probLe_normMismatch (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    probLe (channelJointPMF (P n) (W n)) (normMatchedDensity W P n) (α - ε) ≤
      probLe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) α +
        Real.exp (-(n : ℝ) * ε) := by
  rw [probLe_def, probLe_def]
  refine (toReal_toOuterMeasure_le_union_of_support (channelJointPMF (P n) (W n))
    (t₁ := {z | normMismatchDensity q P n z ≤ (α : EReal)})
    (t₂ := {z | ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) ≤
      mismatchRatio W q P n z.1 z.2}) ?_).trans ?_
  · intro z hz0 hzm
    rcases z with ⟨x, y⟩
    rw [channelJointPMF_apply, mul_ne_zero_iff] at hz0
    rcases hz0 with ⟨hp, hw⟩
    by_cases hrat : ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) ≤ mismatchRatio W q P n x y
    · exact Or.inr hrat
    · refine Or.inl ?_
      rw [Set.mem_ofPred_eq, normMismatchDensity_def, inv_nat_mul_le_coe_iff hn]
      by_cases hq0 : q n x y = 0
      · simp [mismatchedInfoDensity_def, hq0]
      by_cases hden_top : mismatchedDenom (P n) (q n) y = ⊤
      · simp [mismatchedInfoDensity_def, hden_top]
      rw [mismatch_eq_matched_add_log_ratio W q P hp hw hq0 hden_top]
      rw [Set.mem_ofPred_eq, normMatchedDensity_def, inv_nat_mul_le_coe_iff hn] at hzm
      have hlog_rat : ENNReal.log (mismatchRatio W q P n x y) ≤
          (((n : ℝ) * ε : ℝ) : EReal) := by
        rw [← ENNReal.logOrderIso_apply, ← OrderIso.le_symm_apply, ENNReal.logOrderIso_symm,
          EReal.expOrderIso_apply, EReal.exp_coe]
        exact (lt_of_not_ge hrat).le
      refine (add_le_add hzm hlog_rat).trans_eq ?_
      rw [← EReal.coe_add]
      congr 1
      ring
  · exact add_le_add le_rfl (prob_mismatchRatio_ge_le W q P hn)

private lemma probGe_normMismatch_le_probGe_normMatched (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) {n : ℕ} (hn : 1 ≤ n) (β ε : ℝ) :
    probGe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) (β + ε) ≤
      probGe (channelJointPMF (P n) (W n)) (normMatchedDensity W P n) β +
        Real.exp (-(n : ℝ) * ε) := by
  rw [probGe_def, probGe_def]
  refine (toReal_toOuterMeasure_le_union_of_support (channelJointPMF (P n) (W n))
    (t₁ := {z | (β : EReal) ≤ normMatchedDensity W P n z})
    (t₂ := {z | ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) ≤
      mismatchRatio W q P n z.1 z.2}) ?_).trans ?_
  · intro z hz0 hzm
    rcases z with ⟨x, y⟩
    rw [channelJointPMF_apply, mul_ne_zero_iff] at hz0
    rcases hz0 with ⟨hp, hw⟩
    by_cases hrat : ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) ≤ mismatchRatio W q P n x y
    · exact Or.inr hrat
    · refine Or.inl ?_
      rw [Set.mem_ofPred_eq, normMatchedDensity_def, coe_le_inv_nat_mul_iff hn]
      rw [Set.mem_ofPred_eq, normMismatchDensity_def, coe_le_inv_nat_mul_iff hn] at hzm
      have hq0 : q n x y ≠ 0 := by
        intro h0
        rw [mismatchedInfoDensity_def, h0, ENNReal.coe_zero, ENNReal.zero_div, ENNReal.log_zero,
          le_bot_iff] at hzm
        exact EReal.coe_ne_bot _ hzm
      have hden_top : mismatchedDenom (P n) (q n) y ≠ ⊤ := by
        intro ht
        rw [mismatchedInfoDensity_def, ht, ENNReal.div_top, ENNReal.log_zero, le_bot_iff] at hzm
        exact EReal.coe_ne_bot _ hzm
      rw [mismatch_eq_matched_add_log_ratio W q P hp hw hq0 hden_top] at hzm
      have hlog_rat : ENNReal.log (mismatchRatio W q P n x y) ≤
          (((n : ℝ) * ε : ℝ) : EReal) := by
        rw [← ENNReal.logOrderIso_apply, ← OrderIso.le_symm_apply, ENNReal.logOrderIso_symm,
          EReal.expOrderIso_apply, EReal.exp_coe]
        exact (lt_of_not_ge hrat).le
      obtain ⟨hfin_bot, hfin_top⟩ := matchedInfoDensity_finite_of_joint_pos (P n) (W n) hp hw
      have hsum_le := hzm.trans (add_le_add le_rfl hlog_rat)
      cases hmatch : matchedInfoDensity (P n) (W n) x y using EReal.rec with
      | bot => exact absurd hmatch hfin_bot
      | top => exact absurd hmatch hfin_top
      | coe r =>
        rw [hmatch, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum_le
        rw [EReal.coe_le_coe_iff]
        linarith
  · exact add_le_add le_rfl (prob_mismatchRatio_ge_le W q P hn)

private lemma tendsto_exp_neg_mul {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ε)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ -(n : ℝ) * ε) atTop atBot :=
    Filter.Tendsto.atBot_mul_const hε
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact Real.tendsto_exp_atBot.comp hlim

private lemma liminf_zero_of_le_add_tendsto {u v w : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu1 : ∀ n, u n ≤ 1) (hv1 : ∀ n, v n ≤ 1)
    (hle : ∀ n ≥ 1, u n ≤ v n + w n) (hv : Filter.liminf v atTop = 0)
    (hw : Tendsto w atTop (𝓝 0)) :
    Filter.liminf u atTop = 0 := by
  have hbu_u : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hu1 n⟩⟩
  have hbl_u : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hu0 n⟩⟩
  have hbu_v : IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hv1 n⟩⟩
  have hge0 : 0 ≤ Filter.liminf u atTop :=
    Filter.le_liminf_of_le hbu_u.isCoboundedUnder_ge (Filter.Eventually.of_forall hu0)
  have hle0 : Filter.liminf u atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hfreqv : ∃ᶠ n in atTop, v n < ε / 2 := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hge : ε / 2 ≤ Filter.liminf v atTop :=
        Filter.le_liminf_of_le hbu_v.isCoboundedUnder_ge (hnot.mono fun _ hn ↦ le_of_not_gt hn)
      linarith
    have hevw : ∀ᶠ n in atTop, w n < ε / 2 := hw (Iio_mem_nhds (half_pos hε))
    have hevle : ∀ᶠ n in atTop, u n ≤ v n + w n := Filter.eventually_atTop.mpr ⟨1, hle⟩
    exact Filter.liminf_le_of_frequently_le
      ((hfreqv.and_eventually (hevle.and hevw)).mono fun _ ⟨hvn, hun, hwn⟩ ↦ by linarith) hbl_u
  exact le_antisymm hle0 hge0

/-- Spectral mismatched inf-information rate never exceeds the spectral inf-information rate:
`\underline{I}_q(X; Y) ≤ \underline{I}(X; Y)`. -/
theorem spectralInfMismatchRate_le_spectralInfInfoRate (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    spectralInfMismatchRate W q P ≤ spectralInfInfoRate W P := by
  rw [spectralInfMismatchRate_def, spectralInfInfoRate_def]
  nth_rw 1 [pliminf_def]
  refine sSup_le ?_
  rintro x ⟨α, hα, rfl⟩
  refine ereal_coe_le_of_forall_sub_pos_le fun ε hε ↦ coe_le_pliminf_of_tendsto _ _ ?_
  have hvt : Tendsto (fun n ↦ probLe (channelJointPMF (P n) (W n))
      (normMismatchDensity q P n) α) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg
      (fun n ↦ probLe_nonneg (channelJointPMF (P n) (W n)) _ α)
      (fun n ↦ probLe_le_one (channelJointPMF (P n) (W n)) _ α)).mp hα
  have hvw : Tendsto (fun n ↦ probLe (channelJointPMF (P n) (W n))
      (normMismatchDensity q P n) α + Real.exp (-(n : ℝ) * ε)) atTop (𝓝 0) := by
    simpa using hvt.add (tendsto_exp_neg_mul hε)
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun n ↦ probLe_nonneg (channelJointPMF (P n) (W n)) _ _)
    (Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ probLe_normMatched_le_probLe_normMismatch W q P hn α ε⟩)
    hvw

/-- Spectral mismatched sup-information rate (literal `eq:plimsupDef`) never exceeds the spectral
sup-information rate. -/
theorem spectralSupMismatchRate_le_spectralSupInfoRate (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    spectralSupMismatchRate W q P ≤ spectralSupInfoRate W P := by
  rw [spectralSupMismatchRate_def, spectralSupInfoRate_def, plimsup_def, plimsup_def]
  refine le_sInf ?_
  rintro y ⟨β, hβ, rfl⟩
  refine le_ereal_coe_of_forall_le_add_pos fun ε hε ↦ sInf_le ⟨β + ε, ?_, rfl⟩
  exact liminf_zero_of_le_add_tendsto
    (fun n ↦ probGe_nonneg (channelJointPMF (P n) (W n)) _ _)
    (fun n ↦ probGe_le_one (channelJointPMF (P n) (W n)) _ _)
    (fun n ↦ probGe_le_one (channelJointPMF (P n) (W n)) _ _)
    (fun n hn ↦ probGe_normMismatch_le_probGe_normMatched W q P hn β ε)
    hβ (tendsto_exp_neg_mul hε)

/-- Han's spectral mismatched sup-information rate never exceeds Han's spectral sup-information
rate. -/
theorem spectralSupMismatchRateHan_le_spectralSupInfoRateHan (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (P : InputDistSeq X) :
    spectralSupMismatchRateHan W q P ≤ spectralSupInfoRateHan W P := by
  rw [spectralSupMismatchRateHan_def, spectralSupInfoRateHan_def]
  nth_rw 2 [plimsupHan_def]
  refine le_sInf ?_
  rintro y ⟨β, hβ, rfl⟩
  refine le_ereal_coe_of_forall_le_add_pos fun ε hε ↦ plimsupHan_le_coe_of_tendsto _ _ ?_
  have hvt : Tendsto (fun n ↦ probGe (channelJointPMF (P n) (W n))
      (normMatchedDensity W P n) β) atTop (𝓝 0) :=
    (limsup_eq_zero_iff_tendsto_of_nonneg
      (fun n ↦ probGe_nonneg (channelJointPMF (P n) (W n)) _ β)
      (fun n ↦ probGe_le_one (channelJointPMF (P n) (W n)) _ β)).mp hβ
  have hvw : Tendsto (fun n ↦ probGe (channelJointPMF (P n) (W n))
      (normMatchedDensity W P n) β + Real.exp (-(n : ℝ) * ε)) atTop (𝓝 0) := by
    simpa using hvt.add (tendsto_exp_neg_mul hε)
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun n ↦ probGe_nonneg (channelJointPMF (P n) (W n)) _ _)
    (Filter.eventually_atTop.mpr
      ⟨1, fun n hn ↦ probGe_normMismatch_le_probGe_normMatched W q P hn β ε⟩)
    hvw

end SpectralMismatchInequality

/-! ### Tilted mismatched densities and Feinstein achievability (`Th:PeAchiev`) -/

section TiltedMismatchAchievability

variable {α β X Y : Type*}

/-- Tilted mismatched normalizing expectation `∑_x P(x) q(x, y)^s` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def tiltedMismatchDenom (P : PMF α) (q : StochasticMetric α β) (s : ℝ) (y : β) : ℝ≥0∞ :=
  ∑' x : α, P x * (q x y : ℝ≥0∞) ^ s

/-- Definitional unfolding of `tiltedMismatchDenom`. -/
theorem tiltedMismatchDenom_def (P : PMF α) (q : StochasticMetric α β) (s : ℝ) (y : β) :
    tiltedMismatchDenom P q s y = ∑' x : α, P x * (q x y : ℝ≥0∞) ^ s := by rfl

/-- At `s = 1`, `tiltedMismatchDenom` equals `mismatchedDenom`. -/
@[simp] theorem tiltedMismatchDenom_one (P : PMF α) (q : StochasticMetric α β) (y : β) :
    tiltedMismatchDenom P q 1 y = mismatchedDenom P q y := by
  simp [tiltedMismatchDenom_def, mismatchedDenom_def]

/-- `s`-tilted mismatched information density `log (q(x, y)^s / E[q(Xbar, y)^s])` in `EReal`. -/
@[nolint defsWithUnderscore]
def tiltedMismatchInfoDensity (P : PMF α) (q : StochasticMetric α β) (s : ℝ) (x : α) (y : β) :
    EReal :=
  ENNReal.log ((q x y : ℝ≥0∞) ^ s / tiltedMismatchDenom P q s y)

/-- Definitional unfolding of `tiltedMismatchInfoDensity`. -/
theorem tiltedMismatchInfoDensity_def (P : PMF α) (q : StochasticMetric α β) (s : ℝ)
    (x : α) (y : β) :
    tiltedMismatchInfoDensity P q s x y =
      ENNReal.log ((q x y : ℝ≥0∞) ^ s / tiltedMismatchDenom P q s y) := by rfl

/-- At `s = 1`, `tiltedMismatchInfoDensity` equals `mismatchedInfoDensity`. -/
@[simp] theorem tiltedMismatchInfoDensity_one (P : PMF α) (q : StochasticMetric α β)
    (x : α) (y : β) :
    tiltedMismatchInfoDensity P q 1 x y = mismatchedInfoDensity P q x y := by
  simp [tiltedMismatchInfoDensity_def, mismatchedInfoDensity_def]

/-- Normalized `n`-letter `s`-tilted mismatched information density `(1/n) i_{q^n,s}(x^n, y^n)`. -/
@[nolint defsWithUnderscore]
def normTiltedMismatchDensity (q : MetricSeq X Y) (P : InputDistSeq X) (s : ℝ) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : EReal :=
  ((n : ℝ)⁻¹ : EReal) * tiltedMismatchInfoDensity (P n) (q n) s z.1 z.2

/-- Definitional unfolding of `normTiltedMismatchDensity`. -/
theorem normTiltedMismatchDensity_def (q : MetricSeq X Y) (P : InputDistSeq X) (s : ℝ) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normTiltedMismatchDensity q P s n z =
      ((n : ℝ)⁻¹ : EReal) * tiltedMismatchInfoDensity (P n) (q n) s z.1 z.2 := by rfl

/-- At `s = 1`, `normTiltedMismatchDensity` equals `normMismatchDensity`. -/
@[simp] theorem normTiltedMismatchDensity_one (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normTiltedMismatchDensity q P 1 n z = normMismatchDensity q P n z := by
  simp [normTiltedMismatchDensity_def, normMismatchDensity_def]

private lemma tsum_pmf_pi_eval {ι : Type*} [Fintype ι] (P : PMF α) (i : ι) (f : α → ℝ≥0∞) :
    (∑' u : ι → α, PMF.pi (fun _ : ι ↦ P) u * f (u i)) = ∑' x : α, P x * f x := by
  classical
  let e := Equiv.piSplitAt i (fun _ : ι ↦ α)
  rw [← Equiv.tsum_eq e.symm]
  simp only [tsum_prod']
  refine tsum_congr fun x ↦ ?_
  have hsplit : ∀ r : {j : ι // j ≠ i} → α,
      PMF.pi (fun _ : ι ↦ P) (e.symm (x, r)) * f (e.symm (x, r) i) =
        (P x * f x) * PMF.pi (fun _ : {j : ι // j ≠ i} ↦ P) r := fun r ↦ by
    rw [PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, PMF.pi_apply]
    have hi : e.symm (x, r) i = x := by simp [e]
    have hrest : ∀ j : {j : ι // j ≠ i}, e.symm (x, r) j.1 = r j := fun j ↦ by
      simp [e, Equiv.piSplitAt_symm_apply, j.2]
    simp_rw [hi, hrest]
    ring
  simp_rw [hsplit, ENNReal.tsum_mul_left, (PMF.pi (fun _ : {j : ι // j ≠ i} ↦ P)).tsum_coe,
    mul_one]

private lemma rpow_finset_sum_le {ι : Type*} (t : Finset ι) (a : ι → ℝ≥0∞) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∑ i ∈ t, a i) ^ s ≤ ∑ i ∈ t, (a i) ^ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hs0]
  | insert i s' hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hs0.le hs1).trans (add_le_add le_rfl ih)

private lemma ennreal_min_one_div_le_rpow {u q : ℝ≥0∞} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    u / (q + u) ≤ min 1 ((u / q) ^ s) := by
  refine le_min (ENNReal.div_le_of_le_mul (by simp)) ?_
  have hdiv : u / (q + u) ≤ min 1 (u / q) :=
    le_min (ENNReal.div_le_of_le_mul (by simp)) (ENNReal.div_le_div_left (by simp) u)
  refine hdiv.trans ?_
  by_cases hle : u / q ≤ 1
  · rw [min_eq_right hle]
    conv_lhs => rw [← ENNReal.rpow_one (u / q)]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hle hs1
  · have hge : 1 ≤ u / q := (not_le.mp hle).le
    rw [min_eq_left hge]
    calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ s := by simp
      _ ≤ (u / q) ^ s := ENNReal.rpow_le_rpow hge hs0.le

private lemma one_sub_stochDecoderProb_le {M : ℕ} (q : StochasticMetric α β) (enc : Fin M → α)
    (m : Fin M) (y : β) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    1 - stochDecoderProb q enc m y ≤
      if q (enc m) y = 0 then 1 else
        min 1 ((∑ j : {j : Fin M // j ≠ m}, (q (enc j.1) y : ℝ≥0∞) ^ s) /
          (q (enc m) y : ℝ≥0∞) ^ s) := by
  by_cases hqm : q (enc m) y = 0
  · simp [hqm]
  simp only [hqm, ↓reduceIte]
  let qm : ℝ≥0∞ := (q (enc m) y : ℝ≥0∞)
  let u : ℝ≥0∞ := ∑ j : {j : Fin M // j ≠ m}, (q (enc j.1) y : ℝ≥0∞)
  have hqm0 : qm ≠ 0 := by simpa [qm] using hqm
  have hqmtop : qm ≠ ⊤ := ENNReal.coe_ne_top
  have hutop : u ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top
  have hden : (stochDecoderDenom q enc y : ℝ≥0∞) = qm + u := by
    rw [stochDecoderDenom_def, ENNReal.ofNNReal_finsetSum]
    exact Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin M ↦ (q (enc j) y : ℝ≥0∞)) m
  have hsub : 1 - stochDecoderProb q enc m y = u / (qm + u) := by
    rw [stochDecoderProb_def, hden]
    refine ENNReal.sub_eq_of_eq_add ?_ ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.div_le_of_le_mul (by simp [qm]))
    · rw [← ENNReal.add_div, add_comm u qm, ENNReal.div_self]
      · exact (add_pos_iff.mpr (Or.inl (pos_iff_ne_zero.mpr hqm0))).ne'
      · exact ENNReal.add_ne_top.mpr ⟨hqmtop, hutop⟩
  rw [hsub]
  refine (ennreal_min_one_div_le_rpow hs0 hs1).trans (min_le_min_left 1 ?_)
  rw [ENNReal.div_rpow_of_nonneg _ _ hs0.le]
  exact ENNReal.div_le_div_right
    (rpow_finset_sum_le Finset.univ (fun j : {j : Fin M // j ≠ m} ↦ (q (enc j.1) y : ℝ≥0∞))
      hs0 hs1) _

/-- Ensemble-average error probability when `M` codewords are drawn i.i.d. from `P`. -/
@[nolint defsWithUnderscore]
def ensembleStochErrorProb {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) : ℝ :=
  (∑' enc : Fin M → α, (PMF.pi (fun _ : Fin M ↦ P)) enc *
    ENNReal.ofReal (stochErrorProb W q hM enc)).toReal

/-- Definitional unfolding of `ensembleStochErrorProb`. -/
theorem ensembleStochErrorProb_def {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) :
    ensembleStochErrorProb hM P W q =
      (∑' enc : Fin M → α, (PMF.pi (fun _ : Fin M ↦ P)) enc *
        ENNReal.ofReal (stochErrorProb W q hM enc)).toReal := by rfl

private lemma exists_mem_support_of_tsum_pmf_le {Ω : Type*} (μ : PMF Ω) (f : Ω → ℝ≥0∞)
    {B : ℝ≥0∞} (hB : (∑' ω : Ω, μ ω * f ω) ≤ B) (hBtop : B ≠ ⊤) :
    ∃ ω ∈ μ.support, f ω ≤ B := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨ω₀, hω₀⟩ := μ.support_nonempty
  have hμ₀ : μ ω₀ ≠ 0 := hω₀
  have hμtop : μ ω₀ ≠ ⊤ := μ.apply_ne_top ω₀
  have hlt₀ : μ ω₀ * B < μ ω₀ * f ω₀ := ENNReal.mul_lt_mul_right hμ₀ hμtop (hnot ω₀ hω₀)
  have hsplit_eq : ∀ g : Ω → ℝ≥0∞,
      (∑' ω : Ω, g ω) = g ω₀ + ∑' ω : Ω, if ω = ω₀ then 0 else g ω := fun g ↦ by
    have hpt : ∀ ω : Ω, g ω = (if ω = ω₀ then g ω₀ else 0) + (if ω = ω₀ then 0 else g ω) :=
      fun ω ↦ by by_cases h : ω = ω₀ <;> simp [h]
    calc (∑' ω : Ω, g ω)
        = ∑' ω : Ω, ((if ω = ω₀ then g ω₀ else 0) + (if ω = ω₀ then 0 else g ω)) :=
          tsum_congr hpt
      _ = (∑' ω : Ω, if ω = ω₀ then g ω₀ else 0) + ∑' ω : Ω, if ω = ω₀ then 0 else g ω :=
          tsum_add
      _ = g ω₀ + ∑' ω : Ω, if ω = ω₀ then 0 else g ω := by simp
  have hrest_le : (∑' ω : Ω, if ω = ω₀ then 0 else μ ω * B) ≤
      ∑' ω : Ω, if ω = ω₀ then 0 else μ ω * f ω := by
    refine tsum_le_tsum fun ω ↦ ?_
    split_ifs with h
    · exact le_rfl
    · by_cases hμ : μ ω = 0
      · simp [hμ]
      · exact mul_le_mul_of_nonneg_left (hnot ω ((PMF.mem_support_iff μ ω).mpr hμ)).le zero_le
  have hsumB : (∑' ω : Ω, μ ω * B) = B := by
    rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have hrest_top : (∑' ω : Ω, if ω = ω₀ then 0 else μ ω * B) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hBtop ?_
    calc (∑' ω : Ω, if ω = ω₀ then 0 else μ ω * B)
        ≤ ∑' ω : Ω, μ ω * B := tsum_le_tsum fun ω ↦ by split_ifs <;> simp
      _ = B := hsumB
  have hlt : B < ∑' ω : Ω, μ ω * f ω := by
    calc B = ∑' ω : Ω, μ ω * B := hsumB.symm
      _ = μ ω₀ * B + ∑' ω : Ω, if ω = ω₀ then 0 else μ ω * B := hsplit_eq _
      _ < μ ω₀ * f ω₀ + ∑' ω : Ω, if ω = ω₀ then 0 else μ ω * B :=
          ENNReal.add_lt_add_right hrest_top hlt₀
      _ ≤ μ ω₀ * f ω₀ + ∑' ω : Ω, if ω = ω₀ then 0 else μ ω * f ω :=
          add_le_add le_rfl hrest_le
      _ = ∑' ω : Ω, μ ω * f ω := (hsplit_eq (fun ω ↦ μ ω * f ω)).symm
  exact not_lt_of_ge hB hlt

private lemma exists_code_rcu_s_raw_ensemble {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let bound : ℝ := (∑' z : α × β, channelJointPMF P W z *
      if q z.1 z.2 = 0 then 1 else
        min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
          tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)).toReal
    ensembleStochErrorProb hM P W q ≤ bound ∧
      ∃ enc : Fin M → α, (∀ m : Fin M, enc m ∈ P.support) ∧
        stochErrorProb W q hM enc ≤ bound := by
  let μ : PMF (Fin M → α) := PMF.pi (fun _ : Fin M ↦ P)
  let errE : (Fin M → α) → ℝ≥0∞ := fun enc ↦
    (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)
  let bound : ℝ≥0∞ := ∑' z : α × β, channelJointPMF P W z *
    if q z.1 z.2 = 0 then 1 else
      min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
        tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)
  have hbound_le : bound ≤ 1 := by
    refine (tsum_le_tsum fun z ↦ ?_).trans_eq (channelJointPMF P W).tsum_coe
    refine mul_le_of_le_one_right zero_le ?_
    split_ifs <;> [exact le_rfl; exact min_le_left 1 _]
  have hbound_top : bound ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hbound_le
  have havg : (∑' enc : Fin M → α, μ enc * errE enc) ≤ bound := by
    have hswap : (∑' enc : Fin M → α, μ enc * errE enc) =
        (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' enc : Fin M → α,
          μ enc * ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y) := by
      simp_rw [errE, mul_left_comm (μ _), Finset.mul_sum,
        Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable),
        ENNReal.tsum_mul_left]
    rw [hswap]
    have hm_bound : ∀ m : Fin M,
        (∑' enc : Fin M → α,
          μ enc * ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)) ≤ bound := fun m ↦ by
      let e := Equiv.piSplitAt m (fun _ : Fin M ↦ α)
      let ν : PMF ({j : Fin M // j ≠ m} → α) := PMF.pi (fun _ ↦ P)
      rw [← Equiv.tsum_eq e.symm]
      simp only [tsum_prod']
      have hfactor : ∀ (x : α) (r : {j : Fin M // j ≠ m} → α),
          μ (e.symm (x, r)) *
              ∑' y : β, W (e.symm (x, r) m) y * (1 - stochDecoderProb q (e.symm (x, r)) m y) =
            ∑' y : β, (P x * W x y) *
              (ν r * (1 - stochDecoderProb q (e.symm (x, r)) m y)) := fun x r ↦ by
        have hpi : μ (e.symm (x, r)) = P x * ν r := by
          rw [PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ m, PMF.pi_apply]
          have hm : e.symm (x, r) m = x := by simp [e]
          have hr : ∀ j : {j : Fin M // j ≠ m}, e.symm (x, r) j.1 = r j := fun j ↦ by
            simp [e, Equiv.piSplitAt_symm_apply, j.2]
          simp_rw [hm, hr]
        have hm : e.symm (x, r) m = x := by simp [e]
        rw [hpi, hm, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y ↦ by ring
      simp_rw [hfactor]
      have hsum_r : ∀ x : α,
          (∑' r : {j : Fin M // j ≠ m} → α, ∑' y : β,
            (P x * W x y) * (ν r * (1 - stochDecoderProb q (e.symm (x, r)) m y))) ≤
            ∑' y : β, (P x * W x y) *
              if q x y = 0 then 1 else
                min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
                  tiltedMismatchDenom P q s y) / (q x y : ℝ≥0∞) ^ s) := fun x ↦ by
        rw [tsum_comm]
        refine tsum_le_tsum fun y ↦ ?_
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hqxy : q x y = 0
        · simp only [hqxy, ↓reduceIte]
          have h1 : ∀ r, ν r * (1 - stochDecoderProb q (e.symm (x, r)) m y) ≤ ν r := fun r ↦
            mul_le_of_le_one_right zero_le tsub_le_self
          exact (tsum_le_tsum h1).trans_eq ν.tsum_coe
        · simp only [hqxy, ↓reduceIte]
          have hr_bound : ∀ r : {j : Fin M // j ≠ m} → α,
              1 - stochDecoderProb q (e.symm (x, r)) m y ≤
                min 1 ((∑ j : {j : Fin M // j ≠ m}, (q (r j) y : ℝ≥0∞) ^ s) /
                  (q x y : ℝ≥0∞) ^ s) := fun r ↦ by
            have hm : e.symm (x, r) m = x := by simp [e]
            have hr : ∀ j : {j : Fin M // j ≠ m}, e.symm (x, r) j.1 = r j := fun j ↦ by
              simp [e, Equiv.piSplitAt_symm_apply, j.2]
            simpa [hm, hr, hqxy] using one_sub_stochDecoderProb_le q (e.symm (x, r)) m y hs0 hs1
          refine (tsum_le_tsum fun r ↦ mul_le_mul_of_nonneg_left (hr_bound r) zero_le).trans ?_
          refine le_min ?_ ?_
          · exact (tsum_le_tsum fun r ↦ mul_le_of_le_one_right zero_le (min_le_left 1 _)).trans_eq
              ν.tsum_coe
          · refine (tsum_le_tsum fun r ↦
                mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le).trans ?_
            simp_rw [← mul_div_assoc, div_eq_mul_inv, ENNReal.tsum_mul_right, Finset.mul_sum]
            rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), ← div_eq_mul_inv]
            have hcoord : ∀ j : {j : Fin M // j ≠ m},
                (∑' r : {j : Fin M // j ≠ m} → α, ν r * (q (r j) y : ℝ≥0∞) ^ s) =
                  tiltedMismatchDenom P q s y := fun j ↦ by
              rw [tiltedMismatchDenom_def]
              exact tsum_pmf_pi_eval P j (fun x' ↦ (q x' y : ℝ≥0∞) ^ s)
            simp_rw [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard : ((Fintype.card {j : Fin M // j ≠ m} : ℕ) : ℝ≥0∞) =
                (M : ℝ≥0∞) - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
              have hM1 : (M : ℝ≥0∞) = ((M - 1 : ℕ) : ℝ≥0∞) + 1 := by
                have hnat : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
                conv_lhs => rw [hnat, Nat.cast_add, Nat.cast_one]
              conv_rhs => rw [hM1, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
            rw [hcard]
            refine ENNReal.div_le_div_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
            have hs_le1 : ENNReal.ofReal s ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hs1
            exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hs0).ne')
              (Or.inl ENNReal.ofReal_ne_top)).mpr
              (mul_le_of_le_one_right zero_le hs_le1)
      refine (tsum_le_tsum hsum_r).trans_eq ?_
      dsimp only [bound]
      rw [tsum_prod']
      exact tsum_congr fun x ↦ tsum_congr fun y ↦ by rw [channelJointPMF_apply]
    calc (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' enc : Fin M → α,
            μ enc * ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)
        ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, bound :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hm_bound m) zero_le
      _ = bound := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)]
  have hens : ensembleStochErrorProb hM P W q ≤ bound.toReal := by
    rw [ensembleStochErrorProb_def]
    have havg' : (∑' enc : Fin M → α, μ enc * ENNReal.ofReal (stochErrorProb W q hM enc)) ≤
        bound := by
      have hpt_err : ∀ enc : Fin M → α,
          ENNReal.ofReal (stochErrorProb W q hM enc) = errE enc := fun enc ↦ by
        have herr_le : errE enc ≤ 1 := by
          calc errE enc
              ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, (1 : ℝ≥0∞) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) zero_le
                exact (tsum_le_tsum fun y ↦ mul_le_of_le_one_right zero_le tsub_le_self).trans_eq
                  (W (enc m)).tsum_coe
            _ = 1 := by
                simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne')
                  (ENNReal.natCast_ne_top M)]
        rw [stochErrorProb_eq_tsum W q hM enc,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top herr_le)]
      simpa [μ, hpt_err] using havg
    exact ENNReal.toReal_mono hbound_top havg'
  obtain ⟨enc, henc_mem, henc⟩ := exists_mem_support_of_tsum_pmf_le μ errE havg hbound_top
  have hsupp : ∀ m : Fin M, enc m ∈ P.support := fun m ↦ by
    have hpi : μ enc ≠ 0 := (PMF.mem_support_iff μ enc).mp henc_mem
    have hm : P (enc m) ≠ 0 := by
      intro h0
      apply hpi
      rw [PMF.pi_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ m) h0
    exact (PMF.mem_support_iff P (enc m)).mpr hm
  refine ⟨hens, enc, hsupp, ?_⟩
  rw [stochErrorProb_eq_tsum W q hM enc]
  exact ENNReal.toReal_mono hbound_top henc

private lemma exists_code_rcu_s_raw {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ enc : Fin M → α,
      stochErrorProb W q hM enc ≤
        (∑' z : α × β, channelJointPMF P W z *
          if q z.1 z.2 = 0 then 1 else
            min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
              tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)).toReal :=
  let ⟨_, enc, _, henc⟩ := exists_code_rcu_s_raw_ensemble hM P W q hs0 hs1
  ⟨enc, henc⟩

/-- Random-coding union bound (Eq. (25)) for mismatched stochastic decoding with exponent
parameter `s ∈ (0, 1]`, assuming `q(x, y) ≠ 0` on the joint support `P(x) W(y | x) ≠ 0`. -/
theorem exists_code_rcu_s {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hq : ∀ x y, P x * W x y ≠ 0 → q x y ≠ 0) :
    ∃ enc : Fin M → α,
      stochErrorProb W q hM enc ≤
        (∑' z : α × β, channelJointPMF P W z *
          min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
            tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)).toReal := by
  obtain ⟨enc, henc⟩ := exists_code_rcu_s_raw hM P W q hs0 hs1
  refine ⟨enc, henc.trans_eq (congrArg ENNReal.toReal (tsum_congr fun ⟨x, y⟩ ↦ ?_))⟩
  by_cases hp : P x * W x y = 0
  · simp [channelJointPMF_apply, hp]
  · simp [hq x y hp]

private lemma rcu_bound_le_feinstein {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) {s : ℝ} (hs0 : 0 < s)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑' z : α × β, channelJointPMF P W z *
        if q z.1 z.2 = 0 then 1 else
          min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
            tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)).toReal ≤
      probLe (channelJointPMF P W) (fun z ↦ tiltedMismatchInfoDensity P q s z.1 z.2)
        (Real.log M - Real.log s - Real.log δ) + δ := by
  let r : ℝ := Real.log M - Real.log s - Real.log δ
  let S : Set (α × β) := {z | tiltedMismatchInfoDensity P q s z.1 z.2 ≤ (r : EReal)}
  have hpt : ∀ z : α × β,
      channelJointPMF P W z *
          (if q z.1 z.2 = 0 then 1 else
            min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
              tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)) ≤
        channelJointPMF P W z * ((if z ∈ S then 1 else 0) + ENNReal.ofReal δ) := fun ⟨x, y⟩ ↦ by
    by_cases hpw : P x * W x y = 0
    · simp [channelJointPMF_apply, hpw]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hmem : (x, y) ∈ S
    · simp only [hmem, ↓reduceIte]
      refine le_trans ?_ le_self_add
      split_ifs <;> [exact le_rfl; exact min_le_left 1 _]
    · simp only [hmem, ↓reduceIte, zero_add]
      have hgt : (r : EReal) < tiltedMismatchInfoDensity P q s x y := lt_of_not_ge hmem
      have hq0 : q x y ≠ 0 := by
        intro h0
        simp [tiltedMismatchInfoDensity_def, h0, ENNReal.zero_rpow_of_pos hs0] at hgt
      simp only [hq0, ↓reduceIte]
      refine (min_le_right 1 _).trans ?_
      have hqs0 : (q x y : ℝ≥0∞) ^ s ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq0)) ENNReal.coe_ne_top).ne'
      have hqstop : (q x y : ℝ≥0∞) ^ s ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.coe_ne_top
      have hden_top : tiltedMismatchDenom P q s y ≠ ⊤ := by
        intro ht
        simp [tiltedMismatchInfoDensity_def, ht] at hgt
      have hrat_gt : ENNReal.ofReal (Real.exp r) <
          (q x y : ℝ≥0∞) ^ s / tiltedMismatchDenom P q s y := by
        rw [← EReal.exp_coe, ← EReal.expOrderIso_apply, ← ENNReal.logOrderIso_symm,
          OrderIso.symm_apply_lt, ENNReal.logOrderIso_apply]
        exact hgt
      have hexp_r : ENNReal.ofReal (Real.exp r) =
          (M : ℝ≥0∞) / (ENNReal.ofReal s * ENNReal.ofReal δ) := by
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        have heq : Real.exp r = (M : ℝ) / (s * δ) := by
          dsimp [r]
          rw [Real.exp_sub, Real.exp_sub, Real.exp_log hMpos, Real.exp_log hs0,
            Real.exp_log hδ, div_div]
        rw [heq, ENNReal.ofReal_div_of_pos (mul_pos hs0 hδ), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul hs0.le]
      rw [hexp_r] at hrat_gt
      have hden0 : tiltedMismatchDenom P q s y ≠ 0 := by
        intro h0
        have hp0 : P x ≠ 0 := (mul_ne_zero_iff.mp hpw).1
        have hle : P x * (q x y : ℝ≥0∞) ^ s ≤ tiltedMismatchDenom P q s y := by
          rw [tiltedMismatchDenom_def]
          exact Summable.le_tsum (f := fun x' ↦ P x' * (q x' y : ℝ≥0∞) ^ s)
            CompleteLattice.summable x fun _ _ ↦ zero_le
        rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
        exact hle.elim hp0 hqs0
      have hspos : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
      have hδpos : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
      have hmul_gt : (M : ℝ≥0∞) * tiltedMismatchDenom P q s y <
          (ENNReal.ofReal s * ENNReal.ofReal δ) * (q x y : ℝ≥0∞) ^ s := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hden_top),
          ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
          ENNReal.div_lt_iff (Or.inl (mul_ne_zero hspos hδpos))
            (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))] at hrat_gt
        simpa [mul_comm] using hrat_gt
      rw [ENNReal.div_le_iff_le_mul (Or.inl hqs0) (Or.inl hqstop)]
      have hMle : (M : ℝ≥0∞) - 1 ≤ (M : ℝ≥0∞) := tsub_le_self
      have hstep : (((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) * tiltedMismatchDenom P q s y ≤
          ((M : ℝ≥0∞) * tiltedMismatchDenom P q s y) / ENNReal.ofReal s := by
        rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
        exact ENNReal.div_le_div_right (mul_le_mul_of_nonneg_right hMle zero_le) _
      refine hstep.trans ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hspos) (Or.inl ENNReal.ofReal_ne_top)]
      calc (M : ℝ≥0∞) * tiltedMismatchDenom P q s y
          ≤ (ENNReal.ofReal s * ENNReal.ofReal δ) * (q x y : ℝ≥0∞) ^ s := hmul_gt.le
        _ = (ENNReal.ofReal δ * (q x y : ℝ≥0∞) ^ s) * ENNReal.ofReal s := by ring
  have hsum : (∑' z : α × β, channelJointPMF P W z *
        if q z.1 z.2 = 0 then 1 else
          min 1 (((((M : ℝ≥0∞) - 1) / ENNReal.ofReal s) *
            tiltedMismatchDenom P q s z.2) / (q z.1 z.2 : ℝ≥0∞) ^ s)) ≤
      (channelJointPMF P W).toOuterMeasure S + ENNReal.ofReal δ := by
    refine (tsum_le_tsum hpt).trans_eq ?_
    simp_rw [mul_add, tsum_add,
      ENNReal.tsum_mul_right, (channelJointPMF P W).tsum_coe, one_mul]
    congr 1
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]
  have htop_sum : (channelJointPMF P W).toOuterMeasure S + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨pmf_outer_ne_top _ S, ENNReal.ofReal_ne_top⟩
  refine (ENNReal.toReal_mono htop_sum hsum).trans_eq ?_
  rw [ENNReal.toReal_add (pmf_outer_ne_top _ S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le, probLe_def]

/-- Ensemble-average and support-restricted one-shot `s`-tilted Feinstein bound. -/
theorem exists_code_feinstein_s_ensemble {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let rhs : ℝ := probLe (channelJointPMF P W)
      (fun z ↦ tiltedMismatchInfoDensity P q s z.1 z.2)
      (Real.log M - Real.log s - Real.log δ) + δ
    ensembleStochErrorProb hM P W q ≤ rhs ∧
      ∃ enc : Fin M → α, (∀ m : Fin M, enc m ∈ P.support) ∧
        stochErrorProb W q hM enc ≤ rhs := by
  obtain ⟨hens, enc, hsupp, henc⟩ := exists_code_rcu_s_raw_ensemble hM P W q hs0 hs1
  have hfein := rcu_bound_le_feinstein hM P W q hs0 hδ
  exact ⟨hens.trans hfein, enc, hsupp, henc.trans hfein⟩

/-- Unconditional one-shot `s`-tilted Feinstein bound (Eq. (27)) for arbitrary
channels and decoding metrics (`0 < s ≤ 1`, `0 < δ`). -/
theorem exists_code_feinstein_s {α β : Type*} {M : ℕ} (hM : 0 < M) (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ enc : Fin M → α,
      stochErrorProb W q hM enc ≤
        probLe (channelJointPMF P W) (fun z ↦ tiltedMismatchInfoDensity P q s z.1 z.2)
          (Real.log M - Real.log s - Real.log δ) + δ :=
  let ⟨_, enc, _, henc⟩ := exists_code_feinstein_s_ensemble hM P W q hs0 hs1 hδ
  ⟨enc, henc⟩

/-- `n`-letter `s`-tilted Feinstein ensemble and support-restricted achievability bound with
`δ = exp(-n γ)`. -/
theorem exists_code_feinstein_s_ensemble_seq {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (P : InputDistSeq X) (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {γ : ℝ} (_hγ : 0 < γ) :
    let rhs : ℝ := probLe (channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s n)
      (codeRate n M - (n : ℝ)⁻¹ * Real.log s + γ) + Real.exp (-(n : ℝ) * γ)
    ensembleStochErrorProb hM (P n) (W n) (q n) ≤ rhs ∧
      ∃ C : StochasticCode X n M, (∀ m : Fin M, C.encoder m ∈ (P n).support) ∧
        stochErrorProb (W n) (q n) hM C.encoder ≤ rhs := by
  obtain ⟨hens, enc, hsupp, henc⟩ := exists_code_feinstein_s_ensemble hM (P n) (W n) (q n)
    hs0 hs1 (Real.exp_pos (-(n : ℝ) * γ))
  have hrhs_eq :
      probLe (channelJointPMF (P n) (W n))
          (fun z ↦ tiltedMismatchInfoDensity (P n) (q n) s z.1 z.2)
          (Real.log M - Real.log s - Real.log (Real.exp (-(n : ℝ) * γ))) +
        Real.exp (-(n : ℝ) * γ) =
      probLe (channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s n)
        (codeRate n M - (n : ℝ)⁻¹ * Real.log s + γ) + Real.exp (-(n : ℝ) * γ) := by
    congr 1
    rw [probLe_def, probLe_def]
    refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun z ↦ ?_))
    simp only [Set.mem_ofPred_eq, normTiltedMismatchDensity_def, inv_nat_mul_le_coe_iff hn]
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hthr : (n : ℝ) * (codeRate n M - (n : ℝ)⁻¹ * Real.log s + γ) =
        Real.log M - Real.log s - Real.log (Real.exp (-(n : ℝ) * γ)) := by
      rw [codeRate_def, Real.log_exp]
      field_simp
      ring
    rw [hthr]
  exact ⟨hens.trans_eq hrhs_eq, ⟨enc⟩, hsupp, henc.trans_eq hrhs_eq⟩

/-- `n`-letter `s`-tilted Feinstein achievability bound (Eq. (27)) with
`δ = exp(-n γ)`. -/
theorem exists_code_feinstein_s_seq {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (P : InputDistSeq X) (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : StochasticCode X n M,
      stochErrorProb (W n) (q n) hM C.encoder ≤
        probLe (channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P s n)
          (codeRate n M - (n : ℝ)⁻¹ * Real.log s + γ) + Real.exp (-(n : ℝ) * γ) :=
  let ⟨_, C, _, hC⟩ := exists_code_feinstein_s_ensemble_seq hn hM P W q hs0 hs1 hγ
  ⟨C, hC⟩

/-- Ensemble-average and support-restricted Feinstein random-coding bound at `s = 1`. -/
theorem exists_code_pe_achiev_ensemble {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (P : InputDistSeq X) (W : ChannelSeq X Y) (q : MetricSeq X Y) {γ : ℝ} (hγ : 0 < γ) :
    let rhs : ℝ := probLe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n)
      (codeRate n M + γ) + Real.exp (-(n : ℝ) * γ)
    ensembleStochErrorProb hM (P n) (W n) (q n) ≤ rhs ∧
      ∃ C : StochasticCode X n M, (∀ m : Fin M, C.encoder m ∈ (P n).support) ∧
        stochErrorProb (W n) (q n) hM C.encoder ≤ rhs := by
  obtain ⟨hens, C, hsupp, hC⟩ := exists_code_feinstein_s_ensemble_seq hn hM P W q zero_lt_one
    le_rfl hγ
  have hnorm : normTiltedMismatchDensity q P 1 n = normMismatchDensity q P n :=
    funext fun z ↦ normTiltedMismatchDensity_one q P n z
  have hrhs_eq :
      probLe (channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P 1 n)
          (codeRate n M - (n : ℝ)⁻¹ * Real.log 1 + γ) + Real.exp (-(n : ℝ) * γ) =
        probLe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n)
          (codeRate n M + γ) + Real.exp (-(n : ℝ) * γ) := by
    rw [hnorm, Real.log_one, mul_zero, sub_zero]
  exact ⟨hens.trans_eq hrhs_eq, C, hsupp, hC.trans_eq hrhs_eq⟩

/-- Feinstein-type random-coding achievability bound for mismatched stochastic decoding. -/
theorem exists_code_pe_achiev {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (P : InputDistSeq X) (W : ChannelSeq X Y) (q : MetricSeq X Y) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : StochasticCode X n M,
      stochErrorProb (W n) (q n) hM C.encoder ≤
        probLe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n)
          (codeRate n M + γ) + Real.exp (-(n : ℝ) * γ) :=
  let ⟨_, C, _, hC⟩ := exists_code_pe_achiev_ensemble hn hM P W q hγ
  ⟨C, hC⟩

end TiltedMismatchAchievability

/-! ### Verdú–Han-type mismatched converse (`Th:PeConverse`) -/

section MismatchConverse

/-- One-shot Verdú–Han-type lower bound on the error probability of a fixed stochastic code. -/
theorem pe_converse_oneShot {α β : Type*} {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β) (ξ : ℝ) :
    probLe (channelJointPMF (codebookPMF hM enc) W)
        (fun z ↦ mismatchedInfoDensity (codebookPMF hM enc) q z.1 z.2) ξ -
        Real.exp (ξ - Real.log M) ≤
      stochErrorProb W q hM enc := by
  classical
  let P_C := codebookPMF hM enc
  let μ := channelJointPMF P_C W
  let S : Set (α × β) := {z | mismatchedInfoDensity P_C q z.1 z.2 ≤ (ξ : EReal)}
  have hpc_eq : stochCorrectProb W q hM enc =
      (∑' z : α × β, μ z * ((q z.1 z.2 : ℝ≥0∞) / (stochDecoderDenom q enc z.2 : ℝ≥0∞))).toReal := by
    rw [stochCorrectProb_def]
    congr 1
    have htsum : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y =
        ∑' x : α, P_C x * ∑' y : β, W x y *
          ((q x y : ℝ≥0∞) / (stochDecoderDenom q enc y : ℝ≥0∞)) := by
      symm
      rw [tsum_codebookPMF_mul hM enc]
      simp_rw [stochDecoderProb_def]
    rw [htsum, tsum_prod']
    refine tsum_congr fun x ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    rw [channelJointPMF_apply, mul_assoc]
  have hpt : ∀ z : α × β,
      μ z * ((q z.1 z.2 : ℝ≥0∞) / (stochDecoderDenom q enc z.2 : ℝ≥0∞)) ≤
        μ z * (if z ∈ S then ENNReal.ofReal (Real.exp (ξ - Real.log M)) else 1) := fun ⟨x, y⟩ ↦ by
    by_cases hp0 : P_C x = 0
    · simp [μ, channelJointPMF_apply, hp0]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hmem : (x, y) ∈ S
    · simp only [hmem, ↓reduceIte]
      by_cases hq0 : q x y = 0
      · simp [hq0]
      have hden_eq : (stochDecoderDenom q enc y : ℝ≥0∞) =
          (M : ℝ≥0∞) * mismatchedDenom P_C q y := (mul_mismatchedDenom_codebookPMF hM enc q y).symm
      rw [hden_eq]
      have hmem' : mismatchedInfoDensity P_C q x y ≤ (ξ : EReal) := hmem
      rw [mismatchedInfoDensity_def, ← ENNReal.logOrderIso_apply, ← OrderIso.le_symm_apply,
        ENNReal.logOrderIso_symm, EReal.expOrderIso_apply, EReal.exp_coe] at hmem'
      rw [ennreal_ofReal_exp_sub_log hM, mul_comm (M : ℝ≥0∞), div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top M))
          (Or.inr (Nat.cast_ne_zero.mpr hM.ne')), ← mul_assoc]
      rw [div_eq_mul_inv] at hmem'
      exact mul_le_mul_of_nonneg_right hmem' zero_le
    · simp only [hmem, ↓reduceIte]
      have hex : ∃ m : Fin M, x = enc m := by
        by_contra hnot
        push Not at hnot
        have h0 : P_C x = 0 := by simp [P_C, codebookPMF_apply, hnot]
        exact hp0 h0
      rcases hex with ⟨m, rfl⟩
      simpa [stochDecoderProb_def] using stochDecoderProb_le_one q enc m y
  have hsum : (∑' z : α × β, μ z * ((q z.1 z.2 : ℝ≥0∞) / (stochDecoderDenom q enc z.2 : ℝ≥0∞))) ≤
      ENNReal.ofReal (Real.exp (ξ - Real.log M)) +
        μ.toOuterMeasure {z | (ξ : EReal) < mismatchedInfoDensity P_C q z.1 z.2} := by
    refine (tsum_le_tsum hpt).trans ?_
    have hsplit : ∀ z : α × β,
        μ z * (if z ∈ S then ENNReal.ofReal (Real.exp (ξ - Real.log M)) else 1) ≤
          μ z * ENNReal.ofReal (Real.exp (ξ - Real.log M)) +
            {z | (ξ : EReal) < mismatchedInfoDensity P_C q z.1 z.2}.indicator (⇑μ) z := fun z ↦ by
      by_cases hz : z ∈ S
      · simp [hz]
      · have hz' : z ∈ {w : α × β | (ξ : EReal) < mismatchedInfoDensity P_C q w.1 w.2} :=
          Set.mem_ofPred_eq.mpr (lt_of_not_ge hz)
        simp [hz, Set.indicator_of_mem hz']
    refine (tsum_le_tsum hsplit).trans_eq ?_
    rw [tsum_add, ENNReal.tsum_mul_right,
      μ.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
  have hgt_top := pmf_outer_ne_top μ {z | (ξ : EReal) < mismatchedInfoDensity P_C q z.1 z.2}
  have hpc_le : stochCorrectProb W q hM enc ≤
      Real.exp (ξ - Real.log M) +
        probGt μ (fun z ↦ mismatchedInfoDensity P_C q z.1 z.2) ξ := by
    rw [hpc_eq, probGt_def]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hgt_top⟩)
      hsum).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hgt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [stochErrorProb_def]
  linarith [probLe_add_probGt μ (fun z ↦ mismatchedInfoDensity P_C q z.1 z.2) ξ]

/-- Verdú–Han-type lower bound on the error probability of a fixed `(n, M)` code under mismatched
stochastic likelihood decoding. -/
theorem pe_converse {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (C : StochasticCode X n M) (W : ChannelSeq X Y) (q : MetricSeq X Y) {γ : ℝ} (_hγ : 0 < γ) :
    probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          mismatchedInfoDensity (codebookPMF hM C.encoder) (q n) z.1 z.2)
        (codeRate n M - γ) - Real.exp (-(n : ℝ) * γ) ≤
      stochErrorProb (W n) (q n) hM C.encoder := by
  have h1 := pe_converse_oneShot hM C.encoder (W n) (q n) ((n : ℝ) * (codeRate n M - γ))
  refine le_trans ?_ h1
  have hprob : probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          mismatchedInfoDensity (codebookPMF hM C.encoder) (q n) z.1 z.2)
        (codeRate n M - γ) =
      probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ mismatchedInfoDensity (codebookPMF hM C.encoder) (q n) z.1 z.2)
        ((n : ℝ) * (codeRate n M - γ)) := by
    rw [probLe_def, probLe_def]
    refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun z ↦ ?_))
    exact inv_nat_mul_le_coe_iff hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hexp : (n : ℝ) * (codeRate n M - γ) - Real.log M = -(n : ℝ) * γ := by
    rw [codeRate_def]
    field_simp
    ring
  rw [hprob, hexp]

/-- `normMismatchDensity` variant of `pe_converse` for any `InputDistSeq` agreeing with the
codebook distribution at blocklength `n`. -/
theorem pe_converse_of_eq {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (C : StochasticCode X n M) (W : ChannelSeq X Y) (q : MetricSeq X Y)
    (P : InputDistSeq X) (hPn : P n = codebookPMF hM C.encoder) {γ : ℝ} (hγ : 0 < γ) :
    probLe (channelJointPMF (P n) (W n)) (normMismatchDensity q P n) (codeRate n M - γ) -
        Real.exp (-(n : ℝ) * γ) ≤
      stochErrorProb (W n) (q n) hM C.encoder := by
  have h1 := pe_converse hn hM C W q hγ
  have hnorm : normMismatchDensity q P n =
      fun z ↦ ((n : ℝ)⁻¹ : EReal) *
        mismatchedInfoDensity (codebookPMF hM C.encoder) (q n) z.1 z.2 := by
    funext z
    rw [normMismatchDensity_def, hPn]
  rwa [hPn, hnorm]

end MismatchConverse

/-! ### Deterministic matched achievability and Verdú–Han converse (Section 3, Observation 1) -/

section DeterministicMatchedBounds

/-- Feinstein-type achievability bound for deterministic maximum-likelihood decoding over a
single-shot `n`-letter channel `W` (`Sec. 3 Obs. 1`). -/
theorem exists_det_code_feinstein {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (P : PMF (Fin n → X)) (W : DiscreteChannel (Fin n → X) (Fin n → Y)) {γ : ℝ} (_hγ : 0 < γ) :
    ∃ (C : StochasticCode X n M) (dec : (Fin n → Y) → Fin M),
      detErrorProb W hM C.encoder dec ≤
        probLe (channelJointPMF P W)
          (fun z ↦ ((n : ℝ)⁻¹ : EReal) * matchedInfoDensity P W z.1 z.2)
          (codeRate n M + γ) + Real.exp (-(n : ℝ) * γ) := by
  obtain ⟨enc, henc⟩ := exists_code_feinstein_s hM P W (matchedMetric W) zero_lt_one le_rfl
    (Real.exp_pos (-(n : ℝ) * γ))
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let dec : (Fin n → Y) → Fin M := fun y ↦
    (Finset.exists_max_image Finset.univ (fun m : Fin M ↦ W (enc m) y) Finset.univ_nonempty).choose
  have hdec : ∀ y (m : Fin M), W (enc m) y ≤ W (enc (dec y)) y := fun y m ↦
    (Finset.exists_max_image Finset.univ (fun m' : Fin M ↦ W (enc m') y)
      Finset.univ_nonempty).choose_spec.2 m (Finset.mem_univ m)
  have hdet_le_stoch : detErrorProb W hM enc dec ≤ stochErrorProb W (matchedMetric W) hM enc := by
    rw [detErrorProb_def, stochErrorProb_def, stochCorrectProb_def]
    have henn : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : Fin n → Y,
          W (enc m) y * stochDecoderProb (matchedMetric W) enc m y ≤
        (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : Fin n → Y,
          if dec y = m then W (enc m) y else 0 := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable),
        ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      refine tsum_le_tsum fun y ↦ ?_
      have hrhs : (∑ m : Fin M, if dec y = m then W (enc m) y else 0) = W (enc (dec y)) y := by
        simp
      rw [hrhs]
      calc ∑ m : Fin M, W (enc m) y * stochDecoderProb (matchedMetric W) enc m y
          ≤ ∑ m : Fin M, W (enc (dec y)) y * stochDecoderProb (matchedMetric W) enc m y :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hdec y m) zero_le
        _ = W (enc (dec y)) y * ∑ m : Fin M, stochDecoderProb (matchedMetric W) enc m y := by
            rw [Finset.mul_sum]
        _ ≤ W (enc (dec y)) y * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [sum_stochDecoderProb]
            split_ifs <;> simp
        _ = W (enc (dec y)) y := mul_one _
    have hdet_top : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : Fin n → Y,
          (if dec y = m then W (enc m) y else 0) ≠ ⊤ := by
      have hle1 : ∀ m : Fin M, ∑' y : Fin n → Y, (if dec y = m then W (enc m) y else 0) ≤ 1 :=
        fun m ↦ (tsum_le_tsum fun y ↦ by split_ifs <;> simp).trans_eq (W (enc m)).tsum_coe
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : Fin n → Y, (if dec y = m then W (enc m) y else 0)
          ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, (1 : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hle1 m) zero_le
        _ = 1 := by
            simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)]
    linarith [ENNReal.toReal_mono hdet_top henn]
  refine ⟨⟨enc⟩, dec, hdet_le_stoch.trans (henc.trans_eq ?_)⟩
  congr 1
  rw [probLe_def, probLe_def]
  refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun z ↦ ?_))
  simp only [Set.mem_ofPred_eq, tiltedMismatchInfoDensity_one, mismatchedInfoDensity_matchedMetric,
    inv_nat_mul_le_coe_iff hn]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hthr : Real.log M - Real.log 1 - Real.log (Real.exp (-(n : ℝ) * γ)) =
      (n : ℝ) * (codeRate n M + γ) := by
    rw [Real.log_one, sub_zero, Real.log_exp, codeRate_def]
    field_simp
    ring
  rw [hthr]

private lemma det_pe_converse_oneShot {α β : Type*} {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (dec : β → Fin M) (W : DiscreteChannel α β) (ξ : ℝ) :
    probLe (channelJointPMF (codebookPMF hM enc) W)
        (fun z ↦ matchedInfoDensity (codebookPMF hM enc) W z.1 z.2) ξ -
        Real.exp (ξ - Real.log M) ≤
      detErrorProb W hM enc dec := by
  classical
  let P_C := codebookPMF hM enc
  let μ := channelJointPMF P_C W
  let PY := channelOutputPMF P_C W
  let S : Set (α × β) := {z | matchedInfoDensity P_C W z.1 z.2 ≤ (ξ : EReal)}
  have hinv_le : ∀ m : Fin M, (M : ℝ≥0∞)⁻¹ ≤ P_C (enc m) := fun m ↦ by
    dsimp only [P_C]
    rw [codebookPMF_apply]
    exact Finset.single_le_sum (f := fun m' ↦ if enc m = enc m' then (M : ℝ≥0∞)⁻¹ else 0)
      (fun _ _ ↦ zero_le) (Finset.mem_univ m) |>.trans_eq' (by simp)
  have hdet_eq : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, (if dec y = m then W (enc m) y else 0) =
      (M : ℝ≥0∞)⁻¹ * ∑' y : β, W (enc (dec y)) y := by
    congr 1
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    exact tsum_congr fun y ↦ by simp
  have hsplit : (M : ℝ≥0∞)⁻¹ * ∑' y : β, W (enc (dec y)) y ≤
      ENNReal.ofReal (Real.exp (ξ - Real.log M)) +
        μ.toOuterMeasure {z | (ξ : EReal) < matchedInfoDensity P_C W z.1 z.2} := by
    have hpt : ∀ y : β,
        (M : ℝ≥0∞)⁻¹ * W (enc (dec y)) y ≤
          (M : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp ξ) * PY y) +
            {z | (ξ : EReal) < matchedInfoDensity P_C W z.1 z.2}.indicator (⇑μ)
              (enc (dec y), y) := fun y ↦ by
      by_cases hmem : (enc (dec y), y) ∈ S
      · refine le_trans ?_ le_self_add
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hm0 : P_C (enc (dec y)) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top M))
            (hinv_le (dec y)))
        by_cases hpy0 : PY y = 0
        · have hle : P_C (enc (dec y)) * W (enc (dec y)) y ≤ PY y := by
            dsimp only [PY]
            rw [channelOutputPMF_def, PMF.bind_apply]
            exact Summable.le_tsum (f := fun x' ↦ P_C x' * W x' y)
              CompleteLattice.summable (enc (dec y)) fun _ _ ↦ zero_le
          rw [hpy0, nonpos_iff_eq_zero, mul_eq_zero] at hle
          simp [hle.resolve_left hm0]
        · have hpytop : PY y ≠ ⊤ := PY.apply_ne_top y
          have hmem' : matchedInfoDensity P_C W (enc (dec y)) y ≤ (ξ : EReal) := hmem
          rw [matchedInfoDensity_def, ← ENNReal.logOrderIso_apply, ← OrderIso.le_symm_apply,
            ENNReal.logOrderIso_symm, EReal.expOrderIso_apply, EReal.exp_coe] at hmem'
          exact (ENNReal.div_le_iff_le_mul (Or.inl hpy0) (Or.inl hpytop)).mp hmem'
      · refine le_trans ?_ le_add_self
        have hgt : (enc (dec y), y) ∈
            {z : α × β | (ξ : EReal) < matchedInfoDensity P_C W z.1 z.2} :=
          Set.mem_ofPred_eq.mpr (lt_of_not_ge hmem)
        dsimp only [μ]
        rw [Set.indicator_of_mem hgt, channelJointPMF_apply]
        calc (M : ℝ≥0∞)⁻¹ * W (enc (dec y)) y
            = ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * W (enc (dec y)) y) := by
                rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne')
                  (ENNReal.natCast_ne_top M), one_mul]
          _ ≤ (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) * (P_C (enc (dec y)) * W (enc (dec y)) y) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hinv_le (dec y)) zero_le) zero_le
          _ = P_C (enc (dec y)) * W (enc (dec y)) y := by
              rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne')
                (ENNReal.natCast_ne_top M), one_mul]
    rw [← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum hpt).trans ?_
    rw [tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, PY.tsum_coe, mul_one,
      ← ENNReal.div_eq_inv_mul, ← ennreal_ofReal_exp_sub_log hM]
    refine add_le_add le_rfl ?_
    rw [PMF.toOuterMeasure_apply]
    exact Summable.tsum_le_tsum_of_inj (fun y ↦ (enc (dec y), y))
      (fun y₁ y₂ hy ↦ (Prod.ext_iff.mp hy).2) (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
      CompleteLattice.summable CompleteLattice.summable
  have hgt_top := pmf_outer_ne_top μ {z | (ξ : EReal) < matchedInfoDensity P_C W z.1 z.2}
  have hdet_corr : ((M : ℝ≥0∞)⁻¹ *
        ∑ m : Fin M, ∑' y : β, if dec y = m then W (enc m) y else 0).toReal ≤
      Real.exp (ξ - Real.log M) +
        probGt μ (fun z ↦ matchedInfoDensity P_C W z.1 z.2) ξ := by
    rw [hdet_eq, probGt_def]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hgt_top⟩)
      hsplit).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hgt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [detErrorProb_def]
  linarith [probLe_add_probGt μ (fun z ↦ matchedInfoDensity P_C W z.1 z.2) ξ]

/-- Verdú–Han converse lower bound for arbitrary deterministic decoders on `(W n)`
(`Sec. 3 Obs. 1`). -/
theorem det_pe_converse {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (C : StochasticCode X n M) (dec : (Fin n → Y) → Fin M) (W : ChannelSeq X Y)
    {γ : ℝ} (_hγ : 0 < γ) :
    probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          matchedInfoDensity (codebookPMF hM C.encoder) (W n) z.1 z.2)
        (codeRate n M - γ) - Real.exp (-(n : ℝ) * γ) ≤
      detErrorProb (W n) hM C.encoder dec := by
  have h1 := det_pe_converse_oneShot hM C.encoder dec (W n) ((n : ℝ) * (codeRate n M - γ))
  refine le_trans ?_ h1
  have hprob : probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ ((n : ℝ)⁻¹ : EReal) *
          matchedInfoDensity (codebookPMF hM C.encoder) (W n) z.1 z.2)
        (codeRate n M - γ) =
      probLe (channelJointPMF (codebookPMF hM C.encoder) (W n))
        (fun z ↦ matchedInfoDensity (codebookPMF hM C.encoder) (W n) z.1 z.2)
        ((n : ℝ) * (codeRate n M - γ)) := by
    rw [probLe_def, probLe_def]
    refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun z ↦ ?_))
    exact inv_nat_mul_le_coe_iff hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hexp : (n : ℝ) * (codeRate n M - γ) - Real.log M = -(n : ℝ) * γ := by
    rw [codeRate_def]
    field_simp
    ring
  rw [hprob, hexp]

/-- `normMatchedDensity` variant of `det_pe_converse` for any `InputDistSeq` agreeing with the
codebook distribution at blocklength `n`. -/
theorem det_pe_converse_of_eq {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (hM : 0 < M)
    (C : StochasticCode X n M) (dec : (Fin n → Y) → Fin M) (W : ChannelSeq X Y)
    (P : InputDistSeq X) (hPn : P n = codebookPMF hM C.encoder) {γ : ℝ} (hγ : 0 < γ) :
    probLe (channelJointPMF (P n) (W n)) (normMatchedDensity W P n) (codeRate n M - γ) -
        Real.exp (-(n : ℝ) * γ) ≤
      detErrorProb (W n) hM C.encoder dec := by
  have h1 := det_pe_converse hn hM C dec W hγ
  have hnorm : normMatchedDensity W P n =
      fun z ↦ ((n : ℝ)⁻¹ : EReal) *
        matchedInfoDensity (codebookPMF hM C.encoder) (W n) z.1 z.2 := by
    funext z
    rw [normMatchedDensity_def, hPn]
  rwa [hPn, hnorm]

end DeterministicMatchedBounds

end Papers.arxiv_2604_17964
