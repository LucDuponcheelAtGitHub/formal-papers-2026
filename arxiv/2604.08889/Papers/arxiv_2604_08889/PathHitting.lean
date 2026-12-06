module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.HuntHypothesis
public import PaperLib.Probability.LevyProcess.ResolventDensity
public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import PaperLib.Probability.LevyProcess.TwoSidedExit

import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.LevyProcess.ReflectedScaleExit

/-!
# Overshoot Factorization and Two-Sided Exit Representation

Supporting path-decomposition infrastructure for Angtuncio Hernández and Peralta,
*Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational
Jumps* (`arXiv:2604.08889v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.downCrossingOvershoot`,
  `Papers.arxiv_2604_08889.hitting_factor_overshoot`: overshoot below `-x` at the first strict
  downcrossing and the strong-Markov overshoot factorization (`eq:hitting_factor`).
* `Papers.arxiv_2604_08889.integral_exp_neg_firstUpCrossing_zero`,
  `Papers.arxiv_2604_08889.integral_exp_neg_firstUpCrossing_eq_of_nonneg`: unified upward
  first-passage Laplace transform on `[0, ∞)`.
* `Papers.arxiv_2604_08889.ivanovs_identity_overshoot_of_pos`,
  `Papers.arxiv_2604_08889.measurable_twoStage_firstHitting`,
  `Papers.arxiv_2604_08889.ae_firstUpCrossing_overshoot_zero_eq_zero`: overshoot representation of
  Ivanovs's identity (`q > 0`, `x ≥ 0`), measurability of the two-stage hitting time, and
  almost sure vanishing of `τ^+_0` on `{Z = 0}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal NNRat ProbabilityTheory Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. Strong-Markov Overshoot Factorization -/

section OvershootFactorization

/-- Overshoot `Z = -x - L_{τ^-_{-x}}` below level `-x` at the first strict downcrossing time. -/
def downCrossingOvershoot {Ω : Type*} (L : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  -x - L ((firstDownCrossing (L · ω) (-x)).toReal) ω

theorem downCrossingOvershoot_def {Ω : Type*} (L : ℝ → Ω → ℝ) (x : ℝ) :
    downCrossingOvershoot L x = fun ω ↦ -x - L ((firstDownCrossing (L · ω) (-x)).toReal) ω := by
  rfl

@[simp, grind =]
theorem downCrossingOvershoot_apply {Ω : Type*} (L : ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    downCrossingOvershoot L x ω = -x - L ((firstDownCrossing (L · ω) (-x)).toReal) ω := by
  rfl

/-- For a càdlàg path whose first strict downcrossing of `-x` is finite, the overshoot is
nonnegative (`0 ≤ Z`). -/
theorem downCrossingOvershoot_nonneg {Ω : Type*} {L : ℝ → Ω → ℝ} {x : ℝ} {ω : Ω}
    (hcad : IsCadlag (fun s : ℝ≥0 ↦ L (s : ℝ) ω))
    (hfin : firstDownCrossing (L · ω) (-x) ≠ ⊤) :
    0 ≤ downCrossingOvershoot L x ω := by
  rw [downCrossingOvershoot_apply]
  linarith [eval_firstDownCrossing_le_of_isCadlag hcad hfin]

/-- Measurability of `downCrossingOvershoot L x` for any càdlàg Lévy process `L`. -/
theorem measurable_downCrossingOvershoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (h : IsLevyProcess P L) (x : ℝ) :
    Measurable (downCrossingOvershoot L x) := by
  rw [downCrossingOvershoot_def]
  have hτ : Measurable (fun ω ↦ (firstDownCrossing (L · ω) (-x)).toReal) :=
    (h.measurable_firstDownCrossing (-x)).ennreal_toReal
  have heval : Measurable (fun ω ↦ L ((firstDownCrossing (L · ω) (-x)).toReal) ω) := by
    have hcomp : (fun ω ↦ L ((firstDownCrossing (L · ω) (-x)).toReal) ω) =
        (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) ∘
          (fun ω ↦ (ω, (firstDownCrossing (L · ω) (-x)).toReal)) := by
      ext ω; simp
    exact hcomp ▸ h.measurable_uncurry.comp (measurable_id.prodMk hτ)
  exact measurable_const.sub heval

private abbrev expNegRealLoc (q : ℝ) (t : ℝ≥0∞) : ℝ :=
  ((ENNReal.expNeg (ENNReal.ofReal q * t) : ℝ≥0) : ℝ)

private lemma continuousWithinAt_Ici_cadlag_loc {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici (Real.toNNReal t)) (Real.toNNReal t) :=
    (Ioi_union_left (a := Real.toNNReal t)).symm ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma isCadlag_shift_sub_loc {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsCadlag (fun s : ℝ≥0 ↦ f (t₀ + (s : ℝ)) - f t₀) := by
  refine IsCadlag.sub ⟨fun a ↦ ((hf.isRightContinuous (⟨t₀, ht₀⟩ + a)).comp
    (continuous_const.add continuous_id).continuousWithinAt
    fun _ hb ↦ add_lt_add_right hb _).congr (fun _ _ ↦ rfl) rfl, fun a ↦ ?_⟩ IsCadlag.const
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (⟨t₀, ht₀⟩ + a)
  exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hb ↦ add_lt_add_right hb _⟩)⟩

private def upCrossingQ (a : ℝ) (g : ℚ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℚ≥0) (_ : a < g r), ENNReal.ofReal (r : ℝ)

private lemma upCrossingQ_lt_set (c : ℝ≥0∞) :
    {p : ℝ × (ℚ≥0 → ℝ) | upCrossingQ p.1 p.2 < c} =
      ⋃ r : {r : ℚ≥0 // ENNReal.ofReal (r : ℝ) < c}, {p : ℝ × (ℚ≥0 → ℝ) | p.1 < p.2 r.1} := by
  ext ⟨a, g⟩
  simp only [upCrossingQ, mem_ofPred_eq, iInf_lt_iff, mem_iUnion, exists_prop]
  exact ⟨fun ⟨r, hr, hrc⟩ ↦ ⟨⟨r, hrc⟩, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r.1, hr, r.2⟩⟩

private lemma measurable_upCrossingQ_uncurry :
    Measurable (fun p : ℝ × (ℚ≥0 → ℝ) ↦ upCrossingQ p.1 p.2) :=
  measurable_of_Iio fun c ↦ by
    change MeasurableSet {p : ℝ × (ℚ≥0 → ℝ) | upCrossingQ p.1 p.2 < c}
    rw [upCrossingQ_lt_set]
    exact MeasurableSet.iUnion fun r ↦
      measurableSet_lt measurable_fst ((measurable_pi_apply r.1).comp measurable_snd)

private lemma measurable_upCrossingQ (a : ℝ) : Measurable (upCrossingQ a) :=
  measurable_upCrossingQ_uncurry.comp (measurable_const.prodMk measurable_id)

private lemma upCrossingQ_eq_firstUpCrossing {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (a : ℝ) :
    upCrossingQ a (fun r : ℚ≥0 ↦ f (r : ℝ)) = firstUpCrossing f a := by
  refine le_antisymm (le_sInf fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_) (le_iInf₂ fun r hr ↦ ?_)
  · simp only [mem_ofPred_eq] at ht
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_cadlag_loc hf (NNReal.coe_nonneg t)) (f t - a) (sub_pos.mpr ht)
    obtain ⟨q, htq, hqlt⟩ := exists_rat_btwn
      (lt_min (lt_add_of_pos_right (t : ℝ) (NNReal.coe_pos.mpr hε))
        (lt_add_of_pos_right (t : ℝ) hδ))
    let r : ℚ≥0 := ⟨q, by exact_mod_cast (NNReal.coe_nonneg t).trans htq.le⟩
    have hrq : (r : ℝ) = (q : ℝ) := by simp [r]
    have hd := hc (show (t : ℝ) ≤ (r : ℝ) by linarith) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ (r : ℝ) - t)]
      linarith [hrq, lt_of_lt_of_le hqlt (min_le_right _ _)])
    rw [Real.dist_eq] at hd
    refine (iInf₂_le r (by linarith [(abs_lt.mp hd).1])).trans ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg r), ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.mp (lt_of_lt_of_le (hrq.symm ▸ hqlt) (min_le_left _ _)).le
  · rw [ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg r), firstUpCrossing_apply]
    exact sInf_le ⟨⟨(r : ℝ), NNRat.cast_nonneg r⟩, hr, rfl⟩

/-- At level `0`, every spectrally negative Lévy process with `ψ(θ) = q > 0` (`θ > 0`) satisfies
`𝔼[exp (-q τ_0^+)] = 1` (regularity of `0` for `(0, ∞)`). -/
theorem integral_exp_neg_firstUpCrossing_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    ∫ ω, (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) 0) : ℝ) ∂P = 1 := by
  have := h.isProbabilityMeasure
  have hmeas0 : Measurable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) 0)) :=
    NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp
        (measurable_const.mul (h.isLevyProcess.measurable_firstUpCrossing 0)))
  have hint0 : Integrable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) 0)) P :=
    Integrable.of_bound hmeas0.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hle1 : ∫ ω, expNegRealLoc q (firstUpCrossing (L · ω) 0) ∂P ≤ 1 := by
    calc ∫ ω, expNegRealLoc q (firstUpCrossing (L · ω) 0) ∂P
        ≤ ∫ _, (1 : ℝ) ∂P := integral_mono hint0 (integrable_const 1) fun ω ↦
            NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  have hge1 : 1 ≤ ∫ ω, expNegRealLoc q (firstUpCrossing (L · ω) 0) ∂P := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-θ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ -θ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-θ)
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n ↦ ?_
    set a : ℝ := 1 / ((n : ℝ) + 1)
    have ha : 0 < a := by positivity
    rw [← h.integral_exp_neg_firstUpCrossing_eq hq hθ hψθ ha]
    have hmeasa : Measurable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) a)) :=
      NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp
          (measurable_const.mul (h.isLevyProcess.measurable_firstUpCrossing a)))
    have hinta : Integrable (fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) a)) P :=
      Integrable.of_bound hmeasa.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    exact integral_mono hinta hint0 fun ω ↦
      NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
        (mul_le_mul_right (firstUpCrossing_mono_level (L · ω) ha.le) _))
  exact le_antisymm hle1 hge1

/-- Unified first-upward-passage Laplace transform for all `a ≥ 0`:
`𝔼[exp (-q τ_a^+)] = exp (-θ a)` whenever `ψ θ = q` with `q > 0` and `θ > 0`. -/
theorem integral_exp_neg_firstUpCrossing_eq_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    {q θ a : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (ha : 0 ≤ a) :
    ∫ ω, (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ) ∂P =
      Real.exp (-θ * a) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [mul_zero, Real.exp_zero]
    exact integral_exp_neg_firstUpCrossing_zero h hq hθ hψθ
  · exact h.integral_exp_neg_firstUpCrossing_eq hq hθ hψθ hpos

private lemma measurable_eval_stopping_pre {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (h : IsLevyProcess P L) {τ : Ω → ℝ≥0∞} (hτ : IsRightStoppingTime L τ)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable[levyFiltration L t]
      (fun ω ↦ if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) := by
  let fn (n : ℕ) (ω : Ω) : ℝ :=
    if τ ω < ENNReal.ofReal t then
      L (min t (((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n)) ω
    else 0
  have hfn_meas (n : ℕ) : Measurable[levyFiltration L t] (fn n) := by
    let E (m : ℕ) : Set Ω :=
      {ω | τ ω < ENNReal.ofReal t} ∩
        ({ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)} \
          {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)})
    have hE_meas (m : ℕ) : MeasurableSet[levyFiltration L t] (E m) := by
      have hsub1 : {ω | τ ω < ENNReal.ofReal t} ∩
          {ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)} =
          {ω | τ ω < ENNReal.ofReal (min t (((m : ℝ) + 1) / (2 : ℝ) ^ n))} := by
        ext ω; simp [ENNReal.ofReal_min]
      have hsub2 : {ω | τ ω < ENNReal.ofReal t} ∩
          {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)} =
          {ω | τ ω < ENNReal.ofReal (min t ((m : ℝ) / (2 : ℝ) ^ n))} := by
        ext ω; simp [ENNReal.ofReal_min]
      have hE_eq : E m =
          ({ω | τ ω < ENNReal.ofReal t} ∩
            {ω | τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n)}) \
          ({ω | τ ω < ENNReal.ofReal t} ∩
            {ω | τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n)}) := by
        ext ω; simp only [E, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [hE_eq, hsub1, hsub2]
      exact (levyFiltration_mono L (min_le_left _ _) _ (hτ (le_min ht (by positivity)))).diff
        (levyFiltration_mono L (min_le_left _ _) _ (hτ (le_min ht (by positivity))))
    have hE_floor (m : ℕ) (ω : Ω) (hω : ω ∈ E m) :
        ⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ = m := by
      have hfin : τ ω ≠ ⊤ := (hω.1.trans ENNReal.ofReal_lt_top).ne
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2 : τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n) := hω.2.1
      have h1 : ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n) ≤ τ ω := not_lt.mp hω.2.2
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity),
        lt_div_iff₀ h2pos, mul_comm] at h2
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        div_le_iff₀ h2pos, mul_comm] at h1
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩
    intro U hU
    have hpre : fn n ⁻¹' U =
        ({ω | τ ω < ENNReal.ofReal t}ᶜ ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' U) ∪
          ⋃ m : ℕ, E m ∩ (L (min t (((m : ℝ) + 1) / (2 : ℝ) ^ n)) ⁻¹' U) := by
      ext ω
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
      by_cases hlt : τ ω < ENNReal.ofReal t
      · constructor
        · intro hmem
          right
          let m := ⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊
          have hfin : τ ω ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hm1 : τ ω < ENNReal.ofReal (((m : ℝ) + 1) / (2 : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity),
              lt_div_iff₀ h2pos, mul_comm]
            exact Nat.lt_floor_add_one _
          have hm2 : ¬ τ ω < ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ n) := by
            rw [not_lt, ← ENNReal.ofReal_toReal hfin,
              ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, div_le_iff₀ h2pos, mul_comm]
            exact Nat.floor_le (by positivity)
          exact ⟨m, ⟨hlt, hm1, hm2⟩, by simpa [fn, hlt, m] using hmem⟩
        · rintro (⟨hnlt, _⟩ | ⟨m, hEm, hLm⟩)
          · exact absurd hlt hnlt
          · simpa [fn, hlt, hE_floor m ω hEm] using hLm
      · constructor
        · intro hmem
          left; exact ⟨hlt, by simpa [fn, hlt] using hmem⟩
        · rintro (⟨_, h0⟩ | ⟨m, hEm, _⟩)
          · simpa [fn, hlt] using h0
          · exact absurd hEm.1 hlt
    rw [hpre]
    refine ((hτ ht).compl.inter (measurable_const hU)).union (MeasurableSet.iUnion fun m ↦ ?_)
    exact (hE_meas m).inter
      (measurable_eval_levyFiltration L ⟨le_min ht (by positivity), min_le_left _ _⟩ hU)
  have hlim : Tendsto fn atTop
      (𝓝 fun ω ↦ if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) := by
    refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    by_cases hlt : τ ω < ENNReal.ofReal t
    · simp only [fn, hlt, ↓reduceIte]
      have hfin : τ ω ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
      have hτt : (τ ω).toReal < t :=
        (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq
          (ENNReal.toReal_ofReal ht)
      have hge (n : ℕ) :
          (τ ω).toReal ≤ min t (((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n) :=
        le_min hτt.le ((le_div_iff₀ (by positivity)).mpr
          (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le))
      have hlim_arg :
          Tendsto (fun n : ℕ ↦ min t (((⌊(2 : ℝ) ^ n * (τ ω).toReal⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n))
            atTop (𝓝[Ici (τ ω).toReal] (τ ω).toReal) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hge⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (τ ω).toReal) hge fun n ↦ ?_
        refine (min_le_right _ _).trans ?_
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hfl := div_le_div_of_nonneg_right
          (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ n * (τ ω).toReal)) h2.le
        rw [mul_div_cancel_left₀ _ h2.ne'] at hfl
        rw [add_div, one_div]; linarith
      exact (continuousWithinAt_Ici_cadlag_loc (f := fun r ↦ L r ω) (h.isCadlag ω)
        ENNReal.toReal_nonneg).tendsto.comp hlim_arg
    · simp only [fn, hlt, ↓reduceIte]
      exact tendsto_const_nhds
  let _ : MeasurableSpace Ω := levyFiltration L t
  exact measurable_of_tendsto_metrizable hfn_meas hlim

private lemma isRightStoppingTime_firstDownCrossing_loc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (a : ℝ) :
    IsRightStoppingTime L (fun ω ↦ firstDownCrossing (L · ω) a) := by
  have hEq : (fun ω ↦ firstDownCrossing (L · ω) a) =
      fun ω ↦ firstDownCrossing (fun s ↦ (0 : ℝ) + L s ω) a := by
    ext ω; simp
  exact hEq ▸ hL.isRightStoppingTime_firstDownCrossing 0 a

private lemma hitting_factor_dyadic_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (x : ℝ)
    (n : ℕ) (shift : ℝ) (hshift : 0 ≤ shift) (base : ℝ) (hbase : 0 ≤ base)
    (A : Set Ω) (hA_meas : MeasurableSet A)
    (hA_pre : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurableSet[levyFiltration L t]
      (A ∩ {ω | firstDownCrossing (L · ω) (-x) < ENNReal.ofReal t})) :
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let Φq := laplaceRightInverse ψ q
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
      expNegRealLoc q (τ ω + upCrossingQ
        (base + (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)) (postShiftQ L τ ω)) ∂P =
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
      expNegRealLoc q (τ ω) *
        Real.exp (-Φq * (base + (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n))) ∂P := by
  intro τ Z Φq
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ : ψ Φq = q := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  have hτ_stop : IsRightStoppingTime L τ := isRightStoppingTime_firstDownCrossing_loc hL (-x)
  have hτ_meas : Measurable τ := hτ_stop.measurable hL
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  have hAfin_meas : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) := hA_meas.inter hfin_meas
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have he_meas : Measurable (expNegRealLoc q) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  have hZ_ad (t : ℝ) (ht : 0 ≤ t) :
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then Z ω else 0) := by
    have heq : (fun ω ↦ if τ ω < ENNReal.ofReal t then Z ω else 0) =
        fun ω ↦ (if τ ω < ENNReal.ofReal t then -x else 0) -
          (if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) := by
      ext ω
      by_cases hlt : τ ω < ENNReal.ofReal t
      · simp only [hlt, ↓reduceIte, Z, downCrossingOvershoot_apply, τ]
      · simp only [hlt, ↓reduceIte, sub_self]
    rw [heq]
    exact (measurable_const.ite (hτ_stop ht) measurable_const).sub
      (measurable_eval_stopping_pre hL hτ_stop ht)
  have hτ_ad (t : ℝ) (ht : 0 ≤ t) :
      Measurable[levyFiltration L t] (fun ω ↦ min (τ ω) (ENNReal.ofReal t)) :=
    measurable_of_Iio fun c ↦ by
      change MeasurableSet[levyFiltration L t] {ω | min (τ ω) (ENNReal.ofReal t) < c}
      rcases le_or_gt c (ENNReal.ofReal t) with hct | htc
      · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = {ω | τ ω < c} by
          ext ω; simp only [mem_ofPred_eq, min_lt_iff]
          exact ⟨fun h1 ↦ h1.elim id fun h' ↦ absurd h' (not_lt_of_ge hct), Or.inl⟩,
          ← ENNReal.ofReal_toReal (hct.trans_lt ENNReal.ofReal_lt_top).ne]
        exact levyFiltration_mono L
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hct).trans_eq (ENNReal.toReal_ofReal ht)) _
          (hτ_stop ENNReal.toReal_nonneg)
      · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = univ by
          ext ω; simp [(min_le_right _ _).trans_lt htc]]
        exact MeasurableSet.univ
  let E (m : ℕ) : Set Ω := A ∩ {ω | τ ω ≠ ⊤ ∧ ⌊(2 : ℝ) ^ n * Z ω⌋₊ = m}
  have hE_meas (m : ℕ) : MeasurableSet (E m) :=
    hA_meas.inter (hfin_meas.inter
      ((measurable_const.mul hZ_meas).nat_floor (measurableSet_singleton m)))
  have hE_disj : Pairwise (Disjoint on E) :=
    fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.symm.trans h2.2.2)
  have hE_union : A ∩ {ω | τ ω ≠ ⊤} = ⋃ m : ℕ, E m := by ext ω; simp [E]
  let a (m : ℕ) : ℝ := base + ((m : ℝ) + shift) / (2 : ℝ) ^ n
  have ha_nn (m : ℕ) : 0 ≤ a m := by positivity
  let lhsF : Ω → ℝ := fun ω ↦
    expNegRealLoc q (τ ω + upCrossingQ
      (base + (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)) (postShiftQ L τ ω))
  let rhsF : Ω → ℝ := fun ω ↦
    expNegRealLoc q (τ ω) *
      Real.exp (-Φq * (base + (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)))
  have hlhs_int : Integrable lhsF P := by
    have hm : Measurable lhsF := he_meas.comp (hτ_meas.add
      (measurable_upCrossingQ_uncurry.comp
        ((measurable_const.add (((measurable_from_top.comp
          ((measurable_const.mul hZ_meas).nat_floor)).add_const shift).div_const _)).prodMk
          (hL.measurable_postShiftQ hτ_meas))))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hrhs_int : Integrable rhsF P := by
    have hm : Measurable rhsF := (he_meas.comp hτ_meas).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_const.add (((measurable_from_top.comp
          ((measurable_const.mul hZ_meas).nat_floor)).add_const shift).div_const _))))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have hnn : 0 ≤ base + ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
      exact (mul_le_of_le_one_right (NNReal.coe_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans
        (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))
  rw [hE_union, integral_iUnion hE_meas hE_disj (hE_union ▸ hlhs_int.integrableOn),
    integral_iUnion hE_meas hE_disj (hE_union ▸ hrhs_int.integrableOn)]
  refine tsum_congr fun m ↦ ?_
  let Fm : Ω → ℝ := (E m).indicator (fun ω ↦ expNegRealLoc q (τ ω))
  have hFm_meas : Measurable Fm := (he_meas.comp hτ_meas).indicator (hE_meas m)
  have hFm_nn : ∀ ω, 0 ≤ Fm ω := fun ω ↦ indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) ω
  have hFm_bd : ∀ ω, ‖Fm ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg (hFm_nn ω)]
    exact indicator_le' (fun _ _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      (fun _ _ ↦ zero_le_one) ω
  have hFm_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then Fm ω else 0) := by
    intro t ht
    let Zt : Ω → ℝ := fun ω ↦ if τ ω < ENNReal.ofReal t then Z ω else 0
    let Emt : Set Ω := (A ∩ {ω | τ ω < ENNReal.ofReal t}) ∩ {ω | ⌊(2 : ℝ) ^ n * Zt ω⌋₊ = m}
    have hEmt_meas : MeasurableSet[levyFiltration L t] Emt := by
      let _ : MeasurableSpace Ω := levyFiltration L t
      exact (hA_pre ht).inter
        ((measurable_const.mul (hZ_ad t ht)).nat_floor (measurableSet_singleton m))
    have heq : (fun ω ↦ if τ ω < ENNReal.ofReal t then Fm ω else 0) =
        Emt.indicator (fun ω ↦ expNegRealLoc q (min (τ ω) (ENNReal.ofReal t))) := by
      ext ω
      by_cases hlt : τ ω < ENNReal.ofReal t
      · have hfin : τ ω ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
        by_cases hAω : ω ∈ A
        · by_cases hm : ⌊(2 : ℝ) ^ n * Z ω⌋₊ = m
          · have h1 : ω ∈ E m := ⟨hAω, hfin, hm⟩
            have h2 : ω ∈ Emt := ⟨⟨hAω, hlt⟩, by simpa [Zt, hlt] using hm⟩
            simp [Fm, hlt, indicator_of_mem h1, indicator_of_mem h2, min_eq_left hlt.le]
          · have h1 : ω ∉ E m := fun h' ↦ hm h'.2.2
            have h2 : ω ∉ Emt := fun h' ↦ hm (by simpa [Zt, hlt] using h'.2)
            simp [Fm, hlt, indicator_of_notMem h1, indicator_of_notMem h2]
        · have h1 : ω ∉ E m := fun h' ↦ hAω h'.1
          have h2 : ω ∉ Emt := fun h' ↦ hAω h'.1.1
          simp [Fm, hlt, indicator_of_notMem h1, indicator_of_notMem h2]
      · have h2 : ω ∉ Emt := fun h' ↦ hlt h'.1.2
        simp [hlt, indicator_of_notMem h2]
    rw [heq]
    exact (he_meas.comp (hτ_ad t ht)).indicator hEmt_meas
  have hsm := hL.strongMarkov_integral_mul hτ_stop hFm_meas hFm_nn hFm_bd hFm_ad
    (H := fun g ↦ expNegRealLoc q (upCrossingQ (a m) g))
    (he_meas.comp (measurable_upCrossingQ (a m)))
  have hpost_val : ∫ ω, expNegRealLoc q (upCrossingQ (a m) (fun r : ℚ≥0 ↦ L (r : ℝ) ω)) ∂P =
      Real.exp (-Φq * a m) := by
    have hcongr : (fun ω ↦ expNegRealLoc q (upCrossingQ (a m) (fun r : ℚ≥0 ↦ L (r : ℝ) ω))) =
        fun ω ↦ expNegRealLoc q (firstUpCrossing (L · ω) (a m)) := by
      ext ω; rw [upCrossingQ_eq_firstUpCrossing (f := fun r ↦ L r ω) (hL.isCadlag ω) (a m)]
    rw [hcongr]
    exact integral_exp_neg_firstUpCrossing_eq_of_nonneg h hq hΦ_pos hψΦ (ha_nn m)
  rw [hpost_val] at hsm
  have hL_eq : ∫ ω in E m, lhsF ω ∂P =
      ∫ ω in {ω | τ ω ≠ ⊤}, Fm ω * expNegRealLoc q (upCrossingQ (a m) (postShiftQ L τ ω)) ∂P := by
    rw [← integral_indicator (hE_meas m), ← integral_indicator hfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hEm : ω ∈ E m
    · rw [indicator_of_mem hEm, indicator_of_mem hEm.2.1]
      simp only [lhsF, Fm, a, indicator_of_mem hEm, hEm.2.2, expNegRealLoc, mul_add,
        ENNReal.expNeg_add, NNReal.coe_mul]
    · rw [indicator_of_notMem hEm]
      by_cases hfin : τ ω ≠ ⊤
      · rw [indicator_of_mem hfin]; simp [Fm, indicator_of_notMem hEm]
      · rw [indicator_of_notMem hfin]
  have hR_eq : ∫ ω in E m, rhsF ω ∂P =
      (∫ ω in {ω | τ ω ≠ ⊤}, Fm ω ∂P) * Real.exp (-Φq * a m) := by
    rw [← integral_mul_const, ← integral_indicator (hE_meas m), ← integral_indicator hfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hEm : ω ∈ E m
    · rw [indicator_of_mem hEm, indicator_of_mem hEm.2.1]
      simp only [rhsF, Fm, a, indicator_of_mem hEm, hEm.2.2]
    · rw [indicator_of_notMem hEm]
      by_cases hfin : τ ω ≠ ⊤
      · rw [indicator_of_mem hfin]; simp [Fm, indicator_of_notMem hEm]
      · rw [indicator_of_notMem hfin]
  rw [hL_eq, hR_eq, hsm]

private lemma hitting_factor_overshoot_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (x base : ℝ) (hbase : 0 ≤ base)
    (A : Set Ω) (hA_meas : MeasurableSet A)
    (hA_pre : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurableSet[levyFiltration L t]
      (A ∩ {ω | firstDownCrossing (L · ω) (-x) < ENNReal.ofReal t})) :
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let Φq := laplaceRightInverse ψ q
    ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
      ((ENNReal.expNeg (ENNReal.ofReal q *
        (τ ω + firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (base + Z ω))) :
          ℝ≥0) : ℝ)) ω ∂P =
    Real.exp (-Φq * base) *
      ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
        ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)) ω ∂P := by
  intro τ Z Φq
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hτ_stop : IsRightStoppingTime L τ := isRightStoppingTime_firstDownCrossing_loc hL (-x)
  have hτ_meas : Measurable τ := hτ_stop.measurable hL
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  have hAfin_meas : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) := hA_meas.inter hfin_meas
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have hZ_nn : ∀ ω, τ ω ≠ ⊤ → 0 ≤ Z ω := fun ω hfin ↦
    downCrossingOvershoot_nonneg (hL.isCadlag ω) hfin
  have he_meas : Measurable (expNegRealLoc q) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  have hpost_meas : Measurable (postShiftQ L τ) := hL.measurable_postShiftQ hτ_meas
  have hup_eq (ω : Ω) (a : ℝ) :
      firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) a =
        upCrossingQ a (postShiftQ L τ ω) :=
    (upCrossingQ_eq_firstUpCrossing
      (isCadlag_shift_sub_loc (f := fun r ↦ L r ω) (hL.isCadlag ω) ENNReal.toReal_nonneg) a).symm
  let Zlo (n : ℕ) (ω : Ω) : ℝ := base + (⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) / (2 : ℝ) ^ n
  let Zhi (n : ℕ) (ω : Ω) : ℝ := base + ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n
  have hZlo_meas (n : ℕ) : Measurable (Zlo n) :=
    Measurable.add measurable_const
      ((measurable_from_top.comp ((measurable_const.mul hZ_meas).nat_floor)).div_const _)
  have hZhi_meas (n : ℕ) : Measurable (Zhi n) :=
    Measurable.add measurable_const
      (((measurable_from_top.comp
        ((measurable_const.mul hZ_meas).nat_floor)).add_const _).div_const _)
  let midF : Ω → ℝ := fun ω ↦
    expNegRealLoc q (τ ω + upCrossingQ (base + Z ω) (postShiftQ L τ ω))
  let targetF : Ω → ℝ := fun ω ↦ expNegRealLoc q (τ ω) * Real.exp (-Φq * (base + Z ω))
  have hmid_int : Integrable midF P := by
    have hm : Measurable midF := he_meas.comp (Measurable.add hτ_meas
      (measurable_upCrossingQ_uncurry.comp
        ((Measurable.add measurable_const hZ_meas).prodMk hpost_meas)))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hlhs_set :
      (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
        ((ENNReal.expNeg (ENNReal.ofReal q * (τ ω +
          firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (base + Z ω))) :
            ℝ≥0) : ℝ)) ω ∂P) = ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, midF ω ∂P := by
    rw [← integral_indicator hAfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤}
    · simp only [indicator_of_mem hmem, midF, expNegRealLoc, hup_eq]
    · simp only [indicator_of_notMem hmem]
  have hrhs_set : Real.exp (-Φq * base) *
        (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
          ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)) ω ∂P) =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, targetF ω ∂P := by
    rw [← integral_const_mul, ← integral_indicator hAfin_meas]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤}
    · simp only [indicator_of_mem hmem, targetF, expNegRealLoc, mul_add, Real.exp_add]
      ring
    · simp only [indicator_of_notMem hmem, mul_zero]
  rw [hlhs_set, hrhs_set]
  have mk_int (f : Ω → ℝ) (hf : Measurable f) :
      Integrable (fun ω ↦ expNegRealLoc q (τ ω + upCrossingQ (f ω) (postShiftQ L τ ω))) P := by
    have hm : Measurable (fun ω ↦ expNegRealLoc q (τ ω + upCrossingQ (f ω) (postShiftQ L τ ω))) :=
      he_meas.comp (Measurable.add hτ_meas
        (measurable_upCrossingQ_uncurry.comp (hf.prodMk hpost_meas)))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
  have hmono_up (ω : Ω) {a b : ℝ} (hab : a ≤ b) :
      expNegRealLoc q (τ ω + upCrossingQ b (postShiftQ L τ ω)) ≤
        expNegRealLoc q (τ ω + upCrossingQ a (postShiftQ L τ ω)) := by
    rw [← hup_eq ω a, ← hup_eq ω b]
    exact NNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (mul_le_mul_right
      (add_le_add_right (firstUpCrossing_mono_level _ hab) _) _))
  have hbound (n : ℕ) :
      (∫ ω in A ∩ {ω | τ ω ≠ ⊤}, expNegRealLoc q (τ ω) * Real.exp (-Φq * Zhi n ω) ∂P) ≤
        ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, midF ω ∂P ∧
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, midF ω ∂P ≤
        ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, expNegRealLoc q (τ ω) * Real.exp (-Φq * Zlo n ω) ∂P := by
    have hlo_eq := hitting_factor_dyadic_step h htop hq x n 0 le_rfl base hbase A hA_meas hA_pre
    have hhi_eq :=
      hitting_factor_dyadic_step h htop hq x n 1 zero_le_one base hbase A hA_meas hA_pre
    simp only [add_zero] at hlo_eq
    have hhi_int := mk_int (Zhi n) (hZhi_meas n)
    have hlo_int := mk_int (Zlo n) (hZlo_meas n)
    refine ⟨?_, ?_⟩
    · have hmono_hi (ω : Ω) : Zhi n ω ≥ base + Z ω := by
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : (2 : ℝ) ^ n * Z ω ≤ (⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + 1 :=
          (Nat.lt_floor_add_one ((2 : ℝ) ^ n * Z ω)).le
        have hdiv := div_le_div_of_nonneg_right h1 h2.le
        rw [mul_div_cancel_left₀ _ h2.ne'] at hdiv
        dsimp only [Zhi]; linarith
      calc ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, expNegRealLoc q (τ ω) * Real.exp (-Φq * Zhi n ω) ∂P
          = ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
              expNegRealLoc q (τ ω + upCrossingQ (Zhi n ω) (postShiftQ L τ ω)) ∂P := hhi_eq.symm
        _ ≤ ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, midF ω ∂P :=
            setIntegral_mono_on hhi_int.integrableOn hmid_int.integrableOn hAfin_meas fun ω _ ↦
              hmono_up ω (hmono_hi ω)
    · calc ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, midF ω ∂P
          ≤ ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
              expNegRealLoc q (τ ω + upCrossingQ (Zlo n ω) (postShiftQ L τ ω)) ∂P := by
            refine setIntegral_mono_on hmid_int.integrableOn hlo_int.integrableOn hAfin_meas
              fun ω hmem ↦ hmono_up ω ?_
            have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have hfl : (⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * Z ω :=
              Nat.floor_le (mul_nonneg h2.le (hZ_nn ω hmem.2))
            have hdiv := div_le_div_of_nonneg_right hfl h2.le
            rw [mul_div_cancel_left₀ _ h2.ne'] at hdiv
            dsimp only [Zlo]; linarith
        _ = ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, expNegRealLoc q (τ ω) * Real.exp (-Φq * Zlo n ω) ∂P :=
            hlo_eq
  have hlim_shift (shift : ℝ) (hshift : 0 ≤ shift) :
      Tendsto (fun n : ℕ ↦ ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
        expNegRealLoc q (τ ω) *
          Real.exp (-Φq * (base + (((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n))) ∂P)
        atTop (𝓝 (∫ ω in A ∩ {ω | τ ω ≠ ⊤}, targetF ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((he_meas.comp hτ_meas).mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.add (((measurable_from_top.comp
          ((measurable_const.mul hZ_meas).nat_floor)).add_const shift).div_const _)))))
        |>.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        have hnn : 0 ≤ base + ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
        exact (mul_le_of_le_one_right (NNReal.coe_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith))).trans
          (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))
      ?_
    filter_upwards [ae_restrict_mem hAfin_meas] with ω hmem
    have hZ0 : 0 ≤ Z ω := hZ_nn ω hmem.2
    have harg : Tendsto (fun n : ℕ ↦ ((⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + shift) / (2 : ℝ) ^ n)
        atTop (𝓝 (Z ω)) := by
      have hlo_t : Tendsto (fun n : ℕ ↦ Z ω - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (Z ω)) := by
        simpa using (tendsto_const_nhds (x := Z ω)).sub
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      have hhi_t : Tendsto (fun n : ℕ ↦ Z ω + shift * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (Z ω)) := by
        simpa using (tendsto_const_nhds (x := Z ω)).add
          ((tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul shift)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t (fun n ↦ ?_) (fun n ↦ ?_)
      · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : (2 : ℝ) ^ n * Z ω < (⌊(2 : ℝ) ^ n * Z ω⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [add_div, sub_le_iff_le_add]
        have hdiv := div_le_div_of_nonneg_right h1.le h2.le
        rw [mul_div_cancel_left₀ _ h2.ne', add_div, one_div] at hdiv
        have hsh : 0 ≤ shift / (2 : ℝ) ^ n := by positivity
        linarith
      · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hfl := div_le_div_of_nonneg_right (Nat.floor_le (by positivity :
          0 ≤ (2 : ℝ) ^ n * Z ω)) h2.le
        rw [mul_div_cancel_left₀ _ h2.ne'] at hfl
        rw [add_div, div_eq_mul_inv shift]
        linarith
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp ((harg.const_add base).const_mul (-Φq)))
  have hlim_hi := hlim_shift 1 zero_le_one
  have hlim_lo := hlim_shift 0 le_rfl
  simp only [add_zero] at hlim_lo
  exact le_antisymm
    (ge_of_tendsto' hlim_lo fun n ↦ (hbound n).2)
    (le_of_tendsto' hlim_hi fun n ↦ (hbound n).1)

/-- **Strong-Markov overshoot factorization** (`eq:hitting_factor`): for a spectrally negative
Lévy process `L` with Laplace exponent `ψ` diverging to `+∞`, `q > 0`, `Φ_q = laplaceRightInverse
ψ q`, and `x ≥ 0`, the `q`-Laplace transform of the two-stage hitting time `τ^-_{-x} + τ^+_Z`
(first strict downcrossing of `-x` followed by upward return across the overshoot `Z`) factors as
`𝔼[1_{τ^-_{-x} < ∞} exp (-q τ^-_{-x}) exp (-Φ_q Z)]`. -/
theorem hitting_factor_overshoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let Φq := laplaceRightInverse ψ q
    ∫ ω, (if τ ω ≠ ⊤ then
      ((ENNReal.expNeg (ENNReal.ofReal q *
        (τ ω + firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω))) :
          ℝ≥0) : ℝ)
      else 0) ∂P =
    ∫ ω, (if τ ω ≠ ⊤ then
      ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)
      else 0) ∂P := by
  have hL := h.isLevyProcess
  have hτ_stop : IsRightStoppingTime L (fun ω ↦ firstDownCrossing (L · ω) (-x)) := by
    have hEq : (fun ω ↦ firstDownCrossing (L · ω) (-x)) =
        fun ω ↦ firstDownCrossing (fun s ↦ (0 : ℝ) + L s ω) (-x) := by ext ω; simp
    exact hEq ▸ hL.isRightStoppingTime_firstDownCrossing 0 (-x)
  have hev := hitting_factor_overshoot_event h htop hq x 0 le_rfl univ MeasurableSet.univ
    (fun t ht ↦ by simpa using hτ_stop ht)
  simpa only [Set.univ_inter, zero_add, indicator_apply, mem_ofPred_eq, mul_zero,
    Real.exp_zero, one_mul] using hev

end OvershootFactorization

/-! ### 2. Overshoot Laplace Transform via Two-Sided Exit (`q > 0`) -/

section OvershootViaTwoSidedExit

private lemma integrable_sInf_Ioi_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {Φq : ℝ} (hΦ : 0 ≤ Φq) {t : ℝ} (ht : 0 ≤ t)
    (A : Set ℝ) [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    Integrable (fun ω ↦ if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) P := by
  have := hL.isProbabilityMeasure
  have hm := hL.measurable_sInf_Icc ht
  refine Integrable.of_bound
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hm)).ite (hm hAm)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hΦ (hL.sInf_Icc_nonpos ht ω)
  · simp

private lemma integrableOn_outer_sInf_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {q Φq : ℝ} (hq : 0 < q) (hΦ : 0 ≤ Φq)
    (A : Set ℝ) [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
  have := hL.isProbabilityMeasure
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
  have hF_meas : Measurable (fun p : Ω × ℝ ↦
      if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul hL.measurable_sInf_uncurry)).ite
      (hL.measurable_sInf_uncurry hAm) measurable_const
  have hint_meas : Measurable (fun t : ℝ ↦ ∫ ω,
      (if sInf ((L · ω) '' Icc 0 (max t 0)) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 (max t 0))) else 0) ∂P) := by
    have hnn : ∀ p : Ω × ℝ, 0 ≤ (if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ∈ A
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0) := fun _ ↦ by
      split_ifs <;> positivity
    convert ((ENNReal.measurable_ofReal.comp hF_meas).lintegral_prod_left' (μ := P)).ennreal_toReal
      using 1
    ext t; dsimp only [Function.comp_apply]
    have hint_t := integrable_sInf_Ioi_loc hL hΦ (le_max_right t 0) A hAm
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun ω ↦ hnn (ω, t)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hnn (ω, t))]
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)
      (volume.restrict (Ioi 0)) := by
    have hm_pre : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    refine (hm_pre.mul hint_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [max_eq_left ht.out.le]
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hinner_nn : 0 ≤ ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
    integral_nonneg fun _ ↦ by split_ifs <;> positivity
  have hinner_le : (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
      then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) ≤ 1 := by
    calc (∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)
        ≤ ∫ _, (1 : ℝ) ∂P := integral_mono (integrable_sInf_Ioi_loc hL hΦ ht.out.le A hAm)
            (integrable_const 1) fun ω ↦ by
          split_ifs
          · rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hΦ (hL.sInf_Icc_nonpos ht.out.le ω)
          · exact zero_le_one
      _ = 1 := by simp
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hinner_nn)]
  exact mul_le_of_le_one_right (by positivity) hinner_le

private lemma integral_exp_sInf_eq_inv_deriv_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    (laplaceRightInverse ψ q / q) *
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, Real.exp (laplaceRightInverse ψ q * sInf ((L · ω) '' Icc 0 t)) ∂P =
      (deriv ψ (laplaceRightInverse ψ q))⁻¹ := by
  set Φq := laplaceRightInverse ψ q
  have h1 := h.resolventDensity_of_pos htop hq zero_lt_one
  obtain ⟨_, hΦ_deriv⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  rw [hΦ_deriv.deriv, mul_one] at h1
  have hrel : resolventDensity P L q Φq 1 = Real.exp (-Φq) * resolventDensity P L q Φq 0 := by
    rw [resolventDensity_def, resolventDensity_def]
    simp only [mul_one, mul_zero, Real.exp_zero, min_eq_left zero_le_one, min_self]
    ring
  rw [hrel] at h1
  have h0 := mul_left_cancel₀ (Real.exp_ne_zero (-Φq)) (by linarith :
    Real.exp (-Φq) * resolventDensity P L q Φq 0 = Real.exp (-Φq) * (deriv ψ Φq)⁻¹)
  rw [resolventDensity_def, mul_zero, Real.exp_zero, mul_one, min_self] at h0
  rw [← h0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω) hn]

private lemma tendsto_exp_neg_mul_canonicalScaleFunction_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun y : ℝ ↦
        Real.exp (-laplaceRightInverse ψ q * y) * canonicalScaleFunction P L ψ q y)
      atTop (𝓝 (deriv ψ (laplaceRightInverse ψ q))⁻¹) := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have htot := integral_exp_sInf_eq_inv_deriv_loc h htop hq
  rw [← htot]
  have heq : ∀ᶠ y in atTop,
      Real.exp (-Φq * y) * canonicalScaleFunction P L ψ q y =
        (Φq / q) * ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if -y ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by
    refine eventually_atTop.mpr ⟨0, fun y hy ↦ ?_⟩
    rw [canonicalScaleFunction_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hy)]
    rw [← mul_assoc, ← mul_assoc, show Real.exp (-Φq * y) * (Φq / q) * Real.exp (Φq * y) =
      (Φq / q) * (Real.exp (-Φq * y) * Real.exp (Φq * y)) by ring,
      ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) (tendsto_const_nhds.mul ?_)
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ q * Real.exp (-q * t))
    (Eventually.of_forall fun y ↦ (integrableOn_outer_sInf_loc hL hq hΦ_pos.le (Ici (-y))
      measurableSet_Ici).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ ∫ ω, (if -y ≤ sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
        integral_nonneg fun _ ↦ by split_ifs <;> positivity
      have hle1 : (∫ ω, (if -y ≤ sInf ((L · ω) '' Icc 0 t)
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) ≤ 1 := by
        calc _ ≤ ∫ _, (1 : ℝ) ∂P :=
              integral_mono
                (integrable_sInf_Ioi_loc hL hΦ_pos.le ht.out.le (Ici (-y)) measurableSet_Ici)
                (integrable_const 1) fun ω ↦ by
                split_ifs
                · rw [Real.exp_le_one_iff]
                  exact mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le (hL.sInf_Icc_nonpos ht.out.le ω)
                · exact zero_le_one
          _ = 1 := by simp
      simpa only [Set.mem_Ici] using
        (by rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
            exact mul_le_of_le_one_right (by positivity) hle1 :
          ‖q * Real.exp (-q * t) * ∫ ω, (if -y ≤ sInf ((L · ω) '' Icc 0 t)
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P‖ ≤ q * Real.exp (-q * t)))
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun y ↦ (integrable_sInf_Ioi_loc hL hΦ_pos.le ht.out.le
      (Ici (-y)) measurableSet_Ici).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ae_of_all _ fun ω ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le (hL.sInf_Icc_nonpos ht.out.le ω)
      · simp)
    (integrable_const 1)
    (ae_of_all _ fun ω ↦ ?_)
  refine tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨-sInf ((L · ω) '' Icc 0 t), fun y hy ↦ ?_⟩)
  have hle : -y ≤ sInf ((L · ω) '' Icc 0 t) := by linarith
  simp [hle, Φq]

/-- Overshoot representation of Ivanovs's identity for `q > 0` and `x ≥ 0`:
`𝔼[1_{τ^-_{-x} < ∞} exp(-q τ^-_{-x} - Φ_q Z)] = e^{Φ_q x} - ψ'(Φ_q) W^{(q)}(x)`. -/
theorem ivanovs_identity_overshoot_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    let τ := fun ω ↦ firstDownCrossing (L · ω) (-x)
    let Z := downCrossingOvershoot L x
    let Φq := laplaceRightInverse ψ q
    ∫ ω, (if τ ω ≠ ⊤ then
      ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)
      else 0) ∂P =
      Real.exp (Φq * x) - deriv ψ Φq * canonicalScaleFunction P L ψ q x := by
  intro τ Z Φq
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  have hΦ_pos : 0 < Φq := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ : ψ Φq = q := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  obtain ⟨hd_pos, _⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  have hτ_stop : IsRightStoppingTime L τ := isRightStoppingTime_firstDownCrossing_loc hL (-x)
  have hτ_meas : Measurable τ := hτ_stop.measurable hL
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have he_meas : Measurable (expNegRealLoc q) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  have hstep_a (a : ℝ) (ha : 0 < a) :
      ∫ ω, (if τ ω < firstUpCrossing (L · ω) a then
          expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω) else 0) ∂P =
        Real.exp (Φq * x) -
          (Real.exp (-Φq * (x + a)) * canonicalScaleFunction P L ψ q (x + a))⁻¹ *
            canonicalScaleFunction P L ψ q x := by
    let τa (ω : Ω) : ℝ≥0∞ := firstUpCrossing (L · ω) a
    have hτa_stop : IsRightStoppingTime L τa := by
      have hEq : τa = fun ω ↦ firstUpCrossing (fun s ↦ (0 : ℝ) + L s ω) a := by
        ext ω; simp [τa]
      exact hEq ▸ hL.isRightStoppingTime_firstUpCrossing 0 a
    have hτa_meas : Measurable τa := hτa_stop.measurable hL
    let A : Set Ω := {ω | τ ω < τa ω}
    have hA_meas : MeasurableSet A := measurableSet_lt hτ_meas hτa_meas
    have hA_pre : ∀ ⦃t : ℝ⦄, 0 ≤ t →
        MeasurableSet[levyFiltration L t] (A ∩ {ω | τ ω < ENNReal.ofReal t}) :=
      fun t ht ↦ (hτ_stop.isPreStoppingEvent_lt hτa_stop) ht
    have hov := hitting_factor_overshoot_event h htop hq x (x + a) (by linarith) A hA_meas hA_pre
    have hcongr_lhs : ∀ ω,
        (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
          expNegRealLoc q (τ ω +
            firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (x + a + Z ω))) ω =
        (if τ ω < τa ω then expNegRealLoc q (τa ω) else 0) := by
      intro ω
      by_cases hlt : τ ω < τa ω
      · have hfin : τ ω ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        have hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤} := ⟨hlt, hfin⟩
        rw [indicator_of_mem hmem]
        simp only [hlt, ↓reduceIte]
        congr 2
        set t₀ : ℝ := (τ ω).toReal
        have ht₀_nn : 0 ≤ t₀ := ENNReal.toReal_nonneg
        have hof : ENNReal.ofReal t₀ = τ ω := ENNReal.ofReal_toReal hfin
        have hLt₀ : L t₀ ω = -x - Z ω := by
          dsimp only [Z, t₀]; rw [downCrossingOvershoot_apply]; ring
        have hle_t₀ : ∀ u, 0 ≤ u → u < t₀ → L u ω ≤ a := fun u hu hut ↦ by
          by_contra hgt; push Not at hgt
          have h1 : τa ω ≤ ENNReal.ofReal u := by
            dsimp only [τa]; rw [firstUpCrossing_apply]
            exact sInf_le ⟨⟨u, hu⟩, hgt, (ENNReal.ofReal_eq_coe_nnreal hu).symm⟩
          have h2 : ENNReal.ofReal u < τ ω := by
            rw [← hof, ENNReal.ofReal_lt_ofReal_iff (hu.trans_lt hut)]
            exact hut
          exact (lt_trans h2 hlt).not_ge h1
        have hnot_t₀ : ¬ a < L t₀ ω := by
          have hZnn : 0 ≤ Z ω := downCrossingOvershoot_nonneg (hL.isCadlag ω) hfin
          linarith
        have hτa_eq : τa ω = τ ω +
            firstUpCrossing (fun s ↦ L (t₀ + s) ω - L t₀ ω) (x + a + Z ω) := by
          refine le_antisymm ?_ ?_
          · rw [← tsub_le_iff_left, firstUpCrossing_apply]
            refine le_sInf ?_
            rintro _ ⟨s, hs, rfl⟩
            simp only [mem_ofPred_eq] at hs
            have hs_gt : a < L (t₀ + (s : ℝ)) ω := by linarith [hLt₀]
            have hadd_s : ENNReal.ofReal t₀ + (s : ℝ≥0∞) = ENNReal.ofReal (t₀ + (s : ℝ)) := by
              rw [← ENNReal.ofReal_coe_nnreal (p := s),
                ← ENNReal.ofReal_add ht₀_nn (NNReal.coe_nonneg s)]
            have hle : τa ω ≤ τ ω + (s : ℝ≥0∞) := by
              rw [← hof, hadd_s]
              dsimp only [τa]; rw [firstUpCrossing_apply]
              exact sInf_le ⟨⟨t₀ + (s : ℝ), add_nonneg ht₀_nn s.2⟩, hs_gt,
                (ENNReal.ofReal_coe_nnreal (p := ⟨t₀ + (s : ℝ), add_nonneg ht₀_nn s.2⟩)).symm⟩
            exact tsub_le_iff_left.mpr hle
          · dsimp only [τa]; nth_rw 2 [firstUpCrossing_apply]; rw [le_sInf_iff]
            rintro _ ⟨u, hu, rfl⟩
            simp only [mem_ofPred_eq] at hu
            have hut : t₀ < (u : ℝ) := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt_u
              · exact hnot_t₀ (heq ▸ hu)
              · exact absurd hu (not_lt.mpr (hle_t₀ u u.2 hlt_u))
            let s : ℝ≥0 := ⟨(u : ℝ) - t₀, sub_nonneg.mpr hut.le⟩
            have hts : t₀ + (s : ℝ) = (u : ℝ) := by change t₀ + ((u : ℝ) - t₀) = (u : ℝ); ring
            have hs_gt : x + a + Z ω < L (t₀ + (s : ℝ)) ω - L t₀ ω := by
              rw [hts]; linarith [hLt₀]
            have hup_le : firstUpCrossing (fun r ↦ L (t₀ + r) ω - L t₀ ω) (x + a + Z ω) ≤
                (s : ℝ≥0∞) := by
              rw [firstUpCrossing_apply]
              exact sInf_le ⟨s, hs_gt, rfl⟩
            calc τ ω + firstUpCrossing (fun r ↦ L (t₀ + r) ω - L t₀ ω) (x + a + Z ω)
                ≤ ENNReal.ofReal t₀ + (s : ℝ≥0∞) := add_le_add hof.symm.le hup_le
              _ = (u : ℝ≥0∞) := by
                  rw [← ENNReal.ofReal_coe_nnreal (p := s),
                    ← ENNReal.ofReal_add ht₀_nn (NNReal.coe_nonneg s), hts,
                    ENNReal.ofReal_coe_nnreal]
        exact hτa_eq.symm
      · have hnot : ω ∉ A ∩ {ω | τ ω ≠ ⊤} := fun h' ↦ hlt h'.1
        rw [indicator_of_notMem hnot]
        simp only [hlt, ↓reduceIte]
    have hcongr_rhs : ∀ ω,
        (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦ expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω)) ω =
        (if τ ω < τa ω then expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω) else 0) := fun ω ↦ by
      by_cases hlt : τ ω < τa ω
      · have hfin : τ ω ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        have hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤} := ⟨hlt, hfin⟩
        rw [indicator_of_mem hmem]
        simp only [hlt, ↓reduceIte]
      · have hnot : ω ∉ A ∩ {ω | τ ω ≠ ⊤} := fun h' ↦ hlt h'.1
        rw [indicator_of_notMem hnot]
        simp only [hlt, ↓reduceIte]
    dsimp only at hov
    have hov_lhs :
        (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
          ((ENNReal.expNeg (ENNReal.ofReal q *
            (τ ω + firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω)
              (x + a + Z ω))) : ℝ≥0) : ℝ)) ω ∂P) =
        ∫ ω, (if τ ω < τa ω then expNegRealLoc q (τa ω) else 0) ∂P :=
      integral_congr_ae (ae_of_all _ hcongr_lhs)
    have hov_rhs :
        (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
          ((ENNReal.expNeg (ENNReal.ofReal q * τ ω) : ℝ≥0) : ℝ) * Real.exp (-Φq * Z ω)) ω ∂P) =
        ∫ ω, (if τ ω < τa ω then expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω) else 0) ∂P :=
      integral_congr_ae (ae_of_all _ hcongr_rhs)
    rw [hov_lhs, hov_rhs] at hov
    have hupper := upper_exit_canonicalScaleFunction h htop hq hx (by linarith : x ≤ x + a)
      (by linarith : 0 < x + a)
    have hupper_rw : (∫ ω, (if τa ω < τ ω then expNegRealLoc q (τa ω) else 0) ∂P) =
        canonicalScaleFunction P L ψ q x / canonicalScaleFunction P L ψ q (x + a) := by
      rw [← hupper]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have h1 : firstUpCrossing (fun t ↦ x + L t ω) (x + a) = τa ω := by
        rw [firstUpCrossing_add_const]; simp [τa]
      have h2 : firstDownCrossing (fun t ↦ x + L t ω) 0 = τ ω := by
        rw [firstDownCrossing_add_const]; simp [τ]
      dsimp only
      rw [h1, h2]
    have htot := integral_exp_neg_firstUpCrossing_eq_of_nonneg h hq hΦ_pos hψΦ ha.le
    have hsplit_fn : ∀ ω,
        (if τa ω < τ ω then expNegRealLoc q (τa ω) else 0) +
          (if τ ω < τa ω then expNegRealLoc q (τa ω) else 0) = expNegRealLoc q (τa ω) := by
      intro ω
      by_cases htop_a : τa ω = ⊤
      · simp [expNegRealLoc, htop_a, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne']
      · have hne : τa ω ≠ τ ω :=
          firstUpCrossing_ne_firstDownCrossing_of_lt (hL.isCadlag ω) (by linarith : -x < a) htop_a
        rcases lt_trichotomy (τa ω) (τ ω) with h1 | h1 | h1
        · simp [h1, not_lt.mpr h1.le]
        · exact absurd h1 hne
        · simp [h1, not_lt.mpr h1.le]
    have hint1 : Integrable (fun ω ↦ if τa ω < τ ω then expNegRealLoc q (τa ω) else 0) P :=
      Integrable.of_bound ((he_meas.comp hτa_meas).ite (measurableSet_lt hτa_meas hτ_meas)
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
        · simp)
    have hint2 : Integrable (fun ω ↦ if τ ω < τa ω then expNegRealLoc q (τa ω) else 0) P :=
      Integrable.of_bound ((he_meas.comp hτa_meas).ite (measurableSet_lt hτ_meas hτa_meas)
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
        · simp)
    have hsum :
        (∫ ω, (if τa ω < τ ω then expNegRealLoc q (τa ω) else 0) ∂P) +
          (∫ ω, (if τ ω < τa ω then expNegRealLoc q (τa ω) else 0) ∂P) = Real.exp (-Φq * a) := by
      rw [← integral_add hint1 hint2]
      calc ∫ ω, ((if τa ω < τ ω then expNegRealLoc q (τa ω) else 0) +
              (if τ ω < τa ω then expNegRealLoc q (τa ω) else 0)) ∂P
          = ∫ ω, expNegRealLoc q (τa ω) ∂P := integral_congr_ae (ae_of_all _ hsplit_fn)
        _ = Real.exp (-Φq * a) := htot
    rw [hupper_rw, hov] at hsum
    have hmul := congrArg (Real.exp (Φq * (x + a)) * ·) hsum
    rw [mul_add, ← mul_assoc, ← Real.exp_add,
      show Φq * (x + a) + -Φq * (x + a) = 0 by ring, Real.exp_zero, one_mul,
      ← Real.exp_add, show Φq * (x + a) + -Φq * a = Φq * x by ring] at hmul
    have hWpos : 0 < canonicalScaleFunction P L ψ q (x + a) :=
      canonicalScaleFunction_pos_of_pos h htop hq (by linarith)
    have hdiv : Real.exp (Φq * (x + a)) *
          (canonicalScaleFunction P L ψ q x / canonicalScaleFunction P L ψ q (x + a)) =
        (Real.exp (-Φq * (x + a)) * canonicalScaleFunction P L ψ q (x + a))⁻¹ *
          canonicalScaleFunction P L ψ q x := by
      rw [mul_inv, show -Φq * (x + a) = -(Φq * (x + a)) by ring,
        Real.exp_neg, inv_inv, div_eq_mul_inv]
      ring
    linarith
  have hlim_lhs :
      Tendsto (fun n : ℕ ↦ ∫ ω, (if τ ω < firstUpCrossing (L · ω) ((n : ℝ) + 1) then
          expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω) else 0) ∂P)
        atTop
        (𝓝 (∫ ω, (if τ ω ≠ ⊤ then expNegRealLoc q (τ ω) * Real.exp (-Φq * Z ω) else 0) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ?_) (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · have hτn_stop : IsRightStoppingTime L (fun ω ↦ firstUpCrossing (L · ω) ((n : ℝ) + 1)) := by
        have hEq : (fun ω ↦ firstUpCrossing (L · ω) ((n : ℝ) + 1)) =
            fun ω ↦ firstUpCrossing (fun s ↦ (0 : ℝ) + L s ω) ((n : ℝ) + 1) := by ext ω; simp
        exact hEq ▸ hL.isRightStoppingTime_firstUpCrossing 0 ((n : ℝ) + 1)
      have hτn_meas : Measurable (fun ω ↦ firstUpCrossing (L · ω) ((n : ℝ) + 1)) :=
        hτn_stop.measurable hL
      exact (((he_meas.comp hτ_meas).mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul hZ_meas))).ite (measurableSet_lt hτ_meas hτn_meas)
        measurable_const).aestronglyMeasurable
    · split_ifs with hlt
      · have hfin : τ ω ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
        have hZnn : 0 ≤ Z ω := downCrossingOvershoot_nonneg (hL.isCadlag ω) hfin
        rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))]
        exact (mul_le_of_le_one_right (NNReal.coe_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith))).trans
          (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      · simp
    · by_cases hfin : τ ω ≠ ⊤
      · have hbdd : BddAbove ((L · ω) '' Icc 0 ((τ ω).toReal + 1)) := by
          have hb := isBounded_image_of_isCadlag_of_isCompact (hL.isCadlag ω)
            (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨(τ ω).toReal + 1, by positivity⟩))
          rw [show (fun s : ℝ≥0 ↦ L s ω) '' Icc 0 ⟨(τ ω).toReal + 1, by positivity⟩ =
              (L · ω) '' Icc 0 ((τ ω).toReal + 1) from by
            ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.2, hst⟩, hy⟩,
              fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hb
          exact hb.bddAbove
        obtain ⟨N, hN⟩ := exists_nat_gt (sSup ((L · ω) '' Icc 0 ((τ ω).toReal + 1)))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hlt_n : τ ω < firstUpCrossing (L · ω) ((n : ℝ) + 1) := by
          have hle_tau : τ ω < ENNReal.ofReal ((τ ω).toReal + 1) := by
            nth_rw 1 [← ENNReal.ofReal_toReal hfin]
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
          refine hle_tau.trans_le ?_
          rw [firstUpCrossing_apply, le_sInf_iff]
          rintro _ ⟨s, hs, rfl⟩
          simp only [mem_ofPred_eq] at hs
          by_contra hlt_s; push Not at hlt_s
          have hs_lt : (s : ℝ) < (τ ω).toReal + 1 := by
            rwa [← ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt_s
          have hle_sup : L (s : ℝ) ω ≤ sSup ((L · ω) '' Icc 0 ((τ ω).toReal + 1)) :=
            le_csSup hbdd ⟨s, ⟨s.2, hs_lt.le⟩, rfl⟩
          have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        simp only [hfin, ne_eq, not_false_eq_true, ↓reduceIte, hlt_n]
      · simp [not_not.mp hfin]
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦ Real.exp (Φq * x) -
          (Real.exp (-Φq * (x + ((n : ℝ) + 1))) *
            canonicalScaleFunction P L ψ q (x + ((n : ℝ) + 1)))⁻¹ *
            canonicalScaleFunction P L ψ q x)
        atTop (𝓝 (Real.exp (Φq * x) - deriv ψ Φq * canonicalScaleFunction P L ψ q x)) := by
    have hseq : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (tendsto_exp_neg_mul_canonicalScaleFunction_atTop h htop hq).comp hseq
    have hinv : Tendsto (fun n : ℕ ↦
        (Real.exp (-Φq * (x + ((n : ℝ) + 1))) *
          canonicalScaleFunction P L ψ q (x + ((n : ℝ) + 1)))⁻¹)
        atTop (𝓝 (deriv ψ Φq)) := by
      simpa [inv_inv] using hcomp.inv₀ (inv_ne_zero hd_pos.ne')
    exact tendsto_const_nhds.sub (hinv.mul_const _)
  have heq_n (n : ℕ) := hstep_a ((n : ℝ) + 1) (by positivity)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (heq_n n).symm)

/-- Measurability of the two-stage hitting time `τ^-_{-x} + τ^+_Z (post-τ)` for a Lévy process. -/
theorem measurable_twoStage_firstHitting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (x : ℝ) :
    Measurable (fun ω ↦
      firstDownCrossing (L · ω) (-x) +
        firstUpCrossing (fun s ↦
            L ((firstDownCrossing (L · ω) (-x)).toReal + s) ω -
              L (firstDownCrossing (L · ω) (-x)).toReal ω)
          (downCrossingOvershoot L x ω)) := by
  let τ : Ω → ℝ≥0∞ := fun ω ↦ firstDownCrossing (L · ω) (-x)
  let Z : Ω → ℝ := downCrossingOvershoot L x
  have hτ_meas : Measurable τ := hL.measurable_firstDownCrossing (-x)
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have hpost_meas : Measurable (postShiftQ L τ) := hL.measurable_postShiftQ hτ_meas
  have heq : (fun ω ↦ τ ω +
      firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω)) =
      fun ω ↦ τ ω + upCrossingQ (Z ω) (postShiftQ L τ ω) := by
    ext ω; congr 1
    exact (upCrossingQ_eq_firstUpCrossing
      (isCadlag_shift_sub_loc (f := fun r ↦ L r ω) (hL.isCadlag ω)
        ENNReal.toReal_nonneg) (Z ω)).symm
  rw [heq]
  exact hτ_meas.add (measurable_upCrossingQ_uncurry.comp (hZ_meas.prodMk hpost_meas))

/-- When the overshoot below `-x` is zero (`Z = 0`) at a finite downcrossing `τ^-_{-x} < ∞`,
the upward return `τ^+_0` on the post-`τ` shifted process vanishes almost surely. -/
theorem ae_firstUpCrossing_overshoot_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) (x : ℝ) :
    ∀ᵐ ω ∂P, firstDownCrossing (L · ω) (-x) ≠ ⊤ → downCrossingOvershoot L x ω = 0 →
      firstUpCrossing (fun s ↦
          L ((firstDownCrossing (L · ω) (-x)).toReal + s) ω -
            L (firstDownCrossing (L · ω) (-x)).toReal ω)
        (downCrossingOvershoot L x ω) = 0 := by
  have := h.isProbabilityMeasure
  have hL := h.isLevyProcess
  let τ : Ω → ℝ≥0∞ := fun ω ↦ firstDownCrossing (L · ω) (-x)
  let Z : Ω → ℝ := downCrossingOvershoot L x
  let σ : Ω → ℝ≥0∞ := fun ω ↦
    firstUpCrossing (fun s ↦ L ((τ ω).toReal + s) ω - L (τ ω).toReal ω) (Z ω)
  have hτ_stop : IsRightStoppingTime L τ := isRightStoppingTime_firstDownCrossing_loc hL (-x)
  have hτ_meas : Measurable τ := hτ_stop.measurable hL
  have hZ_meas : Measurable Z := measurable_downCrossingOvershoot hL x
  have hfin_meas : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_meas measurable_const).compl
  let A : Set Ω := {ω | Z ω = 0}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun hZ_meas measurable_const
  have hAfin_meas : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) := hA_meas.inter hfin_meas
  have hA_pre : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      MeasurableSet[levyFiltration L t] (A ∩ {ω | τ ω < ENNReal.ofReal t}) := by
    intro t ht
    have hev : A ∩ {ω | τ ω < ENNReal.ofReal t} =
        {ω | τ ω < ENNReal.ofReal t} ∩
          {ω | (if τ ω < ENNReal.ofReal t then L (τ ω).toReal ω else 0) = -x} := by
      ext ω
      simp only [A, mem_inter_iff, mem_ofPred_eq, Z, downCrossingOvershoot_apply]
      constructor
      · rintro ⟨hZ0, hlt⟩
        refine ⟨hlt, ?_⟩
        simp only [hlt, ↓reduceIte]
        linarith
      · rintro ⟨hlt, hL_eq⟩
        simp only [hlt, ↓reduceIte] at hL_eq
        exact ⟨by linarith, hlt⟩
    rw [hev]
    exact (hτ_stop ht).inter
      ((measurable_eval_stopping_pre hL hτ_stop ht) (measurableSet_singleton (-x)))
  have hov := hitting_factor_overshoot_event h htop zero_lt_one x 0 le_rfl A hA_meas hA_pre
  dsimp only at hov
  simp only [mul_zero, Real.exp_zero, one_mul, zero_add] at hov
  have hov_rhs :
      (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
        ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ) *
          Real.exp (-laplaceRightInverse ψ 1 * Z ω)) ω ∂P) =
      ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
        ((ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) : ℝ≥0) : ℝ)) ω ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤}
    · have hZ0 : Z ω = 0 := hmem.1
      simp [indicator_of_mem hmem, hZ0]
    · simp [indicator_of_notMem hmem]
  rw [hov_rhs] at hov
  have he_meas : Measurable (expNegRealLoc 1) := NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
  have hts_meas : Measurable (fun ω ↦ τ ω + σ ω) := measurable_twoStage_firstHitting hL x
  have h_int_ts : Integrable ((A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
      expNegRealLoc 1 (τ ω + σ ω))) P :=
    Integrable.of_bound
      ((he_meas.comp hts_meas).indicator hAfin_meas).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        by_cases hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤}
        · rw [indicator_of_mem hmem, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
        · simp [indicator_of_notMem hmem])
  have h_int_tau : Integrable ((A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦
      expNegRealLoc 1 (τ ω))) P :=
    Integrable.of_bound
      ((he_meas.comp hτ_meas).indicator hAfin_meas).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        by_cases hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤}
        · rw [indicator_of_mem hmem, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
        · simp [indicator_of_notMem hmem])
  have hdiff_zero :
      ∫ ω, ((A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦ expNegRealLoc 1 (τ ω)) ω -
        (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦ expNegRealLoc 1 (τ ω + σ ω)) ω) ∂P = 0 := by
    rw [integral_sub h_int_tau h_int_ts]
    dsimp only [expNegRealLoc]
    linarith [hov]
  have hdiff_nn : 0 ≤ᵐ[P] fun ω ↦
      (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦ expNegRealLoc 1 (τ ω)) ω -
        (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦ expNegRealLoc 1 (τ ω + σ ω)) ω := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤}
    · simp only [Pi.zero_apply, indicator_of_mem hmem, sub_nonneg]
      exact NNReal.coe_le_coe.mpr
        (ENNReal.antitone_expNeg (mul_le_mul_right le_self_add _))
    · simp [indicator_of_notMem hmem]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (h_int_tau.sub h_int_ts)).mp hdiff_zero
  filter_upwards [hae] with ω hω hfin hZ0
  have hfin' : τ ω ≠ ⊤ := hfin
  have hmem : ω ∈ A ∩ {ω | τ ω ≠ ⊤} := ⟨hZ0, hfin'⟩
  simp only [Pi.zero_apply, indicator_of_mem hmem] at hω
  have heq_exp : expNegRealLoc 1 (τ ω) = expNegRealLoc 1 (τ ω + σ ω) := by linarith
  have heq_enn : ENNReal.expNeg (ENNReal.ofReal 1 * τ ω) =
      ENNReal.expNeg (ENNReal.ofReal 1 * (τ ω + σ ω)) := by
    ext1
    exact_mod_cast heq_exp
  simp only [ENNReal.ofReal_one, one_mul] at heq_enn
  have hne_top : τ ω + σ ω ≠ ⊤ := by
    intro htop_sum
    rw [htop_sum, ENNReal.expNeg_top, ENNReal.expNeg_eq_zero_iff] at heq_enn
    exact hfin' heq_enn
  have hσ_fin : σ ω ≠ ⊤ := fun htopσ ↦ hne_top (by simp [htopσ])
  rw [← ENNReal.coe_toNNReal hfin', ← ENNReal.coe_toNNReal hσ_fin, ← ENNReal.coe_add,
    ENNReal.expNeg_coe, ENNReal.expNeg_coe] at heq_enn
  have hreal_eq : Real.exp (-((τ ω).toNNReal : ℝ)) =
      Real.exp (-(((τ ω).toNNReal + (σ ω).toNNReal : ℝ≥0) : ℝ)) := by
    have := congrArg NNReal.toReal heq_enn
    simpa [max_eq_left (Real.exp_pos _).le] using this
  have hσ_toReal : (σ ω).toReal = 0 := by
    have h1 := Real.exp_injective hreal_eq
    push_cast at h1
    change -((τ ω).toReal) = -((τ ω).toReal + (σ ω).toReal) at h1
    linarith
  exact (ENNReal.toReal_eq_zero_iff (σ ω)).mp hσ_toReal |>.resolve_right hσ_fin

end OvershootViaTwoSidedExit

end Papers.arxiv_2604_08889
