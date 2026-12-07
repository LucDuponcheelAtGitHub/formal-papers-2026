module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.MarkovShift

import PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2604_02518.Boundary
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Dynamic Programming Principle and Continuity of the Survival Probability

Dynamic Programming Principle (`\label{thm:DPP}`, Theorem 1) for the survival probability $\Phi(u)$
of the Cramér–Lundberg model with annuity payments and investments, together with continuity of
$\Phi$ on $[0, \infty)$:
1. Almost-sure $\mathcal{F}_s$-measurability of $\{\tau > s\}$ and measurability of non-ruin.
2. Deterministic-time and countable-range stopping-time DPP via the Markov shift operator and
   conditional expectation on independent coordinates.
3. Continuity of $\Phi$ on $[0, \infty)$ (`continuousOn_survivalProb_Ici`) by ruling out positive
   jumps via Fubini averaging over $t \in (1, 2]$, atomlessness of exponential interarrivals, and a
   positive-probability Brownian drift tube.
4. General finite stopping-time DPP (`survivalProb_eq_integral_stopped`) via upward dyadic stopping
   time approximation and right-continuity of sample paths.

## Main declarations

* `Papers.«arxiv-2604.02518».ae_measurableSet_ruinTime_gt_riskFiltration`
* `Papers.«arxiv-2604.02518».survivalProb_eq_integral_stopped_const`
* `Papers.«arxiv-2604.02518».survivalProb_eq_integral_stopped_of_countable`
* `Papers.«arxiv-2604.02518».measure_capitalProcess_one_neg_pos`
* `Papers.«arxiv-2604.02518».continuousOn_survivalProb_Ici`
* `Papers.«arxiv-2604.02518».survivalProb_eq_integral_stopped`

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:existence}`):
  - `\label{thm:DPP}` (Theorem 1): `survivalProb_eq_integral_stopped`,
    `survivalProb_eq_integral_stopped_const`, `survivalProb_eq_integral_stopped_of_countable`.
  - Continuity of $\Phi$ on $[0, \infty)$: `continuousOn_survivalProb_Ici`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

private def isGoodPath (ω : SampleSpace) : Prop :=
  Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop ∧
    (∀ k : ℕ, 0 ≤ jumpSize ω k) ∧ (∀ k : ℕ, 0 < interarrivalTime ω k)

private def preJumpLevel (p : ModelParams) (u : ℝ) (k : ℕ) (ω : SampleSpace) : ℝ :=
  u - p.c * (∫ v in (0 : ℝ)..(arrivalTime ω k), (gbmFactor p v ω)⁻¹) +
    ∑ j ∈ Finset.range k, (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j

private lemma ae_isGoodPath (p : ModelParams) : ∀ᵐ ω ∂p.sampleMeasure, isGoodPath ω := by
  filter_upwards [ae_tendsto_arrival_nnInterarrival p, ae_forall_jumpSize_nonneg p,
    ae_forall_interarrivalTime_pos p] with ω h1 h2 h3; exact ⟨h1, h2, h3⟩

private lemma measurable_inv_gbmFactor_uncurry (p : ModelParams) :
    Measurable (fun q : ℝ × SampleSpace ↦ (gbmFactor p q.1 q.2)⁻¹) := by
  rw [show (fun q : ℝ × SampleSpace ↦ (gbmFactor p q.1 q.2)⁻¹) = fun q ↦
      (Real.exp ((p.a - p.σ ^ 2 / 2) * q.1 + p.σ * brownianDriver q.2 q.1.toNNReal))⁻¹ from
    funext fun q ↦ by rw [gbmFactor_def]]
  exact (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).add
    (measurable_const.mul measurable_uncurry_brownianDriver))).inv

private lemma measurable_integral_inv_gbmFactor_comp (p : ModelParams) {α : Type*}
    [MeasurableSpace α] {τ : α → ℝ} {f : α → SampleSpace} (hτ : Measurable τ)
    (hτ_nn : ∀ a, 0 ≤ τ a) (hf : Measurable f) :
    Measurable (fun a ↦ ∫ v in (0 : ℝ)..(τ a), (gbmFactor p v (f a))⁻¹) := by
  have hcond : Measurable (fun q : ℝ × α ↦
      if 0 < q.1 ∧ q.1 ≤ τ q.2 then (gbmFactor p q.1 (f q.2))⁻¹ else 0) :=
    ((measurable_inv_gbmFactor_uncurry p).comp (measurable_fst.prodMk (hf.comp measurable_snd))).ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (hτ.comp measurable_snd))) measurable_const
  rw [show (fun a ↦ ∫ v in (0 : ℝ)..(τ a), (gbmFactor p v (f a))⁻¹) = fun a ↦
      ∫ v, if 0 < v ∧ v ≤ τ a then (gbmFactor p v (f a))⁻¹ else 0 from funext fun a ↦ by
    rw [intervalIntegral.integral_of_le (hτ_nn a), ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      by_cases hv : v ∈ Ioc 0 (τ a)
      · rw [indicator_of_mem hv]; simp [hv.1, hv.2]
      · rw [indicator_of_notMem hv]; simp only [mem_Ioc] at hv; simp [hv])]
  exact hcond.stronglyMeasurable.integral_prod_left'.measurable

private lemma measurable_preJumpLevel (p : ModelParams) (u : ℝ) (k : ℕ) :
    Measurable (preJumpLevel p u k) :=
  (measurable_const.sub (measurable_const.mul (measurable_integral_inv_gbmFactor_comp p
    (measurable_arrivalTime k) (fun ω ↦ arrivalTime_nonneg ω k) measurable_id))).add
    (Finset.measurable_sum _ fun j _ ↦
      ((measurable_inv_gbmFactor_uncurry p).comp
        ((measurable_arrivalTime j).prodMk measurable_id)).mul (measurable_jumpSize j))

private lemma integral_inv_gbmFactor_pos_of_lt (p : ModelParams) (ω : SampleSpace) {a b : ℝ}
    (hab : a < b) :
    0 < (∫ v in (0 : ℝ)..b, (gbmFactor p v ω)⁻¹) - ∫ v in (0 : ℝ)..a, (gbmFactor p v ω)⁻¹ := by
  have hc : Continuous (fun v : ℝ ↦ (gbmFactor p v ω)⁻¹) :=
    (continuous_gbmFactor p ω).inv₀ fun v ↦ (gbmFactor_pos p v ω).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b), add_sub_cancel_left]
  exact intervalIntegral.integral_pos hab hc.continuousOn
    (fun v _ ↦ inv_nonneg.mpr (gbmFactor_pos p v ω).le)
    ⟨a, left_mem_Icc.mpr hab.le, inv_pos.mpr (gbmFactor_pos p a ω)⟩

private lemma tendsto_capitalProcess_init (p : ModelParams) (u : ℝ) (r : ℝ) (ω : SampleSpace)
    {seq : ℕ → ℝ} (hseq : Tendsto seq atTop (𝓝 u)) :
    Tendsto (fun n ↦ capitalProcess p (seq n) r ω) atTop (𝓝 (capitalProcess p u r ω)) := by
  rw [show (fun n ↦ capitalProcess p (seq n) r ω) = fun n ↦
      capitalProcess p u r ω + (seq n - u) * gbmFactor p r ω from
    funext fun n ↦ by rw [capitalProcess_def, capitalProcess_def]; ring]
  have h0 : Tendsto (fun n ↦ (seq n - u) * gbmFactor p r ω) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      (hseq.sub (tendsto_const_nhds (x := u))).mul (tendsto_const_nhds (x := gbmFactor p r ω))
  simpa only [add_zero] using (tendsto_const_nhds (x := capitalProcess p u r ω)).add h0

private lemma ruinTime_gt_iff_on_goodPath (p : ModelParams) {u : ℝ} (hu : 0 < u) (s : ℝ≥0)
    {ω : SampleSpace} (hnonexp : Tendsto (fun n ↦ arrival nnInterarrival n ω) atTop atTop)
    (hjump : ∀ k : ℕ, 0 ≤ jumpSize ω k) :
    (s : WithTop ℝ≥0) < ruinTime p u ω ↔
      0 < capitalProcess p u (s : ℝ) ω ∧
        ∀ k : ℕ, arrivalTime ω k ≤ (s : ℝ) → 0 ≤ preJumpLevel p u k ω := by
  have hnonexp_real := tendsto_arrivalTime_of_nonexp hnonexp
  let contPart : ℝ → ℝ := fun r ↦ u - p.c * (∫ v in (0 : ℝ)..r, (gbmFactor p v ω)⁻¹)
  have hinv_cont : Continuous (fun v : ℝ ↦ (gbmFactor p v ω)⁻¹) :=
    (continuous_gbmFactor p ω).inv₀ fun v ↦ (gbmFactor_pos p v ω).ne'
  have hcont : Continuous contPart := continuous_const.sub (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hinv_cont.intervalIntegrable a b) 0))
  have hcont_anti : ∀ {a b : ℝ}, a < b → contPart b < contPart a := fun hab ↦ by
    have hpos := mul_pos p.c_pos (integral_inv_gbmFactor_pos_of_lt p ω hab)
    dsimp [contPart]; linarith
  have hcap_le_iff : ∀ t : ℝ≥0, capitalProcess p u (t : ℝ) ω ≤ 0 ↔
      contPart (t : ℝ) + jumpSum p (t : ℝ) ω ≤ 0 := fun t ↦ by
    rw [capitalProcess_def, ← jumpSum_def]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h (gbmFactor_pos p (t : ℝ) ω),
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos (gbmFactor_pos p (t : ℝ) ω).le h⟩
  constructor
  · intro hs_gt
    refine ⟨capitalProcess_pos_of_le_lt_ruinTime p u le_rfl ω hs_gt, fun k hks ↦ ?_⟩
    by_contra hLk; push Not at hLk; dsimp [preJumpLevel] at hLk
    have hk_pos : 0 < arrivalTime ω k := by
      by_contra hle0
      have hk0 : arrivalTime ω k = 0 := le_antisymm (not_lt.mp hle0) (arrivalTime_nonneg ω k)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
          (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (gbmFactor_pos p _ ω).le) (hjump j)
      rw [hk0, intervalIntegral.integral_same, mul_zero, sub_zero] at hLk; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (x := arrivalTime ω k)) (-(contPart (arrivalTime ω k) +
        ∑ j ∈ Finset.range k, (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j) / 2)
      (half_pos (neg_pos.mpr hLk))
    let t_real := max (arrivalTime ω k / 2) (arrivalTime ω k - δ / 2)
    have ht_lt : t_real < arrivalTime ω k :=
      max_lt (half_lt_self hk_pos) (sub_lt_self _ (half_pos hδ_pos))
    let t : ℝ≥0 := ⟨t_real, (lt_max_of_lt_left (half_pos hk_pos)).le⟩
    have hts : t ≤ s := NNReal.coe_le_coe.mp (ht_lt.le.trans hks)
    have ht_cap : capitalProcess p u (t : ℝ) ω ≤ 0 := by
      rw [hcap_le_iff]
      have hj_le : jumpSum p (t : ℝ) ω ≤
          ∑ j ∈ Finset.range k, (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j := by
        rw [jumpSum_def, ← (summable_jumpTerm p (t : ℝ) ω hnonexp_real).sum_add_tsum_nat_add k]
        have htail : (∑' i : ℕ, if arrivalTime ω (i + k) ≤ (t : ℝ) then
            (gbmFactor p (arrivalTime ω (i + k)) ω)⁻¹ * jumpSize ω (i + k) else 0) = 0 := by
          convert tsum_zero with i
          have hnot : ¬ arrivalTime ω (i + k) ≤ (t : ℝ) :=
            not_le.mpr (ht_lt.trans_le (arrivalTime_mono ω (Nat.le_add_left k i)))
          simp only [hnot, ite_false]
        rw [htail, add_zero]; refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr (gbmFactor_pos p _ ω).le) (hjump j)
      have hcd := abs_lt.mp (hδ (show dist (t : ℝ) (arrivalTime ω k) < δ by
        rw [Real.dist_eq]; change |t_real - arrivalTime ω k| < δ
        rw [abs_of_neg (sub_neg.mpr ht_lt)]
        linarith [le_max_right (arrivalTime ω k / 2) (arrivalTime ω k - δ / 2)]))
      change contPart (arrivalTime ω k) + _ < 0 at hLk; linarith
    exact not_lt_of_ge ((by rw [ruinTime_def]; exact sInf_le ⟨t, rfl, ht_cap⟩ :
      ruinTime p u ω ≤ t).trans (WithTop.coe_le_coe.mpr hts)) hs_gt
  · rintro ⟨hs0, hall⟩; by_contra hle; push Not at hle
    have hs0' : 0 < contPart (s : ℝ) + jumpSum p (s : ℝ) ω := pos_of_mul_pos_right
      (by rwa [capitalProcess_def, ← jumpSum_def] at hs0) (gbmFactor_pos p (s : ℝ) ω).le
    have hex_lt : ∃ t : ℝ≥0, t < s ∧ capitalProcess p u (t : ℝ) ω ≤ 0 := by
      by_contra hnone; push Not at hnone
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (s : ℝ)))
        ((contPart (s : ℝ) + jumpSum p (s : ℝ) ω) / 2) (half_pos hs0')
      let δ : ℝ≥0 := ⟨δ₀ / 2, by positivity⟩
      have hpos_all : ∀ r : ℝ≥0, r ≤ s + δ → 0 < capitalProcess p u (r : ℝ) ω := fun r hr ↦ by
        rcases le_or_gt r s with hrs | hsr
        · exact hrs.eq_or_lt.elim (fun h ↦ h ▸ hs0) (hnone r)
        · have hcd := abs_lt.mp (hδ₀ (show dist (r : ℝ) (s : ℝ) < δ₀ by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hsr))]
            have hr' : (r : ℝ) ≤ (s : ℝ) + δ₀ / 2 := hr; linarith))
          have hj := jumpSum_mono p (NNReal.coe_le_coe.mpr hsr.le) ω hjump hnonexp_real
          rw [capitalProcess_def, ← jumpSum_def]
          exact mul_pos (gbmFactor_pos p (r : ℝ) ω) (by linarith)
      have hruin_ge : ((s + δ : ℝ≥0) : WithTop ℝ≥0) ≤ ruinTime p u ω := by
        rw [ruinTime_def]; refine le_sInf ?_; rintro τ ⟨r, rfl, hr⟩
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hr (hpos_all r (WithTop.coe_lt_coe.mp hlt).le)
      exact not_lt_of_ge (hruin_ge.trans hle)
        (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right s (Subtype.mk_lt_mk.mpr (half_pos hδ₀_pos))))
    obtain ⟨t, hts, ht0⟩ := hex_lt; rw [hcap_le_iff] at ht0
    set k := renewalCountNat nnInterarrival t ω
    have htk : (t : ℝ) < arrivalTime ω k := by
      by_contra hle2; push Not at hle2
      exact lt_irrefl k ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mp hle2)
    have hks : arrivalTime ω k ≤ (s : ℝ) := by
      by_contra hgt; push Not at hgt
      have hjs_eq := jumpSum_eq_of_lt_nextArrival p (NNReal.coe_le_coe.mpr hts.le) hnonexp hgt
      have hanti := hcont_anti (NNReal.coe_lt_coe.mpr hts); linarith
    have hj_eq : jumpSum p (t : ℝ) ω =
        ∑ j ∈ Finset.range k, (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j := by
      rw [jumpSum_def, ← (summable_jumpTerm p (t : ℝ) ω hnonexp_real).sum_add_tsum_nat_add k]
      have htail : (∑' i : ℕ, if arrivalTime ω (i + k) ≤ (t : ℝ) then
          (gbmFactor p (arrivalTime ω (i + k)) ω)⁻¹ * jumpSize ω (i + k) else 0) = 0 := by
        convert tsum_zero with i
        have hnot : ¬ arrivalTime ω (i + k) ≤ (t : ℝ) := by
          rw [arrivalTime_le_iff_lt_renewalCountNat hnonexp]; omega
        simp only [hnot, ite_false]
      rw [htail, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(arrivalTime_le_iff_lt_renewalCountNat hnonexp j).mpr (Finset.mem_range.mp hj)]
    have hge0 := hall k hks; dsimp [preJumpLevel] at hge0; rw [← hj_eq] at hge0
    have hanti := hcont_anti htk
    change 0 ≤ contPart (arrivalTime ω k) + jumpSum p (t : ℝ) ω at hge0; linarith

/-- For `u > 0` and `s : ℝ≥0`, the survival event `{ω | (s : WithTop ℝ≥0) < ruinTime p u ω}`
coincides `p.sampleMeasure`-almost surely with a `riskFiltration s`-measurable set. -/
theorem ae_measurableSet_ruinTime_gt_riskFiltration (p : ModelParams) {u : ℝ} (hu : 0 < u)
    (s : ℝ≥0) :
    ∃ E : Set SampleSpace, MeasurableSet[riskFiltration s] E ∧
      {ω : SampleSpace | (s : WithTop ℝ≥0) < ruinTime p u ω} =ᵐ[p.sampleMeasure] E := by
  let L : ℕ → SampleSpace → ℝ := fun k ω ↦
    u - p.c * (∫ v in (0 : ℝ)..(min (arrivalTime ω k).toNNReal s : ℝ≥0), (gbmFactor p v ω)⁻¹) +
      ∑ j ∈ Finset.range k, if arrivalTime ω j ≤ (s : ℝ) then
        (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j else 0
  have hL_meas : ∀ k : ℕ, Measurable[riskFiltration s] (L k) := fun k ↦
    (measurable_const.sub (measurable_const.mul
      (measurable_integral_inv_gbmFactor_comp_riskFiltration p
        (measurable_truncArrival_riskFiltration s k) (fun _ ↦ min_le_right _ _)))).add
      (Finset.measurable_sum _ fun j _ ↦ measurable_jumpTerm_riskFiltration p s j)
  let E : Set SampleSpace := {ω | 0 < capitalProcess p u (s : ℝ) ω} ∩
    ⋂ k : ℕ, ({ω | arrivalTime ω k ≤ (s : ℝ)}ᶜ ∪ {ω | 0 ≤ L k ω})
  refine ⟨E, ((stronglyAdapted_capitalProcess p u s).measurable measurableSet_Ioi).inter
    (MeasurableSet.iInter fun k ↦ (measurableSet_arrivalTime_le_riskFiltration le_rfl k).compl.union
      (measurableSet_le measurable_const (hL_meas k))), ?_⟩
  filter_upwards [ae_isGoodPath p] with ω ⟨hnonexp, hjump, _⟩
  refine (ruinTime_gt_iff_on_goodPath p hu s hnonexp hjump).trans ?_
  simp only [E, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq,
    ← imp_iff_not_or]
  refine and_congr_right' (forall_congr' fun k ↦ imp_congr_right fun hks ↦ ?_)
  dsimp only [L, preJumpLevel]
  have hsum_eq : (∑ j ∈ Finset.range k, if arrivalTime ω j ≤ (s : ℝ) then
        (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j else 0) =
      ∑ j ∈ Finset.range k, (gbmFactor p (arrivalTime ω j) ω)⁻¹ * jumpSize ω j :=
    Finset.sum_congr rfl fun j hj ↦
      ite_eq_left ((arrivalTime_mono ω (Finset.mem_range.mp hj).le).trans hks)
  rw [NNReal.coe_min, Real.coe_toNNReal _ (arrivalTime_nonneg ω k), min_eq_left hks, hsum_eq]

private lemma ae_measurableSet_ruinTime_eq_top (p : ModelParams) (v : ℝ) :
    ∃ G : Set SampleSpace, MeasurableSet G ∧
      {ω : SampleSpace | ruinTime p v ω = ⊤} =ᵐ[p.sampleMeasure] G := by
  refine ⟨⋂ r : ℚ, ⋂ (_ : 0 ≤ r), {ω | 0 < capitalProcess p v (r : ℝ) ω},
    MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ ?_, ?_⟩
  · have hrr : ((r : ℝ).toNNReal : ℝ) = (r : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hr)
    have hm : Measurable (fun ω : SampleSpace ↦ capitalProcess p v ((r : ℝ).toNNReal : ℝ) ω) :=
      (stronglyAdapted_capitalProcess p v (r : ℝ).toNNReal).measurable.mono
        (riskFiltration.le _) le_rfl
    rw [hrr] at hm
    exact measurableSet_lt measurable_const hm
  · filter_upwards [ae_tendsto_arrival_nnInterarrival p] with ω hnonexp
    simp only [mem_ofPred_eq, mem_iInter]
    exact ruinTime_eq_top_iff_rat_pos p v hnonexp

private lemma setIntegral_survival_eq_setIntegral_stopped_const (p : ModelParams) {u : ℝ}
    (hu : 0 < u) (s : ℝ≥0) {A : Set SampleSpace} (hA : MeasurableSet[riskFiltration s] A) :
    ∫ ω in A, ({ω' : SampleSpace | ruinTime p u ω' = ⊤}.indicator 1 ω : ℝ) ∂p.sampleMeasure =
      ∫ ω in A,
        survivalProb p (stoppedCapitalAtRuin p u (fun _ ↦ (s : WithTop ℝ≥0)) ω)
        ∂p.sampleMeasure := by
  obtain ⟨E, hE_meas, hE_ae⟩ := ae_measurableSet_ruinTime_gt_riskFiltration p hu s
  let B := A ∩ E; have hB_meas : MeasurableSet[riskFiltration s] B := hA.inter hE_meas
  let posSet : Set (ℝ × SampleSpace) :=
    {q | ∀ r : ℚ, 0 ≤ r → 0 < capitalProcess p q.1 (r : ℝ) q.2}
  let f : ℝ × SampleSpace → ℝ := posSet.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator <| by
    rw [show posSet = ⋂ r : ℚ, ⋂ (_ : 0 ≤ r),
      {q : ℝ × SampleSpace | 0 < capitalProcess p q.1 (r : ℝ) q.2} by ext q; simp [posSet]]
    refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ ?_
    have hrr : ((r : ℝ).toNNReal : ℝ) = (r : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hr)
    refine measurableSet_lt measurable_const ?_
    rw [show (fun q : ℝ × SampleSpace ↦ capitalProcess p q.1 (r : ℝ) q.2) = fun q ↦
        q.1 * gbmFactor p (r : ℝ) q.2 + capitalProcess p 0 ((r : ℝ).toNNReal : ℝ) q.2 from
      funext fun q ↦ by rw [hrr, capitalProcess_def, capitalProcess_def]; ring]
    exact (measurable_fst.mul ((measurable_gbmFactor p (r : ℝ)).comp measurable_snd)).add
      (((stronglyAdapted_capitalProcess p 0 (r : ℝ).toNNReal).measurable.mono
        (riskFiltration.le _) le_rfl).comp measurable_snd)
  have hf_int : ∀ v : ℝ, ∫ ω', f (v, ω') ∂p.sampleMeasure = survivalProb p v := fun v ↦ by
    by_cases hv : 0 < v
    · obtain ⟨Gv, hGv_meas, hGv_ae⟩ := ae_measurableSet_ruinTime_eq_top p v
      rw [survivalProb_def, ite_eq_left hv, measureReal_congr hGv_ae,
        ← integral_indicator_one hGv_meas]
      refine integral_congr_ae ?_
      filter_upwards [ae_tendsto_arrival_nnInterarrival p, hGv_ae] with ω hnonexp hGv
      have hiff := (ruinTime_eq_top_iff_rat_pos p v hnonexp).symm.trans hGv
      by_cases hG : ω ∈ Gv
      · rw [indicator_of_mem hG, show f (v, ω) = 1 from indicator_of_mem (hiff.mpr hG) _]; rfl
      · rw [indicator_of_notMem hG, show f (v, ω) = 0 from indicator_of_notMem (mt hiff.mp hG) _]
    · push Not at hv; rw [survivalProb_of_nonpos p hv]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_forall_interarrivalTime_pos p] with ω' hpos
      refine indicator_of_notMem (fun hall ↦ ?_) _
      have h0 := hall 0 le_rfl
      rw [Rat.cast_zero, capitalProcess_zero_of_firstArrival_pos p v ω'
        (by rw [arrivalTime_def, Finset.sum_range_one]; exact hpos 0)] at h0; linarith
  have hshift_mp := (shiftSampleSpace_rect_and_indep p s).1
  have hint_f : Integrable (fun ω ↦ f (capitalProcess p u (s : ℝ) ω, shiftSampleSpace s ω))
      p.sampleMeasure :=
    Integrable.of_bound (hf_meas.comp (((stronglyAdapted_capitalProcess p u s).measurable.mono
      (riskFiltration.le s) le_rfl).prodMk hshift_mp.measurable)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        dsimp [f]; by_cases h : (capitalProcess p u (s : ℝ) ω, shiftSampleSpace s ω) ∈ posSet <;>
          simp [h])
  have hce := condExp_comp_prodMk_ae_eq_integral_of_indep (riskFiltration.le s)
    (stronglyAdapted_capitalProcess p u s).measurable hshift_mp.measurable
    (shiftSampleSpace_rect_and_indep p s).2 hf_meas.stronglyMeasurable hint_f
  have hA_m : MeasurableSet A := riskFiltration.le s _ hA
  have hB_m : MeasurableSet B := riskFiltration.le s _ hB_meas
  have hB_int : ∫ ω in B, f (capitalProcess p u (s : ℝ) ω, shiftSampleSpace s ω) ∂p.sampleMeasure =
      ∫ ω in B, survivalProb p (capitalProcess p u (s : ℝ) ω) ∂p.sampleMeasure := by
    rw [← setIntegral_condExp (riskFiltration.le s) hint_f hB_meas]
    refine setIntegral_congr_ae hB_m ?_
    filter_upwards [hce] with ω hω _; rw [hω, hshift_mp.map_eq, hf_int]
  have hLHS : ∫ ω in A, ({ω' : SampleSpace | ruinTime p u ω' = ⊤}.indicator 1 ω : ℝ)
        ∂p.sampleMeasure =
      ∫ ω in B, f (capitalProcess p u (s : ℝ) ω, shiftSampleSpace s ω) ∂p.sampleMeasure := by
    rw [← integral_indicator hA_m, ← integral_indicator hB_m]; refine integral_congr_ae ?_
    filter_upwards [ae_isGoodPath p, hE_ae] with ω ⟨hnonexp, _⟩ hEω
    by_cases hAω : ω ∈ A
    · by_cases hE_in : ω ∈ E
      · have hsω : (s : WithTop ℝ≥0) < ruinTime p u ω := hEω.mpr hE_in
        have hshift := (ruinTime_eq_top_iff_shift_of_lt p u s ω hnonexp hsω).2
        have hgood' : Tendsto (fun n ↦ arrival nnInterarrival n (shiftSampleSpace s ω))
            atTop atTop := by
          have h1' : Tendsto (fun i ↦ (s : ℝ) + arrivalTime (shiftSampleSpace s ω) i)
              atTop atTop := by
            rw [show (fun i ↦ (s : ℝ) + arrivalTime (shiftSampleSpace s ω) i) = fun i ↦
                arrivalTime ω (i + renewalCountNat nnInterarrival s ω) from
              funext fun i ↦ by rw [Nat.add_comm]; exact arrivalTime_shiftSampleSpace hnonexp i]
            exact (tendsto_arrivalTime_of_nonexp hnonexp).comp (tendsto_add_atTop_nat _)
          rw [tendsto_atTop] at h1' ⊢; intro b
          obtain ⟨N, hN⟩ := eventually_atTop.mp (h1' ((b : ℝ) + (s : ℝ) + 1))
          refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
          cases n with
          | zero => omega
          | succ m =>
            rw [← NNReal.coe_le_coe, coe_arrival_nnInterarrival_succ]
            have := hN m (by omega); linarith
        have hiff := ruinTime_eq_top_iff_rat_pos p (capitalProcess p u (s : ℝ) ω) hgood'
        rw [indicator_of_mem hAω, indicator_of_mem (show ω ∈ B from ⟨hAω, hE_in⟩)]
        by_cases hr : ruinTime p u ω = ⊤
        · rw [indicator_of_mem hr, show f (capitalProcess p u (s : ℝ) ω, shiftSampleSpace s ω) = 1
            from indicator_of_mem (hiff.mp (hshift.mp hr)) _]; rfl
        · rw [indicator_of_notMem hr, show f (capitalProcess p u (s : ℝ) ω, shiftSampleSpace s ω) =
            0 from indicator_of_notMem (mt hiff.mpr (mt hshift.mpr hr)) _]
      · rw [indicator_of_mem hAω, indicator_of_notMem (show ω ∉ B from fun h ↦ hE_in h.2),
          indicator_of_notMem (ne_of_lt (lt_of_le_of_lt (not_lt.mp (mt hEω.mp hE_in))
            (WithTop.coe_lt_top s)))]
    · simp [hAω, show ω ∉ B from fun h ↦ hAω h.1]
  have hRHS : ∫ ω in A,
      survivalProb p (stoppedCapitalAtRuin p u (fun _ ↦ (s : WithTop ℝ≥0)) ω) ∂p.sampleMeasure =
      ∫ ω in B, survivalProb p (capitalProcess p u (s : ℝ) ω) ∂p.sampleMeasure := by
    rw [← integral_indicator hA_m, ← integral_indicator hB_m]; refine integral_congr_ae ?_
    filter_upwards [ae_isGoodPath p, hE_ae] with ω ⟨hnonexp, hjump, _⟩ hEω
    by_cases hAω : ω ∈ A
    · by_cases hE_in : ω ∈ E
      · rw [indicator_of_mem hAω, indicator_of_mem (show ω ∈ B from ⟨hAω, hE_in⟩),
          stoppedCapitalAtRuin_def, min_eq_left (hEω.mpr hE_in).le]; rfl
      · have hsω : ruinTime p u ω ≤ (s : WithTop ℝ≥0) := not_lt.mp (mt hEω.mp hE_in)
        rw [indicator_of_mem hAω, indicator_of_notMem (show ω ∉ B from fun h ↦ hE_in h.2),
          survivalProb_stoppedCapitalAtRuin_eq_zero_of_ruinTime_le p u _ ω hjump
            (tendsto_arrivalTime_of_nonexp hnonexp)
            (lt_of_le_of_lt hsω (WithTop.coe_lt_top s)) hsω]
    · simp [hAω, show ω ∉ B from fun h ↦ hAω h.1]
  rw [hLHS, hB_int, hRHS]

/-- Dynamic programming identity (`\label{thm:DPP}`) at deterministic times `s ≥ 0`. -/
theorem survivalProb_eq_integral_stopped_const (p : ModelParams) {u : ℝ} (hu : 0 < u) (s : ℝ≥0) :
    survivalProb p u =
      ∫ ω, survivalProb p (stoppedCapitalAtRuin p u (fun _ ↦ (s : WithTop ℝ≥0)) ω)
        ∂p.sampleMeasure := by
  obtain ⟨Gu, hGu_meas, hGu_ae⟩ := ae_measurableSet_ruinTime_eq_top p u
  rw [← setIntegral_univ (f := fun ω ↦ survivalProb p (stoppedCapitalAtRuin p u _ ω)),
    ← setIntegral_survival_eq_setIntegral_stopped_const p hu s
      (@MeasurableSet.univ _ (riskFiltration s)),
    setIntegral_univ, survivalProb_def, ite_eq_left hu, measureReal_congr hGu_ae,
    ← integral_indicator_one hGu_meas]
  refine integral_congr_ae ?_; filter_upwards [hGu_ae] with ω hω
  by_cases h : ω ∈ Gu
  · rw [indicator_of_mem h, indicator_of_mem (hω.mpr h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hω.mp h)]

private lemma ae_measurable_stopped_of_countable (p : ModelParams) {u : ℝ} (hu : 0 < u)
    {θ : SampleSpace → WithTop ℝ≥0} (hθ : IsStoppingTime riskFiltration θ)
    (hfin : ∀ ω, θ ω ≠ ⊤) (hcount : (range θ).Countable) :
    ∃ g : SampleSpace → ℝ, Measurable g ∧ (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) ∧
      (fun ω ↦ survivalProb p (stoppedCapitalAtRuin p u θ ω)) =ᵐ[p.sampleMeasure] g ∧
      ∀ s : ℝ≥0, ∫ ω in {ω | θ ω = (s : WithTop ℝ≥0)}, g ω ∂p.sampleMeasure =
        ∫ ω in {ω | θ ω = (s : WithTop ℝ≥0)},
          ({ω' : SampleSpace | ruinTime p u ω' = ⊤}.indicator 1 ω : ℝ) ∂p.sampleMeasure := by
  let S := {s : ℝ≥0 // ∃ ω, θ ω = (s : WithTop ℝ≥0)}
  have hS_count : Countable S := by
    have : Countable (range θ) := hcount.to_subtype
    exact Function.Injective.countable (f := fun s : S ↦ (⟨(s.1 : WithTop ℝ≥0), s.2⟩ : range θ))
      fun _ _ h ↦ Subtype.ext (WithTop.coe_inj.mp (Subtype.mk.inj h))
  let E : S → Set SampleSpace := fun s ↦ {ω | θ ω = (s.1 : WithTop ℝ≥0)}
  have hE_meas : ∀ s : S, MeasurableSet[riskFiltration s.1] (E s) := fun s ↦ hθ.measurableSet_eq s.1
  have hE_m : ∀ s : S, MeasurableSet (E s) := fun s ↦ riskFiltration.le s.1 _ (hE_meas s)
  have hE_disj : Pairwise (Disjoint on E) := fun a b hab ↦ disjoint_left.2 fun ω ha hb ↦
    hab (Subtype.ext (WithTop.coe_inj.mp ((ha : θ ω = (a.1 : WithTop ℝ≥0)).symm.trans hb)))
  have hR_ex : ∀ s : S, ∃ R_s : Set SampleSpace, MeasurableSet R_s ∧
      {ω : SampleSpace | (s.1 : WithTop ℝ≥0) < ruinTime p u ω} =ᵐ[p.sampleMeasure] R_s := by
    intro s; obtain ⟨R_s, hRm, hRae⟩ := ae_measurableSet_ruinTime_gt_riskFiltration p hu s.1
    exact ⟨R_s, riskFiltration.le s.1 _ hRm, hRae⟩
  choose R_set hR_meas hR_ae using hR_ex
  let g : SampleSpace → ℝ := fun ω ↦ ∑' s : S,
    (E s ∩ R_set s).indicator (fun ω' ↦ survivalProb p (capitalProcess p u (s.1 : ℝ) ω')) ω
  have hsing : ∀ ω, ∃ s₀ : S, ω ∈ E s₀ := fun ω ↦
    ⟨⟨(θ ω).untopA, ω, (coe_untopA_eq (hfin ω)).symm⟩, (coe_untopA_eq (hfin ω)).symm⟩
  have hg_meas : Measurable g := Measurable.tsum fun s ↦
    ((survivalProb_mono p).measurable.comp ((stronglyAdapted_capitalProcess p u s.1).measurable.mono
      (riskFiltration.le s.1) le_rfl)).indicator ((hE_m s).inter (hR_meas s))
  have hg_bnd : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := fun ω ↦ by
    obtain ⟨s₀, hs₀⟩ := hsing ω
    refine ⟨tsum_nonneg fun s ↦ indicator_nonneg (fun _ _ ↦ survivalProb_nonneg p _) _, ?_⟩
    dsimp only [g]; rw [tsum_eq_single s₀]
    · exact indicator_le' (fun _ _ ↦ survivalProb_le_one p _) (fun _ _ ↦ zero_le_one) ω
    · intro s hs; exact indicator_of_notMem (show ω ∉ E s ∩ R_set s from
        fun h ↦ disjoint_left.1 (hE_disj hs) h.1 hs₀) _
  have hae_g : (fun ω ↦ survivalProb p (stoppedCapitalAtRuin p u θ ω)) =ᵐ[p.sampleMeasure] g := by
    filter_upwards [ae_isGoodPath p, ae_all_iff.mpr hR_ae]
      with ω ⟨hnonexp, hjump, _⟩ hall
    obtain ⟨s₀, hs₀⟩ := hsing ω; dsimp only [g]; rw [tsum_eq_single s₀]
    · by_cases hsruin : (s₀.1 : WithTop ℝ≥0) < ruinTime p u ω
      · rw [indicator_of_mem (show ω ∈ E s₀ ∩ R_set s₀ from ⟨hs₀, (hall s₀).mp hsruin⟩),
          stoppedCapitalAtRuin_def, hs₀, min_eq_left hsruin.le]; rfl
      · rw [indicator_of_notMem (show ω ∉ E s₀ ∩ R_set s₀ from fun h ↦ hsruin ((hall s₀).mpr h.2)),
          survivalProb_stoppedCapitalAtRuin_eq_zero_of_ruinTime_le p u θ ω hjump
            (tendsto_arrivalTime_of_nonexp hnonexp)
            (lt_of_le_of_lt (not_lt.mp hsruin) (WithTop.coe_lt_top _)) (hs₀ ▸ not_lt.mp hsruin)]
    · intro s hs; exact indicator_of_notMem (show ω ∉ E s ∩ R_set s from
        fun h ↦ disjoint_left.1 (hE_disj hs) h.1 hs₀) _
  refine ⟨g, hg_meas, hg_bnd, hae_g, fun s ↦ ?_⟩
  by_cases hne : ∃ ω, θ ω = (s : WithTop ℝ≥0)
  · let s' : S := ⟨s, hne⟩
    rw [setIntegral_survival_eq_setIntegral_stopped_const p hu s (hE_meas s')]
    refine setIntegral_congr_ae (hE_m s') ?_
    filter_upwards [ae_isGoodPath p, hR_ae s'] with ω ⟨hnonexp, hjump, _⟩ hRs hωs
    dsimp only [g]; rw [tsum_eq_single s']
    · by_cases hsruin : (s : WithTop ℝ≥0) < ruinTime p u ω
      · rw [indicator_of_mem (show ω ∈ E s' ∩ R_set s' from ⟨hωs, hRs.mp hsruin⟩),
          stoppedCapitalAtRuin_def, min_eq_left hsruin.le]; rfl
      · rw [indicator_of_notMem (show ω ∉ E s' ∩ R_set s' from fun h ↦ hsruin (hRs.mpr h.2)),
          survivalProb_stoppedCapitalAtRuin_eq_zero_of_ruinTime_le p u _ ω hjump
            (tendsto_arrivalTime_of_nonexp hnonexp)
            (lt_of_le_of_lt (not_lt.mp hsruin) (WithTop.coe_lt_top _)) (not_lt.mp hsruin)]
    · intro t ht; exact indicator_of_notMem (show ω ∉ E t ∩ R_set t from
        fun h ↦ disjoint_left.1 (hE_disj ht) h.1 hωs) _
  · rw [show {ω | θ ω = (s : WithTop ℝ≥0)} = ∅ by ext ω; exact ⟨fun h ↦ hne ⟨ω, h⟩, False.elim⟩,
      setIntegral_empty, setIntegral_empty]

/-- Dynamic programming identity (`\label{thm:DPP}`) for finite `riskFiltration`-stopping times
`θ` with countable range. -/
theorem survivalProb_eq_integral_stopped_of_countable (p : ModelParams) {u : ℝ} (hu : 0 < u)
    {θ : SampleSpace → WithTop ℝ≥0} (hθ : IsStoppingTime riskFiltration θ)
    (hfin : ∀ ω, θ ω ≠ ⊤) (hcount : (range θ).Countable) :
    survivalProb p u =
      ∫ ω, survivalProb p (stoppedCapitalAtRuin p u θ ω) ∂p.sampleMeasure := by
  obtain ⟨g, hg_meas, hg_bnd, hae_g, hpiece⟩ :=
    ae_measurable_stopped_of_countable p hu hθ hfin hcount
  let S := {s : ℝ≥0 // ∃ ω, θ ω = (s : WithTop ℝ≥0)}
  have hS_count : Countable S := by
    have : Countable (range θ) := hcount.to_subtype
    exact Function.Injective.countable (f := fun s : S ↦ (⟨(s.1 : WithTop ℝ≥0), s.2⟩ : range θ))
      fun _ _ h ↦ Subtype.ext (WithTop.coe_inj.mp (Subtype.mk.inj h))
  let E : S → Set SampleSpace := fun s ↦ {ω | θ ω = (s.1 : WithTop ℝ≥0)}
  have hE_m : ∀ s : S, MeasurableSet (E s) := fun s ↦
    riskFiltration.le s.1 _ (hθ.measurableSet_eq s.1)
  have hE_disj : Pairwise (Disjoint on E) := fun a b hab ↦ disjoint_left.2 fun ω ha hb ↦
    hab (Subtype.ext (WithTop.coe_inj.mp ((ha : θ ω = (a.1 : WithTop ℝ≥0)).symm.trans hb)))
  have hE_union : (⋃ s : S, E s) = univ := by
    ext ω; simp only [mem_iUnion, E, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨⟨(θ ω).untopA, ω, (coe_untopA_eq (hfin ω)).symm⟩, (coe_untopA_eq (hfin ω)).symm⟩
  have hint_g : Integrable g p.sampleMeasure := Integrable.of_bound hg_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bnd ω).1]; exact (hg_bnd ω).2)
  obtain ⟨Gu, hGu_meas, hGu_ae⟩ := ae_measurableSet_ruinTime_eq_top p u
  rw [integral_congr_ae hae_g, ← setIntegral_univ (f := g), ← hE_union,
    integral_iUnion hE_m hE_disj hint_g.integrableOn]
  have hterm : ∀ s : S, ∫ ω in E s, g ω ∂p.sampleMeasure =
      ∫ ω in E s, Gu.indicator (fun _ ↦ (1 : ℝ)) ω ∂p.sampleMeasure := fun s ↦ by
    rw [hpiece s.1]; refine setIntegral_congr_ae (hE_m s) ?_
    filter_upwards [hGu_ae] with ω hω _
    by_cases h : ω ∈ Gu
    · rw [indicator_of_mem (hω.mpr h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (mt hω.mp h), indicator_of_notMem h]
  simp_rw [hterm]
  rw [← integral_iUnion hE_m hE_disj (Integrable.of_bound
      (measurable_const.indicator hGu_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ Gu <;> simp [h])).integrableOn,
    hE_union, setIntegral_univ]
  change survivalProb p u = ∫ ω, Gu.indicator (1 : SampleSpace → ℝ) ω ∂p.sampleMeasure
  rw [integral_indicator_one hGu_meas, ← measureReal_congr hGu_ae, survivalProb_def, ite_eq_left hu]

/-- For every initial capital `u : ℝ`, the capital process hits negative values at time `1` with
strictly positive probability. -/
theorem measure_capitalProcess_one_neg_pos (p : ModelParams) (u : ℝ) :
    0 < p.sampleMeasure {ω : SampleSpace | capitalProcess p u 1 ω < 0} := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have : IsProbabilityMeasure p.jumpMeasure := p.isProbabilityMeasure_jumpMeasure
  let C := |p.a - p.σ ^ 2 / 2| + |Real.log (2 * max u 1 / p.c)| + 1
  let M : ℝ := 2 * C / p.σ + 2
  have htube := isBrownianReal_gluedWienerProcess.measure_tube_drift_pos
    zero_lt_one zero_lt_one (contDiff_const.mul contDiff_id : ContDiff ℝ 1 fun t ↦ -M * t) (by simp)
  let E_W := {x : ℕ → C(unitInterval, ℝ) |
    ∀ s ∈ Icc (0 : ℝ≥0) 1, |gluedWienerProcess s x - (-M * (s : ℝ))| < 1}
  let E_lam := {y : ℕ → ℝ | 1 < y 0}
  have hlam_pos : 0 < (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) E_lam := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure p.lam) 0
    have h1 : (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) E_lam =
        (expMeasure p.lam) (Ioi 1) :=
      ((Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi).symm : _ =
        (Measure.map (fun y : ℕ → ℝ ↦ y 0) (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam))
          (Ioi 1)).trans (congrArg (· (Ioi 1)) hmp.map_eq)
    rw [h1, ← ofReal_measureReal, measureReal_Ioi_expMeasure p.lam_pos 1, ite_eq_left zero_le_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hprod_pos : 0 < p.sampleMeasure (E_W ×ˢ (E_lam ×ˢ univ)) := by
    rw [ModelParams.sampleMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    exact ENNReal.mul_pos htube.ne' hlam_pos.ne'
  refine hprod_pos.trans_le (measure_mono ?_)
  rintro ⟨x, y, z⟩ ⟨hx, hy, _⟩; rw [mem_ofPred_eq, capitalProcess_def]
  have harr0 : 1 < arrivalTime (x, y, z) 0 := by
    rw [arrivalTime_def, Finset.sum_range_one, interarrivalTime_def]
    exact hy.trans_le (le_max_right 0 (y 0))
  have hjs0 : (∑' k : ℕ, if arrivalTime (x, y, z) k ≤ 1 then
      (gbmFactor p (arrivalTime (x, y, z) k) (x, y, z))⁻¹ * jumpSize (x, y, z) k else 0) = 0 := by
    convert tsum_zero with k
    simp [not_le.mpr (harr0.trans_le (arrivalTime_mono (x, y, z) (Nat.zero_le k)))]
  have hinv_cont : Continuous (fun v : ℝ ↦ (gbmFactor p v (x, y, z))⁻¹) :=
    (continuous_gbmFactor p _).inv₀ fun v ↦ (gbmFactor_pos p v _).ne'
  have h2u_pos : 0 < 2 * max u 1 / p.c :=
    div_pos (mul_pos two_pos (lt_of_lt_of_le zero_lt_one (le_max_right u 1))) p.c_pos
  have hint_ge : max u 1 / p.c < ∫ v in (0 : ℝ)..1, (gbmFactor p v (x, y, z))⁻¹ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hinv_cont.intervalIntegrable 0 (1 / 2)) (hinv_cont.intervalIntegrable (1 / 2) 1)]
    have h1 : 0 ≤ ∫ v in (0 : ℝ)..(1 / 2), (gbmFactor p v (x, y, z))⁻¹ :=
      intervalIntegral.integral_nonneg (by norm_num)
        fun v _ ↦ inv_nonneg.mpr (gbmFactor_pos p v _).le
    have hlow : ∀ v ∈ Icc (1 / 2 : ℝ) 1, 2 * max u 1 / p.c < (gbmFactor p v (x, y, z))⁻¹ := by
      intro v hv
      have hxv := (abs_lt.mp (hx v.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hv.2⟩)).2
      rw [Real.coe_toNNReal v (by linarith [hv.1])] at hxv
      have hbr : brownianDriver (x, y, z) v.toNNReal ≤ -M / 2 + 1 := by
        rw [brownianDriver_def]
        have hM_nn : 0 ≤ M := add_nonneg
          (div_nonneg (mul_nonneg zero_le_two (by dsimp [C]; positivity)) p.σ_pos.le) zero_le_two
        nlinarith [hv.1]
      have hexp_arg : |Real.log (2 * max u 1 / p.c)| + 1 ≤
          -((p.a - p.σ ^ 2 / 2) * v + p.σ * brownianDriver (x, y, z) v.toNNReal) := by
        have habs1 : (p.a - p.σ ^ 2 / 2) * v ≤ |p.a - p.σ ^ 2 / 2| := (le_abs_self _).trans (by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) (abs_nonneg _)).trans_eq (mul_one _))
        have hσM : p.σ * (-M / 2 + 1) = -C := by dsimp [M]; field_simp [p.σ_pos.ne']; ring
        have hmul_le : p.σ * brownianDriver (x, y, z) v.toNNReal ≤ -C := by nlinarith [p.σ_pos]
        dsimp [C] at hmul_le; linarith
      rw [gbmFactor_def, ← Real.exp_neg]
      calc 2 * max u 1 / p.c = Real.exp (Real.log (2 * max u 1 / p.c)) :=
              (Real.exp_log h2u_pos).symm
        _ ≤ Real.exp |Real.log (2 * max u 1 / p.c)| := Real.exp_le_exp.mpr (le_abs_self _)
        _ < Real.exp (|Real.log (2 * max u 1 / p.c)| + 1) := Real.exp_lt_exp.mpr (lt_add_one _)
        _ ≤ Real.exp (-((p.a - p.σ ^ 2 / 2) * v + p.σ * brownianDriver (x, y, z) v.toNNReal)) :=
              Real.exp_le_exp.mpr hexp_arg
    have hlint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := 1 / 2) (b := 1) (by norm_num) continuousOn_const hinv_cont.continuousOn
      (fun v hv ↦ (hlow v ⟨hv.1.le, hv.2⟩).le)
      ⟨1 / 2, left_mem_Icc.mpr (by norm_num), hlow (1 / 2) (by norm_num)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlint
    have hhalf : (1 - 1 / 2 : ℝ) * (2 * max u 1 / p.c) = max u 1 / p.c := by ring
    linarith
  have hc_gt : u < p.c * ∫ v in (0 : ℝ)..1, (gbmFactor p v (x, y, z))⁻¹ := by
    have h1 := (div_lt_iff₀ p.c_pos).mp hint_ge; linarith [le_max_left u 1]
  rw [hjs0]; exact mul_neg_of_pos_of_neg (gbmFactor_pos p 1 _) (by linarith)

private lemma ae_preJumpLevel_ne_zero (p : ModelParams) (u : ℝ) :
    ∀ᵐ ω ∂p.sampleMeasure, ∀ k : ℕ, preJumpLevel p u k ω ≠ 0 := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have : IsProbabilityMeasure p.jumpMeasure := p.isProbabilityMeasure_jumpMeasure
  rw [ae_all_iff]; intro k
  let S : Set ℕ := {k}ᶜ
  let ins : (S → ℝ) × ℝ → ℕ → ℝ := fun q i ↦ if hi : i = k then q.2 else q.1 ⟨i, hi⟩
  have hins_meas : Measurable ins := measurable_pi_iff.2 fun i ↦ by
    by_cases hi : i = k
    · simp only [ins, hi, ↓reduceDIte]; exact measurable_snd
    · simp only [ins, hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : S)).comp measurable_fst
  have hins_mp : MeasurePreserving ins
      ((Measure.infinitePi fun _ : S ↦ expMeasure p.lam).prod (expMeasure p.lam))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) := by
    refine ⟨hins_meas, ?_⟩
    have hind_k : IndepFun (fun y : ℕ → ℝ ↦ S.domRestrict y) (fun y : ℕ → ℝ ↦ y k)
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) :=
      (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ expMeasure p.lam) disjoint_compl_left).comp
        measurable_id (measurable_pi_apply (⟨k, mem_singleton k⟩ : ({k} : Set ℕ)))
    have hpair : Measure.map (fun y : ℕ → ℝ ↦ (S.domRestrict y, y k))
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) =
        (Measure.infinitePi fun _ : S ↦ expMeasure p.lam).prod (expMeasure p.lam) := by
      rw [hind_k.map_prod_eq_prod_map_map (Set.measurable_restrict S).aemeasurable
          (measurable_pi_apply k).aemeasurable,
        Measure.infinitePi_map_restrict', Measure.infinitePi_map_eval]
    rw [← hpair, Measure.map_map hins_meas ((Set.measurable_restrict S).prodMk
      (measurable_pi_apply k)), show ins ∘ (fun y : ℕ → ℝ ↦ (S.domRestrict y, y k)) = id from
      funext fun y ↦ funext fun i ↦ by by_cases hi : i = k <;> simp [ins, hi], Measure.map_id]
  let Z := {ω : SampleSpace | preJumpLevel p u k ω = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_preJumpLevel p u k) measurable_const
  rw [ae_iff, show {ω : SampleSpace | ¬ preJumpLevel p u k ω ≠ 0} = Z by ext ω; simp [Z],
    ModelParams.sampleMeasure_def, Measure.prod_apply hZ_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hZ_meas)).mpr
    (ae_of_all _ fun x ↦ ?_)
  have hZx : MeasurableSet (Prod.mk x ⁻¹' Z) := hZ_meas.preimage measurable_prodMk_left
  change ((Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam).prod
    (Measure.infinitePi fun _ : ℕ ↦ p.jumpMeasure)) (Prod.mk x ⁻¹' Z) = 0
  rw [Measure.prod_apply_symm hZx]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hZx)).mpr (ae_of_all _ fun z ↦ ?_)
  let T_xz : Set (ℕ → ℝ) := (fun y ↦ (y, z)) ⁻¹' (Prod.mk x ⁻¹' Z)
  have hT_meas : MeasurableSet T_xz := hZx.preimage (measurable_id.prodMk measurable_const)
  have hT_pre : MeasurableSet (ins ⁻¹' T_xz) := hT_meas.preimage hins_meas
  change (Measure.infinitePi fun _ : ℕ ↦ expMeasure p.lam) T_xz = 0
  rw [← hins_mp.map_eq, Measure.map_apply hins_meas hT_meas, Measure.prod_apply hT_pre]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hT_pre)).mpr
    (ae_of_all _ fun yr ↦ ?_)
  let slice := Prod.mk yr ⁻¹' (ins ⁻¹' T_xz)
  change expMeasure p.lam slice = 0
  have hslice_sub : (slice ∩ Ioi 0).Subsingleton := by
    rintro y₁ ⟨hy₁, hy₁_pos⟩ y₂ ⟨hy₂, hy₂_pos⟩; by_contra hne
    wlog hlt : y₁ < y₂ generalizing y₁ y₂
    · exact this hy₂ hy₂_pos hy₁ hy₁_pos (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsum_eq : (∑ j ∈ Finset.range k,
          (gbmFactor p (arrivalTime (x, ins (yr, y₁), z) j) (x, ins (yr, y₁), z))⁻¹ *
            jumpSize (x, ins (yr, y₁), z) j) =
        ∑ j ∈ Finset.range k,
          (gbmFactor p (arrivalTime (x, ins (yr, y₂), z) j) (x, ins (yr, y₂), z))⁻¹ *
            jumpSize (x, ins (yr, y₂), z) j := Finset.sum_congr rfl fun j hj ↦ by
      have harr_j : arrivalTime (x, ins (yr, y₁), z) j = arrivalTime (x, ins (yr, y₂), z) j := by
        rw [arrivalTime_def, arrivalTime_def]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≠ k := by have := Finset.mem_range.mp hm; have := Finset.mem_range.mp hj; omega
        simp [interarrivalTime_def, ins, hmk]
      rw [harr_j, gbmFactor_def, gbmFactor_def, brownianDriver_def, brownianDriver_def,
        jumpSize_def, jumpSize_def]
    have harr_lt : arrivalTime (x, ins (yr, y₁), z) k < arrivalTime (x, ins (yr, y₂), z) k := by
      rw [arrivalTime_def, arrivalTime_def, Finset.sum_range_succ, Finset.sum_range_succ]
      have hinit : ∑ m ∈ Finset.range k, interarrivalTime (x, ins (yr, y₁), z) m =
          ∑ m ∈ Finset.range k, interarrivalTime (x, ins (yr, y₂), z) m :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
          simp [interarrivalTime_def, ins, hmk]
      have hk1 : interarrivalTime (x, ins (yr, y₁), z) k = y₁ := by
        simp [interarrivalTime_def, ins, max_eq_right (le_of_lt hy₁_pos)]
      have hk2 : interarrivalTime (x, ins (yr, y₂), z) k = y₂ := by
        simp [interarrivalTime_def, ins, max_eq_right (le_of_lt hy₂_pos)]
      linarith
    have hg_eq : ∀ v : ℝ, gbmFactor p v (x, ins (yr, y₁), z) =
        gbmFactor p v (x, ins (yr, y₂), z) := fun v ↦ by
      rw [gbmFactor_def, gbmFactor_def, brownianDriver_def, brownianDriver_def]
    have hL1 : preJumpLevel p u k (x, ins (yr, y₁), z) = 0 := hy₁
    have hL2 : preJumpLevel p u k (x, ins (yr, y₂), z) = 0 := hy₂
    dsimp only [preJumpLevel] at hL1 hL2; rw [hsum_eq] at hL1; simp_rw [← hg_eq] at hL1 hL2
    have hc_pos := mul_pos p.c_pos (integral_inv_gbmFactor_pos_of_lt p (x, ins (yr, y₁), z) harr_lt)
    linarith [mul_sub p.c (∫ v in (0 : ℝ)..arrivalTime (x, ins (yr, y₂), z) k,
      (gbmFactor p v (x, ins (yr, y₁), z))⁻¹)
      (∫ v in (0 : ℝ)..arrivalTime (x, ins (yr, y₁), z) k,
        (gbmFactor p v (x, ins (yr, y₁), z))⁻¹)]
  have hsub : slice ⊆ (slice ∩ Ioi 0) ∪ Iic 0 := fun y hy ↦
    (lt_or_ge 0 y).elim (fun h ↦ Or.inl ⟨hy, h⟩) Or.inr
  exact measure_mono_null hsub (measure_union_null (hslice_sub.measure_zero _)
    (measure_mono_null (fun y hy ↦ not_lt.mpr hy) (ae_iff.mp (ae_pos_expMeasure p.lam))))

private lemma finite_large_jumps_of_mono {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    {x : ℝ | 0 < x ∧ δ ≤ sInf (f '' Ioi x) - sSup (f '' Iio x)}.Finite := by
  by_contra hinf
  obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor (1 / δ) + 2)
  have hb : ∀ x : ℝ, BddBelow (f '' Ioi x) := fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; exact h0 _⟩
  have ha : ∀ x : ℝ, BddAbove (f '' Iio x) := fun _ ↦ ⟨1, by rintro _ ⟨_, _, rfl⟩; exact h1 _⟩
  have hbound : ∀ T : Finset ℝ, ∀ hTe : T.Nonempty,
      ∑ x ∈ T, (sInf (f '' Ioi x) - sSup (f '' Iio x)) ≤ sInf (f '' Ioi (T.max' hTe)) := by
    intro T; induction T using Finset.induction_on_max with
    | empty => intro hTe; simp at hTe
    | insert b U hbU ihU =>
      intro _; rw [Finset.sum_insert fun h ↦ lt_irrefl b (hbU b h)]
      rw [show (insert b U).max' (Finset.insert_nonempty b U) = b from le_antisymm
        (Finset.max'_le _ _ _ fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h.le)
          fun hyU ↦ (hbU y hyU).le) (Finset.le_max' _ _ (Finset.mem_insert_self b U))]
      by_cases hUe : U.Nonempty
      · have hlt : U.max' hUe < b := hbU _ (Finset.max'_mem U hUe)
        let mid := (U.max' hUe + b) / 2
        have hmid1 := csInf_le (hb (U.max' hUe))
          (mem_image_of_mem f (show U.max' hUe < mid by dsimp [mid]; linarith))
        have hmid2 := le_csSup (ha b) (mem_image_of_mem f (show mid < b by dsimp [mid]; linarith))
        have := ihU hUe; linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hUe; subst hUe
        simp only [Finset.sum_empty, add_zero]
        have := (h0 _).trans (le_csSup (ha b) (mem_image_of_mem f (show b - 1 ∈ Iio b from
          sub_one_lt b)))
        linarith
  have hSe : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_le : ∑ x ∈ S, (sInf (f '' Ioi x) - sSup (f '' Iio x)) ≤ 1 := (hbound S hSe).trans
    ((csInf_le (hb _) (mem_image_of_mem f (show S.max' hSe + 1 ∈ Ioi (S.max' hSe) from
      lt_add_one _))).trans (h1 _))
  have hsum_ge : (S.card : ℝ) * δ ≤ ∑ x ∈ S, (sInf (f '' Ioi x) - sSup (f '' Iio x)) := by
    calc (S.card : ℝ) * δ = ∑ _x ∈ S, δ := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx ↦ (hS_sub hx).2
  rw [hS_card] at hsum_ge
  have hmul := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (1 / δ)); push_cast at hsum_ge; nlinarith

/-- Continuity of the survival probability `survivalProb p` on `[0, ∞)`. -/
theorem continuousOn_survivalProb_Ici (p : ModelParams) :
    ContinuousOn (survivalProb p) (Ici 0) := by
  let rightLim : ℝ → ℝ := fun x ↦ sInf ((survivalProb p) '' Ioi x)
  let leftLim : ℝ → ℝ := fun x ↦ sSup ((survivalProb p) '' Iio x)
  let jumpAt : ℝ → ℝ := fun x ↦ rightLim x - leftLim x
  have hbb : ∀ x : ℝ, BddBelow ((survivalProb p) '' Ioi x) := fun _ ↦
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact survivalProb_nonneg p _⟩
  have hba : ∀ x : ℝ, BddAbove ((survivalProb p) '' Iio x) := fun _ ↦
    ⟨1, by rintro _ ⟨_, _, rfl⟩; exact survivalProb_le_one p _⟩
  have hjump_meas : Measurable jumpAt :=
    (show Monotone rightLim from fun x y hxy ↦ csInf_le_csInf (hbb x)
      ⟨_, mem_image_of_mem _ (show y + 1 ∈ Ioi y from lt_add_one y)⟩
      (image_mono fun _ hz ↦ hxy.trans_lt hz)).measurable.sub
    (show Monotone leftLim from fun x y hxy ↦ csSup_le_csSup (hba y)
      ⟨_, mem_image_of_mem _ (show x - 1 ∈ Iio x from sub_one_lt x)⟩
      (image_mono fun _ hz ↦ hz.trans_le hxy)).measurable
  have hjump_bnd : ∀ x : ℝ, 0 ≤ jumpAt x ∧ jumpAt x ≤ 1 := fun x ↦ by
    have hle : leftLim x ≤ rightLim x := csSup_le
      ⟨_, mem_image_of_mem _ (show x - 1 ∈ Iio x from sub_one_lt x)⟩ (by
        rintro _ ⟨a, ha, rfl⟩; exact le_csInf
          ⟨_, mem_image_of_mem _ (show x + 1 ∈ Ioi x from lt_add_one x)⟩
          (by rintro _ ⟨b, hb, rfl⟩; exact survivalProb_mono p (ha.trans hb).le))
    have hinf_le := (csInf_le (hbb x) (mem_image_of_mem (survivalProb p)
      (show x + 1 ∈ Ioi x from lt_add_one x))).trans (survivalProb_le_one p _)
    have hsup_ge := (survivalProb_nonneg p _).trans (le_csSup (hba x)
      (mem_image_of_mem (survivalProb p) (show x - 1 ∈ Iio x from sub_one_lt x)))
    exact ⟨sub_nonneg.mpr hle, by linarith⟩
  let Δ : ℝ := sSup (jumpAt '' Ioi 0)
  have hΔ_bdd : BddAbove (jumpAt '' Ioi 0) := ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (hjump_bnd x).2⟩
  have hΔ_nonneg : 0 ≤ Δ := (hjump_bnd 1).1.trans
    (le_csSup hΔ_bdd (mem_image_of_mem jumpAt (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)))
  have hΔ_zero : Δ = 0 := by
    by_contra hΔ_pos
    have hΔ_gt : 0 < Δ := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ_pos)
    obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀_gt⟩ := exists_lt_of_lt_csSup
      ⟨_, mem_image_of_mem jumpAt (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)⟩ (half_lt_self hΔ_gt)
    have hfin := finite_large_jumps_of_mono (survivalProb_nonneg p)
      (survivalProb_le_one p) (half_pos hΔ_gt)
    obtain ⟨u_star, hu_star_mem, hu_star_max⟩ := hfin.toFinset.exists_max_image jumpAt
      ⟨u₀, hfin.mem_toFinset.mpr ⟨hu₀, hu₀_gt.le⟩⟩
    obtain ⟨hu_star_pos, hu_star_ge⟩ := hfin.mem_toFinset.mp hu_star_mem
    have hΔ_eq : jumpAt u_star = Δ := le_antisymm
      (le_csSup hΔ_bdd (mem_image_of_mem jumpAt hu_star_pos))
      (csSup_le ⟨_, mem_image_of_mem jumpAt (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)⟩ (by
        rintro _ ⟨x, hx, rfl⟩; by_cases hx_ge : Δ / 2 ≤ jumpAt x
        · exact hu_star_max x (hfin.mem_toFinset.mpr ⟨hx, hx_ge⟩)
        · push Not at hx_ge; linarith))
    let F_neg := {ω : SampleSpace | capitalProcess p u_star 1 ω < 0}
    have hF_neg_meas : MeasurableSet F_neg := by
      rw [show F_neg = {ω | capitalProcess p u_star ((1 : ℝ≥0) : ℝ) ω < 0} by simp [F_neg]]
      exact measurableSet_lt
        ((stronglyAdapted_capitalProcess p u_star 1).measurable.mono (riskFiltration.le 1) le_rfl)
        measurable_const
    have hF_neg_pos : 0 < p.sampleMeasure.real F_neg := ENNReal.toReal_pos_iff.mpr
      ⟨measure_capitalProcess_one_neg_pos p u_star, measure_lt_top p.sampleMeasure _⟩
    let v_seq : ℕ → ℝ := fun n ↦ u_star + 1 / ((n : ℝ) + 1)
    let w_seq : ℕ → ℝ := fun n ↦ max (u_star / 2) (u_star - 1 / ((n : ℝ) + 1))
    have hv_gt : ∀ n : ℕ, u_star < v_seq n := fun n ↦ lt_add_of_pos_right _ (by positivity)
    have hw_lt : ∀ n : ℕ, w_seq n < u_star := fun n ↦
      max_lt (half_lt_self hu_star_pos) (sub_lt_self _ (by positivity))
    have hw_pos : ∀ n : ℕ, 0 < w_seq n := fun n ↦ lt_max_of_lt_left (half_pos hu_star_pos)
    have hv_tend : Tendsto v_seq atTop (𝓝 u_star) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := u_star)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hw_tend : Tendsto w_seq atTop (𝓝 u_star) := by
      have h1 : Tendsto (fun n : ℕ ↦ u_star - 1 / ((n : ℝ) + 1)) atTop (𝓝 u_star) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := u_star)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [max_eq_right (half_lt_self hu_star_pos).le] using
        (tendsto_const_nhds (x := u_star / 2)).max h1
    have hdiff_ge : ∀ n : ℕ, Δ ≤ survivalProb p (v_seq n) - survivalProb p (w_seq n) := fun n ↦ by
      have h1 := csInf_le (hbb u_star) (mem_image_of_mem (survivalProb p) (hv_gt n))
      have h2 := le_csSup (hba u_star) (mem_image_of_mem (survivalProb p) (hw_lt n))
      dsimp [jumpAt, rightLim, leftLim] at hΔ_eq; linarith
    let aliveSet : ℝ → Set (SampleSpace × ℝ) := fun u ↦
      {q | 0 < capitalProcess p u (q.2.toNNReal : ℝ) q.1 ∧
        ∀ k : ℕ, arrivalTime q.1 k ≤ (q.2.toNNReal : ℝ) → 0 ≤ preJumpLevel p u k q.1}
    have hcap_joint : ∀ u : ℝ,
        Measurable (fun q : SampleSpace × ℝ ↦ capitalProcess p u (q.2.toNNReal : ℝ) q.1) := by
      intro u
      have ht_m : Measurable (fun q : SampleSpace × ℝ ↦ (q.2.toNNReal : ℝ)) :=
        measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_snd)
      have hint_q := measurable_integral_inv_gbmFactor_comp p ht_m
        (fun q ↦ NNReal.coe_nonneg _) measurable_fst
      have hjs_q : Measurable (fun q : SampleSpace × ℝ ↦ jumpSum p (q.2.toNNReal : ℝ) q.1) := by
        rw [show (fun q : SampleSpace × ℝ ↦ jumpSum p (q.2.toNNReal : ℝ) q.1) = fun q ↦
            ∑' k : ℕ, if arrivalTime q.1 k ≤ (q.2.toNNReal : ℝ) then
              (gbmFactor p (arrivalTime q.1 k) q.1)⁻¹ * jumpSize q.1 k else 0 from
          funext fun q ↦ jumpSum_def p _ q.1]
        exact Measurable.tsum fun k ↦ Measurable.ite
          (measurableSet_le ((measurable_arrivalTime k).comp measurable_fst) ht_m)
          (((measurable_inv_gbmFactor_uncurry p).comp
            (((measurable_arrivalTime k).comp measurable_fst).prodMk measurable_fst)).mul
            ((measurable_jumpSize k).comp measurable_fst)) measurable_const
      rw [show (fun q : SampleSpace × ℝ ↦ capitalProcess p u (q.2.toNNReal : ℝ) q.1) = fun q ↦
          ((gbmFactor p (q.2.toNNReal : ℝ) q.1)⁻¹)⁻¹ *
            (u - p.c * (∫ v in (0 : ℝ)..(q.2.toNNReal : ℝ), (gbmFactor p v q.1)⁻¹) +
              jumpSum p (q.2.toNNReal : ℝ) q.1) from
        funext fun q ↦ by rw [inv_inv, capitalProcess_def, ← jumpSum_def]]
      exact ((measurable_inv_gbmFactor_uncurry p).comp (ht_m.prodMk measurable_fst)).inv.mul
        ((measurable_const.sub (measurable_const.mul hint_q)).add hjs_q)
    have halive_meas : ∀ u : ℝ, MeasurableSet (aliveSet u) := fun u ↦ by
      have hall_q : MeasurableSet {q : SampleSpace × ℝ | ∀ k : ℕ,
          arrivalTime q.1 k ≤ (q.2.toNNReal : ℝ) → 0 ≤ preJumpLevel p u k q.1} := by
        rw [show {q : SampleSpace × ℝ | ∀ k : ℕ,
              arrivalTime q.1 k ≤ (q.2.toNNReal : ℝ) → 0 ≤ preJumpLevel p u k q.1} =
            ⋂ k : ℕ, {q : SampleSpace × ℝ | arrivalTime q.1 k ≤ (q.2.toNNReal : ℝ)}ᶜ ∪
              {q | 0 ≤ preJumpLevel p u k q.1} by ext q; simp [imp_iff_not_or]]
        exact MeasurableSet.iInter fun k ↦ (measurableSet_le
          ((measurable_arrivalTime k).comp measurable_fst)
          (measurable_coe_nnreal_real.comp
            (measurable_real_toNNReal.comp measurable_snd))).compl.union
          (measurableSet_le measurable_const ((measurable_preJumpLevel p u k).comp measurable_fst))
      exact (measurableSet_lt measurable_const (hcap_joint u)).inter hall_q
    let H : ℝ → SampleSpace × ℝ → ℝ := fun u q ↦
      (aliveSet u).indicator (fun r ↦ survivalProb p (capitalProcess p u (r.2.toNNReal : ℝ) r.1)) q
    have hH_meas : ∀ u : ℝ, Measurable (H u) := fun u ↦
      ((survivalProb_mono p).measurable.comp (hcap_joint u)).indicator (halive_meas u)
    let G_seq : ℕ → SampleSpace × ℝ → ℝ := fun n q ↦ H (v_seq n) q - H (w_seq n) q
    let G_lim : SampleSpace × ℝ → ℝ := fun q ↦ (aliveSet u_star).indicator
      (fun r ↦ jumpAt (capitalProcess p u_star (r.2.toNNReal : ℝ) r.1)) q
    have hG_lim_meas : Measurable G_lim :=
      (hjump_meas.comp (hcap_joint u_star)).indicator (halive_meas u_star)
    let μ_t : Measure ℝ := volume.restrict (Ioc (1 : ℝ) 2)
    have : IsProbabilityMeasure μ_t :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
    have hμ_t_real : μ_t.real univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    let μ_prod : Measure (SampleSpace × ℝ) := p.sampleMeasure.prod μ_t
    have hH_bnd : ∀ u q, 0 ≤ H u q ∧ H u q ≤ 1 := fun u q ↦
      ⟨indicator_nonneg (fun _ _ ↦ survivalProb_nonneg p _) _,
        indicator_le' (fun _ _ ↦ survivalProb_le_one p _) (fun _ _ ↦ zero_le_one) q⟩
    have hG_int_ge : ∀ n : ℕ, Δ ≤ ∫ q, G_seq n q ∂μ_prod := fun n ↦ by
      have hG_int : Integrable (G_seq n) μ_prod := Integrable.of_bound
        ((hH_meas (v_seq n)).sub (hH_meas (w_seq n))).aestronglyMeasurable 1
        (Eventually.of_forall fun q ↦ by
          have h1 := hH_bnd (v_seq n) q; have h2 := hH_bnd (w_seq n) q
          rw [Real.norm_eq_abs]; dsimp [G_seq]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [integral_prod_symm (G_seq n) hG_int]
      have hconst_t : ∀ t : ℝ, ∫ ω, G_seq n (ω, t) ∂p.sampleMeasure =
          survivalProb p (v_seq n) - survivalProb p (w_seq n) := fun t ↦ by
        have hv_pos : 0 < v_seq n := hu_star_pos.trans (hv_gt n)
        have heq_u : ∀ {u : ℝ} (hu : 0 < u), (fun ω ↦ H u (ω, t)) =ᵐ[p.sampleMeasure] fun ω ↦
            survivalProb p (stoppedCapitalAtRuin p u (fun _ ↦ (t.toNNReal : WithTop ℝ≥0)) ω) := by
          intro u hu; filter_upwards [ae_isGoodPath p] with ω ⟨hnonexp, hjump, _⟩
          have hiff := ruinTime_gt_iff_on_goodPath p hu t.toNNReal hnonexp hjump
          by_cases hgt : (t.toNNReal : WithTop ℝ≥0) < ruinTime p u ω
          · rw [show H u (ω, t) = survivalProb p (capitalProcess p u (t.toNNReal : ℝ) ω) from
              indicator_of_mem (hiff.mp hgt) _, stoppedCapitalAtRuin_def, min_eq_left hgt.le]; rfl
          · rw [show H u (ω, t) = 0 from indicator_of_notMem (mt hiff.mpr hgt) _,
              survivalProb_stoppedCapitalAtRuin_eq_zero_of_ruinTime_le p u _ ω hjump
                (tendsto_arrivalTime_of_nonexp hnonexp)
                (lt_of_le_of_lt (not_lt.mp hgt) (WithTop.coe_lt_top _)) (not_lt.mp hgt)]
        have hint_H : ∀ u : ℝ, Integrable (fun ω ↦ H u (ω, t)) p.sampleMeasure := fun u ↦
          Integrable.of_bound ((hH_meas u).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hH_bnd u (ω, t)).1]; exact (hH_bnd u (ω, t)).2)
        dsimp only [G_seq]
        rw [integral_sub (hint_H (v_seq n)) (hint_H (w_seq n)), integral_congr_ae (heq_u hv_pos),
          integral_congr_ae (heq_u (hw_pos n)),
          ← survivalProb_eq_integral_stopped_const p hv_pos t.toNNReal,
          ← survivalProb_eq_integral_stopped_const p (hw_pos n) t.toNNReal]
      simp_rw [hconst_t, integral_const, hμ_t_real, one_smul]; exact hdiff_ge n
    have hG_lim_ae : ∀ᵐ q ∂μ_prod, Tendsto (fun n ↦ G_seq n q) atTop (𝓝 (G_lim q)) := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
        (fun n ↦ (hH_meas (v_seq n)).sub (hH_meas (w_seq n))) hG_lim_meas)).mpr ?_
      filter_upwards [ae_isGoodPath p, ae_preJumpLevel_ne_zero p u_star] with
        ω ⟨hnonexp, hjump, _⟩ hL_ne
      have hnonexp_real := tendsto_arrivalTime_of_nonexp hnonexp
      have hsingle : μ_t {t : ℝ | (t.toNNReal : WithTop ℝ≥0) = ruinTime p u_star ω} = 0 := by
        cases hτ : ruinTime p u_star ω with
        | top =>
          rw [show {t : ℝ | (t.toNNReal : WithTop ℝ≥0) = ⊤} = ∅ by
            ext t; exact ⟨fun h ↦ WithTop.coe_ne_top h, False.elim⟩]; exact measure_empty
        | coe τ₀ =>
          rw [Measure.restrict_apply' measurableSet_Ioc]
          refine measure_mono_null (fun t ⟨ht1, ht2⟩ ↦ ?_) (measure_singleton (τ₀ : ℝ))
          rw [mem_singleton_iff, ← Real.coe_toNNReal t (by linarith [ht2.1]),
            WithTop.coe_inj.mp ht1]
      have hae_ne : ∀ᵐ t ∂μ_t, (t.toNNReal : WithTop ℝ≥0) ≠ ruinTime p u_star ω :=
        ae_iff.mpr (by simpa only [not_not] using hsingle)
      filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioc] with t ht_ne ht_mem
      set s := t.toNNReal
      rcases lt_trichotomy (ruinTime p u_star ω) (s : WithTop ℝ≥0) with hlt_s | heq_s | hgt_s
      · let τ₀ := (ruinTime p u_star ω).untopA
        have hτ_lt_top : ruinTime p u_star ω < ⊤ := hlt_s.trans (WithTop.coe_lt_top s)
        have hτ_lt_s : τ₀ < s := WithTop.coe_lt_coe.mp ((coe_untopA_eq hτ_lt_top.ne).symm ▸ hlt_s)
        have hcap_τ0 :=
          capitalProcess_untopA_ruinTime_nonpos p u_star ω hjump hnonexp_real hτ_lt_top
        set k₀ := renewalCountNat nnInterarrival τ₀ ω
        have hτ_lt_arr : (τ₀ : ℝ) < arrivalTime ω k₀ := by
          by_contra hle; push Not at hle
          exact lt_irrefl k₀ ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k₀).mp hle)
        let s_mid := ((τ₀ : ℝ) + min (s : ℝ) (arrivalTime ω k₀)) / 2
        have hmin_gt : (τ₀ : ℝ) < min (s : ℝ) (arrivalTime ω k₀) :=
          lt_min (NNReal.coe_lt_coe.mpr hτ_lt_s) hτ_lt_arr
        have hmid_gt : (τ₀ : ℝ) < s_mid := by dsimp [s_mid]; linarith
        have hmid_lt_s : s_mid < (s : ℝ) := by
          dsimp [s_mid]; linarith [min_le_left (s : ℝ) (arrivalTime ω k₀)]
        have hmid_lt_arr : s_mid < arrivalTime ω k₀ := by
          dsimp [s_mid]; linarith [min_le_right (s : ℝ) (arrivalTime ω k₀)]
        let s₀ : ℝ≥0 := ⟨s_mid, τ₀.coe_nonneg.trans hmid_gt.le⟩
        have hcap_s0_neg : capitalProcess p u_star (s₀ : ℝ) ω < 0 := by
          have hc_pos : 0 < p.c * ((∫ v in (0 : ℝ)..(s₀ : ℝ), (gbmFactor p v ω)⁻¹) -
              ∫ v in (0 : ℝ)..(τ₀ : ℝ), (gbmFactor p v ω)⁻¹) :=
            mul_pos p.c_pos (integral_inv_gbmFactor_pos_of_lt p ω hmid_gt)
          have hsub_mul := mul_sub p.c (∫ v in (0 : ℝ)..(s₀ : ℝ), (gbmFactor p v ω)⁻¹)
            (∫ v in (0 : ℝ)..(τ₀ : ℝ), (gbmFactor p v ω)⁻¹)
          have hj_eq : jumpSum p (s₀ : ℝ) ω = jumpSum p (τ₀ : ℝ) ω :=
            jumpSum_eq_of_lt_nextArrival p hmid_gt.le hnonexp hmid_lt_arr
          rw [capitalProcess_def, ← jumpSum_def] at hcap_τ0 ⊢
          have hp0 : u_star - p.c * (∫ v in (0 : ℝ)..(τ₀ : ℝ), (gbmFactor p v ω)⁻¹) +
              jumpSum p (τ₀ : ℝ) ω ≤ 0 :=
            nonpos_of_mul_nonpos_right hcap_τ0 (gbmFactor_pos p (τ₀ : ℝ) ω)
          exact mul_neg_of_pos_of_neg (gbmFactor_pos p (s₀ : ℝ) ω) (by linarith)
        have hnot_star : (ω, t) ∉ aliveSet u_star :=
          mt (ruinTime_gt_iff_on_goodPath p hu_star_pos s hnonexp hjump).mpr (not_lt.mpr hlt_s.le)
        rw [show G_lim (ω, t) = 0 from indicator_of_notMem hnot_star _]
        have hev_le : ∀ᶠ n in atTop, capitalProcess p (v_seq n) (s₀ : ℝ) ω ≤ 0 :=
          ((tendsto_capitalProcess_init p u_star (s₀ : ℝ) ω hv_tend).eventually
            (gt_mem_nhds hcap_s0_neg)).mono fun _ h ↦ h.le
        refine tendsto_const_nhds.congr' (hev_le.mono fun n hn ↦ ?_)
        have hruin_v : ruinTime p (v_seq n) ω ≤ (s₀ : WithTop ℝ≥0) := by
          rw [ruinTime_def]; exact sInf_le ⟨s₀, rfl, hn⟩
        have hv_not : (ω, t) ∉ aliveSet (v_seq n) :=
          mt (ruinTime_gt_iff_on_goodPath p (hu_star_pos.trans (hv_gt n)) s hnonexp hjump).mpr
            (not_lt.mpr
              (hruin_v.trans (WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp hmid_lt_s.le))))
        have hw_not : (ω, t) ∉ aliveSet (w_seq n) :=
          mt (ruinTime_gt_iff_on_goodPath p (hw_pos n) s hnonexp hjump).mpr
            (not_lt.mpr ((ruinTime_mono_init p (hw_lt n).le ω).trans hlt_s.le))
        change 0 = H (v_seq n) (ω, t) - H (w_seq n) (ω, t)
        dsimp only [H]; rw [indicator_of_notMem hv_not, indicator_of_notMem hw_not, sub_zero]
      · exact absurd heq_s.symm ht_ne
      · have hstar_in : (ω, t) ∈ aliveSet u_star :=
          (ruinTime_gt_iff_on_goodPath p hu_star_pos s hnonexp hjump).mp hgt_s
        have hcap_s_pos : 0 < capitalProcess p u_star (s : ℝ) ω := hstar_in.1
        have hcont_s_pos : 0 < u_star - p.c * (∫ v in (0 : ℝ)..(s : ℝ), (gbmFactor p v ω)⁻¹) +
            jumpSum p (s : ℝ) ω := pos_of_mul_pos_right
          (by rwa [capitalProcess_def, ← jumpSum_def] at hcap_s_pos) (gbmFactor_pos p (s : ℝ) ω).le
        set K := renewalCountNat nnInterarrival s ω
        let S_vals : Finset ℝ := insert
          (u_star - p.c * (∫ v in (0 : ℝ)..(s : ℝ), (gbmFactor p v ω)⁻¹) + jumpSum p (s : ℝ) ω)
          ((Finset.range K).image fun k ↦ preJumpLevel p u_star k ω)
        let η : ℝ := S_vals.min' (Finset.insert_nonempty _ _)
        have hη_pos : 0 < η := by
          rw [Finset.lt_min'_iff]; intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hcont_s_pos
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy'
            exact lt_of_le_of_ne (hstar_in.2 k
              ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mpr (Finset.mem_range.mp hk)))
              (hL_ne k).symm
        have hη_le_s : η ≤ u_star - p.c * (∫ v in (0 : ℝ)..(s : ℝ), (gbmFactor p v ω)⁻¹) +
            jumpSum p (s : ℝ) ω := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        have hη_le_k : ∀ k : ℕ, arrivalTime ω k ≤ (s : ℝ) → η ≤ preJumpLevel p u_star k ω :=
          fun k hks ↦ Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_range.mpr ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mp hks))))
        have hev_w : ∀ᶠ n in atTop, u_star - w_seq n < η :=
          (by simpa only [sub_self] using (tendsto_const_nhds (x := u_star)).sub hw_tend :
            Tendsto (fun n ↦ u_star - w_seq n) atTop (𝓝 0)).eventually (Iio_mem_nhds hη_pos)
        rw [show G_lim (ω, t) = jumpAt (capitalProcess p u_star (s : ℝ) ω) from
          indicator_of_mem hstar_in _]
        have hev_eq : ∀ᶠ n in atTop,
            survivalProb p (capitalProcess p (v_seq n) (s : ℝ) ω) -
              survivalProb p (capitalProcess p (w_seq n) (s : ℝ) ω) = G_seq n (ω, t) := by
          refine hev_w.mono fun n hwn ↦ ?_
          have hw_in : (ω, t) ∈ aliveSet (w_seq n) := ⟨by
            rw [capitalProcess_def, ← jumpSum_def]
            exact mul_pos (gbmFactor_pos p (s : ℝ) ω) (by linarith),
            fun k hks ↦ by have := hη_le_k k hks; dsimp [preJumpLevel] at this ⊢; linarith⟩
          have hv_in : (ω, t) ∈ aliveSet (v_seq n) :=
            ⟨hw_in.1.trans_le (capitalProcess_mono_init p ((hw_lt n).trans (hv_gt n)).le _ ω),
              fun k hks ↦ by
                have hηk := hη_le_k k hks
                have hvn := hv_gt n
                dsimp [preJumpLevel] at hηk ⊢
                linarith⟩
          dsimp only [G_seq, H]; rw [indicator_of_mem hv_in, indicator_of_mem hw_in]
        refine Tendsto.congr' hev_eq ?_
        set X_s := capitalProcess p u_star (s : ℝ) ω
        have hv_nhdsGT :
            Tendsto (fun n ↦ capitalProcess p (v_seq n) (s : ℝ) ω) atTop (𝓝[>] X_s) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_capitalProcess_init p u_star (s : ℝ) ω hv_tend,
            Eventually.of_forall fun n ↦ by
              dsimp [X_s]; rw [capitalProcess_def, capitalProcess_def]
              exact mul_lt_mul_of_pos_left (by linarith [hv_gt n]) (gbmFactor_pos p (s : ℝ) ω)⟩
        have hw_nhdsLT :
            Tendsto (fun n ↦ capitalProcess p (w_seq n) (s : ℝ) ω) atTop (𝓝[<] X_s) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_capitalProcess_init p u_star (s : ℝ) ω hw_tend,
            Eventually.of_forall fun n ↦ by
              dsimp [X_s]; rw [capitalProcess_def, capitalProcess_def]
              exact mul_lt_mul_of_pos_left (by linarith [hw_lt n]) (gbmFactor_pos p (s : ℝ) ω)⟩
        exact (((survivalProb_mono p).tendsto_nhdsGT X_s).comp hv_nhdsGT).sub
          (((survivalProb_mono p).tendsto_nhdsLT X_s).comp hw_nhdsLT)
    have hΔ_le_int : Δ ≤ ∫ q, G_lim q ∂μ_prod := ge_of_tendsto'
      (tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ ((hH_meas (v_seq n)).sub (hH_meas (w_seq n))).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun q ↦ by
          have h1 := hH_bnd (v_seq n) q; have h2 := hH_bnd (w_seq n) q
          rw [Real.norm_eq_abs]; dsimp [G_seq]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
        hG_lim_ae) hG_int_ge
    have hG_le_ind : G_lim ≤ᵐ[μ_prod] (F_negᶜ ×ˢ (univ : Set ℝ)).indicator (fun _ ↦ Δ) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isGoodPath p),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
        with ⟨ω, t⟩ ⟨hnonexp, hjump, _⟩ ht_mem
      by_cases hF : ω ∈ F_neg
      · have hnot_alive : (ω, t) ∉ aliveSet u_star := fun halive ↦ by
          have hgt :=
            (ruinTime_gt_iff_on_goodPath p hu_star_pos t.toNNReal hnonexp hjump).mpr halive
          have h1_le : (1 : ℝ≥0) ≤ t.toNNReal := NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal t (by linarith [ht_mem.1])]; exact ht_mem.1.le)
          have hpos1 := capitalProcess_pos_of_le_lt_ruinTime p u_star h1_le ω hgt
          have hF' : capitalProcess p u_star 1 ω < 0 := hF
          exact not_lt_of_ge hpos1.le hF'
        rw [show G_lim (ω, t) = 0 from indicator_of_notMem hnot_alive _,
          indicator_of_notMem (show (ω, t) ∉ F_negᶜ ×ˢ univ from fun h ↦ h.1 hF)]
      · rw [indicator_of_mem (show (ω, t) ∈ F_negᶜ ×ˢ univ from ⟨hF, mem_univ _⟩)]
        by_cases ha : (ω, t) ∈ aliveSet u_star
        · rw [show G_lim (ω, t) = jumpAt (capitalProcess p u_star (t.toNNReal : ℝ) ω) from
            indicator_of_mem ha _]
          exact le_csSup hΔ_bdd (mem_image_of_mem jumpAt ha.1)
        · rw [show G_lim (ω, t) = 0 from indicator_of_notMem ha _]; exact hΔ_nonneg
    have hint_lim : Integrable G_lim μ_prod :=
      Integrable.of_bound hG_lim_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ (hjump_bnd _).1) _)]
        exact indicator_le' (fun _ _ ↦ (hjump_bnd _).2) (fun _ _ ↦ zero_le_one) q)
    have hle_rhs := hΔ_le_int.trans (integral_mono_ae hint_lim
      ((integrable_const Δ).indicator (hF_neg_meas.compl.prod MeasurableSet.univ)) hG_le_ind)
    rw [integral_indicator_const _ (hF_neg_meas.compl.prod MeasurableSet.univ),
      smul_eq_mul] at hle_rhs
    have hmeas_eq : μ_prod.real (F_negᶜ ×ˢ (univ : Set ℝ)) = 1 - p.sampleMeasure.real F_neg := by
      rw [Measure.real, Measure.prod_prod, measure_univ, mul_one,
        prob_compl_eq_one_sub hF_neg_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
    rw [hmeas_eq] at hle_rhs; nlinarith
  intro u hu
  rcases (mem_Ici.mp hu).eq_or_lt with rfl | hu_pos
  · exact continuousWithinAt_survivalProb_Ici_zero p
  · have hju0 : jumpAt u = 0 := le_antisymm
      (hΔ_zero ▸ le_csSup hΔ_bdd (mem_image_of_mem jumpAt hu_pos)) (hjump_bnd u).1
    have hinf_eq_sup : rightLim u = leftLim u := by dsimp [jumpAt] at hju0; linarith
    have hval_eq : survivalProb p u = leftLim u := by
      refine le_antisymm ?_ (csSup_le ⟨_, mem_image_of_mem _ (show u - 1 ∈ Iio u from sub_one_lt u)⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact survivalProb_mono p hy.le))
      rw [← hinf_eq_sup]
      exact le_csInf ⟨_, mem_image_of_mem _ (show u + 1 ∈ Ioi u from lt_add_one u)⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact survivalProb_mono p hy.le)
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_gt⟩ := exists_lt_of_lt_csSup
      ⟨_, mem_image_of_mem (survivalProb p) (show u - 1 ∈ Iio u from sub_one_lt u)⟩
      (by linarith : survivalProb p u - ε / 2 < leftLim u)
    obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_lt⟩ := exists_lt_of_csInf_lt
      ⟨_, mem_image_of_mem (survivalProb p) (show u + 1 ∈ Ioi u from lt_add_one u)⟩
      (by linarith : rightLim u < survivalProb p u + ε / 2)
    refine ⟨min (u - y₁) (y₂ - u), lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂), fun y _ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢; have habs := abs_lt.mp hdist
    have hy1_le : y₁ ≤ y := by linarith [min_le_left (u - y₁) (y₂ - u)]
    have hy2_ge : y ≤ y₂ := by linarith [min_le_right (u - y₁) (y₂ - u)]
    exact abs_lt.mpr ⟨by linarith [survivalProb_mono p hy1_le],
      by linarith [survivalProb_mono p hy2_ge]⟩

/-- **Dynamic Programming Principle** (`\label{thm:DPP}`): for any initial capital `u > 0` and any
finite `riskFiltration`-stopping time `θ`, `Φ(u) = E_u[Φ(X_{θ ∧ τ})]`. -/
theorem survivalProb_eq_integral_stopped (p : ModelParams) {u : ℝ} (hu : 0 < u)
    {θ : SampleSpace → WithTop ℝ≥0} (hθ : IsStoppingTime riskFiltration θ)
    (hfin : ∀ ω, θ ω ≠ ⊤) :
    survivalProb p u =
      ∫ ω, survivalProb p (stoppedCapitalAtRuin p u θ ω) ∂p.sampleMeasure := by
  let θn : ℕ → SampleSpace → WithTop ℝ≥0 := fun n ω ↦ TauCeti.dyadicCeilTime n (θ ω)
  have hθn_stop : ∀ n : ℕ, IsStoppingTime riskFiltration (θn n) := fun n ↦ hθ.dyadicCeilTime n
  have hθn_fin : ∀ n ω, θn n ω ≠ ⊤ := fun n ω ↦
    (TauCeti.dyadicCeilTime_eq_top_iff n (θ ω)).not.mpr (hfin ω)
  have hθn_count : ∀ n : ℕ, (range (θn n)).Countable := fun n ↦
    TauCeti.countable_range_dyadicCeilTime θ n
  have happrox : ∀ n : ℕ, survivalProb p u =
      ∫ ω, survivalProb p (stoppedCapitalAtRuin p u (θn n) ω) ∂p.sampleMeasure := fun n ↦
    survivalProb_eq_integral_stopped_of_countable p hu (hθn_stop n) (hθn_fin n) (hθn_count n)
  let F : ℕ → SampleSpace → ℝ := fun n ω ↦ survivalProb p (stoppedCapitalAtRuin p u (θn n) ω)
  let F_lim : SampleSpace → ℝ := fun ω ↦ survivalProb p (stoppedCapitalAtRuin p u θ ω)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) p.sampleMeasure := fun n ↦ by
    obtain ⟨g, hg_meas, _, hae_g, _⟩ :=
      ae_measurable_stopped_of_countable p hu (hθn_stop n) (hθn_fin n) (hθn_count n)
    exact hg_meas.aestronglyMeasurable.congr hae_g.symm
  have hF_lim_ae : ∀ᵐ ω ∂p.sampleMeasure, Tendsto (fun n ↦ F n ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [ae_isGoodPath p] with ω ⟨hnonexp, hjump, _⟩
    have hnonexp_real := tendsto_arrivalTime_of_nonexp hnonexp
    by_cases hruin : ruinTime p u ω ≤ θ ω
    · have hlt_top : ruinTime p u ω < ⊤ :=
        lt_of_le_of_lt hruin (lt_top_iff_ne_top.mpr (hfin ω))
      have hconst : (fun n ↦ F n ω) = fun _ ↦ 0 := funext fun n ↦
        survivalProb_stoppedCapitalAtRuin_eq_zero_of_ruinTime_le p u (θn n) ω hjump hnonexp_real
          hlt_top (hruin.trans (TauCeti.le_dyadicCeilTime n (θ ω)))
      dsimp only [F_lim]
      rw [hconst, survivalProb_stoppedCapitalAtRuin_eq_zero_of_ruinTime_le p u θ ω hjump
        hnonexp_real hlt_top hruin]; exact tendsto_const_nhds
    · push Not at hruin
      set t₀ := (θ ω).untopA
      have ht₀_ruin : (t₀ : WithTop ℝ≥0) < ruinTime p u ω := (coe_untopA_eq (hfin ω)).symm ▸ hruin
      have hcap_pos : 0 < capitalProcess p u (t₀ : ℝ) ω :=
        capitalProcess_pos_of_le_lt_ruinTime p u le_rfl ω ht₀_ruin
      have hrc : ContinuousWithinAt (fun t : ℝ≥0 ↦ capitalProcess p u (t : ℝ) ω) (Ici t₀) t₀ := by
        set k := renewalCountNat nnInterarrival t₀ ω
        have htk : (t₀ : ℝ) < arrivalTime ω k := by
          by_contra hle; push Not at hle
          exact lt_irrefl k ((arrivalTime_le_iff_lt_renewalCountNat hnonexp k).mp hle)
        have hcont_all : Continuous (fun t : ℝ≥0 ↦ gbmFactor p (t : ℝ) ω *
            (u - p.c * (∫ v in (0 : ℝ)..(t : ℝ), (gbmFactor p v ω)⁻¹) +
              jumpSum p (t₀ : ℝ) ω)) := by
          have hinv := (continuous_gbmFactor p ω).inv₀ fun v ↦ (gbmFactor_pos p v ω).ne'
          exact ((continuous_gbmFactor p ω).comp NNReal.continuous_coe).mul
            ((continuous_const.sub (continuous_const.mul
              ((intervalIntegral.continuous_primitive
                (fun a b ↦ hinv.intervalIntegrable a b) 0).comp
                NNReal.continuous_coe))).add continuous_const)
        refine (hcont_all.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
          (by rw [capitalProcess_def, ← jumpSum_def])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
          (show t₀ < ⟨arrivalTime ω k, arrivalTime_nonneg ω k⟩ by exact_mod_cast htk))]
          with t ht_ge ht_lt
        rw [capitalProcess_def, ← jumpSum_def,
          jumpSum_eq_of_lt_nextArrival p (NNReal.coe_le_coe.mpr ht_ge) hnonexp ht_lt]
      have hstop_tend : Tendsto (fun n ↦ stoppedCapitalAtRuin p u (θn n) ω) atTop
          (𝓝 (stoppedCapitalAtRuin p u θ ω)) := by
        have hmin_fin : min (θ ω) (ruinTime p u ω) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (lt_top_iff_ne_top.mpr (hfin ω)))
        have hrc_min : ContinuousWithinAt (fun t : ℝ≥0 ↦ capitalProcess p u (t : ℝ) ω)
            (Ici (min (θ ω) (ruinTime p u ω)).untopA) (min (θ ω) (ruinTime p u ω)).untopA := by
          rw [show (min (θ ω) (ruinTime p u ω)).untopA = t₀ by rw [min_eq_left hruin.le]]; exact hrc
        simpa only [stoppedValue, stoppedCapitalAtRuin_def] using
          TauCeti.tendsto_stoppedValue_of_tendsto_of_le
            (fun t : ℝ≥0 ↦ fun ω' ↦ capitalProcess p u (t : ℝ) ω')
            (σ := fun n ω' ↦ min (θn n ω') (ruinTime p u ω'))
            (τ := fun ω' ↦ min (θ ω') (ruinTime p u ω')) (ω := ω) hmin_fin
            ((TauCeti.tendsto_dyadicCeilTime (θ ω)).min tendsto_const_nhds)
            (Eventually.of_forall fun n ↦ min_le_min_right _ (TauCeti.le_dyadicCeilTime n _))
            hrc_min
      have hcap_stop_pos : 0 < stoppedCapitalAtRuin p u θ ω := by
        rw [stoppedCapitalAtRuin_def, min_eq_left hruin.le]; exact hcap_pos
      exact ((continuousOn_survivalProb_Ici p _ hcap_stop_pos.le).continuousAt
        (Ici_mem_nhds hcap_stop_pos)).tendsto.comp hstop_tend
  have htend_int : Tendsto (fun n ↦ ∫ ω, F n ω ∂p.sampleMeasure) atTop
      (𝓝 (∫ ω, F_lim ω ∂p.sampleMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hF_meas (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (survivalProb_nonneg p _)]
        exact survivalProb_le_one p _)
      hF_lim_ae
  rw [show (fun n ↦ ∫ ω, F n ω ∂p.sampleMeasure) = fun _ ↦ survivalProb p u from
    funext fun n ↦ (happrox n).symm] at htend_int
  exact tendsto_nhds_unique tendsto_const_nhds htend_int

end Papers.arxiv_2604_02518
