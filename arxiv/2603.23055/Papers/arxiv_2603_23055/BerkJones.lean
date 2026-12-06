module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Post-Selection Distributional Model Evaluation", arXiv:2603.23055 (v4),
   https://arxiv.org/abs/2603.23055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.CoinBetting.BinaryInverse
public import Papers.arxiv_2603_23055.InSample
public import Papers.arxiv_2603_23055.SampleSplitting
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Quantile

/-!
# Berk--Jones Post-Selection Distributional Model Evaluation (Appendix F)

Formalizes Appendix F (`\label{app:generalization}`) and the Berk--Jones post-selection guaranteed
KPI (`\label{eq:best_guaranteed_k}`, Fig. 7(b)) of Farzaneh and Simeone,
*Post-Selection Distributional Model Evaluation* (`arXiv:2603.23055v4`):

* Bernoulli KL divergence `bjKL` (`\label{eq:kl_bernoulli_app}`), the Berk--Jones (BJ)
  goodness-of-fit statistic `bjStat` (`\label{eq:bj_stat_short}`), and the uniform null
  statistic `bjNullStat` (`\label{eq:bj_null_stat}`), with countable rational supremum
  reductions and measurability.
* Probability integral transform (PIT) distributional invariance (`\label{app:generalization}`):
  for any atomless probability law `Q`, `Q.map (cdf Q) = uniformMeasure 0 1`, and for i.i.d.
  samples from `Q`, `bjStat` equals `bjNullStat ∘ (cdf Q ∘ ·)` almost surely and has law
  `bjNullLaw κ`.
* BJ critical value `bjQuantile`, BJ p-value `bjPValue` with
  `PaperLib.ProbabilityTheory.IsPVariable` super-uniformity under atomless nulls, monotone,
  right-continuous confidence bands `bjBandLower` / `bjBandUpper` built via
  `InformationTheory.binaryKLLowerInv` / `binaryKLUpperInv`, marginal `(1 - α)` confidence band
  validity `bjBand_coverage_ge`, and Pinsker comparison.
* BJ PS-DME confidence bands `bjPsBandLower` and `bjPsBandUpper`, FCR control `bj_psdme_fcr_le`,
  continuous-CDF specialization `bj_psdme_fcr_le_of_continuous_cdf`, and selection-rule
  specialization `bj_psdme_fcr_le_of_selection_rule` under arbitrary cross-model dependence and
  data-dependent pre-selection, post-selection guaranteed KPI validity
  `bjPsBandLower_guaranteedKpi_valid`, and a correlated non-vacuity witness
  `exists_nontrivial_bj_psdme_fcr`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2603_23055

/-! ### 1. Bernoulli KL Divergence and Berk--Jones Statistics -/

section BerkJonesDefs

/-- Bernoulli Kullback--Leibler divergence `K(a, b)` clamped to `[0, 1]`
(Appendix F, Eq. `eq:kl_bernoulli_app`). -/
def bjKL (a b : ℝ) : ℝ≥0∞ :=
  InformationTheory.binaryKL (Set.projIcc (0 : ℝ) 1 zero_le_one a)
    (Set.projIcc (0 : ℝ) 1 zero_le_one b)

lemma bjKL_def (a b : ℝ) :
    bjKL a b = InformationTheory.binaryKL (Set.projIcc (0 : ℝ) 1 zero_le_one a)
      (Set.projIcc (0 : ℝ) 1 zero_le_one b) := by rfl

lemma bjKL_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    bjKL a b = InformationTheory.binaryKL ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [bjKL_def, Set.projIcc_of_mem zero_le_one ha, Set.projIcc_of_mem zero_le_one hb]

@[simp]
lemma bjKL_self (a : ℝ) : bjKL a a = 0 := by rw [bjKL_def, InformationTheory.binaryKL_self]

lemma bjKL_eq_zero_iff {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    bjKL a b = 0 ↔ a = b := by
  rw [bjKL_of_Icc ha hb, InformationTheory.binaryKL_eq_zero_iff, Subtype.ext_iff]

lemma bjKL_symm {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    bjKL (1 - a) (1 - b) = bjKL a b := by
  have ha' : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
  have hb' : 1 - b ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
  rw [bjKL_of_Icc ha' hb', bjKL_of_Icc ha hb]
  exact InformationTheory.binaryKL_symm ⟨a, ha⟩ ⟨b, hb⟩

lemma bjKL_zero_right {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    bjKL a 0 = if a = 0 then 0 else ⊤ := by
  rw [bjKL_of_Icc ha (Set.left_mem_Icc.mpr zero_le_one)]
  change InformationTheory.binaryKL ⟨a, ha⟩ 0 = _
  rw [InformationTheory.binaryKL_zero_right]
  by_cases ha0 : a = 0
  · subst ha0; simp [show (⟨0, ha⟩ : unitInterval) = 0 from rfl]
  · simp [ha0, Subtype.ext_iff]

lemma bjKL_one_right {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    bjKL a 1 = if a = 1 then 0 else ⊤ := by
  rw [bjKL_of_Icc ha (Set.right_mem_Icc.mpr zero_le_one)]
  change InformationTheory.binaryKL ⟨a, ha⟩ 1 = _
  rw [InformationTheory.binaryKL_one_right]
  by_cases ha1 : a = 1
  · subst ha1; simp [show (⟨1, ha⟩ : unitInterval) = 1 from rfl]
  · simp [ha1, Subtype.ext_iff]

lemma bjKL_of_Icc_Ioo {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    bjKL a b =
      ENNReal.ofReal (a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))) := by
  rw [bjKL_of_Icc ha (Set.Ioo_subset_Icc_self hb)]
  exact InformationTheory.binaryKL_of_pos_of_lt_one ⟨a, ha⟩ hb.1 hb.2

lemma bjKL_of_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    bjKL a b =
      ENNReal.ofReal (a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))) :=
  bjKL_of_Icc_Ioo (Set.Ioo_subset_Icc_self ha) hb

lemma bjKL_zero_left {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    bjKL 0 b = ENNReal.ofReal (-Real.log (1 - b)) := by
  rw [bjKL_of_Icc (Set.left_mem_Icc.mpr zero_le_one) (Set.Ico_subset_Icc_self hb)]
  exact InformationTheory.binaryKL_zero_left hb.2

lemma bjKL_one_left {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    bjKL 1 b = ENNReal.ofReal (-Real.log b) := by
  rw [bjKL_of_Icc (Set.right_mem_Icc.mpr zero_le_one) (Set.Ioc_subset_Icc_self hb)]
  exact InformationTheory.binaryKL_one_left hb.1

lemma bjKL_ne_top_of_Ioo {a b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) : bjKL a b ≠ ⊤ := by
  rw [bjKL_def, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hb)]
  exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ hb.1 hb.2

lemma ofReal_two_mul_sq_sub_le_bjKL {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * (a - b) ^ 2) ≤ bjKL a b := by
  rw [bjKL_of_Icc ha hb]
  exact InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL ⟨a, ha⟩ ⟨b, hb⟩

private lemma bjKL_eq_ofReal_mul_log_of_Ioo {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    bjKL a b = ENNReal.ofReal
      (a * Real.log a - a * Real.log b +
        (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b)) := by
  rw [bjKL_of_Icc_Ioo ha hb]
  congr 1
  have h1 : a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
    rcases ha.1.eq_or_lt with rfl | ha0
    · simp
    · rw [Real.log_div ha0.ne' hb.1.ne', mul_sub]
  have h2 : (1 - a) * Real.log ((1 - a) / (1 - b)) =
      (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b) := by
    rcases ha.2.eq_or_lt with rfl | ha1
    · simp
    · rw [Real.log_div (sub_pos.mpr ha1).ne' (sub_pos.mpr hb.2).ne', mul_sub]
  linarith

private lemma measurable_bjKL_left (b : ℝ) : Measurable (fun a : ℝ ↦ bjKL a b) := by
  let p : ℝ → ℝ := fun a ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ)
  have hp_mem : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1 :=
    fun a ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one a).2
  have hp_meas : Measurable p := measurable_subtype_coe.comp continuous_projIcc.measurable
  let q : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ)
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one b).2
  have hbj_eq : ∀ a, bjKL a b = bjKL (p a) q := fun a ↦ by
    rw [bjKL_def, bjKL_of_Icc (hp_mem a) hq_mem]
  have hp0_iff : ∀ a, p a = 0 ↔ a ≤ 0 := fun a ↦
    ⟨fun h ↦ by
      by_contra ha
      rcases le_or_gt a 1 with ha1 | ha1
      · have hpeq : p a = a := congrArg Subtype.val
          (Set.projIcc_of_mem zero_le_one ⟨(lt_of_not_ge ha).le, ha1⟩)
        linarith
      · have hpeq : p a = 1 := congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one ha1.le)
        linarith,
    fun h ↦ congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one h)⟩
  have hp1_iff : ∀ a, p a = 1 ↔ 1 ≤ a := fun a ↦
    ⟨fun h ↦ by
      by_contra ha
      rcases le_or_gt 0 a with ha0 | ha0
      · have hpeq : p a = a := congrArg Subtype.val
          (Set.projIcc_of_mem zero_le_one ⟨ha0, (lt_of_not_ge ha).le⟩)
        linarith
      · have hpeq : p a = 0 := congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one ha0.le)
        linarith,
    fun h ↦ congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one h)⟩
  rcases hq_mem.1.eq_or_lt with hq0 | hq0
  · have hfun : (fun a : ℝ ↦ bjKL a b) = fun a ↦ if a ≤ 0 then (0 : ℝ≥0∞) else ⊤ := by
      ext a; simp only [hbj_eq a, ← hq0, bjKL_zero_right (hp_mem a), hp0_iff]
    rw [hfun]; exact measurable_const.ite measurableSet_Iic measurable_const
  · rcases hq_mem.2.eq_or_lt with hq1 | hq1
    · have hfun : (fun a : ℝ ↦ bjKL a b) = fun a ↦ if 1 ≤ a then (0 : ℝ≥0∞) else ⊤ := by
        ext a; simp only [hbj_eq a, hq1, bjKL_one_right (hp_mem a), hp1_iff]
      rw [hfun]; exact measurable_const.ite measurableSet_Ici measurable_const
    · have hfun : (fun a : ℝ ↦ bjKL a b) = fun a ↦ ENNReal.ofReal
          (p a * Real.log (p a) - p a * Real.log q +
            (1 - p a) * Real.log (1 - p a) - (1 - p a) * Real.log (1 - q)) := by
        ext a; rw [hbj_eq a]; exact bjKL_eq_ofReal_mul_log_of_Ioo (hp_mem a) ⟨hq0, hq1⟩
      rw [hfun]
      have hmul : Measurable (fun x : ℝ ↦ x * Real.log x) := Real.continuous_mul_log.measurable
      exact ENNReal.measurable_ofReal.comp
        ((((hmul.comp hp_meas).sub (hp_meas.mul measurable_const)).add
          (hmul.comp (measurable_const.sub hp_meas))).sub
          ((measurable_const.sub hp_meas).mul measurable_const))

/-- Berk--Jones goodness-of-fit statistic `S_{n_k}(F)` for sample `x` and candidate law `Q`
(Appendix F, Eq. `eq:bj_stat_short`). -/
def bjStat {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, bjKL (empiricalCdfOfFintype x t) (cdf Q t)

lemma bjStat_def {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    bjStat x Q = ⨆ t : ℝ, bjKL (empiricalCdfOfFintype x t) (cdf Q t) := by rfl

/-- Null Berk--Jones statistic `S_{n_k}^{(0)}` for a sample `u`
(Appendix F, Eq. `eq:bj_null_stat`). -/
def bjNullStat {κ : Type*} [Fintype κ] [Nonempty κ] (u : κ → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, bjKL (empiricalCdfOfFintype u t.1) t.1

lemma bjNullStat_def {κ : Type*} [Fintype κ] [Nonempty κ] (u : κ → ℝ) :
    bjNullStat u = ⨆ t : Set.Icc (0 : ℝ) 1, bjKL (empiricalCdfOfFintype u t.1) t.1 := by rfl

lemma bjKL_le_bjStat {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) (t : ℝ) :
    bjKL (empiricalCdfOfFintype x t) (cdf Q t) ≤ bjStat x Q :=
  le_iSup (fun s : ℝ ↦ bjKL (empiricalCdfOfFintype x s) (cdf Q s)) t

lemma bjStat_le_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {x : κ → ℝ} {Q : Measure ℝ} {c : ℝ≥0∞} :
    bjStat x Q ≤ c ↔ ∀ t : ℝ, bjKL (empiricalCdfOfFintype x t) (cdf Q t) ≤ c :=
  iSup_le_iff

private lemma neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) : -1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx_pos) hx_pos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx_pos.ne'] at h; linarith

private lemma mul_log_nonpos_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * Real.log x ≤ 0 := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos hx.1 (Real.log_nonpos hx_pos.le hx.2)

private lemma bjKL_ge_ofReal_neg_two_sub_mul_log {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (-2 - a * Real.log b) ≤ bjKL a b := by
  rw [bjKL_eq_ofReal_mul_log_of_Ioo ha hb]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : -1 ≤ a * Real.log a := neg_one_le_mul_log ha.1
  have h2 : -1 ≤ (1 - a) * Real.log (1 - a) := neg_one_le_mul_log (sub_nonneg.mpr ha.2)
  have h3 : Real.log (1 - b) ≤ 0 := Real.log_nonpos (sub_pos.mpr hb.2).le (by linarith [hb.1])
  have h4 : 0 ≤ -(1 - a) * Real.log (1 - b) := by nlinarith [sub_nonneg.mpr ha.2]
  linarith

private lemma tendsto_bjKL_of_Icc_Ioo {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    {u v : ℕ → ℝ} (hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) 1) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k ↦ bjKL (u k) (v k)) atTop (𝓝 (bjKL a b)) := by
  let φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (p.1 * Real.log p.1 - p.1 * Real.log p.2 +
      (1 - p.1) * Real.log (1 - p.1) - (1 - p.1) * Real.log (1 - p.2))
  have hmul : Continuous (fun x : ℝ ↦ x * Real.log x) := Real.continuous_mul_log
  have hcont : ContinuousAt φ (a, b) := ENNReal.continuous_ofReal.continuousAt.comp
    ((((hmul.continuousAt.comp continuousAt_fst).sub
      (continuousAt_fst.mul (continuousAt_snd.log hb.1.ne'))).add
      (hmul.continuousAt.comp (continuousAt_const.sub continuousAt_fst))).sub
      ((continuousAt_const.sub continuousAt_fst).mul
        ((continuousAt_const.sub continuousAt_snd).log (sub_pos.mpr hb.2).ne')))
  have hev : ∀ᶠ k in atTop, φ (u k, v k) = bjKL (u k) (v k) := by
    filter_upwards [hv.eventually (Ioo_mem_nhds hb.1 hb.2)] with k hvk
    exact (bjKL_eq_ofReal_mul_log_of_Ioo (hu_mem k) hvk).symm
  rw [bjKL_eq_ofReal_mul_log_of_Ioo ha hb]
  exact (hcont.tendsto.comp (hu.prodMk_nhds hv)).congr' hev

private lemma iSup_eq_top_of_forall_nat_le {ι : Type*} {g : ι → ℝ≥0∞}
    (h : ∀ N : ℕ, ∃ i : ι, (N : ℝ≥0∞) ≤ g i) : (⨆ i, g i) = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne
  obtain ⟨i, hi⟩ := h N
  exact not_lt_of_ge (hi.trans (le_iSup g i)) hN

private lemma exists_nat_le_bjKL_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1) (hg_nn : ∀ k, 0 ≤ g k)
    {a : ℝ} (ha : 0 < a) (hfa : ∀ k, a ≤ f k)
    (hg0 : Tendsto g atTop (𝓝 0)) (N : ℕ) :
    ∃ k : ℕ, (N : ℝ≥0∞) ≤ bjKL (f k) (g k) := by
  by_cases hz : ∃ k, g k = 0
  · obtain ⟨k, hk⟩ := hz; refine ⟨k, ?_⟩
    simp [hk, bjKL_zero_right (hf k), (ha.trans_le (hfa k)).ne']
  · push Not at hz
    have hg_pos : ∀ k, 0 < g k := fun k ↦ lt_of_le_of_ne (hg_nn k) (Ne.symm (hz k))
    let δ : ℝ := min (1 / 2) (Real.exp (-((N : ℝ) + 2) / a))
    have hδ : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    obtain ⟨k, hk⟩ := (hg0.eventually (Iio_mem_nhds hδ)).exists
    refine ⟨k, ?_⟩
    have hgk_lt1 : g k < 1 := hk.trans_le ((min_le_left _ _).trans (by norm_num))
    have hlog_le : Real.log (g k) ≤ -((N : ℝ) + 2) / a :=
      (Real.log_le_iff_le_exp (hg_pos k)).mpr (hk.le.trans (min_le_right _ _))
    have hN_le : (N : ℝ) ≤ -2 - a * Real.log (g k) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le ha.le
      rw [mul_div_cancel₀ _ ha.ne'] at hmul; linarith
    have hlog_neg : Real.log (g k) ≤ 0 := Real.log_nonpos (hg_pos k).le hgk_lt1.le
    have hmono : -2 - a * Real.log (g k) ≤ -2 - f k * Real.log (g k) := by nlinarith [hfa k]
    calc (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
      _ ≤ ENNReal.ofReal (-2 - f k * Real.log (g k)) :=
          ENNReal.ofReal_le_ofReal (hN_le.trans hmono)
      _ ≤ bjKL (f k) (g k) := bjKL_ge_ofReal_neg_two_sub_mul_log (hf k) ⟨hg_pos k, hgk_lt1⟩

private lemma exists_rat_seq_tendsto_nhdsWithin {t b : ℝ} (htb : t < b) :
    ∃ q : ℕ → ℚ, (∀ k, t < q k ∧ (q k : ℝ) < b) ∧
      Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) := by
  obtain ⟨v, _, hv_gt, hv_lim⟩ := exists_seq_strictAnti_tendsto t
  choose q hq1 hq2 using fun k ↦ exists_rat_btwn (lt_min (hv_gt k) htb)
  refine ⟨q, fun k ↦ ⟨hq1 k, (hq2 k).trans_le (min_le_right _ _)⟩,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_lim
        (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le.trans (min_le_left _ _)))
      (Eventually.of_forall fun k ↦ (hq1 k).le)⟩

/-- Countable rational supremum representation of `bjStat`. -/
theorem bjStat_eq_iSup_rat {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) :
    bjStat x Q = ⨆ q : ℚ, bjKL (empiricalCdfOfFintype x q) (cdf Q q) := by
  refine le_antisymm ?_ (iSup_le fun q ↦ bjKL_le_bjStat x Q q)
  rw [bjStat_le_iff]; intro t
  set a : ℝ := empiricalCdfOfFintype x t; set b : ℝ := cdf Q t
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨empiricalCdfOfFintype_nonneg x t, empiricalCdfOfFintype_le_one x t⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg Q t, cdf_le_one Q t⟩
  obtain ⟨q, hq, hq_lim⟩ := exists_rat_seq_tendsto_nhdsWithin (lt_add_one t)
  have ha_lim : Tendsto (fun k ↦ empiricalCdfOfFintype x (q k)) atTop (𝓝 a) :=
    (continuousWithinAt_empiricalCdfOfFintype_Ici x t).tendsto.comp hq_lim
  have hb_lim : Tendsto (fun k ↦ cdf Q (q k)) atTop (𝓝 b) :=
    ((cdf Q).right_continuous t).tendsto.comp hq_lim
  have hle_rhs : ∀ k : ℕ, bjKL (empiricalCdfOfFintype x (q k)) (cdf Q (q k)) ≤
      ⨆ r : ℚ, bjKL (empiricalCdfOfFintype x r) (cdf Q r) :=
    fun k ↦ le_iSup (fun r : ℚ ↦ bjKL (empiricalCdfOfFintype x r) (cdf Q r)) (q k)
  rcases hb.1.eq_or_lt with hb0 | hb0_pos
  · rw [← hb0, bjKL_zero_right ha]; split_ifs with ha0
    · exact bot_le
    · rw [iSup_eq_top_of_forall_nat_le fun N ↦ ?_]
      obtain ⟨k, hk⟩ := exists_nat_le_bjKL_of_tendsto_zero
        (f := fun k ↦ empiricalCdfOfFintype x (q k)) (g := fun k ↦ cdf Q (q k))
        (fun _ ↦ ⟨empiricalCdfOfFintype_nonneg _ _, empiricalCdfOfFintype_le_one _ _⟩)
        (fun _ ↦ cdf_nonneg _ _) (lt_of_le_of_ne ha.1 (Ne.symm ha0))
        (fun k ↦ monotone_empiricalCdfOfFintype x (hq k).1.le) (hb0 ▸ hb_lim) N
      exact ⟨q k, hk⟩
  · rcases hb.2.eq_or_lt with hb1 | hb1_lt
    · rw [hb1, bjKL_one_right ha]; split_ifs with ha1
      · exact bot_le
      · obtain ⟨k, hk⟩ := (ha_lim.eventually (Iio_mem_nhds (lt_of_le_of_ne ha.2 ha1))).exists
        have hQk : cdf Q (q k) = 1 :=
          le_antisymm (cdf_le_one Q (q k)) (hb1 ▸ monotone_cdf Q (hq k).1.le)
        have hfk_mem : empiricalCdfOfFintype x (q k) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨empiricalCdfOfFintype_nonneg _ _, empiricalCdfOfFintype_le_one _ _⟩
        have htop : bjKL (empiricalCdfOfFintype x (q k)) (cdf Q (q k)) = ⊤ := by
          rw [hQk, bjKL_one_right hfk_mem, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne]
        exact le_top.trans (htop ▸ hle_rhs k)
    · exact le_of_tendsto (tendsto_bjKL_of_Icc_Ioo ha ⟨hb0_pos, hb1_lt⟩
        (fun k ↦ ⟨empiricalCdfOfFintype_nonneg _ _, empiricalCdfOfFintype_le_one _ _⟩)
        ha_lim hb_lim) (Eventually.of_forall hle_rhs)

/-- Countable rational supremum representation of `bjNullStat`. -/
theorem bjNullStat_eq_iSup_rat {κ : Type*} [Fintype κ] [Nonempty κ] (u : κ → ℝ) :
    bjNullStat u =
      ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
        bjKL (empiricalCdfOfFintype u q.1) q.1 := by
  refine le_antisymm ?_ (iSup_le fun q ↦ le_iSup
    (fun t : Set.Icc (0 : ℝ) 1 ↦ bjKL (empiricalCdfOfFintype u t.1) t.1) ⟨q.1, q.2⟩)
  rw [bjNullStat_def]; refine iSup_le fun t ↦ ?_
  set a : ℝ := empiricalCdfOfFintype u t.1
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨empiricalCdfOfFintype_nonneg u t.1, empiricalCdfOfFintype_le_one u t.1⟩
  rcases t.2.2.eq_or_lt with ht1 | ht1_lt
  · rw [ht1, bjKL_one_right ha]; split_ifs with ha1
    · exact bot_le
    · rw [iSup_eq_top_of_forall_nat_le fun N ↦ ?_]
      let qk : ℕ → ℚ := fun k ↦ 1 - 1 / ((k : ℚ) + 2)
      have hqk_Icc : ∀ k : ℕ, (qk k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hle2 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rw [show (qk k : ℝ) = 1 - 1 / ((k : ℝ) + 2) by push_cast [qk]; rfl]
        exact ⟨by linarith, by linarith [one_div_pos.mpr hk_pos]⟩
      have hqk_tend : Tendsto (fun k : ℕ ↦ 1 - (qk k : ℝ)) atTop (𝓝 0) := by
        rw [show (fun k : ℕ ↦ 1 - (qk k : ℝ)) = fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ by
          ext k; push_cast [qk]; ring]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      have hfa : ∀ k : ℕ, 1 - a ≤ 1 - empiricalCdfOfFintype u (qk k) := fun k ↦ by
        have hle : empiricalCdfOfFintype u (qk k) ≤ a := by
          dsimp only [a]; rw [ht1]; exact monotone_empiricalCdfOfFintype u (hqk_Icc k).2
        linarith
      obtain ⟨k, hk⟩ := exists_nat_le_bjKL_of_tendsto_zero
        (f := fun k ↦ 1 - empiricalCdfOfFintype u (qk k)) (g := fun k ↦ 1 - (qk k : ℝ))
        (fun k ↦ ⟨sub_nonneg.mpr (empiricalCdfOfFintype_le_one _ _),
          sub_le_self 1 (empiricalCdfOfFintype_nonneg _ _)⟩)
        (fun k ↦ sub_nonneg.mpr (hqk_Icc k).2) (sub_pos.mpr (lt_of_le_of_ne ha.2 ha1))
        hfa hqk_tend N
      refine ⟨⟨qk k, hqk_Icc k⟩, ?_⟩
      rwa [bjKL_symm ⟨empiricalCdfOfFintype_nonneg _ _, empiricalCdfOfFintype_le_one _ _⟩
        (hqk_Icc k)] at hk
  · obtain ⟨q, hq, hq_lim⟩ := exists_rat_seq_tendsto_nhdsWithin ht1_lt
    have hq_Ioo : ∀ k : ℕ, (q k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
      ⟨t.2.1.trans_lt (hq k).1, (hq k).2⟩
    have ha_lim : Tendsto (fun k ↦ empiricalCdfOfFintype u (q k)) atTop (𝓝 a) :=
      (continuousWithinAt_empiricalCdfOfFintype_Ici u t.1).tendsto.comp hq_lim
    have hq_nhds : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 t.1) :=
      hq_lim.mono_right nhdsWithin_le_nhds
    have hle_rhs : ∀ k : ℕ, bjKL (empiricalCdfOfFintype u (q k)) (q k) ≤
        ⨆ r : {r : ℚ // (r : ℝ) ∈ Set.Icc (0 : ℝ) 1},
          bjKL (empiricalCdfOfFintype u r.1) r.1 :=
      fun k ↦ le_iSup
        (fun r : {r : ℚ // (r : ℝ) ∈ Set.Icc (0 : ℝ) 1} ↦
          bjKL (empiricalCdfOfFintype u r.1) r.1)
        ⟨q k, Set.Ioo_subset_Icc_self (hq_Ioo k)⟩
    rcases t.2.1.eq_or_lt with ht0 | ht0_pos
    · rw [← ht0, bjKL_zero_right ha]; split_ifs with ha0
      · exact bot_le
      · rw [iSup_eq_top_of_forall_nat_le fun N ↦ ?_]
        obtain ⟨k, hk⟩ := exists_nat_le_bjKL_of_tendsto_zero
          (f := fun k ↦ empiricalCdfOfFintype u (q k)) (g := fun k ↦ (q k : ℝ))
          (fun _ ↦ ⟨empiricalCdfOfFintype_nonneg _ _, empiricalCdfOfFintype_le_one _ _⟩)
          (fun k ↦ (hq_Ioo k).1.le) (lt_of_le_of_ne ha.1 (Ne.symm ha0))
          (fun k ↦ monotone_empiricalCdfOfFintype u (hq k).1.le) (ht0 ▸ hq_nhds) N
        exact ⟨⟨q k, Set.Ioo_subset_Icc_self (hq_Ioo k)⟩, hk⟩
    · exact le_of_tendsto (tendsto_bjKL_of_Icc_Ioo ha ⟨ht0_pos, ht1_lt⟩
        (fun k ↦ ⟨empiricalCdfOfFintype_nonneg _ _, empiricalCdfOfFintype_le_one _ _⟩)
        ha_lim hq_nhds) (Eventually.of_forall hle_rhs)

/-- Measurability of `bjStat · Q` on `κ → ℝ`. -/
theorem measurable_bjStat {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦ bjStat x Q) := by
  rw [show (fun x : κ → ℝ ↦ bjStat x Q) =
      fun x ↦ ⨆ q : ℚ, bjKL (empiricalCdfOfFintype x q) (cdf Q q) from
    funext fun x ↦ bjStat_eq_iSup_rat x Q]
  exact Measurable.iSup fun q : ℚ ↦
    (measurable_bjKL_left (cdf Q q)).comp (measurable_empiricalCdfOfFintype_apply q)

/-- Measurability of `bjNullStat` on `κ → ℝ`. -/
theorem measurable_bjNullStat {κ : Type*} [Fintype κ] [Nonempty κ] :
    Measurable (fun u : κ → ℝ ↦ bjNullStat u) := by
  rw [show (fun u : κ → ℝ ↦ bjNullStat u) =
      fun u ↦ ⨆ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
        bjKL (empiricalCdfOfFintype u q.1) q.1 from
    funext fun u ↦ bjNullStat_eq_iSup_rat u]
  exact Measurable.iSup fun q ↦
    (measurable_bjKL_left (q.1 : ℝ)).comp (measurable_empiricalCdfOfFintype_apply q.1)

private lemma empiricalCdf_eq_zero_of_forall_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    {u : κ → ℝ} {t : ℝ} (h : ∀ i, t < u i) : empiricalCdfOfFintype u t = 0 := by
  rw [empiricalCdfOfFintype_apply]
  have hz : ∀ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = 0 := fun i ↦
    Set.indicator_of_notMem (not_le.mpr (h i)) _
  simp [hz]

private lemma empiricalCdf_eq_one_of_forall_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {u : κ → ℝ} {t : ℝ} (h : ∀ i, u i ≤ t) : empiricalCdfOfFintype u t = 1 := by
  rw [empiricalCdfOfFintype_apply]
  have ho : ∀ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = 1 := fun i ↦ by
    rw [Set.indicator_of_mem (h i), Pi.one_apply]
  simp [ho]

/-- If every coordinate `u i` lies strictly in `(0, 1)`, then `bjNullStat u < ⊤`. -/
theorem bjNullStat_lt_top_of_forall_mem_Ioo {κ : Type*} [Fintype κ] [Nonempty κ]
    {u : κ → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    bjNullStat u < ⊤ := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hu i).1
  have hM_lt1 : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hu i).2
  have hm_le_M : m ≤ M := by
    let i₀ : κ := Classical.arbitrary κ
    exact (Finset.inf'_le u (Finset.mem_univ i₀)).trans (Finset.le_sup' u (Finset.mem_univ i₀))
  have h1M_pos : 0 < 1 - M := sub_pos.mpr hM_lt1
  have hlogm_nn : 0 ≤ -Real.log m :=
    neg_nonneg.mpr (Real.log_nonpos hm_pos.le (hm_le_M.trans_lt hM_lt1).le)
  have hlogM_nn : 0 ≤ -Real.log (1 - M) :=
    neg_nonneg.mpr (Real.log_nonpos h1M_pos.le (by linarith))
  suffices hle : bjNullStat u ≤ ENNReal.ofReal (-Real.log m + -Real.log (1 - M)) from
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  rw [bjNullStat_def]
  refine iSup_le fun t ↦ ?_
  rcases t.2.1.eq_or_lt with ht0 | ht0_pos
  · have hemp := empiricalCdf_eq_zero_of_forall_lt fun i ↦ ht0 ▸ (hu i).1
    rw [hemp, ← ht0, bjKL_zero_right (Set.left_mem_Icc.mpr zero_le_one)]; simp
  · rcases t.2.2.eq_or_lt with ht1 | ht1_lt
    · have hemp := empiricalCdf_eq_one_of_forall_le fun i ↦ ht1 ▸ (hu i).2.le
      rw [hemp, ht1, bjKL_one_right (Set.right_mem_Icc.mpr zero_le_one)]; simp
    · by_cases htm : t.1 < m
      · have hemp : empiricalCdfOfFintype u t.1 = 0 :=
          empiricalCdf_eq_zero_of_forall_lt
            fun i ↦ htm.trans_le (Finset.inf'_le u (Finset.mem_univ i))
        rw [hemp, bjKL_zero_left ⟨ht0_pos.le, ht1_lt⟩]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [neg_le_neg (Real.log_le_log h1M_pos (by linarith : 1 - M ≤ 1 - t.1))])
      · by_cases hMt : M ≤ t.1
        · have hemp := empiricalCdf_eq_one_of_forall_le fun i ↦
            (Finset.le_sup' u (Finset.mem_univ i)).trans hMt
          rw [hemp, bjKL_one_left ⟨ht0_pos, ht1_lt.le⟩]
          exact ENNReal.ofReal_le_ofReal (by
            linarith [neg_le_neg (Real.log_le_log hm_pos (hm_le_M.trans hMt))])
        · set a : ℝ := empiricalCdfOfFintype u t.1
          have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨empiricalCdfOfFintype_nonneg u t.1, empiricalCdfOfFintype_le_one u t.1⟩
          rw [bjKL_eq_ofReal_mul_log_of_Ioo ha ⟨ht0_pos, ht1_lt⟩]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_log_nonpos_of_mem_Icc ha
          have h2 := mul_log_nonpos_of_mem_Icc
            (⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩ : 1 - a ∈ Set.Icc (0 : ℝ) 1)
          have h4 : 0 ≤ -Real.log t.1 := neg_nonneg.mpr (Real.log_nonpos ht0_pos.le ht1_lt.le)
          have h5 : -a * Real.log t.1 ≤ -Real.log m := by
            have := mul_le_mul_of_nonneg_right ha.2 h4
            have := neg_le_neg (Real.log_le_log hm_pos (not_lt.mp htm))
            linarith
          have h7 : 0 ≤ -Real.log (1 - t.1) :=
            neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr ht1_lt).le (by linarith [ht0_pos]))
          have h8 : -(1 - a) * Real.log (1 - t.1) ≤ -Real.log (1 - M) := by
            have := mul_le_mul_of_nonneg_right (by linarith [ha.1] : 1 - a ≤ 1) h7
            have := neg_le_neg
              (Real.log_le_log h1M_pos (by linarith [not_le.mp hMt] : 1 - M ≤ 1 - t.1))
            linarith
          linarith

private lemma uniformMeasure_compl_Ioo_eq_zero :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have h1 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  exact (prob_compl_eq_zero_iff measurableSet_Ioo).mpr h1

/-- Under i.i.d. `Unif(0, 1)` coordinates, `bjNullStat u < ⊤` almost surely. -/
theorem bjNullStat_lt_top_ae (κ : Type*) [Fintype κ] [Nonempty κ] :
    ∀ᵐ u ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1), bjNullStat u < ⊤ := by
  have hae_coord : ∀ i : κ,
      ∀ᵐ u ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1),
        u i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1) i
    rw [ae_iff, show {u : κ → ℝ | u i ∉ Set.Ioo (0 : ℝ) 1} =
        Function.eval i ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
      hmp.measure_preimage measurableSet_Ioo.compl.nullMeasurableSet,
      uniformMeasure_compl_Ioo_eq_zero]
  filter_upwards [ae_all_iff.mpr hae_coord] with u hu
  exact bjNullStat_lt_top_of_forall_mem_Ioo hu

end BerkJonesDefs

/-! ### 2. Probability Integral Transform Distributional Invariance -/

section PitInvariance

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) :=
  ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

/-- Bridge between `Measure.cdf_map_eq_volume_restrict` and `TauCeti.Probability.uniformMeasure`:
for any atomless probability measure `Q` on `ℝ`, `Q.map (cdf Q) = uniformMeasure 0 1`. -/
theorem cdf_map_eq_uniformMeasure (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] :
    Q.map (cdf Q) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [Measure.cdf_map_eq_volume_restrict Q, TauCeti.Probability.uniformMeasure_eq_smul,
    sub_zero, ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- For an atomless probability law `Q`, almost every `y` satisfies `cdf Q y ∈ (0, 1)` and
`cdf Q x < cdf Q y` for every `x < y`. -/
theorem ae_cdf_mem_Ioo_and_strictMono_lt (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] :
    ∀ᵐ y ∂Q, cdf Q y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x < y, cdf Q x < cdf Q y := by
  have hae_mem : ∀ᵐ y ∂Q, cdf Q y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff, show {y : ℝ | cdf Q y ∉ Set.Ioo (0 : ℝ) 1} =
        (cdf Q) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (monotone_cdf Q).measurable measurableSet_Ioo.compl,
      cdf_map_eq_uniformMeasure Q, uniformMeasure_compl_Ioo_eq_zero]
  have hae_plat : ∀ᵐ y ∂Q, ∀ q : ℚ, ¬ ((q : ℝ) < y ∧ cdf Q q = cdf Q y) :=
    (eventually_countable_forall (l := ae Q) (ι := ℚ) (α := ℝ)
      (p := fun y q ↦ ¬ ((q : ℝ) < y ∧ cdf Q q = cdf Q y))).mpr
      fun q ↦ Measure.ae_not_of_lt_of_cdf_eq Q q
  filter_upwards [hae_mem, hae_plat] with y hymem hyplat
  refine ⟨hymem, fun x hxy ↦ ?_⟩
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  have hle : cdf Q x ≤ cdf Q q := monotone_cdf Q hxq.le
  have hle2 : cdf Q q ≤ cdf Q y := monotone_cdf Q hqy.le
  exact lt_of_le_of_ne (hle.trans hle2) fun heq ↦
    hyplat q ⟨hqy, le_antisymm hle2 (heq ▸ hle)⟩

/-- Deterministic equality `bjStat x Q = bjNullStat (cdf Q ∘ x)` when every sample point `x i`
has interior CDF value and no left plateau. -/
theorem bjStat_eq_bjNullStat_of_forall {κ : Type*} [Fintype κ] [Nonempty κ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [NullSingletonClass Q] {x : κ → ℝ}
    (hx_mem : ∀ i, cdf Q (x i) ∈ Set.Ioo (0 : ℝ) 1)
    (hx_lt : ∀ i t, t < x i → cdf Q t < cdf Q (x i)) :
    bjStat x Q = bjNullStat (fun i ↦ cdf Q (x i)) := by
  let u : κ → ℝ := fun i ↦ cdf Q (x i)
  have hle_iff : ∀ t : ℝ, ∀ i : κ, x i ≤ t ↔ u i ≤ cdf Q t := fun t i ↦
    ⟨fun hit ↦ monotone_cdf Q hit,
      fun hut ↦ by by_contra hti; exact absurd hut (not_le.mpr (hx_lt i t (not_le.mp hti)))⟩
  have hemp_eq : ∀ t : ℝ, empiricalCdfOfFintype x t = empiricalCdfOfFintype u (cdf Q t) := by
    intro t; rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ≤ t
    · simp [hxi, (hle_iff t i).mp hxi]
    · have hnu : ¬ (u i ≤ cdf Q t) := fun h ↦ hxi ((hle_iff t i).mpr h)
      simp [hxi, hnu]
  refine le_antisymm ?_ ?_
  · rw [bjStat_le_iff]; intro t; rw [hemp_eq t]
    exact le_iSup (fun s : Set.Icc (0 : ℝ) 1 ↦ bjKL (empiricalCdfOfFintype u s.1) s.1)
      ⟨cdf Q t, cdf_nonneg Q t, cdf_le_one Q t⟩
  · rw [bjNullStat_def]; refine iSup_le fun s ↦ ?_
    rcases s.2.1.eq_or_lt with hs0 | hs0_pos
    · have hemp0 := empiricalCdf_eq_zero_of_forall_lt fun i ↦ hs0 ▸ (hx_mem i).1
      rw [hemp0, ← hs0, bjKL_zero_right (Set.left_mem_Icc.mpr zero_le_one)]; simp
    · rcases s.2.2.eq_or_lt with hs1 | hs1_lt
      · have hemp1 := empiricalCdf_eq_one_of_forall_le fun i ↦ hs1 ▸ (hx_mem i).2.le
        rw [hemp1, hs1, bjKL_one_right (Set.right_mem_Icc.mpr zero_le_one)]; simp
      · set t : ℝ := Q.quantile s.1
        have hcdf_t : cdf Q t = s.1 := Q.cdf_quantile_of_noAtoms hs0_pos hs1_lt
        have hemp_t : empiricalCdfOfFintype u s.1 = empiricalCdfOfFintype x t := by
          rw [← hcdf_t, hemp_eq t]
        rw [hemp_t, ← hcdf_t]; exact bjKL_le_bjStat x Q t

private lemma ae_cdf_X_mem_Ioo_and_strictMono {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    {μ : Measure Ω} {Q : Measure ℝ} [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) :
    ∀ᵐ ω ∂μ, ∀ i : κ,
      cdf Q (X i ω) ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ t < X i ω, cdf Q t < cdf Q (X i ω) := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hae_map : ∀ᵐ y ∂(μ.map (X i)),
      cdf Q y ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ t < y, cdf Q t < cdf Q y := by
    rw [hmap i]; exact ae_cdf_mem_Ioo_and_strictMono_lt Q
  exact ae_of_ae_map (hX i).aemeasurable hae_map

/-- Almost-sure PIT identity `bjStat (X · ω) Q = bjNullStat (cdf Q (X · ω))`. -/
theorem bjStat_ae_eq_bjNullStat {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} {Q : Measure ℝ} [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) :
    ∀ᵐ ω ∂μ, bjStat (fun i ↦ X i ω) Q = bjNullStat (fun i ↦ cdf Q (X i ω)) := by
  filter_upwards [ae_cdf_X_mem_Ioo_and_strictMono hX hmap] with ω hω
  exact bjStat_eq_bjNullStat_of_forall (fun i ↦ (hω i).1) (fun i t ht ↦ (hω i).2 t ht)

/-- Under an atomless law `Q` and marginal laws `Q`, `bjStat (X · ω) Q < ⊤` almost surely. -/
theorem bjStat_lt_top_ae {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} {Q : Measure ℝ} [IsProbabilityMeasure Q] [NullSingletonClass Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) :
    ∀ᵐ ω ∂μ, bjStat (fun i ↦ X i ω) Q < ⊤ := by
  filter_upwards [ae_cdf_X_mem_Ioo_and_strictMono hX hmap] with ω hω
  rw [bjStat_eq_bjNullStat_of_forall (fun i ↦ (hω i).1) (fun i t ht ↦ (hω i).2 t ht)]
  exact bjNullStat_lt_top_of_forall_mem_Ioo fun i ↦ (hω i).1

/-- Extended-real PIT distributional invariance for `bjStat` under i.i.d. atomless sampling. -/
theorem map_bjStat_eq_map_bjNullStat {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ) :
    μ.map (fun ω ↦ bjStat (fun i ↦ X i ω) Q) =
      (Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1).map bjNullStat := by
  let U : κ → Ω → ℝ := fun i ω ↦ cdf Q (X i ω)
  have hU_m : ∀ i, Measurable (U i) := fun i ↦ (monotone_cdf Q).measurable.comp (hX i)
  have hU_map : ∀ i, μ.map (U i) = TauCeti.Probability.uniformMeasure 0 1 := fun i ↦ by
    change μ.map (cdf Q ∘ X i) = _
    rw [← Measure.map_map (monotone_cdf Q).measurable (hX i), hmap i, cdf_map_eq_uniformMeasure Q]
  have hpi : μ.map (fun ω i ↦ U i ω) =
      Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1 := by
    have hU_ind := hindep.comp (fun _ ↦ cdf Q) (fun _ ↦ (monotone_cdf Q).measurable)
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hU_m i).aemeasurable).mp hU_ind]
    congr 1; exact funext hU_map
  rw [Measure.map_congr (bjStat_ae_eq_bjNullStat hX hmap)]
  change μ.map (bjNullStat ∘ fun ω i ↦ U i ω) = _
  rw [← Measure.map_map measurable_bjNullStat (measurable_pi_iff.mpr hU_m), hpi]

end PitInvariance

/-! ### 3. Null Distribution, Quantile, P-Value, and Sublevel Confidence Bands -/

section QuantilePValueAndBands

/-- Null distribution of `(bjNullStat u).toReal` under i.i.d. `Unif(0, 1)` observations
(Appendix F, L1547). -/
def bjNullLaw (κ : Type*) [Fintype κ] [Nonempty κ] : Measure ℝ :=
  (Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1).map
    fun u ↦ (bjNullStat u).toReal

lemma bjNullLaw_def (κ : Type*) [Fintype κ] [Nonempty κ] :
    bjNullLaw κ = (Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1).map
      fun u ↦ (bjNullStat u).toReal := by rfl

instance isProbabilityMeasure_bjNullLaw (κ : Type*) [Fintype κ] [Nonempty κ] :
    IsProbabilityMeasure (bjNullLaw κ) := by
  rw [bjNullLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_bjNullStat.ennreal_toReal.aemeasurable).mpr inferInstance

/-- Real-valued PIT distributional invariance for `(bjStat · Q).toReal`. -/
theorem map_toReal_bjStat_eq_bjNullLaw {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] [NullSingletonClass Q] {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) :
    μ.map (fun ω ↦ (bjStat (fun i ↦ X i ω) Q).toReal) = bjNullLaw κ := by
  rw [bjNullLaw_def]
  have hm1 : Measurable (fun ω ↦ bjStat (fun i ↦ X i ω) Q) :=
    (measurable_bjStat Q).comp (measurable_pi_iff.mpr hX)
  change μ.map (ENNReal.toReal ∘ fun ω ↦ bjStat (fun i ↦ X i ω) Q) =
    (Measure.pi fun _ : κ ↦ TauCeti.Probability.uniformMeasure 0 1).map
      (ENNReal.toReal ∘ bjNullStat)
  rw [← Measure.map_map ENNReal.measurable_toReal hm1,
    ← Measure.map_map ENNReal.measurable_toReal measurable_bjNullStat,
    map_bjStat_eq_map_bjNullStat hX hmap hindep]

private lemma cdf_bjNullLaw_of_neg {κ : Type*} [Fintype κ] [Nonempty κ]
    {x : ℝ} (hx : x < 0) : cdf (bjNullLaw κ) x = 0 := by
  rw [cdf_eq_real, bjNullLaw_def,
    MeasureTheory.map_measureReal_apply measurable_bjNullStat.ennreal_toReal measurableSet_Iic]
  have hpre : (fun u : κ → ℝ ↦ (bjNullStat u).toReal) ⁻¹' Set.Iic x = ∅ := by
    ext u; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le ENNReal.toReal_nonneg
  rw [hpre, measureReal_empty]

/-- Critical value `q_{n_k}(1 - α)`: the `(1 - α)`-quantile of `bjNullLaw κ`
(Appendix F, L1547). -/
def bjQuantile (κ : Type*) [Fintype κ] [Nonempty κ] (α : ℝ) : ℝ :=
  (bjNullLaw κ).quantile (1 - α)

lemma bjQuantile_def (κ : Type*) [Fintype κ] [Nonempty κ] (α : ℝ) :
    bjQuantile κ α = (bjNullLaw κ).quantile (1 - α) := by rfl

lemma bjQuantile_nonneg (κ : Type*) [Fintype κ] [Nonempty κ] (α : ℝ) :
    0 ≤ bjQuantile κ α := by
  rcases le_or_gt 1 α with hα1 | hα1
  · rw [bjQuantile_def, Measure.quantile_of_nonpos _ (by linarith)]
  · rw [bjQuantile_def, Measure.quantile_def]
    refine Real.sInf_nonneg fun x hx ↦ ?_
    by_contra hx_neg
    have hcdf0 : cdf (bjNullLaw κ) x = 0 := cdf_bjNullLaw_of_neg (not_le.mp hx_neg)
    change 1 - α ≤ cdf (bjNullLaw κ) x at hx; linarith

/-- Berk--Jones p-value `p_k^{BJ}(F)` (returning `0` when `bjStat x Q = ⊤`, and otherwise the
upper-tail probability `(bjNullLaw κ).real (Ici (bjStat x Q).toReal)`). -/
def bjPValue {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) : ℝ :=
  if bjStat x Q = ⊤ then 0 else (bjNullLaw κ).real (Set.Ici (bjStat x Q).toReal)

lemma bjPValue_def {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    bjPValue x Q =
      if bjStat x Q = ⊤ then 0 else (bjNullLaw κ).real (Set.Ici (bjStat x Q).toReal) := by rfl

lemma bjPValue_of_eq_top {κ : Type*} [Fintype κ] [Nonempty κ] {x : κ → ℝ} {Q : Measure ℝ}
    (htop : bjStat x Q = ⊤) : bjPValue x Q = 0 := by
  rw [bjPValue_def, ite_eq_left_iff.mpr fun h ↦ absurd htop h]

lemma bjPValue_of_ne_top {κ : Type*} [Fintype κ] [Nonempty κ] {x : κ → ℝ} {Q : Measure ℝ}
    (hne : bjStat x Q ≠ ⊤) : bjPValue x Q = (bjNullLaw κ).real (Set.Ici (bjStat x Q).toReal) := by
  rw [bjPValue_def, ite_eq_right hne]

lemma bjPValue_nonneg {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    0 ≤ bjPValue x Q := by
  rw [bjPValue_def]; split_ifs <;> [exact le_rfl; exact measureReal_nonneg]

lemma bjPValue_le_one {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    bjPValue x Q ≤ 1 := by
  rw [bjPValue_def]; split_ifs <;> [exact zero_le_one; exact measureReal_le_one]

lemma bjPValue_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (Q : Measure ℝ) :
    bjPValue x Q ∈ Set.Icc (0 : ℝ) 1 := ⟨bjPValue_nonneg x Q, bjPValue_le_one x Q⟩

/-- Measurability of `bjPValue · Q` on `κ → ℝ`. -/
theorem measurable_bjPValue {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦ bjPValue x Q) := by
  rw [show (fun x : κ → ℝ ↦ bjPValue x Q) = fun x ↦
      if bjStat x Q = ⊤ then 0 else (bjNullLaw κ).real (Set.Ici (bjStat x Q).toReal) from
    funext fun x ↦ bjPValue_def x Q]
  have hm_stat : Measurable (fun x : κ → ℝ ↦ bjStat x Q) := measurable_bjStat Q
  have hanti : Antitone (fun y : ℝ ↦ (bjNullLaw κ).real (Set.Ici y)) :=
    fun _ _ hxy ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hxy)
  exact measurable_const.ite (hm_stat (MeasurableSet.singleton ⊤))
    (hanti.measurable.comp hm_stat.ennreal_toReal)

/-- **Super-uniformity of the BJ p-value** under i.i.d. sampling from an atomless law `Q`. -/
theorem bjPValue_superuniform {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | bjPValue (fun i ↦ X i ω) Q ≤ α} ≤ α := by
  rcases le_or_gt 1 α with hα1 | hα1
  · exact measureReal_le_one.trans hα1
  have htop_null : μ {ω | bjStat (fun i ↦ X i ω) Q = ⊤} = 0 := by
    simpa [ae_iff] using bjStat_lt_top_ae hX hmap
  let S : Set Ω := {ω | (bjNullLaw κ).real (Set.Ici (bjStat (fun i ↦ X i ω) Q).toReal) ≤ α}
  have hsub : {ω | bjPValue (fun i ↦ X i ω) Q ≤ α} ⊆
      S ∪ {ω | bjStat (fun i ↦ X i ω) Q = ⊤} := fun ω hω ↦ by
    by_cases htop : bjStat (fun i ↦ X i ω) Q = ⊤
    · exact Or.inr htop
    · refine Or.inl ?_
      change (bjNullLaw κ).real (Set.Ici (bjStat (fun i ↦ X i ω) Q).toReal) ≤ α
      rwa [← bjPValue_of_ne_top htop]
  have hm_stat : Measurable (fun ω ↦ (bjStat (fun i ↦ X i ω) Q).toReal) :=
    ((measurable_bjStat Q).comp (measurable_pi_iff.mpr hX)).ennreal_toReal
  have hanti : Antitone (fun y : ℝ ↦ (bjNullLaw κ).real (Set.Ici y)) :=
    fun _ _ hxy ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hxy)
  have hSm : MeasurableSet {y : ℝ | (bjNullLaw κ).real (Set.Ici y) ≤ α} :=
    hanti.measurable measurableSet_Iic
  have hpvar_law : PaperLib.ProbabilityTheory.IsPVariable
      (fun y : ℝ ↦ (bjNullLaw κ).real (Set.Ici y)) (bjNullLaw κ) :=
    PaperLib.ProbabilityTheory.isPVariable_measureReal_ge measurable_id
  have hS_le : μ.real S ≤ α := by
    rw [show S = (fun ω ↦ (bjStat (fun i ↦ X i ω) Q).toReal) ⁻¹'
        {y : ℝ | (bjNullLaw κ).real (Set.Ici y) ≤ α} from rfl,
      ← MeasureTheory.map_measureReal_apply hm_stat hSm,
      map_toReal_bjStat_eq_bjNullLaw hX hmap hindep]
    exact hpvar_law.measureReal_le ⟨hα, hα1.le⟩
  calc μ.real {ω | bjPValue (fun i ↦ X i ω) Q ≤ α}
      ≤ μ.real (S ∪ {ω | bjStat (fun i ↦ X i ω) Q = ⊤}) := measureReal_mono hsub
    _ ≤ μ.real S + μ.real {ω | bjStat (fun i ↦ X i ω) Q = ⊤} := measureReal_union_le _ _
    _ = μ.real S := by simp [Measure.real, htop_null]
    _ ≤ α := hS_le

/-- Under i.i.d. sampling from an atomless law `Q`, `bjPValue (X · ω) Q` is a canonical
`PaperLib.ProbabilityTheory.IsPVariable` under `μ`. -/
theorem bjPValue_isPVariable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ) :
    PaperLib.ProbabilityTheory.IsPVariable (fun ω ↦ bjPValue (fun i ↦ X i ω) Q) μ :=
  ⟨((measurable_bjPValue Q).comp (measurable_pi_iff.mpr hX)).aemeasurable,
    Eventually.of_forall fun ω ↦ bjPValue_nonneg (fun i ↦ X i ω) Q,
    Eventually.of_forall fun ω ↦ bjPValue_le_one (fun i ↦ X i ω) Q,
    fun _ hα ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (bjPValue_superuniform hX hmap hindep hα.1)⟩

/-- Almost surely under i.i.d. atomless sampling, `0 < bjPValue (X · ω) Q ∧ bjPValue ≤ 1`. -/
theorem bjPValue_pos_ae {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ) :
    ∀ᵐ ω ∂μ, 0 < bjPValue (fun i ↦ X i ω) Q ∧ bjPValue (fun i ↦ X i ω) Q ≤ 1 := by
  filter_upwards [PaperLib.ProbabilityTheory.IsPVariable.ae_pos
    (bjPValue_isPVariable hX hmap hindep)] with ω hpos
  exact ⟨hpos, bjPValue_le_one (fun i ↦ X i ω) Q⟩

/-- Acceptance implication between the BJ p-value and the `(1 - α)` quantile of `bjNullLaw κ`. -/
theorem bjStat_le_ofReal_bjQuantile_of_lt_bjPValue {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) {α : ℝ} (hα₀ : 0 < α) (hlt : α < bjPValue x Q) :
    bjStat x Q ≤ ENNReal.ofReal (bjQuantile κ α) := by
  have hne : bjStat x Q ≠ ⊤ := fun htop ↦ by rw [bjPValue_of_eq_top htop] at hlt; linarith
  rw [bjPValue_of_ne_top hne] at hlt
  by_contra hnot
  have hlt_enn : ENNReal.ofReal (bjQuantile κ α) < bjStat x Q := not_le.mp hnot
  rw [← ENNReal.ofReal_toReal hne] at hlt_enn
  have hstat_pos : 0 < (bjStat x Q).toReal := by
    by_contra hle0
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle0)] at hlt_enn
    exact not_lt_of_ge (bot_le : 0 ≤ ENNReal.ofReal (bjQuantile κ α)) hlt_enn
  have hp_le : (bjNullLaw κ).real (Set.Ici (bjStat x Q).toReal) ≤
      (bjNullLaw κ).real (Set.Ioi (bjQuantile κ α)) :=
    measureReal_mono fun _ hy ↦
      ((ENNReal.ofReal_lt_ofReal_iff hstat_pos).mp hlt_enn).trans_le hy
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, bjQuantile_def] at hp_le
  have hq_le := (bjNullLaw κ).le_cdf_quantile (by linarith : 1 - α < 1)
  linarith

/-- Contrapositive rejection implication: exceeding `bjQuantile κ α` implies `bjPValue ≤ α`. -/
theorem bjPValue_le_of_ofReal_bjQuantile_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) {α : ℝ} (hα₀ : 0 < α)
    (hgt : ENNReal.ofReal (bjQuantile κ α) < bjStat x Q) :
    bjPValue x Q ≤ α := by
  by_contra hnot
  exact absurd (bjStat_le_ofReal_bjQuantile_of_lt_bjPValue x Q hα₀ (not_le.mp hnot))
    (not_le.mpr hgt)

/-- Marginal `(1 - α)` rejection probability bound for the Berk--Jones statistic: under
i.i.d. sampling from an atomless probability law `Q`, `bjStat > bjQuantile κ α` holds with
probability at most `α`. -/
theorem measureReal_bjStat_gt_bjQuantile_le {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] [NullSingletonClass Q] {X : κ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {α : ℝ} (hα₀ : 0 < α) :
    μ.real {ω | ENNReal.ofReal (bjQuantile κ α) < bjStat (fun i ↦ X i ω) Q} ≤ α := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (bjPValue_superuniform hX hmap hindep hα₀.le)
  exact bjPValue_le_of_ofReal_bjQuantile_lt (fun i ↦ X i ω) Q hα₀ hω

/-- Lower Berk--Jones CDF confidence bound `L_k^{BJ}(t)` at critical level `c`
(Appendix F, L1555--1564), defined via `InformationTheory.binaryKLLowerInv`. -/
def bjBandLower {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) : ℝ :=
  InformationTheory.binaryKLLowerInv
    ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
      empiricalCdfOfFintype_le_one x t⟩
    (ENNReal.ofReal c)

/-- Upper Berk--Jones CDF confidence bound `U_k^{BJ}(t)` at critical level `c`
(Appendix F, L1555--1564), defined via `InformationTheory.binaryKLUpperInv`. -/
def bjBandUpper {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) : ℝ :=
  InformationTheory.binaryKLUpperInv
    ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
      empiricalCdfOfFintype_le_one x t⟩
    (ENNReal.ofReal c)

lemma bjBandLower_def {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    bjBandLower x c t = InformationTheory.binaryKLLowerInv
      ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
        empiricalCdfOfFintype_le_one x t⟩
      (ENNReal.ofReal c) := by rfl

lemma bjBandUpper_def {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    bjBandUpper x c t = InformationTheory.binaryKLUpperInv
      ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
        empiricalCdfOfFintype_le_one x t⟩
      (ENNReal.ofReal c) := by rfl

lemma bjBandLower_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    bjBandLower x c t ∈ Set.Icc (0 : ℝ) 1 :=
  InformationTheory.binaryKLLowerInv_mem_Icc _ _

lemma bjBandUpper_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    bjBandUpper x c t ∈ Set.Icc (0 : ℝ) 1 :=
  InformationTheory.binaryKLUpperInv_mem_Icc _ _

lemma bjBandLower_le_empiricalCdf {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    bjBandLower x c t ≤ empiricalCdfOfFintype x t :=
  InformationTheory.binaryKLLowerInv_le _ _

lemma empiricalCdf_le_bjBandUpper {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    empiricalCdfOfFintype x t ≤ bjBandUpper x c t :=
  InformationTheory.le_binaryKLUpperInv
    ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
      empiricalCdfOfFintype_le_one x t⟩
    (ENNReal.ofReal c)

lemma bjBandLower_le_bjBandUpper {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t : ℝ) :
    bjBandLower x c t ≤ bjBandUpper x c t :=
  InformationTheory.binaryKLLowerInv_le_binaryKLUpperInv _ _

lemma monotone_bjBandLower {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c : ℝ) :
    Monotone (bjBandLower x c) := by
  intro t₁ t₂ ht
  rw [bjBandLower_def, bjBandLower_def]
  exact InformationTheory.binaryKLLowerInv_mono_left
    (monotone_empiricalCdfOfFintype x ht) (ENNReal.ofReal c)

lemma continuousWithinAt_bjBandLower_Ici {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (c t : ℝ) :
    ContinuousWithinAt (bjBandLower x c) (Set.Ici t) t := by
  have hfun : bjBandLower x c =
      (Function.uncurry InformationTheory.binaryKLLowerInv) ∘ fun s : ℝ ↦
        ((⟨empiricalCdfOfFintype x s, empiricalCdfOfFintype_nonneg x s,
            empiricalCdfOfFintype_le_one x s⟩ : unitInterval),
          ENNReal.ofReal c) := by
    ext s
    rfl
  rw [hfun]
  exact InformationTheory.continuous_binaryKLLowerInv.continuousAt.comp_continuousWithinAt
    (ContinuousWithinAt.prodMk
      (tendsto_subtype_rng.mpr (continuousWithinAt_empiricalCdfOfFintype_Ici x t))
      continuousWithinAt_const)

/-- Pointwise equivalence between membership in the closed BJ interval `[bjBandLower, bjBandUpper]`
and the KL sublevel condition `bjKL (F̂(t), v) ≤ ENNReal.ofReal c`. -/
theorem mem_bjBand_iff {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (c t v : ℝ) :
    (bjBandLower x c t ≤ v ∧ v ≤ bjBandUpper x c t) ↔
      v ∈ Set.Icc (0 : ℝ) 1 ∧ bjKL (empiricalCdfOfFintype x t) v ≤ ENNReal.ofReal c := by
  let p : unitInterval :=
    ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
      empiricalCdfOfFintype_le_one x t⟩
  constructor
  · rintro ⟨hL, hU⟩
    have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(bjBandLower_mem_Icc x c t).1.trans hL, hU.trans (bjBandUpper_mem_Icc x c t).2⟩
    refine ⟨hv, ?_⟩
    rw [bjKL_of_Icc p.2 hv]
    exact (InformationTheory.binaryKL_le_iff_mem_Icc p ⟨v, hv⟩ (ENNReal.ofReal c)).mpr ⟨hL, hU⟩
  · rintro ⟨hv, hkl⟩
    rw [bjKL_of_Icc p.2 hv] at hkl
    exact (InformationTheory.binaryKL_le_iff_mem_Icc p ⟨v, hv⟩ (ENNReal.ofReal c)).mp hkl

/-- Uniform coverage equivalence (Appendix F, L1549--1564): the BJ band `[bjBandLower, bjBandUpper]`
at critical value `c` covers `cdf Q` everywhere iff `bjStat x Q ≤ ENNReal.ofReal c`. -/
theorem forall_mem_bjBand_iff_bjStat_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) (c : ℝ) :
    (∀ t : ℝ, bjBandLower x c t ≤ cdf Q t ∧ cdf Q t ≤ bjBandUpper x c t) ↔
      bjStat x Q ≤ ENNReal.ofReal c := by
  rw [bjStat_le_iff]; refine forall_congr' fun t ↦ ?_; rw [mem_bjBand_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨cdf_nonneg Q t, cdf_le_one Q t⟩, h⟩⟩

/-- Marginal `(1 - α)` confidence band validity (Appendix F, L1547--1564): the acceptance
region `bjStat (X · ω) Q ≤ ENNReal.ofReal (bjQuantile κ α)`, equivalently uniform containment
of `cdf Q` in `[bjBandLower, bjBandUpper]`, has probability at least `1 - α`. -/
theorem bjBand_coverage_ge {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {α : ℝ} (hα₀ : 0 < α) :
    1 - α ≤ μ.real {ω | ∀ t : ℝ,
      bjBandLower (fun i ↦ X i ω) (bjQuantile κ α) t ≤ cdf Q t ∧
        cdf Q t ≤ bjBandUpper (fun i ↦ X i ω) (bjQuantile κ α) t} := by
  let S : Set Ω := {ω | ∀ t : ℝ,
    bjBandLower (fun i ↦ X i ω) (bjQuantile κ α) t ≤ cdf Q t ∧
      cdf Q t ≤ bjBandUpper (fun i ↦ X i ω) (bjQuantile κ α) t}
  have hm : Measurable (fun ω ↦ bjStat (fun i ↦ X i ω) Q) :=
    (measurable_bjStat Q).comp (measurable_pi_iff.mpr hX)
  have hset_eq : S = {ω | bjStat (fun i ↦ X i ω) Q ≤ ENNReal.ofReal (bjQuantile κ α)} := by
    ext ω
    exact forall_mem_bjBand_iff_bjStat_le (fun i ↦ X i ω) Q (bjQuantile κ α)
  have hmeas : MeasurableSet S := by
    rw [hset_eq]
    exact hm measurableSet_Iic
  have hcompl : Sᶜ = {ω | ENNReal.ofReal (bjQuantile κ α) < bjStat (fun i ↦ X i ω) Q} := by
    rw [hset_eq]
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hcompl_prob : μ.real Sᶜ = 1 - μ.real S := probReal_compl_eq_one_sub hmeas
  rw [hcompl] at hcompl_prob
  change 1 - α ≤ μ.real S
  linarith [measureReal_bjStat_gt_bjQuantile_le hX hmap hindep hα₀]

/-- Miscoverage characterization for `[bjBandLower, bjBandUpper]`. -/
theorem exists_not_mem_bjBand_iff_bjStat_gt {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (Q : Measure ℝ) (c : ℝ) :
    (∃ t : ℝ, ¬ (bjBandLower x c t ≤ cdf Q t ∧ cdf Q t ≤ bjBandUpper x c t)) ↔
      ENNReal.ofReal c < bjStat x Q := by
  rw [← not_forall, forall_mem_bjBand_iff_bjStat_le, not_le]

/-- Pinsker comparison (Appendix F, L1569--1575): any point in the BJ confidence band at level `c`
also lies within the symmetric radius `Real.sqrt (c / 2)` around `empiricalCdfOfFintype x t`. -/
theorem abs_sub_le_sqrt_div_two_of_mem_bjBand {κ : Type*} [Fintype κ] [Nonempty κ]
    {x : κ → ℝ} {c t v : ℝ} (hc : 0 ≤ c)
    (hv : bjBandLower x c t ≤ v ∧ v ≤ bjBandUpper x c t) :
    |empiricalCdfOfFintype x t - v| ≤ Real.sqrt (c / 2) := by
  let p : unitInterval :=
    ⟨empiricalCdfOfFintype x t, empiricalCdfOfFintype_nonneg x t,
      empiricalCdfOfFintype_le_one x t⟩
  have hlo : (p : ℝ) - Real.sqrt (c / 2) ≤ v := by
    have h := InformationTheory.sub_sqrt_le_binaryKLLowerInv p (ENNReal.ofReal_ne_top (r := c))
    rw [ENNReal.toReal_ofReal hc] at h
    exact h.trans hv.1
  have hhi : v ≤ (p : ℝ) + Real.sqrt (c / 2) := by
    have h := InformationTheory.binaryKLUpperInv_le_add_sqrt p (ENNReal.ofReal_ne_top (r := c))
    rw [ENNReal.toReal_ofReal hc] at h
    exact hv.2.trans h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end QuantilePValueAndBands

/-! ### 4. Berk--Jones PS-DME FCR Control and Correlated Non-Vacuity Witness -/

section BerkJonesPsDme

/-- Post-selection Berk--Jones lower CDF bound `L_k(t)` using critical value
`bjQuantile κ (calibratorInv f (ENNReal.ofReal (K / (δ * kCard))))`, returning `0` when
`calibratorInv = 0`. -/
def bjPsBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ t : ℝ) : ℝ :=
  if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 0
  else bjBandLower xFull
    (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) t

/-- Post-selection Berk--Jones upper CDF bound `U_k(t)` using critical value
`bjQuantile κ (calibratorInv f (ENNReal.ofReal (K / (δ * kCard))))`, returning `1` when
`calibratorInv = 0`. -/
def bjPsBandUpper {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ t : ℝ) : ℝ :=
  if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 1
  else bjBandUpper xFull
    (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) t

lemma bjPsBandLower_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ t : ℝ) :
    bjPsBandLower f xFull K kCard δ t =
      if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 0
      else bjBandLower xFull
        (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) t := by
  rfl

lemma bjPsBandUpper_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ t : ℝ) :
    bjPsBandUpper f xFull K kCard δ t =
      if calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0 then 1
      else bjBandUpper xFull
        (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) t := by
  rfl

lemma bjPsBandLower_of_eq_zero {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hz : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0) (t : ℝ) :
    bjPsBandLower f xFull K kCard δ t = 0 := by simp [bjPsBandLower_def, hz]

lemma bjPsBandUpper_of_eq_zero {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hz : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0) (t : ℝ) :
    bjPsBandUpper f xFull K kCard δ t = 1 := by simp [bjPsBandUpper_def, hz]

lemma bjPsBandLower_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hp : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) (t : ℝ) :
    bjPsBandLower f xFull K kCard δ t = bjBandLower xFull
      (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) t := by
  simp [bjPsBandLower_def, hp.ne']

lemma bjPsBandUpper_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : ℝ → ℝ≥0∞} (xFull : κ → ℝ) {K kCard : ℕ} {δ : ℝ}
    (hp : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) (t : ℝ) :
    bjPsBandUpper f xFull K kCard δ t = bjBandUpper xFull
      (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) t := by
  simp [bjPsBandUpper_def, hp.ne']

/-- Exact miscoverage equivalence for the post-selection BJ confidence bands. -/
theorem exists_not_mem_bjPsBand_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (Q : Measure ℝ) (K kCard : ℕ) (δ : ℝ) :
    (∃ t : ℝ, ¬ (bjPsBandLower f xFull K kCard δ t ≤ cdf Q t ∧
        cdf Q t ≤ bjPsBandUpper f xFull K kCard δ t)) ↔
      0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) ∧
        ENNReal.ofReal
          (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) <
          bjStat xFull Q := by
  rcases (calibratorInv_nonneg f
      (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))).eq_or_lt with hzero | hpos
  · simp only [bjPsBandLower_of_eq_zero xFull hzero.symm, bjPsBandUpper_of_eq_zero xFull hzero.symm,
      cdf_nonneg Q, cdf_le_one Q, and_self, not_true_eq_false, exists_false, ← hzero,
      lt_self_iff_false, false_and]
  · simp only [hpos, true_and]
    simp_rw [bjPsBandLower_of_pos xFull hpos, bjPsBandUpper_of_pos xFull hpos]
    exact exists_not_mem_bjBand_iff_bjStat_gt xFull Q _

/-- Specialization of `IsECalibrator.isEVariable_comp` to `bjPValue` under atomless i.i.d.
sampling. -/
theorem IsECalibrator.isEVariable_bjPValue {Ω κ : Type*}
    [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    [NullSingletonClass Q] {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) :
    IsEVariable (fun ω ↦ (f (bjPValue (fun i ↦ X i ω) Q)).toReal) μ :=
  hf.isEVariable_comp ((measurable_bjPValue Q).comp (measurable_pi_iff.mpr hX))
    (bjPValue_pos_ae hX hmap hindep)
    (fun _ hα ↦ bjPValue_superuniform hX hmap hindep hα.1.le)

/-- **Berk--Jones PS-DME FCR guarantee** (`\label{app:generalization}`,
`\label{theorem:validity_full}`): for any atomless marginal laws `(P k)_{k : ι}`, arbitrary
cross-model dependence, arbitrary measurable pre-selection rule `Ksel`, any e-calibrator `f`,
and any `δ ∈ (0, 1)`, the BJ PS-DME bands achieve `FCR ≤ δ`. -/
theorem bj_psdme_fcr_le {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)] [∀ k, NullSingletonClass (P k)]
    (X : ∀ k : ι, κ k → Ω → ℝ) (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, μ.map (X k i) = P k) (hindep : ∀ k, iIndepFun (X k) μ)
    (Ksel : Ω → Finset ι) (hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A})
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {δ : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ < 1) :
    fcr μ Ksel (miscoverageEvent P
      (fun k ω x ↦ bjPsBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)
      (fun k ω x ↦ bjPsBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)) ≤ δ := by
  classical
  let L : ι → Ω → ℝ → ℝ := fun k ω x ↦
    bjPsBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x
  let U : ι → Ω → ℝ → ℝ := fun k ω x ↦
    bjPsBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x
  let O : ι → Set Ω := miscoverageEvent P L U
  let E₀ : ι → Ω → ℝ := fun k ω ↦ (f (bjPValue (fun i ↦ X k i ω) (P k))).toReal
  let E : ι → Ω → ℝ := fun k ω ↦
    if bjPValue (fun i ↦ X k i ω) (P k) = 0 then (Fintype.card ι : ℝ) / δ else E₀ k ω
  have hE : ∀ k : ι, IsEVariable (E k) μ := fun k ↦ by
    refine (hf.isEVariable_bjPValue (hX k) (hmap k) (hindep k)).congr ?_
    filter_upwards [bjPValue_pos_ae (hX k) (hmap k) (hindep k)] with ω hpos
    dsimp only [E, E₀]; rw [ite_eq_right hpos.1.ne']
  have hO : ∀ k : ι, MeasurableSet (O k) := fun k ↦ by
    have hstat_m : Measurable (fun ω ↦ bjStat (fun i ↦ X k i ω) (P k)) :=
      (measurable_bjStat (P k)).comp (measurable_pi_iff.mpr (hX k))
    have hO_eq : O k = ⋃ A : Finset ι, ({ω | Ksel ω = A} ∩
        ({ω | 0 < calibratorInv f (ENNReal.ofReal ((Fintype.card ι : ℝ) / (δ * (#A : ℝ))))} ∩
          {ω | ENNReal.ofReal (bjQuantile (κ k)
              (calibratorInv f (ENNReal.ofReal ((Fintype.card ι : ℝ) / (δ * (#A : ℝ)))))) <
            bjStat (fun i ↦ X k i ω) (P k)})) := by
      ext ω
      simp only [O, mem_miscoverageEvent_iff, L, U, exists_not_mem_bjPsBand_iff,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨Ksel ω, rfl, h⟩, fun ⟨A, hA, h⟩ ↦ hA ▸ h⟩
    rw [hO_eq]
    exact MeasurableSet.iUnion fun A ↦ (hK A).inter
      ((MeasurableSet.const _).inter (measurableSet_lt measurable_const hstat_m))
  have hbound : ∀ ω : Ω, ∀ k ∈ Ksel ω, ω ∈ O k →
      (Fintype.card ι : ℝ) / (δ * (#(Ksel ω) : ℝ)) ≤ E k ω := by
    intro ω k hk hω; rw [mem_miscoverageEvent_iff] at hω
    obtain ⟨hα_pos, hgt⟩ := (exists_not_mem_bjPsBand_iff f (fun i ↦ X k i ω) (P k)
      (Fintype.card ι) (#(Ksel ω)) δ).mp hω
    have hp_le := bjPValue_le_of_ofReal_bjQuantile_lt (fun i ↦ X k i ω) (P k) hα_pos hgt
    dsimp only [E]
    by_cases hp0 : bjPValue (fun i ↦ X k i ω) (P k) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]
      have hkCard : (1 : ℝ) ≤ (#(Ksel ω) : ℝ) :=
        by exact_mod_cast (Finset.card_pos.mpr ⟨k, hk⟩)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ₀ (by nlinarith)
    · rw [ite_eq_right hp0]
      have hp_pos : 0 < bjPValue (fun i ↦ X k i ω) (P k) :=
        lt_of_le_of_ne (bjPValue_nonneg _ _) (Ne.symm hp0)
      have he_enn : ENNReal.ofReal ((Fintype.card ι : ℝ) / (δ * (#(Ksel ω) : ℝ))) ≤
          f (bjPValue (fun i ↦ X k i ω) (P k)) :=
        (hf.le_apply_iff_le_calibratorInv hα_pos (bjPValue_mem_Icc _ _)).mpr hp_le
      have hlt_top := hf.apply_lt_top hp_pos (bjPValue_le_one _ _)
      have hnn : 0 ≤ (Fintype.card ι : ℝ) / (δ * (#(Ksel ω) : ℝ)) := by positivity
      rw [← ENNReal.toReal_ofReal hnn]; exact ENNReal.toReal_mono hlt_top.ne he_enn
  exact ps_dme_fcr_le_of_valid_pval μ Ksel hK O hO E hE hδ₀ hbound

/-- Continuous-CDF specialization of `bj_psdme_fcr_le` (Appendix F, `main_camera_ready.tex`:
"assuming that `F` is continuous"): when every marginal distribution `P k` has a continuous CDF
`Continuous (cdf (P k))`, each `P k` is atomless (`NullSingletonClass (P k)`) and the BJ
PS-DME confidence bands achieve `FCR ≤ δ`. -/
theorem bj_psdme_fcr_le_of_continuous_cdf {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)]
    (hcont : ∀ k, Continuous (cdf (P k)))
    (X : ∀ k : ι, κ k → Ω → ℝ) (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, μ.map (X k i) = P k) (hindep : ∀ k, iIndepFun (X k) μ)
    (Ksel : Ω → Finset ι) (hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A})
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    fcr μ Ksel (miscoverageEvent P
      (fun k ω x ↦ bjPsBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)
      (fun k ω x ↦ bjPsBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)) ≤ δ := by
  have hnull : ∀ k, NullSingletonClass (P k) := fun k ↦
    ⟨fun x ↦ by
      rw [← measure_cdf (P k), (cdf (P k)).measure_singleton x,
        (hcont k).continuousAt.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]⟩
  exact bj_psdme_fcr_le μ P X hX hmap hindep Ksel hK hf hδ₀ hδ₁

/-- Full-dataset selection rule specialization of `bj_psdme_fcr_le`
(`app:generalization`, `theorem:validity_full`): for any measurable selection map
`S : (∀ k : ι, κ k → ℝ) → Finset ι` applied directly to the full dataset
`ω ↦ fun k i ↦ X k i ω`, the resulting selection rule `Ksel := fun ω ↦ S (fun k i ↦ X k i ω)`
achieves `FCR ≤ δ`. -/
theorem bj_psdme_fcr_le_of_selection_rule {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ι → Measure ℝ) [∀ k, IsProbabilityMeasure (P k)] [∀ k, NullSingletonClass (P k)]
    (X : ∀ k : ι, κ k → Ω → ℝ) (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, μ.map (X k i) = P k) (hindep : ∀ k, iIndepFun (X k) μ)
    (S : (∀ k : ι, κ k → ℝ) → Finset ι) (hS : Measurable S)
    {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let Ksel : Ω → Finset ι := fun ω ↦ S (fun k i ↦ X k i ω)
    fcr μ Ksel (miscoverageEvent P
      (fun k ω x ↦ bjPsBandLower f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)
      (fun k ω x ↦ bjPsBandUpper f (fun i ↦ X k i ω) (Fintype.card ι) (#(Ksel ω)) δ x)) ≤ δ := by
  intro Ksel
  have hK : ∀ A : Finset ι, MeasurableSet {ω | Ksel ω = A} := fun A ↦
    (hS.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr (hX k)))
      (measurableSet_singleton A)
  exact bj_psdme_fcr_le μ P X hX hmap hindep Ksel hK hf hδ₀ hδ₁

lemma monotone_bjPsBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ : ℝ) :
    Monotone (bjPsBandLower f xFull K kCard δ) := by
  by_cases hz : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0
  · have hfun : bjPsBandLower f xFull K kCard δ = fun _ ↦ 0 :=
      funext (bjPsBandLower_of_eq_zero xFull hz)
    rw [hfun]
    exact monotone_const
  · have hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) :=
      lt_of_le_of_ne (calibratorInv_nonneg _ _) (Ne.symm hz)
    have hfun : bjPsBandLower f xFull K kCard δ = bjBandLower xFull
        (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) :=
      funext (bjPsBandLower_of_pos xFull hpos)
    rw [hfun]
    exact monotone_bjBandLower xFull _

lemma continuousWithinAt_bjPsBandLower_Ici {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (K kCard : ℕ) (δ t : ℝ) :
    ContinuousWithinAt (bjPsBandLower f xFull K kCard δ) (Set.Ici t) t := by
  by_cases hz : calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) = 0
  · have hfun : bjPsBandLower f xFull K kCard δ = fun _ ↦ 0 :=
      funext (bjPsBandLower_of_eq_zero xFull hz)
    rw [hfun]
    exact continuousWithinAt_const
  · have hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) :=
      lt_of_le_of_ne (calibratorInv_nonneg _ _) (Ne.symm hz)
    have hfun : bjPsBandLower f xFull K kCard δ = bjBandLower xFull
        (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))) :=
      funext (bjPsBandLower_of_pos xFull hpos)
    rw [hfun]
    exact continuousWithinAt_bjBandLower_Ici xFull _ t

private lemma nonempty_setOf_le_bjBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) {c γ : ℝ} (hc : 0 ≤ c) (hcγ : c ≤ -Real.log (1 - γ)) (hγ : γ < 1) :
    {t : ℝ | 1 - γ ≤ bjBandLower x c t}.Nonempty := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hemp : empiricalCdfOfFintype x M = 1 :=
    empiricalCdf_eq_one_of_forall_le fun i ↦ Finset.le_sup' x (Finset.mem_univ i)
  have hp1 : (⟨empiricalCdfOfFintype x M, empiricalCdfOfFintype_nonneg x M,
      empiricalCdfOfFintype_le_one x M⟩ : unitInterval) = 1 := Subtype.ext hemp
  have hval : bjBandLower x c M = Real.exp (-c) := by
    rw [bjBandLower_def, hp1, InformationTheory.binaryKLLowerInv_one_left ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc]
  have hle : 1 - γ ≤ Real.exp (-c) :=
    (Real.log_le_iff_le_exp (sub_pos.mpr hγ)).mp (by linarith)
  exact ⟨M, hle.trans_eq hval.symm⟩

/-- Post-selection guaranteed KPI validity for the Berk--Jones PS-DME lower bound
`bjPsBandLower` (Section 5.1.2 Eq. `eq:best_guaranteed_k` & Appendix F Fig. 7(b)): whenever
`0 < calibratorInv f (ENNReal.ofReal (K / (δ * kCard)))`, `bjStat xFull Q ≤ ENNReal.ofReal c`,
`c ≤ -Real.log (1 - γ)` (where
`c = bjQuantile κ (calibratorInv f (ENNReal.ofReal (K / (δ * kCard))))`), and `γ < 1`, the
guaranteed KPI `Xstar := guaranteedKpi (bjPsBandLower f xFull K kCard δ) γ` satisfies
`1 - γ ≤ bjPsBandLower f xFull K kCard δ Xstar`, `Q.quantile (1 - γ) ≤ Xstar`,
`1 - γ ≤ cdf Q Xstar`, and outage probability `Q.real (Ioi Xstar) ≤ γ`. -/
theorem bjPsBandLower_guaranteedKpi_valid {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ℝ → ℝ≥0∞) (xFull : κ → ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (K kCard : ℕ) {δ γ : ℝ}
    (hpos : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))
    (hstat : bjStat xFull Q ≤ ENNReal.ofReal
      (bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))))
    (hcγ : bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) ≤
      -Real.log (1 - γ))
    (hγ : γ < 1) :
    let Xstar := guaranteedKpi (bjPsBandLower f xFull K kCard δ) γ
    1 - γ ≤ bjPsBandLower f xFull K kCard δ Xstar ∧
      Q.quantile (1 - γ) ≤ Xstar ∧
      1 - γ ≤ cdf Q Xstar ∧
      Q.real (Ioi Xstar) ≤ γ := by
  let c : ℝ := bjQuantile κ (calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))))
  have hcov : ∀ x, bjPsBandLower f xFull K kCard δ x ≤ cdf Q x := fun x ↦ by
    rw [bjPsBandLower_of_pos xFull hpos x]
    exact ((forall_mem_bjBand_iff_bjStat_le xFull Q c).mpr hstat x).1
  have hγ' : 0 < 1 - γ := sub_pos.mpr hγ
  have hne : {x : ℝ | 1 - γ ≤ bjPsBandLower f xFull K kCard δ x}.Nonempty := by
    have hfun : bjPsBandLower f xFull K kCard δ = bjBandLower xFull c :=
      funext (bjPsBandLower_of_pos xFull hpos)
    rw [hfun]
    exact nonempty_setOf_le_bjBandLower xFull (bjQuantile_nonneg κ _) hcγ hγ
  have hbdd : BddBelow {x : ℝ | 1 - γ ≤ bjPsBandLower f xFull K kCard δ x} :=
    bddBelow_setOf_le_of_le_cdf hcov hγ'
  exact ⟨le_apply_guaranteedKpi (continuousWithinAt_bjPsBandLower_Ici f xFull K kCard δ _) hne hbdd,
    quantile_le_guaranteedKpi hcov hγ' hne,
    cdf_guaranteedKpi_ge hcov hne,
    measureReal_Ioi_guaranteedKpi_le hcov hne⟩

/-- Non-vacuity witness for `bj_psdme_fcr_le`: on a shared probability space `Fin 2 → ℝ`
with `Q₀ = uniformMeasure 0 1` and `Q₁ = Q₀.map (2 - ·)`, two negatively correlated atomless
models `X 0 i ω = ω i` and `X 1 i ω = 2 - ω i` (`¬ IndepFun (X 0 0) (X 1 0) μ`) and a
data-dependent pre-selection rule `Ksel` selecting `{0}` or `{1}` with positive probability
jointly satisfy all hypotheses of `bj_psdme_fcr_le`, yielding `fcr ≤ 1 / 2`. -/
theorem exists_nontrivial_bj_psdme_fcr :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Fin 2 → Measure ℝ) (_ : ∀ k, IsProbabilityMeasure (P k))
      (_ : ∀ k, NullSingletonClass (P k))
      (X : Fin 2 → Fin 2 → Ω → ℝ) (Ksel : Ω → Finset (Fin 2)) (f : ℝ → ℝ≥0∞),
      (∀ k i, Measurable (X k i)) ∧
      (∀ k i, μ.map (X k i) = P k) ∧
      (∀ k, iIndepFun (X k) μ) ∧
      (¬ IndepFun (X 0 0) (X 1 0) μ) ∧
      (∀ A : Finset (Fin 2), MeasurableSet {ω | Ksel ω = A}) ∧
      0 < μ.real {ω | Ksel ω = {0}} ∧
      0 < μ.real {ω | Ksel ω = {1}} ∧
      IsECalibrator f ∧
      fcr μ Ksel (miscoverageEvent P
        (fun k ω x ↦ bjPsBandLower f (fun i ↦ X k i ω) 2 (#(Ksel ω)) (1 / 2) x)
        (fun k ω x ↦ bjPsBandUpper f (fun i ↦ X k i ω) 2 (#(Ksel ω)) (1 / 2) x)) ≤ 1 / 2 := by
  let Q₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let Q₁ : Measure ℝ := Q₀.map (fun t : ℝ ↦ 2 - t)
  let P : Fin 2 → Measure ℝ := ![Q₀, Q₁]
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ Q₀)
  let X : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun k i ω ↦ if k = 0 then ω i else 2 - ω i
  let Ksel : (Fin 2 → ℝ) → Finset (Fin 2) := fun ω ↦ if ω 0 + ω 1 ≤ 1 then {0} else {1}
  let f : ℝ → ℝ≥0∞ := powerCalibrator (1 / 2 : ℝ)
  have hsub_m : Measurable (fun t : ℝ ↦ 2 - t) := measurable_const.sub measurable_id
  have hQ₀_null : NullSingletonClass Q₀ := nullSingletonClass_uniformMeasure 0 1
  have hQ₁_prob : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff hsub_m.aemeasurable).mpr inferInstance
  have hQ₁_null : NullSingletonClass Q₁ := ⟨fun x ↦ by
    rw [show Q₁ {x} = Q₀ ((fun t : ℝ ↦ 2 - t) ⁻¹' {x}) from
        Measure.map_apply hsub_m (MeasurableSet.singleton x),
      show (fun t : ℝ ↦ 2 - t) ⁻¹' {x} = {2 - x} by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor <;> intro h <;> linarith]
    exact hQ₀_null.measure_singleton (2 - x)⟩
  have hP_prob : ∀ k : Fin 2, IsProbabilityMeasure (P k) := fun k ↦ by
    fin_cases k <;> [exact (inferInstance : IsProbabilityMeasure Q₀); exact hQ₁_prob]
  have hP_null : ∀ k : Fin 2, NullSingletonClass (P k) := fun k ↦ by
    fin_cases k <;> [exact hQ₀_null; exact hQ₁_null]
  have hX_m : ∀ k i, Measurable (X k i) := fun k i ↦ by
    fin_cases k
    · simpa [X] using measurable_pi_apply i
    · change Measurable (fun ω : Fin 2 → ℝ ↦ 2 - ω i)
      exact measurable_const.sub (measurable_pi_apply i)
  have hmap : ∀ k i, μ.map (X k i) = P k := fun k i ↦ by
    have heval : μ.map (Function.eval i) = Q₀ :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ Q₀) i).map_eq
    fin_cases k
    · exact heval
    · change μ.map ((fun t : ℝ ↦ 2 - t) ∘ Function.eval i) = Q₁
      rw [← Measure.map_map hsub_m (measurable_pi_apply i), heval]
  have hindep : ∀ k : Fin 2, iIndepFun (X k) μ := fun k ↦ by
    fin_cases k
    · simpa [X] using iIndepFun_pi (μ := fun _ : Fin 2 ↦ Q₀)
        (X := fun _ : Fin 2 ↦ id) (fun _ ↦ aemeasurable_id)
    · simpa [X] using iIndepFun_pi (μ := fun _ : Fin 2 ↦ Q₀)
        (X := fun _ : Fin 2 ↦ fun t : ℝ ↦ 2 - t) (fun _ ↦ hsub_m.aemeasurable)
  have heval0 : μ.map (Function.eval 0) = Q₀ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ Q₀) 0).map_eq
  have hdep : ¬ IndepFun (X 0 0) (X 1 0) μ := by
    intro hind
    let A : Set ℝ := Set.Iic (1 / 2 : ℝ); let B : Set ℝ := Set.Iic (3 / 2 : ℝ)
    have hmeas_eq := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul
      A B measurableSet_Iic measurableSet_Iic)
    rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def] at hmeas_eq
    have hs0 : (X 0 0) ⁻¹' A = (Function.eval 0) ⁻¹' Set.Iic (1 / 2 : ℝ) := by ext ω; simp [X, A]
    have hs1 : (X 1 0) ⁻¹' B = (Function.eval 0) ⁻¹' Set.Ici (1 / 2 : ℝ) := by
      ext ω; have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, X, B, h10, ↓reduceIte]
      constructor <;> intro h <;> linarith
    have hinter : (X 0 0) ⁻¹' A ∩ (X 1 0) ⁻¹' B =
        (fun ω : Fin 2 → ℝ ↦ ω 0) ⁻¹' {(1 / 2 : ℝ)} := by
      rw [hs0, hs1, ← Set.preimage_inter]; congr 1; ext t; simp [le_antisymm_iff]
    have hprob_inter : μ.real ((X 0 0) ⁻¹' A ∩ (X 1 0) ⁻¹' B) = 0 := by
      rw [hinter, ← MeasureTheory.map_measureReal_apply (measurable_pi_apply 0)
        (MeasurableSet.singleton _)]
      change (μ.map (Function.eval 0)).real {(1 / 2 : ℝ)} = 0
      rw [heval0]; simp [Measure.real, hQ₀_null.measure_singleton]
    have hprob0 : μ.real ((X 0 0) ⁻¹' A) = 1 / 2 := by
      rw [hs0, ← MeasureTheory.map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iic,
        heval0, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]; norm_num
    have hprob1 : μ.real ((X 1 0) ⁻¹' B) = 1 / 2 := by
      rw [hs1, ← MeasureTheory.map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ici,
        heval0, Measure.real, TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by norm_num)]
      norm_num
    rw [hprob_inter, hprob0, hprob1] at hmeas_eq; norm_num at hmeas_eq
  have hK_m : ∀ A : Finset (Fin 2), MeasurableSet {ω | Ksel ω = A} := fun A ↦ by
    have hle_m : MeasurableSet {ω : Fin 2 → ℝ | ω 0 + ω 1 ≤ 1} :=
      measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const
    by_cases hA0 : A = {0}
    · subst hA0; convert hle_m using 1; ext ω; by_cases h : ω 0 + ω 1 ≤ 1 <;> simp [Ksel, h]
    · by_cases hA1 : A = {1}
      · subst hA1; convert hle_m.compl using 1
        ext ω; by_cases h : ω 0 + ω 1 ≤ 1 <;> simp_all [Ksel]
      · convert MeasurableSet.empty using 1
        ext ω; by_cases h : ω 0 + ω 1 ≤ 1 <;> simp [Ksel, h, Ne.symm hA0, Ne.symm hA1]
  have hQ0_Ioc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Q₀.real (Set.Ioc a b) = b - a := by
    intro a b ha hab hb
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
      inv_one, one_mul, Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb),
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hpos0 : 0 < μ.real {ω | Ksel ω = {0}} := by
    have hsub : Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) (1 / 2)) ⊆ {ω | Ksel ω = {0}} :=
      fun ω hω ↦ by
        have h0 := (hω 0 (Set.mem_univ 0)).2
        have h1 := (hω 1 (Set.mem_univ 1)).2
        have : ω 0 + ω 1 ≤ 1 := by linarith
        simp [Ksel, this]
    have hpi : μ.real (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) (1 / 2)) = 1 / 4 := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      simp_rw [← Measure.real_def, hQ0_Ioc 0 (1 / 2) le_rfl (by norm_num) (by norm_num)]
      norm_num
    linarith [hpi ▸ measureReal_mono hsub]
  have hpos1 : 0 < μ.real {ω | Ksel ω = {1}} := by
    have hsub : Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (1 / 2 : ℝ) 1) ⊆ {ω | Ksel ω = {1}} :=
      fun ω hω ↦ by
        have h0 := (hω 0 (Set.mem_univ 0)).1
        have h1 := (hω 1 (Set.mem_univ 1)).1
        have hgt : 1 < ω 0 + ω 1 := by linarith
        dsimp only [Set.mem_ofPred_eq, Ksel]; simp [not_le.mpr hgt]
    have hpi : μ.real (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (1 / 2 : ℝ) 1) = 1 / 4 := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      simp_rw [← Measure.real_def, hQ0_Ioc (1 / 2) 1 (by norm_num) (by norm_num) le_rfl]
      norm_num
    linarith [hpi ▸ measureReal_mono hsub]
  have hf_cal : IsECalibrator f := isECalibrator_powerCalibrator_half
  have hfcr := bj_psdme_fcr_le μ P X hX_m hmap hindep Ksel hK_m hf_cal
    (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at hfcr
  exact ⟨Fin 2 → ℝ, inferInstance, μ, inferInstance, P, hP_prob, hP_null, X, Ksel, f,
    hX_m, hmap, hindep, hdep, hK_m, hpos0, hpos1, hf_cal, hfcr⟩

end BerkJonesPsDme

end Papers.arxiv_2603_23055
