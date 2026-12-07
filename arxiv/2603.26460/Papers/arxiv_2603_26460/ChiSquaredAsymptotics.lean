module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2603_26460.MLEAndConsistency
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Stochastic Boundedness, Cross-Product CLTs, and Chi-Squared Likelihood-Ratio Limits

Formalizes boundedness in probability (`O_p(1)`), central limit theorems for observational and
mixed sufficient cross-products under the independence model `S3`, and $\chi_1^2$ distributional
convergence of maximized log-likelihood ratios for `arXiv:2603.26460`.

## Main declarations

- **Boundedness in probability (`O_p(1)`)**: `BoundedInProbability`, `boundedInProbability_def`,
  `boundedInProbability_iff`, `boundedInProbability_iff_forall`,
  `TendstoInDistribution.boundedInProbability`, `TendstoInDistribution.of_eventually_eq_ae`,
  `boundedInProbability_const`, `BoundedInProbability.neg`, `BoundedInProbability.abs_iff`,
  `BoundedInProbability.add`, `BoundedInProbability.sub`, `BoundedInProbability.const_mul`,
  `BoundedInProbability.mul_const`, `BoundedInProbability.mul`,
  `BoundedInProbability.comp_tendsto`, `BoundedInProbability.of_eventually_ae_abs_le`,
  `BoundedInProbability.congr_eventually_ae`, `BoundedInProbability.of_abs_le_ae`,
  `BoundedInProbability.congr_ae`, `BoundedInProbability.div_one_add_of_nonneg`,
  `boundedInProbability_of_ae_tendsto`, `boundedInProbability_of_ae_tendsto_const`.
- **Observational CLT and $\chi_1^2$ likelihood-ratio limits**:
  `tendstoInDistribution_obsCross_S3`, `tendstoInDistribution_sqrt_mul_obsCorr_S3`,
  `tendstoInDistribution_obsCorrSq_S3`, `tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_S3`,
  `tendstoInDistribution_two_mul_obsLogLik_S1_sub_S3_S3`,
  `tendstoInDistribution_two_mul_obsLogLik_S2_sub_S3_S3`,
  `boundedInProbability_exp_obsLogLik_S1_sub_S3_S3`,
  `boundedInProbability_exp_obsLogLik_S2_sub_S3_S3`, and subsequence transfer onto `mixProductLaw`
  (`tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_subseq_S3`,
  `tendstoInDistribution_two_mul_mixLogLik_S2_sub_S3_S3`,
  `boundedInProbability_exp_mixLogLik_S2_sub_S3_S3`).
- **Mixed-data CLT and $\chi_1^2$ likelihood-ratio limits**:
  `tendstoInDistribution_intSum_S3`, `tendstoInDistribution_mixCross_S3`,
  `tendstoInDistribution_mixCorrSq_S3`, `tendstoInDistribution_neg_mul_log_one_sub_mixCorrSq_S3`,
  `tendstoInDistribution_two_mul_mixLogLik_S1_sub_S3_S3`,
  `boundedInProbability_exp_mixLogLik_S1_sub_S3_S3`.

## Source correspondence

Corresponds to `arXiv:2603.26460`:
- Section 3.2 (Theorem 3.2, Remark 4) and Appendix C (Eqs. (37)–(39),
  `uai2026-template.tex:810–854`): observational cross-product CLT, sample correlation $\chi_1^2$
  limit, logarithmic Taylor remainder squeeze, and $O_p(1)$ likelihood ratio bounds.
- Section 4 (Theorem 4.2) and Appendix F (Eqs. (58)–(59), `uai2026-template.tex:1091–1115`):
  mixed observational-interventional cross-product CLT and $\chi_1^2$ maximized log-likelihood
  ratio limits.

## Formalization Notes

- In Appendix C (`uai2026-template.tex:833`), $\sqrt{n}\,r_n \xrightarrow{p} N(0, 1)$ prints
  $\xrightarrow{p}$ where convergence in distribution $\xrightarrow{d}$ is intended
  (`tendstoInDistribution_sqrt_mul_obsCorr_S3`).
- In Appendix F (Eq. (59), `uai2026-template.tex:1106`), twice the maximized log-likelihood
  difference $2(\ell_{n,m}(\hat{\theta}^3 \mid S^3) - \ell_{n,m}(\hat{\theta}^2 \mid S^2))$ is
  printed as $\frac{n_N}{2}\log(1 - (S_{12}^X)^2 / (S_1^X S_2^X)) \xrightarrow{d}
  -\frac{1}{2}\chi_1^2$, omitting the factor of $2$ on the right-hand side; the exact identity
  gives $2(\ell_{n,m}(\hat{\theta}^2 \mid S^2) - \ell_{n,m}(\hat{\theta}^3 \mid S^3)) =
  -n_N \log(1 - (S_{12}^X)^2 / (S_1^X S_2^X)) \xrightarrow{d} \chi_1^2$
  (`tendstoInDistribution_two_mul_mixLogLik_S2_sub_S3_S3`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_26460

/-- `chiSquaredMeasure 1` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureChiSquaredOne :
    IsProbabilityMeasure (chiSquaredMeasure 1) :=
  isProbabilityMeasure_chiSquaredMeasure zero_le_one

/-! ### 1. Boundedness in Probability (`O_p(1)`) and Distributional Perturbation Helpers -/

/-- Stochastic boundedness (`O_p(1)`): a sequence of real random variables `X` is bounded in
probability under `P` if for every `ε > 0` there exists `M > 0` such that eventually
`P.real {ω | M < |X n ω|} ≤ ε`. -/
def BoundedInProbability {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop, P.real {ω | M < |X n ω|} ≤ ε

/-- Definitional unfolding of `BoundedInProbability`. -/
theorem boundedInProbability_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    BoundedInProbability X P =
      (∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop, P.real {ω | M < |X n ω|} ≤ ε) := by rfl

/-- Characterization of `BoundedInProbability` in terms of uniform tail-probability bounds. -/
@[simp]
theorem boundedInProbability_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    BoundedInProbability X P ↔
      ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop, P.real {ω | M < |X n ω|} ≤ ε := Iff.rfl

private lemma tendsto_measureReal_biUnion_ge_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {B : ℕ → Set Ω}
    (hB : ∀ n, NullMeasurableSet (B n) P) (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ B n) :
    Tendsto (fun N : ℕ ↦ P.real (⋃ n ≥ N, B n)) atTop (𝓝 0) := by
  let C : ℕ → Set Ω := fun N ↦ ⋃ n ≥ N, B n
  have hC_meas (N : ℕ) : NullMeasurableSet (C N) P :=
    NullMeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hB n
  have hC_anti : Antitone C := fun N₁ N₂ hle ω hω ↦ by
    rcases Set.mem_iUnion₂.mp hω with ⟨n, hn, hBn⟩
    exact Set.mem_iUnion₂.mpr ⟨n, hle.trans hn, hBn⟩
  have hC_inter : P (⋂ N : ℕ, C N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    intro h_ev
    rcases eventually_atTop.mp h_ev with ⟨N, hN⟩
    rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N) with ⟨n, hn, hBn⟩
    exact hN n hn hBn
  have hlim : Tendsto (P ∘ C) atTop (𝓝 0) := by
    rw [← hC_inter]
    exact tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P _⟩
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- For almost-everywhere measurable random variables on a probability space, eventual tail
tightness (`BoundedInProbability`) is equivalent to uniform tail tightness over all `n : ℕ`. -/
theorem boundedInProbability_iff_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) :
    BoundedInProbability X P ↔ ∀ ε > 0, ∃ M > 0, ∀ n, P.real {ω | M < |X n ω|} ≤ ε where
  mp h ε hε := by
    obtain ⟨M₀, hM₀, hev⟩ := h ε hε
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    have hfin (k : ℕ) : ∀ᶠ m : ℕ in atTop, P.real {ω | (m : ℝ) < |X k ω|} ≤ ε := by
      let A : ℕ → Set Ω := fun m ↦ {ω | (m : ℝ) < |X k ω|}
      have hA_meas (m : ℕ) : NullMeasurableSet (A m) P :=
        nullMeasurableSet_lt aemeasurable_const
          (continuous_abs.measurable.comp_aemeasurable (hX k))
      have hA_anti : Antitone A := fun m₁ m₂ hle ω (hω : (m₂ : ℝ) < |X k ω|) ↦
        lt_of_le_of_lt (Nat.cast_le.mpr hle) hω
      have hA_empty : (⋂ m : ℕ, A m) = ∅ := by
        ext ω; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_lt]
        obtain ⟨m, hm⟩ := exists_nat_gt |X k ω|
        exact ⟨m, hm.le⟩
      have hlim : Tendsto (fun m : ℕ ↦ P.real (A m)) atTop (𝓝 0) := by
        have hP : Tendsto (P ∘ A) atTop (𝓝 0) := by
          rw [← measure_empty (μ := P), ← hA_empty]
          exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
        simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
      exact (hlim.eventually (gt_mem_nhds hε)).mono fun _ hm ↦ hm.le
    have hfin_all : ∀ R : ℕ,
        ∀ᶠ m : ℕ in atTop, ∀ k < R, P.real {ω | (m : ℝ) < |X k ω|} ≤ ε :=
      Nat.rec (Eventually.of_forall fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _))
        fun R ih ↦ (ih.and (hfin R)).mono fun m ⟨h1, h2⟩ k hk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact h1 k hlt
          · exact h2
    obtain ⟨m, hm⟩ := (hfin_all N).exists
    refine ⟨max M₀ (m : ℝ), lt_of_lt_of_le hM₀ (le_max_left _ _), fun n ↦ ?_⟩
    rcases lt_or_ge n N with hlt | hge
    · exact (measureReal_mono (s₂ := {ω | (m : ℝ) < |X n ω|})
        fun ω hω ↦ lt_of_le_of_lt (le_max_right M₀ m) hω).trans (hm n hlt)
    · exact (measureReal_mono (s₂ := {ω | M₀ < |X n ω|})
        fun ω hω ↦ lt_of_le_of_lt (le_max_left M₀ m) hω).trans (hN n hge)
  mpr h ε hε := by
    obtain ⟨M, hM, hall⟩ := h ε hε
    exact ⟨M, hM, Eventually.of_forall hall⟩

/-- **Prokhorov tightness for convergent sequences**: any sequence of real random variables
converging in distribution along `atTop` on `(Ω, P)` is bounded in probability. -/
theorem TendstoInDistribution.boundedInProbability {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') :
    BoundedInProbability X P := by
  have hTight := TauCeti.isTightMeasureSet_range_of_tendsto h.tendsto
  intro ε hε
  obtain ⟨K, hK_comp, hK_le⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨C, hKC⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hsub : {x : ℝ | M < |x|} ⊆ Kᶜ := fun x hx hxK ↦ by
    have hle : |x| ≤ C := by simpa [Real.dist_eq] using hKC hxK
    exact not_lt_of_ge (hle.trans (le_max_left C 1)) hx
  have hmeas : MeasurableSet {x : ℝ | M < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  refine ⟨M, hM_pos, Eventually.of_forall fun n ↦ ?_⟩
  have hmap : P {ω | M < |X n ω|} ≤ ENNReal.ofReal ε := by
    have heq : (P.map (X n)) {x : ℝ | M < |x|} = P {ω | M < |X n ω|} :=
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hmeas
    rw [← heq]
    exact (measure_mono hsub).trans (hK_le (P.map (X n)) ⟨n, rfl⟩)
  simpa only [Measure.real, ENNReal.toReal_ofReal hε.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hmap

/-- **Eventual almost-sure congruence for convergence in distribution**: if `X → Z` in distribution
along `atTop` on `(Ω, P)`, each `Y n` is `P`-a.e. measurable, and almost surely `Y n ω = X n ω` for
all sufficiently large `n`, then `Y → Z` in distribution along `atTop`. -/
theorem TendstoInDistribution.of_eventually_eq_ae {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y n ω = X n ω) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  have hB : ∀ n, NullMeasurableSet {ω | Y n ω ≠ X n ω} P := fun n ↦ by
    rw [show {ω | Y n ω ≠ X n ω} = {ω | Y n ω < X n ω} ∪ {ω | X n ω < Y n ω} by
      ext ω; exact ne_iff_lt_or_gt]
    exact (nullMeasurableSet_lt (hY n) (hXZ.forall_aemeasurable n)).union
      (nullMeasurableSet_lt (hXZ.forall_aemeasurable n) (hY n))
  have hlim := tendsto_measureReal_biUnion_ge_of_ae hB
    (heq.mono fun ω hω ↦ hω.mono fun n hn hne ↦ hne hn)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hlim
  refine Set.mem_iUnion₂.mpr ⟨n, le_rfl, fun h_eq ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, h_eq, dist_self] at hω
  exact not_le_of_gt hε hω

/-- Any constant sequence is bounded in probability. -/
theorem boundedInProbability_const {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) (P : Measure Ω) :
    BoundedInProbability (fun _ _ ↦ c) P := fun _ hε ↦
  ⟨|c| + 1, by positivity, Eventually.of_forall fun _ ↦ by
    rw [Set.eq_empty_of_forall_notMem (s := {ω | |c| + 1 < |c|})
        fun _ (h : |c| + 1 < |c|) ↦ by linarith,
      measureReal_empty]
    exact hε.le⟩

/-- Negation preserves boundedness in probability. -/
theorem BoundedInProbability.neg {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : BoundedInProbability X P) : BoundedInProbability (fun n ω ↦ -X n ω) P := by
  intro ε hε; obtain ⟨M, hM, hev⟩ := hX ε hε
  exact ⟨M, hM, hev.mono fun n hn ↦ by simpa only [abs_neg] using hn⟩

/-- Taking pointwise absolute values preserves `BoundedInProbability`. -/
theorem BoundedInProbability.abs_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} :
    BoundedInProbability (fun n ω ↦ |X n ω|) P ↔ BoundedInProbability X P := by
  simp only [boundedInProbability_iff, abs_abs]

/-- Sum of two `O_p(1)` sequences is `O_p(1)`. -/
theorem BoundedInProbability.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : BoundedInProbability X P) (hY : BoundedInProbability Y P) :
    BoundedInProbability (fun n ω ↦ X n ω + Y n ω) P := by
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | M₁ + M₂ < |X n ω + Y n ω|} ⊆ {ω | M₁ < |X n ω|} ∪ {ω | M₂ < |Y n ω|} :=
    fun ω (hω : M₁ + M₂ < |X n ω + Y n ω|) ↦ by
      rw [Set.mem_union]; simp only [Set.mem_ofPred_eq]
      by_contra! hle
      linarith [abs_add_le (X n ω) (Y n ω), hle.1, hle.2]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Difference of two `O_p(1)` sequences is `O_p(1)`. -/
theorem BoundedInProbability.sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : BoundedInProbability X P) (hY : BoundedInProbability Y P) :
    BoundedInProbability (fun n ω ↦ X n ω - Y n ω) P := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Scalar left-multiplication preserves `BoundedInProbability`. -/
theorem BoundedInProbability.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : BoundedInProbability X P) (c : ℝ) :
    BoundedInProbability (fun n ω ↦ c * X n ω) P := by
  intro ε hε
  obtain ⟨M₀, hM₀, hev⟩ := hX ε hε
  refine ⟨(|c| + 1) * M₀, mul_pos (by positivity) hM₀, hev.mono fun n hn ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, abs_mul] at hω ⊢
  by_contra! hle
  nlinarith [abs_nonneg c]

/-- Scalar right-multiplication preserves `BoundedInProbability`. -/
theorem BoundedInProbability.mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : BoundedInProbability X P) (c : ℝ) :
    BoundedInProbability (fun n ω ↦ X n ω * c) P := by
  simpa only [mul_comm _ c] using hX.const_mul c

/-- Product of two `O_p(1)` sequences is `O_p(1)`. -/
theorem BoundedInProbability.mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : BoundedInProbability X P) (hY : BoundedInProbability Y P) :
    BoundedInProbability (fun n ω ↦ X n ω * Y n ω) P := by
  intro ε hε
  obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | M₁ * M₂ < |X n ω * Y n ω|} ⊆ {ω | M₁ < |X n ω|} ∪ {ω | M₂ < |Y n ω|} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, abs_mul] at hω ⊢
      by_contra! hle
      exact not_lt_of_ge (mul_le_mul hle.1 hle.2 (abs_nonneg _) hM₁.le) hω
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Precomposition along any diverging index map preserves `BoundedInProbability`. -/
theorem BoundedInProbability.comp_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : BoundedInProbability X P) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    BoundedInProbability (fun j ω ↦ X (k j) ω) P := fun ε hε ↦ by
  obtain ⟨M, hM, hev⟩ := hX ε hε
  exact ⟨M, hM, hk.eventually hev⟩

/-- Measurability-free comparison for `BoundedInProbability` when `|Y n| ≤ |X n|` holds `P`-almost
everywhere for all sufficiently large `n`. -/
theorem BoundedInProbability.of_eventually_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |Y n ω| ≤ |X n ω|)
    (hX : BoundedInProbability X P) : BoundedInProbability Y P := by
  intro ε hε
  obtain ⟨M, hM, hev⟩ := hX ε hε
  refine ⟨M, hM, (hev.and hle).mono fun n ⟨hn, hae⟩ ↦ ?_⟩
  let N : Set Ω := {ω | ¬ |Y n ω| ≤ |X n ω|}
  have hPN : P.real N = 0 := by simp [Measure.real, show P N = 0 from hae]
  have hsub : {ω | M < |Y n ω|} ⊆ {ω | M < |X n ω|} ∪ N := fun ω hω ↦
    (le_or_gt |Y n ω| |X n ω|).imp (fun h ↦ lt_of_lt_of_le hω h) not_le_of_gt
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Measurability-free congruence for `BoundedInProbability` under `∀ᶠ n in atTop, X n =ᵐ[P] Y n`.
-/
theorem BoundedInProbability.congr_eventually_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} (heq : ∀ᶠ n in atTop, X n =ᵐ[P] Y n) :
    BoundedInProbability X P ↔ BoundedInProbability Y P :=
  ⟨of_eventually_ae_abs_le (heq.mono fun _ h ↦ h.mono fun _ hxy ↦ by rw [hxy]),
    of_eventually_ae_abs_le (heq.mono fun _ h ↦ h.mono fun _ hxy ↦ by rw [hxy])⟩

/-- Almost-sure eventual domination for `BoundedInProbability`: if `|Y n ω| ≤ |X n ω|` eventually
for `P`-almost every `ω`, and `X` is `O_p(1)`, then `Y` is `O_p(1)`. -/
theorem BoundedInProbability.of_abs_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, AEMeasurable (X n) P) (hY_meas : ∀ n, AEMeasurable (Y n) P)
    (hle : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Y n ω| ≤ |X n ω|)
    (hX : BoundedInProbability X P) : BoundedInProbability Y P := by
  intro ε hε
  obtain ⟨M, hM, hevX⟩ := hX (ε / 2) (half_pos hε)
  have hB : ∀ n, NullMeasurableSet {ω | |X n ω| < |Y n ω|} P := fun n ↦
    nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable (hX_meas n))
      (continuous_abs.measurable.comp_aemeasurable (hY_meas n))
  have hlim := tendsto_measureReal_biUnion_ge_of_ae hB
    (hle.mono fun ω hω ↦ hω.mono fun n hn hlt ↦ not_lt_of_ge hn hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨M, hM, ?_⟩
  filter_upwards [hevX, eventually_ge_atTop N] with n hnX hnN
  have hsub : {ω | M < |Y n ω|} ⊆
      {ω | M < |X n ω|} ∪ (⋃ k ≥ N, {ω | |X k ω| < |Y k ω|}) := fun ω hω ↦ by
    rcases le_or_gt |Y n ω| |X n ω| with hle_ω | hgt_ω
    · exact Or.inl (lt_of_lt_of_le hω hle_ω)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n, hnN, hgt_ω⟩)
  have hN' : P.real (⋃ k ≥ N, {ω | |X k ω| < |Y k ω|}) < ε / 2 := hN N le_rfl
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- Almost-sure eventual congruence for `BoundedInProbability`: if `X n ω = Y n ω` eventually for
`P`-almost every `ω`, then `BoundedInProbability X P ↔ BoundedInProbability Y P`. -/
theorem BoundedInProbability.congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, AEMeasurable (X n) P) (hY_meas : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y n ω) :
    BoundedInProbability X P ↔ BoundedInProbability Y P :=
  ⟨of_abs_le_ae hX_meas hY_meas (heq.mono fun _ h ↦ h.mono fun _ hxy ↦ by rw [hxy]),
    of_abs_le_ae hY_meas hX_meas (heq.mono fun _ h ↦ h.mono fun _ hxy ↦ by rw [hxy])⟩

/-- Nonnegative posterior-odds comparison: if `0 ≤ C n ω` (`P`-a.e. for large `n`) and
`a n * C n ω` is `O_p(1)`, then `a n * (1 - (1 + C n ω)⁻¹) = a n * C n ω / (1 + C n ω)` is
`O_p(1)` (with no measurability requirement on `C`). -/
theorem BoundedInProbability.div_one_add_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a : ℕ → ℝ} {C : ℕ → Ω → ℝ}
    (hC_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 ≤ C n ω)
    (hX : BoundedInProbability (fun n ω ↦ a n * C n ω) P) :
    BoundedInProbability (fun n ω ↦ a n * (1 - (1 + C n ω)⁻¹)) P := by
  refine hX.of_eventually_ae_abs_le (hC_nn.mono fun n hn ↦ hn.mono fun ω hω ↦ ?_)
  have h1 : 1 ≤ 1 + C n ω := by linarith
  have hpos : 0 < 1 + C n ω := by linarith
  have hid : 1 - (1 + C n ω)⁻¹ = C n ω / (1 + C n ω) := by field_simp [hpos.ne']; ring
  rw [hid, ← mul_div_assoc, abs_div, abs_of_pos hpos]
  exact div_le_self (abs_nonneg _) h1

/-- Any sequence of `P`-a.e. measurable real random variables converging almost surely to a
`P`-a.e. measurable limit `Z` is bounded in probability. -/
theorem boundedInProbability_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))) :
    BoundedInProbability X P :=
  TendstoInDistribution.boundedInProbability (tendstoInDistribution_of_ae_tendsto hX hZ hae)

/-- Specialization of `boundedInProbability_of_ae_tendsto` to a deterministic limit `c : ℝ`. -/
theorem boundedInProbability_of_ae_tendsto_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : ∀ n, AEMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) :
    BoundedInProbability X P :=
  boundedInProbability_of_ae_tendsto hX aemeasurable_const hae

/-! ### 2. Measurability, Scale-Ratio, and Logarithmic Taylor Squeeze Helpers -/

private lemma tendsto_measureReal_abs_sub_ge_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {W : ℕ → Ω → ℝ} {c : ℝ}
    (hW : ∀ n, AEMeasurable (W n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W n ω) atTop (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ |W n ω - c|}) atTop (𝓝 0) := by
  have htm : TendstoInMeasure P W atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hW n).aestronglyMeasurable) hae
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendstoInMeasure_iff_dist.mp htm) ε hε)

private lemma tendstoInDistribution_sq_chiSquaredOne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) :
    TendstoInDistribution (fun n ω ↦ (U n ω) ^ 2) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (chiSquaredMeasure 1) := by
  have hsq := hU.continuous_comp (g := fun u : ℝ ↦ u ^ 2) (by fun_prop)
  refine ⟨fun n ↦ (hU.forall_aemeasurable n).pow_const 2, measurable_id.aemeasurable, ?_⟩
  have hlim_eq : (⟨(gaussianReal 0 1).map (fun u : ℝ ↦ u ^ 2), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(chiSquaredMeasure 1).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (gaussianReal_map_sq.trans Measure.map_id.symm)
  simpa only [Function.comp_def, id_eq] using hlim_eq ▸ hsq.tendsto

private lemma neg_log_one_sub_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    0 ≤ -Real.log (1 - t) - t ∧ -Real.log (1 - t) - t ≤ t ^ 2 := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hlo : 0 ≤ -Real.log (1 - t) - t := by
    have hp := phi_nonneg h1t_pos; rw [phi_def] at hp; linarith
  have hcub := abs_phi_sub_half_sq_div (u := 1 - t) (m := 1 / 2)
    (by norm_num) (by norm_num) (by linarith)
  have hphi_eq : phi (1 - t) - (1 - t - 1) ^ 2 / 2 = (-Real.log (1 - t) - t) - t ^ 2 / 2 := by
    rw [phi_def]; ring
  have habs_eq : |1 - t - 1| ^ 3 / (3 * (1 / 2 : ℝ)) = 2 * t ^ 3 / 3 := by
    rw [show 1 - t - 1 = -t by ring, abs_neg, abs_of_nonneg ht0]; ring
  rw [hphi_eq, habs_eq] at hcub
  exact ⟨hlo, by nlinarith [(abs_le.mp hcub).2, sq_nonneg t]⟩

private lemma tendstoInDistribution_neg_mul_log_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {T : ℕ → Ω → ℝ}
    (ha : Tendsto a atTop atTop) (hT_nn : ∀ k ω, 0 ≤ T k ω)
    (hT_meas : ∀ k, AEMeasurable (T k) P)
    (hchi : TendstoInDistribution (fun k ω ↦ a k * T k ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (chiSquaredMeasure 1)) :
    TendstoInDistribution (fun k ω ↦ -(a k) * Real.log (1 - T k ω)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (chiSquaredMeasure 1) := by
  have hY_meas (k : ℕ) : AEMeasurable (fun ω ↦ -(a k) * Real.log (1 - T k ω)) P :=
    (Real.measurable_log.comp_aemeasurable (aemeasurable_const.sub (hT_meas k))).const_mul (-(a k))
  have hbnd := TendstoInDistribution.boundedInProbability hchi
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hchi hY_meas fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨M, hM_pos, hevM⟩ := hbnd (η / 2) (half_pos hη)
  let B : ℝ := max (2 * M) (M ^ 2 / (ε / 2) + 1)
  filter_upwards [hevM, ha.eventually (eventually_ge_atTop B)] with k hkM hka
  have ha_pos : 0 < a k := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hka)
  have hsub : {ω | ε ≤ dist (-(a k) * Real.log (1 - T k ω)) (a k * T k ω)} ⊆
      {ω | M < |a k * T k ω|} := fun ω (hω : ε ≤ dist (-(a k) * Real.log (1 - T k ω))
        (a k * T k ω)) ↦ by
    change M < |a k * T k ω|
    by_contra! hle
    have hTk_nn : 0 ≤ T k ω := hT_nn k ω
    have haT_le : a k * T k ω ≤ M := by
      rwa [abs_of_nonneg (mul_nonneg ha_pos.le hTk_nn)] at hle
    have h2M : 2 * M ≤ a k := (le_max_left (2 * M) (M ^ 2 / (ε / 2) + 1)).trans hka
    have hTk_half : T k ω ≤ 1 / 2 := by nlinarith
    obtain ⟨hd_nn, hd_le⟩ := neg_log_one_sub_sub_bounds hTk_nn hTk_half
    have hdist_eq : dist (-(a k) * Real.log (1 - T k ω)) (a k * T k ω) =
        a k * (-Real.log (1 - T k ω) - T k ω) := by
      rw [Real.dist_eq, show -(a k) * Real.log (1 - T k ω) - a k * T k ω =
        a k * (-Real.log (1 - T k ω) - T k ω) by ring, abs_of_nonneg (mul_nonneg ha_pos.le hd_nn)]
    have hdist_le : a k * (-Real.log (1 - T k ω) - T k ω) ≤ M ^ 2 / a k := by
      calc a k * (-Real.log (1 - T k ω) - T k ω)
          ≤ a k * (T k ω) ^ 2 := mul_le_mul_of_nonneg_left hd_le ha_pos.le
        _ = (a k * T k ω) ^ 2 / a k := by field_simp [ha_pos.ne']
        _ ≤ M ^ 2 / a k := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg ha_pos.le hTk_nn) haT_le 2) ha_pos.le
    have hM_lt : M ^ 2 / a k < ε := by
      have hB2 : M ^ 2 / (ε / 2) < a k :=
        lt_of_lt_of_le (by linarith) ((le_max_right (2 * M) _).trans hka)
      have h1 : M ^ 2 / a k < ε / 2 := (div_lt_iff₀ ha_pos).mpr
        (by linarith [(div_lt_iff₀ (half_pos hε)).mp hB2])
      linarith
    exact not_lt_of_ge hω (hdist_eq.trans_le hdist_le |>.trans_lt hM_lt)
  have hle_prob : P.real {ω | ε ≤ dist (-(a k) * Real.log (1 - T k ω)) (a k * T k ω)} ≤ η / 2 :=
    (measureReal_mono hsub).trans hkM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hle_prob.trans_lt (half_lt_self hη)

private lemma measurable_suffS1X (n : ℕ) :
    Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦ suffS1X x n := by
  simp only [suffS1X_def]
  exact Finset.measurable_sum _ fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      (measurable_pi_apply i)).pow_const 2

private lemma measurable_suffS2X (n : ℕ) :
    Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦ suffS2X x n := by
  simp only [suffS2X_def]
  exact Finset.measurable_sum _ fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      (measurable_pi_apply i)).pow_const 2

private lemma measurable_suffS12X (n : ℕ) :
    Measurable fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦ suffS12X x n := by
  simp only [suffS12X_def]
  exact Finset.measurable_sum _ fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (measurable_pi_apply i)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp (measurable_pi_apply i))

private lemma measurable_suffS1Y (m : ℕ) : Measurable fun y₁ : ℕ → ℝ ↦ suffS1Y y₁ m := by
  simp only [suffS1Y_def]
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2

private lemma measurable_suffS12Y (y : ℝ) (m : ℕ) :
    Measurable fun y₁ : ℕ → ℝ ↦ suffS12Y y₁ y m := by
  simp only [suffS12Y_def]
  exact (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).const_mul y

private lemma measurable_obsDensity_uncurry (S : CausalStructure) :
    Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity S p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsDensity S p.1 p.2.1 p.2.2.1 p.2.2.2) = fun p ↦
        (2 * π) ^ (-(2 : ℝ) / 2) * (p.2.1 * p.2.2.1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((p.2.1 * p.2.2.1)⁻¹ *
            (p.2.2.2 0 * (obsCov S p.1 p.2.1 p.2.2.1 1 1 * p.2.2.2 0 -
                obsCov S p.1 p.2.1 p.2.2.1 0 1 * p.2.2.2 1) +
              p.2.2.2 1 * (-obsCov S p.1 p.2.1 p.2.2.1 1 0 * p.2.2.2 0 +
                obsCov S p.1 p.2.1 p.2.2.1 0 0 * p.2.2.2 1))) / 2) := by
    ext ⟨w, t1, t2, z⟩
    rw [obsDensity_def, multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat, obsCov_det]
    congr 2
    rw [Matrix.inv_def, Ring.inverse_eq_inv', obsCov_det, Matrix.adjugate_fin_two,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring
  rw [heq]
  have hz0 : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.2.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hz1 : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.2.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hcov (i j : Fin 2) : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      obsCov S p.1 p.2.1 p.2.2.1 i j := by
    cases S
    · simp_rw [obsCov_S1]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
    · simp_rw [obsCov_S2]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
    · simp_rw [obsCov_S3]; fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
  have hdet : Measurable fun p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.1 * p.2.2.1 :=
    (measurable_fst.comp measurable_snd).mul
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  refine ((measurable_const.mul (hdet.pow_const _)).mul (Real.measurable_exp.comp ?_))
  exact ((hdet.inv.mul ((hz0.mul ((hcov 1 1).mul hz0 |>.sub ((hcov 0 1).mul hz1))).add
    (hz1.mul (((hcov 1 0).neg.mul hz0).add ((hcov 0 0).mul hz1))))).neg).div_const 2

private lemma measurable_intervDensity_uncurry (S : CausalStructure) (y : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ intervDensity S p.1 p.2.1 y p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ intervDensity S p.1 p.2.1 y p.2.2) = fun p ↦
      (√(2 * π * max p.2.1 0))⁻¹ * Real.exp (-(p.2.2 - (if S = .S1 then p.1 * y else 0)) ^ 2 /
        (2 * max p.2.1 0)) := by
    ext ⟨w, t1, z⟩
    cases S <;> simp [intervDensity_S1, intervDensity_S2, intervDensity_S3, gaussianPDFReal_def]
  rw [heq]
  have hmu : Measurable fun p : ℝ × ℝ × ℝ ↦ if S = .S1 then p.1 * y else 0 := by
    split_ifs <;> fun_prop
  have hv : Measurable fun p : ℝ × ℝ × ℝ ↦ max p.2.1 0 :=
    (measurable_fst.comp measurable_snd).max measurable_const
  exact ((Real.continuous_sqrt.measurable.comp (hv.const_mul (2 * π))).inv).mul
    (Real.measurable_exp.comp
      ((((measurable_snd.comp measurable_snd).sub hmu).pow_const 2).neg.div (hv.const_mul 2)))

private lemma measurable_obsLogLik_comp {Ω : Type*} [MeasurableSpace Ω] (S : CausalStructure)
    {w t1 t2 : Ω → ℝ} {X : Ω → ℕ → EuclideanSpace ℝ (Fin 2)} (n : ℕ)
    (hw : Measurable w) (ht1 : Measurable t1) (ht2 : Measurable t2)
    (hX : ∀ i, Measurable fun ω ↦ X ω i) :
    Measurable fun ω ↦ obsLogLik S (w ω) (t1 ω) (t2 ω) (X ω) n := by
  simp only [obsLogLik_def]
  exact Finset.measurable_sum _ fun i _ ↦ Real.measurable_log.comp
    ((measurable_obsDensity_uncurry S).comp (hw.prodMk (ht1.prodMk (ht2.prodMk (hX i)))))

private lemma measurable_mixLogLik_comp {Ω : Type*} [MeasurableSpace Ω] (S : CausalStructure)
    (y : ℝ) {w t1 t2 : Ω → ℝ} {X : Ω → ℕ → EuclideanSpace ℝ (Fin 2)} {Y : Ω → ℕ → ℝ} (n m : ℕ)
    (hw : Measurable w) (ht1 : Measurable t1) (ht2 : Measurable t2)
    (hX : ∀ i, Measurable fun ω ↦ X ω i) (hY : ∀ j, Measurable fun ω ↦ Y ω j) :
    Measurable fun ω ↦ mixLogLik S (w ω) (t1 ω) (t2 ω) y (X ω) n (Y ω) m := by
  simp only [mixLogLik_def, intLogLik_def]
  refine (measurable_obsLogLik_comp S n hw ht1 ht2 hX).add (Finset.measurable_sum _ fun j _ ↦ ?_)
  exact Real.measurable_log.comp
    ((measurable_intervDensity_uncurry S y).comp (hw.prodMk (ht1.prodMk (hY j))))

/-! ### 3. Observational CLT and Chi-Squared Likelihood-Ratio Asymptotics (`S3`) -/

/-- **Observational cross-product central limit theorem under `S3`**
(Eq. (38), `uai2026-template.tex:826`): under `obsProductLaw .S3 0 τ₁Sq τ₂Sq` with `0 < τ₁Sq` and
`0 < τ₂Sq`, the standardized cross-product `(√n)⁻¹ * suffS12X x n / √(τ₁Sq * τ₂Sq)` converges in
distribution to the standard normal law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_obsCross_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        (√(n : ℝ))⁻¹ * suffS12X x n / √(τ₁Sq * τ₂Sq))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (gaussianReal 0 1) := by
  let P := obsProductLaw .S3 0 τ₁Sq τ₂Sq
  let Q := obsLaw .S3 0 τ₁Sq τ₂Sq
  let σ : ℝ := √(τ₁Sq * τ₂Sq)
  have hprod_pos : 0 < τ₁Sq * τ₂Sq := mul_pos hτ₁ hτ₂
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 * z 1 / σ
  have hg_meas : Measurable g :=
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)).div_const σ
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun i x ↦ g (x i)
  have hP_def : P = Measure.infinitePi fun _ : ℕ ↦ Q := obsProductLaw_def .S3 0 τ₁Sq τ₂Sq
  have hindep : iIndepFun X P := by
    rw [hP_def]; exact iIndepFun_infinitePi fun _ ↦ hg_meas
  have hmap (i : ℕ) : P.map (X i) = Q.map g := by
    rw [hP_def, show X i = g ∘ Function.eval i from rfl,
      ← Measure.map_map hg_meas (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hg_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have heval0 : P.map (Function.eval 0) = Q := by
    rw [hP_def, Measure.infinitePi_map_eval]
  have h0 : P[X 0] = 0 := by
    have hint := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      hg_meas.aestronglyMeasurable
    rw [heval0] at hint
    have hlhs : P[X 0] = ∫ x, g (x 0) ∂P := rfl
    rw [hlhs, ← hint]
    simp only [g, Q, integral_div, integral_mul_obsLaw .S3 0 hτ₁.le hτ₂.le, obsCov_S3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_div]
  have h1 : P[X 0 ^ 2] = 1 := by
    have hint := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      (hg_meas.pow_const 2).aestronglyMeasurable
    rw [heval0] at hint
    have hlhs : P[X 0 ^ 2] = ∫ x, (g (x 0)) ^ 2 ∂P := rfl
    rw [hlhs, ← hint]
    have heq_g : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (g z) ^ 2) =
        fun z ↦ (z 0 * z 1 * z 0 * z 1) / (τ₁Sq * τ₂Sq) := by
      ext z; dsimp only [g, σ]; rw [div_pow, Real.sq_sqrt hprod_pos.le]; ring
    rw [heq_g, integral_div]
    have hfour : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 * z 0 * z 1 ∂Q = τ₁Sq * τ₂Sq := by
      dsimp [Q]; rw [obsLaw_eq_multivariateGaussian .S3 0 hτ₁.le hτ₂.le,
        integral_mul_mul_mul_multivariateGaussian (obsCov_posSemidef .S3 0 hτ₁.le hτ₂.le) 0 1 0 1]
      simp [obsCov_S3]
    rw [hfour, div_self hprod_pos.ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
    (HasLaw.id (μ := gaussianReal 0 1)) h0 h1 hindep hident
  have hsum_eq (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
      (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k x = (√(n : ℝ))⁻¹ * suffS12X x n / σ := by
    dsimp only [X, g]
    rw [← Finset.sum_div, ← suffS12X_def, mul_div_assoc]
  simpa only [hsum_eq] using hclt

/-- **Scaled sample correlation CLT under `S3`** (Appendix C, line 833):
`√n * (suffS12X x n / √(suffS1X x n * suffS2X x n))` converges in distribution to
`gaussianReal 0 1` under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem tendstoInDistribution_sqrt_mul_obsCorr_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        √(n : ℝ) * (suffS12X x n / √(suffS1X x n * suffS2X x n)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (gaussianReal 0 1) := by
  let P := obsProductLaw .S3 0 τ₁Sq τ₂Sq
  have hprod_pos : 0 < τ₁Sq * τ₂Sq := mul_pos hτ₁ hτ₂
  let s : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun n x ↦
    √((suffS1X x n / n) * (suffS2X x n / n) / (τ₁Sq * τ₂Sq))
  have hs_meas (n : ℕ) : AEMeasurable (s n) P :=
    (Real.continuous_sqrt.measurable.comp
      ((((measurable_suffS1X n).div_const _).mul
        ((measurable_suffS2X n).div_const _)).div_const _)).aemeasurable
  have hs_ae : ∀ᵐ x ∂P, Tendsto (fun n ↦ s n x) atTop (𝓝 1) := by
    filter_upwards [ae_tendsto_obsSuffStats .S3 0 hτ₁.le hτ₂.le] with x ⟨h1, h2, _⟩
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2
    have hlim := ((h1.mul h2).div_const (τ₁Sq * τ₂Sq))
    rw [div_self hprod_pos.ne'] at hlim
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hlim
  have hdiv := (tendstoInDistribution_obsCross_S3 hτ₁ hτ₂).div_of_tendsto_measure_abs_sub_ge
    one_ne_zero hs_meas (tendsto_measureReal_abs_sub_ge_of_ae_tendsto hs_meas hs_ae)
  have hdiv' : TendstoInDistribution
      (fun (n : ℕ) x ↦ ((√(n : ℝ))⁻¹ * suffS12X x n / √(τ₁Sq * τ₂Sq)) / s n x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    simpa only [div_one] using hdiv
  have hY_meas (n : ℕ) : AEMeasurable
      (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
        √(n : ℝ) * (suffS12X x n / √(suffS1X x n * suffS2X x n))) P :=
    (((measurable_suffS12X n).div (Real.continuous_sqrt.measurable.comp
      ((measurable_suffS1X n).mul (measurable_suffS2X n)))).const_mul _).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hdiv' hY_meas ?_
  filter_upwards [ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂] with x hx
  filter_upwards [hx, eventually_gt_atTop 0] with n hdet hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hsq_pos : 0 < suffS1X x n * suffS2X x n :=
    mul_pos (suffS1X_pos_of_det_pos hdet) (suffS2X_pos_of_det_pos hdet)
  dsimp only [s]
  rw [show (suffS1X x n / n) * (suffS2X x n / n) / (τ₁Sq * τ₂Sq) =
      (suffS1X x n * suffS2X x n) / ((n : ℝ) ^ 2 * (τ₁Sq * τ₂Sq)) by field_simp [hn_pos.ne'],
    Real.sqrt_div hsq_pos.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsσ : √(τ₁Sq * τ₂Sq) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  have hss : √(suffS1X x n * suffS2X x n) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  field_simp [hsn, hsσ, hss]
  rw [Real.sq_sqrt hn_pos.le]; ring

/-- **Observational squared-correlation $\chi_1^2$ limit under `S3`** (Appendix C, line 836):
`n * ((suffS12X x n)^2 / (suffS1X x n * suffS2X x n))` converges in distribution to
`chiSquaredMeasure 1` under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem tendstoInDistribution_obsCorrSq_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        (n : ℝ) * ((suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) := by
  let P := obsProductLaw .S3 0 τ₁Sq τ₂Sq
  have hprod_pos : 0 < τ₁Sq * τ₂Sq := mul_pos hτ₁ hτ₂
  have hsq := tendstoInDistribution_sq_chiSquaredOne (tendstoInDistribution_obsCross_S3 hτ₁ hτ₂)
  let w : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun n x ↦
    (suffS1X x n / n) * (suffS2X x n / n) / (τ₁Sq * τ₂Sq)
  have hw_meas (n : ℕ) : AEMeasurable (w n) P :=
    ((((measurable_suffS1X n).div_const _).mul
      ((measurable_suffS2X n).div_const _)).div_const _).aemeasurable
  have hw_ae : ∀ᵐ x ∂P, Tendsto (fun n ↦ w n x) atTop (𝓝 1) := by
    filter_upwards [ae_tendsto_obsSuffStats .S3 0 hτ₁.le hτ₂.le] with x ⟨h1, h2, _⟩
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2
    simpa [w, div_self hprod_pos.ne'] using (h1.mul h2).div_const (τ₁Sq * τ₂Sq)
  have hdiv : TendstoInDistribution
      (fun (n : ℕ) x ↦ ((√(n : ℝ))⁻¹ * suffS12X x n / √(τ₁Sq * τ₂Sq)) ^ 2 / w n x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 1) := by
    simpa only [div_one] using hsq.div_of_tendsto_measure_abs_sub_ge one_ne_zero hw_meas
      (tendsto_measureReal_abs_sub_ge_of_ae_tendsto hw_meas hw_ae)
  have hY_meas (n : ℕ) : AEMeasurable
      (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
        (n : ℝ) * ((suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n))) P :=
    ((((measurable_suffS12X n).pow_const 2).div
      ((measurable_suffS1X n).mul (measurable_suffS2X n))).const_mul _).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hdiv hY_meas (Eventually.of_forall fun x ↦ ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  rcases eq_or_ne (suffS1X x n * suffS2X x n) 0 with h0 | hne
  · have h12 : suffS12X x n = 0 := sq_eq_zero_iff.mp
      (le_antisymm ((suffS12X_sq_le x n).trans_eq h0) (sq_nonneg _))
    simp [w, h12]
  · dsimp only [w]
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hprod_pos.le]
    field_simp [hn_pos.ne', hprod_pos.ne', hne]

/-- **Observational log-correlation $\chi_1^2$ limit under `S3`** (Eq. (39),
`uai2026-template.tex:839`):
`-n * Real.log (1 - (suffS12X x n)^2 / (suffS1X x n * suffS2X x n))` converges in distribution to
`chiSquaredMeasure 1` under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        -(n : ℝ) * Real.log (1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) :=
  tendstoInDistribution_neg_mul_log_one_sub tendsto_natCast_atTop_atTop
    (fun n x ↦ div_nonneg (sq_nonneg _) (mul_nonneg (suffS1X_nonneg x n) (suffS2X_nonneg x n)))
    (fun n ↦ (((measurable_suffS12X n).pow_const 2).div
      ((measurable_suffS1X n).mul (measurable_suffS2X n))).aemeasurable)
    (tendstoInDistribution_obsCorrSq_S3 hτ₁ hτ₂)

/-- **Observational Wilks likelihood-ratio $\chi_1^2$ limit (`S1` vs `S3` under `S3`)**:
twice the maximized observational log-likelihood difference
`2 * (obsLogLik .S1 (obsMLE1 x n) - obsLogLik .S3 0 (obsMLE3 x n))` converges in distribution to
`chiSquaredMeasure 1` under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem tendstoInDistribution_two_mul_obsLogLik_S1_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) := by
  have hmeas (n : ℕ) : AEMeasurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      2 * (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
    simp only [obsMLE1_def, obsMLE3_def]
    have hm1 := measurable_suffS1X n; have hm2 := measurable_suffS2X n
    have hm12 := measurable_suffS12X n
    have hL1 := measurable_obsLogLik_comp .S1 n (hm12.div hm2)
      (((hm1.mul hm2).sub (hm12.pow_const 2)).div (hm2.const_mul (n : ℝ)))
      (hm2.div_const (n : ℝ)) measurable_pi_apply
    have hL3 := measurable_obsLogLik_comp .S3 n (measurable_const (a := (0 : ℝ)))
      (hm1.div_const (n : ℝ)) (hm2.div_const (n : ℝ)) measurable_pi_apply
    exact ((hL1.sub hL3).const_mul 2).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae
    (tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_S3 hτ₁ hτ₂) hmeas ?_
  filter_upwards [ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂] with x hx
  filter_upwards [hx, eventually_gt_atTop 0] with n hdet hn0
  rw [obsLogLik_S1_sub_S3_at_MLE hn0 hdet]; ring

/-- **Observational Wilks likelihood-ratio $\chi_1^2$ limit (`S2` vs `S3` under `S3`)**:
twice the maximized observational log-likelihood difference
`2 * (obsLogLik .S2 (obsMLE2 x n) - obsLogLik .S3 0 (obsMLE3 x n))` converges in distribution to
`chiSquaredMeasure 1` under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem tendstoInDistribution_two_mul_obsLogLik_S2_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        2 * (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ obsProductLaw .S3 0 τ₁Sq τ₂Sq) (chiSquaredMeasure 1) := by
  have hmeas (n : ℕ) : AEMeasurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      2 * (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
    simp only [obsMLE2_def, obsMLE3_def]
    have hm1 := measurable_suffS1X n; have hm2 := measurable_suffS2X n
    have hm12 := measurable_suffS12X n
    have hL2 := measurable_obsLogLik_comp .S2 n (hm12.div hm1) (hm1.div_const (n : ℝ))
      (((hm1.mul hm2).sub (hm12.pow_const 2)).div (hm1.const_mul (n : ℝ))) measurable_pi_apply
    have hL3 := measurable_obsLogLik_comp .S3 n (measurable_const (a := (0 : ℝ)))
      (hm1.div_const (n : ℝ)) (hm2.div_const (n : ℝ)) measurable_pi_apply
    exact ((hL2.sub hL3).const_mul 2).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae
    (tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_S3 hτ₁ hτ₂) hmeas ?_
  filter_upwards [ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂] with x hx
  filter_upwards [hx, eventually_gt_atTop 0] with n hdet hn0
  rw [obsLogLik_S2_sub_S3_at_MLE hn0 hdet]; ring

/-- Exponential of the maximized observational `S1`-vs-`S3` log-likelihood ratio is `O_p(1)` under
`obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem boundedInProbability_exp_obsLogLik_S1_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    BoundedInProbability
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        Real.exp (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
  have hexp := (tendstoInDistribution_two_mul_obsLogLik_S1_sub_S3_S3 hτ₁ hτ₂).continuous_comp
    (g := fun z : ℝ ↦ Real.exp (z / 2)) (by fun_prop)
  have heq : (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
      (fun z : ℝ ↦ Real.exp (z / 2))
        (2 * (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))) =
      fun n x ↦ Real.exp (obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) := by
    ext n x; dsimp only; congr 1; ring
  simpa only [Function.comp_def, heq] using TendstoInDistribution.boundedInProbability hexp

/-- Exponential of the maximized observational `S2`-vs-`S3` log-likelihood ratio is `O_p(1)` under
`obsProductLaw .S3 0 τ₁Sq τ₂Sq`. -/
theorem boundedInProbability_exp_obsLogLik_S2_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    BoundedInProbability
      (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
        Real.exp (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))
      (obsProductLaw .S3 0 τ₁Sq τ₂Sq) := by
  have hexp := (tendstoInDistribution_two_mul_obsLogLik_S2_sub_S3_S3 hτ₁ hτ₂).continuous_comp
    (g := fun z : ℝ ↦ Real.exp (z / 2)) (by fun_prop)
  have heq : (fun (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) ↦
      (fun z : ℝ ↦ Real.exp (z / 2))
        (2 * (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
          obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n))) =
      fun n x ↦ Real.exp (obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) := by
    ext n x; dsimp only; congr 1; ring
  simpa only [Function.comp_def, heq] using TendstoInDistribution.boundedInProbability hexp

/-- **Subsequence transfer of the observational $\chi_1^2$ log-correlation limit onto
`mixProductLaw`** (Appendix F, `uai2026-template.tex:1101`, Eq. (59)): along any diverging
observational sample schedule `n : ℕ → ℕ`,
`-(n k) * Real.log (1 - (suffS12X ω.1 (n k))^2 / (suffS1X ω.1 (n k) * suffS2X ω.1 (n k)))`
converges in distribution to `chiSquaredMeasure 1` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_subseq_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        -(n k : ℝ) * Real.log
          (1 - (suffS12X ω.1 (n k)) ^ 2 / (suffS1X ω.1 (n k) * suffS2X ω.1 (n k))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  have hbase := tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_S3 hτ₁ hτ₂
  have hmeas_obs (j : ℕ) : Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin 2) ↦
      -(j : ℝ) * Real.log (1 - (suffS12X x j) ^ 2 / (suffS1X x j * suffS2X x j))) :=
    (Real.measurable_log.comp (measurable_const.sub (((measurable_suffS12X j).pow_const 2).div
      ((measurable_suffS1X j).mul (measurable_suffS2X j))))).const_mul _
  refine ⟨fun k ↦ ((hmeas_obs (n k)).comp measurable_fst).aemeasurable,
    measurable_id.aemeasurable, ?_⟩
  have hmap_eq (k : ℕ) :
      (⟨(mixProductLaw .S3 0 τ₁Sq τ₂Sq y).map
          (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
            -(n k : ℝ) * Real.log
              (1 - (suffS12X ω.1 (n k)) ^ 2 / (suffS1X ω.1 (n k) * suffS2X ω.1 (n k)))),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(obsProductLaw .S3 0 τ₁Sq τ₂Sq).map
        (fun x ↦ -(n k : ℝ) * Real.log
          (1 - (suffS12X x (n k)) ^ 2 / (suffS1X x (n k) * suffS2X x (n k)))),
        inferInstance⟩ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.coe_mk, mixProductLaw_def]
    have hmp := (measurePreserving_fst (μ := obsProductLaw .S3 0 τ₁Sq τ₂Sq)
      (ν := intProductLaw .S3 0 τ₁Sq y)).map_eq
    rw [show (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
        -(n k : ℝ) * Real.log
          (1 - (suffS12X ω.1 (n k)) ^ 2 / (suffS1X ω.1 (n k) * suffS2X ω.1 (n k)))) =
      (fun x ↦ -(n k : ℝ) * Real.log
        (1 - (suffS12X x (n k)) ^ 2 / (suffS1X x (n k) * suffS2X x (n k)))) ∘ Prod.fst from rfl,
      ← Measure.map_map (hmeas_obs (n k)) measurable_fst, hmp]
  exact (hbase.tendsto.comp hn).congr fun k ↦ (hmap_eq k).symm

/-- **Mixed-data Wilks likelihood-ratio $\chi_1^2$ limit (`S2` vs `S3` under `S3`)**
(Eq. (59), `uai2026-template.tex:1106`): along any diverging observational schedule `n : ℕ → ℕ` and
interventional schedule `m : ℕ → ℕ`, twice the maximized mixed log-likelihood difference
`2 * (mixLogLik .S2 (mixMLE2 ...) - mixLogLik .S3 0 (mixMLE3 ...))` converges in distribution to
`chiSquaredMeasure 1` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem tendstoInDistribution_two_mul_mixLogLik_S2_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (m : ℕ → ℕ) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        2 * (mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
            (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  let Ω := (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)
  have mfst : Measurable (Prod.fst : Ω → ℕ → EuclideanSpace ℝ (Fin 2)) := measurable_fst
  have msnd : Measurable (Prod.snd : Ω → ℕ → ℝ) := measurable_snd
  have hmeas (k : ℕ) : AEMeasurable
      (fun ω : Ω ↦
        2 * (mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
            (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
    simp only [mixMLE2_def, mixMLE3_def]
    have hm1X := (measurable_suffS1X (n k)).comp mfst
    have hm2X := (measurable_suffS2X (n k)).comp mfst
    have hm12X := (measurable_suffS12X (n k)).comp mfst
    have hm1Y := (measurable_suffS1Y (m k)).comp msnd
    have hL2 := measurable_mixLogLik_comp .S2 y (n k) (m k) (hm12X.div hm1X)
      ((hm1X.add hm1Y).div_const ((n k : ℝ) + m k))
      (((hm1X.mul hm2X).sub (hm12X.pow_const 2)).div (hm1X.const_mul (n k : ℝ)))
      (fun i ↦ (measurable_pi_apply i).comp mfst)
      (fun j ↦ (measurable_pi_apply j).comp msnd)
    have hL3 := measurable_mixLogLik_comp .S3 y (n k) (m k) (measurable_const (a := (0 : ℝ)))
      ((hm1X.add hm1Y).div_const ((n k : ℝ) + m k)) (hm2X.div_const (n k : ℝ))
      (fun i ↦ (measurable_pi_apply i).comp mfst)
      (fun j ↦ (measurable_pi_apply j).comp msnd)
    exact ((hL2.sub hL3).const_mul 2).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae
    (tendstoInDistribution_neg_mul_log_one_sub_obsCorrSq_subseq_S3 hτ₁ hτ₂ y hn) hmeas ?_
  rw [mixProductLaw_def]
  have hobs := (measurePreserving_fst (μ := obsProductLaw .S3 0 τ₁Sq τ₂Sq)
    (ν := intProductLaw .S3 0 τ₁Sq y)).quasiMeasurePreserving.ae
      (ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂)
  filter_upwards [hobs] with ω hω
  filter_upwards [hn.eventually hω, hn.eventually_gt_atTop 0] with k hdet hnk
  rw [mixLogLik_S2_sub_S3_at_MLE hnk hdet]; ring

/-- Exponential of the maximized mixed `S2`-vs-`S3` log-likelihood ratio is `O_p(1)` under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem boundedInProbability_exp_mixLogLik_S2_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (m : ℕ → ℕ) :
    BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        Real.exp (mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
            (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
  have hexp := (tendstoInDistribution_two_mul_mixLogLik_S2_sub_S3_S3 hτ₁ hτ₂ y hn
    m).continuous_comp (g := fun z : ℝ ↦ Real.exp (z / 2)) (by fun_prop)
  have heq : (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
      (fun z : ℝ ↦ Real.exp (z / 2))
        (2 * (mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
            (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))) =
      fun k ω ↦ Real.exp (mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
          (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
          y ω.1 (n k) ω.2 (m k) -
        mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
          y ω.1 (n k) ω.2 (m k)) := by
    ext k ω; dsimp only; congr 1; ring
  simpa only [Function.comp_def, heq] using TendstoInDistribution.boundedInProbability hexp

/-! ### 4. Mixed-Data CLT and Chi-Squared Likelihood-Ratio Asymptotics (Appendix F) -/

/-- **Interventional sample-sum central limit theorem under `S3`**: under
`intProductLaw .S3 0 τ₁Sq y` with `0 < τ₁Sq` and any intervention level `y : ℝ`,
`(√m)⁻¹ * (∑ j ∈ range m, y₁ j) / √τ₁Sq` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_intSum_S3 {τ₁Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (y : ℝ) :
    TendstoInDistribution
      (fun (m : ℕ) (y₁ : ℕ → ℝ) ↦ (√(m : ℝ))⁻¹ * (∑ j ∈ Finset.range m, y₁ j) / √τ₁Sq)
      atTop (id : ℝ → ℝ)
      (fun _ ↦ intProductLaw .S3 0 τ₁Sq y) (gaussianReal 0 1) := by
  let P := intProductLaw .S3 0 τ₁Sq y
  let Q := intervLaw .S3 0 τ₁Sq y
  have hP_def : P = Measure.infinitePi fun _ : ℕ ↦ Q := intProductLaw_def .S3 0 τ₁Sq y
  let g : ℝ → ℝ := fun z ↦ z / √τ₁Sq
  have hg_meas : Measurable g := measurable_id.div_const √τ₁Sq
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j y₁ ↦ g (y₁ j)
  have hindep : iIndepFun Y P := by
    rw [hP_def]; exact iIndepFun_infinitePi fun _ ↦ hg_meas
  have hmap (j : ℕ) : P.map (Y j) = Q.map g := by
    rw [hP_def, show Y j = g ∘ Function.eval j from rfl,
      ← Measure.map_map hg_meas (measurable_pi_apply j), Measure.infinitePi_map_eval]
  have hident (j : ℕ) : IdentDistrib (Y j) (Y 0) P P :=
    ⟨(hg_meas.comp (measurable_pi_apply j)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, (hmap j).trans (hmap 0).symm⟩
  have heval0 : P.map (Function.eval 0) = Q := by
    rw [hP_def, Measure.infinitePi_map_eval]
  have h0 : P[Y 0] = 0 := by
    have hint := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      hg_meas.aestronglyMeasurable
    rw [heval0] at hint
    have hlhs : P[Y 0] = ∫ y₁, g (y₁ 0) ∂P := rfl
    rw [hlhs, ← hint]
    simp [g, Q, integral_div]
  have h1 : P[Y 0 ^ 2] = 1 := by
    have hint := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      (hg_meas.pow_const 2).aestronglyMeasurable
    rw [heval0] at hint
    have hlhs : P[Y 0 ^ 2] = ∫ y₁, (g (y₁ 0)) ^ 2 ∂P := rfl
    rw [hlhs, ← hint]
    have heq_g : (fun z : ℝ ↦ (g z) ^ 2) = fun z ↦ z ^ 2 / τ₁Sq := by
      ext z; simp [g, div_pow, Real.sq_sqrt hτ₁.le]
    rw [heq_g, integral_div]
    dsimp [Q]; rw [integral_sq_intervLaw .S3 0 hτ₁.le y]; simp [div_self hτ₁.ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
    (HasLaw.id (μ := gaussianReal 0 1)) h0 h1 hindep hident
  have hsum_eq (m : ℕ) (y₁ : ℕ → ℝ) :
      (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, Y j y₁ =
        (√(m : ℝ))⁻¹ * (∑ j ∈ Finset.range m, y₁ j) / √τ₁Sq := by
    simp only [Y, g, ← Finset.sum_div, mul_div_assoc]
  simpa only [hsum_eq] using hclt

private lemma hasLaw_linear_prod_gaussianReal_std {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    HasLaw (fun z : ℝ × ℝ ↦ c₁ * z.1 + c₂ * z.2) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let Q := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hfst : HasLaw (fun z : ℝ × ℝ ↦ z.1) (gaussianReal 0 1) Q :=
    ⟨measurable_fst.aemeasurable,
      (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).map_eq⟩
  have hsnd : HasLaw (fun z : ℝ × ℝ ↦ z.2) (gaussianReal 0 1) Q :=
    ⟨measurable_snd.aemeasurable,
      (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).map_eq⟩
  have hind : IndepFun (fun z : ℝ × ℝ ↦ c₁ * z.1) (fun z : ℝ × ℝ ↦ c₂ * z.2) Q :=
    (indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id))
  have h1 := gaussianReal_const_mul hfst c₁
  have h2 := gaussianReal_const_mul hsnd c₂
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hv : NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * 1 + NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * 1 =
      (1 : ℝ≥0) := by ext; simp [hc]
  exact ⟨by fun_prop, by simpa only [Pi.add_def, mul_zero, add_zero, hv, Q] using hsum⟩

/-- **Mixed-data cross-product central limit theorem under `S3`**: for any `y : ℝ` and asymptotic
observational fraction `0 < η ≤ 1`,
`(√(n_k + m_k))⁻¹ * (suffS12X ω.1 (n_k) + suffS12Y ω.2 y (m_k)) /
  √(τ₁Sq * (η * τ₂Sq + (1 - η) * y^2))`
converges in distribution to `gaussianReal 0 1` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem tendstoInDistribution_mixCross_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        (√((n k : ℝ) + m k))⁻¹ * (suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) /
          √(τ₁Sq * (η * τ₂Sq + (1 - η) * y ^ 2)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (gaussianReal 0 1) := by
  let P := mixProductLaw .S3 0 τ₁Sq τ₂Sq y
  let Q := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h1mη_nn : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  let σSq : ℝ := τ₁Sq * (η * τ₂Sq + (1 - η) * y ^ 2)
  have hσSq_pos : 0 < σSq := mul_pos hτ₁ (add_pos_of_pos_of_nonneg (mul_pos hη₀ hτ₂)
    (mul_nonneg h1mη_nn (sq_nonneg y)))
  let σ : ℝ := √σSq
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσSq_pos
  let A : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℝ := fun j x ↦
    (√(j : ℝ))⁻¹ * suffS12X x j / √(τ₁Sq * τ₂Sq)
  let B : ℕ → (ℕ → ℝ) → ℝ := fun j y₁ ↦
    (√(j : ℝ))⁻¹ * (∑ i ∈ Finset.range j, y₁ i) / √τ₁Sq
  have hA_meas (j : ℕ) : Measurable (A j) :=
    ((measurable_suffS12X j).const_mul _).div_const _
  have hB_meas (j : ℕ) : Measurable (B j) :=
    ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul _).div_const _
  have hpair : TendstoInDistribution (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
      (A (n k) ω.1, B (m k) ω.2)) atTop (id : ℝ × ℝ → ℝ × ℝ) (fun _ ↦ P) Q := by
    refine ⟨fun k ↦ (((hA_meas (n k)).comp measurable_fst).prodMk
        ((hB_meas (m k)).comp measurable_snd)).aemeasurable,
      measurable_id.aemeasurable, ?_⟩
    have hX := (tendstoInDistribution_obsCross_S3 hτ₁ hτ₂).tendsto.comp hn
    have hY := (tendstoInDistribution_intSum_S3 hτ₁ y).tendsto.comp hm
    let μA (k : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(obsProductLaw .S3 0 τ₁Sq τ₂Sq).map (A (n k)), inferInstance⟩
    let μB (k : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(intProductLaw .S3 0 τ₁Sq y).map (B (m k)), inferInstance⟩
    let μG : ProbabilityMeasure ℝ :=
      ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩
    have hprod : Tendsto (fun k ↦ (μA k).prod (μB k)) atTop (𝓝 (μG.prod μG)) :=
      (ProbabilityMeasure.continuous_prod.tendsto _).comp (hX.prodMk_nhds hY)
    have hmap_k (k : ℕ) :
        (μA k).prod (μB k) = ⟨P.map (fun ω ↦ (A (n k) ω.1, B (m k) ω.2)), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective <|
        (ProbabilityMeasure.toMeasure_prod (μA k) (μB k)).trans <| by
          dsimp only [μA, μB, P]
          rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk,
            ProbabilityMeasure.coe_mk, mixProductLaw_def]
          exact Measure.map_prod_map _ _ (hA_meas (n k)) (hB_meas (m k))
    have hmap_lim :
        μG.prod μG = ⟨Q.map (id : ℝ × ℝ → ℝ × ℝ), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective <|
        (ProbabilityMeasure.toMeasure_prod μG μG).trans <| by
          dsimp only [μG, Q]
          rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, Measure.map_id, Measure.map_id]
    simpa only [hmap_k, hmap_lim] using hprod
  have h1mη_lim : Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 (1 - η)) := by
    refine (tendsto_const_nhds.sub hη).congr' ((hn.eventually_gt_atTop 0).mono fun k hnk ↦ ?_)
    have hnk' : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hN : (n k : ℝ) + m k ≠ 0 := by positivity
    field_simp [hN]; ring
  let c₁ : ℝ := √η * √(τ₁Sq * τ₂Sq) / σ
  let c₂ : ℝ := √(1 - η) * (y * √τ₁Sq) / σ
  let w : ℕ → ℝ × ℝ := fun k ↦
    (√((n k : ℝ) / ((n k : ℝ) + m k)) * √(τ₁Sq * τ₂Sq) / σ,
      √((m k : ℝ) / ((n k : ℝ) + m k)) * (y * √τ₁Sq) / σ)
  have hw_lim : Tendsto w atTop (𝓝 (c₁, c₂)) :=
    ((((Real.continuous_sqrt.tendsto η).comp hη).mul_const _).div_const _).prodMk_nhds
      ((((Real.continuous_sqrt.tendsto (1 - η)).comp h1mη_lim).mul_const _).div_const _)
  have hlin := hpair.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun k (_ : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦ w k) (c := (c₁, c₂))
    (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1 * p.1.1 + p.2.2 * p.1.2)
    (by fun_prop) (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ((hw_lim.eventually (Metric.ball_mem_nhds _ hε)).mono
        fun k hk ↦ ?_)
      dsimp only
      rw [Set.eq_empty_of_forall_notMem
        (s := {ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) | ε ≤ dist (w k) (c₁, c₂)})
        fun _ hge ↦ not_lt_of_ge hge hk, measureReal_empty]
  have hc_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    dsimp only [c₁, c₂, σ]
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hη₀.le, Real.sq_sqrt h1mη_nn,
      Real.sq_sqrt (mul_pos hτ₁ hτ₂).le, mul_pow, Real.sq_sqrt hτ₁.le, Real.sq_sqrt hσSq_pos.le]
    dsimp only [σSq]; field_simp [hσSq_pos.ne']
  have hlaw := hasLaw_linear_prod_gaussianReal_std hc_sq
  have hlin_std : TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        (w k).1 * A (n k) ω.1 + (w k).2 * B (m k) ω.2)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    refine ⟨hlin.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hlim_eq : (⟨Q.map (fun z : ℝ × ℝ ↦ c₁ * z.1 + c₂ * z.2), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hlaw.map_eq.trans Measure.map_id.symm)
    simpa only [id_eq] using hlim_eq ▸ hlin.tendsto
  have hY_meas (k : ℕ) : AEMeasurable
      (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
        (√((n k : ℝ) + m k))⁻¹ * (suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) / σ) P :=
    (((((measurable_suffS12X (n k)).comp measurable_fst).add
      ((measurable_suffS12Y y (m k)).comp measurable_snd)).const_mul _).div_const _).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hlin_std hY_meas
    (Eventually.of_forall fun ω ↦ ?_)
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  have hnk' : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hmk' : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk
  have hNk : (0 : ℝ) < (n k : ℝ) + m k := by positivity
  have hsn : √(n k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnk').ne'
  have hsm : √(m k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmk').ne'
  have hsN : √((n k : ℝ) + m k) ≠ 0 := (Real.sqrt_pos.mpr hNk).ne'
  have hsτ1 : √τ₁Sq ≠ 0 := (Real.sqrt_pos.mpr hτ₁).ne'
  have hsτ12 : √(τ₁Sq * τ₂Sq) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hτ₁ hτ₂)).ne'
  change (√((n k : ℝ) + m k))⁻¹ * (suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) / σ =
    (w k).1 * A (n k) ω.1 + (w k).2 * B (m k) ω.2
  dsimp only [w, A, B]
  rw [Real.sqrt_div hnk'.le, Real.sqrt_div hmk'.le, suffS12Y_def]
  field_simp [hsn, hsm, hsN, hsτ1, hsτ12, hσ_pos.ne']

/-- **Mixed-data squared-correlation $\chi_1^2$ limit under `S3`**: for any `y : ℝ` and
`0 < η ≤ 1`,
`(n_k + m_k) * ((suffS12X + suffS12Y)^2 / ((suffS1X + suffS1Y) * (suffS2X + suffS2Y)))` converges
in distribution to `chiSquaredMeasure 1` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem tendstoInDistribution_mixCorrSq_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (y : ℝ) {n m : ℕ → ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        ((n k : ℝ) + m k) * ((suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) ^ 2 /
          ((suffS1X ω.1 (n k) + suffS1Y ω.2 (m k)) * (suffS2X ω.1 (n k) + suffS2Y y (m k)))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  let P := mixProductLaw .S3 0 τ₁Sq τ₂Sq y
  let σSq : ℝ := τ₁Sq * (η * τ₂Sq + (1 - η) * y ^ 2)
  have hσSq_pos : 0 < σSq := mul_pos hτ₁ (add_pos_of_pos_of_nonneg (mul_pos hη₀ hτ₂)
    (mul_nonneg (sub_nonneg.mpr hη₁) (sq_nonneg y)))
  have hsq := tendstoInDistribution_sq_chiSquaredOne
    (tendstoInDistribution_mixCross_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη)
  let d : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) → ℝ := fun k ω ↦
    ((suffS1X ω.1 (n k) + suffS1Y ω.2 (m k)) / ((n k : ℝ) + m k)) *
      ((suffS2X ω.1 (n k) + suffS2Y y (m k)) / ((n k : ℝ) + m k)) / σSq
  have hd_meas (k : ℕ) : AEMeasurable (d k) P :=
    ((((((measurable_suffS1X (n k)).comp measurable_fst).add
      ((measurable_suffS1Y (m k)).comp measurable_snd)).div_const _).mul
      ((((measurable_suffS2X (n k)).comp measurable_fst).add measurable_const).div_const
        _)).div_const _).aemeasurable
  have h1mη_lim : Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 (1 - η)) := by
    refine (tendsto_const_nhds.sub hη).congr' ((hn.eventually_gt_atTop 0).mono fun k hnk ↦ ?_)
    have hnk' : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hN : (n k : ℝ) + m k ≠ 0 := by positivity
    field_simp [hN]; ring
  have hd_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ d k ω) atTop (𝓝 1) := by
    filter_upwards [ae_tendsto_mixSuffStats .S3 0 hτ₁.le hτ₂.le y hn hm]
      with ω ⟨h1X, h2X, _, h1Y, h2Y, _⟩
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte, add_zero] at h1X h2X h1Y
    have hs1 : Tendsto (fun k ↦ (suffS1X ω.1 (n k) + suffS1Y ω.2 (m k)) / ((n k : ℝ) + m k))
        atTop (𝓝 τ₁Sq) := by
      have h := (hη.mul h1X).add (h1mη_lim.mul h1Y)
      rw [show η * τ₁Sq + (1 - η) * τ₁Sq = τ₁Sq by ring] at h
      refine h.congr' (((hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)).mono
        fun k ⟨hk1, hk2⟩ ↦ ?_)
      have h1' : (0 : ℝ) < n k := Nat.cast_pos.mpr hk1
      have h2' : (0 : ℝ) < m k := Nat.cast_pos.mpr hk2
      have hN : (n k : ℝ) + m k ≠ 0 := by positivity
      field_simp [h1'.ne', h2'.ne', hN]
    have hs2 : Tendsto (fun k ↦ (suffS2X ω.1 (n k) + suffS2Y y (m k)) / ((n k : ℝ) + m k))
        atTop (𝓝 (η * τ₂Sq + (1 - η) * y ^ 2)) := by
      refine ((hη.mul h2X).add (h1mη_lim.mul h2Y)).congr'
        (((hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
      have h1' : (0 : ℝ) < n k := Nat.cast_pos.mpr hk1
      have h2' : (0 : ℝ) < m k := Nat.cast_pos.mpr hk2
      have hN : (n k : ℝ) + m k ≠ 0 := by positivity
      field_simp [h1'.ne', h2'.ne', hN]
    simpa [d, σSq, div_self hσSq_pos.ne'] using (hs1.mul hs2).div_const σSq
  have hdiv := hsq.div_of_tendsto_measure_abs_sub_ge one_ne_zero hd_meas
    (tendsto_measureReal_abs_sub_ge_of_ae_tendsto hd_meas hd_ae)
  have hdiv' : TendstoInDistribution
      (fun k ω ↦
        ((√((n k : ℝ) + m k))⁻¹ * (suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) / √σSq) ^ 2
          / d k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 1) := by
    dsimp only [P, σSq]
    simpa only [div_one] using hdiv
  have hY_meas (k : ℕ) : AEMeasurable
      (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ) ↦
        ((n k : ℝ) + m k) * ((suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) ^ 2 /
          ((suffS1X ω.1 (n k) + suffS1Y ω.2 (m k)) * (suffS2X ω.1 (n k) + suffS2Y y (m k))))) P :=
    (((((((measurable_suffS12X (n k)).comp measurable_fst).add
      ((measurable_suffS12Y y (m k)).comp measurable_snd)).pow_const 2).div
      ((((measurable_suffS1X (n k)).comp measurable_fst).add
        ((measurable_suffS1Y (m k)).comp measurable_snd)).mul
        (((measurable_suffS2X (n k)).comp measurable_fst).add measurable_const))).const_mul
          _)).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae hdiv' hY_meas
    (Eventually.of_forall fun ω ↦ ?_)
  filter_upwards [hn.eventually_gt_atTop 0] with k hnk
  have hnk' : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hNk : (0 : ℝ) < (n k : ℝ) + m k := by positivity
  rcases eq_or_ne
      ((suffS1X ω.1 (n k) + suffS1Y ω.2 (m k)) * (suffS2X ω.1 (n k) + suffS2Y y (m k))) 0
    with h0 | hne
  · have h12 : suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k) = 0 := sq_eq_zero_iff.mp
      (le_antisymm ((suffS12_add_sq_le ω.1 (n k) ω.2 y (m k)).trans_eq h0) (sq_nonneg _))
    simp [d, h12]
  · dsimp only [d]
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hNk.le, Real.sq_sqrt hσSq_pos.le]
    field_simp [hNk.ne', hσSq_pos.ne', hne]

/-- **Mixed-data log-correlation $\chi_1^2$ limit under `S3`** (Appendix F, line 1099):
`-(n_k + m_k) * Real.log (1 - (suffS12X + suffS12Y)^2 / ((suffS1X + suffS1Y)*(suffS2X + suffS2Y)))`
converges in distribution to `chiSquaredMeasure 1` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y` for all
`y : ℝ` and `0 < η ≤ 1`. -/
theorem tendstoInDistribution_neg_mul_log_one_sub_mixCorrSq_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        -((n k : ℝ) + m k) * Real.log
          (1 - (suffS12X ω.1 (n k) + suffS12Y ω.2 y (m k)) ^ 2 /
            ((suffS1X ω.1 (n k) + suffS1Y ω.2 (m k)) * (suffS2X ω.1 (n k) + suffS2Y y (m k)))))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  have ha : Tendsto (fun k ↦ (n k : ℝ) + m k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (Nat.cast_nonneg (m k)))
      (tendsto_natCast_atTop_atTop.comp hn)
  refine tendstoInDistribution_neg_mul_log_one_sub ha
    (fun k ω ↦ div_nonneg (sq_nonneg _) (mul_nonneg
      (add_nonneg (suffS1X_nonneg ω.1 (n k)) (suffS1Y_nonneg ω.2 (m k)))
      (add_nonneg (suffS2X_nonneg ω.1 (n k)) (suffS2Y_nonneg y (m k)))))
    (fun k ↦ (((((measurable_suffS12X (n k)).comp measurable_fst).add
      ((measurable_suffS12Y y (m k)).comp measurable_snd)).pow_const 2).div
      ((((measurable_suffS1X (n k)).comp measurable_fst).add
        ((measurable_suffS1Y (m k)).comp measurable_snd)).mul
        (((measurable_suffS2X (n k)).comp measurable_fst).add measurable_const))).aemeasurable)
    (tendstoInDistribution_mixCorrSq_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη)

/-- **Mixed-data Wilks likelihood-ratio $\chi_1^2$ limit (`S1` vs `S3` under `S3`)**:
twice the maximized mixed log-likelihood difference
`2 * (mixLogLik .S1 (mixMLE1 ...) - mixLogLik .S3 0 (mixMLE3 ...))` converges in distribution to
`chiSquaredMeasure 1` under `mixProductLaw .S3 0 τ₁Sq τ₂Sq y` for all `y : ℝ` and `0 < η ≤ 1`. -/
theorem tendstoInDistribution_two_mul_mixLogLik_S1_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    TendstoInDistribution
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        2 * (mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
            (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ mixProductLaw .S3 0 τ₁Sq τ₂Sq y) (chiSquaredMeasure 1) := by
  let Ω := (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)
  have mfst : Measurable (Prod.fst : Ω → ℕ → EuclideanSpace ℝ (Fin 2)) := measurable_fst
  have msnd : Measurable (Prod.snd : Ω → ℕ → ℝ) := measurable_snd
  have hmeas (k : ℕ) : AEMeasurable
      (fun ω : Ω ↦
        2 * (mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
            (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
    simp only [mixMLE1_def, mixMLE3_def]
    have hm1X := (measurable_suffS1X (n k)).comp mfst
    have hm2X := (measurable_suffS2X (n k)).comp mfst
    have hm12X := (measurable_suffS12X (n k)).comp mfst
    have hm1Y := (measurable_suffS1Y (m k)).comp msnd
    have hm12Y := (measurable_suffS12Y y (m k)).comp msnd
    have hs1 := hm1X.add hm1Y
    have hs2 := hm2X.add (measurable_const (a := suffS2Y y (m k)))
    have hs12 := hm12X.add hm12Y
    have hL1 := measurable_mixLogLik_comp .S1 y (n k) (m k) (hs12.div hs2)
      (((hs1.mul hs2).sub (hs12.pow_const 2)).div (hs2.const_mul ((n k : ℝ) + m k)))
      (hm2X.div_const (n k : ℝ))
      (fun i ↦ (measurable_pi_apply i).comp mfst)
      (fun j ↦ (measurable_pi_apply j).comp msnd)
    have hL3 := measurable_mixLogLik_comp .S3 y (n k) (m k) (measurable_const (a := (0 : ℝ)))
      (hs1.div_const ((n k : ℝ) + m k)) (hm2X.div_const (n k : ℝ))
      (fun i ↦ (measurable_pi_apply i).comp mfst)
      (fun j ↦ (measurable_pi_apply j).comp msnd)
    exact ((hL1.sub hL3).const_mul 2).aemeasurable
  refine TendstoInDistribution.of_eventually_eq_ae
    (tendstoInDistribution_neg_mul_log_one_sub_mixCorrSq_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm hη) hmeas ?_
  rw [mixProductLaw_def]
  have hobs := (measurePreserving_fst (μ := obsProductLaw .S3 0 τ₁Sq τ₂Sq)
    (ν := intProductLaw .S3 0 τ₁Sq y)).quasiMeasurePreserving.ae
      (ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂)
  filter_upwards [hobs] with ω hω
  filter_upwards [hn.eventually hω, hn.eventually_gt_atTop 0] with k hdet hnk
  rw [mixLogLik_S1_sub_S3_at_MLE hnk hdet]; ring

/-- Exponential of the maximized mixed `S1`-vs-`S3` log-likelihood ratio is `O_p(1)` under
`mixProductLaw .S3 0 τ₁Sq τ₂Sq y`. -/
theorem boundedInProbability_exp_mixLogLik_S1_sub_S3_S3 {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    BoundedInProbability
      (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
        Real.exp (mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
            (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))
      (mixProductLaw .S3 0 τ₁Sq τ₂Sq y) := by
  have hexp := (tendstoInDistribution_two_mul_mixLogLik_S1_sub_S3_S3 hτ₁ hτ₂ y hη₀ hη₁ hn hm
    hη).continuous_comp (g := fun z : ℝ ↦ Real.exp (z / 2)) (by fun_prop)
  have heq : (fun k (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) ↦
      (fun z : ℝ ↦ Real.exp (z / 2))
        (2 * (mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
            (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
            y ω.1 (n k) ω.2 (m k) -
          mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
            y ω.1 (n k) ω.2 (m k)))) =
      fun k ω ↦ Real.exp (mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
          (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
          y ω.1 (n k) ω.2 (m k) -
        mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1 (mixMLE3 ω.1 (n k) ω.2 (m k)).2
          y ω.1 (n k) ω.2 (m k)) := by
    ext k ω; dsimp only; congr 1; ring
  simpa only [Function.comp_def, heq] using TendstoInDistribution.boundedInProbability hexp

end Papers.arxiv_2603_26460

end
