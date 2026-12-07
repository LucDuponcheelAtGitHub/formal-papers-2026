module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.RestrictedTwoSource

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Two-Source Adaptive Estimator, Three-Regime MSE Bound, and Adaptation Cost

Formalizes the two-source adaptive estimator, three-regime expected
squared error bound, and polylogarithmic adaptation-cost
bound on `repairedStructuredTwoSourceClass`
(`adapt-temp.tex:428-529`, `restricted-config-prev.tex:150-269, 660-756`, standard Lean axioms).

## Main declarations

- `twoSourceProj`, `measurable_twoSourceProj`, `twoSourceCandidate`,
  `measurable_twoSourceCandidate`, `restrictedTwoSourceEstimator`,
  `measurable_restrictedTwoSourceEstimator`
- `twoSourceCandidate_sub_target_norm_le`, `restrictedTwoSourceEstimator_sub_target_norm_le`,
  `integrable_norm_sub_sq_restrictedTwoSourceEstimator`
- `restrictedTwoSourceMseConst`, `restrictedTwoSourceMseConst_pos`,
  `restrictedTwoSourceEstimator_mse_le`
- `restrictedTwoSourceCostConst`, `restrictedTwoSourceCostConst_pos`,
  `restrictedTwoSourceEstimator_adaptationCost_le`,
  `repairedStructuredTwoSourceClass_intrinsicCost_le`, `restrictedTwoSource_gaussian_witness`

## Source correspondence

- `JMLR-sections/adapt-temp.tex` (`arXiv:2605.09471v1`):
  - Eq. (3.4): `twoSourceProj`, `twoSourceCandidate`,
    `restrictedTwoSourceEstimator`.
  - Lemma 7: `restrictedTwoSourceCostConst`,
    `restrictedTwoSourceEstimator_adaptationCost_le`,
    `repairedStructuredTwoSourceClass_intrinsicCost_le`.
- `JMLR-supp/restricted-config-prev.tex` (`arXiv:2605.09471v1`):
  - Lemma 30 (`660–756`): `restrictedTwoSourceMseConst`,
    `restrictedTwoSourceEstimator_mse_le`.
  - Proof of Lemma 7 (`150–269`):
    `restrictedTwoSourceEstimator_adaptationCost_le`.

## Formalization notes

See `RestrictedTwoSource` and `RestrictedTwoSourceDefs` for the calibrated threshold (`10 C²`)
and repaired class `repairedStructuredTwoSourceClass`. In Case 2 (`h 0 ≤ h 1`) of
Lemma 7, when `ν₂ ≤ ν₁`, `restrictedTwoSourceEstimator`
incurs bias `≤ ν₁ ≤ h 0` directly on both branches without invoking the `K_sq` relaxation of
`bias_bounds_calibrated` Case 2, avoiding the invalid `K_sq ≤ O(h 0 ^ 2 * log n)` comparison.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Two-Source Candidate Projections, Estimator, and Anchor Bounds -/

section EstimatorAndAnchor

/-- Projection `(ω 0, ω k.succ)` pairing the target estimator with source `k ∈ Fin 2`. -/
def twoSourceProj {d : ℕ} (k : Fin 2) (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    Fin 2 → EuclideanSpace ℝ (Fin d) :=
  ![ω 0, ω k.succ]

lemma twoSourceProj_def {d : ℕ} (k : Fin 2) (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    twoSourceProj k ω = ![ω 0, ω k.succ] := by rfl

@[simp, grind =]
theorem twoSourceProj_apply {d : ℕ} (k : Fin 2) (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    twoSourceProj k ω = ![ω 0, ω k.succ] := by rfl

/-- Measurability of `twoSourceProj`. -/
@[fun_prop]
theorem measurable_twoSourceProj {d : ℕ} (k : Fin 2) :
    Measurable (twoSourceProj (d := d) k) := by
  rw [funext (twoSourceProj_def k)]
  exact (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply k.succ).measurable

/-- Single-source intersection candidate estimator `\check θ_{k+1}` built from `(ω 0, ω k.succ)`
and sample sizes `![n₀, n_src]`. -/
def twoSourceCandidate (d n₀ n_src : ℕ) (τ Cτ δ : ℝ) (k : Fin 2)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  intersectionEstimator d 1 ![n₀, n_src] τ Cτ δ (twoSourceProj k ω)

lemma twoSourceCandidate_def (d n₀ n_src : ℕ) (τ Cτ δ : ℝ) (k : Fin 2)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    twoSourceCandidate d n₀ n_src τ Cτ δ k ω =
      intersectionEstimator d 1 ![n₀, n_src] τ Cτ δ (twoSourceProj k ω) := by rfl

@[simp, grind =]
theorem twoSourceCandidate_apply (d n₀ n_src : ℕ) (τ Cτ δ : ℝ) (k : Fin 2)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    twoSourceCandidate d n₀ n_src τ Cτ δ k ω =
      intersectionEstimator d 1 ![n₀, n_src] τ Cτ δ (twoSourceProj k ω) := by rfl

/-- Measurability of `twoSourceCandidate`. -/
@[fun_prop]
theorem measurable_twoSourceCandidate (d n₀ n_src : ℕ) (τ Cτ δ : ℝ) (k : Fin 2) :
    Measurable (twoSourceCandidate d n₀ n_src τ Cτ δ k) := by
  rw [funext (twoSourceCandidate_def d n₀ n_src τ Cτ δ k)]
  exact (measurable_intersectionEstimator d 1 ![n₀, n_src] τ Cτ δ).comp
    (measurable_twoSourceProj k)

/-- Calibrated two-source adaptive estimator `\widehat θ_0`: selects
`twoSourceCandidate ... 0 ω` when `twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ
(diffStatConcConst Cτ) δ`, and `twoSourceCandidate ... 1 ω` otherwise. -/
def restrictedTwoSourceEstimator (d n₀ n_src : ℕ) (τ Cτ δ : ℝ)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ (diffStatConcConst Cτ) δ
  then twoSourceCandidate d n₀ n_src τ Cτ δ 0 ω
  else twoSourceCandidate d n₀ n_src τ Cτ δ 1 ω

lemma restrictedTwoSourceEstimator_def (d n₀ n_src : ℕ) (τ Cτ δ : ℝ)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω =
      if twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ (diffStatConcConst Cτ) δ
      then twoSourceCandidate d n₀ n_src τ Cτ δ 0 ω
      else twoSourceCandidate d n₀ n_src τ Cτ δ 1 ω := by rfl

@[simp, grind =]
theorem restrictedTwoSourceEstimator_apply (d n₀ n_src : ℕ) (τ Cτ δ : ℝ)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω =
      if twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ (diffStatConcConst Cτ) δ
      then twoSourceCandidate d n₀ n_src τ Cτ δ 0 ω
      else twoSourceCandidate d n₀ n_src τ Cτ δ 1 ω := by rfl

/-- Measurability of `restrictedTwoSourceEstimator`. -/
@[fun_prop]
theorem measurable_restrictedTwoSourceEstimator (d n₀ n_src : ℕ) (τ Cτ δ : ℝ) :
    Measurable (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) := by
  rw [funext (restrictedTwoSourceEstimator_def d n₀ n_src τ Cτ δ)]
  exact Measurable.ite (measurableSet_le measurable_twoSourceDiffStat measurable_const)
    (measurable_twoSourceCandidate d n₀ n_src τ Cτ δ 0)
    (measurable_twoSourceCandidate d n₀ n_src τ Cτ δ 1)

/-- Deterministic pointwise anchor bound for `twoSourceCandidate`: every candidate lies within
`4 * intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 0` of the target estimator `ω 0` for all `ω`. -/
theorem twoSourceCandidate_sub_target_norm_le {d n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀) {τ : ℝ}
    (hτ : 0 ≤ τ) (Cτ δ : ℝ) (k : Fin 2) (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    ‖twoSourceCandidate d n₀ n_src τ Cτ δ k ω - ω 0‖ ≤
      4 * intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 0 := by
  let ω' := twoSourceProj k ω; let n : Fin 2 → ℕ := ![n₀, n_src]
  let tHat := intersectionIndex d 1 n τ Cτ δ ω'
  obtain ⟨θ_mid, hθ_mid⟩ := nonempty_iInter_intersectionBall_le_intersectionIndex n hτ Cτ δ ω'
  have hθ_tHat := Set.mem_iInter₂.mp hθ_mid tHat (Finset.mem_Iic.mpr le_rfl)
  have hθ_zero := Set.mem_iInter₂.mp hθ_mid 0 (Finset.mem_Iic.mpr (Fin.zero_le tHat))
  have hrad_le : intersectionRadius d 1 n τ Cτ δ tHat ≤ intersectionRadius d 1 n τ Cτ δ 0 :=
    intersectionRadius_antitone d 1 hn₀ hτ Cτ δ (Fin.zero_le tHat)
  have h0_eq : prefixEstimator n ω' 0 = ω 0 := by
    rw [prefixEstimator_zero (by simpa [n] using hn₀)]; simp [ω']
  rw [twoSourceCandidate_def, intersectionEstimator_def]
  change ‖prefixEstimator n ω' tHat - ω 0‖ ≤ 4 * intersectionRadius d 1 n τ Cτ δ 0
  rw [← h0_eq, ← sub_add_sub_cancel (prefixEstimator n ω' tHat) θ_mid (prefixEstimator n ω' 0)]
  have ht := (mem_intersectionBall_iff _ _ _ _ _ _ _).mp hθ_tHat
  have hz := (mem_intersectionBall_iff _ _ _ _ _ _ _).mp hθ_zero
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (prefixEstimator n ω' tHat) θ_mid]
  linarith [ht, hz, hrad_le]

/-- Deterministic pointwise anchor bound for `restrictedTwoSourceEstimator`: for every `ω`,
`‖restrictedTwoSourceEstimator ... ω - ω 0‖ ≤ 4 * intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 0`.
-/
theorem restrictedTwoSourceEstimator_sub_target_norm_le {d n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀) {τ : ℝ}
    (hτ : 0 ≤ τ) (Cτ δ : ℝ) (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - ω 0‖ ≤
      4 * intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 0 := by
  rw [restrictedTwoSourceEstimator_def]; split_ifs
  · exact twoSourceCandidate_sub_target_norm_le hn₀ hτ Cτ δ 0 ω
  · exact twoSourceCandidate_sub_target_norm_le hn₀ hτ Cτ δ 1 ω

private lemma norm_sub_pow_four_le_of_le {E : Type*} [NormedAddCommGroup E]
    {x y z : E} {r : ℝ} (hxy : ‖x - y‖ ≤ r) :
    ‖x - z‖ ^ 4 ≤ 8 * r ^ 4 + 8 * ‖y - z‖ ^ 4 := by
  have htri : ‖x - z‖ ≤ r + ‖y - z‖ :=
    (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add hxy le_rfl)
  set b : ℝ := ‖y - z‖
  have h1 : (r + b) ^ 2 ≤ 2 * (r ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (r - b)]
  have h2 : (r ^ 2 + b ^ 2) ^ 2 ≤ 2 * (r ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (r ^ 2 - b ^ 2)]
  have hp := pow_le_pow_left₀ (norm_nonneg _) htri 4
  rw [show (r + b) ^ 4 = ((r + b) ^ 2) ^ 2 by ring] at hp
  exact hp.trans ((pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (by linarith))

private lemma twoSource_moment_four_integrable {d n₀ n_src : ℕ} {h : Fin 2 → ℝ} {τ Cτ δ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    Integrable (fun ω ↦
        ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 4) P ∧
      Integrable (fun ω ↦
        ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hn₀ : 1 ≤ n₀ := by simpa using hP.2.2.2.1 0
  have h0_int4 : Integrable (fun ω ↦ ‖ω 0 - targetMean P‖ ^ 4) P := by
    simpa only [targetMean_def] using integrable_norm_sub_pow_four_of_mem_transferClass hP 0
  have hmeas_est := measurable_restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ
  have hint4 : Integrable
      (fun ω ↦ ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 4) P :=
    ((integrable_const _).add (h0_int4.const_mul 8)).mono'
      ((continuous_norm.pow 4).measurable.comp
        (hmeas_est.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_sub_pow_four_le_of_le
          (restrictedTwoSourceEstimator_sub_target_norm_le hn₀ hτ.le Cτ δ ω))
  have hint2 : Integrable
      (fun ω ↦ ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2) P :=
    (hint4.add (integrable_const 1)).mono'
      ((continuous_norm.pow 2).measurable.comp
        (hmeas_est.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        let u := ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖
        rw [Real.norm_of_nonneg (by positivity)]; change u ^ 2 ≤ u ^ 4 + 1
        nlinarith [sq_nonneg (u ^ 2 - 1)])
  exact ⟨hint4, hint2⟩

/-- Squared estimation error of `restrictedTwoSourceEstimator` is Bochner integrable under any
distribution `P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ`. -/
theorem integrable_norm_sub_sq_restrictedTwoSourceEstimator {d n₀ n_src : ℕ} {h : Fin 2 → ℝ}
    {τ Cτ δ : ℝ} {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    Integrable
      (fun ω ↦ ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2) P :=
  (twoSource_moment_four_integrable hP).2

private lemma twoSource_log_facts {n_src : ℕ} (hn_src : 2 ≤ n_src) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ 1 / 2 ∧ δ < 1 ∧ 1 / 2 ≤ Real.log n_src ∧
      Real.log (1 / δ) = 2 * Real.log n_src ∧ Real.log (2 / δ) ≤ 3 * Real.log n_src ∧
      0 ≤ Real.log (2 / δ) := by
  intro δ
  have hns_ge2 : (2 : ℝ) ≤ n_src := by exact_mod_cast hn_src
  have hns_pos : (0 : ℝ) < n_src := by linarith
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [inv_pow, one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith)
  have h1δ : Real.log (1 / δ) = 2 * Real.log n_src := by
    rw [show 1 / δ = (n_src : ℝ) ^ 2 by dsimp only [δ]; field_simp [hns_pos.ne'], Real.log_pow]
    norm_num
  have heq2 : 2 / δ = 2 * (n_src : ℝ) ^ 2 := by dsimp only [δ]; field_simp [hns_pos.ne']
  have h2δ : Real.log (2 / δ) ≤ 3 * Real.log n_src := by
    have h := Real.log_le_log (by positivity)
      (heq2.symm ▸ (by nlinarith : 2 * (n_src : ℝ) ^ 2 ≤ (n_src : ℝ) ^ 3))
    rw [Real.log_pow] at h; norm_num at h; exact h
  exact ⟨hδ0, hδ4, hδ4.trans (by norm_num), lt_of_le_of_lt hδ4 (by norm_num),
    log_div_ge_half_of_two_le hns_ge2, h1δ, h2δ, Real.log_nonneg (by rw [heq2]; nlinarith)⟩

private lemma twoSource_moment_four_bound {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    Real.sqrt (∫ ω, ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 4 ∂P) ≤
      55000 * (1 + 2 * Cτ) * (τ ^ 2 / (n₀ : ℝ)) * ((d : ℝ) + 3 * Real.log n_src) := by
  intro δ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  obtain ⟨_, _, _, _, _, _, hlog2_le, hlog2_nn⟩ := twoSource_log_facts hn_src
  let rad₀ := intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 0
  let D : ℝ := (1 + 2 * Cτ) * (τ ^ 2 / (n₀ : ℝ)) * ((d : ℝ) + 3 * Real.log n_src)
  have hrad_sq : rad₀ ^ 2 ≤ 1152 * D := by
    have hsum0 : ∑ j ∈ Finset.Iic (0 : Fin 2), (![n₀, n_src] j : ℝ) = (n₀ : ℝ) := by
      rw [show Finset.Iic (0 : Fin 2) = {0} by ext j; simp, Finset.sum_singleton]; simp
    have hsqrt_add : (Real.sqrt d + Real.sqrt (Real.log (2 / δ))) ^ 2 ≤
        2 * ((d : ℝ) + 3 * Real.log n_src) := by
      nlinarith [sq_nonneg (Real.sqrt d - Real.sqrt (Real.log (2 / δ))),
        Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hlog2_nn]
    dsimp only [rad₀, D]
    rw [intersectionRadius_def, intersectionCalibConst_def, rawConfidenceRadius_def, hsum0,
      Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by linarith), div_pow, Real.sq_sqrt hn0_pos.le]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 24 ^ 2 * (1 + 2 * Cτ))
      (by positivity : 0 ≤ τ ^ 2 / (n₀ : ℝ))]
  have hrad4 : 8 * (4 * rad₀) ^ 4 ≤ 2717908992 * D ^ 2 := by
    have h2 := pow_le_pow_left₀ (sq_nonneg _) (by linarith : (4 * rad₀) ^ 2 ≤ 18432 * D) 2
    linarith [show ((4 * rad₀) ^ 2) ^ 2 = (4 * rad₀) ^ 4 by ring]
  have h0_int4 : Integrable (fun ω ↦ ‖ω 0 - targetMean P‖ ^ 4) P := by
    simpa only [targetMean_def] using integrable_norm_sub_pow_four_of_mem_transferClass hP 0
  have h0_mom4 : 8 * ∫ ω, ‖ω 0 - targetMean P‖ ^ 4 ∂P ≤ 128 * D ^ 2 := by
    have hbase := integral_norm_sub_pow_four_le_of_mem_transferClass hP 0
    simp only [targetMean_def, Matrix.cons_val_zero] at hbase ⊢
    have hC_le : 2 * Cτ ≤ (1 + 2 * Cτ) ^ 2 := by nlinarith [sq_nonneg (2 * Cτ)]
    have hd2_le : (d : ℝ) ^ 2 ≤ ((d : ℝ) + 3 * Real.log n_src) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) 2
    have hmul : 128 * (2 * Cτ) * (τ ^ 2 / (n₀ : ℝ)) ^ 2 * (d : ℝ) ^ 2 ≤
        128 * (1 + 2 * Cτ) ^ 2 * (τ ^ 2 / (n₀ : ℝ)) ^ 2 *
          ((d : ℝ) + 3 * Real.log n_src) ^ 2 := by gcongr
    linarith [show 128 * (1 + 2 * Cτ) ^ 2 * (τ ^ 2 / (n₀ : ℝ)) ^ 2 *
      ((d : ℝ) + 3 * Real.log n_src) ^ 2 = 128 * D ^ 2 by dsimp only [D]; ring]
  have hmom4 : ∫ ω, ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 4 ∂P ≤
      (55000 * D) ^ 2 := by
    have hm := integral_mono (twoSource_moment_four_integrable (δ := δ) hP).1
      ((integrable_const _).add (h0_int4.const_mul 8)) fun ω ↦ norm_sub_pow_four_le_of_le
        (restrictedTwoSourceEstimator_sub_target_norm_le hn₀ hτ.le Cτ δ ω)
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const _) (h0_int4.const_mul 8), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hm
    nlinarith [sq_nonneg D]
  exact (Real.sqrt_le_sqrt hmom4).trans_eq
    ((Real.sqrt_sq (by positivity)).trans (by dsimp [D]; ring))

end EstimatorAndAnchor

/-! ### 2. Projection Pushforward API and Regime-1 Concentration Helper -/

section ConcentrationHelpers

private lemma twoSourceProj_map_properties {d n₀ n_src : ℕ} {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) (k : Fin 2) :
    let Q := P.map (twoSourceProj k)
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ ∫ ω, ω i ∂P
    let θ' : Fin 2 → EuclideanSpace ℝ (Fin d) := ![θ 0, θ k.succ]
    IsProbabilityMeasure Q ∧
      iIndepFun (fun j (ω' : Fin 2 → EuclideanSpace ℝ (Fin d)) ↦ ω' j) Q ∧
      (∀ j, Integrable (fun ω' ↦ ω' j) Q) ∧ (∀ j, ∫ ω', ω' j ∂Q = θ' j) ∧
      ∀ (j : Fin 2) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
        HasCenteredSubgaussianTail (fun ω' ↦ ⟪a, ω' j - ∫ ω'', ω'' j ∂Q⟫_ℝ) Cτ
          (τ / Real.sqrt (![n₀, n_src] j : ℝ)) Q := by
  intro Q θ θ'
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have _ : IsProbabilityMeasure Q := ⟨by
    rw [Measure.map_apply (measurable_twoSourceProj k) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let idx : Fin 2 → Fin 3 := ![0, k.succ]
  have hidx_inj : Function.Injective idx := by
    fin_cases k <;> intro a b hab <;> revert hab <;> fin_cases a <;> fin_cases b <;> decide
  have htwo : ∀ (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) (j : Fin 2),
      twoSourceProj k ω j = ω (idx j) := fun ω j ↦ by fin_cases j <;> simp [idx]
  have hn_eq : ∀ j : Fin 2, ![n₀, n_src] j = ![n₀, n_src, n_src] (idx j) := fun j ↦ by
    fin_cases j; · rfl
    · fin_cases k <;> rfl
  have hθ_eq : ∀ j : Fin 2, θ' j = θ (idx j) := fun j ↦ by fin_cases j <;> simp [θ', idx]
  have hindep_Q : iIndepFun (fun j (ω' : Fin 2 → EuclideanSpace ℝ (Fin d)) ↦ ω' j) Q := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
    rw [Measure.map_apply (measurable_twoSourceProj k)
        (Finset.measurableSet_biInter s fun j hj ↦ (measurable_pi_apply j) (hsets j hj)),
      show twoSourceProj k ⁻¹' (⋂ j ∈ s, (fun ω' : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ ω' j) ⁻¹'
        sets j) = ⋂ j ∈ s, (fun ω ↦ ω (idx j)) ⁻¹' sets j from by
        ext ω; simp only [Set.mem_preimage, Set.mem_iInter, htwo],
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        ((iIndepFun_of_mem_transferClass hP).precomp hidx_inj)) s hsets]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Measure.map_apply (measurable_twoSourceProj k) ((measurable_pi_apply j) (hsets j hj)),
      show twoSourceProj k ⁻¹' ((fun ω' : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ ω' j) ⁻¹' sets j) =
        (fun ω ↦ ω (idx j)) ⁻¹' sets j from by ext ω; simp only [Set.mem_preimage, htwo]]
  have hint_Q : ∀ j : Fin 2, Integrable (fun ω' ↦ ω' j) Q := fun j ↦ by
    rw [integrable_map_measure (measurable_pi_apply j).aestronglyMeasurable
      (measurable_twoSourceProj k).aemeasurable,
      show (fun ω' : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ ω' j) ∘ twoSourceProj k =
        fun ω ↦ ω (idx j) from funext fun ω ↦ htwo ω j]
    exact integrable_coord_of_mem_transferClass hP (idx j)
  have hmean_Q : ∀ j : Fin 2, ∫ ω', ω' j ∂Q = θ' j := fun j ↦ by
    rw [integral_map (measurable_twoSourceProj k).aemeasurable
      (measurable_pi_apply j).aestronglyMeasurable,
      show (fun ω ↦ twoSourceProj k ω j) = fun ω ↦ ω (idx j) from funext fun ω ↦ htwo ω j,
      hθ_eq j]
  have htail_Q : ∀ (j : Fin 2) (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω' ↦ ⟪a, ω' j - ∫ ω'', ω'' j ∂Q⟫_ℝ) Cτ
        (τ / Real.sqrt (![n₀, n_src] j : ℝ)) Q := fun j a ha ↦ by
    have htail_orig := hasCenteredSubgaussianTail_inner_of_mem_transferClass hP (idx j) ha
    rw [hmean_Q j, hθ_eq j, show τ / Real.sqrt (![n₀, n_src] j : ℝ) =
      τ / Real.sqrt (![n₀, n_src, n_src] (idx j) : ℝ) by rw [hn_eq j]]
    have hmeas_fn : Measurable (fun ω' : Fin 2 → EuclideanSpace ℝ (Fin d) ↦
        ⟪a, ω' j - θ (idx j)⟫_ℝ) := by fun_prop
    refine ⟨hCτ, htail_orig.pos_scale, hmeas_fn.aestronglyMeasurable, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [integral_map (measurable_twoSourceProj k).aemeasurable hmeas_fn.aestronglyMeasurable,
        show (fun ω ↦ ⟪a, twoSourceProj k ω j - θ (idx j)⟫_ℝ) =
          fun ω ↦ ⟪a, ω (idx j) - ∫ ω', ω' (idx j) ∂P⟫_ℝ from
          funext fun ω ↦ by rw [htwo ω j]]
      exact htail_orig.integral_eq_zero
    · dsimp only
      rw [map_measureReal_apply (measurable_twoSourceProj k)
          (measurableSet_lt measurable_const hmeas_fn),
        show twoSourceProj k ⁻¹' {ω' | t < ⟪a, ω' j - θ (idx j)⟫_ℝ} =
          {ω | t < ⟪a, ω (idx j) - ∫ ω', ω' (idx j) ∂P⟫_ℝ} from by
            ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, htwo ω j, θ]]
      exact htail_orig.measureReal_gt_le ht
    · dsimp only
      rw [map_measureReal_apply (measurable_twoSourceProj k)
          (measurableSet_lt measurable_const
            (show Measurable (fun ω' : Fin 2 → EuclideanSpace ℝ (Fin d) ↦
              -⟪a, ω' j - θ (idx j)⟫_ℝ) from hmeas_fn.neg)),
        show twoSourceProj k ⁻¹' {ω' | t < -⟪a, ω' j - θ (idx j)⟫_ℝ} =
          {ω | t < -⟪a, ω (idx j) - ∫ ω', ω' (idx j) ∂P⟫_ℝ} from by
            ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, htwo ω j, θ]]
      exact htail_orig.measureReal_neg_gt_le ht
  exact ⟨‹_›, hindep_Q, hint_Q, hmean_Q, htail_Q⟩

private lemma twoSourceCandidate_highProb_le {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) (k : Fin 2) :
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ ∫ ω, ω i ∂P
    let ν := ‖θ k.succ - θ 0‖
    P.real {ω | 172804 * (1 + 2 * Cτ) *
        min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν ^ 2) *
        Real.log (2 / δ) < ‖twoSourceCandidate d n₀ n_src τ Cτ δ k ω - θ 0‖ ^ 2} ≤ δ := by
  intro θ ν
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hn_all : ∀ j : Fin 2, 1 ≤ ![n₀, n_src] j := fun j ↦ by fin_cases j <;> assumption
  obtain ⟨hprob_Q, hindep_Q, hint_Q, hmean_Q, htail_Q⟩ := twoSourceProj_map_properties hP k
  let Q := P.map (twoSourceProj k); let b : Fin 2 → ℝ := ![0, ν]
  have hb_mono : Monotone b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, ν] at hij ⊢
  have hcore := intersectionEstimator_highProb_le_core hd hn_all hτ hCτ hδ0 hδ1
    (by rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hδ0]; linarith)
    hindep_Q hint_Q htail_Q (θ 0) (by simp [b]) hb_mono
    (fun j ↦ by rw [hmean_Q j]; fin_cases j <;> simp [b, ν, θ])
  have hinf_le : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun r ↦ max (b r ^ 2) ((d : ℝ) * τ ^ 2 / ∑ j ∈ Finset.Iic r, (![n₀, n_src] j : ℝ))) ≤
        min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν ^ 2) := by
    refine le_min ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_)
      ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans ?_)
    · rw [show Finset.Iic (0 : Fin 2) = {0} by ext j; simp, Finset.sum_singleton]
      simp only [b, Matrix.cons_val_zero, zero_pow two_ne_zero]
      exact max_le (by positivity) le_rfl
    · have hsum1 :
          ∑ j ∈ Finset.Iic (1 : Fin 2), (![n₀, n_src] j : ℝ) = (n₀ : ℝ) + (n_src : ℝ) := by
        rw [show Finset.Iic (1 : Fin 2) = Finset.univ by ext j; fin_cases j <;> simp,
          Fin.sum_univ_two]; simp
      have hdiv : (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (n_src : ℝ)) ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn_src : (0 : ℝ) < n_src)
          (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
      rw [hsum1]; simp only [b, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact max_le (le_add_of_nonneg_left (by positivity))
        (hdiv.trans (le_add_of_nonneg_right (sq_nonneg ν)))
  let R : ℝ := 172804 * (1 + 2 * Cτ) *
    min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν ^ 2) * Real.log (2 / δ)
  have hR_ge : 172804 * (1 + 2 * Cτ) * ((Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun r ↦ max (b r ^ 2) ((d : ℝ) * τ ^ 2 / ∑ j ∈ Finset.Iic r, (![n₀, n_src] j : ℝ)))) *
      Real.log (((1 : ℕ) + 1 : ℝ) / δ) ≤ R := by
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    dsimp only [R]; rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num]; gcongr
  let S_Q : Set (Fin 2 → EuclideanSpace ℝ (Fin d)) :=
    {ω' | R < ‖intersectionEstimator d 1 ![n₀, n_src] τ Cτ δ ω' - θ 0‖ ^ 2}
  have hS_meas : MeasurableSet S_Q := measurableSet_lt measurable_const
    ((continuous_norm.pow 2).measurable.comp
      ((measurable_intersectionEstimator d 1 ![n₀, n_src] τ Cτ δ).sub measurable_const))
  have hQ_real : Q.real S_Q ≤ δ :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Q _) hδ0.le).mp
      ((measure_mono fun ω' hω' ↦ hR_ge.trans_lt hω').trans hcore)
  rwa [← show twoSourceProj k ⁻¹' S_Q =
      {ω | R < ‖twoSourceCandidate d n₀ n_src τ Cτ δ k ω - θ 0‖ ^ 2} from by ext ω; simp [S_Q],
    ← map_measureReal_apply (measurable_twoSourceProj k) hS_meas]

private lemma twoSource_prefix_concentration_sq {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) (k r : Fin 2) :
    P.real {ω | intersectionRadius d 1 ![n₀, n_src] τ Cτ δ r <
        ‖prefixEstimator ![n₀, n_src] (twoSourceProj k ω) r -
          ∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') r ∂P‖} ≤ (δ / 2) ^ 2 := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hn : ∀ j : Fin 2, 1 ≤ ![n₀, n_src] j := fun j ↦ by fin_cases j <;> assumption
  obtain ⟨hprob_Q, hindep_Q, hint_Q, _, htail_Q⟩ := twoSourceProj_map_properties hP k
  let Q := P.map (twoSourceProj k); let n : Fin 2 → ℕ := ![n₀, n_src]
  have hmean_eq : ∫ ω', prefixEstimator n (twoSourceProj k ω') r ∂P =
      ∫ ω'', prefixEstimator n ω'' r ∂Q :=
    (integral_map (μ := P) (φ := twoSourceProj k) (f := fun ω'' ↦ prefixEstimator n ω'' r)
      (measurable_twoSourceProj k).aemeasurable
      (continuous_prefixEstimator n r).measurable.aestronglyMeasurable).symm
  let S_Q : Set (Fin 2 → EuclideanSpace ℝ (Fin d)) := {ω' | intersectionRadius d 1 n τ Cτ δ r <
      ‖prefixEstimator n ω' r - ∫ ω'', prefixEstimator n ω'' r ∂Q‖}
  have hS_meas : MeasurableSet S_Q := measurableSet_lt measurable_const
    (continuous_norm.measurable.comp ((continuous_prefixEstimator n r).measurable.sub
      measurable_const))
  rw [← show twoSourceProj k ⁻¹' S_Q = {ω | intersectionRadius d 1 n τ Cτ δ r <
      ‖prefixEstimator n (twoSourceProj k ω) r -
        ∫ ω', prefixEstimator n (twoSourceProj k ω') r ∂P‖} from by
      ext ω; simp only [S_Q, Set.mem_preimage, Set.mem_ofPred_eq]; rw [hmean_eq],
    ← map_measureReal_apply (measurable_twoSourceProj k) hS_meas]
  let N_r : ℝ := ∑ j ∈ Finset.Iic r, (n j : ℝ)
  have hNr_pos : 0 < N_r := lt_of_lt_of_le (by exact_mod_cast hn 0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Iic.mpr (Fin.zero_le r)))
  let θ_mean : Fin 2 → EuclideanSpace ℝ (Fin d) := fun j ↦ ∫ ω'', ω'' j ∂Q
  have hmean_Q_eq : ∫ ω'', prefixEstimator n ω'' r ∂Q = prefixEstimator n θ_mean r := by
    simp_rw [prefixEstimator_def]
    rw [integral_smul, MeasureTheory.integral_finsetSum (Finset.Iic r)
      (f := fun j (a : Fin 2 → EuclideanSpace ℝ (Fin d)) ↦ (n j : ℝ) • a j)
      fun j _ ↦ (hint_Q j).smul (n j : ℝ)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦
      integral_smul (n j : ℝ) (fun ω'' : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ ω'' j)
  have hdiff_eq : ∀ ω', prefixEstimator n ω' r - ∫ ω'', prefixEstimator n ω'' r ∂Q =
      ∑ j ∈ Finset.Iic r, ((n j : ℝ) / N_r) • (ω' j - θ_mean j) := fun ω' ↦ by
    rw [hmean_Q_eq, prefixEstimator_def, prefixEstimator_def, ← smul_sub,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_smul, div_eq_inv_mul]
  let σ_r : ℝ := 6 * Real.sqrt (1 + 2 * Cτ) * τ / Real.sqrt N_r
  have hσ_pos : 0 < σ_r := by positivity
  have hσ_sq : σ_r ^ 2 = 36 * (1 + 2 * Cτ) * τ ^ 2 / N_r := by
    dsimp only [σ_r]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt hNr_pos.le]; ring
  have hdir : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      Q.real {ω' | t < ⟪a, prefixEstimator n ω' r - ∫ ω'', prefixEstimator n ω'' r ∂Q⟫_ℝ} ≤
        (1 : ℝ) * Real.exp (-t ^ 2 / (2 * σ_r ^ 2)) := fun a ha t ht ↦ by
    let c_j : Fin 2 → ℝ≥0 := fun j ↦ ⟨36 * (1 + 2 * Cτ) * τ ^ 2 / (n j : ℝ), by positivity⟩
    let w_j : Fin 2 → ℝ≥0 := fun j ↦ ⟨((n j : ℝ) / N_r) ^ 2, sq_nonneg _⟩
    have hY_mgf : ∀ j ∈ Finset.Iic r, HasSubgaussianMGF
        (fun ω' ↦ ((n j : ℝ) / N_r) * ⟪a, ω' j - θ_mean j⟫_ℝ) (w_j j * c_j j) Q := fun j _ ↦ by
      have hmgf := (htail_Q j a ha).hasSubgaussianMGF
      have hcj : ⟨18 * (1 + 2 * Cτ) * (2 * (τ / Real.sqrt (n j)) ^ 2), by positivity⟩ =
          c_j j := by
        apply NNReal.eq; have hnj_pos : (0 : ℝ) < n j := by exact_mod_cast hn j
        change 18 * (1 + 2 * Cτ) * (2 * (τ / Real.sqrt (n j)) ^ 2) =
          36 * (1 + 2 * Cτ) * τ ^ 2 / (n j : ℝ)
        rw [div_pow, Real.sq_sqrt hnj_pos.le]; field_simp [hnj_pos.ne']; ring
      rw [hcj] at hmgf; exact hmgf.const_mul ((n j : ℝ) / N_r)
    have hsum_mgf := HasSubgaussianMGF.sum_of_iIndepFun (hindep_Q.comp
      (fun j x ↦ ((n j : ℝ) / N_r) * ⟪a, x - θ_mean j⟫_ℝ) fun j ↦ by fun_prop) hY_mgf
    have hsum_eq : (fun ω' ↦ ∑ i ∈ Finset.Iic r, ((fun x ↦ ↑(n i) / N_r *
          ⟪a, x - θ_mean i⟫_ℝ) ∘ fun ω' ↦ ω' i) ω') =
        fun ω' ↦ ⟪a, prefixEstimator n ω' r - ∫ ω'', prefixEstimator n ω'' r ∂Q⟫_ℝ := by
      ext ω'; rw [hdiff_eq ω', inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [real_inner_smul_right]
    have hproxy_eq : ((∑ j ∈ Finset.Iic r, w_j j * c_j j : ℝ≥0) : ℝ) = σ_r ^ 2 := by
      push_cast
      have hterm : ∀ j ∈ Finset.Iic r,
          ((w_j j : ℝ) * (c_j j : ℝ)) = 36 * (1 + 2 * Cτ) * τ ^ 2 * (n j : ℝ) / N_r ^ 2 := by
        intro j _; have hnj_pos : (0 : ℝ) < n j := by exact_mod_cast hn j
        change ((n j : ℝ) / N_r) ^ 2 * (36 * (1 + 2 * Cτ) * τ ^ 2 / (n j : ℝ)) = _
        field_simp [hnj_pos.ne', hNr_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hσ_sq]
      change 36 * (1 + 2 * Cτ) * τ ^ 2 * N_r / N_r ^ 2 = _; field_simp [hNr_pos.ne']
    rw [hsum_eq] at hsum_mgf
    have htail_le := hsum_mgf.measure_ge_le ht.le; rw [hproxy_eq] at htail_le; rw [one_mul]
    exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω' ↦ hω'.le)
      (measure_ne_top Q _)).trans htail_le
  have hnorm := measureReal_norm_gt_le_euclideanSpace hd
    (Z := fun ω' ↦ prefixEstimator n ω' r - ∫ ω'', prefixEstimator n ω'' r ∂Q)
    zero_lt_one hdir (ε := 1 / 2) (by norm_num) (by norm_num)
    (intersectionRadius_pos hd hn hτ hCτ δ r)
  refine hnorm.trans ?_; rw [show (1 : ℝ) * (1 + 2 / (1 / 2 : ℝ)) ^ d = 5 ^ d by norm_num]
  let L : ℝ := Real.log (2 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hrad_sq :
      intersectionRadius d 1 n τ Cτ δ r ^ 2 = 16 * σ_r ^ 2 * (Real.sqrt d + Real.sqrt L) ^ 2 := by
    rw [intersectionRadius_def, intersectionCalibConst_def, rawConfidenceRadius_def,
      show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num,
      show 24 * Real.sqrt (1 + 2 * Cτ) * ((τ / Real.sqrt N_r) * (Real.sqrt d + Real.sqrt L)) =
        4 * σ_r * (Real.sqrt d + Real.sqrt L) by dsimp only [σ_r, N_r]; ring, mul_pow, mul_pow]
    norm_num
  have hexp_le : -(1 - 1 / 2 : ℝ) ^ 2 * intersectionRadius d 1 n τ Cτ δ r ^ 2 / (2 * σ_r ^ 2) ≤
      -2 * d - 2 * L := by
    rw [hrad_sq, show -(1 - 1 / 2 : ℝ) ^ 2 * (16 * σ_r ^ 2 * (Real.sqrt d + Real.sqrt L) ^ 2) /
        (2 * σ_r ^ 2) = -2 * (Real.sqrt d + Real.sqrt L) ^ 2 by field_simp [hσ_pos.ne']; ring]
    have hsq_ge : (d : ℝ) + L ≤ (Real.sqrt d + Real.sqrt L) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hL_pos.le]
      linarith [mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg L)]
    linarith
  have hpow_le : (5 : ℝ) ^ d * Real.exp (-2 * d) ≤ 1 := by
    have h5_e2 : (5 : ℝ) ≤ Real.exp 2 := (by norm_num : (5 : ℝ) ≤ (2.7 : ℝ) ^ 2).trans
      ((pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
        (2.7 : ℝ) ≤ Real.exp 1) 2).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    rw [show Real.exp (-2 * (d : ℝ)) = (Real.exp (-2 : ℝ)) ^ d by
      rw [← Real.exp_nat_mul]; congr 1; ring, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by rwa [Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos 2)])
  have hexp_L : Real.exp (-2 * L) = (δ / 2) ^ 2 := by
    rw [show Real.exp (-2 * L) = (Real.exp (-L)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h1 : 5 ^ d * Real.exp (-(1 - 1 / 2 : ℝ) ^ 2 *
        intersectionRadius d 1 n τ Cτ δ r ^ 2 / (2 * σ_r ^ 2)) ≤
      (5 ^ d * Real.exp (-2 * d)) * Real.exp (-2 * L) := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)).trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]; simp only [neg_mul]
  exact h1.trans (by rw [hexp_L]; nlinarith [sq_nonneg (δ / 2)])

private lemma twoSource_prefix1_eq {d n₀ n_src : ℕ} (k : Fin 2)
    (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 =
      ((n₀ : ℝ) + (n_src : ℝ))⁻¹ • ((n₀ : ℝ) • ω 0 + (n_src : ℝ) • ω k.succ) := by
  have hIic1 : Finset.Iic (1 : Fin 2) = Finset.univ := by ext j; fin_cases j <;> simp
  rw [prefixEstimator_def, hIic1, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private lemma twoSource_prefix1_mean_sub {d n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src)
    {h : Fin 2 → ℝ} {τ Cτ : ℝ} {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) (k : Fin 2) :
    (∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') 1 ∂P) - targetMean P =
      ((n_src : ℝ) / ((n₀ : ℝ) + (n_src : ℝ))) • ((∫ ω', ω' k.succ ∂P) - targetMean P) := by
  have hN1_pos : (0 : ℝ) < (n₀ : ℝ) + (n_src : ℝ) := by positivity
  have hfn : (fun ω' : Fin 3 → EuclideanSpace ℝ (Fin d) ↦
      prefixEstimator ![n₀, n_src] (twoSourceProj k ω') 1) = fun ω' ↦
      ((n₀ : ℝ) + (n_src : ℝ))⁻¹ • ((n₀ : ℝ) • ω' 0 + (n_src : ℝ) • ω' k.succ) :=
    funext (twoSource_prefix1_eq k)
  have h0 : Integrable (fun ω ↦ (n₀ : ℝ) • ω 0) P :=
    (integrable_coord_of_mem_transferClass hP 0).smul (n₀ : ℝ)
  have hk : Integrable (fun ω ↦ (n_src : ℝ) • ω k.succ) P :=
    (integrable_coord_of_mem_transferClass hP k.succ).smul (n_src : ℝ)
  rw [hfn, integral_smul, integral_add h0 hk, integral_smul, integral_smul, ← targetMean_def]
  have hw : (n₀ : ℝ) / ((n₀ : ℝ) + (n_src : ℝ)) + (n_src : ℝ) / ((n₀ : ℝ) + (n_src : ℝ)) = 1 := by
    field_simp [hN1_pos.ne']
  conv_lhs => rhs; rw [show targetMean P = ((n₀ : ℝ) / ((n₀ : ℝ) + (n_src : ℝ))) • targetMean P +
    ((n_src : ℝ) / ((n₀ : ℝ) + (n_src : ℝ))) • targetMean P by rw [← add_smul, hw, one_smul]]
  rw [smul_add, smul_smul, smul_smul, smul_sub]
  simp only [div_eq_inv_mul, mul_comm ((n₀ : ℝ) + (n_src : ℝ))⁻¹ _]; abel

private lemma twoSource_pooled_second_moment_le {d n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) (k : Fin 2)
    (hν : ‖(∫ ω, ω k.succ ∂P) - targetMean P‖ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ))) :
    Integrable (fun ω ↦ ‖prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 - targetMean P‖ ^ 2)
        P ∧
      ∫ ω, ‖prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 - targetMean P‖ ^ 2 ∂P ≤
        (8 * Cτ + 2) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  let N₁ : ℝ := (n₀ : ℝ) + (n_src : ℝ); have hN₁_pos : 0 < N₁ := by positivity
  let w₀ : ℝ := (n₀ : ℝ) / N₁; let w₁ : ℝ := (n_src : ℝ) / N₁
  have hw_sum : w₀ + w₁ = 1 := by dsimp [w₀, w₁, N₁]; field_simp [hN₁_pos.ne']
  let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ ∫ ω, ω i ∂P
  let Y₀ := fun ω : Fin 3 → EuclideanSpace ℝ (Fin d) ↦ ω 0 - θ 0
  let Y₁ := fun ω : Fin 3 → EuclideanSpace ℝ (Fin d) ↦ ω k.succ - θ k.succ
  let dev := fun ω ↦ w₀ • Y₀ ω + w₁ • Y₁ ω
  let b : EuclideanSpace ℝ (Fin d) := w₁ • (θ k.succ - θ 0)
  have hsub_eq : ∀ ω, prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 - targetMean P =
      dev ω + b := fun ω ↦ by
    rw [twoSource_prefix1_eq, targetMean_def]
    change N₁⁻¹ • ((n₀ : ℝ) • ω 0 + (n_src : ℝ) • ω k.succ) - θ 0 =
      w₀ • (ω 0 - θ 0) + w₁ • (ω k.succ - θ k.succ) + w₁ • (θ k.succ - θ 0)
    conv_lhs => rhs; rw [show θ 0 = w₀ • θ 0 + w₁ • θ 0 by rw [← add_smul, hw_sum, one_smul]]
    rw [smul_add, smul_smul, smul_smul]; simp only [w₀, w₁, div_eq_inv_mul, mul_comm N₁⁻¹ _,
      smul_sub]; abel
  have hY0_int2 := integrable_norm_sub_sq_of_mem_transferClass hP 0
  have hY1_int2 := integrable_norm_sub_sq_of_mem_transferClass hP k.succ
  have hcross_int : Integrable (fun ω ↦ ⟪Y₀ ω, Y₁ ω⟫_ℝ) P :=
    ((hY0_int2.add hY1_int2).div_const 2).mono' (continuous_inner.measurable.comp
      (((measurable_pi_apply 0).sub measurable_const).prodMk
        ((measurable_pi_apply k.succ).sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, Y₀, Y₁, θ]
        exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖Y₀ ω‖ - ‖Y₁ ω‖)]))
  have hdev_sq_eq : ∀ ω, ‖dev ω‖ ^ 2 =
      w₀ ^ 2 * ‖Y₀ ω‖ ^ 2 + w₁ ^ 2 * ‖Y₁ ω‖ ^ 2 + 2 * (w₀ * w₁) * ⟪Y₀ ω, Y₁ ω⟫_ℝ := fun ω ↦ by
    dsimp only [dev]; rw [norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right]; ring
  have hdev_sq_int : Integrable (fun ω ↦ ‖dev ω‖ ^ 2) P := by
    simp_rw [hdev_sq_eq]
    exact ((hY0_int2.const_mul _).add (hY1_int2.const_mul _)).add (hcross_int.const_mul _)
  have hpt_sq : ∀ ω, ‖prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 - targetMean P‖ ^ 2 ≤
      2 * ‖dev ω‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun ω ↦ by
    rw [hsub_eq ω]; have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (dev ω) b) 2
    nlinarith [sq_nonneg (‖dev ω‖ - ‖b‖)]
  have hint_tot : Integrable
      (fun ω ↦ ‖prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 - targetMean P‖ ^ 2) P :=
    ((hdev_sq_int.const_mul 2).add (integrable_const _)).mono'
      ((continuous_norm.pow 2).measurable.comp (((continuous_prefixEstimator ![n₀, n_src]
        1).measurable.comp (measurable_twoSourceProj k)).sub
          measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_sq ω)
  have hcross_zero : ∫ ω, ⟪Y₀ ω, Y₁ ω⟫_ℝ ∂P = 0 := by
    have hcoord : ∀ i : Fin d, Integrable (fun ω ↦
          ⟪EuclideanSpace.single i (1 : ℝ), Y₀ ω⟫_ℝ *
            ⟪EuclideanSpace.single i (1 : ℝ), Y₁ ω⟫_ℝ) P ∧
        ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), Y₀ ω⟫_ℝ *
          ⟪EuclideanSpace.single i (1 : ℝ), Y₁ ω⟫_ℝ ∂P = 0 := fun i ↦ by
      let e := EuclideanSpace.single i (1 : ℝ)
      have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 i
      have ht0 := hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 0 he
      have ht1 := hasCenteredSubgaussianTail_inner_of_mem_transferClass hP k.succ he
      refine ⟨((ht0.integrable_sq.add ht1.integrable_sq).div_const 2).mono'
        (((continuous_const.inner ((continuous_apply 0).sub continuous_const)).measurable).mul
          ((continuous_const.inner
            ((continuous_apply k.succ).sub continuous_const)).measurable)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hsq := sq_nonneg (|⟪e, Y₀ ω⟫_ℝ| - |⟪e, Y₁ ω⟫_ℝ|)
          have ha1 := sq_abs ⟪e, Y₀ ω⟫_ℝ; have ha2 := sq_abs ⟪e, Y₁ ω⟫_ℝ
          dsimp only [Pi.add_apply, Y₀, Y₁, θ] at hsq ha1 ha2 ⊢; nlinarith [hsq, ha1, ha2]), ?_⟩
      have hind : IndepFun (fun ω ↦ ⟪e, Y₀ ω⟫_ℝ) (fun ω ↦ ⟪e, Y₁ ω⟫_ℝ) P :=
        IndepFun.comp (φ := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪e, x - θ 0⟫_ℝ)
          (ψ := fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪e, y - θ k.succ⟫_ℝ)
          ((iIndepFun_of_mem_transferClass hP).indepFun (Fin.succ_ne_zero k).symm)
          (by fun_prop) (by fun_prop)
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
        ht0.aestronglyMeasurable ht1.aestronglyMeasurable, ht0.integral_eq_zero, zero_mul]
    simp_rw [show ∀ ω, ⟪Y₀ ω, Y₁ ω⟫_ℝ = ∑ i : Fin d,
        ⟪EuclideanSpace.single i (1 : ℝ), Y₀ ω⟫_ℝ *
          ⟪EuclideanSpace.single i (1 : ℝ), Y₁ ω⟫_ℝ from fun ω ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left, mul_comm]]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
    exact Finset.sum_eq_zero fun i _ ↦ (hcoord i).2
  have hdev_int_le : ∫ ω, ‖dev ω‖ ^ 2 ∂P ≤ 4 * Cτ * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) := by
    simp_rw [hdev_sq_eq]
    rw [integral_add (f := fun ω ↦ w₀ ^ 2 * ‖Y₀ ω‖ ^ 2 + w₁ ^ 2 * ‖Y₁ ω‖ ^ 2)
        (g := fun ω ↦ 2 * (w₀ * w₁) * ⟪Y₀ ω, Y₁ ω⟫_ℝ)
        ((hY0_int2.const_mul _).add (hY1_int2.const_mul _)) (hcross_int.const_mul _),
      integral_add (f := fun ω ↦ w₀ ^ 2 * ‖Y₀ ω‖ ^ 2) (g := fun ω ↦ w₁ ^ 2 * ‖Y₁ ω‖ ^ 2)
        (hY0_int2.const_mul _) (hY1_int2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hcross_zero, mul_zero, add_zero]
    have h0 := integral_norm_sub_sq_le_of_mem_transferClass hP 0
    simp only [Matrix.cons_val_zero] at h0
    have h1' : ∫ ω, ‖Y₁ ω‖ ^ 2 ∂P ≤ 4 * Cτ * d * τ ^ 2 / (n_src : ℝ) := by
      have hid : (![n₀, n_src, n_src] k.succ : ℕ) = n_src := by fin_cases k <;> rfl
      simpa only [hid] using integral_norm_sub_sq_le_of_mem_transferClass hP k.succ
    have hsum_w : w₀ ^ 2 * (4 * Cτ * d * τ ^ 2 / (n₀ : ℝ)) +
        w₁ ^ 2 * (4 * Cτ * d * τ ^ 2 / (n_src : ℝ)) = 4 * Cτ * ((d : ℝ) * τ ^ 2 / N₁) := by
      dsimp only [w₀, w₁]; field_simp [hn0_pos.ne', hns_pos.ne', hN₁_pos.ne']
      nlinarith [show (n₀ : ℝ) + (n_src : ℝ) = N₁ from rfl]
    exact ((add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h1' (sq_nonneg _))).trans_eq hsum_w).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hns_pos
        (by dsimp [N₁]; linarith)) (by positivity))
  have hb_sq_le : ‖b‖ ^ 2 ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ) := by
    have hnorm_b : ‖b‖ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) := by
      dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hN₁_pos).mpr (by dsimp [N₁]; linarith))
        (norm_nonneg _)).trans (by rw [one_mul]; simpa only [targetMean_def] using hν)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_b 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  refine ⟨hint_tot, ?_⟩
  have hm := integral_mono hint_tot ((hdev_sq_int.const_mul 2).add (integrable_const _)) hpt_sq
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (hdev_sq_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  linarith [hm, hdev_int_le, hb_sq_le]

private lemma setIntegral_sq_le_sqrt_measureReal_mul_sqrt_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {g : Ω → ℝ}
    (hg2_int : Integrable (fun ω ↦ g ω ^ 2) P) (hg4_int : Integrable (fun ω ↦ g ω ^ 4) P) :
    ∫ ω in E, g ω ^ 2 ∂P ≤ Real.sqrt (P.real E) * Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
  set p : ℝ := P.real E; set M : ℝ := ∫ ω, g ω ^ 4 ∂P
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hP0 : P E = 0 := by
      have hp' : (P E).toReal = 0 := hp0.symm
      rwa [ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P E)] at hp'
    rw [← integral_indicator hE, integral_congr_ae ((ae_iff.mpr (by simpa)).mono fun _ hω ↦
      Set.indicator_of_notMem hω _)]; simp [← hp0]
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hg4_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hg4_int).mp hM0.symm
    have hzero : (fun ω ↦ E.indicator (fun ω ↦ g ω ^ 2) ω) =ᵐ[P] fun _ ↦ 0 :=
      hg4_ae.mono fun ω hω ↦ by simp [(pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp hω]
    rw [← integral_indicator hE, integral_congr_ae hzero, integral_zero, ← hM0]; positivity
  let A : ℝ := Real.sqrt (M / p); have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos hM_pos hp_pos)
  have hpt : ∀ ω, E.indicator (fun ω ↦ g ω ^ 2) ω ≤
      E.indicator (fun _ ↦ A / 2) ω + (1 / (2 * A)) * g ω ^ 4 := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω]
      have hmul : 2 * A * g ω ^ 2 ≤ A ^ 2 + g ω ^ 4 := by nlinarith [sq_nonneg (A - g ω ^ 2)]
      exact (eq_div_of_mul_eq (by positivity : 2 * A ≠ 0) (by ring)).trans_le
        ((div_le_div_of_nonneg_right hmul (by positivity)).trans_eq
          (by field_simp [hA_pos.ne']))
    · simp only [Set.indicator_of_notMem hω, zero_add]; positivity
  have hmono : ∫ ω in E, g ω ^ 2 ∂P ≤ p * (A / 2) + (1 / (2 * A)) * M := by
    rw [← integral_indicator hE]
    refine (integral_mono (hg2_int.indicator hE)
      (((integrable_const (A / 2)).indicator hE).add (hg4_int.const_mul (1 / (2 * A))))
      hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (f := fun ω ↦ E.indicator (fun _ ↦ A / 2) ω)
      (g := fun ω ↦ (1 / (2 * A)) * g ω ^ 4)
      ((integrable_const (A / 2)).indicator hE) (hg4_int.const_mul (1 / (2 * A))),
      integral_indicator hE, setIntegral_const, smul_eq_mul, integral_const_mul]
  have hA_eq : p * (A / 2) + (1 / (2 * A)) * M = Real.sqrt p * Real.sqrt M := by
    have hA_sq : A ^ 2 = M / p := Real.sq_sqrt (div_nonneg hM_nn hp_nn)
    rw [show p * (A / 2) + (1 / (2 * A)) * M = (p * A ^ 2 + M) / (2 * A) by
        field_simp [hA_pos.ne'], hA_sq, mul_div_cancel₀ _ hp_pos.ne',
      show (M + M) / (2 * A) = Real.sqrt M ^ 2 / (Real.sqrt M / Real.sqrt p) by
        dsimp only [A]; rw [Real.sq_sqrt hM_nn, Real.sqrt_div hM_nn p]; ring]
    field_simp [(Real.sqrt_pos.mpr hM_pos).ne']
  exact hmono.trans_eq hA_eq

end ConcentrationHelpers

/-! ### 3. Three-Regime Expected Squared Error Bound -/

section MseBound

/-- Explicit MSE prefactor `C₁(Cτ) > 0` for Lemma 30 on
`restrictedTwoSourceEstimator`. -/
def restrictedTwoSourceMseConst (Cτ : ℝ) : ℝ :=
  20000000 * diffStatConcConst Cτ * (1 + 2 * Cτ)

lemma restrictedTwoSourceMseConst_def (Cτ : ℝ) :
    restrictedTwoSourceMseConst Cτ = 20000000 * diffStatConcConst Cτ * (1 + 2 * Cτ) := by rfl

@[simp, grind =]
theorem restrictedTwoSourceMseConst_apply (Cτ : ℝ) :
    restrictedTwoSourceMseConst Cτ = 20000000 * diffStatConcConst Cτ * (1 + 2 * Cτ) := by rfl

/-- Positivity of `restrictedTwoSourceMseConst Cτ` for `0 < Cτ`. -/
theorem restrictedTwoSourceMseConst_pos {Cτ : ℝ} (hCτ : 0 < Cτ) :
    0 < restrictedTwoSourceMseConst Cτ := by
  rw [restrictedTwoSourceMseConst_def]; have hC := diffStatConcConst_pos Cτ; positivity

private lemma twoSource_mse_le_of_highProb {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) {M : ℝ} (hM : 0 ≤ M)
    (hprob : let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
      P.real {ω | M < ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2} ≤
        3 * δ) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
      M + 550000 * (1 + 2 * Cτ) *
        min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) * Real.log n_src := by
  intro δ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0_ge1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hns_ge1 : (1 : ℝ) ≤ n_src := by exact_mod_cast (by omega : 1 ≤ n_src)
  have hlog_ge : 1 / 2 ≤ Real.log n_src := log_div_ge_half_of_two_le (by exact_mod_cast hn_src)
  obtain ⟨hint4, hint2⟩ := twoSource_moment_four_integrable (δ := δ) hP
  have hg_meas : Measurable (fun ω ↦
      ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖) :=
    continuous_norm.measurable.comp
      ((measurable_restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ).sub measurable_const)
  have hsqrt_p : Real.sqrt (P.real {ω | M <
      ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2}) ≤
      2 * (n_src : ℝ)⁻¹ :=
    (Real.sqrt_le_sqrt (hprob.trans (by linarith [sq_nonneg (n_src : ℝ)⁻¹] :
      3 * (n_src : ℝ)⁻¹ ^ 2 ≤ 4 * (n_src : ℝ)⁻¹ ^ 2))).trans_eq (by
      rw [show (4 : ℝ) * (n_src : ℝ)⁻¹ ^ 2 = (2 * (n_src : ℝ)⁻¹) ^ 2 by ring,
        Real.sqrt_sq (by positivity)])
  have hmom4 := twoSource_moment_four_bound hd hn₀ hn_src hP; dsimp only at hmom4
  have hdL : (d : ℝ) + 3 * Real.log n_src ≤ 5 * (d : ℝ) * Real.log n_src := by nlinarith
  have hrat : (n_src : ℝ)⁻¹ * ((τ ^ 2 / (n₀ : ℝ)) * ((d : ℝ) + 3 * Real.log n_src)) ≤
      5 * min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) * Real.log n_src := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5),
      min_mul_of_nonneg _ _ (by linarith : 0 ≤ Real.log n_src)]
    exact le_min ((mul_le_mul (inv_le_one_of_one_le₀ hns_ge1)
      (mul_le_mul_of_nonneg_left hdL (by positivity)) (by positivity) zero_le_one).trans_eq
      (by ring)) ((mul_le_mul_of_nonneg_left (mul_le_mul (div_le_self (sq_nonneg τ) hn0_ge1) hdL
      (by positivity) (sq_nonneg τ)) (by positivity)).trans_eq (by ring))
  have hcs : Real.sqrt (P.real {ω | M <
        ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2}) *
      Real.sqrt (∫ ω, ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 4 ∂P) ≤
      550000 * (1 + 2 * Cτ) *
        min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) * Real.log n_src :=
    (((mul_le_mul hsqrt_p hmom4 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring) :
      _ ≤ 110000 * (1 + 2 * Cτ) *
        ((n_src : ℝ)⁻¹ * ((τ ^ 2 / (n₀ : ℝ)) * ((d : ℝ) + 3 * Real.log n_src)))).trans
      (mul_le_mul_of_nonneg_left hrat (by positivity))).trans_eq (by ring)
  rw [transferRiskReal_def]
  exact (split_good_bad_sq_integral hg_meas hint2 hint4 hM).trans (add_le_add le_rfl hcs)

private lemma twoSource_regime1_mse_le {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ)
    (hν₁ : ‖(∫ ω, ω 1 ∂P) - targetMean P‖ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)))
    (hν₂ : ‖(∫ ω, ω 2 ∂P) - targetMean P‖ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ))) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
      restrictedTwoSourceMseConst Cτ * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) := by
  intro δ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1; have hn1 : 1 ≤ n_src := by omega
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hn1
  obtain ⟨hδ0, _, _, hδ1, _⟩ := twoSource_log_facts hn_src
  let E : Fin 2 → Fin 2 → Set (Fin 3 → EuclideanSpace ℝ (Fin d)) := fun k r ↦
    {ω | intersectionRadius d 1 ![n₀, n_src] τ Cτ δ r < ‖prefixEstimator ![n₀, n_src]
      (twoSourceProj k ω) r - ∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') r ∂P‖}
  have hEm : ∀ k r, MeasurableSet (E k r) := fun k r ↦ measurableSet_lt measurable_const
    (continuous_norm.measurable.comp (((continuous_prefixEstimator ![n₀, n_src] r).measurable.comp
      (measurable_twoSourceProj k)).sub measurable_const))
  let E_bad := (E 0 0 ∪ E 0 1) ∪ (E 1 0 ∪ E 1 1)
  have hE_meas : MeasurableSet E_bad :=
    ((hEm 0 0).union (hEm 0 1)).union ((hEm 1 0).union (hEm 1 1))
  have hE_prob : P.real E_bad ≤ (n_src : ℝ)⁻¹ ^ 4 := by
    have hk := fun k r ↦ twoSource_prefix_concentration_sq hd hn₀ hn1 hδ0 hδ1 hP k r
    have hu := (measureReal_union_le (μ := P) (E 0 0 ∪ E 0 1) (E 1 0 ∪ E 1 1)).trans
      (add_le_add (measureReal_union_le (μ := P) (E 0 0) (E 0 1))
        (measureReal_union_le (μ := P) (E 1 0) (E 1 1)))
    have h4 : 4 * (δ / 2) ^ 2 = (n_src : ℝ)⁻¹ ^ 4 := by dsimp only [δ]; ring
    linarith [hk 0 0, hk 0 1, hk 1 0, hk 1 1]
  have hgood_eq : ∀ ω ∈ E_badᶜ, ∀ k : Fin 2, twoSourceCandidate d n₀ n_src τ Cτ δ k ω =
      prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1 := by
    intro ω hω k
    have hnot_kr : ∀ r : Fin 2, ‖prefixEstimator ![n₀, n_src] (twoSourceProj k ω) r -
        ∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') r ∂P‖ ≤
        intersectionRadius d 1 ![n₀, n_src] τ Cτ δ r := fun r ↦ by
      by_contra hlt; push Not at hlt; apply hω
      fin_cases k <;> fin_cases r <;> [exact Or.inl (Or.inl hlt); exact Or.inl (Or.inr hlt);
        exact Or.inr (Or.inl hlt); exact Or.inr (Or.inr hlt)]
    let N₁ : ℝ := (n₀ : ℝ) + (n_src : ℝ); have hN1_pos : 0 < N₁ := by positivity
    have hsum1 : ∑ j ∈ Finset.Iic (1 : Fin 2), (![n₀, n_src] j : ℝ) = N₁ := by
      rw [show Finset.Iic (1 : Fin 2) = Finset.univ by ext j; fin_cases j <;> simp,
        Fin.sum_univ_two]; simp [N₁]
    have hmean0 :
        ∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') 0 ∂P = targetMean P := by
      rw [show (fun ω' : Fin 3 → EuclideanSpace ℝ (Fin d) ↦ prefixEstimator ![n₀, n_src]
        (twoSourceProj k ω') 0) = fun ω' ↦ ω' 0 from
          funext fun ω' ↦ by rw [prefixEstimator_zero (by simpa using hn₀)]; simp, targetMean_def]
    have hbias1_le : ‖targetMean P -
        ∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') 1 ∂P‖ ≤
        intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 1 := by
      have hνk : ‖(∫ ω', ω' k.succ ∂P) - targetMean P‖ ≤
          τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) := by fin_cases k <;> assumption
      have hnorm : ‖targetMean P - ∫ ω', prefixEstimator ![n₀, n_src] (twoSourceProj k ω') 1 ∂P‖ ≤
          ((n_src : ℝ) / N₁) * (τ * Real.sqrt ((d : ℝ) / (n_src : ℝ))) := by
        rw [norm_sub_rev, twoSource_prefix1_mean_sub hn₀ hn1 hP k, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hνk (by positivity)
      have hle_sig : ((n_src : ℝ) / N₁) * (τ * Real.sqrt ((d : ℝ) / (n_src : ℝ))) ≤
          τ * Real.sqrt ((d : ℝ) / N₁) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          show ((n_src : ℝ) / N₁) ^ 2 * (τ ^ 2 * ((d : ℝ) / (n_src : ℝ))) =
            ((n_src : ℝ) / N₁) * (τ ^ 2 * ((d : ℝ) / N₁)) by
              field_simp [hns_pos.ne', hN1_pos.ne']]
        exact (mul_le_mul_of_nonneg_right ((div_le_one hN1_pos).mpr (by dsimp [N₁]; linarith))
          (by positivity)).trans_eq (one_mul _)
      have hC0 := twentyFour_le_intersectionCalibConst hCτ.le
      refine hnorm.trans (hle_sig.trans ?_)
      rw [intersectionRadius_def, rawConfidenceRadius_def, hsum1,
        show τ * Real.sqrt ((d : ℝ) / N₁) = 1 * ((τ / Real.sqrt N₁) * Real.sqrt d) by
          rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring]
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity))
        (by positivity) (by positivity)
    have hinter : (⋂ r ∈ Finset.Iic (1 : Fin 2),
        intersectionBall ![n₀, n_src] τ Cτ δ (twoSourceProj k ω) r).Nonempty := by
      refine ⟨targetMean P, Set.mem_iInter₂.mpr fun r _ ↦ ?_⟩
      rw [mem_intersectionBall_iff]; fin_cases r <;> dsimp only
      · rw [← hmean0, norm_sub_rev]
        exact (hnot_kr 0).trans (le_mul_of_one_le_left
          (intersectionRadius_nonneg d 1 _ hτ.le Cτ δ 0) one_le_two)
      · change ‖targetMean P - prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1‖ ≤
          2 * intersectionRadius d 1 ![n₀, n_src] τ Cτ δ 1
        refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ ω', prefixEstimator ![n₀, n_src]
          (twoSourceProj k ω') 1 ∂P) _).trans ?_
        rw [norm_sub_rev _ (prefixEstimator ![n₀, n_src] (twoSourceProj k ω) 1)]
        linarith [hbias1_le, hnot_kr 1]
    rw [twoSourceCandidate_def, intersectionEstimator_def,
      le_antisymm (show _ ≤ (1 : Fin 2) from Fin.le_last _)
        (le_intersectionIndex_of_nonempty hinter)]
  have hp0 := twoSource_pooled_second_moment_le hn₀ hn1 hP 0 hν₁
  have hp1 := twoSource_pooled_second_moment_le hn₀ hn1 hP 1 hν₂
  obtain ⟨hint4, hint2⟩ := twoSource_moment_four_integrable (δ := δ) hP
  have hgood_int : ∫ ω in E_badᶜ,
      ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2 ∂P ≤
      2 * (8 * Cτ + 2) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) := by
    have hpt : ∀ ω ∈ E_badᶜ,
        ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2 ≤
        ‖prefixEstimator ![n₀, n_src] (twoSourceProj 0 ω) 1 - targetMean P‖ ^ 2 +
          ‖prefixEstimator ![n₀, n_src] (twoSourceProj 1 ω) 1 - targetMean P‖ ^ 2 := fun ω hω ↦ by
      rw [restrictedTwoSourceEstimator_def]; split_ifs
      · rw [hgood_eq ω hω 0]; exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [hgood_eq ω hω 1]; exact le_add_of_nonneg_left (sq_nonneg _)
    exact ((setIntegral_mono_on hint2.integrableOn (hp0.1.add hp1.1).integrableOn hE_meas.compl
      hpt).trans (setIntegral_le_integral (hp0.1.add hp1.1) (ae_of_all _ fun _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans ((integral_add hp0.1 hp1.1).trans_le
      (by linarith [hp0.2, hp1.2]))
  have hbad_int : ∫ ω in E_bad,
      ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2 ∂P ≤
      220000 * (1 + 2 * Cτ) * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) := by
    have hcs := setIntegral_sq_le_sqrt_measureReal_mul_sqrt_pow_four hE_meas
      (g := fun ω ↦ ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖) hint2 hint4
    have hsqrt_p : Real.sqrt (P.real E_bad) ≤ (n_src : ℝ)⁻¹ ^ 2 :=
      (Real.sqrt_le_sqrt hE_prob).trans_eq (by
        rw [show (n_src : ℝ)⁻¹ ^ 4 = ((n_src : ℝ)⁻¹ ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)])
    have hmom4 := twoSource_moment_four_bound hd hn₀ hn_src hP; dsimp only at hmom4
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hns_ge1 : (1 : ℝ) ≤ n_src := by exact_mod_cast hn1
    have hlog_le : Real.log n_src ≤ (n_src : ℝ) :=
      (Real.log_le_sub_one_of_pos hns_pos).trans (by linarith)
    have hrat : (n_src : ℝ)⁻¹ ^ 2 * ((τ ^ 2 / (n₀ : ℝ)) * ((d : ℝ) + 3 * Real.log n_src)) ≤
        4 * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul (div_le_self (sq_nonneg τ) (by exact_mod_cast hn₀))
        (by nlinarith : (d : ℝ) + 3 * Real.log n_src ≤ 4 * (d : ℝ) * (n_src : ℝ))
        (by positivity) (sq_nonneg τ)) (by positivity)).trans_eq (by field_simp [hns_pos.ne'])
    exact (hcs.trans ((mul_le_mul hsqrt_p hmom4 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
      ring : _ = 55000 * (1 + 2 * Cτ) *
        ((n_src : ℝ)⁻¹ ^ 2 * ((τ ^ 2 / (n₀ : ℝ)) * ((d : ℝ) + 3 * Real.log n_src)))))).trans
      ((mul_le_mul_of_nonneg_left hrat (by positivity)).trans_eq (by ring))
  rw [transferRiskReal_def, ← integral_add_compl hE_meas hint2]
  have hC := two_le_diffStatConcConst Cτ
  have hcoef : (220016 : ℝ) * (1 + 2 * Cτ) ≤ restrictedTwoSourceMseConst Cτ := by
    rw [restrictedTwoSourceMseConst_def]; nlinarith
  exact ((add_le_add hbad_int hgood_int).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hCτ])
      (by positivity))).trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma twoSource_mse_le_of_branch_le {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ)
    {θ : Fin 3 → EuclideanSpace ℝ (Fin d)} (hθ : θ = fun k ↦ ∫ ω, ω k ∂P)
    (S K : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hmin_S : min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) ≤ S)
    (hbranch : let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2; let ν₁ := ‖θ 1 - θ 0‖; let ν₂ := ‖θ 2 - θ 0‖
      let C := diffStatConcConst Cτ; let L := Real.log (1 / δ)
      ∀ ω : Fin 3 → EuclideanSpace ℝ (Fin d), |twoSourceDiffStat ω - (ν₁ ^ 2 - ν₂ ^ 2)| ≤
        C * τ * Real.sqrt L * (ν₁ + ν₂) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
          C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
            Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) →
        (twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ C δ →
          min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₁ ^ 2) ≤ K * S) ∧
        (twoSourceThreshold n₀ τ C δ < twoSourceDiffStat ω →
          min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₂ ^ 2) ≤ K * S)) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
      (518412 * K + 550000) * (1 + 2 * Cτ) * S * Real.log n_src := by
  intro δ; subst hθ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hCτ : 0 < Cτ := hP.2.2.1; have hn1 : 1 ≤ n_src := by omega
  obtain ⟨hδ0, _, hδ_half, hδ1, hlog_ge, _, hlog2_le, hlog2_nn⟩ := twoSource_log_facts hn_src
  have hlog_nn : 0 ≤ Real.log n_src := by linarith only [hlog_ge]
  let ν₁ := ‖(fun k ↦ ∫ ω, ω k ∂P) 1 - (fun k ↦ ∫ ω, ω k ∂P) 0‖
  let ν₂ := ‖(fun k ↦ ∫ ω, ω k ∂P) 2 - (fun k ↦ ∫ ω, ω k ∂P) 0‖
  let C := diffStatConcConst Cτ
  let B₀ : Set (Fin 3 → EuclideanSpace ℝ (Fin d)) := {ω | 172804 * (1 + 2 * Cτ) *
      min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₁ ^ 2) *
      Real.log (2 / δ) < ‖twoSourceCandidate d n₀ n_src τ Cτ δ 0 ω -
        (fun k ↦ ∫ ω, ω k ∂P) 0‖ ^ 2}
  let B₁ : Set (Fin 3 → EuclideanSpace ℝ (Fin d)) := {ω | 172804 * (1 + 2 * Cτ) *
      min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₂ ^ 2) *
      Real.log (2 / δ) < ‖twoSourceCandidate d n₀ n_src τ Cτ δ 1 ω -
        (fun k ↦ ∫ ω, ω k ∂P) 0‖ ^ 2}
  let B_conc : Set (Fin 3 → EuclideanSpace ℝ (Fin d)) := {ω |
      C * τ * Real.sqrt (Real.log (1 / δ)) * (ν₁ + ν₂) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        C * τ ^ 2 * (((d : ℝ) + Real.log (1 / δ)) / (n_src : ℝ) + Real.sqrt (((d : ℝ) +
          Real.log (1 / δ)) / (n_src : ℝ)) * Real.sqrt (Real.log (1 / δ) / (n₀ : ℝ))) <
      |twoSourceDiffStat ω - (ν₁ ^ 2 - ν₂ ^ 2)|}
  let M : ℝ := 518412 * K * (1 + 2 * Cτ) * S * Real.log n_src
  have hsub : {ω | M < ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2} ⊆
      B₀ ∪ B₁ ∪ B_conc := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, B₀, B₁, B_conc, Set.mem_ofPred_eq, not_lt] at hnot
    rcases hnot with ⟨⟨hn0, hn1'⟩, hnc⟩
    have hlog_bd : ∀ b : ℝ, b ≤ K * S → 172804 * (1 + 2 * Cτ) * b * Real.log (2 / δ) ≤ M :=
      fun b hb ↦ (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hlog2_le hlog2_nn
        (mul_nonneg (by positivity) (mul_nonneg hK hS))).trans_eq (by dsimp only [M]; ring)
    dsimp only [Set.mem_ofPred_eq] at hω
    rw [restrictedTwoSourceEstimator_def, targetMean_def] at hω; split_ifs at hω with hT
    · exact hω.not_ge (hn0.trans (hlog_bd _ ((hbranch ω hnc).1 hT)))
    · exact hω.not_ge (hn1'.trans (hlog_bd _ ((hbranch ω hnc).2 (lt_of_not_ge hT))))
  have hB₀ : P.real B₀ ≤ δ := twoSourceCandidate_highProb_le hd hn₀ hn1 hδ0 hδ1 hP 0
  have hB₁ : P.real B₁ ≤ δ := twoSourceCandidate_highProb_le hd hn₀ hn1 hδ0 hδ1 hP 1
  have hBc : P.real B_conc ≤ δ := twoSourceDiffStat_concentration hd hn₀ hn1 hδ0 hδ_half hP
  have hprob : P.real {ω | M <
      ‖restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ ω - targetMean P‖ ^ 2} ≤ 3 * δ :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      (((measureReal_union_le (μ := P) (B₀ ∪ B₁) B_conc).trans
        (add_le_add (measureReal_union_le (μ := P) B₀ B₁) le_rfl)).trans (by linarith))
  refine ((twoSource_mse_le_of_highProb hd hn₀ hn_src hP (by positivity) hprob).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_S
      (by positivity)) hlog_nn))).trans_eq (by dsimp only [M]; ring)

/-- **Three-regime expected squared error bound (Lemma 30,
`restricted-config-prev.tex:660-756`)** for `restrictedTwoSourceEstimator` at
`δ := (n_src : ℝ)⁻¹ ^ 2`:
1. (**Regime 1**) `ν₁ ≤ τ √(d / n_src)` and `ν₂ ≤ τ √(d / n_src)` yields `O_{Cτ}(d τ² / n_src)`
   with no logarithmic factor.
2. (**Regime 2**) `τ √(d / n_src) < ν₁` and `ν₂ ≤ ν₁` yields
   `O_{Cτ}(min (d τ² / n₀) (d τ² / n_src + ν₂² + K_sq) * log n_src)`.
3. (**Regime 3**) `τ √(d / n_src) < ν₂`, `ν₁ ≤ ν₂`, and `16 C² (d + L) / n_src ≤ L / n₀` yields
   `O_{Cτ}(min (d τ² / n₀) (d τ² / n_src + ν₁²) * log n_src)`. -/
theorem restrictedTwoSourceEstimator_mse_le {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
    let ν₁ := ‖θ 1 - θ 0‖
    let ν₂ := ‖θ 2 - θ 0‖
    let C := diffStatConcConst Cτ
    let L := Real.log (1 / δ)
    let K_sq := 2 * C * τ ^ 2 * max (((d : ℝ) + L) / (n_src : ℝ)) (L / (n₀ : ℝ))
    (ν₁ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) →
      ν₂ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) →
      transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
        restrictedTwoSourceMseConst Cτ * ((d : ℝ) * τ ^ 2 / (n_src : ℝ))) ∧
    (τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) < ν₁ → ν₂ ≤ ν₁ →
      transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
        restrictedTwoSourceMseConst Cτ *
          min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₂ ^ 2 + K_sq) *
          Real.log n_src) ∧
    (τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) < ν₂ → ν₁ ≤ ν₂ →
      16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) →
      transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
        restrictedTwoSourceMseConst Cτ *
          min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₁ ^ 2) *
          Real.log n_src) := by
  intro δ θ ν₁ ν₂ C L K_sq
  have hτ : 0 < τ := hP.2.1; have hCτ : 0 < Cτ := hP.2.2.1
  have hC2 : 2 ≤ C := two_le_diffStatConcConst Cτ; have hC1 : 1 ≤ C := by linarith only [hC2]
  have hn1 : 1 ≤ n_src := by omega
  obtain ⟨hδ0, _, _, hδ1, hlog_ge, hL_eq, _, _⟩ := twoSource_log_facts hn_src
  have hL_nn : 0 ≤ L := by dsimp only [L, δ]; rw [hL_eq]; linarith only [hlog_ge]
  have hlog_nn : 0 ≤ Real.log n_src := by linarith only [hlog_ge]
  refine ⟨fun h1 h2 ↦ twoSource_regime1_mse_le hd hn₀ hn_src hP h1 h2, ?_, ?_⟩
  · intro _ hν21
    let S₂ := min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₂ ^ 2 + K_sq)
    have hK_nn : 0 ≤ K_sq := mul_nonneg (by positivity)
      (le_trans (div_nonneg hL_nn (Nat.cast_nonneg _)) (le_max_right _ _))
    have hS2_nn : 0 ≤ S₂ := le_min (by positivity) (by positivity)
    refine (twoSource_mse_le_of_branch_le hd hn₀ hn_src hP (rfl : θ = _) S₂ (36 * C) hS2_nn
      (by positivity) (min_le_min le_rfl (by linarith only [sq_nonneg ν₂, hK_nn] :
        (d : ℝ) * τ ^ 2 / (n_src : ℝ) ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₂ ^ 2 + K_sq))
      fun ω hnc ↦ ?_).trans ?_
    · refine ⟨fun hT ↦ ?_, fun _ ↦ (min_le_min le_rfl (le_add_of_nonneg_right hK_nn)).trans
        (le_mul_of_one_le_left hS2_nn (by linarith only [hC2]))⟩
      have hν₁_le : ν₁ ≤ ν₂ + 3 * Real.sqrt (2 * C) * Real.sqrt K_sq := by
        rcases hν21.eq_or_lt with _ | hlt
        · linarith [show 0 ≤ 3 * Real.sqrt (2 * C) * Real.sqrt K_sq by positivity]
        · exact (bias_bounds_calibrated hn₀ hn1 hC1 hτ hδ0 hδ1 hnc).2 hlt hT
      have hν₁_sq : ν₁ ^ 2 ≤ 2 * ν₂ ^ 2 + 36 * C * K_sq := by
        have h3 : 2 * (3 * Real.sqrt (2 * C) * Real.sqrt K_sq) ^ 2 = 36 * C * K_sq := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK_nn]; ring
        nlinarith only [h3, pow_le_pow_left₀ (norm_nonneg _) hν₁_le 2,
          sq_nonneg (ν₂ - 3 * Real.sqrt (2 * C) * Real.sqrt K_sq)]
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min (le_mul_of_one_le_left (by positivity) (by linarith only [hC2])) ?_
      have h1 := le_mul_of_one_le_left (by positivity : 0 ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ))
        (by linarith only [hC2] : 1 ≤ 36 * C)
      have h2 := mul_le_mul_of_nonneg_right (by linarith only [hC2] : 2 ≤ 36 * C) (sq_nonneg ν₂)
      linarith only [h1, h2, hν₁_sq]
    · rw [restrictedTwoSourceMseConst_def]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hC2] : 518412 * (36 * C) + 550000 ≤ 20000000 * C) (by positivity))
        hS2_nn) hlog_nn
  · intro _ hν12 hsample
    let S₃ := min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₁ ^ 2)
    have hS3_nn : 0 ≤ S₃ := le_min (by positivity) (by positivity)
    refine (twoSource_mse_le_of_branch_le hd hn₀ hn_src hP (rfl : θ = _) S₃ 4 hS3_nn
      (by norm_num) (min_le_min le_rfl (le_add_of_nonneg_right (sq_nonneg ν₁)))
      fun ω hnc ↦ ?_).trans ?_
    · refine ⟨fun _ ↦ le_mul_of_one_le_left hS3_nn (by norm_num), fun hT_gt ↦ ?_⟩
      have hν₂_le : ν₂ ≤ 2 * ν₁ := by
        rcases hν12.eq_or_lt with h_eq | hlt
        · linarith only [h_eq, norm_nonneg (θ 1 - θ 0)]
        · obtain ⟨hlow, hup⟩ :=
            (bias_bounds_calibrated hn₀ hn1 hC1 hτ hδ0 hδ1 hnc).1 hlt hsample hT_gt
          change 5 * C ^ 2 * τ ^ 2 * L / (n₀ : ℝ) ≤ ν₁ ^ 2 at hlow
          have h4 : (2 * C * τ * Real.sqrt (L / (n₀ : ℝ))) ^ 2 ≤ ν₁ ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL_nn (Nat.cast_nonneg _)),
              ← mul_div_assoc]
            have hnn : 0 ≤ C ^ 2 * τ ^ 2 * L / (n₀ : ℝ) := by positivity
            rw [show (2 : ℝ) ^ 2 * C ^ 2 * τ ^ 2 * L / (n₀ : ℝ) =
                4 * (C ^ 2 * τ ^ 2 * L / (n₀ : ℝ)) by ring]
            rw [show 5 * C ^ 2 * τ ^ 2 * L / (n₀ : ℝ) =
                5 * (C ^ 2 * τ ^ 2 * L / (n₀ : ℝ)) by ring] at hlow
            linarith only [hnn, hlow]
          have hrt : 2 * C * τ * Real.sqrt (L / (n₀ : ℝ)) ≤ ν₁ := by
            by_contra hnot_rt; push Not at hnot_rt
            exact (pow_lt_pow_left₀ hnot_rt (norm_nonneg _) two_ne_zero).not_ge h4
          change ν₂ ≤ ν₁ + 2 * C * τ * Real.sqrt (L / (n₀ : ℝ)) at hup
          linarith only [hup, hrt]
      have hν₂_sq : ν₂ ^ 2 ≤ 4 * ν₁ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hν₂_le 2).trans_eq (by ring)
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      refine min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
      have h1 := le_mul_of_one_le_left (by positivity : 0 ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ))
        (by norm_num : (1 : ℝ) ≤ 4)
      linarith only [h1, hν₂_sq]
    · rw [restrictedTwoSourceMseConst_def]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hC2] : 518412 * 4 + 550000 ≤ 20000000 * C) (by positivity))
        hS3_nn) hlog_nn

end MseBound

/-! ### 4. Polylogarithmic Adaptation Cost -/

section AdaptationCost

/-- Explicit polylogarithmic adaptation-cost prefactor `c_U(Cτ) > 0` for
Lemma 7 on `repairedStructuredTwoSourceClass`. -/
def restrictedTwoSourceCostConst (Cτ : ℝ) : ℝ :=
  15 * diffStatConcConst Cτ * restrictedTwoSourceMseConst Cτ

lemma restrictedTwoSourceCostConst_def (Cτ : ℝ) :
    restrictedTwoSourceCostConst Cτ =
      15 * diffStatConcConst Cτ * restrictedTwoSourceMseConst Cτ := by rfl

@[simp, grind =]
theorem restrictedTwoSourceCostConst_apply (Cτ : ℝ) :
    restrictedTwoSourceCostConst Cτ =
      15 * diffStatConcConst Cτ * restrictedTwoSourceMseConst Cτ := by rfl

/-- Positivity of `restrictedTwoSourceCostConst Cτ` for `0 < Cτ`. -/
theorem restrictedTwoSourceCostConst_pos {Cτ : ℝ} (hCτ : 0 < Cτ) :
    0 < restrictedTwoSourceCostConst Cτ := by
  rw [restrictedTwoSourceCostConst_def]
  exact mul_pos (mul_pos (by positivity) (diffStatConcConst_pos Cτ))
    (restrictedTwoSourceMseConst_pos hCτ)

private lemma twoSource_sample_size_implies {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {C : ℝ} (hC : 2 ≤ C)
    (hsamp : 8 * C ^ 2 * (n₀ : ℝ) * ((d : ℝ) / Real.log n_src + 2) ≤ (n_src : ℝ)) :
    let L : ℝ := 2 * Real.log n_src
    n₀ ≤ n_src ∧ 16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) ∧
      ((d : ℝ) + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) := by
  intro L
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast (by omega : 1 ≤ n_src)
  have hlog_pos : 0 < Real.log n_src :=
    lt_of_lt_of_le (by norm_num) (log_div_ge_half_of_two_le (by exact_mod_cast hn_src))
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have h16 : 16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) := by
    rw [show (d : ℝ) / Real.log n_src + 2 = ((d : ℝ) + L) / (L / 2) by
      dsimp only [L]; field_simp [hlog_pos.ne']] at hsamp
    have hmul := mul_le_mul_of_nonneg_right hsamp hL_pos.le
    rw [show 8 * C ^ 2 * (n₀ : ℝ) * (((d : ℝ) + L) / (L / 2)) * L =
        16 * C ^ 2 * (n₀ : ℝ) * ((d : ℝ) + L) by field_simp [hL_pos.ne']; ring] at hmul
    rw [div_le_div_iff₀ hns_pos hn0_pos]; linarith only [hmul]
  have hdiv_le : ((d : ℝ) + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (by nlinarith only [hC] : 1 ≤ 16 * C ^ 2)) hns_pos.le).trans h16
  exact ⟨Nat.cast_le.mp ((div_le_div_iff_of_pos_left hL_pos hns_pos hn0_pos).mp
    ((div_le_div_of_nonneg_right (by linarith only [hd_pos]) hns_pos.le).trans hdiv_le)),
    h16, hdiv_le⟩

private lemma twoSource_ordered_case_mse_le {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 2 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ : ℝ}
    (hsamp : 8 * diffStatConcConst Cτ ^ 2 * (n₀ : ℝ) *
      ((d : ℝ) / Real.log n_src + 2) ≤ (n_src : ℝ))
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
      2 * restrictedTwoSourceMseConst Cτ *
        min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + h 0 ^ 2) *
        Real.log n_src := by
  intro δ
  have hCτ : 0 < Cτ := hP.2.2.1; have hC2 := two_le_diffStatConcConst Cτ
  have hC₁_pos := restrictedTwoSourceMseConst_pos hCτ
  obtain ⟨_, _, _, _, hlog_ge, hL_eq, _, _⟩ := twoSource_log_facts hn_src
  obtain ⟨hn_le, hsample, _⟩ := twoSource_sample_size_implies hd hn₀ hn_src hC2 hsamp
  let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
  let ν₁ := ‖θ 1 - θ 0‖; let ν₂ := ‖θ 2 - θ 0‖
  have hν₁_h0 : ν₁ ≤ h 0 := by
    simpa only [θ, Fin.succ_zero_eq_one] using integral_mem_biasBall_of_mem_transferClass hP 0
  let S := min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + h 0 ^ 2)
  have hS_nn : 0 ≤ S := le_min (by positivity) (by positivity)
  have hlog_nn : 0 ≤ Real.log n_src := by linarith only [hlog_ge]
  obtain ⟨hmse1, _, hmse3⟩ := restrictedTwoSourceEstimator_mse_le hd hn₀ hn_src hP
  rcases le_or_gt ν₁ ν₂ with hν12 | hν21
  · rcases le_or_gt ν₂ (τ * Real.sqrt ((d : ℝ) / (n_src : ℝ))) with hsmall | hlarge
    · have hdiv_le : (d : ℝ) * τ ^ 2 / (n_src : ℝ) ≤ S :=
        le_min (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn₀)
          (by exact_mod_cast hn_le : (n₀ : ℝ) ≤ n_src)) (le_add_of_nonneg_right (sq_nonneg _))
      exact (hmse1 (hν12.trans hsmall) hsmall).trans ((mul_le_mul_of_nonneg_left
        (by nlinarith only [hdiv_le, hlog_ge, hS_nn] :
          (d : ℝ) * τ ^ 2 / (n_src : ℝ) ≤ 2 * S * Real.log n_src) hC₁_pos.le).trans_eq (by ring))
    · have hmin_le : min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + ν₁ ^ 2) ≤
          S := min_le_min le_rfl (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hν₁_h0 2))
      exact ((hmse3 hlarge hν12 (by rwa [hL_eq])).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_le hC₁_pos.le) hlog_nn)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hC₁_pos.le one_le_two) hS_nn) hlog_nn)
  · have hν₁_sq : ν₁ ^ 2 ≤ h 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hν₁_h0 2
    have hν₂_sq : ν₂ ^ 2 ≤ h 0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hν21.le.trans hν₁_h0) 2
    refine (twoSource_mse_le_of_branch_le hd hn₀ hn_src hP (rfl : θ = _) S 1 hS_nn zero_le_one
      (min_le_min le_rfl (le_add_of_nonneg_right (sq_nonneg _))) fun _ _ ↦
      ⟨fun _ ↦ (min_le_min le_rfl (by linarith only [hν₁_sq])).trans_eq (one_mul S).symm,
        fun _ ↦ (min_le_min le_rfl (by linarith only [hν₂_sq])).trans_eq (one_mul S).symm⟩).trans
      ?_
    rw [restrictedTwoSourceMseConst_def]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hC2] : 518412 * 1 + 550000 ≤ 2 * (20000000 * diffStatConcConst Cτ))
      (by positivity)) hS_nn) hlog_nn).trans_eq (by ring)

/-- **Polylogarithmic adaptation cost upper bound (Lemma 7,
`adapt-temp.tex:486-529`, `restricted-config-prev.tex:150-269`)** on
`repairedStructuredTwoSourceClass`: for `1 ≤ d`, `1 ≤ n₀`, `2 ≤ n_src`, `0 < τ`, `0 < Cτ`, and
`8 * diffStatConcConst Cτ ^ 2 * n₀ * (d / log n_src + 2) ≤ n_src`,
`restrictedTwoSourceEstimator` achieves adaptation cost at most
`restrictedTwoSourceCostConst Cτ * (Real.log n_src) ^ 2`. -/
theorem restrictedTwoSourceEstimator_adaptationCost_le {d n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hn_src : 2 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hsamp : 8 * diffStatConcConst Cτ ^ 2 * (n₀ : ℝ) *
      ((d : ℝ) / Real.log n_src + 2) ≤ (n_src : ℝ)) :
    let δ : ℝ := (n_src : ℝ)⁻¹ ^ 2
    adaptationCost d 2 (repairedStructuredTwoSourceClass d n₀ n_src τ)
        ![n₀, n_src, n_src] τ Cτ
        (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) ≤
      ENNReal.ofReal (restrictedTwoSourceCostConst Cτ * Real.log n_src ^ 2) := by
  intro δ
  set C := diffStatConcConst Cτ; set C₁ := restrictedTwoSourceMseConst Cτ
  have hC2 : 2 ≤ C := two_le_diffStatConcConst Cτ
  have hC₁_pos : 0 < C₁ := restrictedTwoSourceMseConst_pos hCτ
  have hcost_nn : 0 ≤ restrictedTwoSourceCostConst Cτ := (restrictedTwoSourceCostConst_pos hCτ).le
  have hn1 : 1 ≤ n_src := by omega
  have hn_all : ∀ k : Fin 3, 1 ≤ ![n₀, n_src, n_src] k := fun k ↦ by fin_cases k <;> assumption
  obtain ⟨_, _, _, _, hlog_ge, hL_eq, _, _⟩ := twoSource_log_facts hn_src
  obtain ⟨hn_le, hsample, hdiv_le⟩ := twoSource_sample_size_implies hd hn₀ hn_src hC2 hsamp
  have hlog_pos : 0 < Real.log n_src := lt_of_lt_of_le (by norm_num) hlog_ge
  have hClog_ge1 : 1 ≤ C * Real.log n_src := by nlinarith only [hC2, hlog_ge]
  have h2_le_5Clog : 2 ≤ 5 * C * Real.log n_src := by nlinarith only [hC2, hlog_ge]
  have h1_le_5Clog : 1 ≤ 5 * C * Real.log n_src := by linarith only [h2_le_5Clog]
  have h1_le_5Clog2 : 1 ≤ 5 * C * Real.log n_src ^ 2 := by nlinarith only [hC2, hlog_ge]
  refine adaptationCost_le fun h hh ↦ ?_
  have hor_pos : 0 < oracleRate d 2 h ![n₀, n_src, n_src] τ := oracleRate_pos hd h hn_all hτ
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hor_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  refine iSup_le fun ⟨P, hP⟩ ↦ ?_
  rw [transferSqRisk_eq_ofReal_transferRiskReal
    (integrable_norm_sub_sq_restrictedTwoSourceEstimator hP),
    ← ENNReal.ofReal_mul (mul_nonneg hcost_nn (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  obtain ⟨hh0, hh1⟩ := nonneg_of_mem_repairedStructuredTwoSourceClass hτ.le hh
  have hor_lb := one_third_mul_min_le_oracleRate_fin_two d hn₀ hn_le hh0 hh1 τ
  set S_min := min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
    ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + min (h 0) (h 1) ^ 2)
  have hS_nn : 0 ≤ S_min := le_min (by positivity) (by positivity)
  have hrisk_le : transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ)
      (targetMean P) P ≤ 5 * C * C₁ * S_min * Real.log n_src ^ 2 := by
    have hball := integral_mem_biasBall_of_mem_transferClass hP
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
    let ν₁ := ‖θ 1 - θ 0‖; let ν₂ := ‖θ 2 - θ 0‖
    have hν₁_h0 : ν₁ ≤ h 0 := by simpa only [θ, Fin.succ_zero_eq_one] using hball 0
    have hν₂_h1 : ν₂ ≤ h 1 := by simpa only [θ, Fin.succ_one_eq_two] using hball 1
    obtain ⟨hmse1, hmse2, hmse3⟩ := restrictedTwoSourceEstimator_mse_le hd hn₀ hn_src hP
    rcases le_or_gt (h 0) (h 1) with h01 | hgt
    · have hord := twoSource_ordered_case_mse_le hd hn₀ hn_src hsamp hP
      rw [show min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + h 0 ^ 2) =
        S_min by simp only [S_min, min_eq_left h01]] at hord
      exact hord.trans ((mul_le_mul_of_nonneg_right h2_le_5Clog
        (mul_nonneg (mul_nonneg hC₁_pos.le hS_nn) hlog_pos.le)).trans_eq' (by ring) |>.trans_eq
        (by ring))
    · have hS_eq : min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) + h 1 ^ 2) =
          S_min := by simp only [S_min, min_eq_right hgt.le]
      have hreg1 : transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ)
            (targetMean P) P ≤ C₁ * ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) →
          transferRiskReal (restrictedTwoSourceEstimator d n₀ n_src τ Cτ δ) (targetMean P) P ≤
            5 * C * C₁ * S_min * Real.log n_src ^ 2 := fun h1 ↦ by
        have hdiv : (d : ℝ) * τ ^ 2 / (n_src : ℝ) ≤ S_min :=
          le_min (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn₀)
            (by exact_mod_cast hn_le : (n₀ : ℝ) ≤ n_src)) (le_add_of_nonneg_right (sq_nonneg _))
        exact (h1.trans (mul_le_mul_of_nonneg_left hdiv hC₁_pos.le)).trans
          ((mul_le_mul_of_nonneg_left h1_le_5Clog2 (mul_nonneg hC₁_pos.le hS_nn)).trans_eq'
            (mul_one _) |>.trans_eq (by ring))
      rcases mem_repairedStructuredTwoSourceClass_of_gt hh hgt with ⟨_, h0_le⟩ | ⟨h1_gt, _⟩
      · exact hreg1 (hmse1 (hν₁_h0.trans h0_le) (hν₂_h1.trans (hgt.le.trans h0_le)))
      · by_cases hboth : ν₁ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) ∧
            ν₂ ≤ τ * Real.sqrt ((d : ℝ) / (n_src : ℝ))
        · exact hreg1 (hmse1 hboth.1 hboth.2)
        · rcases le_or_gt ν₂ ν₁ with hν21 | hν12
          · have hν₁_gt : τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) < ν₁ := by
              by_contra hle; push Not at hle; exact hboth ⟨hle, hν21.trans hle⟩
            have hK_le : 2 * C * τ ^ 2 * max (((d : ℝ) + Real.log (1 / δ)) / (n_src : ℝ))
                (Real.log (1 / δ) / (n₀ : ℝ)) ≤ 4 * C * h 1 ^ 2 * Real.log n_src := by
              have hsq : τ ^ 2 / (n₀ : ℝ) ≤ h 1 ^ 2 := by
                have hp := pow_le_pow_left₀ (by positivity) h1_gt.le 2
                rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n₀)] at hp
              rw [hL_eq, max_eq_right hdiv_le,
                show 2 * C * τ ^ 2 * (2 * Real.log n_src / (n₀ : ℝ)) =
                  (4 * C * Real.log n_src) * (τ ^ 2 / (n₀ : ℝ)) by ring]
              exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
            have hmin_le : min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) +
                ν₂ ^ 2 + 2 * C * τ ^ 2 * max (((d : ℝ) + Real.log (1 / δ)) / (n_src : ℝ))
                  (Real.log (1 / δ) / (n₀ : ℝ))) ≤ (5 * C * Real.log n_src) * S_min := by
              rw [← hS_eq, mul_min_of_nonneg _ _ (by positivity)]
              refine min_le_min (le_mul_of_one_le_left (by positivity) h1_le_5Clog) ?_
              have hν₂_sq : ν₂ ^ 2 ≤ h 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hν₂_h1 2
              have h1' := le_mul_of_one_le_left (by positivity :
                0 ≤ (d : ℝ) * τ ^ 2 / (n_src : ℝ)) h1_le_5Clog
              have h2' := mul_le_mul_of_nonneg_right (by linarith only [hClog_ge1] :
                1 + 4 * C * Real.log n_src ≤ 5 * C * Real.log n_src) (sq_nonneg (h 1))
              linarith only [h1', h2', hν₂_sq, hK_le]
            exact ((hmse2 hν₁_gt hν21).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmin_le hC₁_pos.le) hlog_pos.le)).trans_eq (by ring)
          · have hν₂_gt : τ * Real.sqrt ((d : ℝ) / (n_src : ℝ)) < ν₂ := by
              by_contra hle; push Not at hle; exact hboth ⟨hν12.le.trans hle, hle⟩
            have hmin_le : min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ)) ((d : ℝ) * τ ^ 2 / (n_src : ℝ) +
                ν₁ ^ 2) ≤ S_min := by
              rw [← hS_eq]
              exact min_le_min le_rfl (add_le_add le_rfl
                (pow_le_pow_left₀ (norm_nonneg _) (hν12.le.trans hν₂_h1) 2))
            exact ((hmse3 hν₂_gt hν12.le (by rwa [hL_eq])).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le hC₁_pos.le)
                hlog_pos.le)).trans ((mul_le_mul_of_nonneg_left h1_le_5Clog (mul_nonneg
                  (mul_nonneg hC₁_pos.le hS_nn) hlog_pos.le)).trans_eq' (mul_one _) |>.trans_eq
                    (by ring))
  exact (hrisk_le.trans_eq (by rw [restrictedTwoSourceCostConst_def]; ring)).trans
    (mul_le_mul_of_nonneg_left hor_lb (mul_nonneg hcost_nn (sq_nonneg _)))

/-- **Intrinsic cost of adaptation** on
`repairedStructuredTwoSourceClass`: `intrinsicCost ≤ ENNReal.ofReal (c_U(Cτ) * (log n_src)^2)`. -/
theorem repairedStructuredTwoSourceClass_intrinsicCost_le {d n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hn_src : 2 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ)
    (hsamp : 8 * diffStatConcConst Cτ ^ 2 * (n₀ : ℝ) *
      ((d : ℝ) / Real.log n_src + 2) ≤ (n_src : ℝ)) :
    intrinsicCost d 2 (repairedStructuredTwoSourceClass d n₀ n_src τ)
        ![n₀, n_src, n_src] τ Cτ ≤
      ENNReal.ofReal (restrictedTwoSourceCostConst Cτ * Real.log n_src ^ 2) :=
  (intrinsicCost_le (measurable_restrictedTwoSourceEstimator d n₀ n_src τ Cτ
    ((n_src : ℝ)⁻¹ ^ 2))).trans
      (restrictedTwoSourceEstimator_adaptationCost_le hd hn₀ hn_src hτ hCτ hsamp)

/-- Non-vacuity Gaussian witness at `d = 1`, `n₀ = 1`, `n_src = 2 ^ 21`, `τ = 1`, `Cτ = 1 / 2`,
and `h = ![0, 1]`: jointly inhabits the sample-size condition, `repairedStructuredTwoSourceClass`,
and `transferClass`, yielding the explicit `O((log n_src)^2) * oracleRate` squared-risk bound. -/
theorem restrictedTwoSource_gaussian_witness :
    let n_src : ℕ := 2 ^ 21
    let h : Fin 2 → ℝ := ![0, 1]
    let P : Measure (Fin 3 → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun k ↦ multivariateGaussian 0
        (((1 : ℝ) ^ 2 / (![1, n_src, n_src] k : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    8 * diffStatConcConst (1 / 2) ^ 2 * ((1 : ℕ) : ℝ) *
        (((1 : ℕ) : ℝ) / Real.log n_src + 2) ≤ (n_src : ℝ) ∧
      h ∈ repairedStructuredTwoSourceClass 1 1 n_src 1 ∧
      P ∈ transferClass 1 2 h ![1, n_src, n_src] 1 (1 / 2) ∧
      transferSqRisk
          (restrictedTwoSourceEstimator 1 1 n_src 1 (1 / 2) ((n_src : ℝ)⁻¹ ^ 2))
          (targetMean P) P ≤
        ENNReal.ofReal (restrictedTwoSourceCostConst (1 / 2) * Real.log n_src ^ 2) *
          ENNReal.ofReal (oracleRate 1 2 h ![1, n_src, n_src] 1) := by
  intro n_src h P
  have hC_ub : diffStatConcConst (1 / 2) ≤ 256 := by
    have hlog9 : Real.log 9 ≤ 3 := (Real.log_le_log (by norm_num) ((by norm_num : (9 : ℝ) ≤
      (2.7 : ℝ) ^ 3).trans ((pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 3).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)))).trans_eq (Real.log_exp 3)
    rw [diffStatConcConst_def, show (6 : ℝ) * (1 + |(1 / 2 : ℝ)|) = 9 by norm_num]
    linarith only [hlog9]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n_src := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := log_div_ge_half_of_two_le le_rfl
    have hpow : Real.log n_src = 21 * Real.log (2 : ℝ) := by
      dsimp only [n_src]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    linarith only [h2, hpow]
  have hsamp : 8 * diffStatConcConst (1 / 2) ^ 2 * ((1 : ℕ) : ℝ) *
      (((1 : ℕ) : ℝ) / Real.log n_src + 2) ≤ (n_src : ℝ) := by
    have hinv : ((1 : ℕ) : ℝ) / Real.log n_src ≤ 1 := by
      rw [Nat.cast_one]; exact (div_le_one (lt_of_lt_of_le zero_lt_one hlog_ge1)).mpr hlog_ge1
    have hCsq := pow_le_pow_left₀ (diffStatConcConst_pos (1 / 2)).le hC_ub 2
    rw [Nat.cast_one, show (n_src : ℝ) = 2 ^ 21 by dsimp only [n_src]; norm_num]
    nlinarith only [hCsq, hinv]
  have hh_mem : h ∈ repairedStructuredTwoSourceClass 1 1 n_src 1 := by
    rw [mem_repairedStructuredTwoSourceClass_iff]; exact Or.inr (by norm_num [h])
  have hP_mem : P ∈ transferClass 1 2 h ![1, n_src, n_src] 1 (1 / 2) :=
    multivariateGaussian_pi_mem_transferClass
      (const_mem_biasBall (fun k ↦ by fin_cases k <;> norm_num [h]) 0)
      zero_lt_one le_rfl (fun k ↦ by fin_cases k <;> simp [n_src])
  have hor_pos : 0 < oracleRate 1 2 h ![1, n_src, n_src] 1 :=
    oracleRate_pos le_rfl h (fun k ↦ by fin_cases k <;> simp [n_src]) zero_lt_one
  refine ⟨hsamp, hh_mem, hP_mem, (worstCaseRisk_le_adaptationCost_mul_oracleRate hh_mem hor_pos
    hP_mem).trans (mul_le_mul_of_nonneg_right
      (restrictedTwoSourceEstimator_adaptationCost_le le_rfl le_rfl (by norm_num [n_src])
        zero_lt_one (by norm_num) hsamp) bot_le)⟩

end AdaptationCost

end Papers.arxiv_2605_09471

end
