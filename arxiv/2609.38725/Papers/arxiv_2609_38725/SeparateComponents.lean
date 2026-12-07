module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_38725.Codes
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Papers.arxiv_2609_38725.SphericalCap
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Separate Source and Channel Coding Component Achievability

Non-asymptotic ensemble-average achievability bounds, noncentral chi-squared covering identities,
and deterministic code existence for the component spherical source codes and uniform BLEC channel
codes of `arXiv:2609.38725v2` under standard Lean axioms:

1. **Finite-codebook spherical source coding**: minimum-index spherical encoder `ssccSourceEnc`,
   Borel measurability, exact ensemble-average excess-distortion probability `ssccSourceBound`
   (Proposition 5), deterministic source code existence, and noncentral chi-squared CDF
   identification of `singleBallCoverProb` (`b_s(k, d)`).
2. **Finite-codebook BLEC channel coding**: minimum-index consistency decoder `ssccChannelDec`,
   exact pattern-conditional and ensemble-average uniform-message error probability
   `1 - ssccChannelSuccess`, two-sided bounds `1 / M ≤ ssccChannelSuccess ≤ 1` (Proposition 6),
   `ssccEta ∈ [0, 1]`, and deterministic channel code existence.

## Main declarations

- `Papers.arxiv_2609_38725.SSCCSourceCodebook`,
  `Papers.arxiv_2609_38725.ssccSourceCodebookLaw`,
  `Papers.arxiv_2609_38725.ssccSourceCode`,
  `Papers.arxiv_2609_38725.integral_ssccSourceCode_excessDistortionProb_eq`,
  `Papers.arxiv_2609_38725.exists_deterministic_source_code`,
  `Papers.arxiv_2609_38725.singleBallCoverProb_eq_cdf_noncentralChiSquared`,
  `Papers.arxiv_2609_38725.singleBallCoverProb_mem_Ioo`
- `Papers.arxiv_2609_38725.SSCCChannelCodebook`,
  `Papers.arxiv_2609_38725.ssccChannelCodebookLaw`,
  `Papers.arxiv_2609_38725.ssccChannelCode`,
  `Papers.arxiv_2609_38725.integral_ssccChannelCode_successProb_eq`,
  `Papers.arxiv_2609_38725.integral_ssccChannelCode_errorProb_eq`,
  `Papers.arxiv_2609_38725.ssccChannelSuccess_mem_Icc`,
  `Papers.arxiv_2609_38725.ssccEta_mem_Icc`,
  `Papers.arxiv_2609_38725.exists_deterministic_channel_code`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section V-A & V-B, Propositions 5–6, and
- Appendix G, source- and channel-coding component proofs.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private abbrev Euc (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

private lemma exists_le_integral_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    ∃ ω : Ω, f ω ≤ ∫ ω', f ω' ∂P := by
  by_contra h; push Not at h; set c := ∫ ω', f ω' ∂P
  have h0 : ∫ ω, (f ω - c) ∂P = 0 := by
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (h ω).le)
    (hf.sub (integrable_const c))).mp h0
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := hae.exists; have : f ω - c = 0 := hω; linarith [h ω]

private lemma exists_ge_integral_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    ∃ ω : Ω, ∫ ω', f ω' ∂P ≤ f ω := by
  obtain ⟨ω, hω⟩ := exists_le_integral_prob hf.neg
  exact ⟨ω, by linarith [show -f ω ≤ -(∫ ω', f ω' ∂P) by simpa [integral_neg] using hω]⟩

private lemma toMeasure_map_fintype {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (q : PMF α) (f : α → β) (S : Set β) :
    (q.map f).toMeasure S = ∑ a : α, (f ⁻¹' S).indicator q a := by
  classical
  let _ : Fintype β := Fintype.ofFinite β; rw [PMF.toMeasure_apply_fintype]
  have h : ∀ y, S.indicator (q.map f) y = ∑ a, if y = f a then (f ⁻¹' S).indicator q a else 0 :=
    fun y ↦ by
      rw [Set.indicator_apply, PMF.map_apply, tsum_fintype]
      by_cases hy : y ∈ S <;> simp only [hy, ↓reduceIte]
      · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all
      · exact (Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp_all).symm
  simp_rw [h]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma distortionBall_symm {k : ℕ} {d : ℝ} {s z : Euc k} :
    s ∈ distortionBall d z ↔ z ∈ distortionBall d s := by
  simp [mem_distortionBall, norm_sub_rev]

private lemma measurableSet_distortionBall_local {k : ℕ} (d : ℝ) (s : Euc k) :
    MeasurableSet (distortionBall d s) :=
  (isClosed_le ((continuous_const.sub continuous_id).norm.pow 2) continuous_const).measurableSet

private lemma fin_min_index_iff {M : ℕ} [NeZero M] (P : Fin M → Prop) [DecidablePred P]
    (hex : ∃ i : Fin M, P i) {t : Fin M} :
    (if h : (Finset.univ.filter P).Nonempty then (Finset.univ.filter P).min' h else 0) = t ↔
      P t ∧ ∀ i : Fin M, i < t → ¬ P i := by
  let S := Finset.univ.filter P
  have hS : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  change (if h : S.Nonempty then S.min' h else 0) = t ↔ _; rw [dite_eq_left hS]
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hmin⟩ ↦ le_antisymm
    (S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩))
    (by_contra fun hlt ↦ hmin _ (lt_of_not_ge hlt) (Finset.mem_filter.mp (S.min'_mem hS)).2)⟩
  subst heq; exact ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun i hi hpi ↦
    not_le_of_gt hi (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩))⟩

/-! ### 1. Finite-codebook spherical source coding -/

/-- Finite source codebook space $(\mathbb{R}^k)^M$ of size `M` in `EuclideanSpace ℝ (Fin k)`. -/
abbrev SSCCSourceCodebook (M k : ℕ) : Type := Fin M → EuclideanSpace ℝ (Fin k)

/-- Product law $\bigotimes_{i=1}^M P_{Z^k}$ of `M` i.i.d. spherical reproduction codewords. -/
def ssccSourceCodebookLaw (M k : ℕ) (σ d : ℝ) : Measure (SSCCSourceCodebook M k) :=
  Measure.pi fun _ : Fin M ↦ sphericalReproductionMeasure k (σ ^ 2 - d)

lemma ssccSourceCodebookLaw_def (M k : ℕ) (σ d : ℝ) : ssccSourceCodebookLaw M k σ d =
    Measure.pi fun _ : Fin M ↦ sphericalReproductionMeasure k (σ ^ 2 - d) := by
  rw [ssccSourceCodebookLaw]

/-- `ssccSourceCodebookLaw` is a probability measure in every positive source dimension `k`. -/
instance instIsProbabilityMeasureSSCCSourceCodebookLaw (M k : ℕ) [NeZero k] (σ d : ℝ) :
    IsProbabilityMeasure (ssccSourceCodebookLaw M k σ d) := by
  rw [ssccSourceCodebookLaw_def]; infer_instance

/-- Minimum-index spherical source encoder outputting the smallest `i : Fin M` covering `s`. -/
def ssccSourceEnc {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k)
    (s : EuclideanSpace ℝ (Fin k)) : Fin M := by
  classical exact if h : (Finset.univ.filter fun i ↦ ωs i ∈ distortionBall d s).Nonempty
    then (Finset.univ.filter fun i ↦ ωs i ∈ distortionBall d s).min' h else 0

theorem ssccSourceEnc_eq_iff_of_exists {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k)
    (s : EuclideanSpace ℝ (Fin k)) (hex : ∃ i : Fin M, ωs i ∈ distortionBall d s) {t : Fin M} :
    ssccSourceEnc d ωs s = t ↔
      ωs t ∈ distortionBall d s ∧ ∀ i : Fin M, i < t → ωs i ∉ distortionBall d s := by
  classical exact fin_min_index_iff (fun i ↦ ωs i ∈ distortionBall d s) hex

theorem ssccSourceEnc_eq_zero_of_not_exists {M k : ℕ} [NeZero M] (d : ℝ)
    (ωs : SSCCSourceCodebook M k) (s : EuclideanSpace ℝ (Fin k))
    (h : ¬ ∃ i : Fin M, ωs i ∈ distortionBall d s) : ssccSourceEnc d ωs s = 0 := by
  classical exact dite_eq_right fun ⟨i, hi⟩ ↦ h ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Joint Borel measurability of `(ωs, s) ↦ ssccSourceEnc d ωs s`. -/
theorem measurable_ssccSourceEnc {M k : ℕ} [NeZero M] (d : ℝ) :
    Measurable fun q : SSCCSourceCodebook M k × EuclideanSpace ℝ (Fin k) ↦
      ssccSourceEnc d q.1 q.2 := by
  classical
  let f : SSCCSourceCodebook M k × Euc k → Fin M := fun q ↦ ssccSourceEnc d q.1 q.2
  let Hit (i : Fin M) : Set (SSCCSourceCodebook M k × Euc k) := {q | q.1 i ∈ distortionBall d q.2}
  have hHit (i : Fin M) : MeasurableSet (Hit i) :=
    (isClosed_le ((continuous_snd.sub ((continuous_apply i).comp continuous_fst)).norm.pow 2)
      continuous_const).measurableSet
  let First (t : Fin M) := Hit t ∩ ⋂ i ∈ Finset.univ.filter (· < t), (Hit i)ᶜ
  have hFirst (t : Fin M) : MeasurableSet (First t) :=
    (hHit t).inter (Finset.measurableSet_biInter _ fun i _ ↦ (hHit i).compl)
  have hsingle (t : Fin M) : MeasurableSet (f ⁻¹' {t}) := by
    by_cases ht0 : t = 0
    · subst ht0; rw [show f ⁻¹' {0} = (⋃ i, Hit i)ᶜ ∪ First 0 by
        ext q; simp only [f, mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion,
          First, Hit, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ofPred_eq]
        by_cases hex : ∃ i, q.1 i ∈ distortionBall d q.2
        · rw [ssccSourceEnc_eq_iff_of_exists d q.1 q.2 hex]
          exact ⟨fun h ↦ Or.inr ⟨h.1, fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩, fun hor ↦
            hor.elim (absurd hex) fun h ↦ ⟨h.1, fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩⟩
        · rw [ssccSourceEnc_eq_zero_of_not_exists d q.1 q.2 hex]
          exact ⟨fun _ ↦ Or.inl hex, fun _ ↦ rfl⟩]
      exact (MeasurableSet.iUnion hHit).compl.union (hFirst 0)
    · rw [show f ⁻¹' {t} = First t by
        ext q; simp only [f, mem_preimage, mem_singleton_iff, First, Hit, mem_inter_iff, mem_iInter,
          Finset.mem_filter, Finset.mem_univ, true_and, mem_compl_iff, mem_ofPred_eq]
        by_cases hex : ∃ i, q.1 i ∈ distortionBall d q.2
        · exact ssccSourceEnc_eq_iff_of_exists d q.1 q.2 hex
        · rw [ssccSourceEnc_eq_zero_of_not_exists d q.1 q.2 hex]
          exact ⟨fun h0 ↦ absurd h0.symm ht0, fun ⟨ht, _⟩ ↦ absurd ⟨t, ht⟩ hex⟩]
      exact hFirst t
  intro U _; rw [show f ⁻¹' U = ⋃ t ∈ Finset.univ.filter (· ∈ U), f ⁻¹' {t} by ext q; simp]
  exact Finset.measurableSet_biUnion _ fun t _ ↦ hsingle t

/-- Fiberwise Borel measurability of `s ↦ ssccSourceEnc d ωs s` for any fixed codebook `ωs`. -/
theorem measurable_ssccSourceEnc_right {M k : ℕ} [NeZero M] (d : ℝ)
    (ωs : SSCCSourceCodebook M k) : Measurable (ssccSourceEnc d ωs) :=
  (measurable_ssccSourceEnc d).of_uncurry_left

/-- Deterministic `(M, k)` spherical source code induced by codebook realization `ωs`. -/
def ssccSourceCode {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k) :
    DeterministicSourceCode M k := ⟨ssccSourceEnc d ωs, measurable_ssccSourceEnc_right d ωs, ωs⟩

lemma ssccSourceCode_def {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k) :
    ssccSourceCode d ωs = ⟨ssccSourceEnc d ωs, measurable_ssccSourceEnc_right d ωs, ωs⟩ := by
  rw [ssccSourceCode]

@[simp] theorem ssccSourceCode_enc {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k) :
    (ssccSourceCode d ωs).enc = ssccSourceEnc d ωs := by rw [ssccSourceCode]

@[simp] theorem ssccSourceCode_dec {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k) :
    (ssccSourceCode d ωs).dec = ωs := by rw [ssccSourceCode]

/-- Excess-distortion occurs for `ssccSourceCode d ωs` at `s` iff no codeword covers `s`. -/
theorem ssccSourceCode_excess_iff {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k)
    (s : EuclideanSpace ℝ (Fin k)) :
    (k : ℝ) * d < ‖s - (ssccSourceCode d ωs).dec ((ssccSourceCode d ωs).enc s)‖ ^ 2 ↔
      ∀ i : Fin M, ωs i ∉ distortionBall d s := by
  simp only [ssccSourceCode_dec, ssccSourceCode_enc, not_le.symm, mem_distortionBall, ← not_exists]
  exact not_congr ⟨fun h ↦ ⟨_, h⟩, fun hex ↦ ((ssccSourceEnc_eq_iff_of_exists d ωs s hex).mp rfl).1⟩

/-- Almost every realization under `sphericalReproductionMeasure k r` has `‖z‖^2 = k * r`. -/
theorem ae_norm_sq_sphericalReproductionMeasure {k : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ z ∂sphericalReproductionMeasure k r, ‖z‖ ^ 2 = (k : ℝ) * r := by
  have hm : MeasurableSet {z : Euc k | ¬ ‖z‖ ^ 2 = (k : ℝ) * r} :=
    (isClosed_eq (continuous_norm.pow 2) continuous_const).measurableSet.compl
  rw [ae_iff, sphericalReproductionMeasure_def, Measure.map_apply (by fun_prop) hm, show
    (fun u : Metric.sphere (0 : Euc k) 1 ↦ √((k : ℝ) * r) • u.val) ⁻¹'
      {z | ¬ ‖z‖ ^ 2 = (k : ℝ) * r} = ∅ by
    ext u; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.mp u.2,
      mul_one, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg k) hr)], measure_empty]

/-- Almost every codebook under `ssccSourceCodebookLaw M k σ d` lies on `‖ωs i‖^2 = k(σ^2 - d)`. -/
theorem ae_norm_sq_ssccSourceCodebookLaw {M k : ℕ} [NeZero k] {σ d : ℝ} (hd : d ≤ σ ^ 2) :
    ∀ᵐ ωs ∂ssccSourceCodebookLaw M k σ d, ∀ i : Fin M, ‖ωs i‖ ^ 2 = (k : ℝ) * (σ ^ 2 - d) := by
  rw [ae_all_iff]; intro i; rw [ssccSourceCodebookLaw_def]
  exact (measurePreserving_eval (fun _ : Fin M ↦ sphericalReproductionMeasure k (σ ^ 2 - d))
    i).quasiMeasurePreserving.ae (ae_norm_sq_sphericalReproductionMeasure (sub_nonneg.mpr hd))

/-- Conditional excess-distortion probability of `ssccSourceCode` given any nonzero `s ≠ 0`. -/
theorem ssccSourceCodebookLaw_conditional_excessDistortionProb {M k : ℕ} [NeZero M] (hk : 1 ≤ k)
    [NeZero k] {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ≠ 0) :
    (ssccSourceCodebookLaw M k σ d).real
        {ωs | (k : ℝ) * d < ‖s - (ssccSourceCode d ωs).dec ((ssccSourceCode d ωs).enc s)‖ ^ 2} =
      (1 - sphericalCapProb k σ d (normalizedSourceEnergy σ s)) ^ M := by
  let QZ := sphericalReproductionMeasure k (σ ^ 2 - d)
  rw [show {ωs : SSCCSourceCodebook M k |
        (k : ℝ) * d < ‖s - (ssccSourceCode d ωs).dec ((ssccSourceCode d ωs).enc s)‖ ^ 2} =
      Set.univ.pi fun _ : Fin M ↦ (distortionBall d s)ᶜ by
    ext ωs; rw [mem_ofPred_eq, ssccSourceCode_excess_iff]; simp,
    measureReal_def, ssccSourceCodebookLaw_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcompl : QZ (distortionBall d s)ᶜ = ENNReal.ofReal (1 - QZ.real (distortionBall d s)) := by
    rw [prob_compl_eq_one_sub (measurableSet_distortionBall_local d s),
      ← ENNReal.ofReal_toReal (measure_ne_top QZ _), ← measureReal_def,
      ENNReal.ofReal_sub 1 measureReal_nonneg, ENNReal.ofReal_one]
  rw [hcompl, ← ENNReal.ofReal_pow (sub_nonneg.mpr measureReal_le_one),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr measureReal_le_one) M),
    sphericalReproductionMeasure_distortionBall_eq_sphericalCapProb hk hσ hd hs]

private lemma measurableSet_ssccSourceExcess {M k : ℕ} (d : ℝ) :
    MeasurableSet {q : SSCCSourceCodebook M k × Euc k | ∀ i, q.1 i ∉ distortionBall d q.2} := by
  rw [show {q : SSCCSourceCodebook M k × Euc k | ∀ i, q.1 i ∉ distortionBall d q.2} =
      ⋂ i : Fin M, {q | ‖q.2 - q.1 i‖ ^ 2 ≤ (k : ℝ) * d}ᶜ by ext q; simp]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le ((continuous_snd.sub ((continuous_apply i).comp continuous_fst)).norm.pow 2)
      continuous_const).measurableSet.compl

private lemma ssccSourceCode_excessDistortionProb_eq_toReal {M k : ℕ} [NeZero M] (σ d : ℝ)
    (ωs : SSCCSourceCodebook M k) : (ssccSourceCode d ωs).excessDistortionProb σ d =
      ((gaussianSourceMeasure k σ) (Prod.mk ωs ⁻¹'
        {q : SSCCSourceCodebook M k × Euc k | ∀ i, q.1 i ∉ distortionBall d q.2})).toReal := by
  change ((gaussianSourceMeasure k σ) {s | (k : ℝ) * d < _}).toReal = _
  congr 2; ext s; exact ssccSourceCode_excess_iff d ωs s

/-- Integrability of `ωs ↦ (ssccSourceCode d ωs).excessDistortionProb σ d` under
`ssccSourceCodebookLaw M k σ d`. -/
theorem integrable_ssccSourceCode_excessDistortionProb {M k : ℕ} [NeZero M] [NeZero k]
    (σ d : ℝ) : Integrable (fun ωs ↦ (ssccSourceCode d ωs).excessDistortionProb σ d)
      (ssccSourceCodebookLaw M k σ d) := by
  have hm : Measurable fun ωs : SSCCSourceCodebook M k ↦
      (ssccSourceCode d ωs).excessDistortionProb σ d := by
    simp_rw [ssccSourceCode_excessDistortionProb_eq_toReal]
    exact ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (measurableSet_ssccSourceExcess d))
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
    change |(gaussianSourceMeasure k σ).real _| ≤ 1
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- Exact ensemble-average excess-distortion probability of `ssccSourceCode`. -/
theorem integral_ssccSourceCode_excessDistortionProb_eq {M k : ℕ} (hM : 1 ≤ M) [NeZero M]
    (hk : 1 ≤ k) [NeZero k] {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    (∫ ωs, (ssccSourceCode d ωs).excessDistortionProb σ d ∂ssccSourceCodebookLaw M k σ d) =
      ssccSourceBound M k σ d := by
  let _ := hM; let PΩ := ssccSourceCodebookLaw M k σ d; let PS := gaussianSourceMeasure k σ
  have hEset := measurableSet_ssccSourceExcess (M := M) (k := k) d
  simp_rw [ssccSourceCode_excessDistortionProb_eq_toReal]
  rw [integral_toReal (measurable_measure_prodMk_left hEset).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _),
    ← Measure.prod_apply hEset, Measure.prod_apply_symm hEset]
  have hzero : ∀ᵐ s ∂PS, s ≠ 0 := by
    rw [ae_iff]; simpa [PS] using gaussianSourceMeasure_singleton_zero hk hσ
  have hcongr : (fun s : Euc k ↦ PΩ ((fun ωs ↦ (ωs, s)) ⁻¹'
      {q : SSCCSourceCodebook M k × Euc k | ∀ i, q.1 i ∉ distortionBall d q.2})) =ᵐ[PS]
      fun s ↦ ENNReal.ofReal ((1 - sphericalCapProb k σ d (normalizedSourceEnergy σ s)) ^ M) := by
    filter_upwards [hzero] with s hs
    rw [show (fun ωs ↦ (ωs, s)) ⁻¹' {q : SSCCSourceCodebook M k × Euc k |
          ∀ i, q.1 i ∉ distortionBall d q.2} = {ωs : SSCCSourceCodebook M k |
        (k : ℝ) * d < ‖s - (ssccSourceCode d ωs).dec ((ssccSourceCode d ωs).enc s)‖ ^ 2} by
      ext ωs; exact (ssccSourceCode_excess_iff d ωs s).symm,
      ← ENNReal.ofReal_toReal (measure_ne_top PΩ _), ← measureReal_def,
      ssccSourceCodebookLaw_conditional_excessDistortionProb hk hσ hd hs]
  have hh_meas : Measurable fun υ : ℝ ↦ (1 - sphericalCapProb k σ d υ) ^ M :=
    (measurable_const.sub (measurable_sphericalCapProb hk σ d)).pow_const M
  have hf_meas : Measurable fun s : Euc k ↦
      ENNReal.ofReal ((1 - sphericalCapProb k σ d (normalizedSourceEnergy σ s)) ^ M) :=
    (hh_meas.comp (measurable_normalizedSourceEnergy k σ)).ennreal_ofReal
  rw [lintegral_congr_ae hcongr, ← integral_toReal hf_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_ofReal
      (pow_nonneg (sub_nonneg.mpr (sphericalCapProb_le_one k σ d _)) M)),
    integral_comp_normalizedSourceEnergy hk hσ hh_meas ⟨1, fun υ _ ↦ by
      have hρ := sphericalCapProb_mem_Icc k σ d υ
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hρ.2) M)]
      exact pow_le_one₀ (sub_nonneg.mpr hρ.2) (sub_le_self 1 hρ.1)⟩, ssccSourceBound_def]

/-- Joint product-measure excess-distortion identity for the spherical source-code ensemble. -/
theorem ssccSourceEnsemble_excessDistortionProb_eq {M k : ℕ} (hM : 1 ≤ M) [NeZero M]
    (hk : 1 ≤ k) [NeZero k] {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    ((ssccSourceCodebookLaw M k σ d).prod (gaussianSourceMeasure k σ)).real {q | (k : ℝ) * d <
      ‖q.2 - (ssccSourceCode d q.1).dec ((ssccSourceCode d q.1).enc q.2)‖ ^ 2} =
      ssccSourceBound M k σ d := by
  have hE := measurableSet_ssccSourceExcess (M := M) (k := k) d
  rw [show {q : SSCCSourceCodebook M k × Euc k |
      (k : ℝ) * d < ‖q.2 - (ssccSourceCode d q.1).dec ((ssccSourceCode d q.1).enc q.2)‖ ^ 2} =
      {q | ∀ i : Fin M, q.1 i ∉ distortionBall d q.2} by
    ext q; exact ssccSourceCode_excess_iff d q.1 q.2,
    measureReal_def, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  simp_rw [← ssccSourceCode_excessDistortionProb_eq_toReal]
  exact integral_ssccSourceCode_excessDistortionProb_eq hM hk hσ hd

/-- Existence of a deterministic `(M, k)` source code achieving `ssccSourceBound M k σ d`. -/
theorem exists_deterministic_source_code {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    ∃ Cs : DeterministicSourceCode M k, Cs.excessDistortionProb σ d ≤ ssccSourceBound M k σ d := by
  have : NeZero M := ⟨by omega⟩; have : NeZero k := ⟨by omega⟩
  obtain ⟨ωs, hωs⟩ := exists_le_integral_prob
    (integrable_ssccSourceCode_excessDistortionProb (M := M) (k := k) σ d)
  exact ⟨ssccSourceCode d ωs, hωs.trans_eq
    (integral_ssccSourceCode_excessDistortionProb_eq hM hk hσ hd)⟩

/-- Admissibility existence criterion for deterministic `(M, k)` source codes. -/
theorem exists_source_code_of_ssccSourceBound {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    {σ d εs : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) (hεs : ssccSourceBound M k σ d ≤ εs) :
    ∃ Cs : DeterministicSourceCode M k, Cs.IsAdmissible σ d εs :=
  let ⟨Cs, hCs⟩ := exists_deterministic_source_code hM hk hσ hd; ⟨Cs, hCs.trans hεs⟩

/-- Scaled squared distance `‖s - z‖^2 / σ^2` under `gaussianSourceMeasure k σ` has noncentral
chi-squared law with `k` degrees of freedom and noncentrality `(‖z‖^2 / σ^2).toNNReal`. -/
theorem map_norm_sq_sub_div_gaussianSourceMeasure {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (z : EuclideanSpace ℝ (Fin k)) :
    (gaussianSourceMeasure k σ).map (fun s ↦ ‖s - z‖ ^ 2 / σ ^ 2) =
      TauCeti.Probability.noncentralChiSquaredMeasure k (‖z‖ ^ 2 / σ ^ 2).toNNReal := by
  let m : Euc k := -(σ⁻¹ • z)
  have haff : (gaussianSourceMeasure k σ).map (fun s : Euc k ↦ m + σ⁻¹ • s) =
      multivariateGaussian m (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [gaussianSourceMeasure_def]
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Euc k) (Matrix.PosSemidef.one.smul (sq_nonneg σ)) m σ⁻¹
    simp only [smul_zero, add_zero] at h; rw [h, smul_smul,
      show (σ⁻¹) ^ 2 * σ ^ 2 = 1 by field_simp [hσ.ne'], one_smul]
  have hcomp : (fun s : Euc k ↦ ‖s - z‖ ^ 2 / σ ^ 2) =
      (fun x : Euc k ↦ ‖x‖ ^ 2) ∘ (fun s : Euc k ↦ m + σ⁻¹ • s) := by
    ext s; simp only [Function.comp_apply, show m + σ⁻¹ • s = σ⁻¹ • (s - z) by
      dsimp [m]; rw [smul_sub, sub_eq_neg_add], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), mul_pow, inv_pow, div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), haff,
    TauCeti.Probability.map_norm_sq_multivariateGaussian_noncentral]
  congr 1; · simp
  · apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm, Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [m]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
      mul_pow, inv_pow, div_eq_inv_mul]

/-- Fixed-codeword noncentral chi-squared covering identity for `‖z‖^2 = k * (σ^2 - d)`. -/
theorem gaussianSourceMeasure_real_distortionBall_eq_cdf_noncentralChiSquared {k : ℕ}
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ≤ σ ^ 2) {z : EuclideanSpace ℝ (Fin k)}
    (hz : ‖z‖ ^ 2 = (k : ℝ) * (σ ^ 2 - d)) :
    (gaussianSourceMeasure k σ).real (distortionBall d z) =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure k
        ((k : ℝ) * (1 - d / σ ^ 2)).toNNReal) ((k : ℝ) * (d / σ ^ 2)) := by
  have _ := hd; have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg k)
    ((k : ℝ) * (1 - d / σ ^ 2)).toNNReal
  rw [show distortionBall d z =
      (fun s : Euc k ↦ ‖s - z‖ ^ 2 / σ ^ 2) ⁻¹' Iic ((k : ℝ) * (d / σ ^ 2)) by
    ext s; rw [distortionBall_symm, mem_distortionBall, mem_preimage, mem_Iic, div_le_iff₀ hσ2,
      show (k : ℝ) * (d / σ ^ 2) * σ ^ 2 = (k : ℝ) * d by field_simp [hσ2.ne']],
    Measure.real, ← Measure.map_apply (by fun_prop) measurableSet_Iic,
    map_norm_sq_sub_div_gaussianSourceMeasure hσ z,
    show (‖z‖ ^ 2 / σ ^ 2).toNNReal = ((k : ℝ) * (1 - d / σ ^ 2)).toNNReal by
      congr 1; rw [hz]; field_simp [hσ.ne'], ← Measure.real, cdf_eq_real]

/-- Noncentral chi-squared CDF representation of `singleBallCoverProb`. -/
theorem singleBallCoverProb_eq_cdf_noncentralChiSquared {k : ℕ} (hk : 1 ≤ k)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    singleBallCoverProb k σ d = cdf (TauCeti.Probability.noncentralChiSquaredMeasure k
      ((k : ℝ) * (1 - d / σ ^ 2)).toNNReal) ((k : ℝ) * (d / σ ^ 2)) := by
  have : NeZero k := ⟨by omega⟩
  let QZ := sphericalReproductionMeasure k (σ ^ 2 - d); let PS := gaussianSourceMeasure k σ
  let Cov : Set (Euc k × Euc k) := {zs | zs.1 ∈ distortionBall d zs.2}
  have hCov : MeasurableSet Cov :=
    (isClosed_le ((continuous_snd.sub continuous_fst).norm.pow 2) continuous_const).measurableSet
  have hlhs : ((QZ.prod PS) Cov).toReal = singleBallCoverProb k σ d := by
    rw [Measure.prod_apply_symm hCov]
    have hzero : ∀ᵐ s ∂PS, s ≠ 0 := by
      rw [ae_iff]; simpa [PS] using gaussianSourceMeasure_singleton_zero hk hσ
    have hae_s : (fun s ↦ QZ ((fun z ↦ (z, s)) ⁻¹' Cov)) =ᵐ[PS]
        fun s ↦ ENNReal.ofReal (sphericalCapProb k σ d (normalizedSourceEnergy σ s)) := by
      filter_upwards [hzero] with s hs
      rw [show (fun z ↦ (z, s)) ⁻¹' Cov = distortionBall d s from rfl,
        ← ENNReal.ofReal_toReal (measure_ne_top QZ _), ← measureReal_def,
        sphericalReproductionMeasure_distortionBall_eq_sphericalCapProb hk hσ hd hs]
    have hf_meas : Measurable fun s : Euc k ↦
        ENNReal.ofReal (sphericalCapProb k σ d (normalizedSourceEnergy σ s)) :=
      ((measurable_sphericalCapProb hk σ d).comp
        (measurable_normalizedSourceEnergy k σ)).ennreal_ofReal
    rw [lintegral_congr_ae hae_s, ← integral_toReal hf_meas.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        ENNReal.toReal_ofReal (sphericalCapProb_nonneg k σ d _)),
      integral_comp_normalizedSourceEnergy hk hσ (measurable_sphericalCapProb hk σ d) ⟨1, fun υ _ ↦
        by rw [abs_of_nonneg (sphericalCapProb_nonneg k σ d υ)]
           exact sphericalCapProb_le_one k σ d υ⟩, singleBallCoverProb_def]
  rw [← hlhs, Measure.prod_apply hCov,
    ← integral_toReal (measurable_measure_prodMk_left hCov).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  have hae_z : (fun z ↦ (PS (Prod.mk z ⁻¹' Cov)).toReal) =ᵐ[QZ] fun _ ↦
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure k
        ((k : ℝ) * (1 - d / σ ^ 2)).toNNReal) ((k : ℝ) * (d / σ ^ 2)) := by
    filter_upwards [ae_norm_sq_sphericalReproductionMeasure (k := k) (sub_nonneg.mpr hd.2.le)]
      with z hz
    have hpre : Prod.mk z ⁻¹' Cov = distortionBall d z := by
      ext s
      change z ∈ distortionBall d s ↔ s ∈ distortionBall d z
      exact distortionBall_symm
    rw [hpre, ← measureReal_def,
      gaussianSourceMeasure_real_distortionBall_eq_cdf_noncentralChiSquared hσ hd.2.le hz]
  rw [integral_congr_ae hae_z, integral_const, probReal_univ, one_smul]

/-- Single-reproduction covering identity for every codeword on `‖z‖^2 = k * (σ^2 - d)`. -/
theorem gaussianSourceMeasure_real_distortionBall_eq_singleBallCoverProb {k : ℕ} (hk : 1 ≤ k)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    {z : EuclideanSpace ℝ (Fin k)} (hz : ‖z‖ ^ 2 = (k : ℝ) * (σ ^ 2 - d)) :
    (gaussianSourceMeasure k σ).real (distortionBall d z) = singleBallCoverProb k σ d := by
  rw [gaussianSourceMeasure_real_distortionBall_eq_cdf_noncentralChiSquared hσ hd.2.le hz,
    ← singleBallCoverProb_eq_cdf_noncentralChiSquared hk hσ hd]

/-- Strict open-interval bound `singleBallCoverProb k σ d ∈ (0, 1)`. -/
theorem singleBallCoverProb_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo 0 (σ ^ 2)) : singleBallCoverProb k σ d ∈ Ioo (0 : ℝ) 1 := by
  rw [singleBallCoverProb_eq_cdf_noncentralChiSquared hk hσ hd]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  exact ⟨TauCeti.Probability.cdf_noncentralChiSquaredMeasure_pos _
      (mul_pos hk_pos (div_pos hd.1 (sq_pos_of_pos hσ))),
    TauCeti.Probability.cdf_noncentralChiSquaredMeasure_lt_one hk_pos.le (Or.inl hk_pos.ne') _⟩

/-! ### 2. Finite-codebook BLEC channel coding -/

/-- Finite channel codebook space $(\mathcal{X}^n)^M$ of `M` blocklength-`n` channel codewords. -/
abbrev SSCCChannelCodebook (m n M : ℕ) : Type := Fin M → Fin n → BlockSymbol m

/-- Product law $\bigotimes_{u=1}^M \mathrm{Unif}(\mathcal{X}^n)$ of `M` i.i.d. codewords. -/
def ssccChannelCodebookLaw (m n M : ℕ) : Measure (SSCCChannelCodebook m n M) :=
  Measure.pi fun _ : Fin M ↦ (blecUniformInput m n).toMeasure

lemma ssccChannelCodebookLaw_def (m n M : ℕ) :
    ssccChannelCodebookLaw m n M = Measure.pi fun _ : Fin M ↦ (blecUniformInput m n).toMeasure := by
  rw [ssccChannelCodebookLaw]

/-- `ssccChannelCodebookLaw m n M` is a probability measure. -/
instance instIsProbabilityMeasureSSCCChannelCodebookLaw (m n M : ℕ) :
    IsProbabilityMeasure (ssccChannelCodebookLaw m n M) := by
  rw [ssccChannelCodebookLaw_def]; infer_instance

/-- Minimum-index consistency decoder outputting the smallest `u : Fin M` consistent with `y`. -/
def ssccChannelDec {m n M : ℕ} [NeZero M] (ωc : SSCCChannelCodebook m n M)
    (y : Fin n → ErasureSymbol m) : Fin M := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter fun u ↦ IsDecoderConsistent (ωc u) y
  exact if h : S.Nonempty then S.min' h else 0

/-- Deterministic `(n, M)` channel code induced by codebook realization `ωc`. -/
def ssccChannelCode {m n M : ℕ} [NeZero M] (ωc : SSCCChannelCodebook m n M) :
    DeterministicChannelCode m n M := ⟨ωc, ssccChannelDec ωc⟩

lemma ssccChannelCode_def {m n M : ℕ} [NeZero M] (ωc : SSCCChannelCodebook m n M) :
    ssccChannelCode ωc = ⟨ωc, ssccChannelDec ωc⟩ := by rw [ssccChannelCode]

@[simp] theorem ssccChannelCode_encoder {m n M : ℕ} [NeZero M]
    (ωc : SSCCChannelCodebook m n M) :
    (ssccChannelCode ωc).encoder = ωc := by rw [ssccChannelCode]

@[simp] theorem ssccChannelCode_decoder {m n M : ℕ} [NeZero M]
    (ωc : SSCCChannelCodebook m n M) :
    (ssccChannelCode ωc).decoder = ssccChannelDec ωc := by rw [ssccChannelCode]

/-- `ssccChannelDec` recovers `t` from `blecMaskOutput A (ωc t)` iff no `u < t` agrees on `A`. -/
theorem ssccChannelDec_blecMaskOutput_eq_self_iff {m n M : ℕ} [NeZero M]
    (ωc : SSCCChannelCodebook m n M) (A : Finset (Fin n)) (t : Fin M) :
    ssccChannelDec ωc (blecMaskOutput A (ωc t)) = t ↔
      ∀ u : Fin M, u < t → ¬ IsDecoderConsistent (ωc u) (blecMaskOutput A (ωc t)) := by
  classical
  have ht := isDecoderConsistent_blecMaskOutput A (ωc t)
  exact (fin_min_index_iff (fun u ↦ IsDecoderConsistent (ωc u) (blecMaskOutput A (ωc t)))
    ⟨t, ht⟩).trans ⟨And.right, fun h ↦ ⟨ht, h⟩⟩

private lemma isDecoderConsistent_blecMaskOutput_iff {m n : ℕ} (A : Finset (Fin n))
    (x₁ x₂ : Fin n → BlockSymbol m) :
    IsDecoderConsistent x₁ (blecMaskOutput A x₂) ↔ ∀ i ∈ A, x₁ i = x₂ i := by
  rw [isDecoderConsistent_iff]
  refine ⟨fun h i hi ↦ h i (x₂ i) (by simp [blecMaskOutput_apply, hi]), fun h i z hy ↦ ?_⟩
  by_cases hi : i ∈ A
  · simp only [blecMaskOutput_apply, hi, ↓reduceIte, ErasureSymbol.block.injEq] at hy
    rw [h i hi, hy]
  · simp [blecMaskOutput_apply, hi] at hy

private lemma blecUniformInput_inconsistent_prob {m n : ℕ} (A : Finset (Fin n))
    (x₀ : Fin n → BlockSymbol m) :
    (blecUniformInput m n).toMeasure
        {x₁ : Fin n → BlockSymbol m | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)} =
      ENNReal.ofReal (1 - ((2 : ℝ) ^ (m * A.card))⁻¹) := by
  classical
  let PX := (blecUniformInput m n).toMeasure
  let Cset : Set (Fin n → BlockSymbol m) := {x₁ | IsDecoderConsistent x₁ (blecMaskOutput A x₀)}
  let eqv : {x₁ : Fin n → BlockSymbol m // ∀ i ∈ A, x₁ i = x₀ i} ≃
      (∀ _ : {i : Fin n // i ∉ A}, BlockSymbol m) :=
    ⟨fun x ⟨i, _⟩ ↦ x.1 i, fun g ↦ ⟨fun i ↦ if hi : i ∈ A then x₀ i else g ⟨i, hi⟩,
      fun _ hi ↦ by simp [hi]⟩,
      fun ⟨_, hx⟩ ↦ Subtype.ext (funext fun i ↦ by by_cases hi : i ∈ A <;> simp [hi, hx]),
      fun _ ↦ funext fun ⟨_, hi⟩ ↦ by simp [hi]⟩
  have hcard_compl : Fintype.card {i : Fin n // i ∉ A} = n - A.card := by
    rw [show Fintype.card {i : Fin n // i ∉ A} = Aᶜ.card by simpa using Fintype.card_coe Aᶜ,
      Finset.card_compl, Fintype.card_fin]
  have hcard_sub : Fintype.card Cset = 2 ^ (m * (n - A.card)) :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun x₁ ↦
      isDecoderConsistent_blecMaskOutput_iff A x₁ x₀)).trans
      ((Fintype.card_congr eqv).trans (by simp [hcard_compl, ← pow_mul]))
  have hPX_C : PX Cset = ((2 : ℝ≥0∞) ^ (m * A.card))⁻¹ := by
    rw [PMF.toMeasure_apply_fintype, show (∑ x₁, Cset.indicator (blecUniformInput m n) x₁) =
        (Fintype.card Cset : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (m * n))⁻¹ by
      simp_rw [Set.indicator_apply, blecUniformInput_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast; exact (Fintype.card_ofFinset _ fun _ ↦ Finset.mem_filter_univ _).symm,
      hcard_sub, Nat.cast_pow, Nat.cast_ofNat, show m * n = m * (n - A.card) + m * A.card by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ A)], pow_add,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m * A.card) := by positivity
  change PX Csetᶜ = _
  rw [prob_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _), hPX_C,
    ENNReal.ofReal_sub 1 (inv_nonneg.mpr hpow_pos.le), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hpow_pos, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- Conditional correct-decoding probability given unerased block mask `A` and message `t`. -/
theorem ssccChannelCodebookLaw_conditional_successProb {m n M : ℕ} [NeZero M]
    (A : Finset (Fin n)) (t : Fin M) :
    (ssccChannelCodebookLaw m n M).real
        {ωc | (ssccChannelCode ωc).decoder
          (blecMaskOutput A ((ssccChannelCode ωc).encoder t)) = t} =
      (1 - ((2 : ℝ) ^ (m * A.card))⁻¹) ^ (t : ℕ) := by
  classical
  let PX := (blecUniformInput m n).toMeasure
  let f (x₀ : Fin n → BlockSymbol m) (u : Fin M) : Set (Fin n → BlockSymbol m) :=
    if u = t then {x₀} else if u < t then {x₁ | ¬ IsDecoderConsistent x₁ (blecMaskOutput A x₀)}
    else Set.univ
  let cell (x₀ : Fin n → BlockSymbol m) : Set (SSCCChannelCodebook m n M) := Set.univ.pi (f x₀)
  have hcell_disj : Pairwise fun x₁ x₂ ↦ Disjoint (cell x₁) (cell x₂) := fun x₁ x₂ hne ↦
    Set.disjoint_iff.mpr fun ωc hωc ↦ hne
      ((by simpa [cell, f] using hωc.1 t trivial : ωc t = x₁).symm.trans
        (by simpa [cell, f] using hωc.2 t trivial))
  have hset_eq : {ωc : SSCCChannelCodebook m n M | (ssccChannelCode ωc).decoder
        (blecMaskOutput A ((ssccChannelCode ωc).encoder t)) = t} =
      ⋃ x₀ : Fin n → BlockSymbol m, cell x₀ := by
    ext ωc; simp only [mem_ofPred_eq, ssccChannelCode_decoder, ssccChannelCode_encoder,
      ssccChannelDec_blecMaskOutput_eq_self_iff, mem_iUnion, cell, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun h ↦ ⟨ωc t, fun u ↦ ?_⟩, fun ⟨x₀, hx₀⟩ u hlt ↦ ?_⟩
    · by_cases hut : u = t; · simp [f, hut]
      by_cases hlt : u < t
      · dsimp only [f]; simp only [hut, hlt, ↓reduceIte, mem_ofPred_eq]; exact h u hlt
      · simp [f, hut, hlt]
    · have hxt : ωc t = x₀ := by simpa [f] using hx₀ t
      have hxu := hx₀ u; dsimp only [f] at hxu
      simp only [hlt.ne, ↓reduceIte, hlt, mem_ofPred_eq] at hxu; rwa [hxt]
  let q : ℝ := 1 - ((2 : ℝ) ^ (m * A.card))⁻¹
  have hq_nonneg : 0 ≤ q :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hcell_prob (x₀) : ssccChannelCodebookLaw m n M (cell x₀) =
      PX {x₀} * ENNReal.ofReal (q ^ (t : ℕ)) := by
    rw [ssccChannelCodebookLaw_def, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    dsimp only [f]; simp only [↓reduceIte]; congr 1
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase t)
      (fun u : Fin M ↦ u < t) (fun u ↦ PX (f x₀ u))).symm
    have hge : ∏ u ∈ (Finset.univ.erase t).filter (fun u : Fin M ↦ ¬ u < t), PX (f x₀ u) = 1 :=
      Finset.prod_eq_one fun u hu ↦ by
        have hne : u ≠ t := Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1
        have hnlt : ¬ u < t := (Finset.mem_filter.mp hu).2
        simp [f, hne, hnlt]
    have hlt_set : (Finset.univ.erase t).filter (fun u : Fin M ↦ u < t) = Finset.Iio t := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_Iio]
      exact ⟨And.right, fun h ↦ ⟨⟨h.ne, trivial⟩, h⟩⟩
    have hlt_prod : ∏ u ∈ Finset.Iio t, PX (f x₀ u) = ENNReal.ofReal (q ^ (t : ℕ)) := by
      calc ∏ u ∈ Finset.Iio t, PX (f x₀ u)
          = ∏ _u ∈ Finset.Iio t, ENNReal.ofReal q := Finset.prod_congr rfl fun u hu ↦ by
            have hlt : u < t := Finset.mem_Iio.mp hu
            dsimp only [f]; simp only [hlt.ne, hlt, ↓reduceIte]
            exact blecUniformInput_inconsistent_prob A x₀
        _ = ENNReal.ofReal (q ^ (t : ℕ)) := by
            rw [Finset.prod_const, Fin.card_Iio, ENNReal.ofReal_pow hq_nonneg]
    rw [hsplit, hge, mul_one, hlt_set, hlt_prod]
  rw [hset_eq, measureReal_def,
    measure_iUnion hcell_disj fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _, tsum_fintype]
  simp_rw [hcell_prob, ← Finset.sum_mul]
  have huniv : PX Set.univ = 1 := measure_univ; rw [PMF.toMeasure_apply_fintype] at huniv
  rw [show (∑ x₀ : Fin n → BlockSymbol m, PX {x₀}) = 1 by
      simpa [PX, PMF.toMeasure_apply_singleton] using huniv,
    one_mul, ENNReal.toReal_ofReal (pow_nonneg hq_nonneg _)]

private lemma geom_avg_eq (M : ℕ) (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, (1 - c) ^ k = (1 - (1 - c) ^ M) / ((M : ℝ) * c) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  field_simp [hM_pos.ne', hc.ne']; linarith [geom_sum_mul_neg (1 - c) M]

/-- Conditional uniform-message success probability given unerased block mask `A`. -/
theorem ssccChannelCodebookLaw_pattern_successProb {m n M : ℕ} (hM : 1 ≤ M) [NeZero M]
    (A : Finset (Fin n)) :
    (1 / (M : ℝ)) * ∑ t : Fin M, (ssccChannelCodebookLaw m n M).real
        {ωc | (ssccChannelCode ωc).decoder
          (blecMaskOutput A ((ssccChannelCode ωc).encoder t)) = t} =
      (1 - (1 - ((2 : ℝ) ^ (m * A.card))⁻¹) ^ M) / ((M : ℝ) * ((2 : ℝ) ^ (m * A.card))⁻¹) := by
  simp_rw [ssccChannelCodebookLaw_conditional_successProb]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 - ((2 : ℝ) ^ (m * A.card))⁻¹) ^ k) M]
  exact geom_avg_eq M hM (by positivity)

/-- Ensemble-average uniform-message correct-decoding probability equals `ssccChannelSuccess`. -/
theorem integral_ssccChannelCode_successProb_eq {m n M : ℕ} (hM : 1 ≤ M) [NeZero M]
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    (∫ ωc, blecChannelSuccessProb (ssccChannelCode ωc) p ∂ssccChannelCodebookLaw m n M) =
      ssccChannelSuccess m n M p := by
  classical
  let PΩ := ssccChannelCodebookLaw m n M
  let wA (A : Finset (Fin n)) : ℝ := (∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i
  let Ok (t : Fin M) (A : Finset (Fin n)) : Set (SSCCChannelCodebook m n M) :=
    {ωc | (ssccChannelCode ωc).decoder
      (blecMaskOutput A ((ssccChannelCode ωc).encoder t)) = t}
  have hω_sum (ωc : SSCCChannelCodebook m n M) :
      blecChannelSuccessProb (ssccChannelCode ωc) p =
        (1 / (M : ℝ)) * ∑ t : Fin M, ∑ A : Finset (Fin n),
          wA A * (Ok t A).indicator (fun _ ↦ (1 : ℝ)) ωc := by
    rw [blecChannelSuccessProb_def]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [measureReal_def, blecBlockChannel_eq_map_blecMaskOutput m n hp, toMeasure_map_fintype,
      ENNReal.toReal_sum fun A _ ↦ by
        rw [Set.indicator_apply]; split_ifs
        · exact ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top)
        · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hnn : 0 ≤ wA A := mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (hp _).2)
      (Finset.prod_nonneg fun _ _ ↦ (hp _).1)
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hdec : ωc ∈ Ok t A
    · simp only [mem_preimage, show blecMaskOutput A ((ssccChannelCode ωc).encoder t) ∈
          {y | (ssccChannelCode ωc).decoder y = t} from hdec, hdec, ↓reduceIte,
        blecErasureSetPMF_apply hp, ENNReal.toReal_ofReal hnn, mul_one, wA]
    · simp only [mem_preimage, show blecMaskOutput A ((ssccChannelCode ωc).encoder t) ∉
          {y | (ssccChannelCode ωc).decoder y = t} from hdec, hdec, ↓reduceIte,
        ENNReal.toReal_zero, mul_zero]
  have hinner (t : Fin M) :
      (∫ ωc, ∑ A : Finset (Fin n), wA A * (Ok t A).indicator (fun _ ↦ (1 : ℝ)) ωc ∂PΩ) =
        ∑ A : Finset (Fin n), wA A * PΩ.real (Ok t A) := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [integral_const_mul,
      integral_indicator_const (1 : ℝ) (DiscreteMeasurableSpace.forall_measurableSet _),
      smul_eq_mul, mul_one]
  have hint_t :
      (∫ ωc, blecChannelSuccessProb (ssccChannelCode ωc) p ∂PΩ) =
        (1 / (M : ℝ)) * ∑ t : Fin M, ∑ A : Finset (Fin n), wA A * PΩ.real (Ok t A) := by
    simp_rw [hω_sum]; rw [integral_const_mul,
      integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ hinner t
  change (∫ ωc, blecChannelSuccessProb (ssccChannelCode ωc) p ∂PΩ) = _
  rw [hint_t, show (1 / (M : ℝ)) * (∑ t : Fin M, ∑ A : Finset (Fin n), wA A * PΩ.real (Ok t A)) =
      ∑ A : Finset (Fin n), wA A * ((1 / (M : ℝ)) * ∑ t : Fin M, PΩ.real (Ok t A)) by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  dsimp only [PΩ, Ok, wA]; simp_rw [ssccChannelCodebookLaw_pattern_successProb hM]
  have huniv : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext A; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A),
      Finset.subset_univ A, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)))
      fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := fun _ _ _ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro A hA₁ hA₂
    exact hne ((Finset.mem_powersetCard.mp hA₁).2.symm.trans (Finset.mem_powersetCard.mp hA₂).2)
  rw [huniv, Finset.sum_biUnion hdisj, ssccChannelSuccess_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erasureCountPMF_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]

/-- Ensemble-average uniform-message error probability equals `1 - ssccChannelSuccess`. -/
theorem integral_ssccChannelCode_errorProb_eq {m n M : ℕ} (hM : 1 ≤ M) [NeZero M]
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    (∫ ωc, blecChannelErrorProb (ssccChannelCode ωc) p ∂ssccChannelCodebookLaw m n M) =
      1 - ssccChannelSuccess m n M p := by
  simp_rw [blecChannelErrorProb_def]
  rw [integral_sub (integrable_const 1) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_ssccChannelCode_successProb_eq hM hp]

/-- Two-sided range `ssccChannelSuccess m n M p ∈ [1 / M, 1]`. -/
theorem ssccChannelSuccess_mem_Icc {m n M : ℕ} (hM : 1 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    ssccChannelSuccess m n M p ∈ Icc (1 / (M : ℝ)) 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hterm (j) (_ : j ∈ Finset.range (n + 1)) :
      ((1 - (1 - ((2 : ℝ) ^ (m * j))⁻¹) ^ M) / ((M : ℝ) * ((2 : ℝ) ^ (m * j))⁻¹)) ∈
        Icc (1 / (M : ℝ)) 1 := by
    set c : ℝ := ((2 : ℝ) ^ (m * j))⁻¹; have hc_pos : 0 < c := by positivity
    have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    rw [← geom_avg_eq M hM hc_pos]; refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range M, (1 - c) ^ k :=
        (by simp : (1 : ℝ) = (1 - c) ^ 0).le.trans (Finset.single_le_sum
          (fun k _ ↦ pow_nonneg (sub_nonneg.mpr hc_le1) k) (Finset.mem_range.mpr (by omega)))
      nlinarith [one_div_pos.mpr hM_pos]
    · exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦
          pow_le_one₀ (sub_nonneg.mpr hc_le1) (sub_le_self 1 hc_pos.le)).trans (by simp))
        (one_div_nonneg.mpr hM_pos.le)).trans (one_div_mul_cancel hM_pos.ne').le
  rw [ssccChannelSuccess_def]; refine ⟨?_, ?_⟩
  · rw [show (1 / (M : ℝ)) = ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * (1 / (M : ℝ)) by
      rw [← Finset.sum_mul, sum_erasureCountPMF, one_mul]]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hterm j hj).1 (erasureCountPMF_nonneg hp j)
  · exact (Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hterm j hj).2 (erasureCountPMF_nonneg hp j)).trans
      (by simp [sum_erasureCountPMF])

/-- For `M ≥ 2`, the affine channel weight `ssccEta m n M p` lies in `[0, 1]`. -/
theorem ssccEta_mem_Icc {m n M : ℕ} (hM : 2 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) : ssccEta m n M p ∈ Icc (0 : ℝ) 1 := by
  have hH := ssccChannelSuccess_mem_Icc (m := m) (by omega : 1 ≤ M) hp
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMH_ge1 : 1 ≤ (M : ℝ) * ssccChannelSuccess m n M p :=
    (mul_one_div_cancel hM_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hH.1 hM_pos.le)
  rw [ssccEta_def]
  exact ⟨div_nonneg (by linarith) hM1.le, (div_le_one hM1).mpr (by nlinarith [hH.2])⟩

/-- Existence of a deterministic `(n, M)` channel code achieving `1 - ssccChannelSuccess`. -/
theorem exists_deterministic_channel_code {m n M : ℕ} (hM : 1 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    ∃ Cc : DeterministicChannelCode m n M,
      blecChannelErrorProb Cc p ≤ 1 - ssccChannelSuccess m n M p ∧
        ssccChannelSuccess m n M p ≤ blecChannelSuccessProb Cc p := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨ωc, hωc⟩ := exists_ge_integral_prob (P := ssccChannelCodebookLaw m n M)
    (f := fun ωc ↦ blecChannelSuccessProb (ssccChannelCode ωc) p) Integrable.of_finite
  rw [integral_ssccChannelCode_successProb_eq hM hp] at hωc; refine ⟨ssccChannelCode ωc, ?_, hωc⟩
  rw [blecChannelErrorProb_def]; linarith

/-- Admissibility existence criterion for deterministic `(n, M)` channel codes. -/
theorem exists_channel_code_of_ssccChannelSuccess {m n M : ℕ} (hM : 1 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {εc : ℝ}
    (hεc : 1 - ssccChannelSuccess m n M p ≤ εc) :
    ∃ Cc : DeterministicChannelCode m n M, IsAdmissibleChannelCode Cc p εc :=
  let ⟨Cc, hCc, _⟩ := exists_deterministic_channel_code hM hp
  ⟨Cc, (isAdmissibleChannelCode_def Cc p εc).mpr (hCc.trans hεc)⟩

end Papers.arxiv_2609_38725
