module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2606_22406.Model

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Attention Weight Concentration and Auxiliary Derivative Bound

Formalizes Lemma 3 and Auxiliary Lemma from
Section 4.1 and Sections 7.3–7.4 of Lan V. Truong, *Asymptotic Signal Subspace Recovery in
Softmax Attention Models* (`arXiv:2606.22406v2`). For Lemma 4, see
`Papers/arxiv_2606_22406/ReducedObjective.lean`, `ReducedObjectiveDeriv.lean`, and
`ReducedObjectiveMonotonicity.lean`.

## Main declarations

* Lemma 3 (`AttentionLearningv6.tex:229-234`, Concentration of Attention Weights):
  - `inner_tokenMatrix_eq`: inner product decomposition `⟨x_i, q⟩ = v_i θ ⟨q, ξ⟩ + ⟨z_i, q⟩`.
  - `informativeAttentionNormSq_le`, `noiseAttentionNormSq_le`,
    `attentionNormSq_le_partition_ratio`: deterministic partition ratio upper bounds for
    `‖a(q, X)‖²` on `ℐ` and `𝒩_o`.
  - `ae_attentionNormSq_isBigO`, `ae_attentionNormSq_isBigO_of_const_temp`: almost-sure
    `O(L exp(β²) / (R (L - R)))` concentration bound via the Strong Law of Large Numbers.
  - `prob_attentionNormSq_gt_le`, `integral_attentionNormSq_le`: finite-sample Chebyshev
    concentration and expectation upper bound `O(L exp(β²) / (R (L - R)) + 1/R + 1/(L - R))`.
* Auxiliary Lemma:
  - `stdGaussianPi`, `softmaxWeight1D`, `softmaxNormSq1D`, `reducedAttentionNormSqMean`:
    reduced 1D Gaussian expectation `F_L(ρ) = 𝔼[‖a(q, X)‖²]`.
  - `integral_attentionNormSq_eq_reducedAttentionNormSqMean`: identity equating the ambient
    expectation `𝔼[‖a(q, X)‖²]` to `reducedAttentionNormSqMean`.
  - `hasDerivAt_reducedAttentionNormSqMean`, `abs_deriv_reducedAttentionNormSqMean_le`:
    differentiability under the integral sign and bound `|F_L'(ρ)| ≤ 4 |β| |θ| F_L(ρ)`.
  - `tendsto_deriv_reducedAttentionNormSqMean_zero`,
    `tendsto_deriv_reducedAttentionNormSqMean_zero_of_partition`: convergence `F_L'(ρ) → 0`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.1 & Section 7.3: `attentionNormSq_le_partition_ratio`,
    `ae_attentionNormSq_isBigO`, `ae_attentionNormSq_isBigO_of_const_temp`,
    `prob_attentionNormSq_gt_le`, `integral_attentionNormSq_le`.
  - Section 7.4: `reducedAttentionNormSqMean`,
    `hasDerivAt_reducedAttentionNormSqMean`, `abs_deriv_reducedAttentionNormSqMean_le`,
    `tendsto_deriv_reducedAttentionNormSqMean_zero`.

## Formalization Notes

None in this module (Lemma 4 cross-term notes and counterexamples are handled in
`Papers/arxiv_2606_22406/{ReducedObjectiveDeriv,ReducedObjectiveMonotonicity,ErrataLemma4FiniteR,
ErrataLemma4Asymptotic}.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Exponential Moment and Variance Helpers -/

section GaussianHelpers

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_exp_mul_gaussianReal (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t

private lemma integral_exp_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) (t : ℝ) :
    ∫ ω, Real.exp (t * G ω) ∂P = Real.exp (t ^ 2 / 2) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 1) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [← integral_exp_mul_gaussianReal t, ← hG.integral_comp hmeas]; rfl

private lemma integrable_exp_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * G ω)) P :=
  hG.integrable_comp (integrable_exp_mul_gaussianReal t)

private lemma memLp_two_exp_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) (t : ℝ) :
    MemLp (fun ω ↦ Real.exp (t * G ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * G ω)) P :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp_aemeasurable
      hG.aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun ω ↦ (Real.exp (t * G ω)) ^ 2) = fun ω ↦ Real.exp ((2 * t) * G ω) := by
    ext ω; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq]; exact integrable_exp_mul_of_hasLaw hG (2 * t)

private lemma variance_exp_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) (t : ℝ) :
    variance (fun ω ↦ Real.exp (t * G ω)) P = Real.exp (2 * t ^ 2) - Real.exp (t ^ 2) := by
  rw [variance_eq_sub (memLp_two_exp_mul_of_hasLaw hG t)]
  have hsq : ((fun ω ↦ Real.exp (t * G ω)) ^ 2) = fun ω ↦ Real.exp ((2 * t) * G ω) := by
    ext ω; simp only [Pi.pow_apply, sq, ← Real.exp_add]; congr 1; ring
  rw [hsq, integral_exp_mul_of_hasLaw hG (2 * t), integral_exp_mul_of_hasLaw hG t]
  have e1 : (2 * t) ^ 2 / 2 = 2 * t ^ 2 := by ring
  have e2 : Real.exp (t ^ 2 / 2) ^ 2 = Real.exp (t ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]

private lemma integrable_exp_abs_mul_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_norm)).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (|c| * x) + Real.exp (-|c| * x))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal |c|).add (integrable_exp_mul_gaussianReal (-|c|))
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  refine (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg x))).trans ?_
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-|c| * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|c| * x)]

private lemma integral_exp_neg_mul_abs_gaussianReal_pos (B : ℝ) :
    0 < ∫ x : ℝ, Real.exp (-B * |x|) ∂(gaussianReal 0 1) := by
  have hpos : ∀ x : ℝ, 0 < Real.exp (-B * |x|) := fun _ ↦ Real.exp_pos _
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le)
    (integrable_exp_abs_mul_gaussianReal (-B))]
  have hsupp : Function.support (fun x : ℝ ↦ Real.exp (-B * |x|)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private lemma variance_finset_sum_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⟂ᵢ[P] f j) :
    variance (fun ω ↦ ∑ i ∈ s, f i ω) P = ∑ i ∈ s, variance (f i) P := by
  classical
  rw [variance_fun_sum' hf]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hf i hi).aestronglyMeasurable.aemeasurable
  · intro j hj hij; exact (hind i hi j hj hij.symm).covariance_eq_zero (hf i hi) (hf j hj)
  · intro hi'; exact absurd hi hi'

private lemma memLp_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasLaw_inner_vec_of_isStdGaussianVec {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) (u : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ inner ℝ u (z ω)) (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) P := by
  classical
  have : IsProbabilityMeasure P := (hz.1 0).isProbabilityMeasure
  let v : Fin d → NNReal := fun c ↦ NNReal.mk ((u c) ^ 2) (sq_nonneg _)
  have hsum_law : ∀ s : Finset (Fin d),
      HasLaw (fun ω ↦ ∑ c ∈ s, u c * z ω c) (gaussianReal 0 (∑ c ∈ s, v c)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨aemeasurable_const, by simp [gaussianReal_zero_var]⟩
    | @insert a s ha ih =>
      have ha_law : HasLaw (fun ω ↦ u a * z ω a) (gaussianReal 0 (v a)) P := by
        simpa [mul_zero, mul_one] using gaussianReal_const_mul (hz.1 a) (u a)
      have hind_all : iIndepFun (fun c ω ↦ u c * z ω c) P :=
        hz.2.comp (fun c x ↦ u c * x) (fun c ↦ measurable_const.mul measurable_id)
      have hind_pair : IndepFun (fun ω ↦ u a * z ω a) (fun ω ↦ ∑ c ∈ s, u c * z ω c) P := by
        have hsum := (hind_all.indepFun_finsetSum_of_notMem₀
          (fun c ↦ (hz.1 c).aemeasurable.const_mul (u c)) ha).symm
        have heq_s : (∑ j ∈ s, fun ω ↦ u j * z ω j) = fun ω ↦ ∑ c ∈ s, u c * z ω c := by
          ext ω; simp
        rwa [heq_s] at hsum
      have hadd : HasLaw ((fun ω ↦ u a * z ω a) + (fun ω ↦ ∑ c ∈ s, u c * z ω c))
          (gaussianReal (0 + 0) (v a + ∑ c ∈ s, v c)) P :=
        ⟨ha_law.aemeasurable.add ih.aemeasurable,
          gaussianReal_add_gaussianReal_of_indepFun hind_pair ha_law ih⟩
      rw [zero_add, ← Finset.sum_insert ha] at hadd
      exact hadd.congr (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])
  have huniv := hsum_law Finset.univ
  have hv : (∑ c : Fin d, v c) = NNReal.mk (‖u‖ ^ 2) (sq_nonneg _) := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_mk, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
  have hinner : (fun ω ↦ inner ℝ u (z ω)) = fun ω ↦ ∑ c : Fin d, u c * z ω c := by
    ext ω; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]
  rw [hv] at huniv; rwa [hinner]

private lemma hasLaw_inner_of_isStdGaussianVec {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) :
    HasLaw (fun ω ↦ inner ℝ q (z ω)) (gaussianReal 0 1) P := by
  have hd : NeZero d := ⟨by
    rintro rfl
    have hq0 : q = 0 := Subsingleton.elim q 0
    rw [hq0, norm_zero] at hq
    norm_num at hq⟩
  have h := hasLaw_inner_vec_of_isStdGaussianVec hz q
  have h1 : (⟨‖q‖ ^ 2, sq_nonneg _⟩ : NNReal) = 1 := by ext; simp [hq]
  rwa [h1] at h

private lemma iid_inner_of_isTokenNoise {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) :
    (∀ i : Fin L, HasLaw (fun ω ↦ inner ℝ q (z ω i)) (gaussianReal 0 1) P) ∧
      iIndepFun (fun i ω ↦ inner ℝ q (z ω i)) P :=
  ⟨fun i ↦ hasLaw_inner_of_isStdGaussianVec (hz.1 i) hq,
    hz.2.comp (fun _ v ↦ inner ℝ q v) fun _ ↦ (innerSL ℝ q).continuous.measurable⟩

private lemma strong_law_gaussian_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ} (hG : ∀ k, HasLaw (G k) (gaussianReal 0 1) P)
    (hind : iIndepFun G P) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f (gaussianReal 0 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, f (G k ω)) / (m : ℝ))
      atTop (𝓝 (∫ x : ℝ, f x ∂(gaussianReal 0 1))) := by
  have hmean : P[fun ω ↦ f (G 0 ω)] = ∫ x : ℝ, f x ∂(gaussianReal 0 1) := by
    change ∫ ω, (f ∘ G 0) ω ∂P = _
    rw [(hG 0).integral_comp hf_meas.aestronglyMeasurable]
  have hslln := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ f (G k ω))
    ((hG 0).integrable_comp hf_int)
    (fun i j hij ↦ (hind.indepFun hij).comp hf_meas hf_meas)
    (fun k ↦ ((hG k).identDistrib (hG 0)).comp hf_meas)
  rwa [hmean] at hslln

private lemma tendsto_sum_ratio_of_slln {a b : ℕ → ℝ} {R : ℕ → ℕ} {μ₁ μ₂ : ℝ}
    (ha : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, a k) / (m : ℝ)) atTop (𝓝 μ₁))
    (hb : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, b k) / (m : ℝ)) atTop (𝓝 μ₂))
    (hμ₂ : μ₂ ≠ 0) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (R n : ℝ) * ((∑ k ∈ Finset.range (R n), a k) / (∑ k ∈ Finset.range (R n), b k) ^ 2))
      atTop (𝓝 (μ₁ / μ₂ ^ 2)) := by
  refine ((ha.comp hR).div ((hb.comp hR).pow 2) (pow_ne_zero 2 hμ₂)).congr' ?_
  filter_upwards [hR.eventually_ge_atTop 1] with n hn
  have hR_pos : (0 : ℝ) < (R n : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp [Function.comp_def, Pi.div_apply, Pi.pow_apply]
  field_simp [hR_pos.ne']

private lemma probReal_abs_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω - P[X]|} ≤ variance X P / ε ^ 2 := by
  rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff
    (div_nonneg (variance_nonneg X P) (sq_nonneg ε)),
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact meas_ge_le_variance_div_sq hX hε

private lemma sum_bij_partition {L : ℕ} {s : Finset (Fin L)} {ι : Fin L → ℕ}
    (hι : Set.BijOn ι s (Finset.range s.card)) (f : Fin L → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ i ∈ s, f i = g (ι i)) :
    ∑ i ∈ s, f i = ∑ k ∈ Finset.range s.card, g k :=
  Finset.sum_bij (fun i _ ↦ ι i) (fun i hi ↦ hι.mapsTo hi)
    (fun _ hi₁ _ hi₂ h ↦ hι.injOn hi₁ hi₂ h)
    (fun k hk ↦ by simpa [Finset.mem_coe] using hι.surjOn (by simpa [Finset.mem_coe] using hk))
    hfg

private lemma hasLaw_innerPi_of_isTokenNoise {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) :
    HasLaw (fun ω (i : Fin L) ↦ inner ℝ (z ω i) q)
      (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) P := by
  have hG := iid_inner_of_isTokenNoise hz hq
  have hind : iIndepFun (fun i ω ↦ inner ℝ (z ω i) q) P := by
    have heq : (fun i ω ↦ inner ℝ (z ω i) q) = fun i ω ↦ inner ℝ q (z ω i) := by
      ext i ω; exact real_inner_comm _ _
    rw [heq]; exact hG.2
  exact hind.hasLaw_pi fun i ↦ by simpa [real_inner_comm] using hG.1 i

private lemma integrable_pow_mul_exp_gaussianReal (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) (gaussianReal 0 1) :=
    ((measurable_id.pow_const n).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦
      (n.factorial : ℝ) * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal (t + 1)).add
      (integrable_exp_mul_gaussianReal (t - 1))).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : |x| ^ n ≤ (n.factorial : ℝ) * Real.exp |x| := by
    have hmul := mul_le_mul_of_nonneg_left h1 hfac.le
    rwa [mul_div_cancel₀ _ hfac.ne'] at hmul
  have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  have hpow : |x| ^ n ≤ (n.factorial : ℝ) * (Real.exp x + Real.exp (-x)) :=
    h2.trans (mul_le_mul_of_nonneg_left hexp hfac.le)
  calc |x| ^ n * Real.exp (t * x)
      ≤ ((n.factorial : ℝ) * (Real.exp x + Real.exp (-x))) * Real.exp (t * x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = (n.factorial : ℝ) * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by
        have e1 : Real.exp x * Real.exp (t * x) = Real.exp ((t + 1) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-x) * Real.exp (t * x) = Real.exp ((t - 1) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((n.factorial : ℝ) * (Real.exp x + Real.exp (-x))) * Real.exp (t * x)
            = (n.factorial : ℝ) * (Real.exp x * Real.exp (t * x) +
                Real.exp (-x) * Real.exp (t * x)) := by ring
          _ = (n.factorial : ℝ) * (Real.exp ((t + 1) * x) + Real.exp ((t - 1) * x)) := by
              rw [e1, e2]

private lemma integrable_pow_mul_exp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (n : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ Z ω ^ n * Real.exp (t * Z ω)) P :=
  hZ.integrable_comp (integrable_pow_mul_exp_gaussianReal n t)

private lemma memLp_two_pow_mul_exp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (n : ℕ) (t : ℝ) :
    MemLp (fun ω ↦ Z ω ^ n * Real.exp (t * Z ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Z ω ^ n * Real.exp (t * Z ω)) P :=
    ((measurable_id.pow_const n).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).comp_aemeasurable
      hZ.aemeasurable |>.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun ω ↦ (Z ω ^ n * Real.exp (t * Z ω)) ^ 2) =
      fun ω ↦ Z ω ^ (2 * n) * Real.exp ((2 * t) * Z ω) := by
    ext ω; rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, sq, ← Real.exp_add]; congr 2; ring
  rw [hsq]
  exact integrable_pow_mul_exp_of_hasLaw hZ (2 * n) (2 * t)

private lemma integral_id_mul_exp_gaussianReal (t : ℝ) :
    ∫ x : ℝ, x * Real.exp (t * x) ∂(gaussianReal 0 1) = t * Real.exp (t ^ 2 / 2) := by
  have hd := hasDerivAt_integral_pow_mul_exp_real
    (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 1) (t := t) (by simp) 0
  simp only [id_eq, pow_zero, one_mul, zero_add, pow_one] at hd
  have hfn : (fun u : ℝ ↦ (gaussianReal 0 1)[fun x : ℝ ↦ Real.exp (u * x)]) =
      fun u : ℝ ↦ Real.exp (u ^ 2 / 2) := by
    ext u; simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
  rw [hfn] at hd
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
    have hinner : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
    convert (Real.hasDerivAt_exp (t ^ 2 / 2)).comp t hinner using 1
    · ext u; simp [div_eq_mul_inv]
    · ring
  simpa using hd.unique hd2

private lemma integral_exp_mul_id_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (t : ℝ) :
    ∫ ω, Real.exp (t * Z ω) * Z ω ∂P = t * Real.exp (t ^ 2 / 2) := by
  have hmeas : Measurable (fun x : ℝ ↦ x * Real.exp (t * x)) :=
    measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  calc ∫ ω, Real.exp (t * Z ω) * Z ω ∂P
      = ∫ ω, ((fun x : ℝ ↦ x * Real.exp (t * x)) ∘ Z) ω ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [mul_comm])
    _ = ∫ x : ℝ, x * Real.exp (t * x) ∂(gaussianReal 0 1) :=
          hZ.integral_comp hmeas.aestronglyMeasurable
    _ = t * Real.exp (t ^ 2 / 2) := integral_id_mul_exp_gaussianReal t

private lemma integral_id_gaussianReal : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
  simp

private lemma integral_sq_gaussianReal_one : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)

end GaussianHelpers

/-! ### 2. Reduced 1D Softmax Definitions and Lemma 3 -/

section ReducedDefs

/-- Standard isotropic Gaussian product measure `𝒩(0, I_L)` on `Fin L → ℝ`. -/
@[expose] noncomputable def stdGaussianPi (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ : Fin L ↦ gaussianReal 0 1

lemma stdGaussianPi_def (L : ℕ) :
    stdGaussianPi L = Measure.pi fun _ : Fin L ↦ gaussianReal 0 1 := rfl

private instance instIsProbabilityMeasureStdGaussianPi (L : ℕ) :
    IsProbabilityMeasure (stdGaussianPi L) := by
  dsimp [stdGaussianPi]; infer_instance

private lemma stdGaussianPi_isTokenNoise_single (L : ℕ) :
    IsTokenNoise (stdGaussianPi L)
      (fun (g : Fin L → ℝ) (i : Fin L) ↦ EuclideanSpace.single (0 : Fin 1) (g i)) := by
  refine ⟨fun i ↦ ⟨fun c ↦ ?_, iIndepFun.of_subsingleton⟩, ?_⟩
  · fin_cases c
    have heval : (fun g : Fin L → ℝ ↦
        (EuclideanSpace.single (0 : Fin 1) (g i)).ofLp ⟨0, Nat.zero_lt_one⟩) =
        fun g ↦ g i := by ext g; simp
    rw [heval]
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin L ↦ gaussianReal 0 1) i).map_eq⟩
  · have hsingle : Measurable (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
      have heq : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) =
          fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) 1 := by
        ext x j; fin_cases j; simp
      rw [heq]; exact (continuous_id.smul continuous_const).measurable
    exact iIndepFun_pi (μ := fun _ : Fin L ↦ gaussianReal 0 1)
      (X := fun _ (x : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) x) (fun _ ↦ hsingle.aemeasurable)

/-- One-dimensional reduced softmax attention weight
`a_i(ρ, g) = exp(β (θ v_i ρ + g_i)) / ∑_j exp(β (θ v_j ρ + g_j))`. -/
@[expose] noncomputable def softmaxWeight1D (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) : ℝ :=
  Real.exp (β * (θ * v i * ρ + g i)) /
    ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j))

lemma softmaxWeight1D_def (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) :
    softmaxWeight1D L β v θ ρ g i =
      Real.exp (β * (θ * v i * ρ + g i)) /
        ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j)) := rfl

/-- One-dimensional reduced squared Euclidean norm `S_L(ρ, g) = ∑_{i=1}^L a_i(ρ, g)²`. -/
@[expose] noncomputable def softmaxNormSq1D (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 2

lemma softmaxNormSq1D_def (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) (g : Fin L → ℝ) :
    softmaxNormSq1D L β v θ ρ g = ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 2 := rfl

/-- Expected squared Euclidean norm `F_L(ρ) = 𝔼_{g ~ 𝒩(0, I_L)}[S_L(ρ, g)]` of the softmax
attention vector (`AttentionLearningv6.tex:833`). -/
@[expose] noncomputable def reducedAttentionNormSqMean (L : ℕ) (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) : ℝ :=
  ∫ g : Fin L → ℝ, softmaxNormSq1D L β v θ ρ g ∂(stdGaussianPi L)

lemma reducedAttentionNormSqMean_def (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    reducedAttentionNormSqMean L β v θ ρ =
      ∫ g : Fin L → ℝ, softmaxNormSq1D L β v θ ρ g ∂(stdGaussianPi L) := rfl

private lemma softmaxDenom1D_pos {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : 0 < ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softmaxWeight1D_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) : 0 ≤ softmaxWeight1D L β v θ ρ g i :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

private lemma softmaxWeight1D_le_one {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) : softmaxWeight1D L β v θ ρ g i ≤ 1 := by
  rw [softmaxWeight1D_def, div_le_one (softmaxDenom1D_pos β v θ ρ g)]
  exact Finset.single_le_sum (f := fun j ↦ Real.exp (β * (θ * v j * ρ + g j)))
    (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)

private lemma sum_softmaxWeight1D_eq_one {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i = 1 := by
  simp only [softmaxWeight1D_def, ← Finset.sum_div]
  exact div_self (softmaxDenom1D_pos β v θ ρ g).ne'

private lemma softmaxNormSq1D_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) (g : Fin L → ℝ) :
    0 ≤ softmaxNormSq1D L β v θ ρ g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma softmaxNormSq1D_le_one {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : softmaxNormSq1D L β v θ ρ g ≤ 1 := by
  have hterm : ∀ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 2 ≤
      softmaxWeight1D L β v θ ρ g i := fun i ↦ by
    have h0 := softmaxWeight1D_nonneg β v θ ρ g i
    have h1 := softmaxWeight1D_le_one β v θ ρ g i
    nlinarith
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (sum_softmaxWeight1D_eq_one β v θ ρ g)

private lemma continuous_softmaxWeight1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (i : Fin L) : Continuous (fun g : Fin L → ℝ ↦ softmaxWeight1D L β v θ ρ g i) :=
  Continuous.div
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (continuous_apply i))))
    (continuous_finset_sum_real Finset.univ fun j _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (continuous_apply j))))
    (fun g ↦ (softmaxDenom1D_pos β v θ ρ g).ne')

private lemma continuous_softmaxNormSq1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Continuous (softmaxNormSq1D L β v θ ρ) :=
  continuous_finset_sum_real Finset.univ fun i _ ↦ (continuous_softmaxWeight1D β v θ ρ i).pow 2

private lemma integrable_softmaxNormSq1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Integrable (softmaxNormSq1D L β v θ ρ) (stdGaussianPi L) :=
  Integrable.of_bound (continuous_softmaxNormSq1D β v θ ρ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (softmaxNormSq1D_nonneg β v θ ρ g)]
      exact softmaxNormSq1D_le_one β v θ ρ g)

end ReducedDefs

section Lemma3

variable {d L : ℕ}

/-- Inner product projection of each mixture token `x_i = v_i θ ξ + z_i` onto a query `q`:
`⟨x_i, q⟩ = v_i θ ⟨q, ξ⟩ + ⟨z_i, q⟩`. -/
theorem inner_tokenMatrix_eq (v : Fin L → ℝ) (θ : ℝ) (ξ q : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    inner ℝ (tokenMatrix v θ ξ z i) q = v i * θ * inner ℝ q ξ + inner ℝ (z i) q := by
  rw [tokenMatrix_apply, inner_add_left, inner_smul_left]; simp [real_inner_comm]

/-- Deterministic partition upper bound on the informative attention squared norm
`∑_{i ∈ ℐ} a_i(q, X)²` (`AttentionLearningv6.tex:737`). -/
theorem informativeAttentionNormSq_le {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (hR : (informativeSet v).Nonempty) (β θ : ℝ) (ξ q : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ informativeSet v,
        (attentionWeight β q (tokenMatrix v θ ξ z) i) ^ 2 ≤
      (∑ i ∈ informativeSet v, Real.exp (2 * β * inner ℝ (z i) q)) /
        (∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (z i) q)) ^ 2 := by
  let X := tokenMatrix v θ ξ z
  let G : Fin L → ℝ := fun i ↦ inner ℝ (z i) q
  let ρ : ℝ := inner ℝ q ξ
  have hexp_inf : ∀ i ∈ informativeSet v,
      Real.exp (β * inner ℝ (X i) q) = Real.exp (β * θ * ρ) * Real.exp (β * G i) := fun i hi ↦ by
    rw [mem_informativeSet_iff] at hi
    have h1 : β * inner ℝ (X i) q = β * θ * ρ + β * G i := by
      dsimp [X, G, ρ]; rw [inner_add_left, inner_smul_left, hi]; simp [real_inner_comm]; ring
    rw [h1, Real.exp_add]
  have hden_ge : Real.exp (β * θ * ρ) * (∑ i ∈ informativeSet v, Real.exp (β * G i)) ≤
      softmaxDenom β q X := by
    rw [softmaxDenom_def, ← sum_informative_noise hv]
    have hinf_eq : ∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (X i) q) =
        Real.exp (β * θ * ρ) * (∑ i ∈ informativeSet v, Real.exp (β * G i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hexp_inf
    have hnoise_nn : 0 ≤ ∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (X j) q) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    linarith
  have hprod_pos : 0 < Real.exp (β * θ * ρ) * (∑ i ∈ informativeSet v, Real.exp (β * G i)) :=
    mul_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hR)
  calc ∑ i ∈ informativeSet v, (attentionWeight β q X i) ^ 2
      ≤ ∑ i ∈ informativeSet v,
          Real.exp (2 * β * G i) / (∑ k ∈ informativeSet v, Real.exp (β * G k)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have ha_le : attentionWeight β q X i ≤
            Real.exp (β * G i) / (∑ k ∈ informativeSet v, Real.exp (β * G k)) := by
          rw [attentionWeight_def, hexp_inf i hi]
          calc Real.exp (β * θ * ρ) * Real.exp (β * G i) / softmaxDenom β q X
              ≤ Real.exp (β * θ * ρ) * Real.exp (β * G i) /
                  (Real.exp (β * θ * ρ) * (∑ k ∈ informativeSet v, Real.exp (β * G k))) :=
                div_le_div_of_nonneg_left (by positivity) hprod_pos hden_ge
            _ = Real.exp (β * G i) / (∑ k ∈ informativeSet v, Real.exp (β * G k)) :=
                mul_div_mul_left _ _ (Real.exp_ne_zero _)
        have ha_nn : 0 ≤ attentionWeight β q X i := attentionWeight_nonneg β q X i
        calc (attentionWeight β q X i) ^ 2
            ≤ (Real.exp (β * G i) / (∑ k ∈ informativeSet v, Real.exp (β * G k))) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg ha_nn, abs_of_nonneg (by positivity)]; exact ha_le)
          _ = Real.exp (2 * β * G i) / (∑ k ∈ informativeSet v, Real.exp (β * G k)) ^ 2 := by
              rw [div_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ = (∑ i ∈ informativeSet v, Real.exp (2 * β * G i)) /
          (∑ k ∈ informativeSet v, Real.exp (β * G k)) ^ 2 := by rw [Finset.sum_div]

/-- Deterministic partition upper bound on the noise attention squared norm
`∑_{j ∈ 𝒩_o} a_j(q, X)²` (`AttentionLearningv6.tex:759`). -/
theorem noiseAttentionNormSq_le {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (hN : (noiseSet v).Nonempty) (β θ : ℝ) (ξ q : EuclideanSpace ℝ (Fin d))
    (z : Fin L → EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ noiseSet v,
        (attentionWeight β q (tokenMatrix v θ ξ z) j) ^ 2 ≤
      (∑ j ∈ noiseSet v, Real.exp (2 * β * inner ℝ (z j) q)) /
        (∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q)) ^ 2 := by
  let X := tokenMatrix v θ ξ z
  let G : Fin L → ℝ := fun j ↦ inner ℝ (z j) q
  have hexp_noise : ∀ j ∈ noiseSet v, Real.exp (β * inner ℝ (X j) q) = Real.exp (β * G j) :=
    fun j hj ↦ by
      rw [mem_noiseSet_iff] at hj
      dsimp [X, G]; rw [inner_add_left, inner_smul_left, hj]; simp
  have hden_ge : ∑ j ∈ noiseSet v, Real.exp (β * G j) ≤ softmaxDenom β q X := by
    rw [softmaxDenom_def, ← sum_informative_noise hv, Finset.sum_congr rfl hexp_noise]
    have hinf_nn : 0 ≤ ∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (X i) q) :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    linarith
  have hsumG_pos : 0 < ∑ j ∈ noiseSet v, Real.exp (β * G j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hN
  calc ∑ j ∈ noiseSet v, (attentionWeight β q X j) ^ 2
      ≤ ∑ j ∈ noiseSet v,
          Real.exp (2 * β * G j) / (∑ k ∈ noiseSet v, Real.exp (β * G k)) ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have ha_le : attentionWeight β q X j ≤
            Real.exp (β * G j) / (∑ k ∈ noiseSet v, Real.exp (β * G k)) := by
          rw [attentionWeight_def, hexp_noise j hj]
          exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hsumG_pos hden_ge
        have ha_nn : 0 ≤ attentionWeight β q X j := attentionWeight_nonneg β q X j
        calc (attentionWeight β q X j) ^ 2
            ≤ (Real.exp (β * G j) / (∑ k ∈ noiseSet v, Real.exp (β * G k))) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg ha_nn, abs_of_nonneg (by positivity)]; exact ha_le)
          _ = Real.exp (2 * β * G j) / (∑ k ∈ noiseSet v, Real.exp (β * G k)) ^ 2 := by
              rw [div_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ = (∑ j ∈ noiseSet v, Real.exp (2 * β * G j)) /
          (∑ k ∈ noiseSet v, Real.exp (β * G k)) ^ 2 := by rw [Finset.sum_div]

/-- Deterministic partition ratio bound for the full attention squared Euclidean norm
`‖a(q, X)‖² = ∑_{i=1}^L a_i(q, X)²` (Lemma 3, ,
`AttentionLearningv6.tex:693,737,759`). -/
theorem attentionNormSq_le_partition_ratio {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (hR : (informativeSet v).Nonempty) (hN : (noiseSet v).Nonempty)
    (β θ : ℝ) (ξ q : EuclideanSpace ℝ (Fin d)) (z : Fin L → EuclideanSpace ℝ (Fin d)) :
    attentionNormSq β q (tokenMatrix v θ ξ z) ≤
      (∑ i ∈ informativeSet v, Real.exp (2 * β * inner ℝ (z i) q)) /
          (∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (z i) q)) ^ 2 +
        (∑ j ∈ noiseSet v, Real.exp (2 * β * inner ℝ (z j) q)) /
          (∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q)) ^ 2 := by
  rw [attentionNormSq_def, ← sum_informative_noise hv]
  exact add_le_add (informativeAttentionNormSq_le hv hR β θ ξ q z)
    (noiseAttentionNormSq_le hv hN β θ ξ q z)

private lemma ae_tendsto_exp_ratio_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {zSeq : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
    (hz_law : ∀ k : ℕ, IsStdGaussianVec P (fun ω ↦ zSeq ω k))
    (hz_indep : iIndepFun (fun k ω ↦ zSeq ω k) P)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) (idx : ℕ → ℕ)
    (hidx : Function.Injective idx) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f_lo f_hi : ℝ → ℝ} (hlo_meas : Measurable f_lo) (hhi_meas : Measurable f_hi)
    (hlo_int : Integrable f_lo (gaussianReal 0 1))
    (hhi_int : Integrable f_hi (gaussianReal 0 1))
    (hlo_ne : (∫ x : ℝ, f_lo x ∂(gaussianReal 0 1)) ≠ 0)
    {C : ℝ} (hC : (∫ x : ℝ, f_hi x ∂(gaussianReal 0 1)) /
      (∫ x : ℝ, f_lo x ∂(gaussianReal 0 1)) ^ 2 < C) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (R n), f_hi (inner ℝ q (zSeq ω (idx k)))) /
        (∑ k ∈ Finset.range (R n), f_lo (inner ℝ q (zSeq ω (idx k)))) ^ 2 ≤
      C / (R n : ℝ) := by
  have hind : iIndepFun (fun k ω ↦ inner ℝ q (zSeq ω (idx k))) P :=
    (hz_indep.comp (fun _ v' ↦ inner ℝ q v')
      fun _ ↦ (innerSL ℝ q).continuous.measurable).precomp hidx
  have hlaw : ∀ k, HasLaw (fun ω ↦ inner ℝ q (zSeq ω (idx k))) (gaussianReal 0 1) P :=
    fun k ↦ hasLaw_inner_of_isStdGaussianVec (hz_law (idx k)) hq
  filter_upwards [strong_law_gaussian_seq hlaw hind hlo_meas hlo_int,
    strong_law_gaussian_seq hlaw hind hhi_meas hhi_int] with ω h1 h2
  have hev := (tendsto_order.mp (tendsto_sum_ratio_of_slln h2 h1 hlo_ne hR)).2 C hC
  filter_upwards [hev, hR.eventually_ge_atTop 1] with n hn hR1
  have hR_pos : (0 : ℝ) < (R n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (le_div_iff₀' hR_pos).mpr hn.le

/-- Almost-sure `O(L exp(β²) / (R (L - R)))` attention concentration bound at fixed inverse
temperature `β` along any sequence of partitions `(L n, v n)` with `R n → ∞` and `L n - R n → ∞`,
with explicit asymptotic constant `2` (Lemma 3, ,
`AttentionLearningv6.tex:747,769,773`). -/
theorem ae_attentionNormSq_isBigO_of_const_temp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {zSeq : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
    (hz_law : ∀ k : ℕ, IsStdGaussianVec P (fun ω ↦ zSeq ω k))
    (hz_indep : iIndepFun (fun k ω ↦ zSeq ω k) P)
    {q ξ : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    {L : ℕ → ℕ} {v : ∀ n : ℕ, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    (β : ℝ) (θ : ℕ → ℝ)
    (ιInf : ∀ n : ℕ, Fin (L n) → ℕ) (ιNoise : ∀ n : ℕ, Fin (L n) → ℕ)
    (hιInf : ∀ n, Set.BijOn (ιInf n) (informativeSet (v n))
      (Finset.range (informativeSet (v n)).card))
    (hιNoise : ∀ n, Set.BijOn (ιNoise n) (noiseSet (v n))
      (Finset.range (noiseSet (v n)).card)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      let z_n : Fin (L n) → EuclideanSpace ℝ (Fin d) := fun i ↦
        if i ∈ informativeSet (v n) then zSeq ω (2 * ιInf n i) else zSeq ω (2 * ιNoise n i + 1)
      attentionNormSq β q (tokenMatrix (v n) (θ n) ξ z_n) ≤
        2 * (((L n : ℝ) * Real.exp (β ^ 2)) /
          (((informativeSet (v n)).card : ℝ) * ((noiseSet (v n)).card : ℝ))) := by
  have hmeas_exp : ∀ c : ℝ, Measurable (fun x : ℝ ↦ Real.exp (c * x)) :=
    fun c ↦ Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hratio : (∫ x : ℝ, Real.exp ((2 * β) * x) ∂(gaussianReal 0 1)) /
      (∫ x : ℝ, Real.exp (β * x) ∂(gaussianReal 0 1)) ^ 2 < 2 * Real.exp (β ^ 2) := by
    rw [integral_exp_mul_gaussianReal (2 * β), integral_exp_mul_gaussianReal β]
    have heq : Real.exp ((2 * β) ^ 2 / 2) / Real.exp (β ^ 2 / 2) ^ 2 = Real.exp (β ^ 2) := by
      rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [heq]; linarith [Real.exp_pos (β ^ 2)]
  have hne1 : (∫ x : ℝ, Real.exp (β * x) ∂(gaussianReal 0 1)) ≠ 0 := by
    rw [integral_exp_mul_gaussianReal]; exact Real.exp_ne_zero _
  have hev_inf := ae_tendsto_exp_ratio_bound hz_law hz_indep hq (fun k ↦ 2 * k)
    (fun _ _ h ↦ by dsimp at h; omega) hR (hmeas_exp β) (hmeas_exp (2 * β))
    (integrable_exp_mul_gaussianReal β) (integrable_exp_mul_gaussianReal (2 * β)) hne1 hratio
  have hev_noise := ae_tendsto_exp_ratio_bound hz_law hz_indep hq (fun k ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp at h; omega) hN (hmeas_exp β) (hmeas_exp (2 * β))
    (integrable_exp_mul_gaussianReal β) (integrable_exp_mul_gaussianReal (2 * β)) hne1 hratio
  filter_upwards [hev_inf, hev_noise] with ω hi hn
  filter_upwards [hi, hn, hR.eventually_ge_atTop 1, hN.eventually_ge_atTop 1] with
    n hbi hbn hR1 hN1
  intro z_n
  have hR_pos : (0 : ℝ) < ((informativeSet (v n)).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < ((noiseSet (v n)).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet := attentionNormSq_le_partition_ratio (hv n)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) β (θ n) ξ q z_n
  have hsum_inf : ∀ c : ℝ, ∑ i ∈ informativeSet (v n), Real.exp (c * inner ℝ (z_n i) q) =
      ∑ k ∈ Finset.range (informativeSet (v n)).card,
        Real.exp (c * inner ℝ q (zSeq ω (2 * k))) := fun c ↦
    sum_bij_partition (hιInf n) _ _ fun i hi ↦ by
      dsimp [z_n]; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hi hnot), real_inner_comm]
  have hsum_noise : ∀ c : ℝ, ∑ j ∈ noiseSet (v n), Real.exp (c * inner ℝ (z_n j) q) =
      ∑ k ∈ Finset.range (noiseSet (v n)).card,
        Real.exp (c * inner ℝ q (zSeq ω (2 * k + 1))) := fun c ↦
    sum_bij_partition (hιNoise n) _ _ fun j hj ↦ by
      have hnot : j ∉ informativeSet (v n) :=
        Finset.disjoint_right.mp (disjoint_informativeSet_noiseSet (v n)) hj
      dsimp [z_n]; rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem hnot), real_inner_comm]
  rw [hsum_inf (2 * β), hsum_inf β, hsum_noise (2 * β), hsum_noise β] at hdet
  have hcardL : (L n : ℝ) = ((informativeSet (v n)).card : ℝ) + ((noiseSet (v n)).card : ℝ) := by
    exact_mod_cast (card_informative_add_noise (hv n)).symm
  calc attentionNormSq β q (tokenMatrix (v n) (θ n) ξ z_n)
      ≤ (2 * Real.exp (β ^ 2)) / ((informativeSet (v n)).card : ℝ) +
          (2 * Real.exp (β ^ 2)) / ((noiseSet (v n)).card : ℝ) :=
        hdet.trans (add_le_add hbi hbn)
    _ = 2 * (((L n : ℝ) * Real.exp (β ^ 2)) /
          (((informativeSet (v n)).card : ℝ) * ((noiseSet (v n)).card : ℝ))) := by
        rw [hcardL]; field_simp [hR_pos.ne', hN_pos.ne']; ring

/-- Almost-sure `O(L exp(β_n²) / (R (L - R)))` attention concentration bound for any bounded
sequence of inverse temperatures `|β n| ≤ B` and partitions `(L n, v n)` with `R n → ∞` and
`L n - R n → ∞` (Lemma 3, , `AttentionLearningv6.tex:232`). -/
theorem ae_attentionNormSq_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {zSeq : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
    (hz_law : ∀ k : ℕ, IsStdGaussianVec P (fun ω ↦ zSeq ω k))
    (hz_indep : iIndepFun (fun k ω ↦ zSeq ω k) P)
    {q ξ : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    {L : ℕ → ℕ} {v : ∀ n : ℕ, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    {β : ℕ → ℝ} {B : ℝ} (hβ : ∀ n, |β n| ≤ B)
    (θ : ℕ → ℝ)
    (ιInf : ∀ n : ℕ, Fin (L n) → ℕ) (ιNoise : ∀ n : ℕ, Fin (L n) → ℕ)
    (hιInf : ∀ n, Set.BijOn (ιInf n) (informativeSet (v n))
      (Finset.range (informativeSet (v n)).card))
    (hιNoise : ∀ n, Set.BijOn (ιNoise n) (noiseSet (v n))
      (Finset.range (noiseSet (v n)).card)) :
    ∀ᵐ ω ∂P, ∃ C > 0, ∀ᶠ n in atTop,
      let z_n : Fin (L n) → EuclideanSpace ℝ (Fin d) := fun i ↦
        if i ∈ informativeSet (v n) then zSeq ω (2 * ιInf n i) else zSeq ω (2 * ιNoise n i + 1)
      attentionNormSq (β n) q (tokenMatrix (v n) (θ n) ξ z_n) ≤
        C * (((L n : ℝ) * Real.exp ((β n) ^ 2)) /
          (((informativeSet (v n)).card : ℝ) * ((noiseSet (v n)).card : ℝ))) := by
  let GInf : ℕ → Ω → ℝ := fun k ω ↦ inner ℝ q (zSeq ω (2 * k))
  let GNoise : ℕ → Ω → ℝ := fun k ω ↦ inner ℝ q (zSeq ω (2 * k + 1))
  have hmeas_abs : ∀ c : ℝ, Measurable (fun x : ℝ ↦ Real.exp (c * |x|)) :=
    fun c ↦ Real.measurable_exp.comp (measurable_const.mul measurable_norm)
  let μ_lo : ℝ := ∫ x : ℝ, Real.exp (-B * |x|) ∂(gaussianReal 0 1)
  let μ_hi : ℝ := ∫ x : ℝ, Real.exp ((2 * B) * |x|) ∂(gaussianReal 0 1)
  have hμ_lo_pos : 0 < μ_lo := integral_exp_neg_mul_abs_gaussianReal_pos B
  have hμ_hi_nonneg : 0 ≤ μ_hi := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let C₀ : ℝ := 2 * (μ_hi + 1) / μ_lo ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  have hbound_lt : μ_hi / μ_lo ^ 2 < C₀ := by
    dsimp [C₀]; exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hμ_lo_pos)
  have hev_inf := ae_tendsto_exp_ratio_bound hz_law hz_indep hq (fun k ↦ 2 * k)
    (fun _ _ h ↦ by dsimp at h; omega) hR (hmeas_abs (-B)) (hmeas_abs (2 * B))
    (integrable_exp_abs_mul_gaussianReal (-B)) (integrable_exp_abs_mul_gaussianReal (2 * B))
    hμ_lo_pos.ne' hbound_lt
  have hev_noise := ae_tendsto_exp_ratio_bound hz_law hz_indep hq (fun k ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp at h; omega) hN (hmeas_abs (-B)) (hmeas_abs (2 * B))
    (integrable_exp_abs_mul_gaussianReal (-B)) (integrable_exp_abs_mul_gaussianReal (2 * B))
    hμ_lo_pos.ne' hbound_lt
  filter_upwards [hev_inf, hev_noise] with ω hi hn
  refine ⟨C₀, hC₀_pos, ?_⟩
  filter_upwards [hi, hn, hR.eventually_ge_atTop 1, hN.eventually_ge_atTop 1] with
    n hbi hbn hR1 hN1
  intro z_n
  have hR_pos : (0 : ℝ) < ((informativeSet (v n)).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < ((noiseSet (v n)).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet := attentionNormSq_le_partition_ratio (hv n)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (β n) (θ n) ξ q z_n
  have hlo_bound : ∀ x : ℝ, Real.exp (-B * |x|) ≤ Real.exp (β n * x) := fun x ↦ by
    refine Real.exp_le_exp.mpr ?_
    have habs : |β n * x| ≤ B * |x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hβ n) (abs_nonneg x)
    linarith [neg_abs_le (β n * x)]
  have hhi_bound : ∀ x : ℝ, Real.exp (2 * β n * x) ≤ Real.exp ((2 * B) * |x|) := fun x ↦ by
    refine Real.exp_le_exp.mpr ?_
    have habs : |2 * β n * x| ≤ (2 * B) * |x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hβ n, abs_nonneg x]
    exact (le_abs_self _).trans habs
  have hsum_inf2 : ∑ i ∈ informativeSet (v n), Real.exp (2 * β n * inner ℝ (z_n i) q) ≤
      ∑ k ∈ Finset.range (informativeSet (v n)).card, Real.exp ((2 * B) * |GInf k ω|) := by
    rw [sum_bij_partition (hιInf n) _ (fun k ↦ Real.exp (2 * β n * GInf k ω)) fun i hi ↦ by
      dsimp [z_n, GInf]; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hi hnot), real_inner_comm]]
    exact Finset.sum_le_sum fun k _ ↦ hhi_bound (GInf k ω)
  have hsum_inf1 : ∑ k ∈ Finset.range (informativeSet (v n)).card, Real.exp (-B * |GInf k ω|) ≤
      ∑ i ∈ informativeSet (v n), Real.exp (β n * inner ℝ (z_n i) q) := by
    rw [sum_bij_partition (hιInf n) _ (fun k ↦ Real.exp (β n * GInf k ω)) fun i hi ↦ by
      dsimp [z_n, GInf]; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hi hnot), real_inner_comm]]
    exact Finset.sum_le_sum fun k _ ↦ hlo_bound (GInf k ω)
  have hsum_noise2 : ∑ j ∈ noiseSet (v n), Real.exp (2 * β n * inner ℝ (z_n j) q) ≤
      ∑ k ∈ Finset.range (noiseSet (v n)).card, Real.exp ((2 * B) * |GNoise k ω|) := by
    rw [sum_bij_partition (hιNoise n) _ (fun k ↦ Real.exp (2 * β n * GNoise k ω)) fun j hj ↦ by
      have hnot : j ∉ informativeSet (v n) :=
        Finset.disjoint_right.mp (disjoint_informativeSet_noiseSet (v n)) hj
      dsimp [z_n, GNoise]; rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem hnot), real_inner_comm]]
    exact Finset.sum_le_sum fun k _ ↦ hhi_bound (GNoise k ω)
  have hsum_noise1 : ∑ k ∈ Finset.range (noiseSet (v n)).card, Real.exp (-B * |GNoise k ω|) ≤
      ∑ j ∈ noiseSet (v n), Real.exp (β n * inner ℝ (z_n j) q) := by
    rw [sum_bij_partition (hιNoise n) _ (fun k ↦ Real.exp (β n * GNoise k ω)) fun j hj ↦ by
      have hnot : j ∉ informativeSet (v n) :=
        Finset.disjoint_right.mp (disjoint_informativeSet_noiseSet (v n)) hj
      dsimp [z_n, GNoise]; rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem hnot), real_inner_comm]]
    exact Finset.sum_le_sum fun k _ ↦ hlo_bound (GNoise k ω)
  have hlo_inf_pos :
      0 < ∑ k ∈ Finset.range (informativeSet (v n)).card, Real.exp (-B * |GInf k ω|) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Finset.nonempty_range_iff.mpr (by omega))
  have hlo_noise_pos :
      0 < ∑ k ∈ Finset.range (noiseSet (v n)).card, Real.exp (-B * |GNoise k ω|) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Finset.nonempty_range_iff.mpr (by omega))
  have hterm_inf :
      (∑ i ∈ informativeSet (v n), Real.exp (2 * β n * inner ℝ (z_n i) q)) /
        (∑ i ∈ informativeSet (v n), Real.exp (β n * inner ℝ (z_n i) q)) ^ 2 ≤
      C₀ / ((informativeSet (v n)).card : ℝ) :=
    le_trans (div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) hsum_inf2
      (sq_pos_of_pos hlo_inf_pos) (sq_le_sq.mpr (by
        rw [abs_of_pos hlo_inf_pos, abs_of_pos (hlo_inf_pos.trans_le hsum_inf1)]; exact hsum_inf1)))
      hbi
  have hterm_noise :
      (∑ j ∈ noiseSet (v n), Real.exp (2 * β n * inner ℝ (z_n j) q)) /
        (∑ j ∈ noiseSet (v n), Real.exp (β n * inner ℝ (z_n j) q)) ^ 2 ≤
      C₀ / ((noiseSet (v n)).card : ℝ) :=
    le_trans (div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) hsum_noise2
      (sq_pos_of_pos hlo_noise_pos) (sq_le_sq.mpr (by
        rw [abs_of_pos hlo_noise_pos, abs_of_pos (hlo_noise_pos.trans_le hsum_noise1)]
        exact hsum_noise1)))
      hbn
  have hcardL : (L n : ℝ) = ((informativeSet (v n)).card : ℝ) + ((noiseSet (v n)).card : ℝ) := by
    exact_mod_cast (card_informative_add_noise (hv n)).symm
  calc attentionNormSq (β n) q (tokenMatrix (v n) (θ n) ξ z_n)
      ≤ C₀ / ((informativeSet (v n)).card : ℝ) + C₀ / ((noiseSet (v n)).card : ℝ) :=
        hdet.trans (add_le_add hterm_inf hterm_noise)
    _ = C₀ * ((L n : ℝ) / (((informativeSet (v n)).card : ℝ) * ((noiseSet (v n)).card : ℝ))) := by
        rw [hcardL]; field_simp [hR_pos.ne', hN_pos.ne']; ring
    _ ≤ C₀ * (((L n : ℝ) * Real.exp ((β n) ^ 2)) /
          (((informativeSet (v n)).card : ℝ) * ((noiseSet (v n)).card : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (sq_nonneg _)))
          (by positivity)) hC₀_pos.le

private lemma prob_sum_ratio_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {G : ι → Ω → ℝ} (hG_law : ∀ i ∈ s, HasLaw (G i) (gaussianReal 0 1) P)
    (hG_ind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G i ⟂ᵢ[P] G j) (β : ℝ) :
    P.real {ω | 8 * Real.exp (β ^ 2) / (s.card : ℝ) <
      (∑ i ∈ s, Real.exp (2 * β * G i ω)) / (∑ i ∈ s, Real.exp (β * G i ω)) ^ 2} ≤
      4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / (s.card : ℝ) := by
  let R : ℝ := (s.card : ℝ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  let μ₁ : ℝ := Real.exp (β ^ 2 / 2)
  let μ₂ : ℝ := Real.exp (2 * β ^ 2)
  have hμ₁_pos : 0 < μ₁ := Real.exp_pos _
  have hμ₂_pos : 0 < μ₂ := Real.exp_pos _
  let S₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Real.exp (β * G i ω)
  let S₂ : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Real.exp (2 * β * G i ω)
  let E₁ : Set Ω := {ω | R * μ₁ / 2 ≤ |S₁ ω - R * μ₁|}
  let E₂ : Set Ω := {ω | R * μ₂ ≤ |S₂ ω - R * μ₂|}
  have hmeas_exp : ∀ c : ℝ, Measurable (fun x : ℝ ↦ Real.exp (c * x)) :=
    fun c ↦ Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hS₁_mean : P[S₁] = R * μ₁ := by
    change ∫ ω, (∑ i ∈ s, Real.exp (β * G i ω)) ∂P = R * μ₁
    rw [integral_finset_sum_real s fun i hi ↦ integrable_exp_mul_of_hasLaw (hG_law i hi) β,
      Finset.sum_congr rfl fun i hi ↦ integral_exp_mul_of_hasLaw (hG_law i hi) β,
      Finset.sum_const, nsmul_eq_mul]
  have hS₂_mean : P[S₂] = R * μ₂ := by
    change ∫ ω, (∑ i ∈ s, Real.exp (2 * β * G i ω)) ∂P = R * μ₂
    have hsum : ∑ i ∈ s, ∫ ω, Real.exp (2 * β * G i ω) ∂P = ∑ _i ∈ s, μ₂ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [integral_exp_mul_of_hasLaw (hG_law i hi) (2 * β)]; congr 1; ring
    rw [integral_finset_sum_real s fun i hi ↦ integrable_exp_mul_of_hasLaw (hG_law i hi) (2 * β),
      hsum, Finset.sum_const, nsmul_eq_mul]
  have hS₁_var : variance S₁ P = R * (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) := by
    rw [variance_finset_sum_of_indep s
      (fun i hi ↦ memLp_two_exp_mul_of_hasLaw (hG_law i hi) β)
      (fun i hi j hj hij ↦ (hG_ind i hi j hj hij).comp (hmeas_exp β) (hmeas_exp β)),
      Finset.sum_congr rfl fun i hi ↦ variance_exp_mul_of_hasLaw (hG_law i hi) β,
      Finset.sum_const, nsmul_eq_mul]
  have hS₂_var : variance S₂ P = R * (Real.exp (8 * β ^ 2) - Real.exp (4 * β ^ 2)) := by
    have hsum : ∑ i ∈ s, variance (fun ω ↦ Real.exp (2 * β * G i ω)) P =
        ∑ _i ∈ s, (Real.exp (8 * β ^ 2) - Real.exp (4 * β ^ 2)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [variance_exp_mul_of_hasLaw (hG_law i hi) (2 * β)]; congr 1 <;> ring_nf
    rw [variance_finset_sum_of_indep s
      (fun i hi ↦ memLp_two_exp_mul_of_hasLaw (hG_law i hi) (2 * β))
      (fun i hi j hj hij ↦ (hG_ind i hi j hj hij).comp (hmeas_exp (2 * β)) (hmeas_exp (2 * β))),
      hsum, Finset.sum_const, nsmul_eq_mul]
  have hμ₁_sq : μ₁ ^ 2 = Real.exp (β ^ 2) := by
    dsimp [μ₁]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hE₁_prob : P.real E₁ ≤ 4 * Real.exp (β ^ 2) / R := by
    have hcheb := probReal_abs_sub_mean_ge_le
      (memLp_finset_sum_real s fun i hi ↦ memLp_two_exp_mul_of_hasLaw (hG_law i hi) β)
      (by positivity : 0 < R * μ₁ / 2)
    rw [hS₁_mean, hS₁_var] at hcheb
    have hexp2 : Real.exp (2 * β ^ 2) = Real.exp (β ^ 2) * Real.exp (β ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    refine hcheb.trans ?_
    calc R * (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / (R * μ₁ / 2) ^ 2
        ≤ R * Real.exp (2 * β ^ 2) / (R * μ₁ / 2) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (β ^ 2)]) hR_pos.le) (sq_nonneg _)
      _ = 4 * Real.exp (β ^ 2) / R := by
          rw [div_pow, mul_pow, hμ₁_sq, hexp2]
          field_simp [hR_pos.ne', (Real.exp_pos (β ^ 2)).ne']; ring
  have hE₂_prob : P.real E₂ ≤ Real.exp (4 * β ^ 2) / R := by
    have hcheb := probReal_abs_sub_mean_ge_le
      (memLp_finset_sum_real s fun i hi ↦ memLp_two_exp_mul_of_hasLaw (hG_law i hi) (2 * β))
      (by positivity : 0 < R * μ₂)
    rw [hS₂_mean, hS₂_var] at hcheb
    have hμ₂_sq : μ₂ ^ 2 = Real.exp (4 * β ^ 2) := by
      dsimp [μ₂]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp8 : Real.exp (8 * β ^ 2) = Real.exp (4 * β ^ 2) * Real.exp (4 * β ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    refine hcheb.trans ?_
    calc R * (Real.exp (8 * β ^ 2) - Real.exp (4 * β ^ 2)) / (R * μ₂) ^ 2
        ≤ R * Real.exp (8 * β ^ 2) / (R * μ₂) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (4 * β ^ 2)]) hR_pos.le)
            (sq_nonneg _)
      _ = Real.exp (4 * β ^ 2) / R := by
          rw [mul_pow, hμ₂_sq, hexp8]; field_simp [hR_pos.ne', (Real.exp_pos (4 * β ^ 2)).ne']
  have hsub_set : {ω | 8 * Real.exp (β ^ 2) / R < S₂ ω / S₁ ω ^ 2} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_contra hnot
    simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hS₁_ge : R * μ₁ / 2 ≤ S₁ ω := by have := (abs_lt.mp hnot.1).1; linarith
    have hS₂_le : S₂ ω ≤ 2 * R * μ₂ := by have := (abs_lt.mp hnot.2).2; linarith
    have hS₁_pos : 0 < S₁ ω := lt_of_lt_of_le (by positivity) hS₁_ge
    have hexp2 : μ₂ = Real.exp (β ^ 2) * Real.exp (β ^ 2) := by
      dsimp [μ₂]; rw [← Real.exp_add]; congr 1; ring
    have hratio : S₂ ω / S₁ ω ^ 2 ≤ 8 * Real.exp (β ^ 2) / R := by
      calc S₂ ω / S₁ ω ^ 2
          ≤ (2 * R * μ₂) / (R * μ₁ / 2) ^ 2 :=
            div_le_div₀ (by positivity) hS₂_le (by positivity)
              (sq_le_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hS₁_pos]; exact hS₁_ge))
        _ = 8 * Real.exp (β ^ 2) / R := by
            rw [div_pow, mul_pow, hμ₁_sq, hexp2]
            field_simp [hR_pos.ne', (Real.exp_pos (β ^ 2)).ne']; ring
    simp only [Set.mem_ofPred_eq] at hω; linarith
  calc P.real {ω | 8 * Real.exp (β ^ 2) / R < S₂ ω / S₁ ω ^ 2}
      ≤ P.real (E₁ ∪ E₂) := measureReal_mono hsub_set
    _ ≤ P.real E₁ + P.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ 4 * Real.exp (β ^ 2) / R + Real.exp (4 * β ^ 2) / R := add_le_add hE₁_prob hE₂_prob
    _ ≤ 4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / R := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (4 * β ^ 2)]) hR_pos.le

/-- Finite-sample Chebyshev concentration bound for `‖a(q, X)‖²` on a single token array
`z_1, …, z_L ~ 𝒩(0, I_d)` (Lemma 3, `AttentionLearningv6.tex:229-234`). -/
theorem prob_attentionNormSq_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (hR : (informativeSet v).Nonempty) (hN : (noiseSet v).Nonempty)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) (β θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    P.real {ω | 8 * Real.exp (β ^ 2) *
        ((L : ℝ) / (((informativeSet v).card : ℝ) * ((noiseSet v).card : ℝ))) <
      attentionNormSq β q (tokenMatrix v θ ξ (z ω))} ≤
      4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) *
        (1 / ((informativeSet v).card : ℝ) + 1 / ((noiseSet v).card : ℝ)) := by
  let G : Fin L → Ω → ℝ := fun i ω ↦ inner ℝ (z ω i) q
  have hG := iid_inner_of_isTokenNoise hz hq
  have hG_law : ∀ i, HasLaw (G i) (gaussianReal 0 1) P := fun i ↦ by
    simpa [G, real_inner_comm] using hG.1 i
  have hG_ind : iIndepFun G P := by
    have heq : G = fun i ω ↦ inner ℝ q (z ω i) := by ext i ω; exact real_inner_comm _ _
    rw [heq]; exact hG.2
  let R : ℝ := ((informativeSet v).card : ℝ)
  let N : ℝ := ((noiseSet v).card : ℝ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  have hL_eq : (L : ℝ) = R + N := by
    dsimp [R, N]; exact_mod_cast (card_informative_add_noise hv).symm
  let A_inf : Set Ω := {ω | 8 * Real.exp (β ^ 2) / R <
    (∑ i ∈ informativeSet v, Real.exp (2 * β * G i ω)) /
      (∑ i ∈ informativeSet v, Real.exp (β * G i ω)) ^ 2}
  let A_noise : Set Ω := {ω | 8 * Real.exp (β ^ 2) / N <
    (∑ j ∈ noiseSet v, Real.exp (2 * β * G j ω)) /
      (∑ j ∈ noiseSet v, Real.exp (β * G j ω)) ^ 2}
  have hsub : {ω | 8 * Real.exp (β ^ 2) * ((L : ℝ) / (R * N)) <
      attentionNormSq β q (tokenMatrix v θ ξ (z ω))} ⊆ A_inf ∪ A_noise := by
    intro ω hω
    by_contra hnot
    simp only [A_inf, A_noise, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hdet := attentionNormSq_le_partition_ratio hv hR hN β θ ξ q (z ω)
    have hsum_eq : 8 * Real.exp (β ^ 2) / R + 8 * Real.exp (β ^ 2) / N =
        8 * Real.exp (β ^ 2) * ((L : ℝ) / (R * N)) := by
      rw [hL_eq]; field_simp [hR_pos.ne', hN_pos.ne']; ring
    simp only [Set.mem_ofPred_eq] at hω; linarith
  calc P.real {ω | 8 * Real.exp (β ^ 2) * ((L : ℝ) / (R * N)) <
        attentionNormSq β q (tokenMatrix v θ ξ (z ω))}
      ≤ P.real (A_inf ∪ A_noise) := measureReal_mono hsub
    _ ≤ P.real A_inf + P.real A_noise := measureReal_union_le A_inf A_noise
    _ ≤ 4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / R +
          4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / N :=
        add_le_add (prob_sum_ratio_gt_le (informativeSet v) hR
          (fun i _ ↦ hG_law i) (fun i _ j _ hij ↦ hG_ind.indepFun hij) β)
          (prob_sum_ratio_gt_le (noiseSet v) hN
            (fun j _ ↦ hG_law j) (fun j _ k _ hjk ↦ hG_ind.indepFun hjk) β)
    _ = 4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) * (1 / R + 1 / N) := by ring

/-- Expectation upper bound `𝔼[‖a(q, X)‖²] = O(L exp(β²) / (R (L - R)) + 1/R + 1/(L - R))`
obtained from `prob_attentionNormSq_gt_le` and the deterministic bound `‖a(q, X)‖² ≤ 1`. -/
theorem integral_attentionNormSq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (hR : (informativeSet v).Nonempty) (hN : (noiseSet v).Nonempty)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) (β θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, attentionNormSq β q (tokenMatrix v θ ξ (z ω)) ∂P ≤
      8 * Real.exp (β ^ 2) *
          ((L : ℝ) / (((informativeSet v).card : ℝ) * ((noiseSet v).card : ℝ))) +
        4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) *
          (1 / ((informativeSet v).card : ℝ) + 1 / ((noiseSet v).card : ℝ)) := by
  have hL_ne : NeZero L := ⟨by
    have hcard := card_informative_add_noise hv; have := Finset.card_pos.mpr hR; omega⟩
  let g : Ω → Fin L → ℝ := fun ω i ↦ inner ℝ (z ω i) q
  let Φ : (Fin L → ℝ) → ℝ := softmaxNormSq1D L β v θ (inner ℝ q ξ)
  have hg_law : HasLaw g (stdGaussianPi L) P := hasLaw_innerPi_of_isTokenNoise hz hq
  have hΦ_int : Integrable Φ (stdGaussianPi L) := integrable_softmaxNormSq1D β v θ (inner ℝ q ξ)
  have heq_comp : (fun ω ↦ attentionNormSq β q (tokenMatrix v θ ξ (z ω))) = Φ ∘ g := by
    ext ω
    simp only [Function.comp_apply, attentionNormSq_def, attentionWeight_def, softmaxDenom_def,
      Φ, softmaxNormSq1D_def, softmaxWeight1D_def, g, inner_tokenMatrix_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    · congr 1; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
  rw [heq_comp, hg_law.integral_comp hΦ_int.aestronglyMeasurable]
  let ε : ℝ := 8 * Real.exp (β ^ 2) *
    ((L : ℝ) / (((informativeSet v).card : ℝ) * ((noiseSet v).card : ℝ)))
  let E : Set (Fin L → ℝ) := {y | ε < Φ y}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_softmaxNormSq1D β v θ (inner ℝ q ξ)).measurable
  have hE_prob : (stdGaussianPi L).real E ≤
      4 * (Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) *
        (1 / ((informativeSet v).card : ℝ) + 1 / ((noiseSet v).card : ℝ)) := by
    have heq_set : {ω | ε < Φ (g ω)} =
        {ω | ε < attentionNormSq β q (tokenMatrix v θ ξ (z ω))} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [← Function.comp_apply (f := Φ) (g := g), ← heq_comp]
    rw [← hg_law.measureReal_eq hE_meas, heq_set]
    exact prob_attentionNormSq_gt_le hz hv hR hN hq β θ ξ
  rw [← integral_add_compl hE_meas hΦ_int]
  have h1 : (∫ y in E, Φ y ∂(stdGaussianPi L)) ≤ (stdGaussianPi L).real E := by
    calc (∫ y in E, Φ y ∂(stdGaussianPi L))
        ≤ ∫ _y in E, (1 : ℝ) ∂(stdGaussianPi L) :=
          setIntegral_mono_on hΦ_int.integrableOn (integrable_const _).integrableOn hE_meas
            (fun y _ ↦ softmaxNormSq1D_le_one β v θ (inner ℝ q ξ) y)
      _ = (stdGaussianPi L).real E := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have h2 : (∫ y in Eᶜ, Φ y ∂(stdGaussianPi L)) ≤ ε := by
    calc (∫ y in Eᶜ, Φ y ∂(stdGaussianPi L))
        ≤ ∫ _y in Eᶜ, ε ∂(stdGaussianPi L) :=
          setIntegral_mono_on hΦ_int.integrableOn (integrable_const _).integrableOn hE_meas.compl
            (fun y hy ↦ by
              simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy; exact hy)
      _ = (stdGaussianPi L).real Eᶜ * ε := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right measureReal_le_one (by dsimp [ε]; positivity)
      _ = ε := one_mul _
  linarith

end Lemma3

/-! ### 3. Auxiliary Lemma: Derivative of Expected Squared Attention Norm -/

section AuxiliaryLemma1

lemma reducedAttentionNormSqMean_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    0 ≤ reducedAttentionNormSqMean L β v θ ρ :=
  integral_nonneg fun g ↦ softmaxNormSq1D_nonneg β v θ ρ g

/-- The ambient expectation `𝔼[‖a(q, X)‖²]` for unit vectors `q, ξ ∈ S^{d-1}` equals
`reducedAttentionNormSqMean L β v θ ⟨q, ξ⟩`. -/
theorem integral_attentionNormSq_eq_reducedAttentionNormSqMean {d L : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1)
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, attentionNormSq β q (tokenMatrix v θ ξ (z ω)) ∂P =
      reducedAttentionNormSqMean L β v θ (inner ℝ q ξ) := by
  let g : Ω → Fin L → ℝ := fun ω i ↦ inner ℝ (z ω i) q
  have hg_law : HasLaw g (stdGaussianPi L) P := hasLaw_innerPi_of_isTokenNoise hz hq
  have heq : (fun ω ↦ attentionNormSq β q (tokenMatrix v θ ξ (z ω))) =
      softmaxNormSq1D L β v θ (inner ℝ q ξ) ∘ g := by
    ext ω
    simp only [Function.comp_apply, attentionNormSq_def, attentionWeight_def, softmaxDenom_def,
      softmaxNormSq1D_def, softmaxWeight1D_def, g, inner_tokenMatrix_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    · congr 1; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
  rw [heq,
    hg_law.integral_comp (continuous_softmaxNormSq1D β v θ (inner ℝ q ξ)).aestronglyMeasurable,
    reducedAttentionNormSqMean_def]

private lemma hasDerivAt_softmaxWeight1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun ρ' ↦ softmaxWeight1D L β v θ ρ' g i)
      (β * θ * softmaxWeight1D L β v θ ρ g i *
        (v i - ∑ k : Fin L, v k * softmaxWeight1D L β v θ ρ g k)) ρ := by
  have hexp_deriv : ∀ j : Fin L,
      HasDerivAt (fun ρ' ↦ Real.exp (β * (θ * v j * ρ' + g j)))
        (β * θ * v j * Real.exp (β * (θ * v j * ρ + g j))) ρ := fun j ↦ by
    have hlin : HasDerivAt (fun ρ' ↦ β * (θ * v j * ρ' + g j)) (β * (θ * v j * 1)) ρ :=
      (((hasDerivAt_id ρ).const_mul (θ * v j)).add_const (g j)).const_mul β
    convert hlin.exp using 1; ring
  have hden_deriv : HasDerivAt (fun ρ' ↦ ∑ j : Fin L, Real.exp (β * (θ * v j * ρ' + g j)))
      (∑ j : Fin L, β * θ * v j * Real.exp (β * (θ * v j * ρ + g j))) ρ := by
    convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hexp_deriv j using 1
    ext ρ'; simp [Finset.sum_apply]
  have hZ : ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j)) ≠ 0 :=
    (softmaxDenom1D_pos β v θ ρ g).ne'
  convert (hexp_deriv i).div hden_deriv hZ using 1
  · ext ρ'; simp only [Pi.div_apply, softmaxWeight1D_def]
  · simp only [softmaxWeight1D_def]
    set Z := ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j))
    set num := Real.exp (β * (θ * v i * ρ + g i))
    set Z' := ∑ j : Fin L, β * θ * v j * Real.exp (β * (θ * v j * ρ + g j))
    have h1 : (β * θ * v i * num * Z - num * Z') / Z ^ 2 =
        β * θ * (num / Z) * v i - (num / Z) * (Z' / Z) := by field_simp [hZ]
    have h2 : Z' / Z =
        ∑ k : Fin L, β * θ * (v k * (Real.exp (β * (θ * v k * ρ + g k)) / Z)) := by
      dsimp [Z']; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, ← Finset.mul_sum]; ring

private lemma hasDerivAt_softmaxNormSq1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ : ℝ) (g : Fin L → ℝ) :
    HasDerivAt (fun ρ' ↦ softmaxNormSq1D L β v θ ρ' g)
      (2 * β * θ * ∑ k : Fin L, v k *
        ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
          softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)) ρ := by
  have hterm : ∀ i : Fin L,
      HasDerivAt (fun ρ' ↦ (softmaxWeight1D L β v θ ρ' g i) ^ 2)
        (2 * softmaxWeight1D L β v θ ρ g i *
          (β * θ * softmaxWeight1D L β v θ ρ g i *
            (v i - ∑ k : Fin L, v k * softmaxWeight1D L β v θ ρ g k))) ρ := fun i ↦ by
    convert (hasDerivAt_softmaxWeight1D β v θ ρ g i).pow 2 using 1; ring
  convert HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i using 1
  · ext ρ'; simp [softmaxNormSq1D_def, Finset.sum_apply]
  · simp only [softmaxNormSq1D_def, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma abs_deriv_softmaxNormSq1D_le {L : ℕ} [NeZero L] (β : ℝ) {v : Fin L → ℝ}
    (hv : ∀ i, |v i| ≤ 1) (θ ρ : ℝ) (g : Fin L → ℝ) :
    |2 * β * θ * ∑ k : Fin L, v k *
        ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
          softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)| ≤
      4 * |β| * |θ| * softmaxNormSq1D L β v θ ρ g := by
  have hsum_le : |∑ k : Fin L, v k *
      ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
        softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)| ≤
      2 * softmaxNormSq1D L β v θ ρ g := by
    calc |∑ k : Fin L, v k *
          ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
            softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)|
        ≤ ∑ k : Fin L, |v k *
            ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
              softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin L, ((softmaxWeight1D L β v θ ρ g k) ^ 2 +
            softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          have h1 : |v k| ≤ 1 := hv k
          have ha := softmaxWeight1D_nonneg β v θ ρ g k
          have hS := softmaxNormSq1D_nonneg β v θ ρ g
          have h2 : |(softmaxWeight1D L β v θ ρ g k) ^ 2 -
              softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g| ≤
              (softmaxWeight1D L β v θ ρ g k) ^ 2 +
                softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g :=
            (abs_sub _ _).trans (by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg ha hS)])
          nlinarith [abs_nonneg (v k), abs_nonneg ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
            softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)]
      _ = (∑ k : Fin L, (softmaxWeight1D L β v θ ρ g k) ^ 2) +
            (∑ k : Fin L, softmaxWeight1D L β v θ ρ g k) * softmaxNormSq1D L β v θ ρ g := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 2 * softmaxNormSq1D L β v θ ρ g := by
          rw [← softmaxNormSq1D_def, sum_softmaxWeight1D_eq_one]; ring
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * |β| * |θ|)
  linarith

/-- Differentiability under the Gaussian expectation of `F_L(ρ) = 𝔼[S_L(ρ, g)]`
(Auxiliary Lemma , `AttentionLearningv6.tex:941`). -/
theorem hasDerivAt_reducedAttentionNormSqMean {L : ℕ} [NeZero L]
    (β : ℝ) {v : Fin L → ℝ} (hv : ∀ i, |v i| ≤ 1) (θ ρ : ℝ) :
    HasDerivAt (reducedAttentionNormSqMean L β v θ)
      (∫ g : Fin L → ℝ, (2 * β * θ * ∑ k : Fin L, v k *
        ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
          softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)) ∂(stdGaussianPi L)) ρ := by
  let F' : ℝ → (Fin L → ℝ) → ℝ := fun ρ' g ↦ 2 * β * θ * ∑ k : Fin L, v k *
    ((softmaxWeight1D L β v θ ρ' g k) ^ 2 -
      softmaxWeight1D L β v θ ρ' g k * softmaxNormSq1D L β v θ ρ' g)
  have hF'_cont : ∀ ρ' : ℝ, Continuous (F' ρ') := fun ρ' ↦
    continuous_const.mul (continuous_finset_sum_real Finset.univ fun k _ ↦
      continuous_const.mul (((continuous_softmaxWeight1D β v θ ρ' k).pow 2).sub
        ((continuous_softmaxWeight1D β v θ ρ' k).mul (continuous_softmaxNormSq1D β v θ ρ'))))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ρ zero_lt_one)
    (Filter.Eventually.of_forall fun ρ' ↦
      (continuous_softmaxNormSq1D β v θ ρ').aestronglyMeasurable)
    (integrable_softmaxNormSq1D β v θ ρ)
    (hF'_cont ρ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ρ' _ ↦ ?_)
    (integrable_const (4 * |β| * |θ|))
    (Filter.Eventually.of_forall fun g ρ' _ ↦ hasDerivAt_softmaxNormSq1D β v θ ρ' g)).2
  rw [Real.norm_eq_abs]
  calc |F' ρ' g| ≤ 4 * |β| * |θ| * softmaxNormSq1D L β v θ ρ' g :=
        abs_deriv_softmaxNormSq1D_le β hv θ ρ' g
    _ ≤ 4 * |β| * |θ| * 1 :=
        mul_le_mul_of_nonneg_left (softmaxNormSq1D_le_one β v θ ρ' g) (by positivity)
    _ = 4 * |β| * |θ| := mul_one _

/-- Exact derivative envelope `|F_L'(ρ)| ≤ 4 |β| |θ| F_L(ρ)` for the expected squared attention
norm (Auxiliary Lemma , `AttentionLearningv6.tex:970`). -/
theorem abs_deriv_reducedAttentionNormSqMean_le {L : ℕ} [NeZero L]
    (β : ℝ) {v : Fin L → ℝ} (hv : ∀ i, |v i| ≤ 1) (θ ρ : ℝ) :
    |deriv (reducedAttentionNormSqMean L β v θ) ρ| ≤
      4 * |β| * |θ| * reducedAttentionNormSqMean L β v θ ρ := by
  rw [(hasDerivAt_reducedAttentionNormSqMean β hv θ ρ).deriv]
  calc |∫ g : Fin L → ℝ, (2 * β * θ * ∑ k : Fin L, v k *
          ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
            softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)) ∂(stdGaussianPi L)|
      ≤ ∫ g : Fin L → ℝ, |2 * β * θ * ∑ k : Fin L, v k *
          ((softmaxWeight1D L β v θ ρ g k) ^ 2 -
            softmaxWeight1D L β v θ ρ g k * softmaxNormSq1D L β v θ ρ g)| ∂(stdGaussianPi L) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g : Fin L → ℝ, (4 * |β| * |θ| * softmaxNormSq1D L β v θ ρ g) ∂(stdGaussianPi L) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_softmaxNormSq1D β v θ ρ).const_mul _)
          (Filter.Eventually.of_forall fun g ↦ abs_deriv_softmaxNormSq1D_le β hv θ ρ g)
    _ = 4 * |β| * |θ| * reducedAttentionNormSqMean L β v θ ρ := by
        rw [integral_const_mul, reducedAttentionNormSqMean_def]

/-- Convergence `∂_ρ 𝔼[S_L(ρ, X)] → 0` whenever `𝔼[S_L(ρ, X)] → 0` with bounded parameters
`|β_n| ≤ B`, `|θ_n| ≤ Θ` (Auxiliary Lemma , `AttentionLearningv6.tex:1002`). -/
theorem tendsto_deriv_reducedAttentionNormSqMean_zero
    {L : ℕ → ℕ} (hL : ∀ᶠ n in atTop, NeZero (L n))
    {β : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n, |β n| ≤ B)
    {v : ∀ n : ℕ, Fin (L n) → ℝ} (hv : ∀ n i, |v n i| ≤ 1)
    {θ : ℕ → ℝ} {Θ : ℝ} (hθ : ∀ n, |θ n| ≤ Θ) (ρ : ℝ)
    (hS : Tendsto (fun n ↦ reducedAttentionNormSqMean (L n) (β n) (v n) (θ n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ deriv (reducedAttentionNormSqMean (L n) (β n) (v n) (θ n)) ρ) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [mul_zero] using hS.const_mul (4 * B * Θ))
  filter_upwards [hL] with n hLn
  rw [Real.norm_eq_abs]
  have h1 := @abs_deriv_reducedAttentionNormSqMean_le (L n) hLn (β n) (v n) (hv n) (θ n) ρ
  have hprod : 4 * |β n| * |θ n| ≤ 4 * B * Θ := by
    nlinarith [hβ n, hθ n, abs_nonneg (β n), abs_nonneg (θ n)]
  exact h1.trans (mul_le_mul_of_nonneg_right hprod (reducedAttentionNormSqMean_nonneg _ _ _ _))

/-- Combined Lemma 3 and Auxiliary Lemma: for binary
partitions `v_n ∈ {0, 1}^{L_n}` with `R_n → ∞` and `L_n - R_n → ∞` and bounded `|β_n| ≤ B`,
`|θ_n| ≤ Θ`, both `𝔼[S_{L_n}(ρ)] → 0` and `∂_ρ 𝔼[S_{L_n}(ρ)] → 0`. -/
theorem tendsto_deriv_reducedAttentionNormSqMean_zero_of_partition
    {L : ℕ → ℕ} {v : ∀ n : ℕ, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    {β : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n, |β n| ≤ B)
    {θ : ℕ → ℝ} {Θ : ℝ} (hθ : ∀ n, |θ n| ≤ Θ) (ρ : ℝ) :
    Tendsto (fun n ↦ deriv (reducedAttentionNormSqMean (L n) (β n) (v n) (θ n)) ρ) atTop (𝓝 0) := by
  have hL_ne : ∀ᶠ n in atTop, NeZero (L n) := by
    filter_upwards [hR.eventually_ge_atTop 1] with n hR1
    exact ⟨by have hcard := card_informative_add_noise (hv n); omega⟩
  have hv_abs : ∀ n i, |v n i| ≤ 1 := fun n i ↦ by rcases hv n i with h | h <;> simp [h]
  refine tendsto_deriv_reducedAttentionNormSqMean_zero hL_ne hB hβ hv_abs hθ ρ ?_
  let C_env : ℝ := 8 * Real.exp (B ^ 2) + 4 * (Real.exp (B ^ 2) + Real.exp (4 * B ^ 2))
  refine squeeze_zero' (g := fun n ↦ C_env *
      (1 / ((informativeSet (v n)).card : ℝ) + 1 / ((noiseSet (v n)).card : ℝ)))
    (Filter.Eventually.of_forall fun n ↦
      reducedAttentionNormSqMean_nonneg (β n) (v n) (θ n) ρ) ?_ ?_
  · filter_upwards [hR.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hL_ne] with n hR1 hN1 hLn
    let q₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ρ
    have hq₀ : ‖q₀‖ = 1 := by simp [q₀]
    have hz₀ := stdGaussianPi_isTokenNoise_single (L n)
    have h_inner_qξ : inner ℝ q₀ ξ₀ = ρ := by simp [q₀, ξ₀, PiLp.inner_apply]
    have hint_eq := @integral_attentionNormSq_eq_reducedAttentionNormSqMean 1 (L n) hLn
      (Fin (L n) → ℝ) _ (stdGaussianPi (L n)) _ hz₀ q₀ hq₀ (β n) (v n) (θ n) ξ₀
    rw [h_inner_qξ] at hint_eq; rw [← hint_eq]
    have hbound := integral_attentionNormSq_le hz₀ (hv n)
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hq₀ (β n) (θ n) ξ₀
    have hcardL : (L n : ℝ) = ((informativeSet (v n)).card : ℝ) + ((noiseSet (v n)).card : ℝ) := by
      exact_mod_cast (card_informative_add_noise (hv n)).symm
    have hR_pos : (0 : ℝ) < ((informativeSet (v n)).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < ((noiseSet (v n)).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_le : (β n) ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hβ n)
    have hexp1 : Real.exp ((β n) ^ 2) ≤ Real.exp (B ^ 2) := Real.exp_le_exp.mpr hsq_le
    have hexp4 : Real.exp (4 * (β n) ^ 2) ≤ Real.exp (4 * B ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    refine hbound.trans ?_
    calc 8 * Real.exp ((β n) ^ 2) *
          ((L n : ℝ) / (((informativeSet (v n)).card : ℝ) * ((noiseSet (v n)).card : ℝ))) +
        4 * (Real.exp ((β n) ^ 2) + Real.exp (4 * (β n) ^ 2)) *
          (1 / ((informativeSet (v n)).card : ℝ) + 1 / ((noiseSet (v n)).card : ℝ))
        = (8 * Real.exp ((β n) ^ 2) + 4 * (Real.exp ((β n) ^ 2) + Real.exp (4 * (β n) ^ 2))) *
            (1 / ((informativeSet (v n)).card : ℝ) + 1 / ((noiseSet (v n)).card : ℝ)) := by
            rw [hcardL]; field_simp [hR_pos.ne', hN_pos.ne']; ring
      _ ≤ C_env * (1 / ((informativeSet (v n)).card : ℝ) + 1 / ((noiseSet (v n)).card : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C_env]; linarith) (by positivity)
  · have hR_tendsto : Tendsto (fun n ↦ (1 : ℝ) / ((informativeSet (v n)).card : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hR)
    have hN_tendsto : Tendsto (fun n ↦ (1 : ℝ) / ((noiseSet (v n)).card : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    simpa [add_zero, mul_zero] using (hR_tendsto.add hN_tendsto).const_mul C_env

end AuxiliaryLemma1

end Papers.arxiv_2606_22406
