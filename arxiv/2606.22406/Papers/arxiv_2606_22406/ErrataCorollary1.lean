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

public import Papers.arxiv_2606_22406.Model

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Counterexample 1: Swapped Partition Indices in Corollary 1 (`arXiv:2606.22406v2`)

Formalizes a compiling, genuine-carrier counterexample for the swapped partition index discrepancy
in Corollary 1 (`AttentionLearningv6.tex:502-511`) of
Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models*
(`arXiv:2606.22406v2`).

## Main declarations

* `Papers.arxiv_2606_22406.counterexample_corollary_attention_partition`: proves that for any
  `d : ℕ`, `β θ : ℝ` (and in particular under the standing conditions `d ≥ 1`, `β > 0`, `θ > 0`),
  unit signal `ξ` (`‖ξ‖ = 1`), and target equilibrium `qStar ∈ {ξ, -ξ}`, as
  `R = (informativeSet v).card → ∞`, `N = (noiseSet v).card → ∞`, and `R / N → ∞`,
  `informativeAttentionMass` converges in probability (and almost surely along
  `R m = (m + 1) ^ 3`, `N m = (m + 1) ^ 2`) to `1` while `noiseAttentionMass` converges to `0`,
  refuting the swapped limits printed at `AttentionLearningv6.tex:504-510`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Corollary 1 (lines 502–511):
    `counterexample_corollary_attention_partition`.

## Formalization Notes

The displayed equations in Corollary 1 (`AttentionLearningv6.tex:504-510`,
numbered (47)–(48)) swap the informative partition `ℐ` and background noise partition `𝒩_o`,
stating that `∑_{i ∈ ℐ} a_i(q_k, X) → 0` and `∑_{j ∈ 𝒩_o} a_j(q_k, X) → 1` a.s. as `k → ∞` and
`R / (L - R) → ∞`. At `qStar = s • ξ` (`s ∈ {±1}`), the actual almost-sure limits (and limits in
probability) are `1` on `ℐ` and `0` on `𝒩_o`, matching the proof at lines 522–546. See
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Linear Projections and Exponential Moment Helpers -/

section GaussianProjectionHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_coord_of_isStdGaussianVec {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z) (c : Fin d) :
    AEMeasurable (fun ω ↦ z ω c) P :=
  (hz.1 c).aemeasurable

private lemma aemeasurable_inner_of_isStdGaussianVec {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (fun ω ↦ inner ℝ (z ω) ξ) P := by
  have heq : (fun ω ↦ inner ℝ (z ω) ξ) = fun ω ↦ ∑ c : Fin d, z ω c * ξ c := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun c _ ↦
    (aemeasurable_coord_of_isStdGaussianVec hz c).mul_const (ξ c)

private lemma integrable_finset_prod_of_iIndepFun [IsFiniteMeasure P] {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hindep : iIndepFun f P)
    (hmeas : ∀ i, AEMeasurable (f i) P)
    (hint : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (∏ i ∈ s, f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact integrable_const (1 : ℝ)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_comm]
      have hind_pair : IndepFun (∏ i ∈ s, f i) (f a) P :=
        hindep.indepFun_finsetProd_of_notMem₀ hmeas ha
      exact hind_pair.integrable_mul
        (ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
        (hint a (Finset.mem_insert_self a s))

private lemma integrable_exp_mul_inner_stdGaussianVec [IsFiniteMeasure P] {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    {ξ : EuclideanSpace ℝ (Fin d)} (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * inner ℝ (z ω) ξ)) P := by
  have heq : (fun ω ↦ Real.exp (t * inner ℝ (z ω) ξ)) =
      ∏ c : Fin d, fun ω ↦ Real.exp ((t * ξ c) * z ω c) := by
    ext ω
    rw [Finset.prod_apply, ← Real.exp_sum]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [heq]
  refine integrable_finset_prod_of_iIndepFun Finset.univ ?_ (fun c ↦ ?_) (fun c _ ↦ ?_)
  · exact hz.2.comp (fun c x ↦ Real.exp ((t * ξ c) * x))
      (fun c ↦ (measurable_const.mul measurable_id).exp)
  · exact ((measurable_const.mul measurable_id).exp).comp_aemeasurable (hz.1 c).aemeasurable
  · exact (hz.1 c).integrable_comp (integrable_exp_mul_gaussianReal (t * ξ c))

private lemma integral_exp_mul_inner_stdGaussianVec {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    ∫ ω, Real.exp (t * inner ℝ (z ω) ξ) ∂P = Real.exp (t ^ 2 / 2) := by
  have heq : (fun ω ↦ Real.exp (t * inner ℝ (z ω) ξ)) =
      fun ω ↦ ∏ c : Fin d, Real.exp ((t * ξ c) * z ω c) := by
    ext ω
    rw [← Real.exp_sum]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hindep : iIndepFun (fun c ω ↦ Real.exp ((t * ξ c) * z ω c)) P :=
    hz.2.comp (fun c x ↦ Real.exp ((t * ξ c) * x))
      (fun c ↦ (measurable_const.mul measurable_id).exp)
  have hmeas : ∀ c : Fin d, AEStronglyMeasurable (fun ω ↦ Real.exp ((t * ξ c) * z ω c)) P :=
    fun c ↦ (Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp_aemeasurable
      (hz.1 c).aemeasurable |>.aestronglyMeasurable
  rw [heq, hindep.integral_fun_prod_eq_prod_integral hmeas]
  have hcoord : ∀ c : Fin d,
      ∫ ω, Real.exp ((t * ξ c) * z ω c) ∂P = Real.exp ((t * ξ c) ^ 2 / 2) := by
    intro c
    have hmgf := mgf_gaussianReal (hz.1 c) (t * ξ c)
    simpa [mgf] using hmgf
  simp_rw [hcoord, ← Real.exp_sum]
  congr 1
  have hnorm : ∑ c : Fin d, ξ c ^ 2 = 1 := by
    have h1 : ‖ξ‖ ^ 2 = ∑ c : Fin d, ‖ξ c‖ ^ 2 := EuclideanSpace.norm_sq_eq ξ
    rw [hξ, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  calc ∑ c : Fin d, (t * ξ c) ^ 2 / 2
      = (t ^ 2 / 2) * ∑ c : Fin d, ξ c ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = t ^ 2 / 2 := by rw [hnorm, mul_one]

private lemma memLp_two_exp_mul_inner_stdGaussianVec [IsFiniteMeasure P] {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    {ξ : EuclideanSpace ℝ (Fin d)} (t : ℝ) :
    MemLp (fun ω ↦ Real.exp (t * inner ℝ (z ω) ξ)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * inner ℝ (z ω) ξ)) P :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp_aemeasurable
      (aemeasurable_inner_of_isStdGaussianVec hz ξ) |>.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun ω ↦ (Real.exp (t * inner ℝ (z ω) ξ)) ^ 2) =
      fun ω ↦ Real.exp ((2 * t) * inner ℝ (z ω) ξ) := by
    ext ω
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  exact integrable_exp_mul_inner_stdGaussianVec hz (ξ := ξ) (2 * t)

private lemma variance_exp_mul_inner_stdGaussianVec [IsProbabilityMeasure P] {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    variance (fun ω ↦ Real.exp (t * inner ℝ (z ω) ξ)) P =
      Real.exp (2 * t ^ 2) - Real.exp (t ^ 2) := by
  rw [variance_eq_sub (memLp_two_exp_mul_inner_stdGaussianVec hz t)]
  have hsq : (fun ω ↦ (Real.exp (t * inner ℝ (z ω) ξ)) ^ 2) =
      fun ω ↦ Real.exp ((2 * t) * inner ℝ (z ω) ξ) := by
    ext ω
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  change (∫ ω, (Real.exp (t * inner ℝ (z ω) ξ)) ^ 2 ∂P) -
      (∫ ω, Real.exp (t * inner ℝ (z ω) ξ) ∂P) ^ 2 = _
  rw [hsq, integral_exp_mul_inner_stdGaussianVec hz hξ (2 * t),
    integral_exp_mul_inner_stdGaussianVec hz hξ t]
  have he1 : Real.exp ((2 * t) ^ 2 / 2) = Real.exp (2 * t ^ 2) := by
    congr 1; ring
  have he2 : (Real.exp (t ^ 2 / 2)) ^ 2 = Real.exp (t ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [he1, he2]

end GaussianProjectionHelpers

/-! ### 2. Counterexample 1: Swapped Partition Indices in Corollary 1 -/

section CounterexampleCorollary1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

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

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
        integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma variance_finset_sum_of_indep [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⟂ᵢ[P] f j) :
    variance (fun ω ↦ ∑ i ∈ s, f i ω) P = ∑ i ∈ s, variance (f i) P := by
  classical
  rw [variance_fun_sum' hf]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hf i hi).aestronglyMeasurable.aemeasurable
  · intro j hj hij
    exact (hind i hi j hj hij.symm).covariance_eq_zero (hf i hi) (hf j hj)
  · intro hi'
    exact absurd hi hi'

private lemma continuous_attentionWeight {d L : ℕ} [NeZero L] (β : ℝ)
    (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) :
    Continuous (fun q ↦ attentionWeight β q X i) := by
  have hlin : ∀ j : Fin L, Continuous (fun q : EuclideanSpace ℝ (Fin d) ↦ β * inner ℝ (X j) q) :=
    fun j ↦ continuous_const.mul (continuous_const.inner continuous_id)
  have hexp : ∀ j : Fin L, Continuous (fun q : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (β * inner ℝ (X j) q)) :=
    fun j ↦ Real.continuous_exp.comp (hlin j)
  exact (hexp i).div (continuous_finset_sum_real Finset.univ fun j _ ↦ hexp j)
    fun q ↦ (softmaxDenom_pos β q X).ne'

private lemma tendsto_attentionMass_of_tendsto_query {d L : ℕ} [NeZero L] (β : ℝ)
    (v : Fin L → ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    {q : ℕ → EuclideanSpace ℝ (Fin d)} {qStar : EuclideanSpace ℝ (Fin d)}
    (hq : Tendsto q atTop (𝓝 qStar)) :
    Tendsto (fun k ↦ informativeAttentionMass β v (q k) X) atTop
      (𝓝 (informativeAttentionMass β v qStar X)) ∧
    Tendsto (fun k ↦ noiseAttentionMass β v (q k) X) atTop
      (𝓝 (noiseAttentionMass β v qStar X)) := by
  refine ⟨?_, ?_⟩
  · exact tendsto_finset_sum_real _ fun i _ ↦
      (continuous_attentionWeight β X i).continuousAt.tendsto.comp hq
  · exact tendsto_finset_sum_real _ fun j _ ↦
      (continuous_attentionWeight β X j).continuousAt.tendsto.comp hq

private lemma noiseAttentionMass_eq_ratio {d L : ℕ} {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (β θ : ℝ) {ξ qStar : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    (hqStar : qStar = ξ ∨ qStar = -ξ) (z : Fin L → EuclideanSpace ℝ (Fin d)) :
    let s : ℝ := if qStar = ξ then 1 else -1
    let S_I : ℝ := ∑ i ∈ informativeSet v, Real.exp ((β * s) * inner ℝ (z i) ξ)
    let S_N : ℝ := ∑ j ∈ noiseSet v, Real.exp ((β * s) * inner ℝ (z j) ξ)
    noiseAttentionMass β v qStar (tokenMatrix v θ ξ z) =
      S_N / (Real.exp (β * s * θ) * S_I + S_N) := by
  intro s S_I S_N
  have hq_eq : qStar = s • ξ := by
    rcases hqStar with rfl | rfl
    · simp [s]
    · by_cases hneg : (-ξ) = ξ
      · simp [s, hneg]
      · simp [s, hneg]
  have hs_sq : s * s = 1 := by
    dsimp [s]
    split_ifs <;> ring
  have h_inf : ∀ i ∈ informativeSet v,
      Real.exp (β * inner ℝ (tokenMatrix v θ ξ z i) qStar) =
        Real.exp (β * s * θ) * Real.exp ((β * s) * inner ℝ (z i) ξ) := by
    intro i hi
    rw [mem_informativeSet_iff] at hi
    rw [tokenMatrix_apply, hi, one_mul, hq_eq, inner_add_left, inner_smul_left,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
      starRingEnd_apply, star_trivial, ← Real.exp_add]
    congr 1
    ring
  have h_noise : ∀ j ∈ noiseSet v,
      Real.exp (β * inner ℝ (tokenMatrix v θ ξ z j) qStar) =
        Real.exp ((β * s) * inner ℝ (z j) ξ) := by
    intro j hj
    rw [mem_noiseSet_iff] at hj
    rw [tokenMatrix_apply, hj, zero_mul, zero_smul, zero_add, hq_eq, inner_smul_right]
    congr 1
    ring
  have hdenom : softmaxDenom β qStar (tokenMatrix v θ ξ z) =
      Real.exp (β * s * θ) * S_I + S_N := by
    rw [softmaxDenom_def, ← sum_informative_noise hv, Finset.sum_congr rfl h_inf,
      Finset.sum_congr rfl h_noise, ← Finset.mul_sum]
  rw [noiseAttentionMass_def]
  simp only [attentionWeight_def, hdenom]
  rw [← Finset.sum_div, Finset.sum_congr rfl h_noise]

private lemma ratio_lt_of_mean_bounds {a μ R N S_I S_N ε : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hR : 0 < R) (hN : 0 < N)
    (hSN_nn : 0 ≤ S_N) (hSI_lo : μ / 2 ≤ R⁻¹ * S_I) (hSN_hi : N⁻¹ * S_N ≤ 3 * μ / 2)
    (hratio : 3 / (a * R / N) < ε) :
    S_N / (a * S_I + S_N) < ε := by
  have hSI : (μ / 2) * R ≤ S_I := by
    have hmul := mul_le_mul_of_nonneg_left hSI_lo hR.le
    rw [mul_inv_cancel_left₀ hR.ne'] at hmul
    linarith
  have hSN : S_N ≤ (3 * μ / 2) * N := by
    have hmul := mul_le_mul_of_nonneg_left hSN_hi hN.le
    rw [mul_inv_cancel_left₀ hN.ne'] at hmul
    linarith
  have haMR_pos : 0 < a * ((μ / 2) * R) := by positivity
  have hden_ge : a * ((μ / 2) * R) ≤ a * S_I + S_N := by
    have hmul := mul_le_mul_of_nonneg_left hSI ha.le
    linarith
  have h1 : S_N / (a * S_I + S_N) ≤ ((3 * μ / 2) * N) / (a * ((μ / 2) * R)) :=
    div_le_div₀ (by positivity) hSN haMR_pos hden_ge
  have h2 : ((3 * μ / 2) * N) / (a * ((μ / 2) * R)) = 3 / (a * R / N) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hR_ne : R ≠ 0 := hR.ne'
    have hN_ne : N ≠ 0 := hN.ne'
    field_simp [ha_ne, hμ_ne, hR_ne, hN_ne]
  linarith

private lemma prob_noiseAttentionMass_ge_le [IsProbabilityMeasure P] {d L : ℕ} {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (β θ : ℝ) {ξ qStar : EuclideanSpace ℝ (Fin d)}
    (hξ : ‖ξ‖ = 1) (hqStar : qStar = ξ ∨ qStar = -ξ)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (hR : 1 ≤ (informativeSet v).card) (hN : 1 ≤ (noiseSet v).card) {ε : ℝ}
    (hratio : 3 / (Real.exp (β * (if qStar = ξ then 1 else -1) * θ) *
      ((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) < ε) :
    P {ω | ε ≤ noiseAttentionMass β v qStar (tokenMatrix v θ ξ (z ω))} ≤
      ENNReal.ofReal ((Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) /
        ((Real.exp (β ^ 2 / 2) / 2) ^ 2 * ((informativeSet v).card : ℝ)) +
        (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) /
        ((Real.exp (β ^ 2 / 2) / 2) ^ 2 * ((noiseSet v).card : ℝ))) := by
  let s : ℝ := if qStar = ξ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    dsimp [s]
    split_ifs <;> ring
  have hR_pos : (0 : ℝ) < ((informativeSet v).card : ℝ) := Nat.cast_pos.mpr hR
  have hN_pos : (0 : ℝ) < ((noiseSet v).card : ℝ) := Nat.cast_pos.mpr hN
  let Y : Fin L → Ω → ℝ := fun i ω ↦ Real.exp ((β * s) * inner ℝ (z ω i) ξ)
  have hY_memLp : ∀ i : Fin L, MemLp (Y i) 2 P :=
    fun i ↦ memLp_two_exp_mul_inner_stdGaussianVec (hz.1 i) (β * s)
  have hY_mean : ∀ i : Fin L, P[Y i] = Real.exp (β ^ 2 / 2) := by
    intro i
    rw [integral_exp_mul_inner_stdGaussianVec (hz.1 i) hξ (β * s)]
    congr 1
    calc (β * s) ^ 2 / 2 = β ^ 2 * s ^ 2 / 2 := by ring
      _ = β ^ 2 / 2 := by rw [hs_sq, mul_one]
  have hv_pos : 0 ≤ Real.exp (2 * β ^ 2) - Real.exp (β ^ 2) := by
    refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    nlinarith [sq_nonneg β]
  have hY_var : ∀ i : Fin L, variance (Y i) P = Real.exp (2 * β ^ 2) - Real.exp (β ^ 2) := by
    intro i
    rw [variance_exp_mul_inner_stdGaussianVec (hz.1 i) hξ (β * s)]
    have h1 : 2 * (β * s) ^ 2 = 2 * β ^ 2 := by
      calc 2 * (β * s) ^ 2 = 2 * β ^ 2 * s ^ 2 := by ring
        _ = 2 * β ^ 2 := by rw [hs_sq, mul_one]
    have h2 : (β * s) ^ 2 = β ^ 2 := by
      calc (β * s) ^ 2 = β ^ 2 * s ^ 2 := by ring
        _ = β ^ 2 := by rw [hs_sq, mul_one]
    rw [h1, h2]
  have hY_indep : ∀ i j : Fin L, i ≠ j → Y i ⟂ᵢ[P] Y j := by
    intro i j hij
    have hmeas_φ : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((β * s) * inner ℝ u ξ)) :=
      Real.measurable_exp.comp
        (measurable_const.mul ((Continuous.inner continuous_id continuous_const).measurable))
    exact (hz.2.indepFun hij).comp hmeas_φ hmeas_φ
  let μ₀ : ℝ := Real.exp (β ^ 2 / 2)
  have hμ₀_pos : 0 < μ₀ := Real.exp_pos _
  let M_I : Ω → ℝ := fun ω ↦ ((informativeSet v).card : ℝ)⁻¹ * (∑ i ∈ informativeSet v, Y i ω)
  let M_N : Ω → ℝ := fun ω ↦ ((noiseSet v).card : ℝ)⁻¹ * (∑ j ∈ noiseSet v, Y j ω)
  have hMI_mean : P[M_I] = μ₀ := by
    dsimp [M_I]
    rw [integral_const_mul,
      integral_finset_sum_real _ fun i _ ↦ (hY_memLp i).integrable one_le_two]
    have hsum : (∑ i ∈ informativeSet v, P[Y i]) =
        ((informativeSet v).card : ℝ) * μ₀ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hY_mean i, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    exact inv_mul_cancel_left₀ hR_pos.ne' _
  have hMN_mean : P[M_N] = μ₀ := by
    dsimp [M_N]
    rw [integral_const_mul,
      integral_finset_sum_real _ fun j _ ↦ (hY_memLp j).integrable one_le_two]
    have hsum : (∑ j ∈ noiseSet v, P[Y j]) =
        ((noiseSet v).card : ℝ) * μ₀ := by
      rw [Finset.sum_congr rfl fun j _ ↦ hY_mean j, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    exact inv_mul_cancel_left₀ hN_pos.ne' _
  have hMI_memLp : MemLp M_I 2 P :=
    (memLp_finset_sum_real _ fun i _ ↦ hY_memLp i).const_mul _
  have hMN_memLp : MemLp M_N 2 P :=
    (memLp_finset_sum_real _ fun j _ ↦ hY_memLp j).const_mul _
  have hMI_var : variance M_I P =
      (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / ((informativeSet v).card : ℝ) := by
    dsimp [M_I]
    rw [variance_const_mul,
      variance_finset_sum_of_indep _ (fun i _ ↦ hY_memLp i) (fun i _ j _ hij ↦ hY_indep i j hij)]
    have hsum : (∑ i ∈ informativeSet v, variance (Y i) P) =
        ((informativeSet v).card : ℝ) * (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hY_var i, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hR_ne : ((informativeSet v).card : ℝ) ≠ 0 := hR_pos.ne'
    field_simp [hR_ne]
  have hMN_var : variance M_N P =
      (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / ((noiseSet v).card : ℝ) := by
    dsimp [M_N]
    rw [variance_const_mul,
      variance_finset_sum_of_indep _ (fun j _ ↦ hY_memLp j) (fun i _ j _ hij ↦ hY_indep i j hij)]
    have hsum : (∑ j ∈ noiseSet v, variance (Y j) P) =
        ((noiseSet v).card : ℝ) * (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hY_var j, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hN_ne : ((noiseSet v).card : ℝ) ≠ 0 := hN_pos.ne'
    field_simp [hN_ne]
  have hsub : {ω | ε ≤ noiseAttentionMass β v qStar (tokenMatrix v θ ξ (z ω))} ⊆
      {ω | μ₀ / 2 ≤ |M_I ω - P[M_I]|} ∪ {ω | μ₀ / 2 ≤ |M_N ω - P[M_N]|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rw [hMI_mean] at hnot
    rw [hMN_mean] at hnot
    have hMI_lo : μ₀ / 2 ≤ M_I ω := by linarith [(abs_lt.mp hnot.1).1]
    have hMN_hi : M_N ω ≤ 3 * μ₀ / 2 := by linarith [(abs_lt.mp hnot.2).2]
    have hmass_eq := noiseAttentionMass_eq_ratio hv β θ hξ hqStar (z ω)
    dsimp only at hmass_eq
    have hSN_nn : 0 ≤ ∑ j ∈ noiseSet v, Y j ω :=
      Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hlt : noiseAttentionMass β v qStar (tokenMatrix v θ ξ (z ω)) < ε := by
      rw [hmass_eq]
      exact ratio_lt_of_mean_bounds (Real.exp_pos (β * s * θ)) hμ₀_pos hR_pos hN_pos
        hSN_nn hMI_lo hMN_hi hratio
    linarith [show ε ≤ noiseAttentionMass β v qStar (tokenMatrix v θ ξ (z ω)) from hω]
  have hcheb_I := meas_ge_le_variance_div_sq hMI_memLp (half_pos hμ₀_pos)
  have hcheb_N := meas_ge_le_variance_div_sq hMN_memLp (half_pos hμ₀_pos)
  rw [hMI_var] at hcheb_I
  rw [hMN_var] at hcheb_N
  have hterm1_nn : 0 ≤ ((Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) /
      ((informativeSet v).card : ℝ)) / (μ₀ / 2) ^ 2 :=
    div_nonneg (div_nonneg hv_pos hR_pos.le) (sq_nonneg _)
  have hterm2_nn : 0 ≤ ((Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) /
      ((noiseSet v).card : ℝ)) / (μ₀ / 2) ^ 2 :=
    div_nonneg (div_nonneg hv_pos hN_pos.le) (sq_nonneg _)
  calc P {ω | ε ≤ noiseAttentionMass β v qStar (tokenMatrix v θ ξ (z ω))}
      ≤ P ({ω | μ₀ / 2 ≤ |M_I ω - P[M_I]|} ∪ {ω | μ₀ / 2 ≤ |M_N ω - P[M_N]|}) :=
        measure_mono hsub
    _ ≤ P {ω | μ₀ / 2 ≤ |M_I ω - P[M_I]|} + P {ω | μ₀ / 2 ≤ |M_N ω - P[M_N]|} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal
          (((Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / ((informativeSet v).card : ℝ)) /
            (μ₀ / 2) ^ 2) +
        ENNReal.ofReal
          (((Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / ((noiseSet v).card : ℝ)) /
            (μ₀ / 2) ^ 2) :=
        add_le_add hcheb_I hcheb_N
    _ = ENNReal.ofReal ((Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) /
          ((Real.exp (β ^ 2 / 2) / 2) ^ 2 * ((informativeSet v).card : ℝ)) +
          (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) /
          ((Real.exp (β ^ 2 / 2) / 2) ^ 2 * ((noiseSet v).card : ℝ))) := by
        rw [← ENNReal.ofReal_add hterm1_nn hterm2_nn]
        congr 1
        dsimp [μ₀]
        ring

/-- **Counterexample 1** (refuting Corollary 1,
`AttentionLearningv6.tex:504-510`): for any `d : ℕ`, `β θ : ℝ` (and in particular under `d ≥ 1`,
`β > 0`, `θ > 0`), unit signal `ξ` (`‖ξ‖ = 1`), and target equilibrium `qStar ∈ {ξ, -ξ}`:
1. For any partition instance `(L, v)` (`L ≥ 1`) and any query trajectory `q k → qStar`, the
   limiting informative and background-noise attention masses equal `informativeAttentionMass` and
   `noiseAttentionMass` evaluated at `qStar`.
2. Along any sequence of partition instances `(L m, v m)` with
   `R m = (informativeSet (v m)).card → ∞`, `N m = (noiseSet (v m)).card → ∞`, and
   `R m / N m → ∞`, `informativeAttentionMass` converges in probability to `1` (not `0` as
   printed at line 505) and `noiseAttentionMass` converges in probability to `0` (not `1` as
   printed at line 509).
3. For the explicit sequence `R m = (m + 1) ^ 3`, `N m = (m + 1) ^ 2`, `L m = R m + N m`, the
   convergence to `1` and `0` holds **almost surely**. -/
theorem counterexample_corollary_attention_partition {d : ℕ} {β θ : ℝ}
    {ξ qStar : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    (hqStar : qStar = ξ ∨ qStar = -ξ) :
    (∀ {L : ℕ} [NeZero L] (v : Fin L → ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
      (q : ℕ → EuclideanSpace ℝ (Fin d)), Tendsto q atTop (𝓝 qStar) →
        Tendsto (fun k ↦ informativeAttentionMass β v (q k) X) atTop
          (𝓝 (informativeAttentionMass β v qStar X)) ∧
        Tendsto (fun k ↦ noiseAttentionMass β v (q k) X) atTop
          (𝓝 (noiseAttentionMass β v qStar X))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : ℕ → ℕ) (v : ∀ m, Fin (L m) → ℝ)
      (z : ∀ m, Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)),
      (∀ m, IsPartitionIndicator (v m)) →
      (∀ m, IsTokenNoise P (z m)) →
      (∀ m, 1 ≤ (informativeSet (v m)).card) →
      (∀ m, 1 ≤ (noiseSet (v m)).card) →
      Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop →
      Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop →
      Tendsto (fun m ↦ ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ))
        atTop atTop →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ P {ω | ε ≤ |informativeAttentionMass β (v m) qStar
          (tokenMatrix (v m) θ ξ (z m ω)) - 1|}) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ P {ω | ε ≤ |noiseAttentionMass β (v m) qStar
          (tokenMatrix (v m) θ ξ (z m ω)) - 0|}) atTop (𝓝 0)) ∧
    (let R : ℕ → ℕ := fun m ↦ (m + 1) ^ 3
     let N : ℕ → ℕ := fun m ↦ (m + 1) ^ 2
     let L : ℕ → ℕ := fun m ↦ R m + N m
     let v : ∀ m, Fin (L m) → ℝ := fun m i ↦ if i.1 < R m then 1 else 0
     ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
       (z : ∀ m, Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)),
       (∀ m, IsTokenNoise P (z m)) →
       (∀ᵐ ω ∂P, Tendsto (fun m ↦ informativeAttentionMass β (v m) qStar
         (tokenMatrix (v m) θ ξ (z m ω))) atTop (𝓝 1)) ∧
       (∀ᵐ ω ∂P, Tendsto (fun m ↦ noiseAttentionMass β (v m) qStar
         (tokenMatrix (v m) θ ξ (z m ω))) atTop (𝓝 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ v X q hq
    exact tendsto_attentionMass_of_tendsto_query β v X hq
  · intro Ω _ P _ L v z hv hz hR_pos hN_pos hR_lim hN_lim hratio_lim ε hε
    have hL_ne : ∀ m, NeZero (L m) := by
      intro m
      refine ⟨?_⟩
      have hcard := card_informative_add_noise (hv m)
      have := hR_pos m
      omega
    have h_eq_set : ∀ m,
        {ω | ε ≤ |informativeAttentionMass β (v m) qStar
          (tokenMatrix (v m) θ ξ (z m ω)) - 1|} =
        {ω | ε ≤ noiseAttentionMass β (v m) qStar
          (tokenMatrix (v m) θ ξ (z m ω))} := by
      intro m
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hsum := informativeAttentionMass_add_noiseAttentionMass (hv m) β qStar
        (tokenMatrix (v m) θ ξ (z m ω))
      have hnn : 0 ≤ noiseAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω)) :=
        Finset.sum_nonneg fun _ _ ↦ attentionWeight_nonneg _ _ _ _
      have hsub : informativeAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω)) - 1 =
          -noiseAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω)) := by linarith
      rw [hsub, abs_neg, abs_of_nonneg hnn]
    have h_eq_set0 : ∀ m,
        {ω | ε ≤ |noiseAttentionMass β (v m) qStar
          (tokenMatrix (v m) θ ξ (z m ω)) - 0|} =
        {ω | ε ≤ noiseAttentionMass β (v m) qStar
          (tokenMatrix (v m) θ ξ (z m ω))} := by
      intro m
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero]
      have hnn : 0 ≤ noiseAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω)) :=
        Finset.sum_nonneg fun _ _ ↦ attentionWeight_nonneg _ _ _ _
      rw [abs_of_nonneg hnn]
    suffices hmain : Tendsto (fun m ↦ P {ω | ε ≤ noiseAttentionMass β (v m) qStar
        (tokenMatrix (v m) θ ξ (z m ω))}) atTop (𝓝 0) by
      refine ⟨?_, ?_⟩
      · simpa only [h_eq_set] using hmain
      · simpa only [h_eq_set0] using hmain
    let s : ℝ := if qStar = ξ then 1 else -1
    have hexp_pos : 0 < Real.exp (β * s * θ) := Real.exp_pos _
    have hratio_ev : ∀ᶠ m in atTop,
        3 / (Real.exp (β * s * θ) *
          ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) < ε := by
      have hmul_lim : Tendsto (fun m ↦ Real.exp (β * s * θ) *
          (((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ))) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hexp_pos hratio_lim
      have hdiv_lim : Tendsto (fun m ↦ 3 / (Real.exp (β * s * θ) *
          (((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hmul_lim
      filter_upwards [(tendsto_order.mp hdiv_lim).2 ε hε] with m hm
      simpa only [mul_div_assoc] using hm
    let C_var : ℝ := (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / (Real.exp (β ^ 2 / 2) / 2) ^ 2
    have hC_nn : 0 ≤ C_var := by
      dsimp [C_var]
      refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (sq_nonneg _)
      nlinarith [sq_nonneg β]
    have hR_real : Tendsto (fun m ↦ ((informativeSet (v m)).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hR_lim
    have hN_real : Tendsto (fun m ↦ ((noiseSet (v m)).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hN_lim
    have hbound_lim : Tendsto (fun m ↦ ENNReal.ofReal
        (C_var / ((informativeSet (v m)).card : ℝ) +
          C_var / ((noiseSet (v m)).card : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using (tendsto_const_nhds.div_atTop hR_real).add (tendsto_const_nhds.div_atTop hN_real)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hratio_ev] with m hm
    have hbound := prob_noiseAttentionMass_ge_le (hv m) β θ hξ hqStar (hz m)
      (hR_pos m) (hN_pos m) hm
    refine hbound.trans_eq ?_
    congr 1
    dsimp [C_var]
    ring
  · intro R N L v Ω _ P _ z hz
    have hv : ∀ m, IsPartitionIndicator (v m) := by
      intro m i
      dsimp [v]
      split_ifs <;> simp
    have hinf_card : ∀ m, (informativeSet (v m)).card = R m := by
      intro m
      have heq : informativeSet (v m) =
          Finset.univ.filter (fun i : Fin (L m) ↦ i.1 < R m) := by
        ext i
        simp [mem_informativeSet_iff, v]
      rw [heq]
      have hbij : Finset.univ.filter (fun i : Fin (L m) ↦ i.1 < R m) =
          (Finset.range (R m)).attachFin (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            dsimp [L]
            omega) := by
        ext i
        simp [Finset.mem_attachFin]
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    have hnoise_card : ∀ m, (noiseSet (v m)).card = N m := by
      intro m
      have htot := card_informative_add_noise (hv m)
      rw [hinf_card m] at htot
      dsimp [L] at htot
      omega
    have hL_ne : ∀ m, NeZero (L m) := fun m ↦ ⟨by dsimp [L, R]; positivity⟩
    let s : ℝ := if qStar = ξ then 1 else -1
    have hexp_pos : 0 < Real.exp (β * s * θ) := Real.exp_pos _
    let C_var : ℝ := (Real.exp (2 * β ^ 2) - Real.exp (β ^ 2)) / (Real.exp (β ^ 2 / 2) / 2) ^ 2
    have hC_nn : 0 ≤ C_var := by
      dsimp [C_var]
      refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (sq_nonneg _)
      nlinarith [sq_nonneg β]
    have hae_noise : ∀ᵐ ω ∂P, Tendsto (fun m ↦ noiseAttentionMass β (v m) qStar
        (tokenMatrix (v m) θ ξ (z m ω))) atTop (𝓝 0) := by
      have hk_ae : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
          ω ∉ {ω' | (1 / (k + 1 : ℝ)) ≤ noiseAttentionMass β (v m) qStar
            (tokenMatrix (v m) θ ξ (z m ω'))} := by
        intro k
        have hεk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        have hratio_ev : ∀ᶠ m in atTop,
            3 / (Real.exp (β * s * θ) *
              ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) <
              1 / (k + 1 : ℝ) := by
          have hlim : Tendsto (fun m ↦ ((informativeSet (v m)).card : ℝ) /
              ((noiseSet (v m)).card : ℝ)) atTop atTop := by
            have heq : (fun m ↦ ((informativeSet (v m)).card : ℝ) /
                ((noiseSet (v m)).card : ℝ)) = fun m : ℕ ↦ (m : ℝ) + 1 := by
              ext m
              rw [hinf_card m, hnoise_card m]
              dsimp [R, N]
              have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
              push_cast
              field_simp [hm_ne]
            rw [heq]
            exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
          have hmul_lim := Filter.Tendsto.const_mul_atTop hexp_pos hlim
          have hdiv_lim : Tendsto (fun m ↦ 3 / (Real.exp (β * s * θ) *
              (((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hmul_lim
          filter_upwards [(tendsto_order.mp hdiv_lim).2 (1 / (k + 1 : ℝ)) hεk] with m hm
          simpa only [mul_div_assoc] using hm
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hratio_ev
        let g : ℕ → ℝ := fun m ↦
          C_var / ((informativeSet (v (m + M₀))).card : ℝ) +
          C_var / ((noiseSet (v (m + M₀))).card : ℝ)
        have hg_nn : ∀ m, 0 ≤ g m := fun m ↦
          add_nonneg (div_nonneg hC_nn (Nat.cast_nonneg _)) (div_nonneg hC_nn (Nat.cast_nonneg _))
        have hg_sum : Summable g := by
          have hpow : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
            (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
          have h1 : Summable (fun m : ℕ ↦ 2 * C_var * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
            hpow.mul_left (2 * C_var)
          refine Summable.of_nonneg_of_le hg_nn (fun m ↦ ?_) h1
          dsimp [g]
          rw [hinf_card, hnoise_card]
          dsimp [R, N]
          have hm1 : (1 : ℝ) ≤ ((m + M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast by omega
          have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          have hsq1 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + M₀ + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hcube : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + M₀ + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
          have hcast_eq3 : (((m + M₀ + 1) ^ 3 : ℕ) : ℝ) = ((m + M₀ + 1 : ℕ) : ℝ) ^ 3 := by
            push_cast; rfl
          have hcast_eq2 : (((m + M₀ + 1) ^ 2 : ℕ) : ℝ) = ((m + M₀ + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; rfl
          rw [hcast_eq3, hcast_eq2]
          calc C_var / (((m + M₀ + 1 : ℕ) : ℝ) ^ 3) +
                  C_var / (((m + M₀ + 1 : ℕ) : ℝ) ^ 2)
              ≤ C_var / (((m + 1 : ℕ) : ℝ) ^ 2) + C_var / (((m + 1 : ℕ) : ℝ) ^ 2) :=
                add_le_add (div_le_div_of_nonneg_left hC_nn hm1_pos hcube)
                  (div_le_div_of_nonneg_left hC_nn hm1_pos hsq1)
            _ = 2 * C_var * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
        have htail_ne : (∑' m : ℕ, P {ω' | (1 / (k + 1 : ℝ)) ≤
            noiseAttentionMass β (v (m + M₀)) qStar
              (tokenMatrix (v (m + M₀)) θ ξ (z (m + M₀) ω'))}) ≠ ⊤ := by
          have hle : (∑' m : ℕ, P {ω' | (1 / (k + 1 : ℝ)) ≤
              noiseAttentionMass β (v (m + M₀)) qStar
                (tokenMatrix (v (m + M₀)) θ ξ (z (m + M₀) ω'))}) ≤
              ∑' m : ℕ, ENNReal.ofReal (g m) := by
            refine tsum_le_tsum fun m ↦ ?_
            have hbound := prob_noiseAttentionMass_ge_le (hv (m + M₀)) β θ hξ hqStar
              (hz (m + M₀))
              (by rw [hinf_card]; dsimp [R]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
              (by rw [hnoise_card]; dsimp [N]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))
              (hM₀ (m + M₀) (Nat.le_add_left M₀ m))
            refine hbound.trans_eq ?_
            congr 1
            dsimp [g, C_var]
            ring
          rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum] at hle
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        have hshift_ae := ae_eventually_notMem htail_ne
        filter_upwards [hshift_ae] with ω hω
        obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hω
        refine eventually_atTop.mpr ⟨M₁ + M₀, fun m hm ↦ ?_⟩
        have hsub := hM₁ (m - M₀) (by omega)
        have hm_eq : m - M₀ + M₀ = m := by omega
        rwa [hm_eq] at hsub
      filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hω k)
      refine ⟨M₀, fun m hm ↦ ?_⟩
      have hnot := hM₀ m hm
      simp only [not_le] at hnot
      have hnn : 0 ≤ noiseAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω)) :=
        Finset.sum_nonneg fun _ _ ↦ attentionWeight_nonneg _ _ _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      linarith
    refine ⟨?_, hae_noise⟩
    filter_upwards [hae_noise] with ω hω
    have heq : (fun m ↦ informativeAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω))) =
        fun m ↦ 1 - noiseAttentionMass β (v m) qStar (tokenMatrix (v m) θ ξ (z m ω)) := by
      ext m
      have hsum := informativeAttentionMass_add_noiseAttentionMass (hv m) β qStar
        (tokenMatrix (v m) θ ξ (z m ω))
      linarith
    rw [heq]
    simpa using tendsto_const_nhds.sub hω

end CounterexampleCorollary1

end Papers.arxiv_2606_22406
