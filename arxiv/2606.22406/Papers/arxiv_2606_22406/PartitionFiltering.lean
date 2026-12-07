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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_22406.Convergence

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2606_22406.Landscape
import Papers.arxiv_2606_22406.TrajectoryTracking
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Attention Partition Filtering and Joint Non-Vacuity Witness

Formalizes Corollary 1 of Lan V. Truong, *Asymptotic Signal
Subspace Recovery in Softmax Attention Models* (`arXiv:2606.22406v2`), wires it to Theorem 1,
and constructs a `d = 2` joint non-vacuity witness.

## Main declarations

* `corollary_attention_partition`: **Corollary 1**: fixed-`X`, in-probability, and SLLN limits.
* `Papers.arxiv_2606_22406.corollary_attention_partition_of_sgaIterate`: Theorem 1 → Corollary 1.
* `Papers.arxiv_2606_22406.nonvacuous_sga_convergence_d2`: `d = 2` joint non-vacuity witness.

## Source correspondence

* `AttentionLearningv6.tex`, Section 5, Corollary 1: `R_m / N_m → ∞` activates Theorem 1
  unconditionally for
  arbitrary `β, θ > 0` (the source display swaps `ℐ` and `𝒩_o`; prose/proof use `noise → 0`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Exponential Moments and Partition Filtering Bounds -/

section PartitionFilteringHelpers

private lemma tendsto_attentionMass_of_tendsto_query {d L : ℕ} [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
    {q : ℕ → EuclideanSpace ℝ (Fin d)} {qStar : EuclideanSpace ℝ (Fin d)}
    (hq : Tendsto q atTop (𝓝 qStar)) :
    Tendsto (fun k ↦ informativeAttentionMass β v (q k) X) atTop
      (𝓝 (informativeAttentionMass β v qStar X)) ∧
    Tendsto (fun k ↦ noiseAttentionMass β v (q k) X) atTop
      (𝓝 (noiseAttentionMass β v qStar X)) := by
  have hsum (s : Finset (Fin L)) : Continuous (fun y ↦ ∑ i ∈ s, attentionWeight β y X i) :=
    continuous_finsetSum s fun _ _ ↦ by
      simp only [attentionWeight_def, softmaxDenom_def]
      exact Continuous.div (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.inner continuous_id)))
        (continuous_finsetSum Finset.univ fun _ _ ↦ Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.inner continuous_id)))
        (fun y ↦ (softmaxDenom_pos β y X).ne')
  exact ⟨by simpa only [informativeAttentionMass_def, Function.comp_def] using
      ((hsum (informativeSet v)).tendsto qStar).comp hq,
    by simpa only [noiseAttentionMass_def, Function.comp_def] using
      ((hsum (noiseSet v)).tendsto qStar).comp hq⟩

private lemma exp_inner_stdGaussianVec_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * inner ℝ (z ω) u)) P ∧
      (∫ ω, Real.exp (t * inner ℝ (z ω) u) ∂P = Real.exp (t ^ 2 / 2)) ∧
      MemLp (fun ω ↦ Real.exp (t * inner ℝ (z ω) u)) 2 P ∧
      variance (fun ω ↦ Real.exp (t * inner ℝ (z ω) u)) P =
        Real.exp (2 * t ^ 2) - Real.exp (t ^ 2) := by
  have hcomm (s : ℝ) : (fun ω ↦ Real.exp (s * inner ℝ (z ω) u)) =
      fun ω ↦ Real.exp (s * inner ℝ u (z ω)) := funext fun ω ↦ by rw [real_inner_comm]
  have hint (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * inner ℝ (z ω) u)) P := by
    rw [hcomm s]; exact (hz.hasLaw_inner hu).integrable_comp (integrable_exp_mul_gaussianReal s)
  have hinteg (s : ℝ) : ∫ ω, Real.exp (s * inner ℝ (z ω) u) ∂P = Real.exp (s ^ 2 / 2) := by
    rw [hcomm s]; simpa [mgf] using mgf_gaussianReal (hz.hasLaw_inner hu) s
  have hsq : (fun ω ↦ (Real.exp (t * inner ℝ (z ω) u)) ^ 2) =
      fun ω ↦ Real.exp ((2 * t) * inner ℝ (z ω) u) := funext fun ω ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hmem : MemLp (fun ω ↦ Real.exp (t * inner ℝ (z ω) u)) 2 P := by
    rw [memLp_two_iff_integrable_sq (by rw [hcomm t]; exact ((Real.measurable_exp.comp
      (measurable_const.mul (innerSL ℝ u).continuous.measurable)).comp_aemeasurable
        hz.aemeasurable).aestronglyMeasurable), hsq]
    exact hint (2 * t)
  refine ⟨hint t, hinteg t, hmem, ?_⟩
  rw [variance_eq_sub hmem]
  change (∫ ω, (Real.exp (t * inner ℝ (z ω) u)) ^ 2 ∂P) -
      (∫ ω, Real.exp (t * inner ℝ (z ω) u) ∂P) ^ 2 = _
  rw [hsq, hinteg (2 * t), hinteg t, ← Real.exp_nat_mul]
  congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring

private lemma noiseAttentionMass_tokenMatrix_eq {d L : ℕ}
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (β θ : ℝ)
    (ξ q : EuclideanSpace ℝ (Fin d)) (z : Fin L → EuclideanSpace ℝ (Fin d)) :
    noiseAttentionMass β v q (tokenMatrix v θ ξ z) =
      (∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q)) /
        (Real.exp (β * θ * inner ℝ q ξ) *
          (∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (z i) q)) +
         ∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q)) := by
  have hinf : ∀ i ∈ informativeSet v, Real.exp (β * inner ℝ (tokenMatrix v θ ξ z i) q) =
      Real.exp (β * θ * inner ℝ q ξ) * Real.exp (β * inner ℝ (z i) q) := fun i hi ↦ by
    rw [mem_informativeSet_iff] at hi
    rw [tokenMatrix_apply, hi, one_mul, inner_add_left, inner_smul_left, starRingEnd_apply,
      star_trivial, real_inner_comm ξ q, mul_add, Real.exp_add, mul_assoc]
  have hnoise : ∀ j ∈ noiseSet v, Real.exp (β * inner ℝ (tokenMatrix v θ ξ z j) q) =
      Real.exp (β * inner ℝ (z j) q) := fun j hj ↦ by
    rw [mem_noiseSet_iff] at hj; simp [tokenMatrix_apply, hj]
  simp only [noiseAttentionMass_def, attentionWeight_def, ← Finset.sum_div,
    softmaxDenom_def, ← sum_informative_noise hv]
  rw [Finset.sum_congr rfl hinf, Finset.sum_congr rfl hnoise, ← Finset.mul_sum]

private lemma noiseAttentionMass_le_of_empirical_bounds {d L : ℕ}
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (β θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin d)} (z : Fin L → EuclideanSpace ℝ (Fin d))
    {R N μ₀ : ℝ} (hR : 0 < R) (hN : 0 < N) (hμ : 0 < μ₀)
    (hinf_lb : R * (μ₀ / 2) ≤ ∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (z i) q))
    (hnoise_ub : ∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q) ≤ N * (3 * μ₀ / 2)) :
    noiseAttentionMass β v q (tokenMatrix v θ ξ z) ≤
      3 / (Real.exp (β * θ * inner ℝ q ξ) * (R / N)) := by
  rw [noiseAttentionMass_tokenMatrix_eq hv]
  have hnoise_nn : 0 ≤ ∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hden_lb : Real.exp (β * θ * inner ℝ q ξ) * (R * (μ₀ / 2)) ≤
      Real.exp (β * θ * inner ℝ q ξ) * (∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (z i) q)) +
        ∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z j) q) := by
    linarith [mul_le_mul_of_nonneg_left hinf_lb (Real.exp_pos (β * θ * inner ℝ q ξ)).le]
  exact (div_le_div₀ (by positivity) hnoise_ub (by positivity) hden_lb).trans_eq (by
    field_simp [hN.ne', hR.ne', hμ.ne', (Real.exp_pos (β * θ * inner ℝ q ξ)).ne'])

private lemma prob_noiseAttentionMass_ge_le_general {d L : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (β θ : ℝ) {ξ q : EuclideanSpace ℝ (Fin d)}
    (hq_ne : q ≠ 0) {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (hR_pos : 1 ≤ (informativeSet v).card) (hN_pos : 1 ≤ (noiseSet v).card) {ε : ℝ}
    (hratio : 3 / (Real.exp (β * θ * inner ℝ q ξ) *
      (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ))) < ε) :
    P {ω | ε ≤ noiseAttentionMass β v q (tokenMatrix v θ ξ (z ω))} ≤ ENNReal.ofReal
      ((Real.exp (2 * (β * ‖q‖) ^ 2) - Real.exp ((β * ‖q‖) ^ 2)) /
        ((Real.exp ((β * ‖q‖) ^ 2 / 2) / 2) ^ 2 * ((informativeSet v).card : ℝ)) +
       (Real.exp (2 * (β * ‖q‖) ^ 2) - Real.exp ((β * ‖q‖) ^ 2)) /
        ((Real.exp ((β * ‖q‖) ^ 2 / 2) / 2) ^ 2 * ((noiseSet v).card : ℝ))) := by
  let u : EuclideanSpace ℝ (Fin d) := (‖q‖)⁻¹ • q
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq_ne)]
  let α : ℝ := β * ‖q‖; let μ₀ : ℝ := Real.exp (α ^ 2 / 2)
  let Y : Fin L → Ω → ℝ := fun i ω ↦ Real.exp (α * inner ℝ (z ω i) u)
  have hY_eq (i : Fin L) (ω : Ω) : Real.exp (β * inner ℝ (z ω i) q) = Y i ω := by
    dsimp only [Y, α, u]; rw [inner_smul_right]; congr 1
    have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne; field_simp [hq0]
  have hY_indep : iIndepFun Y P := by
    have h1 := hz.2.comp (fun _ w ↦ Real.exp (α * inner ℝ u w))
      fun _ ↦ Real.measurable_exp.comp (measurable_const.mul (innerSL ℝ u).continuous.measurable)
    rwa [show (fun i ↦ (fun w ↦ Real.exp (α * inner ℝ u w)) ∘ fun ω ↦ z ω i) = Y by
      ext i ω; dsimp only [Y, Function.comp_def]; rw [real_inner_comm]] at h1
  have hY_mom := fun i ↦ exp_inner_stdGaussianVec_moments (hz.1 i) hu α
  have htail (s : Finset (Fin L)) (hs : 1 ≤ s.card) :
      P {ω | (s.card : ℝ) * (μ₀ / 2) ≤ |(∑ i ∈ s, Y i ω) - (s.card : ℝ) * μ₀|} ≤
        ENNReal.ofReal ((Real.exp (2 * α ^ 2) - Real.exp (α ^ 2)) /
          ((μ₀ / 2) ^ 2 * (s.card : ℝ))) := by
    classical
    have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
    have hmem : MemLp (fun ω ↦ ∑ i ∈ s, Y i ω) 2 P := by
      simpa [Finset.sum_apply] using memLp_finsetSum s fun i _ ↦ (hY_mom i).2.2.1
    have hmean : ∫ ω, (∑ i ∈ s, Y i ω) ∂P = (s.card : ℝ) * μ₀ := by
      rw [integral_finsetSum s fun i _ ↦ (hY_mom i).1]; simp [fun i ↦ (hY_mom i).2.1, μ₀]
    have hvar : variance (fun ω ↦ ∑ i ∈ s, Y i ω) P =
        (s.card : ℝ) * (Real.exp (2 * α ^ 2) - Real.exp (α ^ 2)) := by
      rw [variance_fun_sum' fun i _ ↦ (hY_mom i).2.2.1, Finset.sum_congr rfl fun i hi ↦
        (Finset.sum_eq_single i (fun j hj hij ↦ (hY_indep.indepFun hij.symm).covariance_eq_zero
          (hY_mom i).2.2.1 (hY_mom j).2.2.1) (fun hi' ↦ absurd hi hi')).trans
          (covariance_self (hY_mom i).2.2.1.aestronglyMeasurable.aemeasurable),
        Finset.sum_congr rfl fun i _ ↦ (hY_mom i).2.2.2]; simp; ring
    have hcheb := meas_ge_le_variance_div_sq hmem (by positivity : 0 < (s.card : ℝ) * (μ₀ / 2))
    rw [hmean, hvar] at hcheb
    exact hcheb.trans_eq (congrArg ENNReal.ofReal
      (by field_simp [hs_pos.ne', (Real.exp_pos (α ^ 2 / 2)).ne']))
  have hsub : {ω | ε ≤ noiseAttentionMass β v q (tokenMatrix v θ ξ (z ω))} ⊆
      {ω | ((informativeSet v).card : ℝ) * (μ₀ / 2) ≤
        |(∑ i ∈ informativeSet v, Y i ω) - ((informativeSet v).card : ℝ) * μ₀|} ∪
      {ω | ((noiseSet v).card : ℝ) * (μ₀ / 2) ≤
        |(∑ j ∈ noiseSet v, Y j ω) - ((noiseSet v).card : ℝ) * μ₀|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hboth; push Not at hboth
    have hinf_lb : ((informativeSet v).card : ℝ) * (μ₀ / 2) ≤
        ∑ i ∈ informativeSet v, Real.exp (β * inner ℝ (z ω i) q) := by
      simp only [hY_eq]; linarith [(abs_lt.mp hboth.1).1]
    have hnoise_ub : ∑ j ∈ noiseSet v, Real.exp (β * inner ℝ (z ω j) q) ≤
        ((noiseSet v).card : ℝ) * (3 * μ₀ / 2) := by
      simp only [hY_eq]; linarith [(abs_lt.mp hboth.2).2]
    linarith [noiseAttentionMass_le_of_empirical_bounds hv β θ ξ (z ω) (Nat.cast_pos.mpr hR_pos)
      (Nat.cast_pos.mpr hN_pos) (Real.exp_pos (α ^ 2 / 2)) hinf_lb hnoise_ub]
  have hvar_nn : 0 ≤ Real.exp (2 * α ^ 2) - Real.exp (α ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg α]))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (htail (informativeSet v) hR_pos) (htail (noiseSet v) hN_pos)).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm))

end PartitionFilteringHelpers

/-! ### 2. Corollary 1: Asymptotic Attention Partition Filtering -/

section Corollary1

/-- **Corollary 1 (`AttentionLearningv6.tex:502-511`, Asymptotic Attention Partition Filtering,
repaired)**: for `d : ℕ`, `β > 0`, `θ : ℝ`, `‖ξ‖ = 1`, and `qStar ∈ {ξ, -ξ}`:
1. Fixed-`X` limits `informativeAttentionMass` and `noiseAttentionMass` as `q k → qStar`.
2. Diagonal in-probability filtering (`→ 1` and `→ 0`) along `R_m / N_m → ∞`, `R_m, N_m → ∞`.
3. SLLN almost sure filtering along `R_m, N_m → ∞` and `R_m / N_m → ∞`. -/
theorem corollary_attention_partition {d : ℕ}
    {β θ : ℝ} (hβ : 0 < β) {ξ qStar : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    (hqStar : qStar = ξ ∨ qStar = -ξ) :
    (∀ {L : ℕ} [NeZero L] (v : Fin L → ℝ) (X : Fin L → EuclideanSpace ℝ (Fin d))
      (q : ℕ → EuclideanSpace ℝ (Fin d)), Tendsto q atTop (𝓝 qStar) →
        Tendsto (fun k ↦ informativeAttentionMass β v (q k) X) atTop
          (𝓝 (informativeAttentionMass β v qStar X)) ∧
        Tendsto (fun k ↦ noiseAttentionMass β v (q k) X) atTop
          (𝓝 (noiseAttentionMass β v qStar X))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : ℕ → ℕ) (v : ∀ m, Fin (L m) → ℝ) (q : ℕ → EuclideanSpace ℝ (Fin d))
      (z : ∀ m, Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)),
      Tendsto q atTop (𝓝 qStar) → (∀ m, IsPartitionIndicator (v m)) →
      (∀ m, IsTokenNoise P (z m)) →
      (∀ m, 1 ≤ (informativeSet (v m)).card) → (∀ m, 1 ≤ (noiseSet (v m)).card) →
      Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop →
      Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop →
      Tendsto (fun m ↦ ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ))
        atTop atTop → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ P {ω | ε ≤ |informativeAttentionMass β (v m) (q m)
          (tokenMatrix (v m) θ ξ (z m ω)) - 1|}) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ P {ω | ε ≤ |noiseAttentionMass β (v m) (q m)
          (tokenMatrix (v m) θ ξ (z m ω)) - 0|}) atTop (𝓝 0)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ n, IsStdGaussianVec P (z n)) → iIndepFun z P → ∀ (R N : ℕ → ℕ),
      (∀ m, 1 ≤ R m) → (∀ m, 1 ≤ N m) → Tendsto R atTop atTop → Tendsto N atTop atTop →
      Tendsto (fun m ↦ (R m : ℝ) / (N m : ℝ)) atTop atTop →
      let L : ℕ → ℕ := fun m ↦ R m + N m
      let v : ∀ m, Fin (L m) → ℝ := fun m i ↦ if i.1 < R m then 1 else 0
      let zTuple : ∀ m, Ω → Fin (L m) → EuclideanSpace ℝ (Fin d) :=
        fun m ω i ↦ if i.1 < R m then z (2 * i.1) ω else z (2 * (i.1 - R m) + 1) ω
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ informativeAttentionMass β (v m) qStar
        (tokenMatrix (v m) θ ξ (zTuple m ω))) atTop (𝓝 1)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun m ↦ noiseAttentionMass β (v m) qStar
        (tokenMatrix (v m) θ ξ (zTuple m ω))) atTop (𝓝 0))) := by
  have hqStar_norm : ‖qStar‖ = 1 := by rcases hqStar with rfl | rfl <;> simp [hξ]
  refine ⟨fun {L} _ v X q hq ↦ tendsto_attentionMass_of_tendsto_query β v X hq, ?_, ?_⟩
  · intro Ω _ P _ L v q z hq hv hz hR_pos hN_pos hR_lim hN_lim hratio_lim ε hε
    have hnn (m) (ω) : 0 ≤ noiseAttentionMass β (v m) (q m) (tokenMatrix (v m) θ ξ (z m ω)) := by
      rw [noiseAttentionMass_def]; exact Finset.sum_nonneg fun _ _ ↦ attentionWeight_nonneg _ _ _ _
    have hmain : Tendsto (fun m ↦ P {ω | ε ≤ noiseAttentionMass β (v m) (q m)
        (tokenMatrix (v m) θ ξ (z m ω))}) atTop (𝓝 0) := by
      have hq_norm : Tendsto (fun m ↦ ‖q m‖) atTop (𝓝 1) := by rw [← hqStar_norm]; exact hq.norm
      have hq_ev : ∀ᶠ m in atTop, q m ≠ 0 ∧ ‖q m‖ ≤ 2 := by
        filter_upwards [(tendsto_order.mp hq_norm).1 (1 / 2) (by norm_num),
          (tendsto_order.mp hq_norm).2 2 (by norm_num)] with m hm1 hm2
        exact ⟨norm_ne_zero_iff.mp (by linarith), hm2.le⟩
      let c₀ : ℝ := Real.exp (β * θ * inner ℝ qStar ξ - 1)
      have hexp_lim : Tendsto (fun m ↦ Real.exp (β * θ * inner ℝ (q m) ξ)) atTop
          (𝓝 (Real.exp (β * θ * inner ℝ qStar ξ))) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.inner continuous_const))).continuousAt.tendsto.comp hq
      have hexp_ev : ∀ᶠ m in atTop, c₀ ≤ Real.exp (β * θ * inner ℝ (q m) ξ) := by
        filter_upwards [(tendsto_order.mp hexp_lim).1 c₀ (Real.exp_lt_exp.mpr (by linarith))]
          with m hm using hm.le
      have hratio_ev : ∀ᶠ m in atTop, 3 / (Real.exp (β * θ * inner ℝ (q m) ξ) *
          (((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ))) < ε := by
        have hdiv_lim : Tendsto (fun m ↦ 3 / (c₀ *
            (((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (Real.exp_pos _) hratio_lim)
        filter_upwards [(tendsto_order.mp hdiv_lim).2 ε hε, hexp_ev] with m hm hexp
        exact (div_le_div_of_nonneg_left (by norm_num) (mul_pos (Real.exp_pos _)
          (div_pos (Nat.cast_pos.mpr (hR_pos m)) (Nat.cast_pos.mpr (hN_pos m))))
          (mul_le_mul_of_nonneg_right hexp
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans_lt hm
      let C_var : ℝ := 4 * Real.exp (2 * (2 * β) ^ 2)
      have hbound_lim : Tendsto (fun m ↦ ENNReal.ofReal
          (C_var / ((informativeSet (v m)).card : ℝ) +
            C_var / ((noiseSet (v m)).card : ℝ))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]; refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        simpa using (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hR_lim)).add
          (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN_lim))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [hq_ev, hratio_ev] with m ⟨hq_ne, hq_le2⟩ hrat
      refine (prob_noiseAttentionMass_ge_le_general (hv m) β θ hq_ne (hz m)
        (hR_pos m) (hN_pos m) hrat).trans (ENNReal.ofReal_le_ofReal ?_)
      have hnum_le : Real.exp (2 * (β * ‖q m‖) ^ 2) - Real.exp ((β * ‖q m‖) ^ 2) ≤
          Real.exp (2 * (2 * β) ^ 2) := by
        have hα : (β * ‖q m‖) ^ 2 ≤ (2 * β) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hq_le2 hβ.le, mul_nonneg hβ.le (norm_nonneg (q m))]
        linarith [Real.exp_pos ((β * ‖q m‖) ^ 2), Real.exp_le_exp.mpr (by linarith :
          2 * (β * ‖q m‖) ^ 2 ≤ 2 * (2 * β) ^ 2)]
      have hden_ge : (1 : ℝ) / 4 ≤ (Real.exp ((β * ‖q m‖) ^ 2 / 2) / 2) ^ 2 := by
        nlinarith [Real.one_le_exp (by positivity : 0 ≤ (β * ‖q m‖) ^ 2 / 2)]
      have hterm (k : ℕ) (hk : 1 ≤ k) :
          (Real.exp (2 * (β * ‖q m‖) ^ 2) - Real.exp ((β * ‖q m‖) ^ 2)) /
            ((Real.exp ((β * ‖q m‖) ^ 2 / 2) / 2) ^ 2 * (k : ℝ)) ≤ C_var / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [div_le_div_iff₀ (by positivity) hk_pos]
        calc _ ≤ Real.exp (2 * (2 * β) ^ 2) * (k : ℝ) := by gcongr
          _ = C_var * ((1 / 4 : ℝ) * (k : ℝ)) := by dsimp only [C_var]; ring
          _ ≤ C_var * ((Real.exp ((β * ‖q m‖) ^ 2 / 2) / 2) ^ 2 * (k : ℝ)) := by gcongr
      exact add_le_add (hterm _ (hR_pos m)) (hterm _ (hN_pos m))
    refine ⟨hmain.congr fun m ↦ congrArg P (Set.ext fun ω ↦ ?_),
      hmain.congr fun m ↦ congrArg P (Set.ext fun ω ↦ ?_)⟩
    · have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); have := hR_pos m; omega⟩
      have := informativeAttentionMass_add_noiseAttentionMass (hv m) β (q m)
        (tokenMatrix (v m) θ ξ (z m ω))
      simp only [Set.mem_ofPred_eq, show informativeAttentionMass β (v m) (q m)
        (tokenMatrix (v m) θ ξ (z m ω)) - 1 = -noiseAttentionMass β (v m) (q m)
        (tokenMatrix (v m) θ ξ (z m ω)) by linarith, abs_neg, abs_of_nonneg (hnn m ω)]
    · simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonneg (hnn m ω)]
  · intro Ω _ P _ z hz_std hz_ind R N hR_pos hN_pos hR_lim hN_lim hratio_lim L v zTuple
    have hv : ∀ m, IsPartitionIndicator (v m) := fun m i ↦ by dsimp only [v]; split_ifs <;> simp
    have hL_ne : ∀ m, NeZero (L m) := fun m ↦ ⟨by dsimp only [L]; have := hR_pos m; omega⟩
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ Real.exp (β * inner ℝ w qStar)
    have hφ_meas : Measurable φ := by
      rw [show φ = fun w ↦ Real.exp (β * inner ℝ qStar w) from
        funext fun w ↦ by dsimp only [φ]; rw [real_inner_comm]]
      exact Real.measurable_exp.comp (measurable_const.mul (innerSL ℝ qStar).continuous.measurable)
    have hφ_mom := fun n ↦ exp_inner_stdGaussianVec_moments (hz_std n) hqStar_norm β
    have hφ_ident (n : ℕ) : IdentDistrib (fun ω ↦ φ (z n ω)) (fun ω ↦ φ (z 0 ω)) P P :=
      ⟨hφ_meas.comp_aemeasurable (hz_std n).aemeasurable,
        hφ_meas.comp_aemeasurable (hz_std 0).aemeasurable, by
        change Measure.map (φ ∘ z n) P = Measure.map (φ ∘ z 0) P
        rw [← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hz_std n).aemeasurable,
          ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hz_std 0).aemeasurable,
          map_eq_of_isStdGaussianVec (hz_std n) (hz_std 0)]⟩
    have hφ_ind := hz_ind.comp (fun _ w ↦ φ w) (fun _ ↦ hφ_meas)
    let Y_even : ℕ → Ω → ℝ := fun r ω ↦ φ (z (2 * r) ω)
    let Y_odd : ℕ → Ω → ℝ := fun n ω ↦ φ (z (2 * n + 1) ω)
    have hslln_even : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
        (∑ r ∈ Finset.range M, Y_even r ω) / (M : ℝ)) atTop (𝓝 (Real.exp (β ^ 2 / 2))) :=
      (show ∫ x, Y_even 0 x ∂P = Real.exp (β ^ 2 / 2) from (hφ_mom 0).2.1) ▸
        ProbabilityTheory.strong_law_ae_real Y_even (hφ_mom 0).1
          (fun r₁ r₂ hr ↦ hφ_ind.indepFun (by omega : 2 * r₁ ≠ 2 * r₂)) (fun r ↦ hφ_ident (2 * r))
    have hslln_odd : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
        (∑ n ∈ Finset.range M, Y_odd n ω) / (M : ℝ)) atTop (𝓝 (Real.exp (β ^ 2 / 2))) :=
      (show ∫ x, Y_odd 0 x ∂P = Real.exp (β ^ 2 / 2) from (hφ_mom 1).2.1) ▸
        ProbabilityTheory.strong_law_ae_real Y_odd (hφ_mom 1).1
          (fun n₁ n₂ hn ↦ hφ_ind.indepFun (by omega : 2 * n₁ + 1 ≠ 2 * n₂ + 1))
          (fun n ↦ (hφ_ident (2 * n + 1)).trans (hφ_ident 1).symm)
    have hsum_even_eq (m : ℕ) (ω : Ω) :
        (∑ i ∈ informativeSet (v m), Real.exp (β * inner ℝ (zTuple m ω i) qStar)) =
          ∑ r ∈ Finset.range (R m), Y_even r ω :=
      Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ by
        rw [mem_informativeSet_iff] at hi; simp only [v, Finset.mem_range] at hi ⊢
        split_ifs at hi <;> linarith) (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦
        have hr' := Finset.mem_range.mp hr
        ⟨⟨r, by dsimp only [L]; omega⟩, by simp [mem_informativeSet_iff, v, hr'], rfl⟩)
        (fun i hi ↦ by rw [mem_informativeSet_iff] at hi; dsimp only [Y_even, φ, zTuple, v] at hi ⊢
                       split_ifs at hi ⊢ <;> first | rfl | linarith)
    have hsum_odd_eq (m : ℕ) (ω : Ω) :
        (∑ j ∈ noiseSet (v m), Real.exp (β * inner ℝ (zTuple m ω j) qStar)) =
          ∑ n ∈ Finset.range (N m), Y_odd n ω :=
      Finset.sum_bij (fun j _ ↦ j.1 - R m) (fun j hj ↦ by
        have hjL : j.1 < R m + N m := j.2; rw [mem_noiseSet_iff] at hj
        simp only [v, Finset.mem_range] at hj ⊢; split_ifs at hj <;> [norm_num at hj; omega])
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          rw [mem_noiseSet_iff] at hj₁ hj₂; dsimp only [v] at hj₁ hj₂
          split_ifs at hj₁ <;> split_ifs at hj₂ <;> first | linarith | exact Fin.ext (by omega))
        (fun n hn ↦ ⟨⟨R m + n, by dsimp only [L]; have := Finset.mem_range.mp hn; omega⟩, by
          rw [mem_noiseSet_iff]; dsimp only [v]; split_ifs <;> [omega; rfl], by simp⟩)
        (fun j hj ↦ by rw [mem_noiseSet_iff] at hj; dsimp only [Y_odd, φ, zTuple, v] at hj ⊢
                       split_ifs at hj ⊢ <;> first | rfl | linarith)
    have hae_noise : ∀ᵐ ω ∂P, Tendsto (fun m ↦ noiseAttentionMass β (v m) qStar
        (tokenMatrix (v m) θ ξ (zTuple m ω))) atTop (𝓝 0) := by
      filter_upwards [hslln_even, hslln_odd] with ω heven_ω hodd_ω
      let A (m : ℕ) := ∑ i ∈ informativeSet (v m), Real.exp (β * inner ℝ (zTuple m ω i) qStar)
      let B (m : ℕ) := ∑ j ∈ noiseSet (v m), Real.exp (β * inner ℝ (zTuple m ω j) qStar)
      have hsum_ratio : Tendsto (fun m ↦ A m / B m) atTop atTop := by
        refine (Filter.Tendsto.atTop_mul_pos (div_pos (Real.exp_pos _) (Real.exp_pos _)) hratio_lim
          (((heven_ω.comp hR_lim).congr (f₂ := fun m ↦ A m / (R m : ℝ)) fun m ↦ by
            simp only [Function.comp_def, A, hsum_even_eq]).div
            ((hodd_ω.comp hN_lim).congr (f₂ := fun m ↦ B m / (N m : ℝ)) fun m ↦ by
              simp only [Function.comp_def, B, hsum_odd_eq])
            (Real.exp_pos _).ne')).congr' (Filter.Eventually.of_forall fun m ↦ ?_)
        have hR_ne : (R m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hR_pos m; omega)
        have hN_ne : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN_pos m; omega)
        dsimp only [Pi.div_apply]; field_simp [hR_ne, hN_ne]
      let c_sig : ℝ := Real.exp (β * θ * inner ℝ qStar ξ)
      refine (tendsto_inv_atTop_zero.comp ((Filter.Tendsto.const_mul_atTop
        (Real.exp_pos (β * θ * inner ℝ qStar ξ)) hsum_ratio).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).congr' (Filter.Eventually.of_forall fun m ↦ ?_)
      dsimp only; rw [noiseAttentionMass_tokenMatrix_eq (hv m) β θ ξ qStar (zTuple m ω)]
      have hB_pos : 0 < B m := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        ⟨⟨R m, by dsimp only [L]; have := hN_pos m; omega⟩, by simp [mem_noiseSet_iff, v]⟩
      have hden_pos : 0 < c_sig * A m + B m := add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)) hB_pos
      change (c_sig * (A m / B m) + 1)⁻¹ = B m / (c_sig * A m + B m)
      field_simp [hB_pos.ne', hden_pos.ne']
    refine ⟨?_, hae_noise⟩
    filter_upwards [hae_noise] with ω hω
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hω).congr fun m ↦ by
      linarith [informativeAttentionMass_add_noiseAttentionMass (hv m) β qStar
        (tokenMatrix (v m) θ ξ (zTuple m ω))]

/-- **End-to-End Theorem 1 → Corollary 1**: for `d ≥ 1`,
`β > 0`, `θ > 0`, and partitions `(L m, v m)` with `R m → ∞`, `N m → ∞`, and `R m / N m → ∞`,
eventually in `m` the SGA iterate converges `P`-a.s. to `q* ∈ {ξ, -ξ}` along which (1) fixed-`X`
limits, (2) diagonal in-probability filtering, and (3) SLLN a.s. filtering all hold. -/
theorem corollary_attention_partition_of_sgaIterate {d : ℕ} (hd : 1 ≤ d)
    {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) {L : ℕ → ℕ} {v : ∀ m, Fin (L m) → ℝ}
    (hv : ∀ m, IsPartitionIndicator (v m)) (hR_pos : ∀ m, 1 ≤ (informativeSet (v m)).card)
    (hN_pos : ∀ m, 1 ≤ (noiseSet (v m)).card)
    (hR : Tendsto (fun m ↦ (informativeSet (v m)).card) atTop atTop)
    (hN : Tendsto (fun m ↦ (noiseSet (v m)).card) atTop atTop)
    (hratio : Tendsto (fun m ↦
      ((informativeSet (v m)).card : ℝ) / ((noiseSet (v m)).card : ℝ)) atTop atTop) :
    ∀ᶠ m in atTop, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
      [IsProbabilityMeasure P] {ξ : EuclideanSpace ℝ (Fin d)}, ‖ξ‖ = 1 →
      ∀ {zSeq : ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin d)}, (∀ k, IsTokenNoise P (zSeq k)) →
      ∀ {γ : ℕ → ℝ}, ProbabilityTheory.IsRobbinsMonroStepSize γ → (∀ k, γ k ≠ 0) →
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))) →
      (∀ k, Indep (MeasurableSpace.comap (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq (k + 1) ω))
        inferInstance) (ℱ k) P) →
      ∀ {q₀ : EuclideanSpace ℝ (Fin d)}, q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      let qIter := sgaIterate β (fun k ↦ γ k / (d : ℝ) ^ 2)
        (fun n ω₀ ↦ tokenMatrix (v m) θ ξ (zSeq n ω₀)) q₀
      ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin d))),
        Tendsto (fun k ↦ qIter k ω) atTop (𝓝 qStar) ∧
        (∀ X : Fin (L m) → EuclideanSpace ℝ (Fin d),
          Tendsto (fun k ↦ informativeAttentionMass β (v m) (qIter k ω) X)
            atTop (𝓝 (informativeAttentionMass β (v m) qStar X)) ∧
          Tendsto (fun k ↦ noiseAttentionMass β (v m) (qIter k ω) X)
            atTop (𝓝 (noiseAttentionMass β (v m) qStar X))) ∧
        (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (zTest : ∀ n, Ω' → Fin (L n) → EuclideanSpace ℝ (Fin d)),
          (∀ n, IsTokenNoise P' (zTest n)) → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ P' {ω' | ε ≤ |informativeAttentionMass β (v n) (qIter n ω)
            (tokenMatrix (v n) θ ξ (zTest n ω')) - 1|}) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ P' {ω' | ε ≤ |noiseAttentionMass β (v n) (qIter n ω)
            (tokenMatrix (v n) θ ξ (zTest n ω')) - 0|}) atTop (𝓝 0)) ∧
        (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (zSLLN : ℕ → Ω' → EuclideanSpace ℝ (Fin d)), (∀ n, IsStdGaussianVec P' (zSLLN n)) →
          iIndepFun zSLLN P' → ∀ (R' N' : ℕ → ℕ), (∀ n, 1 ≤ R' n) → (∀ n, 1 ≤ N' n) →
          Tendsto R' atTop atTop → Tendsto N' atTop atTop →
          Tendsto (fun n ↦ (R' n : ℝ) / (N' n : ℝ)) atTop atTop →
          let v' : ∀ n, Fin (R' n + N' n) → ℝ := fun n i ↦ if i.1 < R' n then 1 else 0
          let zTup : ∀ n, Ω' → Fin (R' n + N' n) → EuclideanSpace ℝ (Fin d) := fun n ω' i ↦
            if i.1 < R' n then zSLLN (2 * i.1) ω' else zSLLN (2 * (i.1 - R' n) + 1) ω'
          (∀ᵐ ω' ∂P', Tendsto (fun n ↦ informativeAttentionMass β (v' n) qStar
            (tokenMatrix (v' n) θ ξ (zTup n ω'))) atTop (𝓝 1)) ∧
          (∀ᵐ ω' ∂P', Tendsto (fun n ↦ noiseAttentionMass β (v' n) qStar
            (tokenMatrix (v' n) θ ξ (zTup n ω'))) atTop (𝓝 0))) := by
  filter_upwards [eventually_ae_exists_tendsto_sgaIterate_of_ratio_atTop
    hd hβ hθ hv hR hN hratio] with m hm
  have : NeZero (L m) := ⟨by have := card_informative_add_noise (hv m); have := hR_pos m; omega⟩
  intro Ω mΩ ℱ P _ ξ hξ zSeq hz γ hγ hγ_ne hX_meas hX_ind q₀ hq₀ qIter
  filter_upwards [hm hξ hz hγ hγ_ne hX_meas hX_ind hq₀] with ω ⟨qStar, hqStar_mem, hq_lim⟩
  have hcor := corollary_attention_partition (θ := θ) hβ hξ (by simpa using hqStar_mem)
  exact ⟨qStar, hqStar_mem, hq_lim, fun X ↦ hcor.1 (v m) X _ hq_lim,
    fun {Ω'} _ P' _ zTest hzTest ε hε ↦
      hcor.2.1 P' L v _ zTest hq_lim hv hzTest hR_pos hN_pos hR hN hratio ε hε,
    fun {Ω'} _ P' _ zSLLN hz_std hz_ind R' N' hR'_p hN'_p hR'_l hN'_l hrat' ↦
      hcor.2.2 P' zSLLN hz_std hz_ind R' N' hR'_p hN'_p hR'_l hN'_l hrat'⟩

end Corollary1

/-! ### 3. Joint Non-Vacuity Witness in Dimension `d = 2` -/

section NonVacuity

private lemma iIndepFun_comp_measurePreserving {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {β : ι → Type*}
    {mβ : ∀ i, MeasurableSpace (β i)} {φ : Ω → Ω'} (hφ : MeasurePreserving φ P P')
    {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (φ ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) from by
    ext ω; simp, hφ.measure_preimage
    (Finset.measurableSet_biInter S fun i hi ↦ (hf i) (hsets i hi)).nullMeasurableSet,
    hind S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hφ.measure_preimage ((hf i) (hsets i hi)).nullMeasurableSet).symm

private lemma isStdGaussianVec_infinitePi (k n : ℕ) :
    IsStdGaussianVec (Measure.infinitePi fun _ : ℕ ↦
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
      (fun ω ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (ω k n)) := by
  let μ₀ := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hφ : MeasurePreserving (fun ω : ℕ → ℕ → Fin 2 → ℝ ↦ ω k n)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) n).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ μ₀) k)
  exact ⟨fun c ↦ ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) c).comp hφ).hasLaw,
    iIndepFun_comp_measurePreserving hφ (fun c ↦ measurable_pi_apply c)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)⟩

/-- **Joint Non-Vacuity Witness (`d = 2`)**: explicitly constructs `Ω = ℕ → ℕ → Fin 2 → ℝ` with
nested `Measure.infinitePi` of standard Gaussians, orthogonal unit vectors `ξ = e_0`, `q₀ = e_1`,
`β = θ = 1/2`, `γ k = 1 / (k + 1)`, `R m = (m + 1)^3`, `N m = (m + 1)^2`, and natural
filtrations `ℱ m`, proving all standing hypotheses jointly and deriving Theorem 1 + Corollary 1. -/
theorem nonvacuous_sga_convergence_d2 :
    let Ω : Type := ℕ → ℕ → Fin 2 → ℝ
    let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let R : ℕ → ℕ := fun m ↦ (m + 1) ^ 3
    let N : ℕ → ℕ := fun m ↦ (m + 1) ^ 2
    let L : ℕ → ℕ := fun m ↦ R m + N m
    let v : ∀ m, Fin (L m) → ℝ := fun m i ↦ if i.1 < R m then 1 else 0
    let β : ℝ := 1 / 2; let θ : ℝ := 1 / 2
    let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let zSeq : ∀ m, ℕ → Ω → Fin (L m) → EuclideanSpace ℝ (Fin 2) :=
      fun _ k ω i ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (ω k i.1)
    let zSLLN : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (ω 0 n)
    let qIter : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun m ↦ sgaIterate β
      (fun k ↦ γ k / (2 : ℝ) ^ 2) (fun n ω' ↦ tokenMatrix (v m) θ ξ (zSeq m n ω')) q₀
    IsProbabilityMeasure P ∧ ‖ξ‖ = 1 ∧
      q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ inner ℝ q₀ ξ = 0 ∧
      0 < β ∧ 0 < θ ∧ β * θ < 1 ∧
      ProbabilityTheory.IsRobbinsMonroStepSize γ ∧ (∀ k, γ k ≠ 0) ∧
      (∀ m, IsPartitionIndicator (v m) ∧
        (informativeSet (v m)).card = R m ∧ (noiseSet (v m)).card = N m) ∧
      ∃ ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace Ω),
        (∀ m k, IsTokenNoise P (zSeq m k)) ∧
        (∀ m k, StronglyMeasurable[ℱ m (k + 1)]
          (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq m (k + 1) ω))) ∧
        (∀ m k, Indep (MeasurableSpace.comap
          (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq m (k + 1) ω)) inferInstance) (ℱ m k) P) ∧
        (∀ n, IsStdGaussianVec P (zSLLN n)) ∧ iIndepFun zSLLN P ∧
        (∀ᶠ m in atTop, ∀ᵐ ω ∂P,
          Tendsto (fun k ↦ Metric.infDist (qIter m k ω) {ξ, -ξ}) atTop (𝓝 0)) ∧
        (∀ᶠ m in atTop, ∀ᵐ ω ∂P, ∃ qStar ∈ ({ξ, -ξ} : Set (EuclideanSpace ℝ (Fin 2))),
          Tendsto (fun k ↦ qIter m k ω) atTop (𝓝 qStar) ∧
          (∀ X : Fin (L m) → EuclideanSpace ℝ (Fin 2),
            Tendsto (fun k ↦ informativeAttentionMass β (v m) (qIter m k ω) X)
              atTop (𝓝 (informativeAttentionMass β (v m) qStar X)) ∧
            Tendsto (fun k ↦ noiseAttentionMass β (v m) (qIter m k ω) X)
              atTop (𝓝 (noiseAttentionMass β (v m) qStar X))) ∧
          (∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ P {ω' | ε ≤ |informativeAttentionMass β (v n) (qIter m n ω)
              (tokenMatrix (v n) θ ξ (zSeq n 0 ω')) - 1|}) atTop (𝓝 0) ∧
            Tendsto (fun n ↦ P {ω' | ε ≤ |noiseAttentionMass β (v n) (qIter m n ω)
              (tokenMatrix (v n) θ ξ (zSeq n 0 ω')) - 0|}) atTop (𝓝 0)) ∧
          (∀ᵐ ω' ∂P, Tendsto (fun n ↦ informativeAttentionMass β (v n) qStar (tokenMatrix (v n)
            θ ξ (fun i ↦ if i.1 < R n then zSLLN (2 * i.1) ω' else
              zSLLN (2 * (i.1 - R n) + 1) ω'))) atTop (𝓝 1)) ∧
          (∀ᵐ ω' ∂P, Tendsto (fun n ↦ noiseAttentionMass β (v n) qStar (tokenMatrix (v n)
            θ ξ (fun i ↦ if i.1 < R n then zSLLN (2 * i.1) ω' else
              zSLLN (2 * (i.1 - R n) + 1) ω'))) atTop (𝓝 0))) := by
  intro Ω P R N L v β θ ξ q₀ γ zSeq zSLLN qIter
  have hξ_sq : ‖ξ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [ξ]
  have hξ : ‖ξ‖ = 1 := by nlinarith [norm_nonneg ξ]
  have hq₀_sq : ‖q₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [q₀]
  have hq₀ : q₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg q₀])
  have hq₀_orth : inner ℝ q₀ ξ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [ξ]
  have hβ : 0 < β := by norm_num [β]
  have hθ : 0 < θ := by norm_num [θ]
  have hbt : β * θ < 1 := by norm_num [β, θ]
  have hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ :=
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hγ_ne : ∀ k, γ k ≠ 0 := fun k ↦ div_ne_zero one_ne_zero (by positivity)
  have hv : ∀ m, IsPartitionIndicator (v m) := fun m i ↦ by dsimp only [v]; split_ifs <;> simp
  have hR_card : ∀ m, (informativeSet (v m)).card = R m := fun m ↦ by
    simpa using Finset.card_bij (s := informativeSet (v m)) (t := Finset.range (R m))
      (fun i _ ↦ i.1) (fun i hi ↦ by simp [mem_informativeSet_iff, v] at hi; simp [hi])
      (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ have hr' := Finset.mem_range.mp hr
        ⟨⟨r, by dsimp only [L]; omega⟩, by simp [mem_informativeSet_iff, v, hr'], rfl⟩)
  have hN_card : ∀ m, (noiseSet (v m)).card = N m := fun m ↦ by
    have hsum := card_informative_add_noise (hv m)
    rw [hR_card m] at hsum; change R m + _ = R m + N m at hsum; omega
  have htoEuc : Measurable (fun x : Fin 2 → ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm x) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hind_pair : iIndepFun (fun (p : ℕ × ℕ) (ω : Ω) ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (ω p.1 p.2)) P :=
    iIndepFun_uncurry_infinitePi'
      (fun _ _ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) (fun _ _ ↦ htoEuc)
  have hz : ∀ m k, IsTokenNoise P (zSeq m k) := fun m k ↦
    ⟨fun i ↦ isStdGaussianVec_infinitePi k i.1,
      hind_pair.precomp (g := fun i : Fin (L m) ↦ (k, i.1))
        fun i j h ↦ Fin.ext (Prod.ext_iff.mp h).2⟩
  have hzSLLN_std : ∀ n, IsStdGaussianVec P (zSLLN n) := fun n ↦ isStdGaussianVec_infinitePi 0 n
  have hzSLLN_ind : iIndepFun zSLLN P :=
    hind_pair.precomp (g := fun n : ℕ ↦ (0, n)) fun a b h ↦ (Prod.ext_iff.mp h).2
  let gTok (m : ℕ) (ω₁ : ℕ → Fin 2 → ℝ) : Fin (L m) → EuclideanSpace ℝ (Fin 2) :=
    tokenMatrix (v m) θ ξ (fun i ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (ω₁ i.1))
  have hgTok_meas (m : ℕ) : Measurable (gTok m) := measurable_pi_iff.mpr fun i ↦ by
    rw [show (fun ω₁ : ℕ → Fin 2 → ℝ ↦ gTok m ω₁ i) = fun ω₁ ↦ (v m i * θ) • ξ +
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (ω₁ i.1) from funext fun ω₁ ↦ tokenMatrix_apply ..]
    exact (continuous_const.add continuous_id).measurable.comp (htoEuc.comp (measurable_pi_apply _))
  have hX_sm (m k : ℕ) : StronglyMeasurable (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq m k ω)) :=
    ((hgTok_meas m).comp (measurable_pi_apply k)).stronglyMeasurable
  let ℱ (m : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    MeasureTheory.Filtration.natural (fun k ω ↦ tokenMatrix (v m) θ ξ (zSeq m k ω)) (hX_sm m)
  have hX_meas (m k : ℕ) : StronglyMeasurable[ℱ m (k + 1)]
      (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq m (k + 1) ω)) :=
    MeasureTheory.Filtration.stronglyAdapted_natural (hX_sm m) (k + 1)
  have hX_ind (m k : ℕ) : Indep (MeasurableSpace.comap
      (fun ω ↦ tokenMatrix (v m) θ ξ (zSeq m (k + 1) ω)) inferInstance) (ℱ m k) P :=
    (iIndepFun_infinitePi (fun _ ↦ hgTok_meas m)).indep_comap_natural_of_lt
      (hX_sm m) (Nat.lt_succ_self k)
  have hpow_lim (p : ℕ) (hp : p ≠ 0) : Tendsto (fun m ↦ (m + 1) ^ p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun m hm ↦ hm.trans ((Nat.le_add_right m 1).trans (Nat.le_self_pow hp (m + 1)))⟩
  have hR_lim : Tendsto R atTop atTop := hpow_lim 3 (by decide)
  have hN_lim : Tendsto N atTop atTop := hpow_lim 2 (by decide)
  have hratio_lim : Tendsto (fun m ↦ (R m : ℝ) / (N m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun m ↦ by
      dsimp only [R, N]; push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  refine ⟨inferInstance, hξ, hq₀, hq₀_orth, hβ, hθ, hbt, hγ, hγ_ne,
    fun m ↦ ⟨hv m, hR_card m, hN_card m⟩, ℱ, hz, hX_meas, hX_ind, hzSLLN_std, hzSLLN_ind, ?_, ?_⟩
  · filter_upwards [eventually_ae_tendsto_infDist_sgaIterate_signalSubspace (by decide : 1 ≤ 2)
      hβ hθ hbt hv (by simpa only [hR_card] using hR_lim)
      (by simpa only [hN_card] using hN_lim)] with m hm
    exact hm hξ (hz m) hγ hγ_ne (hX_meas m) (hX_ind m) hq₀
  · filter_upwards [corollary_attention_partition_of_sgaIterate (by decide : 1 ≤ 2) hβ hθ hv
      (fun m ↦ by rw [hR_card m]; exact Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m))
      (fun m ↦ by rw [hN_card m]; exact Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m))
      (by simpa only [hR_card] using hR_lim) (by simpa only [hN_card] using hN_lim)
      (by simpa only [hR_card, hN_card] using hratio_lim)] with m hm
    filter_upwards [hm hξ (hz m) hγ hγ_ne (hX_meas m) (hX_ind m) hq₀] with ω
      ⟨qStar, hqStar_mem, hq_lim, h1, h2, h3⟩
    have h3' := h3 P zSLLN hzSLLN_std hzSLLN_ind R N
      (fun m ↦ Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m))
      (fun m ↦ Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)) hR_lim hN_lim hratio_lim
    exact ⟨qStar, hqStar_mem, hq_lim, h1, h2 P (fun n ↦ zSeq n 0) (fun n ↦ hz n 0), h3'.1, h3'.2⟩

end NonVacuity

end Papers.arxiv_2606_22406
