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

public import Papers.arxiv_2606_22406.ReducedObjectiveDeriv

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic Monotonicity of the 1D Reduced Objective (Repaired Lemma 4)

Formalizes partition exponential-sum bounds, tight two-sided `min 1 (R / N)` scaling for the
expected informative attention mass `𝔼[α(ρ, g)]`, cross-term remainder decay relative to
`min 1 (R / N)`, the deterministic asymptotic slope `asymptoticReducedSlope`, and the four repaired
regimes of Lemma 4 for `reducedObjective1D` from Section 4.1 and
Section 7.4 of Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models*
(`arXiv:2606.22406v2`).

## Main declarations

* `Papers.arxiv_2606_22406.infExpSum`, `Papers.arxiv_2606_22406.noiseExpSum`: partition
  exponential sums `A_0(g) = ∑_{i ∈ ℐ} exp(β g_i)` and `B_0(g) = ∑_{j ∈ 𝒩_o} exp(β g_j)`.
* `Papers.arxiv_2606_22406.integral_informativeMass1D_le`,
  `Papers.arxiv_2606_22406.integral_informativeMass1D_ge`: tight `min 1 (R / N)` upper and lower
  bounds on `𝔼[α(ρ, g)]` uniform over `ρ ∈ [-1, 1]`.
* `Papers.arxiv_2606_22406.integral_infSubNormSq1D_le`,
  `Papers.arxiv_2606_22406.integral_noiseSubNormSq1D_le`,
  `Papers.arxiv_2606_22406.integral_informativeMass1D_mul_subNormSq_le`: `O(R^{-1})` /
  `O(N^{-1})` sub-partition expectation bounds and `O((R^{-1/2} + N^{-1/2}) min 1 (R / N))`
  control of the remainder `𝔼[α (S_ℐ + S_{𝒩_o})]`.
* `Papers.arxiv_2606_22406.asymptoticInformativeMass`,
  `Papers.arxiv_2606_22406.asymptoticReducedSlope`: deterministic asymptotic limit of `α` and
  the reduced objective slope at ratio `c = R / N`.
* Repaired Lemma 4:
  - `Papers.arxiv_2606_22406.eventually_deriv_reducedObjective1D_pos_of_mul_lt_one` (`β θ < 1`,
    all `ρ ∈ [-1, 1]`);
  - `Papers.arxiv_2606_22406.eventually_deriv_reducedObjective1D_pos_nonneg` (`ρ ∈ [0, 1]`,
    arbitrary `β, θ > 0`);
  - `Papers.arxiv_2606_22406.eventually_deriv_reducedObjective1D_pos_proportional` (`R / N → c`
    and `β θ < 1 + c exp(-β θ)`, all `ρ ∈ [-1, 1]`);
  - `Papers.arxiv_2606_22406.eventually_deriv_reducedObjective1D_pos_of_ratio_atTop`
    (`R / N → ∞`, arbitrary `β, θ > 0`, all `ρ ∈ [-1, 1]`).

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.1 & Section 7.4 (Lemma 4, `AttentionLearningv6.tex:238-240`, repaired):
    `eventually_deriv_reducedObjective1D_pos_of_mul_lt_one`,
    `eventually_deriv_reducedObjective1D_pos_nonneg`,
    `eventually_deriv_reducedObjective1D_pos_proportional`,
    `eventually_deriv_reducedObjective1D_pos_of_ratio_atTop`.

## Formalization Notes

Lemma 4 of `arXiv:2606.22406v2` claims `Ψ_d'(ρ) > 0` on all of `[-1, 1]`
under `R → ∞, L - R → ∞, β = O(1), θ_d = O(1)` without restricting `β θ` or `R / (L - R)`.
Because of the omitted signal–noise cross-term (whose derivative contributes
`2 β θ 𝔼[α] + 2 β² θ² ρ 𝔼[α (1 - α)]`), `Ψ_d'(-1) < 0` can occur when `β θ > 1 + c exp(-β θ)`
(see `Papers/arxiv_2606_22406/ErrataLemma4FiniteR.lean`, `ErrataLemma4Asymptotic.lean`, and
`README.md#formalization-notes`). The four theorems below formalize the exact repaired regimes where
`Ψ_d'(ρ) > 0`
holds eventually.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Partition Exponential Sums, Factorization, and Moment Bounds -/

section PartitionMoments

/-- Sum of exponential noise weights `A_0(g) = ∑_{i ∈ ℐ} exp(β g_i)` over informative tokens. -/
noncomputable def infExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) : ℝ :=
  ∑ i ∈ informativeSet v, Real.exp (β * g i)

lemma infExpSum_def {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    infExpSum β v g = ∑ i ∈ informativeSet v, Real.exp (β * g i) := by rfl

/-- Sum of exponential noise weights `B_0(g) = ∑_{j ∈ 𝒩_o} exp(β g_j)` over noise tokens. -/
noncomputable def noiseExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) : ℝ :=
  ∑ j ∈ noiseSet v, Real.exp (β * g j)

lemma noiseExpSum_def {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (g : Fin L → ℝ) :
    noiseExpSum β v g = ∑ j ∈ noiseSet v, Real.exp (β * g j) := by rfl

lemma infExpSum_pos {L : ℕ} (β : ℝ) {v : Fin L → ℝ} (hR : (informativeSet v).Nonempty)
    (g : Fin L → ℝ) : 0 < infExpSum β v g := by
  rw [infExpSum_def]; exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hR

lemma noiseExpSum_pos {L : ℕ} (β : ℝ) {v : Fin L → ℝ} (hN : (noiseSet v).Nonempty)
    (g : Fin L → ℝ) : 0 < noiseExpSum β v g := by
  rw [noiseExpSum_def]; exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hN

private lemma nonneg_of_partition {L : ℕ} {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (i : Fin L) : 0 ≤ v i := by rcases hv i with h | h <;> linarith

private lemma le_one_of_partition {L : ℕ} {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (i : Fin L) : v i ≤ 1 := by rcases hv i with h | h <;> linarith

private lemma abs_le_one_of_partition {L : ℕ} {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (i : Fin L) : |v i| ≤ 1 := by rcases hv i with h | h <;> simp [h]

private lemma neZero_of_partition_nonempty {L : ℕ} {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (hR : (informativeSet v).Nonempty) : NeZero L :=
  ⟨by have := card_informative_add_noise hv; have := Finset.card_pos.mpr hR; omega⟩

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

private lemma integrable_bounded_stdGaussianPi {L : ℕ} {F : (Fin L → ℝ) → ℝ}
    (hcont : Continuous F) {C : ℝ} (hC : ∀ g, |F g| ≤ C) :
    Integrable F (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  exact Integrable.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hC g)

lemma continuous_infExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) : Continuous (infExpSum β v) := by
  have hfun : infExpSum β v = fun g ↦ ∑ i ∈ informativeSet v, Real.exp (β * g i) :=
    funext fun g ↦ infExpSum_def β v g
  rw [hfun]
  exact continuous_finset_sum_real _ fun i _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))

lemma continuous_noiseExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) : Continuous (noiseExpSum β v) := by
  have hfun : noiseExpSum β v = fun g ↦ ∑ j ∈ noiseSet v, Real.exp (β * g j) :=
    funext fun g ↦ noiseExpSum_def β v g
  rw [hfun]
  exact continuous_finset_sum_real _ fun j _ ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply j))

lemma informativeMass1D_eq_exp_ratio {L : ℕ} (β : ℝ) {v : Fin L → ℝ} (hv : IsPartitionIndicator v)
    (θ ρ : ℝ) (g : Fin L → ℝ) :
    informativeMass1D L β v θ ρ g = Real.exp (β * θ * ρ) * infExpSum β v g /
      (Real.exp (β * θ * ρ) * infExpSum β v g + noiseExpSum β v g) := by
  have hI : ∀ i ∈ informativeSet v, Real.exp (β * (θ * v i * ρ + g i)) =
      Real.exp (β * θ * ρ) * Real.exp (β * g i) := fun i hi ↦ by
    rw [mem_informativeSet_iff.mp hi, ← Real.exp_add]; congr 1; ring
  have hN : ∀ j ∈ noiseSet v, Real.exp (β * (θ * v j * ρ + g j)) = Real.exp (β * g j) :=
    fun j hj ↦ by rw [mem_noiseSet_iff.mp hj]; congr 1; ring
  rw [informativeMass1D_eq_sum_informativeSet β hv θ ρ g]
  simp only [softmaxWeight1D_def, ← Finset.sum_div, ← sum_informative_noise hv,
    Finset.sum_congr rfl hI, Finset.sum_congr rfl hN, ← Finset.mul_sum, infExpSum_def,
    noiseExpSum_def]

lemma informativeMass1D_ge_of_exp_ratio {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (hR : (informativeSet v).Nonempty)
    (hN : (noiseSet v).Nonempty) {θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (g : Fin L → ℝ) :
    Real.exp (-(β * θ)) * infExpSum β v g /
        (Real.exp (-(β * θ)) * infExpSum β v g + noiseExpSum β v g) ≤
      informativeMass1D L β v θ ρ g := by
  rw [informativeMass1D_eq_exp_ratio β hv θ ρ g]
  have hA : 0 < infExpSum β v g := infExpSum_pos β hR g
  have hB : 0 < noiseExpSum β v g := noiseExpSum_pos β hN g
  have hexp : Real.exp (-(β * θ)) ≤ Real.exp (β * θ * ρ) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ hθ, hρ.1])
  have h1 : 0 < Real.exp (-(β * θ)) * infExpSum β v g + noiseExpSum β v g := by positivity
  have h2 : 0 < Real.exp (β * θ * ρ) * infExpSum β v g + noiseExpSum β v g := by positivity
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_right hexp hA.le]

lemma informativeMass1D_le_exp_ratio {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (hN : (noiseSet v).Nonempty) {θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (g : Fin L → ℝ) :
    informativeMass1D L β v θ ρ g ≤
      Real.exp (β * θ) * infExpSum β v g * (noiseExpSum β v g)⁻¹ := by
  rw [informativeMass1D_eq_exp_ratio β hv θ ρ g, ← div_eq_mul_inv]
  have hA : 0 ≤ infExpSum β v g := by
    rw [infExpSum_def]; exact Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hB : 0 < noiseExpSum β v g := noiseExpSum_pos β hN g
  have hexp : Real.exp (β * θ * ρ) ≤ Real.exp (β * θ) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ hθ, hρ.2])
  have hden : noiseExpSum β v g ≤
      Real.exp (β * θ * ρ) * infExpSum β v g + noiseExpSum β v g := by
    linarith [mul_nonneg (Real.exp_nonneg (β * θ * ρ)) hA]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hexp hA) hB hden

private lemma probReal_abs_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω - P[X]|} ≤ variance X P / ε ^ 2 := by
  rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff
    (div_nonneg (variance_nonneg X P) (sq_nonneg ε)),
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact meas_ge_le_variance_div_sq hX hε

private lemma integral_exp_mul_coord_stdGaussianPi {L : ℕ} (i : Fin L) (t : ℝ) :
    ∫ g : Fin L → ℝ, Real.exp (t * g i) ∂(stdGaussianPi L) = Real.exp (t ^ 2 / 2) := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hcomp : ∫ g : Fin L → ℝ, Real.exp (t * g i) ∂(stdGaussianPi L) =
      ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 1) :=
    (hasLaw_coord_stdGaussianPi L i).integral_comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  simpa [mgf, hcomp] using hmgf

private lemma memLp_two_exp_mul_coord_stdGaussianPi {L : ℕ} (i : Fin L) (t : ℝ) :
    MemLp (fun g : Fin L → ℝ ↦ Real.exp (t * g i)) 2 (stdGaussianPi L) := by
  have hmeas : AEStronglyMeasurable (fun g : Fin L → ℝ ↦ Real.exp (t * g i)) (stdGaussianPi L) :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  rw [show (fun g : Fin L → ℝ ↦ (Real.exp (t * g i)) ^ 2) = fun g ↦ Real.exp ((2 * t) * g i)
    from by ext g; rw [sq, ← Real.exp_add]; congr 1; ring]
  exact integrable_exp_mul_coord_stdGaussianPi L i (2 * t)

private lemma variance_exp_mul_coord_stdGaussianPi {L : ℕ} (i : Fin L) (t : ℝ) :
    variance (fun g : Fin L → ℝ ↦ Real.exp (t * g i)) (stdGaussianPi L) =
      Real.exp (2 * t ^ 2) - Real.exp (t ^ 2) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  rw [variance_eq_sub (memLp_two_exp_mul_coord_stdGaussianPi i t),
    show ((fun g : Fin L → ℝ ↦ Real.exp (t * g i)) ^ 2) = fun g ↦ Real.exp ((2 * t) * g i)
      from by ext g; simp only [Pi.pow_apply, sq, ← Real.exp_add]; congr 1; ring,
    integral_exp_mul_coord_stdGaussianPi i (2 * t), integral_exp_mul_coord_stdGaussianPi i t,
    show (2 * t) ^ 2 / 2 = 2 * t ^ 2 from by ring,
    show Real.exp (t ^ 2 / 2) ^ 2 = Real.exp (t ^ 2) from by
      rw [sq, ← Real.exp_add]; congr 1; ring]

private lemma prob_finset_exp_sum_tail_le {L : ℕ} (s : Finset (Fin L)) (hs : s.Nonempty)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianPi L).real {g : Fin L → ℝ |
        δ * ((s.card : ℝ) * Real.exp (t ^ 2 / 2)) ≤
          |∑ i ∈ s, Real.exp (t * g i) - (s.card : ℝ) * Real.exp (t ^ 2 / 2)|} ≤
      Real.exp (t ^ 2) / (δ ^ 2 * (s.card : ℝ)) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let f : Fin L → (Fin L → ℝ) → ℝ := fun i g ↦ Real.exp (t * g i)
  have hf_meas : ∀ i : Fin L, AEStronglyMeasurable (f i) (stdGaussianPi L) := fun i ↦
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))).aestronglyMeasurable
  have hf_mem : ∀ i : Fin L, MemLp (f i) 2 (stdGaussianPi L) :=
    fun i ↦ memLp_two_exp_mul_coord_stdGaussianPi i t
  have hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⟂ᵢ[stdGaussianPi L] f j := fun i _ j _ hij ↦
    ((iIndepFun_coord_stdGaussianPi L).indepFun hij).comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hS_mem : MemLp (fun g ↦ ∑ i ∈ s, f i g) 2 (stdGaussianPi L) := by
    simpa [Finset.sum_apply] using memLp_finsetSum s fun i _ ↦ hf_mem i
  have hS_mean : (stdGaussianPi L)[fun g ↦ ∑ i ∈ s, f i g] =
      (s.card : ℝ) * Real.exp (t ^ 2 / 2) := by
    change ∫ g, ∑ i ∈ s, Real.exp (t * g i) ∂(stdGaussianPi L) = _
    rw [integral_finsetSum s fun i _ ↦ integrable_exp_mul_coord_stdGaussianPi L i t]
    simp [integral_exp_mul_coord_stdGaussianPi]
  have hS_var : variance (fun g ↦ ∑ i ∈ s, f i g) (stdGaussianPi L) =
      (s.card : ℝ) * (Real.exp (2 * t ^ 2) - Real.exp (t ^ 2)) := by
    rw [variance_fun_sum' fun i _ ↦ hf_mem i]
    have hcov : ∀ i ∈ s, ∑ j ∈ s, covariance (f i) (f j) (stdGaussianPi L) =
        Real.exp (2 * t ^ 2) - Real.exp (t ^ 2) := fun i hi ↦ by
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hf_meas i).aemeasurable]
        exact variance_exp_mul_coord_stdGaussianPi i t
      · exact fun j hj hij ↦ (hind i hi j hj hij.symm).covariance_eq_zero (hf_mem i) (hf_mem j)
      · exact fun hi' ↦ absurd hi hi'
    rw [Finset.sum_congr rfl hcov, Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hcheb := probReal_abs_sub_mean_ge_le hS_mem (by positivity :
    0 < δ * ((s.card : ℝ) * Real.exp (t ^ 2 / 2)))
  rw [hS_mean, hS_var] at hcheb
  have hsq : Real.exp (t ^ 2 / 2) ^ 2 = Real.exp (t ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (2 * t ^ 2) = Real.exp (t ^ 2) * Real.exp (t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  refine hcheb.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.exp_pos (t ^ 2)).le) hcard.le) (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow, mul_pow, hsq, hexp2]; field_simp [hδ.ne', hcard.ne', (Real.exp_pos (t ^ 2)).ne']

private lemma prob_finset_exp_ratio_gt_le {L : ℕ} (s : Finset (Fin L)) (hs : s.Nonempty)
    (β : ℝ) :
    (stdGaussianPi L).real {g : Fin L → ℝ | 8 * Real.exp (β ^ 2) / (s.card : ℝ) <
        (∑ i ∈ s, Real.exp (2 * β * g i)) / (∑ i ∈ s, Real.exp (β * g i)) ^ 2} ≤
      (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / (s.card : ℝ) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let R : ℝ := (s.card : ℝ)
  have hR : 0 < R := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  let μ₁ : ℝ := Real.exp (β ^ 2 / 2)
  let μ₂ : ℝ := Real.exp (2 * β ^ 2)
  let S₁ : (Fin L → ℝ) → ℝ := fun g ↦ ∑ i ∈ s, Real.exp (β * g i)
  let S₂ : (Fin L → ℝ) → ℝ := fun g ↦ ∑ i ∈ s, Real.exp (2 * β * g i)
  let E₁ : Set (Fin L → ℝ) := {g | (1 / 2 : ℝ) * (R * μ₁) ≤ |S₁ g - R * μ₁|}
  let E₂ : Set (Fin L → ℝ) := {g | R * μ₂ ≤ |S₂ g - R * μ₂|}
  have hE₁ : (stdGaussianPi L).real E₁ ≤ 4 * Real.exp (β ^ 2) / R := by
    have h1 := prob_finset_exp_sum_tail_le s hs β (by norm_num : (0 : ℝ) < 1 / 2)
    refine h1.trans_eq ?_; norm_num; ring
  have hE₂ : (stdGaussianPi L).real E₂ ≤ Real.exp (4 * β ^ 2) / R := by
    have h2 := prob_finset_exp_sum_tail_le s hs (2 * β) one_pos
    rwa [show (2 * β) ^ 2 / 2 = 2 * β ^ 2 from by ring,
      show (2 * β) ^ 2 = 4 * β ^ 2 from by ring, one_pow, one_mul, one_mul] at h2
  have hsub : {g : Fin L → ℝ | 8 * Real.exp (β ^ 2) / R < S₂ g / S₁ g ^ 2} ⊆ E₁ ∪ E₂ := by
    intro g hg; by_contra hnot
    simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hS₁ : R * μ₁ / 2 ≤ S₁ g := by have := (abs_lt.mp hnot.1).1; linarith
    have hS₂ : S₂ g ≤ 2 * R * μ₂ := by have := (abs_lt.mp hnot.2).2; linarith
    have hS₁_pos : 0 < S₁ g := lt_of_lt_of_le (by positivity) hS₁
    have hμ₁_sq : μ₁ ^ 2 = Real.exp (β ^ 2) := by
      dsimp [μ₁]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp2 : μ₂ = Real.exp (β ^ 2) * Real.exp (β ^ 2) := by
      dsimp [μ₂]; rw [← Real.exp_add]; congr 1; ring
    have hratio : S₂ g / S₁ g ^ 2 ≤ 8 * Real.exp (β ^ 2) / R := by
      refine (div_le_div₀ (by positivity) hS₂ (sq_pos_of_pos (by positivity : 0 < R * μ₁ / 2))
        (sq_le_sq.mpr (by
          rw [abs_of_pos (by positivity), abs_of_pos hS₁_pos]; exact hS₁))).trans_eq ?_
      rw [div_pow, mul_pow, hμ₁_sq, hexp2]; field_simp [hR.ne', (Real.exp_pos (β ^ 2)).ne']; ring
    simp only [Set.mem_ofPred_eq] at hg; linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le E₁ E₂).trans
    ((add_le_add hE₁ hE₂).trans_eq (add_div _ _ _).symm))

private lemma integrable_infExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) :
    Integrable (infExpSum β v) (stdGaussianPi L) := by
  rw [show infExpSum β v = fun g ↦ ∑ i ∈ informativeSet v, Real.exp (β * g i) from
    funext (infExpSum_def β v)]
  exact integrable_finsetSum _ fun i _ ↦ integrable_exp_mul_coord_stdGaussianPi L i β

private lemma integral_infExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) :
    ∫ g, infExpSum β v g ∂(stdGaussianPi L) =
      ((informativeSet v).card : ℝ) * Real.exp (β ^ 2 / 2) := by
  simp_rw [infExpSum_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_exp_mul_coord_stdGaussianPi L i β]
  simp [integral_exp_mul_coord_stdGaussianPi]

private lemma memLp_two_infExpSum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) :
    MemLp (infExpSum β v) 2 (stdGaussianPi L) := by
  rw [show infExpSum β v = fun g ↦ ∑ i ∈ informativeSet v, Real.exp (β * g i) from
    funext (infExpSum_def β v)]
  simpa [Finset.sum_apply] using memLp_finsetSum (informativeSet v) fun i _ ↦
    memLp_two_exp_mul_coord_stdGaussianPi i β

private lemma integral_infExpSum_sq_le {L : ℕ} (β : ℝ) (v : Fin L → ℝ) :
    ∫ g, (infExpSum β v g) ^ 2 ∂(stdGaussianPi L) ≤
      ((informativeSet v).card : ℝ) ^ 2 * Real.exp (2 * β ^ 2) := by
  have hint_rhs : Integrable (fun g : Fin L → ℝ ↦
      ((informativeSet v).card : ℝ) * ∑ i ∈ informativeSet v, Real.exp (2 * β * g i))
      (stdGaussianPi L) :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_exp_mul_coord_stdGaussianPi L i (2 * β)).const_mul _
  refine (integral_mono (memLp_two_infExpSum β v).integrable_sq hint_rhs fun g ↦ ?_).trans_eq ?_
  · rw [infExpSum_def]
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      show ∀ i : Fin L, Real.exp (β * g i) ^ 2 = Real.exp (2 * β * g i) from fun i ↦ by
        rw [sq, ← Real.exp_add]; congr 1; ring] using
      Finset.sum_mul_sq_le_sq_mul_sq (informativeSet v) (fun _ ↦ (1 : ℝ))
        (fun i ↦ Real.exp (β * g i))
  · rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_exp_mul_coord_stdGaussianPi L i (2 * β)]
    simp only [Finset.sum_congr rfl fun i _ ↦ integral_exp_mul_coord_stdGaussianPi i (2 * β),
      Finset.sum_const, nsmul_eq_mul, show (2 * β) ^ 2 / 2 = 2 * β ^ 2 from by ring]
    ring

private lemma inv_noiseExpSum_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) (g : Fin L → ℝ) :
    (noiseExpSum β v g)⁻¹ ≤
      (∑ j ∈ noiseSet v, Real.exp (-β * g j)) / ((noiseSet v).card : ℝ) ^ 2 := by
  have hB : 0 < noiseExpSum β v g := noiseExpSum_pos β hN g
  have hN_pos : (0 : ℝ) < (noiseSet v).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (noiseSet v)
    (fun j ↦ Real.exp (β * g j / 2)) (fun j ↦ Real.exp (-β * g j / 2))
  have hlhs : (∑ j ∈ noiseSet v, Real.exp (β * g j / 2) * Real.exp (-β * g j / 2)) =
      ((noiseSet v).card : ℝ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [← Real.exp_add, show β * g j / 2 + -β * g j / 2 = 0 from by ring, Real.exp_zero],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs1 : (∑ j ∈ noiseSet v, Real.exp (β * g j / 2) ^ 2) = noiseExpSum β v g := by
    rw [noiseExpSum_def]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sq, ← Real.exp_add]; congr 1; ring
  have hrhs2 : (∑ j ∈ noiseSet v, Real.exp (-β * g j / 2) ^ 2) =
      ∑ j ∈ noiseSet v, Real.exp (-β * g j) := Finset.sum_congr rfl fun j _ ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  rw [← one_div, div_le_div_iff₀ hB (sq_pos_of_pos hN_pos)]; linarith

private lemma inv_noiseExpSum_sq_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) (g : Fin L → ℝ) :
    ((noiseExpSum β v g)⁻¹) ^ 2 ≤
      (∑ j ∈ noiseSet v, Real.exp (-2 * β * g j)) / ((noiseSet v).card : ℝ) ^ 3 := by
  have hN_pos : (0 : ℝ) < (noiseSet v).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  have hcs' : (∑ j ∈ noiseSet v, Real.exp (-β * g j)) ^ 2 ≤
      ((noiseSet v).card : ℝ) * ∑ j ∈ noiseSet v, Real.exp (-2 * β * g j) := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      show ∀ j : Fin L, Real.exp (-β * g j) ^ 2 = Real.exp (-2 * β * g j) from fun j ↦ by
        rw [sq, ← Real.exp_add]; congr 1; ring] using
      Finset.sum_mul_sq_le_sq_mul_sq (noiseSet v) (fun _ ↦ (1 : ℝ))
        (fun j ↦ Real.exp (-β * g j))
  have h1 : ((noiseExpSum β v g)⁻¹) ^ 2 ≤
      ((∑ j ∈ noiseSet v, Real.exp (-β * g j)) / ((noiseSet v).card : ℝ) ^ 2) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (inv_nonneg.mpr (noiseExpSum_pos β hN g).le),
        abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (sq_nonneg _))]
      exact inv_noiseExpSum_le β hN g)
  have h2 : ((∑ j ∈ noiseSet v, Real.exp (-β * g j)) / ((noiseSet v).card : ℝ) ^ 2) ^ 2 =
      (∑ j ∈ noiseSet v, Real.exp (-β * g j)) ^ 2 / ((noiseSet v).card : ℝ) ^ 4 := by
    rw [div_pow, ← pow_mul]
  exact h1.trans (h2.trans_le ((div_le_div_of_nonneg_right hcs' (by positivity)).trans_eq
    (by field_simp [hN_pos.ne'])))

private lemma integrable_inv_noiseExpSum {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) :
    Integrable (fun g ↦ (noiseExpSum β v g)⁻¹) (stdGaussianPi L) := by
  have hcont : Continuous (fun g ↦ (noiseExpSum β v g)⁻¹) :=
    (continuous_noiseExpSum β v).inv₀ fun g ↦ (noiseExpSum_pos β hN g).ne'
  have hdom := (integrable_finsetSum (noiseSet v) fun j _ ↦
    integrable_exp_mul_coord_stdGaussianPi L j (-β)).div_const (((noiseSet v).card : ℝ) ^ 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (noiseExpSum_pos β hN g).le)]
  exact inv_noiseExpSum_le β hN g

private lemma integral_inv_noiseExpSum_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) :
    ∫ g, (noiseExpSum β v g)⁻¹ ∂(stdGaussianPi L) ≤
      Real.exp (β ^ 2 / 2) / ((noiseSet v).card : ℝ) := by
  have hN_pos : (0 : ℝ) < (noiseSet v).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  have hdom := (integrable_finsetSum (noiseSet v) fun j _ ↦
    integrable_exp_mul_coord_stdGaussianPi L j (-β)).div_const (((noiseSet v).card : ℝ) ^ 2)
  refine (integral_mono (integrable_inv_noiseExpSum β hN) hdom
    (inv_noiseExpSum_le β hN)).trans_eq ?_
  rw [integral_div, integral_finsetSum _ fun j _ ↦ integrable_exp_mul_coord_stdGaussianPi L j (-β),
    Finset.sum_congr rfl fun j _ ↦ integral_exp_mul_coord_stdGaussianPi j (-β),
    Finset.sum_const, nsmul_eq_mul, neg_sq]
  field_simp [hN_pos.ne']

private lemma memLp_two_inv_noiseExpSum {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) :
    MemLp (fun g ↦ (noiseExpSum β v g)⁻¹) 2 (stdGaussianPi L) := by
  have hcont : Continuous (fun g ↦ (noiseExpSum β v g)⁻¹) :=
    (continuous_noiseExpSum β v).inv₀ fun g ↦ (noiseExpSum_pos β hN g).ne'
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hdom := (integrable_finsetSum (noiseSet v) fun j _ ↦
    integrable_exp_mul_coord_stdGaussianPi L j (-2 * β)).div_const (((noiseSet v).card : ℝ) ^ 3)
  refine hdom.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]; exact inv_noiseExpSum_sq_le β hN g

private lemma integral_inv_noiseExpSum_sq_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) :
    ∫ g, ((noiseExpSum β v g)⁻¹) ^ 2 ∂(stdGaussianPi L) ≤
      Real.exp (2 * β ^ 2) / ((noiseSet v).card : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (noiseSet v).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  have hdom := (integrable_finsetSum (noiseSet v) fun j _ ↦
    integrable_exp_mul_coord_stdGaussianPi L j (-2 * β)).div_const (((noiseSet v).card : ℝ) ^ 3)
  refine (integral_mono (memLp_two_inv_noiseExpSum β hN).integrable_sq hdom
    (inv_noiseExpSum_sq_le β hN)).trans_eq ?_
  rw [integral_div, integral_finsetSum _ fun j _ ↦
    integrable_exp_mul_coord_stdGaussianPi L j (-2 * β),
    Finset.sum_congr rfl fun j _ ↦ integral_exp_mul_coord_stdGaussianPi j (-2 * β),
    Finset.sum_const, nsmul_eq_mul, show (-2 * β) ^ 2 / 2 = 2 * β ^ 2 from by ring]
  field_simp [hN_pos.ne']

private lemma integrable_mul_of_partition {L : ℕ} {v : Fin L → ℝ}
    {φ₁ φ₂ : (Fin L → ℝ) → ℝ}
    (hφ₁ : ∀ g g', (∀ i ∈ informativeSet v, g i = g' i) → φ₁ g = φ₁ g')
    (hφ₂ : ∀ g g', (∀ j ∈ noiseSet v, g j = g' j) → φ₂ g = φ₂ g')
    (hi₁ : Integrable φ₁ (stdGaussianPi L)) (hi₂ : Integrable φ₂ (stdGaussianPi L)) :
    Integrable (fun g ↦ φ₁ g * φ₂ g) (stdGaussianPi L) := by
  let p : Fin L → Prop := fun i ↦ i ∈ informativeSet v
  let instF₁ : Fintype {i : Fin L // p i} := Subtype.fintype p
  let instF₂ : Fintype {j : Fin L // ¬ p j} := Subtype.fintype (fun j ↦ ¬ p j)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L ↦ ℝ) p
  let μ₁ : Measure ({i : Fin L // p i} → ℝ) := @Measure.pi _ _ instF₁ _ fun _ ↦ gaussianReal 0 1
  let μ₂ : Measure ({j : Fin L // ¬ p j} → ℝ) := @Measure.pi _ _ instF₂ _ fun _ ↦ gaussianReal 0 1
  have mp : MeasurePreserving e (stdGaussianPi L) (μ₁.prod μ₂) := by
    rw [stdGaussianPi_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L ↦ gaussianReal 0 1) p
  let ψ₁ : ({i : Fin L // p i} → ℝ) → ℝ :=
    fun x ↦ φ₁ (fun k ↦ if hk : p k then x ⟨k, hk⟩ else 0)
  let ψ₂ : ({j : Fin L // ¬ p j} → ℝ) → ℝ :=
    fun y ↦ φ₂ (fun k ↦ if hk : p k then 0 else y ⟨k, hk⟩)
  have hψ₁ : ∀ g, ψ₁ (e g).1 = φ₁ g := fun g ↦ hφ₁ _ g fun i hi ↦ by
    change (if hk : p i then g i else 0) = g i
    simp [show p i from hi]
  have hψ₂ : ∀ g, ψ₂ (e g).2 = φ₂ g := fun g ↦ hφ₂ _ g fun j hj ↦ by
    have hnot : ¬ p j := Finset.disjoint_right.mp (disjoint_informativeSet_noiseSet v) hj
    change (if hk : p j then 0 else g j) = g j
    simp [hnot]
  have h1 : Integrable (fun q : _ × _ ↦ ψ₁ q.1) (μ₁.prod μ₂) :=
    (mp.integrable_comp_emb e.measurableEmbedding).mp
      ((funext fun g ↦ hψ₁ g : (fun q : _ × _ ↦ ψ₁ q.1) ∘ e = φ₁) ▸ hi₁)
  have h2 : Integrable (fun q : _ × _ ↦ ψ₂ q.2) (μ₁.prod μ₂) :=
    (mp.integrable_comp_emb e.measurableEmbedding).mp
      ((funext fun g ↦ hψ₂ g : (fun q : _ × _ ↦ ψ₂ q.2) ∘ e = φ₂) ▸ hi₂)
  obtain ⟨_, hψ₁_int⟩ := h1.prod_left_ae.exists
  obtain ⟨_, hψ₂_int⟩ := h2.prod_right_ae.exists
  have heq : (fun q : _ × _ ↦ ψ₁ q.1 * ψ₂ q.2) ∘ e = fun g ↦ φ₁ g * φ₂ g := by
    ext g; simp only [Function.comp_apply, hψ₁, hψ₂]
  rw [← heq]
  exact (mp.integrable_comp_emb e.measurableEmbedding).mpr (hψ₁_int.mul_prod hψ₂_int)

private lemma integral_mul_of_partition {L : ℕ} {v : Fin L → ℝ}
    {φ₁ φ₂ : (Fin L → ℝ) → ℝ}
    (hφ₁ : ∀ g g', (∀ i ∈ informativeSet v, g i = g' i) → φ₁ g = φ₁ g')
    (hφ₂ : ∀ g g', (∀ j ∈ noiseSet v, g j = g' j) → φ₂ g = φ₂ g') :
    ∫ g, φ₁ g * φ₂ g ∂(stdGaussianPi L) =
      (∫ g, φ₁ g ∂(stdGaussianPi L)) * ∫ g, φ₂ g ∂(stdGaussianPi L) := by
  let p : Fin L → Prop := fun i ↦ i ∈ informativeSet v
  let instF₁ : Fintype {i : Fin L // p i} := Subtype.fintype p
  let instF₂ : Fintype {j : Fin L // ¬ p j} := Subtype.fintype (fun j ↦ ¬ p j)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L ↦ ℝ) p
  let μ₁ : Measure ({i : Fin L // p i} → ℝ) := @Measure.pi _ _ instF₁ _ fun _ ↦ gaussianReal 0 1
  let μ₂ : Measure ({j : Fin L // ¬ p j} → ℝ) := @Measure.pi _ _ instF₂ _ fun _ ↦ gaussianReal 0 1
  have mp : MeasurePreserving e (stdGaussianPi L) (μ₁.prod μ₂) := by
    rw [stdGaussianPi_def]
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L ↦ gaussianReal 0 1) p
  let ψ₁ : ({i : Fin L // p i} → ℝ) → ℝ :=
    fun x ↦ φ₁ (fun k ↦ if hk : p k then x ⟨k, hk⟩ else 0)
  let ψ₂ : ({j : Fin L // ¬ p j} → ℝ) → ℝ :=
    fun y ↦ φ₂ (fun k ↦ if hk : p k then 0 else y ⟨k, hk⟩)
  have hψ₁ : ∀ g, ψ₁ (e g).1 = φ₁ g := fun g ↦ hφ₁ _ g fun i hi ↦ by
    change (if hk : p i then g i else 0) = g i
    simp [show p i from hi]
  have hψ₂ : ∀ g, ψ₂ (e g).2 = φ₂ g := fun g ↦ hφ₂ _ g fun j hj ↦ by
    have hnot : ¬ p j := Finset.disjoint_right.mp (disjoint_informativeSet_noiseSet v) hj
    change (if hk : p j then 0 else g j) = g j
    simp [hnot]
  let c1 : ({j : Fin L // ¬ p j} → ℝ) → ℝ := fun _ ↦ 1
  let c0 : ({i : Fin L // p i} → ℝ) → ℝ := fun _ ↦ 1
  have hlhs : ∫ g, φ₁ g * φ₂ g ∂(stdGaussianPi L) = (∫ x, ψ₁ x ∂μ₁) * ∫ y, ψ₂ y ∂μ₂ := by
    rw [show (fun g ↦ φ₁ g * φ₂ g) = fun g ↦ ψ₁ (e g).1 * ψ₂ (e g).2 from
        funext fun g ↦ by rw [hψ₁, hψ₂], mp.integral_comp' (g := fun q : _ × _ ↦ ψ₁ q.1 * ψ₂ q.2),
      integral_prod_mul]
  have h1 : ∫ g, φ₁ g ∂(stdGaussianPi L) = ∫ x, ψ₁ x ∂μ₁ := by
    rw [show φ₁ = fun g ↦ ψ₁ (e g).1 * c1 (e g).2 from funext fun g ↦ by simp [c1, hψ₁],
      mp.integral_comp' (g := fun q : _ × _ ↦ ψ₁ q.1 * c1 q.2), integral_prod_mul]
    simp [c1]
  have h2 : ∫ g, φ₂ g ∂(stdGaussianPi L) = ∫ y, ψ₂ y ∂μ₂ := by
    rw [show φ₂ = fun g ↦ c0 (e g).1 * ψ₂ (e g).2 from funext fun g ↦ by simp [c0, hψ₂],
      mp.integral_comp' (g := fun q : _ × _ ↦ c0 q.1 * ψ₂ q.2), integral_prod_mul]
    simp [c0]
  rw [hlhs, h1, h2]

private lemma integral_indicator_mul_le_sqrt {L : ℕ} {E : Set (Fin L → ℝ)}
    (hE : MeasurableSet E) {f : (Fin L → ℝ) → ℝ} (hf_nn : ∀ g, 0 ≤ f g)
    (hf_mem : MemLp f 2 (stdGaussianPi L)) :
    ∫ g in E, f g ∂(stdGaussianPi L) ≤
      Real.sqrt ((stdGaussianPi L).real E) * Real.sqrt (∫ g, f g ^ 2 ∂(stdGaussianPi L)) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let χ : (Fin L → ℝ) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hχ_mem : MemLp χ (ENNReal.ofReal 2) (stdGaussianPi L) := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    exact MemLp.of_bound (Measurable.indicator measurable_const hE).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) g)]
        by_cases hg : g ∈ E <;> simp [hg])
  have hf_mem' : MemLp f (ENNReal.ofReal 2) (stdGaussianPi L) := by
    rwa [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
  have hχ_sq : ∫ g, χ g ^ (2 : ℝ) ∂(stdGaussianPi L) = (stdGaussianPi L).real E := by
    have heq : (fun g ↦ χ g ^ (2 : ℝ)) = χ := by ext g; by_cases hg : g ∈ E <;> simp [χ, hg]
    rw [heq]; simp [χ, integral_indicator hE]
  have hf_sq : ∫ g, f g ^ (2 : ℝ) ∂(stdGaussianPi L) = ∫ g, f g ^ 2 ∂(stdGaussianPi L) := by
    congr 1; ext g; exact Real.rpow_two (f g)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := stdGaussianPi L)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Filter.Eventually.of_forall fun g ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) g)
    (Filter.Eventually.of_forall hf_nn) hχ_mem hf_mem'
  rw [← integral_indicator hE]
  calc ∫ g, E.indicator f g ∂(stdGaussianPi L)
      = ∫ g, χ g * f g ∂(stdGaussianPi L) := by
        congr 1; ext g; by_cases hg : g ∈ E <;> simp [χ, hg]
    _ ≤ (∫ g, χ g ^ (2 : ℝ) ∂(stdGaussianPi L)) ^ (1 / (2 : ℝ)) *
          (∫ g, f g ^ (2 : ℝ) ∂(stdGaussianPi L)) ^ (1 / (2 : ℝ)) := hcs
    _ = Real.sqrt ((stdGaussianPi L).real E) * Real.sqrt (∫ g, f g ^ 2 ∂(stdGaussianPi L)) := by
        rw [hχ_sq, hf_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end PartitionMoments

/-! ### 2. Expected Informative Mass and Cross-Term Remainder Bounds -/

section MassAndRemainder

/-- Upper bound `𝔼[α(ρ, g)] ≤ exp(β θ + β²) min 1 (R / N)` valid uniformly for `ρ ∈ [-1, 1]`. -/
theorem integral_informativeMass1D_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (hR : (informativeSet v).Nonempty)
    (hN : (noiseSet v).Nonempty) {θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) ≤
      Real.exp (β * θ + β ^ 2) *
        min 1 (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hL_ne := neZero_of_partition_nonempty hv hR
  have hα_int : Integrable (informativeMass1D L β v θ ρ) (stdGaussianPi L) :=
    integrable_bounded_stdGaussianPi (continuous_informativeMass1D β v θ ρ)
      (abs_informativeMass1D_le β (abs_le_one_of_partition hv) θ ρ)
  have h1 : ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) ≤ 1 :=
    (integral_mono hα_int (integrable_const (1 : ℝ))
      (informativeMass1D_le_one β (le_one_of_partition hv) θ ρ)).trans_eq (by simp)
  let φ₁ : (Fin L → ℝ) → ℝ := fun g ↦ Real.exp (β * θ) * infExpSum β v g
  let φ₂ : (Fin L → ℝ) → ℝ := fun g ↦ (noiseExpSum β v g)⁻¹
  have hφ₁_dep : ∀ g g', (∀ i ∈ informativeSet v, g i = g' i) → φ₁ g = φ₁ g' :=
    fun g g' h ↦ congrArg (Real.exp (β * θ) * ·)
      (Finset.sum_congr rfl fun i hi ↦ by rw [h i hi])
  have hφ₂_dep : ∀ g g', (∀ j ∈ noiseSet v, g j = g' j) → φ₂ g = φ₂ g' :=
    fun g g' h ↦ congrArg Inv.inv (Finset.sum_congr rfl fun j hj ↦ by rw [h j hj])
  have hprod_int : Integrable (fun g ↦ φ₁ g * φ₂ g) (stdGaussianPi L) :=
    integrable_mul_of_partition hφ₁_dep hφ₂_dep
      ((integrable_infExpSum β v).const_mul _) (integrable_inv_noiseExpSum β hN)
  have h2 : ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) ≤
      Real.exp (β * θ + β ^ 2) * (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) := by
    calc ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L)
        ≤ ∫ g, φ₁ g * φ₂ g ∂(stdGaussianPi L) :=
          integral_mono hα_int hprod_int fun g ↦
            informativeMass1D_le_exp_ratio β hv hN hβ hθ hρ g
      _ = (∫ g, φ₁ g ∂(stdGaussianPi L)) * ∫ g, φ₂ g ∂(stdGaussianPi L) :=
          integral_mul_of_partition hφ₁_dep hφ₂_dep
      _ = (Real.exp (β * θ) * ((informativeSet v).card : ℝ) * Real.exp (β ^ 2 / 2)) *
            ∫ g, φ₂ g ∂(stdGaussianPi L) := by
          rw [integral_const_mul, integral_infExpSum]; ring_nf
      _ ≤ (Real.exp (β * θ) * ((informativeSet v).card : ℝ) * Real.exp (β ^ 2 / 2)) *
            (Real.exp (β ^ 2 / 2) / ((noiseSet v).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_inv_noiseExpSum_le β hN) (by positivity)
      _ = Real.exp (β * θ + β ^ 2) *
            (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) := by
          rw [Real.exp_add, show Real.exp (β ^ 2) = Real.exp (β ^ 2 / 2) * Real.exp (β ^ 2 / 2)
            from by rw [← Real.exp_add]; congr 1; ring]
          ring
  have hN_pos : (0 : ℝ) < (noiseSet v).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  by_cases hRN : ((informativeSet v).card : ℝ) ≤ ((noiseSet v).card : ℝ)
  · rwa [min_eq_right ((div_le_one hN_pos).mpr hRN)]
  · rw [min_eq_left ((one_le_div hN_pos).mpr (not_le.mp hRN).le), mul_one]
    exact h1.trans (Real.one_le_exp (by positivity))

/-- Lower bound `𝔼[α(ρ, g)] ≥ (exp(-β θ) / 8) min 1 (R / N)` uniform over `ρ ∈ [-1, 1]`
whenever `R ≥ 16 exp(β²)` and `N ≥ 16 exp(β²)`. -/
theorem integral_informativeMass1D_ge {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v)
    (hR_ge : 16 * Real.exp (β ^ 2) ≤ ((informativeSet v).card : ℝ))
    (hN_ge : 16 * Real.exp (β ^ 2) ≤ ((noiseSet v).card : ℝ))
    {θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-(β * θ)) / 8 *
        min 1 (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) ≤
      ∫ g, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hR_pos : (0 : ℝ) < (informativeSet v).card := lt_of_lt_of_le (by positivity) hR_ge
  have hN_pos : (0 : ℝ) < (noiseSet v).card := lt_of_lt_of_le (by positivity) hN_ge
  have hR : (informativeSet v).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hR_pos)
  have hN : (noiseSet v).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hN_pos)
  have hL_ne := neZero_of_partition_nonempty hv hR
  let R : ℝ := ((informativeSet v).card : ℝ)
  let N : ℝ := ((noiseSet v).card : ℝ)
  let μ₁ : ℝ := Real.exp (β ^ 2 / 2)
  let E₁ : Set (Fin L → ℝ) := {g | (1 / 2 : ℝ) * (R * μ₁) ≤ |infExpSum β v g - R * μ₁|}
  let E₂ : Set (Fin L → ℝ) := {g | (1 / 2 : ℝ) * (N * μ₁) ≤ |noiseExpSum β v g - N * μ₁|}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_le measurable_const
    ((continuous_infExpSum β v).sub continuous_const).abs.measurable
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const
    ((continuous_noiseExpSum β v).sub continuous_const).abs.measurable
  have hE₁_prob : (stdGaussianPi L).real E₁ ≤ 1 / 4 :=
    (prob_finset_exp_sum_tail_le (informativeSet v) hR β (by norm_num)).trans
      (by rw [show Real.exp (β ^ 2) / ((1 / 2 : ℝ) ^ 2 * R) = 4 * Real.exp (β ^ 2) / R from
        by ring, div_le_div_iff₀ hR_pos (by norm_num)]; linarith)
  have hE₂_prob : (stdGaussianPi L).real E₂ ≤ 1 / 4 :=
    (prob_finset_exp_sum_tail_le (noiseSet v) hN β (by norm_num)).trans
      (by rw [show Real.exp (β ^ 2) / ((1 / 2 : ℝ) ^ 2 * N) = 4 * Real.exp (β ^ 2) / N from
        by ring, div_le_div_iff₀ hN_pos (by norm_num)]; linarith)
  let G : Set (Fin L → ℝ) := (E₁ ∪ E₂)ᶜ
  have hG_meas : MeasurableSet G := (hE₁_meas.union hE₂_meas).compl
  have hG_prob : (1 / 2 : ℝ) ≤ (stdGaussianPi L).real G := by
    have hcompl := measureReal_compl (μ := stdGaussianPi L) (hE₁_meas.union hE₂_meas)
    rw [show (stdGaussianPi L).real Set.univ = 1 from by simp [Measure.real]] at hcompl
    linarith [measureReal_union_le (μ := stdGaussianPi L) E₁ E₂]
  let c₀ : ℝ := Real.exp (-(β * θ)) / 4 * min 1 (R / N)
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hG_lb : ∀ g ∈ G, c₀ ≤ informativeMass1D L β v θ ρ g := fun g hg ↦ by
    simp only [G, E₁, E₂, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_le] at hg
    have hA_lb : R * μ₁ / 2 ≤ infExpSum β v g := by have := (abs_lt.mp hg.1).1; linarith
    have hB_ub : noiseExpSum β v g ≤ 3 * N * μ₁ / 2 := by
      have := (abs_lt.mp hg.2).2; linarith
    have hA_pos : 0 < infExpSum β v g := lt_of_lt_of_le (by positivity) hA_lb
    have hB_pos : 0 < noiseExpSum β v g := noiseExpSum_pos β hN g
    have h1 : Real.exp (-(β * θ)) * (R * μ₁ / 2) /
          (Real.exp (-(β * θ)) * (R * μ₁ / 2) + 3 * N * μ₁ / 2) ≤
        Real.exp (-(β * θ)) * infExpSum β v g /
          (Real.exp (-(β * θ)) * infExpSum β v g + noiseExpSum β v g) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hAB : (R * μ₁ / 2) * noiseExpSum β v g ≤ infExpSum β v g * (3 * N * μ₁ / 2) :=
        mul_le_mul hA_lb hB_ub hB_pos.le hA_pos.le
      nlinarith [Real.exp_pos (-(β * θ))]
    have h2 : Real.exp (-(β * θ)) * (R * μ₁ / 2) /
          (Real.exp (-(β * θ)) * (R * μ₁ / 2) + 3 * N * μ₁ / 2) =
        Real.exp (-(β * θ)) * R / (Real.exp (-(β * θ)) * R + 3 * N) := by
      have hμ_ne : μ₁ ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hμ_ne]
    have hexp_le : Real.exp (-(β * θ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hβ hθ])
    have h3 : c₀ ≤ Real.exp (-(β * θ)) * R / (Real.exp (-(β * θ)) * R + 3 * N) := by
      by_cases hRN : R ≤ N
      · rw [show c₀ = (Real.exp (-(β * θ)) * R) / (4 * N) from by
          dsimp [c₀]; rw [min_eq_right ((div_le_one hN_pos).mpr hRN)]; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      · rw [show c₀ = (Real.exp (-(β * θ)) * R) / (4 * R) from by
          dsimp [c₀]; rw [min_eq_left ((one_le_div hN_pos).mpr (not_le.mp hRN).le), mul_one,
            mul_div_mul_right _ _ hR_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact h3.trans ((h2 ▸ h1).trans (informativeMass1D_ge_of_exp_ratio β hv hR hN hβ hθ hρ g))
  have hα_int : Integrable (informativeMass1D L β v θ ρ) (stdGaussianPi L) :=
    integrable_bounded_stdGaussianPi (continuous_informativeMass1D β v θ ρ)
      (abs_informativeMass1D_le β (abs_le_one_of_partition hv) θ ρ)
  rw [← integral_add_compl hG_meas hα_int]
  have hGc_nn : 0 ≤ ∫ g in Gᶜ, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) :=
    setIntegral_nonneg hG_meas.compl fun g _ ↦
      informativeMass1D_nonneg β (nonneg_of_partition hv) θ ρ g
  have hG_int_lb : Real.exp (-(β * θ)) / 8 * min 1 (R / N) ≤
      ∫ g in G, informativeMass1D L β v θ ρ g ∂(stdGaussianPi L) :=
    calc Real.exp (-(β * θ)) / 8 * min 1 (R / N)
        = (1 / 2 : ℝ) * c₀ := by dsimp [c₀]; ring
      _ ≤ (stdGaussianPi L).real G * c₀ := mul_le_mul_of_nonneg_right hG_prob hc₀_nn
      _ = ∫ _g in G, c₀ ∂(stdGaussianPi L) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrable_const c₀).integrableOn hα_int.integrableOn
            hG_meas hG_lb
  linarith

private lemma integral_subNormSq_finset_le {L : ℕ} (s : Finset (Fin L)) (hs : s.Nonempty)
    (β : ℝ) :
    ∫ g : Fin L → ℝ, (∑ i ∈ s, Real.exp (2 * β * g i)) / (∑ i ∈ s, Real.exp (β * g i)) ^ 2
      ∂(stdGaussianPi L) ≤
      (12 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / (s.card : ℝ) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let ratio : (Fin L → ℝ) → ℝ := fun g ↦
    (∑ i ∈ s, Real.exp (2 * β * g i)) / (∑ i ∈ s, Real.exp (β * g i)) ^ 2
  have hcont : Continuous ratio := Continuous.div
    (continuous_finset_sum_real s fun i _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply i)))
    ((continuous_finset_sum_real s fun i _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))).pow 2)
    fun _ ↦ (sq_pos_of_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs)).ne'
  have h01 : ∀ g, 0 ≤ ratio g ∧ ratio g ≤ 1 := fun g ↦ by
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (sq_nonneg _), ?_⟩
    rw [div_le_one (sq_pos_of_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs))]
    simp_rw [show ∀ i : Fin L, Real.exp (2 * β * g i) = Real.exp (β * g i) ^ 2 from fun i ↦ by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)
  have hint : Integrable ratio (stdGaussianPi L) :=
    integrable_bounded_stdGaussianPi hcont fun g ↦ by
      rw [abs_of_nonneg (h01 g).1]; exact (h01 g).2
  let ε : ℝ := 8 * Real.exp (β ^ 2) / (s.card : ℝ)
  let E : Set (Fin L → ℝ) := {g | ε < ratio g}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hcont.measurable
  have hE_prob : (stdGaussianPi L).real E ≤
      (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / (s.card : ℝ) :=
    prob_finset_exp_ratio_gt_le s hs β
  rw [← integral_add_compl hE_meas hint]
  have h1 : ∫ g in E, ratio g ∂(stdGaussianPi L) ≤ (stdGaussianPi L).real E := by
    calc ∫ g in E, ratio g ∂(stdGaussianPi L)
        ≤ ∫ _g in E, (1 : ℝ) ∂(stdGaussianPi L) :=
          setIntegral_mono_on hint.integrableOn (integrable_const 1).integrableOn hE_meas
            fun g _ ↦ (h01 g).2
      _ = (stdGaussianPi L).real E := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have h2 : ∫ g in Eᶜ, ratio g ∂(stdGaussianPi L) ≤ ε := by
    calc ∫ g in Eᶜ, ratio g ∂(stdGaussianPi L)
        ≤ ∫ _g in Eᶜ, ε ∂(stdGaussianPi L) :=
          setIntegral_mono_on hint.integrableOn (integrable_const ε).integrableOn hE_meas.compl
            fun g hg ↦ by
              simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hg; exact hg
      _ = (stdGaussianPi L).real Eᶜ * ε := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right measureReal_le_one (by dsimp [ε]; positivity)
      _ = ε := one_mul _
  linarith [show ε + (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / (s.card : ℝ) =
    (12 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / (s.card : ℝ) from by dsimp [ε]; ring]

lemma integral_infSubNormSq1D_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hR : (informativeSet v).Nonempty) :
    ∫ g, infSubNormSq1D β v g ∂(stdGaussianPi L) ≤
      (12 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / ((informativeSet v).card : ℝ) := by
  simp_rw [infSubNormSq1D_def]
  exact integral_subNormSq_finset_le (informativeSet v) hR β

lemma integral_noiseSubNormSq1D_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hN : (noiseSet v).Nonempty) :
    ∫ g, noiseSubNormSq1D β v g ∂(stdGaussianPi L) ≤
      (12 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) / ((noiseSet v).card : ℝ) := by
  simp_rw [noiseSubNormSq1D_def]
  exact integral_subNormSq_finset_le (noiseSet v) hN β

private lemma integral_alpha_subRatio_le {L : ℕ} {α S prod : (Fin L → ℝ) → ℝ}
    {β θ K R N C_prob C_tail : ℝ} (hK : 0 < K) (hinv : 1 / K ≤ 1 / Real.sqrt K)
    (hR_nn : 0 ≤ R) (hN_pos : 0 < N) (hCp : 0 ≤ C_prob) (hCt : 0 ≤ C_tail)
    (hα_nn : ∀ g, 0 ≤ α g) (hα_le : ∀ g, α g ≤ 1)
    (hS01 : ∀ g, 0 ≤ S g ∧ S g ≤ 1)
    (hα_int : Integrable α (stdGaussianPi L))
    (hαS_int : Integrable (fun g ↦ α g * S g) (stdGaussianPi L))
    (hprod_int : Integrable prod (stdGaussianPi L))
    (hS_meas : Measurable S)
    (hE_prob : (stdGaussianPi L).real {g | 8 * Real.exp (β ^ 2) / K < S g} ≤ C_prob / K)
    (hE_α : ∫ g, α g ∂(stdGaussianPi L) ≤ Real.exp (β * θ + β ^ 2) * min 1 (R / N))
    (hα_prod : ∀ g, α g ≤ prod g)
    (htail_prod : ∫ g in {g | 8 * Real.exp (β ^ 2) / K < S g}, prod g ∂(stdGaussianPi L) ≤
      C_tail * (1 / Real.sqrt K) * (R / N)) :
    ∫ g, α g * S g ∂(stdGaussianPi L) ≤
      (8 * Real.exp (β * θ + 2 * β ^ 2) + C_prob + C_tail) *
        (1 / Real.sqrt K) * min 1 (R / N) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  let E : Set (Fin L → ℝ) := {g | 8 * Real.exp (β ^ 2) / K < S g}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hS_meas
  have hCompl : ∫ g in Eᶜ, α g * S g ∂(stdGaussianPi L) ≤
      8 * Real.exp (β * θ + 2 * β ^ 2) * (1 / Real.sqrt K) * min 1 (R / N) := by
    let c := 8 * Real.exp (β ^ 2) / K
    have h1 : ∫ g in Eᶜ, α g * S g ∂(stdGaussianPi L) ≤ c * ∫ g, α g ∂(stdGaussianPi L) := by
      refine (setIntegral_mono_on hαS_int.integrableOn (hα_int.const_mul c).integrableOn
        hE_meas.compl fun g hg ↦ ?_).trans ?_
      · simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hg
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hg (hα_nn g)
      · rw [← integral_const_mul, ← integral_add_compl hE_meas (hα_int.const_mul c)]
        exact le_add_of_nonneg_left (setIntegral_nonneg hE_meas fun g _ ↦
          mul_nonneg (by positivity) (hα_nn g))
    have hc_le : c ≤ 8 * Real.exp (β ^ 2) * (1 / Real.sqrt K) := by
      rw [show c = 8 * Real.exp (β ^ 2) * (1 / K) from div_eq_mul_one_div _ _]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    refine h1.trans ((mul_le_mul hc_le hE_α (integral_nonneg hα_nn) (by positivity)).trans_eq ?_)
    rw [show Real.exp (β * θ + 2 * β ^ 2) = Real.exp (β ^ 2) * Real.exp (β * θ + β ^ 2) from
      by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hTail : ∫ g in E, α g * S g ∂(stdGaussianPi L) ≤
      (C_prob + C_tail) * (1 / Real.sqrt K) * min 1 (R / N) := by
    have hA : ∫ g in E, α g * S g ∂(stdGaussianPi L) ≤ C_prob * (1 / Real.sqrt K) := by
      calc ∫ g in E, α g * S g ∂(stdGaussianPi L)
          ≤ ∫ _g in E, (1 : ℝ) ∂(stdGaussianPi L) :=
            setIntegral_mono_on hαS_int.integrableOn (integrable_const 1).integrableOn hE_meas
              fun g _ ↦ (mul_le_mul (hα_le g) (hS01 g).2 (hS01 g).1 zero_le_one).trans_eq
                (one_mul 1)
        _ = (stdGaussianPi L).real E := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ C_prob * (1 / Real.sqrt K) :=
            hE_prob.trans ((div_eq_mul_one_div C_prob K).symm ▸ mul_le_mul_of_nonneg_left hinv hCp)
    have hB : ∫ g in E, α g * S g ∂(stdGaussianPi L) ≤ C_tail * (1 / Real.sqrt K) * (R / N) :=
      (setIntegral_mono_on hαS_int.integrableOn hprod_int.integrableOn hE_meas fun g _ ↦
        (mul_le_mul_of_nonneg_left (hS01 g).2 (hα_nn g)).trans_eq (mul_one _) |>.trans
          (hα_prod g)).trans htail_prod
    by_cases hRN : R ≤ N
    · rw [min_eq_right ((div_le_one hN_pos).mpr hRN)]
      exact hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hCp) (by positivity)) (div_nonneg hR_nn hN_pos.le))
    · rw [min_eq_left ((one_le_div hN_pos).mpr (not_le.mp hRN).le), mul_one]
      exact hA.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCt) (by positivity))
  rw [← integral_add_compl hE_meas hαS_int]
  exact (add_le_add hTail hCompl).trans_eq (by ring)

/-- Cross-term remainder decay relative to `min 1 (R / N)` uniformly over `ρ ∈ [-1, 1]`. -/
theorem integral_informativeMass1D_mul_subNormSq_le {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (hR : (informativeSet v).Nonempty)
    (hN : (noiseSet v).Nonempty) {θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 ≤ θ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ g, informativeMass1D L β v θ ρ g * (infSubNormSq1D β v g + noiseSubNormSq1D β v g)
        ∂(stdGaussianPi L) ≤
      (8 * Real.exp (β * θ + 2 * β ^ 2) + (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) +
        Real.exp (β * θ + 3 * β ^ 2 / 2) *
          Real.sqrt (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2))) *
        (1 / Real.sqrt ((informativeSet v).card : ℝ) +
          1 / Real.sqrt ((noiseSet v).card : ℝ)) *
        min 1 (((informativeSet v).card : ℝ) / ((noiseSet v).card : ℝ)) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hL_ne := neZero_of_partition_nonempty hv hR
  let R : ℝ := ((informativeSet v).card : ℝ)
  let N : ℝ := ((noiseSet v).card : ℝ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  have hinv : ∀ {K : ℝ}, 1 ≤ K → 1 / K ≤ 1 / Real.sqrt K := fun hK ↦
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hinv_R := hinv (Nat.one_le_cast.mpr (Finset.card_pos.mpr hR))
  have hinv_N := hinv (Nat.one_le_cast.mpr (Finset.card_pos.mpr hN))
  let C_prob : ℝ := 4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)
  let C_tail : ℝ := Real.exp (β * θ + 3 * β ^ 2 / 2) * Real.sqrt C_prob
  have hC_prob_nn : 0 ≤ C_prob := by positivity
  let α : (Fin L → ℝ) → ℝ := informativeMass1D L β v θ ρ
  let S_inf : (Fin L → ℝ) → ℝ := infSubNormSq1D β v
  let S_noise : (Fin L → ℝ) → ℝ := noiseSubNormSq1D β v
  have hα_int : Integrable α (stdGaussianPi L) :=
    integrable_bounded_stdGaussianPi (continuous_informativeMass1D β v θ ρ)
      (abs_informativeMass1D_le β (abs_le_one_of_partition hv) θ ρ)
  have mk_int : ∀ {S : (Fin L → ℝ) → ℝ}, Continuous S → (∀ g, 0 ≤ S g ∧ S g ≤ 1) →
      Integrable (fun g ↦ α g * S g) (stdGaussianPi L) := fun hSc hS01 ↦
    integrable_bounded_stdGaussianPi ((continuous_informativeMass1D β v θ ρ).mul hSc) fun g ↦ by
      rw [abs_of_nonneg (mul_nonneg (informativeMass1D_nonneg β (nonneg_of_partition hv) θ ρ g)
        (hS01 g).1)]
      exact (mul_le_mul (informativeMass1D_le_one β (le_one_of_partition hv) θ ρ g) (hS01 g).2
        (hS01 g).1 zero_le_one).trans_eq (one_mul 1)
  have hα_Si_int := mk_int (continuous_infSubNormSq1D β hR)
    fun g ↦ ⟨infSubNormSq1D_nonneg β v g, infSubNormSq1D_le_one β v g⟩
  have hα_Sn_int := mk_int (continuous_noiseSubNormSq1D β hN)
    fun g ↦ ⟨noiseSubNormSq1D_nonneg β v g, noiseSubNormSq1D_le_one β v g⟩
  have hE_α_le := integral_informativeMass1D_le β hv hR hN hβ hθ hρ
  let φ₁ : (Fin L → ℝ) → ℝ := fun g ↦ Real.exp (β * θ) * infExpSum β v g
  let φ₂ : (Fin L → ℝ) → ℝ := fun g ↦ (noiseExpSum β v g)⁻¹
  have hφ₁_dep : ∀ g g', (∀ i ∈ informativeSet v, g i = g' i) → φ₁ g = φ₁ g' :=
    fun g g' h ↦ congrArg (Real.exp (β * θ) * ·) (Finset.sum_congr rfl fun i hi ↦ by rw [h i hi])
  have hφ₂_dep : ∀ g g', (∀ j ∈ noiseSet v, g j = g' j) → φ₂ g = φ₂ g' :=
    fun g g' h ↦ congrArg Inv.inv (Finset.sum_congr rfl fun j hj ↦ by rw [h j hj])
  have hprod_int : Integrable (fun g ↦ φ₁ g * φ₂ g) (stdGaussianPi L) :=
    integrable_mul_of_partition hφ₁_dep hφ₂_dep
      ((integrable_infExpSum β v).const_mul _) (integrable_inv_noiseExpSum β hN)
  have h2exp : Real.exp (2 * β ^ 2) = Real.exp (β ^ 2) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
  let G_inf : Set (Fin L → ℝ) := {g | 8 * Real.exp (β ^ 2) / R < S_inf g}
  have hGi_meas : MeasurableSet G_inf :=
    measurableSet_lt measurable_const (continuous_infSubNormSq1D β hR).measurable
  have hGi_prob : (stdGaussianPi L).real G_inf ≤ C_prob / R := by
    simp only [G_inf, S_inf, infSubNormSq1D_def]
    exact prob_finset_exp_ratio_gt_le (informativeSet v) hR β
  have hGi_prod : ∫ g in G_inf, φ₁ g * φ₂ g ∂(stdGaussianPi L) ≤
      C_tail * (1 / Real.sqrt R) * (R / N) := by
    have hpart : ∫ g in G_inf, φ₁ g * φ₂ g ∂(stdGaussianPi L) =
        (∫ g in G_inf, φ₁ g ∂(stdGaussianPi L)) * ∫ g, φ₂ g ∂(stdGaussianPi L) := by
      rw [← integral_indicator hGi_meas,
        show G_inf.indicator (fun g' ↦ φ₁ g' * φ₂ g') = fun g ↦ G_inf.indicator φ₁ g * φ₂ g
          from by ext g; by_cases hg : g ∈ G_inf <;> simp [hg],
        integral_mul_of_partition (fun g g' h ↦ ?_) hφ₂_dep, integral_indicator hGi_meas]
      have hS_eq : S_inf g = S_inf g' := by
        simp only [S_inf, infSubNormSq1D_def]
        exact congrArg₂ (· / ·) (Finset.sum_congr rfl fun i hi ↦ by rw [h i hi])
          (congrArg (· ^ 2) (Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]))
      have hmem : g ∈ G_inf ↔ g' ∈ G_inf := by simp only [G_inf, Set.mem_ofPred_eq, hS_eq]
      by_cases hg : g ∈ G_inf
      · simp [hg, hmem.mp hg, hφ₁_dep g g' h]
      · simp [hg, mt hmem.mpr hg]
    have hsq_int : ∫ g, φ₁ g ^ 2 ∂(stdGaussianPi L) ≤
        (Real.exp (β * θ) * R * Real.exp (β ^ 2)) ^ 2 := by
      rw [show (fun g ↦ φ₁ g ^ 2) = fun g ↦ Real.exp (β * θ) ^ 2 * (infExpSum β v g) ^ 2 from
        by ext g; dsimp [φ₁]; ring, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_infExpSum_sq_le β v) (sq_nonneg _)).trans_eq
        (by dsimp only [R]; rw [h2exp]; ring)
    have hcs1 : ∫ g in G_inf, φ₁ g ∂(stdGaussianPi L) ≤
        Real.sqrt (C_prob / R) * (Real.exp (β * θ) * R * Real.exp (β ^ 2)) :=
      (integral_indicator_mul_le_sqrt hGi_meas
        (fun g ↦ mul_nonneg (Real.exp_nonneg _) (infExpSum_pos β hR g).le)
        ((memLp_two_infExpSum β v).const_mul (Real.exp (β * θ)))).trans
        (mul_le_mul (Real.sqrt_le_sqrt hGi_prob)
          ((Real.sqrt_le_sqrt hsq_int).trans_eq (Real.sqrt_sq (by positivity)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hpart]
    refine (mul_le_mul hcs1 (integral_inv_noiseExpSum_le β hN)
      (integral_nonneg fun g ↦ inv_nonneg.mpr (noiseExpSum_pos β hN g).le)
      (by positivity)).trans_eq ?_
    dsimp only [C_tail, R, N]
    rw [Real.sqrt_div hC_prob_nn _, show Real.exp (β * θ + 3 * β ^ 2 / 2) =
      Real.exp (β * θ) * Real.exp (β ^ 2) * Real.exp (β ^ 2 / 2) from by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    field_simp [hR_pos.ne', hN_pos.ne']
  have hSi_tot := integral_alpha_subRatio_le hR_pos hinv_R hR_pos.le hN_pos hC_prob_nn
    (by positivity) (informativeMass1D_nonneg β (nonneg_of_partition hv) θ ρ)
    (informativeMass1D_le_one β (le_one_of_partition hv) θ ρ)
    (fun g ↦ ⟨infSubNormSq1D_nonneg β v g, infSubNormSq1D_le_one β v g⟩)
    hα_int hα_Si_int hprod_int (continuous_infSubNormSq1D β hR).measurable hGi_prob hE_α_le
    (informativeMass1D_le_exp_ratio β hv hN hβ hθ hρ) hGi_prod
  let G_noise : Set (Fin L → ℝ) := {g | 8 * Real.exp (β ^ 2) / N < S_noise g}
  have hGn_meas : MeasurableSet G_noise :=
    measurableSet_lt measurable_const (continuous_noiseSubNormSq1D β hN).measurable
  have hGn_prob : (stdGaussianPi L).real G_noise ≤ C_prob / N := by
    simp only [G_noise, S_noise, noiseSubNormSq1D_def]
    exact prob_finset_exp_ratio_gt_le (noiseSet v) hN β
  have hGn_prod : ∫ g in G_noise, φ₁ g * φ₂ g ∂(stdGaussianPi L) ≤
      C_tail * (1 / Real.sqrt N) * (R / N) := by
    have hpart : ∫ g in G_noise, φ₁ g * φ₂ g ∂(stdGaussianPi L) =
        (∫ g, φ₁ g ∂(stdGaussianPi L)) * ∫ g in G_noise, φ₂ g ∂(stdGaussianPi L) := by
      rw [← integral_indicator hGn_meas,
        show G_noise.indicator (fun g' ↦ φ₁ g' * φ₂ g') = fun g ↦ φ₁ g * G_noise.indicator φ₂ g
          from by ext g; by_cases hg : g ∈ G_noise <;> simp [hg],
        integral_mul_of_partition hφ₁_dep (fun g g' h ↦ ?_), integral_indicator hGn_meas]
      have hS_eq : S_noise g = S_noise g' := by
        simp only [S_noise, noiseSubNormSq1D_def]
        exact congrArg₂ (· / ·) (Finset.sum_congr rfl fun j hj ↦ by rw [h j hj])
          (congrArg (· ^ 2) (Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]))
      have hmem : g ∈ G_noise ↔ g' ∈ G_noise := by simp only [G_noise, Set.mem_ofPred_eq, hS_eq]
      by_cases hg : g ∈ G_noise
      · simp [hg, hmem.mp hg, hφ₂_dep g g' h]
      · simp [hg, mt hmem.mpr hg]
    have hsq2 : Real.exp (2 * β ^ 2) / N ^ 2 = (Real.exp (β ^ 2) / N) ^ 2 := by
      rw [div_pow, h2exp]
    have hcs2 : ∫ g in G_noise, φ₂ g ∂(stdGaussianPi L) ≤
        Real.sqrt (C_prob / N) * (Real.exp (β ^ 2) / N) :=
      (integral_indicator_mul_le_sqrt hGn_meas
        (fun g ↦ inv_nonneg.mpr (noiseExpSum_pos β hN g).le)
        (memLp_two_inv_noiseExpSum β hN)).trans
        (mul_le_mul (Real.sqrt_le_sqrt hGn_prob)
          ((Real.sqrt_le_sqrt (integral_inv_noiseExpSum_sq_le β hN)).trans_eq
            (by rw [hsq2, Real.sqrt_sq (by positivity)]))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hφ₁_int : ∫ g, φ₁ g ∂(stdGaussianPi L) =
        Real.exp (β * θ) * R * Real.exp (β ^ 2 / 2) := by
      rw [show (fun g ↦ φ₁ g) = fun g ↦ Real.exp (β * θ) * infExpSum β v g from rfl,
        integral_const_mul, integral_infExpSum]; ring
    rw [hpart, hφ₁_int]
    refine (mul_le_mul_of_nonneg_left hcs2 (by positivity)).trans_eq ?_
    dsimp only [C_tail, R, N]
    rw [Real.sqrt_div hC_prob_nn _, show Real.exp (β * θ + 3 * β ^ 2 / 2) =
      Real.exp (β * θ) * Real.exp (β ^ 2 / 2) * Real.exp (β ^ 2) from by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    field_simp [hN_pos.ne']
  have hSn_tot := integral_alpha_subRatio_le hN_pos hinv_N hR_pos.le hN_pos hC_prob_nn
    (by positivity) (informativeMass1D_nonneg β (nonneg_of_partition hv) θ ρ)
    (informativeMass1D_le_one β (le_one_of_partition hv) θ ρ)
    (fun g ↦ ⟨noiseSubNormSq1D_nonneg β v g, noiseSubNormSq1D_le_one β v g⟩)
    hα_int hα_Sn_int hprod_int (continuous_noiseSubNormSq1D β hN).measurable hGn_prob hE_α_le
    (informativeMass1D_le_exp_ratio β hv hN hβ hθ hρ) hGn_prod
  rw [show (fun g ↦ informativeMass1D L β v θ ρ g *
      (infSubNormSq1D β v g + noiseSubNormSq1D β v g)) =
      fun g ↦ α g * S_inf g + α g * S_noise g from funext fun g ↦ mul_add _ _ _,
    integral_add hα_Si_int hα_Sn_int]
  exact (add_le_add hSi_tot hSn_tot).trans_eq (by dsimp [C_tail, C_prob]; ring)

end MassAndRemainder

/-! ### 3. Deterministic Asymptotic Slope and Repaired Lemma 4 -/

section RepairedLemma4

/-- Deterministic asymptotic limit of the informative attention mass `α(ρ, g)` at signal-to-noise
token ratio `c = R / N`: `c exp(β θ ρ) / (c exp(β θ ρ) + 1)`. -/
noncomputable def asymptoticInformativeMass (β θ c ρ : ℝ) : ℝ :=
  c * Real.exp (β * θ * ρ) / (c * Real.exp (β * θ * ρ) + 1)

lemma asymptoticInformativeMass_def (β θ c ρ : ℝ) :
    asymptoticInformativeMass β θ c ρ =
      c * Real.exp (β * θ * ρ) / (c * Real.exp (β * θ * ρ) + 1) := by rfl

/-- Deterministic asymptotic slope `2 β θ α_* (1 + θ² α_* (1 - α_*) + β θ ρ (1 - α_*))` of
`dΨ_d/dρ` at signal-to-noise token ratio `c = R / N`. -/
noncomputable def asymptoticReducedSlope (β θ c ρ : ℝ) : ℝ :=
  let a := asymptoticInformativeMass β θ c ρ
  2 * β * θ * a * (1 + θ ^ 2 * a * (1 - a) + β * θ * ρ * (1 - a))

lemma asymptoticReducedSlope_def (β θ c ρ : ℝ) :
    asymptoticReducedSlope β θ c ρ =
      let a := asymptoticInformativeMass β θ c ρ
      2 * β * θ * a * (1 + θ ^ 2 * a * (1 - a) + β * θ * ρ * (1 - a)) := by rfl

/-- Positivity of the deterministic asymptotic slope `asymptoticReducedSlope β θ c ρ` across all
`ρ ∈ [-1, 1]` whenever `β, θ, c > 0` and `β θ < 1 + c exp(-β θ)`. -/
lemma asymptoticReducedSlope_pos_of_lt {β θ c : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hc : 0 < c)
    (hbt : β * θ < 1 + c * Real.exp (-(β * θ))) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < asymptoticReducedSlope β θ c ρ := by
  rw [asymptoticReducedSlope_def, asymptoticInformativeMass_def]
  set e := Real.exp (β * θ * ρ)
  have he_pos : 0 < e := Real.exp_pos _
  have hden : 0 < c * e + 1 := by positivity
  set a := c * e / (c * e + 1)
  have ha_pos : 0 < a := div_pos (mul_pos hc he_pos) hden
  have h1a : 1 - a = 1 / (c * e + 1) := by dsimp [a]; field_simp [hden.ne']; ring
  have h1a_pos : 0 < 1 - a := by rw [h1a]; exact one_div_pos.mpr hden
  have hexp_ge : Real.exp (-(β * θ)) ≤ e :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos hβ hθ, hρ.1])
  have hden_ge : 1 + c * Real.exp (-(β * θ)) ≤ c * e + 1 := by
    linarith [mul_le_mul_of_nonneg_left hexp_ge hc.le]
  have hbt_div : β * θ / (c * e + 1) < 1 := by rw [div_lt_one hden]; linarith
  have hlin : 0 < 1 + β * θ * ρ * (1 - a) := by
    have hbt_nn : 0 ≤ β * θ * (1 - a) := by positivity
    have h1 : -(β * θ * (1 - a)) ≤ β * θ * ρ * (1 - a) := by nlinarith [hρ.1]
    have h2 : β * θ * (1 - a) = β * θ / (c * e + 1) := by rw [h1a]; ring
    linarith
  have hfac : 0 < 1 + θ ^ 2 * a * (1 - a) + β * θ * ρ * (1 - a) := by
    nlinarith [sq_nonneg θ, mul_nonneg ha_pos.le h1a_pos.le]
  positivity

private lemma eventually_inv_sqrt_lt {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, 1 / Real.sqrt (f n : ℝ) < ε := by
  filter_upwards [hf.eventually_ge_atTop (Nat.ceil (1 / ε ^ 2) + 1)] with n hn
  have hM : (1 / ε ^ 2 : ℝ) < (f n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_of_succ_le hn)
  have hfn_pos : (0 : ℝ) < (f n : ℝ) := lt_trans (by positivity) hM
  have hrt : 1 / ε < Real.sqrt (f n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_pow, one_pow]; exact hM)
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hfn_pos)]
  calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε.ne']
    _ < ε * Real.sqrt (f n : ℝ) := mul_lt_mul_of_pos_left hrt hε

private lemma informativeMass1D_mem_Icc_of_partition {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (θ ρ : ℝ) (g : Fin L → ℝ) :
    0 ≤ informativeMass1D L β v θ ρ g ∧ informativeMass1D L β v θ ρ g ≤ 1 := by
  refine ⟨informativeMass1D_nonneg β (nonneg_of_partition hv) θ ρ g, ?_⟩
  by_cases hL : L = 0
  · rw [informativeMass1D_def, Finset.sum_eq_zero fun i _ ↦ absurd i.pos (by omega)]
    exact zero_le_one
  · have : NeZero L := ⟨hL⟩
    exact informativeMass1D_le_one β (le_one_of_partition hv) θ ρ g

private lemma mainSlopePointwise_abs_le {β θ ρ a M : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hM : |β * θ * ρ| ≤ M) :
    |a * (1 + θ ^ 2 * a * (1 - a) + β * θ * ρ * (1 - a))| ≤ 1 + θ ^ 2 + M := by
  have h1a0 : 0 ≤ 1 - a := by linarith
  have h1a1 : 1 - a ≤ 1 := by linarith
  have ha_prod : a * (1 - a) ≤ 1 := by nlinarith
  rw [abs_mul, abs_of_nonneg ha0]
  refine (mul_le_of_le_one_left (abs_nonneg _) ha1).trans ?_
  have hc1 : |1 + θ ^ 2 * a * (1 - a)| = 1 + θ ^ 2 * a * (1 - a) := abs_of_nonneg (by positivity)
  have hc2 : θ ^ 2 * a * (1 - a) ≤ θ ^ 2 :=
    calc θ ^ 2 * a * (1 - a) = θ ^ 2 * (a * (1 - a)) := mul_assoc _ _ _
      _ ≤ θ ^ 2 := mul_le_of_le_one_right (sq_nonneg θ) ha_prod
  have hc3 : |β * θ * ρ * (1 - a)| ≤ M := by
    rw [abs_mul, abs_of_nonneg h1a0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1a1).trans hM
  linarith [abs_add_le (1 + θ ^ 2 * a * (1 - a)) (β * θ * ρ * (1 - a))]

private lemma integrable_mainSlopeIntegrand {L : ℕ} [NeZero L] (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (θ ρ : ℝ) :
    Integrable (fun g ↦ informativeMass1D L β v θ ρ g *
      (1 + θ ^ 2 * informativeMass1D L β v θ ρ g * (1 - informativeMass1D L β v θ ρ g) +
        β * θ * ρ * (1 - informativeMass1D L β v θ ρ g))) (stdGaussianPi L) := by
  have ha := continuous_informativeMass1D β v θ ρ
  have h1a : Continuous (fun g ↦ 1 - informativeMass1D L β v θ ρ g) := continuous_const.sub ha
  have hcont : Continuous (fun g ↦ informativeMass1D L β v θ ρ g *
      (1 + θ ^ 2 * informativeMass1D L β v θ ρ g * (1 - informativeMass1D L β v θ ρ g) +
        β * θ * ρ * (1 - informativeMass1D L β v θ ρ g))) :=
    ha.mul (Continuous.add
      (Continuous.add continuous_const ((Continuous.mul continuous_const ha).mul h1a))
      (Continuous.mul continuous_const h1a))
  refine integrable_bounded_stdGaussianPi hcont (C := 1 + θ ^ 2 + |β * θ * ρ|) fun g ↦ ?_
  have ha01 := informativeMass1D_mem_Icc_of_partition β hv θ ρ g
  exact mainSlopePointwise_abs_le ha01.1 ha01.2 le_rfl

private lemma eventually_deriv_reducedObjective1D_pos_of_main_lb (d : ℕ) {β θ : ℝ} (A_lo : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hA : 0 < A_lo) {I : Set ℝ} (hI : I ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    (hmain_ev : ∀ᶠ n in atTop, ∀ ρ ∈ I,
      A_lo * min 1 (((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)) ≤
        2 * β * θ * ∫ g, informativeMass1D (L n) β (v n) θ ρ g *
          (1 + θ ^ 2 * informativeMass1D (L n) β (v n) θ ρ g *
            (1 - informativeMass1D (L n) β (v n) θ ρ g) +
          β * θ * ρ * (1 - informativeMass1D (L n) β (v n) θ ρ g)) ∂(stdGaussianPi (L n))) :
    ∀ᶠ n in atTop, ∀ ρ ∈ I, 0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  let K : ℝ := 6 * |β| * |θ| + 32 * β ^ 2 * θ ^ 2 + 4 * ((d : ℝ) + β ^ 2) * |β| * |θ| +
    84 * |β| ^ 3 * |θ|
  let C_rem : ℝ := 8 * Real.exp (β * θ + 2 * β ^ 2) +
    (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2)) +
    Real.exp (β * θ + 3 * β ^ 2 / 2) * Real.sqrt (4 * Real.exp (β ^ 2) + Real.exp (4 * β ^ 2))
  have hKC_pos : 0 < K * C_rem + 1 := by positivity
  let ε : ℝ := A_lo / (2 * (K * C_rem + 1))
  filter_upwards [hR.eventually_ge_atTop 1, hN.eventually_ge_atTop 1,
    eventually_inv_sqrt_lt hR (half_pos (by positivity : 0 < ε)),
    eventually_inv_sqrt_lt hN (half_pos (by positivity : 0 < ε)), hmain_ev]
    with n hR1 hN1 hRs hNs hmain_n ρ hρI
  have hR_pos : (0 : ℝ) < (informativeSet (v n)).card := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (noiseSet (v n)).card := Nat.cast_pos.mpr (by omega)
  have hRn : (informativeSet (v n)).Nonempty := Finset.card_pos.mp (by omega)
  have hNn : (noiseSet (v n)).Nonempty := Finset.card_pos.mp (by omega)
  have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 := hI hρI
  have hbound := deriv_reducedObjective1D_partition_bound (d := d) β (hv n) hRn hNn θ hρ
  have hrem := integral_informativeMass1D_mul_subNormSq_le β (hv n) hRn hNn hβ.le hθ.le hρ
  have hmain_lb := hmain_n ρ hρI
  have hmin_pos : 0 < min 1 (((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)) :=
    lt_min zero_lt_one (div_pos hR_pos hN_pos)
  have hKC_le : K * C_rem * (1 / Real.sqrt ((informativeSet (v n)).card : ℝ) +
        1 / Real.sqrt ((noiseSet (v n)).card : ℝ)) < A_lo :=
    calc K * C_rem * (1 / Real.sqrt ((informativeSet (v n)).card : ℝ) +
            1 / Real.sqrt ((noiseSet (v n)).card : ℝ))
        ≤ (K * C_rem + 1) * (1 / Real.sqrt ((informativeSet (v n)).card : ℝ) +
            1 / Real.sqrt ((noiseSet (v n)).card : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (K * C_rem + 1) * ε := mul_lt_mul_of_pos_left (by linarith) hKC_pos
      _ = A_lo / 2 := by dsimp [ε]; field_simp [hKC_pos.ne']
      _ < A_lo := half_lt_self hA
  have hrem_lt : K * ∫ g, informativeMass1D (L n) β (v n) θ ρ g *
        (infSubNormSq1D β (v n) g + noiseSubNormSq1D β (v n) g) ∂(stdGaussianPi (L n)) <
      A_lo * min 1 (((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)) :=
    (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_right hKC_le hmin_pos).trans_eq' (by ring))
  linarith [(abs_le.mp hbound).1]

private lemma eventually_deriv_reducedObjective1D_pos_of_lower (d : ℕ) {β θ δ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hδ : 0 < δ) {I : Set ℝ} (hI : I ⊆ Set.Icc (-1 : ℝ) 1)
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    (hmain : ∀ n {ρ}, ρ ∈ I → ∀ g : Fin (L n) → ℝ,
      δ ≤ 1 + θ ^ 2 * informativeMass1D (L n) β (v n) θ ρ g *
          (1 - informativeMass1D (L n) β (v n) θ ρ g) +
        β * θ * ρ * (1 - informativeMass1D (L n) β (v n) θ ρ g)) :
    ∀ᶠ n in atTop, ∀ ρ ∈ I, 0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  let A_lo : ℝ := 2 * β * θ * δ * (Real.exp (-(β * θ)) / 8)
  refine eventually_deriv_reducedObjective1D_pos_of_main_lb d A_lo hβ hθ (by positivity) hI hv
    hR hN ?_
  let M : ℕ := Nat.ceil (16 * Real.exp (β ^ 2)) + 1
  filter_upwards [hR.eventually_ge_atTop M, hN.eventually_ge_atTop M] with n hRM hNM ρ hρI
  have : IsProbabilityMeasure (stdGaussianPi (L n)) := isProbabilityMeasure_stdGaussianPi (L n)
  have hR_ge : 16 * Real.exp (β ^ 2) ≤ ((informativeSet (v n)).card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hRM))
  have hN_ge : 16 * Real.exp (β ^ 2) ≤ ((noiseSet (v n)).card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hNM))
  have hLn := neZero_of_partition_nonempty (hv n)
    (Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hR_ge)))
  have hα_ge := integral_informativeMass1D_ge β (hv n) hR_ge hN_ge hβ.le hθ.le (hI hρI)
  have hα_int : Integrable (informativeMass1D (L n) β (v n) θ ρ) (stdGaussianPi (L n)) :=
    integrable_bounded_stdGaussianPi (continuous_informativeMass1D β (v n) θ ρ)
      (abs_informativeMass1D_le β (abs_le_one_of_partition (hv n)) θ ρ)
  have hint_ge : δ * ∫ g, informativeMass1D (L n) β (v n) θ ρ g ∂(stdGaussianPi (L n)) ≤
      ∫ g, informativeMass1D (L n) β (v n) θ ρ g *
        (1 + θ ^ 2 * informativeMass1D (L n) β (v n) θ ρ g *
          (1 - informativeMass1D (L n) β (v n) θ ρ g) +
        β * θ * ρ * (1 - informativeMass1D (L n) β (v n) θ ρ g)) ∂(stdGaussianPi (L n)) := by
    rw [← integral_const_mul]
    refine integral_mono (hα_int.const_mul δ) (integrable_mainSlopeIntegrand β (hv n) θ ρ)
      fun g ↦ (mul_comm δ _).trans_le (mul_le_mul_of_nonneg_left (hmain n hρI g)
        (informativeMass1D_nonneg β (nonneg_of_partition (hv n)) θ ρ g))
  calc A_lo * min 1 (((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ))
      = (2 * β * θ) * (δ * (Real.exp (-(β * θ)) / 8 *
          min 1 (((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)))) := by
        dsimp [A_lo]; ring
    _ ≤ (2 * β * θ) * (δ * ∫ g, informativeMass1D (L n) β (v n) θ ρ g ∂(stdGaussianPi (L n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_ge hδ.le) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hint_ge (by positivity)

/-- **Repaired Lemma 4 (subcritical temperature `β θ < 1`)**: for fixed `d`,
`0 < β`, `0 < θ` with `β * θ < 1`, as `R_n → ∞` and `N_n → ∞`, eventually `dΨ_d/dρ > 0`
uniformly across all `ρ ∈ [-1, 1]`. -/
theorem eventually_deriv_reducedObjective1D_pos_of_mul_lt_one (d : ℕ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hbt : β * θ < 1)
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  refine eventually_deriv_reducedObjective1D_pos_of_lower d hβ hθ (sub_pos.mpr hbt) Subset.rfl
    hv hR hN fun n ρ hρ g ↦ ?_
  obtain ⟨ha0, ha1⟩ := informativeMass1D_mem_Icc_of_partition β (hv n) θ ρ g
  have h1a0 : 0 ≤ 1 - informativeMass1D (L n) β (v n) θ ρ g := by linarith
  have h1a1 : 1 - informativeMass1D (L n) β (v n) θ ρ g ≤ 1 := by linarith
  have hlin : -(β * θ) ≤ β * θ * ρ * (1 - informativeMass1D (L n) β (v n) θ ρ g) := by
    have hbt_nn : 0 ≤ β * θ * (1 - informativeMass1D (L n) β (v n) θ ρ g) := by positivity
    nlinarith [hρ.1, mul_pos hβ hθ, h1a1]
  nlinarith [sq_nonneg θ, mul_nonneg ha0 h1a0]

/-- **Repaired Lemma 4 (nonnegative alignment `ρ ∈ [0, 1]`)**: for fixed `d`
and arbitrary `0 < β`, `0 < θ`, as `R_n → ∞` and `N_n → ∞`, eventually `dΨ_d/dρ > 0` uniformly
across all `ρ ∈ [0, 1]`. -/
theorem eventually_deriv_reducedObjective1D_pos_nonneg (d : ℕ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ)
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  refine eventually_deriv_reducedObjective1D_pos_of_lower d hβ hθ one_pos
    (Set.Icc_subset_Icc_left (by norm_num)) hv hR hN fun n ρ hρ g ↦ ?_
  obtain ⟨ha0, ha1⟩ := informativeMass1D_mem_Icc_of_partition β (hv n) θ ρ g
  have h1a0 : 0 ≤ 1 - informativeMass1D (L n) β (v n) θ ρ g := by linarith
  have hsq : 0 ≤ θ ^ 2 * informativeMass1D (L n) β (v n) θ ρ g *
      (1 - informativeMass1D (L n) β (v n) θ ρ g) :=
    mul_nonneg (mul_nonneg (sq_nonneg θ) ha0) h1a0
  have hlin : 0 ≤ β * θ * ρ * (1 - informativeMass1D (L n) β (v n) θ ρ g) :=
    mul_nonneg (mul_nonneg (mul_pos hβ hθ).le hρ.1) h1a0
  linarith

private lemma ratio_ge_good_pointwise {L : ℕ} {β θ c_eff : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hc : 0 < c_eff) (hbt : β * θ ≤ 1 + c_eff * Real.exp (-(β * θ)))
    {v : Fin L → ℝ} (hv : IsPartitionIndicator v) (hRn : (informativeSet v).Nonempty)
    (hNn : (noiseSet v).Nonempty) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {g : Fin L → ℝ}
    (hratio : c_eff * noiseExpSum β v g ≤ infExpSum β v g) :
    (c_eff * Real.exp (-(β * θ)) / (c_eff * Real.exp (-(β * θ)) + 1)) *
        (1 - β * θ / (1 + c_eff * Real.exp (-(β * θ)))) ≤
      informativeMass1D L β v θ ρ g *
        (1 + θ ^ 2 * informativeMass1D L β v θ ρ g *
          (1 - informativeMass1D L β v θ ρ g) +
        β * θ * ρ * (1 - informativeMass1D L β v θ ρ g)) := by
  let e₀ := Real.exp (-(β * θ))
  let e := Real.exp (β * θ * ρ)
  have hA_pos : 0 < infExpSum β v g := infExpSum_pos β hRn g
  have hB_pos : 0 < noiseExpSum β v g := noiseExpSum_pos β hNn g
  have he_ge : e₀ ≤ e := Real.exp_le_exp.mpr (by nlinarith [mul_pos hβ hθ, hρ.1])
  have heAB : c_eff * e₀ * noiseExpSum β v g ≤ e * infExpSum β v g :=
    calc c_eff * e₀ * noiseExpSum β v g = e₀ * (c_eff * noiseExpSum β v g) := by ring
      _ ≤ e₀ * infExpSum β v g := mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ ≤ e * infExpSum β v g := mul_le_mul_of_nonneg_right he_ge hA_pos.le
  have hα_eq : informativeMass1D L β v θ ρ g =
      e * infExpSum β v g / (e * infExpSum β v g + noiseExpSum β v g) :=
    informativeMass1D_eq_exp_ratio β hv θ ρ g
  set a := informativeMass1D L β v θ ρ g
  have hden_pos : 0 < e * infExpSum β v g + noiseExpSum β v g := by positivity
  have ha_lb : c_eff * e₀ / (c_eff * e₀ + 1) ≤ a := by
    rw [hα_eq, div_le_div_iff₀ (by positivity) hden_pos]; linarith [heAB]
  have h1a_ub : 1 - a ≤ 1 / (c_eff * e₀ + 1) := by
    have h1a_eq : 1 - a = noiseExpSum β v g / (e * infExpSum β v g + noiseExpSum β v g) := by
      rw [hα_eq]; field_simp [hden_pos.ne']; ring
    rw [h1a_eq, div_le_div_iff₀ hden_pos (by positivity)]; linarith [heAB]
  obtain ⟨ha0, ha1⟩ := informativeMass1D_mem_Icc_of_partition β hv θ ρ g
  have h1a0 : 0 ≤ 1 - a := by linarith
  have hbt_nn : 0 ≤ β * θ * (1 - a) := mul_nonneg (mul_pos hβ hθ).le h1a0
  have hlin1 : -(β * θ * (1 - a)) ≤ β * θ * ρ * (1 - a) := by nlinarith [hρ.1]
  have hlin2 : β * θ * (1 - a) ≤ β * θ / (1 + c_eff * e₀) :=
    (mul_le_mul_of_nonneg_left h1a_ub (mul_pos hβ hθ).le).trans_eq (by ring)
  have hsq_nn : 0 ≤ θ ^ 2 * a * (1 - a) := mul_nonneg (mul_nonneg (sq_nonneg θ) ha0) h1a0
  have hfac_lb : 1 - β * θ / (1 + c_eff * e₀) ≤
      1 + θ ^ 2 * a * (1 - a) + β * θ * ρ * (1 - a) := by linarith
  have hδ_nn : 0 ≤ 1 - β * θ / (1 + c_eff * e₀) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbt)
  exact mul_le_mul ha_lb hfac_lb hδ_nn ha0

private lemma eventually_deriv_reducedObjective1D_pos_of_ratio_ge (d : ℕ) {β θ c : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hc : 0 < c) (hbt : β * θ < 1 + c * Real.exp (-(β * θ)))
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    (hc_ev : ∀ᶠ n in atTop,
      c ≤ ((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  let e₀ : ℝ := Real.exp (-(β * θ))
  have he₀_pos : 0 < e₀ := Real.exp_pos _
  let gap : ℝ := 1 + c * e₀ - β * θ
  have hgap : 0 < gap := sub_pos.mpr hbt
  let η : ℝ := min (1 / 2 : ℝ) (gap / (4 * c * e₀))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_gap : 4 * c * e₀ * η ≤ gap :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hc.ne', he₀_pos.ne'])
  let c_eff : ℝ := ((1 - η) / (1 + η)) * c
  have hc_eff_pos : 0 < c_eff := mul_pos (div_pos (by linarith) (by linarith)) hc
  have hratio_ge : 1 - 2 * η ≤ (1 - η) / (1 + η) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg η]
  have hbt_eff : β * θ + gap / 2 ≤ 1 + c_eff * e₀ := by
    have h1 : (1 - 2 * η) * c * e₀ ≤ c_eff * e₀ :=
      mul_le_mul_of_nonneg_right (by dsimp [c_eff]; nlinarith) he₀_pos.le
    linarith [show (1 - 2 * η) * c * e₀ = c * e₀ - (4 * c * e₀ * η) / 2 from by ring]
  let α_lo : ℝ := c_eff * e₀ / (c_eff * e₀ + 1)
  let δ : ℝ := 1 - β * θ / (1 + c_eff * e₀)
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  let M_bd : ℝ := 1 + θ ^ 2 + β * θ
  let A_lo : ℝ := 2 * β * θ * (α_lo * δ / 2)
  refine eventually_deriv_reducedObjective1D_pos_of_main_lb d A_lo hβ hθ (by positivity) Subset.rfl
    hv hR hN ?_
  let ε₂ : ℝ := (α_lo * δ) / (2 * (α_lo * δ + M_bd) * (Real.exp (β ^ 2) / η ^ 2 + 1))
  filter_upwards [hR.eventually_ge_atTop 1, hN.eventually_ge_atTop 1, hc_ev,
    eventually_inv_sqrt_lt hR (half_pos (by positivity : 0 < ε₂)),
    eventually_inv_sqrt_lt hN (half_pos (by positivity : 0 < ε₂))] with n hR1 hN1 hc_n hRs hNs ρ hρ
  have : IsProbabilityMeasure (stdGaussianPi (L n)) := isProbabilityMeasure_stdGaussianPi (L n)
  let R : ℝ := ((informativeSet (v n)).card : ℝ)
  let N : ℝ := ((noiseSet (v n)).card : ℝ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hRn : (informativeSet (v n)).Nonempty := Finset.card_pos.mp (by omega)
  have hNn : (noiseSet (v n)).Nonempty := Finset.card_pos.mp (by omega)
  have hLn := neZero_of_partition_nonempty (hv n) hRn
  have hinv : ∀ {K : ℝ}, 1 ≤ K → 1 / K ≤ 1 / Real.sqrt K := fun hK ↦
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hinv_R := hinv (Nat.one_le_cast.mpr hR1)
  have hinv_N := hinv (Nat.one_le_cast.mpr hN1)
  let μ₁ : ℝ := Real.exp (β ^ 2 / 2)
  let E₁ : Set (Fin (L n) → ℝ) := {g | η * (R * μ₁) ≤ |infExpSum β (v n) g - R * μ₁|}
  let E₂ : Set (Fin (L n) → ℝ) := {g | η * (N * μ₁) ≤ |noiseExpSum β (v n) g - N * μ₁|}
  let E_bad : Set (Fin (L n) → ℝ) := E₁ ∪ E₂
  let G : Set (Fin (L n) → ℝ) := E_badᶜ
  have hE₁_meas : MeasurableSet E₁ := measurableSet_le measurable_const
    ((continuous_infExpSum β (v n)).sub continuous_const).abs.measurable
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const
    ((continuous_noiseExpSum β (v n)).sub continuous_const).abs.measurable
  have hEb_meas : MeasurableSet E_bad := hE₁_meas.union hE₂_meas
  have hE₁_prob : (stdGaussianPi (L n)).real E₁ ≤ Real.exp (β ^ 2) / η ^ 2 * (1 / R) :=
    (prob_finset_exp_sum_tail_le (informativeSet (v n)) hRn β hη_pos).trans_eq
      (by dsimp only [R]; ring)
  have hE₂_prob : (stdGaussianPi (L n)).real E₂ ≤ Real.exp (β ^ 2) / η ^ 2 * (1 / N) :=
    (prob_finset_exp_sum_tail_le (noiseSet (v n)) hNn β hη_pos).trans_eq
      (by dsimp only [N]; ring)
  have hpBad : (stdGaussianPi (L n)).real E_bad ≤ (α_lo * δ) / (2 * (α_lo * δ + M_bd)) :=
    calc (stdGaussianPi (L n)).real E_bad
        ≤ (stdGaussianPi (L n)).real E₁ + (stdGaussianPi (L n)).real E₂ :=
          measureReal_union_le E₁ E₂
      _ ≤ (Real.exp (β ^ 2) / η ^ 2) * (1 / R + 1 / N) := by
          rw [mul_add]; exact add_le_add hE₁_prob hE₂_prob
      _ ≤ (Real.exp (β ^ 2) / η ^ 2 + 1) * (1 / R + 1 / N) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (Real.exp (β ^ 2) / η ^ 2 + 1) * ε₂ :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (α_lo * δ) / (2 * (α_lo * δ + M_bd)) := by
          dsimp [ε₂]; field_simp [(by positivity : 0 < Real.exp (β ^ 2) / η ^ 2 + 1).ne']
  have hG_prob : (stdGaussianPi (L n)).real G = 1 - (stdGaussianPi (L n)).real E_bad := by
    have hcompl := measureReal_compl (μ := stdGaussianPi (L n)) hEb_meas
    rw [show (stdGaussianPi (L n)).real Set.univ = 1 from by simp [Measure.real]] at hcompl
    dsimp [G]; linarith
  let F : (Fin (L n) → ℝ) → ℝ := fun g ↦ informativeMass1D (L n) β (v n) θ ρ g *
    (1 + θ ^ 2 * informativeMass1D (L n) β (v n) θ ρ g *
      (1 - informativeMass1D (L n) β (v n) θ ρ g) +
    β * θ * ρ * (1 - informativeMass1D (L n) β (v n) θ ρ g))
  have hF_int : Integrable F (stdGaussianPi (L n)) := integrable_mainSlopeIntegrand β (hv n) θ ρ
  have hF_bd : ∀ g, -M_bd ≤ F g := fun g ↦ by
    obtain ⟨ha0, ha1⟩ := informativeMass1D_mem_Icc_of_partition β (hv n) θ ρ g
    have hM : |β * θ * ρ| ≤ β * θ := by
      rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos hθ]
      exact mul_le_of_le_one_right (mul_pos hβ hθ).le (abs_le.mpr hρ)
    exact (abs_le.mp (mainSlopePointwise_abs_le ha0 ha1 hM)).1
  have hG_lb : ∀ g ∈ G, α_lo * δ ≤ F g := fun g hg ↦ by
    simp only [G, E_bad, E₁, E₂, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
      not_or, not_le] at hg
    have hA_lb : (1 - η) * R * μ₁ ≤ infExpSum β (v n) g := by have := (abs_lt.mp hg.1).1; linarith
    have hB_ub : noiseExpSum β (v n) g ≤ (1 + η) * N * μ₁ := by
      have := (abs_lt.mp hg.2).2; linarith
    have hc_RN : c * N ≤ R := (le_div_iff₀ hN_pos).mp hc_n
    have hratio_AB : c_eff * noiseExpSum β (v n) g ≤ infExpSum β (v n) g :=
      calc c_eff * noiseExpSum β (v n) g
          ≤ c_eff * ((1 + η) * N * μ₁) := mul_le_mul_of_nonneg_left hB_ub hc_eff_pos.le
        _ = (1 - η) * (c * N) * μ₁ := by dsimp [c_eff]; field_simp [(by linarith : 0 < 1 + η).ne']
        _ ≤ (1 - η) * R * μ₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_RN (by linarith))
              (Real.exp_nonneg _)
        _ ≤ infExpSum β (v n) g := hA_lb
    exact ratio_ge_good_pointwise hβ hθ hc_eff_pos (by linarith) (hv n) hRn hNn hρ hratio_AB
  have hint_F_lb : α_lo * δ / 2 ≤ ∫ g, F g ∂(stdGaussianPi (L n)) := by
    rw [← integral_add_compl hEb_meas.compl hF_int]
    have h1 : (stdGaussianPi (L n)).real G * (α_lo * δ) ≤
        ∫ g in G, F g ∂(stdGaussianPi (L n)) :=
      calc (stdGaussianPi (L n)).real G * (α_lo * δ)
          = ∫ _g in G, (α_lo * δ) ∂(stdGaussianPi (L n)) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ g in G, F g ∂(stdGaussianPi (L n)) :=
            setIntegral_mono_on (integrable_const _).integrableOn hF_int.integrableOn
              hEb_meas.compl hG_lb
    have h2 : -(M_bd * (stdGaussianPi (L n)).real E_bad) ≤
        ∫ g in Gᶜ, F g ∂(stdGaussianPi (L n)) := by
      rw [compl_compl, show -(M_bd * (stdGaussianPi (L n)).real E_bad) =
        ∫ _g in E_bad, (-M_bd) ∂(stdGaussianPi (L n)) from by
          rw [setIntegral_const, smul_eq_mul]; ring]
      exact setIntegral_mono_on (integrable_const _).integrableOn hF_int.integrableOn hEb_meas
        fun g _ ↦ hF_bd g
    have hbad_le : (α_lo * δ + M_bd) * (stdGaussianPi (L n)).real E_bad ≤ α_lo * δ / 2 :=
      (mul_le_mul_of_nonneg_left hpBad (by positivity)).trans_eq (by
        field_simp [(by positivity : 0 < α_lo * δ + M_bd).ne'])
    rw [hG_prob] at h1; linarith
  have hmain_ge : A_lo ≤ 2 * β * θ * ∫ g, F g ∂(stdGaussianPi (L n)) :=
    (mul_le_mul_of_nonneg_left hint_F_lb (by positivity : 0 ≤ 2 * β * θ)).trans_eq' (by
      dsimp [A_lo])
  exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans hmain_ge

/-- **Repaired Lemma 4 (proportional signal-to-noise regime)**: for fixed `d`,
`0 < β`, `0 < θ`, `0 < c` with `R_n → ∞`, `N_n → ∞`, `R_n / N_n → c`, and
`β * θ < 1 + c * exp(-β * θ)`, eventually `dΨ_d/dρ > 0` uniformly across all `ρ ∈ [-1, 1]`. -/
theorem eventually_deriv_reducedObjective1D_pos_proportional (d : ℕ) {β θ c : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hc : 0 < c) (hbt : β * θ < 1 + c * Real.exp (-(β * θ)))
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    (hratio : Tendsto (fun n ↦
      ((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  let gap : ℝ := 1 + c * Real.exp (-(β * θ)) - β * θ
  have hgap : 0 < gap := sub_pos.mpr hbt
  let η : ℝ := min (c / 2) (gap / (2 * Real.exp (-(β * θ))))
  let c' : ℝ := c - η
  have hc' : 0 < c' := by have : η ≤ c / 2 := min_le_left _ _; dsimp [c']; linarith
  have hbt' : β * θ < 1 + c' * Real.exp (-(β * θ)) := by
    have h1 : η * Real.exp (-(β * θ)) ≤ gap / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans_eq
        (by field_simp [(Real.exp_pos _).ne'])
    dsimp [c']; linarith [show (c - η) * Real.exp (-(β * θ)) =
      c * Real.exp (-(β * θ)) - η * Real.exp (-(β * θ)) from by ring]
  have hη_pos : 0 < η := lt_min (half_pos hc) (by positivity)
  have hc_ev : ∀ᶠ n in atTop,
      c' ≤ ((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ) :=
    (hratio.eventually (Ioi_mem_nhds (by dsimp [c']; linarith))).mono fun _ hn ↦ le_of_lt hn
  exact eventually_deriv_reducedObjective1D_pos_of_ratio_ge d hβ hθ hc' hbt' hv hR hN hc_ev

/-- **Repaired Lemma 4 (super-proportional signal regime `R / N → ∞`)**: for
fixed `d` and arbitrary `0 < β`, `0 < θ` (with no `β θ < 1` restriction), if `R_n → ∞`, `N_n → ∞`,
and `R_n / N_n → ∞`, then eventually `dΨ_d/dρ > 0` uniformly across all `ρ ∈ [-1, 1]`. -/
theorem eventually_deriv_reducedObjective1D_pos_of_ratio_atTop (d : ℕ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ)
    {L : ℕ → ℕ} {v : ∀ n, Fin (L n) → ℝ} (hv : ∀ n, IsPartitionIndicator (v n))
    (hR : Tendsto (fun n ↦ (informativeSet (v n)).card) atTop atTop)
    (hN : Tendsto (fun n ↦ (noiseSet (v n)).card) atTop atTop)
    (hratio : Tendsto (fun n ↦
      ((informativeSet (v n)).card : ℝ) / ((noiseSet (v n)).card : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      0 < deriv (reducedObjective1D (L n) d β (v n) θ) ρ := by
  let c : ℝ := β * θ * Real.exp (β * θ) + 1
  have hbt : β * θ < 1 + c * Real.exp (-(β * θ)) := by
    have hmul : c * Real.exp (-(β * θ)) = β * θ + Real.exp (-(β * θ)) := by
      dsimp [c]
      rw [add_mul, one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith [Real.exp_pos (-(β * θ))]
  exact eventually_deriv_reducedObjective1D_pos_of_ratio_ge d hβ hθ (by positivity) hbt hv hR hN
    (hratio.eventually_ge_atTop c)

end RepairedLemma4

end Papers.arxiv_2606_22406
