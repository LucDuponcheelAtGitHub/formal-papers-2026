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

public import Papers.arxiv_2606_22406.AttentionConcentration

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Explicit Reduced 1D Population Objective on `[-1, 1]`

Formalizes the explicit scalar expectation representation `Ψ_d(ρ)` of the population energy
objective `J_d(q) = 𝔼[‖f_q(X)‖²]` as a function of the alignment `ρ = ⟨q, ξ_d⟩ ∈ [-1, 1]`
(Section 4.1 and Section 7.4 of Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax
Attention Models*, `arXiv:2606.22406v2`).

## Main declarations

* `Papers.arxiv_2606_22406.informativeMass1D`: reduced informative-token mass
  `α(ρ, g) = ∑_i v_i a_i(ρ, g)`.
* `Papers.arxiv_2606_22406.noiseWeightedSum1D`: reduced attention-weighted noise projection
  `W(ρ, g) = ∑_i a_i(ρ, g) g_i`.
* `Papers.arxiv_2606_22406.reducedObjective1D`: explicit 1D reduced objective `Ψ_d(ρ)` equal to
  `θ² 𝔼[α²] + 2 θ ρ 𝔼[α W] + 𝔼[W²] + (d - 1) 𝔼[S_L]`.
* `Papers.arxiv_2606_22406.populationObjective_eq_reducedObjective1D`: exact identity
  `J_d(q) = reducedObjective1D L d β v θ ⟨q, ξ_d⟩` for all `q, ξ_d ∈ S^{d-1}` (`d ≥ 1`).

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 7.4 (explicit reduced objective `J_d(q) = Ψ_d(⟨q, ξ_d⟩)`):
    `informativeMass1D`, `noiseWeightedSum1D`, `reducedObjective1D`,
    `populationObjective_eq_reducedObjective1D`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Product Measure and 1D Softmax API -/

section ReducedAPI

/-- Standard Gaussian product measure `stdGaussianPi L` is a probability measure. -/
lemma isProbabilityMeasure_stdGaussianPi (L : ℕ) : IsProbabilityMeasure (stdGaussianPi L) := by
  rw [stdGaussianPi_def]; infer_instance

/-- Each coordinate `g ↦ g i` under `stdGaussianPi L` has standard normal law `𝒩(0, 1)`. -/
lemma hasLaw_coord_stdGaussianPi (L : ℕ) (i : Fin L) :
    HasLaw (fun g : Fin L → ℝ ↦ g i) (gaussianReal 0 1) (stdGaussianPi L) := by
  rw [stdGaussianPi_def]
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin L ↦ gaussianReal 0 1) i).map_eq⟩

/-- The coordinates `g ↦ g i` (`i : Fin L`) are mutually independent under `stdGaussianPi L`. -/
lemma iIndepFun_coord_stdGaussianPi (L : ℕ) :
    iIndepFun (fun i (g : Fin L → ℝ) ↦ g i) (stdGaussianPi L) := by
  rw [stdGaussianPi_def]
  exact iIndepFun_pi (μ := fun _ : Fin L ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
    fun _ ↦ aemeasurable_id

/-- Each coordinate `g ↦ g i` belongs to `L^p(stdGaussianPi L)` for all finite `p`. -/
lemma memLp_coord_stdGaussianPi (L : ℕ) (i : Fin L) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun g : Fin L → ℝ ↦ g i) p (stdGaussianPi L) :=
  (hasLaw_coord_stdGaussianPi L i).memLp (memLp_id_gaussianReal' p hp)

/-- Every power `(g i)^m` is integrable under `stdGaussianPi L`. -/
lemma integrable_coord_pow_stdGaussianPi (L : ℕ) (i : Fin L) (m : ℕ) :
    Integrable (fun g : Fin L → ℝ ↦ (g i) ^ m) (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  by_cases hm : m = 0
  · subst hm; simp
  · exact ((memLp_coord_stdGaussianPi L i (p := (m : ℝ≥0∞))
      (ENNReal.natCast_ne_top m)).integrable_norm_pow (Nat.pos_of_ne_zero hm).ne').mono'
      ((measurable_pi_apply i).pow_const m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by simp [norm_pow])

/-- Exponential moments `g ↦ exp (t * g i)` are integrable under `stdGaussianPi L`. -/
lemma integrable_exp_mul_coord_stdGaussianPi (L : ℕ) (i : Fin L) (t : ℝ) :
    Integrable (fun g : Fin L → ℝ ↦ Real.exp (t * g i)) (stdGaussianPi L) :=
  (hasLaw_coord_stdGaussianPi L i).integrable_comp (integrable_exp_mul_gaussianReal t)

private lemma softmaxDenom1D_pos {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : 0 < ∑ j : Fin L, Real.exp (β * (θ * v j * ρ + g j)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma softmaxWeight1D_pos {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) : 0 < softmaxWeight1D L β v θ ρ g i := by
  rw [softmaxWeight1D_def]; exact div_pos (Real.exp_pos _) (softmaxDenom1D_pos β v θ ρ g)

lemma softmaxWeight1D_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) : 0 ≤ softmaxWeight1D L β v θ ρ g i := by
  rw [softmaxWeight1D_def]
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

lemma softmaxWeight1D_le_one {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) (i : Fin L) : softmaxWeight1D L β v θ ρ g i ≤ 1 := by
  rw [softmaxWeight1D_def, div_le_one (softmaxDenom1D_pos β v θ ρ g)]
  exact Finset.single_le_sum (f := fun j ↦ Real.exp (β * (θ * v j * ρ + g j)))
    (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)

lemma sum_softmaxWeight1D_eq_one {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i = 1 := by
  simp only [softmaxWeight1D_def, ← Finset.sum_div]
  exact div_self (softmaxDenom1D_pos β v θ ρ g).ne'

lemma softmaxNormSq1D_nonneg {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) (g : Fin L → ℝ) :
    0 ≤ softmaxNormSq1D L β v θ ρ g := by
  rw [softmaxNormSq1D_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma softmaxNormSq1D_le_one {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : softmaxNormSq1D L β v θ ρ g ≤ 1 := by
  rw [softmaxNormSq1D_def, ← sum_softmaxWeight1D_eq_one β v θ ρ g]
  exact Finset.sum_le_sum fun i _ ↦ by
    have h0 := softmaxWeight1D_nonneg β v θ ρ g i
    have h1 := softmaxWeight1D_le_one β v θ ρ g i
    nlinarith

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

lemma continuous_softmaxWeight1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (i : Fin L) : Continuous (fun g : Fin L → ℝ ↦ softmaxWeight1D L β v θ ρ g i) := by
  simp only [softmaxWeight1D_def]
  exact Continuous.div
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (continuous_apply i))))
    (continuous_finset_sum_real Finset.univ fun j _ ↦
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (continuous_apply j))))
    (fun g ↦ (softmaxDenom1D_pos β v θ ρ g).ne')

lemma continuous_softmaxNormSq1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Continuous (softmaxNormSq1D L β v θ ρ) := by
  have hfun : softmaxNormSq1D L β v θ ρ =
      fun g ↦ ∑ i : Fin L, (softmaxWeight1D L β v θ ρ g i) ^ 2 := by
    ext g; rw [softmaxNormSq1D_def]
  rw [hfun]
  exact continuous_finset_sum_real Finset.univ fun i _ ↦
    (continuous_softmaxWeight1D β v θ ρ i).pow 2

end ReducedAPI

/-! ### 2. Explicit Reduced Objective `Ψ_d(ρ)` -/

section ReducedDefs

/-- Reduced informative-token attention mass `α(ρ, g) = ∑_{i=1}^L v_i a_i(ρ, g)`. -/
noncomputable def informativeMass1D (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, v i * softmaxWeight1D L β v θ ρ g i

lemma informativeMass1D_def (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) (g : Fin L → ℝ) :
    informativeMass1D L β v θ ρ g = ∑ i : Fin L, v i * softmaxWeight1D L β v θ ρ g i := by rfl

/-- Reduced attention-weighted Gaussian projection `W(ρ, g) = ∑_{i=1}^L a_i(ρ, g) g_i`. -/
noncomputable def noiseWeightedSum1D (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i * g i

lemma noiseWeightedSum1D_def (L : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) (g : Fin L → ℝ) :
    noiseWeightedSum1D L β v θ ρ g = ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i * g i := by rfl

/-- Explicit 1D reduced population energy objective `Ψ_d(ρ)`:
`θ² 𝔼[α²] + 2 θ ρ 𝔼[α W] + 𝔼[W²] + (d - 1) 𝔼[S_L]`. -/
noncomputable def reducedObjective1D (L d : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) : ℝ :=
  θ ^ 2 * ∫ g, (informativeMass1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
    2 * θ * ρ *
      ∫ g, informativeMass1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g ∂(stdGaussianPi L) +
    ∫ g, (noiseWeightedSum1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
    ((d : ℝ) - 1) * reducedAttentionNormSqMean L β v θ ρ

lemma reducedObjective1D_def (L d : ℕ) (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    reducedObjective1D L d β v θ ρ =
      θ ^ 2 * ∫ g, (informativeMass1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
        2 * θ * ρ *
          ∫ g, informativeMass1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g
            ∂(stdGaussianPi L) +
        ∫ g, (noiseWeightedSum1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
        ((d : ℝ) - 1) * reducedAttentionNormSqMean L β v θ ρ := by rfl

lemma informativeMass1D_nonneg {L : ℕ} (β : ℝ) {v : Fin L → ℝ} (hv : ∀ i, 0 ≤ v i) (θ ρ : ℝ)
    (g : Fin L → ℝ) : 0 ≤ informativeMass1D L β v θ ρ g := by
  rw [informativeMass1D_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (softmaxWeight1D_nonneg β v θ ρ g i)

lemma informativeMass1D_le_one {L : ℕ} [NeZero L] (β : ℝ) {v : Fin L → ℝ} (hv : ∀ i, v i ≤ 1)
    (θ ρ : ℝ) (g : Fin L → ℝ) : informativeMass1D L β v θ ρ g ≤ 1 := by
  rw [informativeMass1D_def, ← sum_softmaxWeight1D_eq_one β v θ ρ g]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_left (softmaxWeight1D_nonneg β v θ ρ g i) (hv i)

lemma abs_informativeMass1D_le {L : ℕ} [NeZero L] (β : ℝ) {v : Fin L → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (θ ρ : ℝ) (g : Fin L → ℝ) : |informativeMass1D L β v θ ρ g| ≤ 1 := by
  rw [informativeMass1D_def]
  calc |∑ i : Fin L, v i * softmaxWeight1D L β v θ ρ g i|
      ≤ ∑ i : Fin L, |v i| * softmaxWeight1D L β v θ ρ g i :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (softmaxWeight1D_nonneg β v θ ρ g i)])
    _ ≤ ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_of_le_one_left (softmaxWeight1D_nonneg β v θ ρ g i) (hv i)
    _ = 1 := sum_softmaxWeight1D_eq_one β v θ ρ g

lemma abs_informativeMass1D_le_sum {L : ℕ} (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) (g : Fin L → ℝ) :
    |informativeMass1D L β v θ ρ g| ≤ ∑ i : Fin L, |v i| := by
  rw [informativeMass1D_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (softmaxWeight1D_nonneg β v θ ρ g i)]
  by_cases hL : L = 0
  · exact absurd i.pos (by omega)
  · have : NeZero L := ⟨hL⟩
    exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight1D_le_one β v θ ρ g i)

lemma informativeMass1D_eq_sum_informativeSet {L : ℕ} (β : ℝ) {v : Fin L → ℝ}
    (hv : IsPartitionIndicator v) (θ ρ : ℝ) (g : Fin L → ℝ) :
    informativeMass1D L β v θ ρ g =
      ∑ i ∈ informativeSet v, softmaxWeight1D L β v θ ρ g i := by
  rw [informativeMass1D_def, ← sum_informative_noise hv]
  have h1 : ∑ i ∈ informativeSet v, v i * softmaxWeight1D L β v θ ρ g i =
      ∑ i ∈ informativeSet v, softmaxWeight1D L β v θ ρ g i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mem_informativeSet_iff.mp hi, one_mul]
  have h0 : ∑ j ∈ noiseSet v, v j * softmaxWeight1D L β v θ ρ g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [mem_noiseSet_iff.mp hj, zero_mul]
  rw [h1, h0, add_zero]

lemma abs_noiseWeightedSum1D_le {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ)
    (g : Fin L → ℝ) : |noiseWeightedSum1D L β v θ ρ g| ≤ ∑ i : Fin L, |g i| := by
  rw [noiseWeightedSum1D_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (softmaxWeight1D_nonneg β v θ ρ g i)]
  exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight1D_le_one β v θ ρ g i)

lemma continuous_informativeMass1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Continuous (informativeMass1D L β v θ ρ) := by
  have hfun : informativeMass1D L β v θ ρ =
      fun g ↦ ∑ i : Fin L, v i * softmaxWeight1D L β v θ ρ g i := by
    ext g; rw [informativeMass1D_def]
  rw [hfun]
  exact continuous_finset_sum_real Finset.univ fun i _ ↦
    continuous_const.mul (continuous_softmaxWeight1D β v θ ρ i)

lemma continuous_noiseWeightedSum1D {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Continuous (noiseWeightedSum1D L β v θ ρ) := by
  have hfun : noiseWeightedSum1D L β v θ ρ =
      fun g ↦ ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i * g i := by
    ext g; rw [noiseWeightedSum1D_def]
  rw [hfun]
  exact continuous_finset_sum_real Finset.univ fun i _ ↦
    (continuous_softmaxWeight1D β v θ ρ i).mul (continuous_apply i)

private lemma memLp_two_sum_abs_stdGaussianPi (L : ℕ) :
    MemLp (fun g : Fin L → ℝ ↦ ∑ i : Fin L, |g i|) 2 (stdGaussianPi L) :=
  memLp_finsetSum Finset.univ fun i _ ↦ (memLp_coord_stdGaussianPi L i (p := 2) (by simp)).norm

lemma integrable_informativeMass1D_sq {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Integrable (fun g ↦ (informativeMass1D L β v θ ρ g) ^ 2) (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  refine Integrable.of_bound
    ((continuous_informativeMass1D β v θ ρ).pow 2).aestronglyMeasurable ((∑ i : Fin L, |v i|) ^ 2)
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i))]
    exact abs_informativeMass1D_le_sum β v θ ρ g)

lemma integrable_noiseWeightedSum1D_sq {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ) (θ ρ : ℝ) :
    Integrable (fun g ↦ (noiseWeightedSum1D L β v θ ρ g) ^ 2) (stdGaussianPi L) := by
  refine (memLp_two_sum_abs_stdGaussianPi L).integrable_sq.mono'
    ((continuous_noiseWeightedSum1D β v θ ρ).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (g i))]
    exact abs_noiseWeightedSum1D_le β v θ ρ g)

lemma integrable_informativeMass1D_mul_noiseWeightedSum1D {L : ℕ} [NeZero L] (β : ℝ)
    (v : Fin L → ℝ) (θ ρ : ℝ) :
    Integrable (fun g ↦ informativeMass1D L β v θ ρ g * noiseWeightedSum1D L β v θ ρ g)
      (stdGaussianPi L) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  refine (((memLp_two_sum_abs_stdGaussianPi L).integrable (by norm_num)).const_mul
    (∑ i : Fin L, |v i|)).mono'
    ((continuous_informativeMass1D β v θ ρ).mul
      (continuous_noiseWeightedSum1D β v θ ρ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_informativeMass1D_le_sum β v θ ρ g)
    (abs_noiseWeightedSum1D_le β v θ ρ g) (abs_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i))

end ReducedDefs

/-! ### 3. Reduction Identity `J_d(q) = Ψ_d(⟨q, ξ_d⟩)` -/

section PopulationReduction

private lemma hasLaw_coord_matrix_of_isTokenNoise {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    HasLaw (fun ω (i : Fin L) (c : Fin d) ↦ z ω i c)
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P :=
  (hz.2.comp (fun _ (u : EuclideanSpace ℝ (Fin d)) (c : Fin d) ↦ u c) fun _ ↦
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable).hasLaw_pi fun i ↦
      (hz.1 i).2.hasLaw_pi (hz.1 i).1

private lemma hasLaw_two_cols_of_isTokenNoise {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {c₀ c : Fin d} (hc : c ≠ c₀) :
    HasLaw (fun ω ↦ (fun i : Fin L ↦ z ω i c₀, fun i : Fin L ↦ z ω i c))
      ((stdGaussianPi L).prod (stdGaussianPi L)) P := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmat := hasLaw_coord_matrix_of_isTokenNoise hz
  have hcol : ∀ k : Fin d, HasLaw (fun x : Fin d → ℝ ↦ x k) (gaussianReal 0 1) μ₀ := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k).map_eq⟩
  have hind_cols : IndepFun (fun x : Fin d → ℝ ↦ x c₀) (fun x : Fin d → ℝ ↦ x c) μ₀ :=
    (iIndepFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1) (X := fun _ t ↦ t)
      fun _ ↦ aemeasurable_id).indepFun hc.symm
  have hpair_map : μ₀.map (fun x : Fin d → ℝ ↦ (x c₀, x c)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hcol c₀).aemeasurable (hcol c).aemeasurable]
      at hind_cols
    rw [hind_cols, (hcol c₀).map_eq, (hcol c).map_eq]
  have hpair_mp : MeasurePreserving (fun x : Fin d → ℝ ↦ (x c₀, x c)) μ₀
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(measurable_pi_apply c₀).prodMk (measurable_pi_apply c), hpair_map⟩
  have hcomp_mp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin L)
    (fun _ : Fin L ↦ gaussianReal 0 1) (fun _ : Fin L ↦ gaussianReal 0 1)).comp
    (measurePreserving_pi (fun _ : Fin L ↦ μ₀)
      (fun _ : Fin L ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) fun _ ↦ hpair_mp)
  have hmap_eq : (Measure.pi fun _ : Fin L ↦ μ₀).map
      (fun M : Fin L → Fin d → ℝ ↦ (fun i : Fin L ↦ M i c₀, fun i : Fin L ↦ M i c)) =
      (stdGaussianPi L).prod (stdGaussianPi L) := by
    rw [stdGaussianPi_def]; exact hcomp_mp.map_eq
  have hmeas_map : Measurable (fun M : Fin L → Fin d → ℝ ↦
      (fun i : Fin L ↦ M i c₀, fun i : Fin L ↦ M i c)) :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply c₀).comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply c).comp (measurable_pi_apply i))
  refine ⟨hmeas_map.aemeasurable.comp_aemeasurable hmat.aemeasurable, ?_⟩
  rw [show (fun ω ↦ (fun i : Fin L ↦ z ω i c₀, fun i : Fin L ↦ z ω i c)) =
      (fun M : Fin L → Fin d → ℝ ↦ (fun i : Fin L ↦ M i c₀, fun i : Fin L ↦ M i c)) ∘
        (fun ω i c' ↦ z ω i c') from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas_map.aemeasurable hmat.aemeasurable,
    hmat.map_eq, hmap_eq]

private lemma integrable_affine_noise_sq {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ s : ℝ) :
    Integrable (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦
      (θ * s * informativeMass1D L β v θ ρ p.1 +
        ∑ i : Fin L, softmaxWeight1D L β v θ ρ p.1 i * p.2 i) ^ 2)
      ((stdGaussianPi L).prod (stdGaussianPi L)) := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hcont_m : Continuous (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦
      θ * s * informativeMass1D L β v θ ρ p.1 +
        ∑ i : Fin L, softmaxWeight1D L β v θ ρ p.1 i * p.2 i) :=
    (continuous_const.mul ((continuous_informativeMass1D β v θ ρ).comp continuous_fst)).add
      (continuous_finset_sum_real Finset.univ fun i _ ↦
        ((continuous_softmaxWeight1D β v θ ρ i).comp continuous_fst).mul
          ((continuous_apply i).comp continuous_snd))
  let C : ℝ := |θ * s| * ∑ i : Fin L, |v i|
  have hdom : Integrable (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦
      2 * C ^ 2 + 2 * (∑ i : Fin L, |p.2 i|) ^ 2)
      ((stdGaussianPi L).prod (stdGaussianPi L)) :=
    ((integrable_const _).add
      (((memLp_two_sum_abs_stdGaussianPi L).integrable_sq).const_mul 2)).comp_snd
      (stdGaussianPi L)
  refine hdom.mono' (hcont_m.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  have h1 : |θ * s * informativeMass1D L β v θ ρ p.1| ≤ C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_informativeMass1D_le_sum β v θ ρ p.1) (abs_nonneg _)
  have h2 : |∑ i : Fin L, softmaxWeight1D L β v θ ρ p.1 i * p.2 i| ≤ ∑ i : Fin L, |p.2 i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (softmaxWeight1D_nonneg β v θ ρ p.1 i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight1D_le_one β v θ ρ p.1 i)
  have hC_nn : 0 ≤ C := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc (θ * s * informativeMass1D L β v θ ρ p.1 +
        ∑ i : Fin L, softmaxWeight1D L β v θ ρ p.1 i * p.2 i) ^ 2
      ≤ (C + ∑ i : Fin L, |p.2 i|) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (add_nonneg hC_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
        exact (abs_add_le _ _).trans (add_le_add h1 h2))
    _ ≤ 2 * C ^ 2 + 2 * (∑ i : Fin L, |p.2 i|) ^ 2 := by
        nlinarith [sq_nonneg (C - ∑ i : Fin L, |p.2 i|)]

private lemma integral_affine_noise_sq_inner {L : ℕ} (A : ℝ) (a : Fin L → ℝ) :
    ∫ h : Fin L → ℝ, (A + ∑ i : Fin L, a i * h i) ^ 2 ∂(stdGaussianPi L) =
      A ^ 2 + ∑ i : Fin L, (a i) ^ 2 := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  have hind := iIndepFun_coord_stdGaussianPi L
  have hint1 : ∀ i : Fin L, Integrable (fun h : Fin L → ℝ ↦ h i) (stdGaussianPi L) :=
    fun i ↦ by simpa using integrable_coord_pow_stdGaussianPi L i 1
  have hint2 : ∀ i : Fin L, Integrable (fun h : Fin L → ℝ ↦ (h i) ^ 2) (stdGaussianPi L) :=
    fun i ↦ integrable_coord_pow_stdGaussianPi L i 2
  have hint_prod : ∀ i j : Fin L, i ≠ j →
      Integrable (fun h : Fin L → ℝ ↦ h i * h j) (stdGaussianPi L) := fun i j hij ↦
    (hind.indepFun hij).integrable_mul (hint1 i) (hint1 j)
  have hm1 : ∀ i : Fin L, ∫ h : Fin L → ℝ, h i ∂(stdGaussianPi L) = 0 := fun i ↦ by
    have hcomp : ∫ h : Fin L → ℝ, h i ∂(stdGaussianPi L) = ∫ x : ℝ, x ∂gaussianReal 0 1 :=
      (hasLaw_coord_stdGaussianPi L i).integral_comp measurable_id.aestronglyMeasurable
    rw [hcomp]; simp
  have hm2 : ∀ i : Fin L, ∫ h : Fin L → ℝ, (h i) ^ 2 ∂(stdGaussianPi L) = 1 := fun i ↦ by
    have hcomp : ∫ h : Fin L → ℝ, (h i) ^ 2 ∂(stdGaussianPi L) =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
      (hasLaw_coord_stdGaussianPi L i).integral_comp
        (measurable_id.pow_const 2).aestronglyMeasurable
    rw [hcomp]
    simpa using TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)
  have hm_prod : ∀ i j : Fin L, i ≠ j →
      ∫ h : Fin L → ℝ, h i * h j ∂(stdGaussianPi L) = 0 := fun i j hij ↦ by
    have hmul := (hind.indepFun hij).integral_mul_eq_mul_integral
      (hint1 i).aestronglyMeasurable (hint1 j).aestronglyMeasurable
    change ∫ h, h i * h j ∂(stdGaussianPi L) =
      (∫ h, h i ∂(stdGaussianPi L)) * (∫ h, h j ∂(stdGaussianPi L)) at hmul
    rw [hmul, hm1 i, zero_mul]
  have hi_term : ∀ i j : Fin L,
      Integrable (fun h : Fin L → ℝ ↦ (a i * a j) * (h i * h j)) (stdGaussianPi L) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa only [← sq] using (hint2 i).const_mul (a i * a i)
    · exact (hint_prod i j hij).const_mul (a i * a j)
  have hi_row : ∀ i : Fin L,
      Integrable (fun h : Fin L → ℝ ↦ ∑ j : Fin L, (a i * a j) * (h i * h j))
        (stdGaussianPi L) := fun i ↦ integrable_finsetSum _ fun j _ ↦ hi_term i j
  have hexpand : ∀ h : Fin L → ℝ, (A + ∑ i : Fin L, a i * h i) ^ 2 =
      A ^ 2 + (∑ i : Fin L, (2 * A * a i) * h i) +
        (∑ i : Fin L, ∑ j : Fin L, (a i * a j) * (h i * h j)) := by
    intro h
    have hsq : (∑ i : Fin L, a i * h i) ^ 2 =
        ∑ i : Fin L, ∑ j : Fin L, (a i * a j) * (h i * h j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcross : 2 * A * (∑ i : Fin L, a i * h i) = ∑ i : Fin L, (2 * A * a i) * h i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc (A + ∑ i : Fin L, a i * h i) ^ 2
        = A ^ 2 + 2 * A * (∑ i : Fin L, a i * h i) + (∑ i : Fin L, a i * h i) ^ 2 := by ring
      _ = _ := by rw [hcross, hsq]
  simp_rw [hexpand]
  have hiA : Integrable (fun _ : Fin L → ℝ ↦ A ^ 2) (stdGaussianPi L) := integrable_const _
  have hiLin : Integrable (fun h : Fin L → ℝ ↦ ∑ i : Fin L, (2 * A * a i) * h i)
      (stdGaussianPi L) := integrable_finsetSum _ fun i _ ↦ (hint1 i).const_mul _
  have hadd1 := integral_add (hiA.add hiLin) (integrable_finsetSum Finset.univ fun i _ ↦ hi_row i)
  have hadd2 := integral_add hiA hiLin
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2]
  have hlin0 : ∫ h : Fin L → ℝ, ∑ i : Fin L, (2 * A * a i) * h i ∂(stdGaussianPi L) = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hint1 i).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hm1 i, mul_zero]
  have hquad_eq : ∫ h : Fin L → ℝ, ∑ i : Fin L, ∑ j : Fin L, (a i * a j) * (h i * h j)
      ∂(stdGaussianPi L) = ∑ i : Fin L, (a i) ^ 2 := by
    rw [integral_finsetSum _ fun i _ ↦ hi_row i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi_term i j, Finset.sum_eq_single i]
    · rw [integral_const_mul, show (fun h : Fin L → ℝ ↦ h i * h i) = fun h ↦ (h i) ^ 2 from
        funext fun h ↦ (sq _).symm, hm2 i, mul_one, ← sq]
    · intro j _ hji; rw [integral_const_mul, hm_prod i j hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul, hlin0, add_zero, hquad_eq]

private lemma integral_affine_noise_sq_prod {L : ℕ} [NeZero L] (β : ℝ) (v : Fin L → ℝ)
    (θ ρ s : ℝ) :
    ∫ p : (Fin L → ℝ) × (Fin L → ℝ),
      (θ * s * informativeMass1D L β v θ ρ p.1 +
        ∑ i : Fin L, softmaxWeight1D L β v θ ρ p.1 i * p.2 i) ^ 2
      ∂((stdGaussianPi L).prod (stdGaussianPi L)) =
      (θ * s) ^ 2 * ∫ g, (informativeMass1D L β v θ ρ g) ^ 2 ∂(stdGaussianPi L) +
        reducedAttentionNormSqMean L β v θ ρ := by
  have : IsProbabilityMeasure (stdGaussianPi L) := isProbabilityMeasure_stdGaussianPi L
  rw [integral_prod _ (integrable_affine_noise_sq β v θ ρ s)]
  have hinner : ∀ g : Fin L → ℝ,
      ∫ h : Fin L → ℝ,
        (θ * s * informativeMass1D L β v θ ρ g +
          ∑ i : Fin L, softmaxWeight1D L β v θ ρ g i * h i) ^ 2 ∂(stdGaussianPi L) =
      (θ * s) ^ 2 * (informativeMass1D L β v θ ρ g) ^ 2 + softmaxNormSq1D L β v θ ρ g :=
    fun g ↦ by rw [integral_affine_noise_sq_inner, softmaxNormSq1D_def]; ring
  simp_rw [hinner]
  rw [integral_add ((integrable_informativeMass1D_sq β v θ ρ).const_mul _)
    (Integrable.of_bound (continuous_softmaxNormSq1D β v θ ρ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (softmaxNormSq1D_nonneg β v θ ρ g)]
        exact softmaxNormSq1D_le_one β v θ ρ g)),
    integral_const_mul, reducedAttentionNormSqMean_def]

private lemma isStdGaussianVec_map_linearIsometryEquiv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsStdGaussianVec P (fun ω ↦ U (z ω)) := by
  by_cases hd : d = 0
  · subst hd
    have heq : (fun ω ↦ U (z ω)) = z := funext fun _ ↦ Subsingleton.elim _ _
    rwa [heq]
  · have : IsProbabilityMeasure P := (hz.1 ⟨0, Nat.pos_of_ne_zero hd⟩).isProbabilityMeasure
    have hcoord : AEMeasurable (fun ω (c : Fin d) ↦ z ω c) P :=
      aemeasurable_pi_iff.mpr fun c ↦ (hz.1 c).aemeasurable
    have hz_meas : AEMeasurable z P :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable hcoord
    have hpi : P.map (fun ω c ↦ z ω c) = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
      rw [hz.2.map_fun_eq_pi_map (fun c ↦ (hz.1 c).aemeasurable)]
      exact congrArg Measure.pi (funext fun c ↦ (hz.1 c).map_eq)
    have hmap_z : P.map z = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [show z = (WithLp.toLp 2) ∘ (fun ω c ↦ z ω c) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable
          (PiLp.continuous_toLp 2 _).measurable.aemeasurable hcoord, hpi, map_pi_eq_stdGaussian]
    have hmeasU : AEMeasurable (fun ω ↦ U (z ω)) P :=
      U.continuous.measurable.comp_aemeasurable hz_meas
    have hmapU : P.map (fun ω ↦ U (z ω)) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [show (fun ω ↦ U (z ω)) = U ∘ z from rfl,
        ← AEMeasurable.map_map_of_aemeasurable U.continuous.measurable.aemeasurable hz_meas,
        hmap_z, stdGaussian_map]
    have hmap_coords : P.map (fun ω (c : Fin d) ↦ (U (z ω)) c) =
        Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
      rw [show (fun ω (c : Fin d) ↦ (U (z ω)) c) = WithLp.ofLp ∘ (fun ω ↦ U (z ω)) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable
          (PiLp.continuous_ofLp 2 _).measurable.aemeasurable hmeasU, hmapU, ← map_pi_eq_stdGaussian,
        Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
          (PiLp.continuous_toLp 2 _).measurable]
      simp [Function.comp_def]
    have hlaw : ∀ c : Fin d, HasLaw (fun ω ↦ (U (z ω)) c) (gaussianReal 0 1) P := fun c ↦ by
      have hcm : AEMeasurable (fun ω (c' : Fin d) ↦ (U (z ω)) c') P := aemeasurable_pi_iff.mpr
        fun c' ↦ (PiLp.continuous_apply 2 _ c').measurable.comp_aemeasurable hmeasU
      refine ⟨(PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hmeasU, ?_⟩
      rw [show (fun ω ↦ (U (z ω)) c) = (fun x : Fin d → ℝ ↦ x c) ∘
          (fun ω c' ↦ (U (z ω)) c') from rfl, ← AEMeasurable.map_map_of_aemeasurable
          (measurable_pi_apply c).aemeasurable hcm, hmap_coords,
        (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) c).map_eq]
    refine ⟨hlaw, (iIndepFun_iff_map_fun_eq_pi_map fun c ↦ (hlaw c).aemeasurable).mpr ?_⟩
    rw [hmap_coords]; exact congrArg Measure.pi (funext fun c ↦ (hlaw c).map_eq.symm)

private lemma isTokenNoise_map_linearIsometryEquiv {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsTokenNoise P (fun ω i ↦ U (z ω i)) :=
  ⟨fun i ↦ isStdGaussianVec_map_linearIsometryEquiv (hz.1 i) U,
    hz.2.comp (fun _ ↦ ⇑U) fun _ ↦ U.continuous.measurable⟩

/-- Exact 1D reduction identity: for any unit vectors `ξ, q ∈ S^{d-1}` (`d ≥ 1`), the
population energy objective equals `reducedObjective1D L d β v θ ⟨q, ξ⟩`. -/
theorem populationObjective_eq_reducedObjective1D {d L : ℕ} (hd : 1 ≤ d) [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q =
      reducedObjective1D L d β v θ (inner ℝ q ξ) := by
  let c₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single c₀ 1
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (q - e₀))ᗮ
  have hUq : U q = e₀ := Submodule.reflection_sub (hq_norm.trans (by simp [e₀]))
  let ξ' : EuclideanSpace ℝ (Fin d) := U ξ
  let z' : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω i ↦ U (z ω i)
  have hz' : IsTokenNoise P z' := isTokenNoise_map_linearIsometryEquiv hz U
  have hξ'_norm : ‖ξ'‖ = 1 := by simpa [ξ'] using (U.norm_map ξ).trans hξ
  set ρ : ℝ := inner ℝ q ξ
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x e₀ = x c₀ := fun x ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single c₀]
    · simp [e₀]
    · intro c _ hc; simp [e₀, hc]
    · intro hc; exact absurd (Finset.mem_univ c₀) hc
  have hξ'_c₀ : ξ' c₀ = ρ := by
    rw [← he₀_inner, ← hUq, U.inner_map_map ξ q, real_inner_comm]
  have hnorm_isom : ∀ ω, ‖pooledOutput β q (tokenMatrix v θ ξ (z ω))‖ ^ 2 =
      ‖pooledOutput β e₀ (tokenMatrix v θ ξ' (z' ω))‖ ^ 2 := fun ω ↦ by
    have htok : tokenMatrix v θ ξ' (z' ω) = fun i ↦ U (tokenMatrix v θ ξ (z ω) i) := by
      ext i; simp [tokenMatrix_apply, ξ', z', map_add, map_smul]
    rw [htok, ← hUq]
    exact (norm_pooledOutput_map_isometry U β q (tokenMatrix v θ ξ (z ω))).symm
  let g : Ω → Fin L → ℝ := fun ω i ↦ z' ω i c₀
  have hg_law : HasLaw g (stdGaussianPi L) P := by
    rw [stdGaussianPi_def]
    exact (hz'.2.comp (fun _ u ↦ u c₀) fun _ ↦
      (PiLp.continuous_apply 2 _ c₀).measurable).hasLaw_pi fun i ↦ (hz'.1 i).1 c₀
  have hwt : ∀ ω i, attentionWeight β e₀ (tokenMatrix v θ ξ' (z' ω)) i =
      softmaxWeight1D L β v θ ρ (g ω) i := fun ω i ↦ by
    have hij : ∀ j : Fin L, inner ℝ (tokenMatrix v θ ξ' (z' ω) j) e₀ = v j * θ * ρ + g ω j := by
      intro j
      rw [inner_tokenMatrix_eq, real_inner_comm ξ' e₀, he₀_inner ξ', hξ'_c₀, he₀_inner (z' ω j)]
    simp only [attentionWeight_def, softmaxDenom_def, softmaxWeight1D_def, hij]
    exact congrArg₂ (· / ·) (congrArg Real.exp (by ring))
      (Finset.sum_congr rfl fun j _ ↦ congrArg Real.exp (by ring))
  have hcoord_sq : ∀ ω, ‖pooledOutput β e₀ (tokenMatrix v θ ξ' (z' ω))‖ ^ 2 =
      ∑ c : Fin d, (θ * ξ' c * informativeMass1D L β v θ ρ (g ω) +
        ∑ i : Fin L, softmaxWeight1D L β v θ ρ (g ω) i * z' ω i c) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    simp only [pooledOutput_def]
    have hsum : (∑ i : Fin L, attentionWeight β e₀ (tokenMatrix v θ ξ' (z' ω)) i •
        tokenMatrix v θ ξ' (z' ω) i).ofLp c =
        ∑ i : Fin L, softmaxWeight1D L β v θ ρ (g ω) i * (v i * θ * ξ' c + z' ω i c) := by
      induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha, PiLp.smul_apply,
          smul_eq_mul, hwt ω a, tokenMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hsum, informativeMass1D_def]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  let F : Fin d → Ω → ℝ := fun c ω ↦
    (θ * ξ' c * informativeMass1D L β v θ ρ (g ω) +
      ∑ i : Fin L, softmaxWeight1D L β v θ ρ (g ω) i * z' ω i c) ^ 2
  have hc0_eq : F c₀ = (fun y ↦
      (θ * ρ * informativeMass1D L β v θ ρ y + noiseWeightedSum1D L β v θ ρ y) ^ 2) ∘ g := by
    ext ω; simp only [F, Function.comp_apply, hξ'_c₀, noiseWeightedSum1D_def, g]
  have hc0_exp : (fun y : Fin L → ℝ ↦
      (θ * ρ * informativeMass1D L β v θ ρ y + noiseWeightedSum1D L β v θ ρ y) ^ 2) =
      fun y ↦ θ ^ 2 * ρ ^ 2 * (informativeMass1D L β v θ ρ y) ^ 2 +
        2 * θ * ρ * (informativeMass1D L β v θ ρ y * noiseWeightedSum1D L β v θ ρ y) +
        (noiseWeightedSum1D L β v θ ρ y) ^ 2 := by ext y; ring
  have hi1 := (integrable_informativeMass1D_sq β v θ ρ).const_mul (θ ^ 2 * ρ ^ 2)
  have hi2 := (integrable_informativeMass1D_mul_noiseWeightedSum1D β v θ ρ).const_mul (2 * θ * ρ)
  have hi3 := integrable_noiseWeightedSum1D_sq β v θ ρ
  have hc0_int_law : Integrable (fun y : Fin L → ℝ ↦
      (θ * ρ * informativeMass1D L β v θ ρ y + noiseWeightedSum1D L β v θ ρ y) ^ 2)
      (stdGaussianPi L) := hc0_exp ▸ ((hi1.add hi2).add hi3)
  have hF_int : ∀ c : Fin d, Integrable (F c) P := fun c ↦ by
    by_cases hc : c = c₀
    · subst hc; rw [hc0_eq]; exact hg_law.integrable_comp hc0_int_law
    · exact (hasLaw_two_cols_of_isTokenNoise hz' hc).integrable_comp
        (integrable_affine_noise_sq β v θ ρ (ξ' c))
  have hF_c0 : ∫ ω, F c₀ ω ∂P =
      θ ^ 2 * ρ ^ 2 * ∫ y, (informativeMass1D L β v θ ρ y) ^ 2 ∂(stdGaussianPi L) +
        2 * θ * ρ * ∫ y, informativeMass1D L β v θ ρ y *
          noiseWeightedSum1D L β v θ ρ y ∂(stdGaussianPi L) +
        ∫ y, (noiseWeightedSum1D L β v θ ρ y) ^ 2 ∂(stdGaussianPi L) := by
    have hadd1 := integral_add (hi1.add hi2) hi3
    have hadd2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hc0_eq, hg_law.integral_comp hc0_int_law.aestronglyMeasurable, hc0_exp, hadd1, hadd2,
      integral_const_mul, integral_const_mul]
  have hF_c : ∀ c : Fin d, c ≠ c₀ → ∫ ω, F c ω ∂P =
      (θ * ξ' c) ^ 2 * ∫ y, (informativeMass1D L β v θ ρ y) ^ 2 ∂(stdGaussianPi L) +
        reducedAttentionNormSqMean L β v θ ρ := fun c hc ↦
    ((hasLaw_two_cols_of_isTokenNoise hz' hc).integral_comp
      (integrable_affine_noise_sq β v θ ρ (ξ' c)).aestronglyMeasurable).trans
      (integral_affine_noise_sq_prod β v θ ρ (ξ' c))
  have hsum_ξ' : ∑ c ∈ Finset.univ.erase c₀, (ξ' c) ^ 2 = 1 - ρ ^ 2 := by
    have htot : ∑ c : Fin d, (ξ' c) ^ 2 = 1 := by
      have hsq : ‖ξ'‖ ^ 2 = 1 := by rw [hξ'_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    rw [← Finset.add_sum_erase Finset.univ (fun c : Fin d ↦ (ξ' c) ^ 2) (Finset.mem_univ c₀),
      hξ'_c₀] at htot; linarith
  have hcard_erase : ((Finset.univ.erase c₀ : Finset (Fin d)).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hd, Nat.cast_one]
  rw [populationObjective_def]
  simp_rw [hnorm_isom, hcoord_sq]
  change ∫ ω, (∑ c : Fin d, F c ω) ∂P = reducedObjective1D L d β v θ ρ
  rw [integral_finsetSum _ fun c _ ↦ hF_int c,
    ← Finset.add_sum_erase Finset.univ (fun c : Fin d ↦ ∫ ω, F c ω ∂P) (Finset.mem_univ c₀),
    Finset.sum_congr rfl fun c hc ↦ hF_c c (Finset.ne_of_mem_erase hc), hF_c0,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase,
    show ∑ c ∈ Finset.univ.erase c₀,
        (θ * ξ' c) ^ 2 * ∫ y, (informativeMass1D L β v θ ρ y) ^ 2 ∂(stdGaussianPi L) =
      θ ^ 2 * (1 - ρ ^ 2) * ∫ y, (informativeMass1D L β v θ ρ y) ^ 2 ∂(stdGaussianPi L) from by
      rw [← Finset.sum_mul, show ∑ c ∈ Finset.univ.erase c₀, (θ * ξ' c) ^ 2 =
        θ ^ 2 * ∑ c ∈ Finset.univ.erase c₀, (ξ' c) ^ 2 from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring, hsum_ξ'],
    reducedObjective1D_def]
  ring

end PopulationReduction

end Papers.arxiv_2606_22406
