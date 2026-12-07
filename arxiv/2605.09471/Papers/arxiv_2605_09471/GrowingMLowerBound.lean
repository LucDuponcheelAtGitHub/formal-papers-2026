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

public import PaperLib.InformationTheory.KullbackLeibler.GaussianMixture
public import Papers.arxiv_2605_09471.ModelSelection
public import Papers.arxiv_2605_09471.Setup

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MetricAssouad
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import PaperLib.Statistics.HighDimensional.SpherePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2605_09471.OracleRate
import Papers.arxiv_2605_09471.OrderedBias

/-!
# Growing-m Rademacher Two-Cluster Mixture and Binomial Oracle Bounds

Formalizes the Rademacher two-cluster KL bound and exact binomial inverse-sample-size oracle
expectation bounds used in Section 3.2.1
(`JMLR-sections/adapt-temp.tex`, lines 533–746) and Appendix C.2
(`JMLR-supp/supp-sec-3.tex`, lines 332–758) under standard Lean
axioms:

1. **Rademacher two-cluster mixture**:
   `rademacherTwoClusterMixture`, `rademacherTwoClusterMixture_def`,
   `instIsProbabilityMeasureRademacherTwoClusterMixture`, `rademacherRefGaussian`,
   `rademacherRefGaussian_def`, `instIsProbabilityMeasureRademacherRefGaussian`,
   `rademacherSignLaw`, `rademacherSignLaw_def`, `rademacherSignLaw_apply`,
   `instIsProbabilityMeasureRademacherSignLaw`,
   `rademacherBiasVec`, `rademacherBiasVec_def`, `rademacherBiasVec_apply`,
   `rademacherBiasVec_mem_unitCubeBiasClass`, `rademacherTwoClusterMixture_eq_average`,
   `lintegral_rademacherTwoClusterMixture`, `targetMean_rademacherSignLaw`,
   `rademacherSignLaw_mem_transferClass`, `rademacherSignLaw_mem_uniformBiasBall`, and
   `klDiv_rademacherTwoClusterMixture_le`.
2. **Exact binomial inverse-sample-size bound**:
   `rademacherAlignedCount`, `rademacherAlignedCount_def`, `rademacherAlignedCount_apply`,
   `sum_rademacherAlignedCount_inv_add_one_le`, `avg_rademacher_inv_sampleSize_le`, and
   `avg_oracleRate_rademacherBiasVec_le`.

See `Papers.arxiv_2605_09471.GrowingMLowerBoundBounds` for the general-$m$ minimax adaptation
lower bounds, transfer-regime and equal-sample
corollaries, regime implications, minor source discrepancy counterexamples,
and the `d = 6, m = 12` Gaussian non-vacuity witness.

## Source correspondence

- `JMLR-sections/adapt-temp.tex` (`arXiv:2605.09471v1`):
  - Uniform-bias remark (`adapt-temp.tex:710-713`): `rademacherSignLaw_mem_uniformBiasBall`.
- `JMLR-supp/supp-sec-3.tex` (`arXiv:2605.09471v1`):
  - Lemma 31: `klDiv_rademacherTwoClusterMixture_le`.
  - Binomial oracle rate expectation (`supp-sec-3.tex:416-443`): `rademacherAlignedCount`,
    `sum_rademacherAlignedCount_inv_add_one_le`, `avg_rademacher_inv_sampleSize_le`,
    `avg_oracleRate_rademacherBiasVec_le`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Rademacher Two-Cluster Mixture and KL Bound -/

section RademacherMixture

private lemma isProbabilityMeasure_fin_cases {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (μ : Fin m → Measure α) [h₀ : IsProbabilityMeasure μ₀]
    [h : ∀ k, IsProbabilityMeasure (μ k)] :
    ∀ k : Fin (m + 1), IsProbabilityMeasure (Fin.cases μ₀ μ k) := fun k ↦ by
  cases k using Fin.cases with
  | zero => simpa only [Fin.cases_zero] using h₀
  | succ j => simpa only [Fin.cases_succ] using h j

/-- Rademacher two-cluster Gaussian mixture law: target coordinate `0` has law
`N(α v, (τ² / n₀) I_d)`, and each source coordinate `k.succ` has symmetric mixture law
`symmGaussianMixture (α v) ((τ² / n_src) I_d)`. -/
def rademacherTwoClusterMixture (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (Fin.cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      symmGaussianMixture (α • v) ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))))

lemma rademacherTwoClusterMixture_def (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) :
    rademacherTwoClusterMixture d m α v n₀ n_src τ =
      Measure.pi (Fin.cases
        (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (fun _ : Fin m ↦
          symmGaussianMixture (α • v)
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by rfl

instance instIsProbabilityMeasureRademacherTwoClusterMixture (d m : ℕ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (n₀ n_src : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (rademacherTwoClusterMixture d m α v n₀ n_src τ) := by
  have hprob := isProbabilityMeasure_fin_cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      symmGaussianMixture (α • v) ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [rademacherTwoClusterMixture_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Centered Gaussian reference product law `N(0, (τ² / n₀) I_d) ⊗ N(0, (τ² / n_src) I_d)^⊗m`
used in the Fano argument of Lemma 31. -/
def rademacherRefGaussian (d m n₀ n_src : ℕ) (τ : ℝ) :
    Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (Fin.cases
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))))

lemma rademacherRefGaussian_def (d m n₀ n_src : ℕ) (τ : ℝ) :
    rademacherRefGaussian d m n₀ n_src τ =
      Measure.pi (Fin.cases
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (fun _ : Fin m ↦
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by rfl

instance instIsProbabilityMeasureRademacherRefGaussian (d m n₀ n_src : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (rademacherRefGaussian d m n₀ n_src τ) := by
  have hprob := isProbabilityMeasure_fin_cases
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [rademacherRefGaussian_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Realization of the Rademacher sign-indexed Gaussian product law `P_{v, ξ}`: target mean
`α v` and source mean `(if ξ k then 1 else -1) • (α v)`. -/
def rademacherSignLaw (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) (ξ : Fin m → Bool) :
    Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (Fin.cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun k : Fin m ↦
      multivariateGaussian ((if ξ k then (1 : ℝ) else -1) • (α • v))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))))

lemma rademacherSignLaw_def (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) :
    rademacherSignLaw d m α v n₀ n_src τ = fun ξ ↦
      Measure.pi (Fin.cases
        (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (fun k : Fin m ↦
          multivariateGaussian ((if ξ k then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by rfl

@[simp, grind =]
theorem rademacherSignLaw_apply (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) (ξ : Fin m → Bool) :
    rademacherSignLaw d m α v n₀ n_src τ ξ =
      Measure.pi (Fin.cases
        (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (fun k : Fin m ↦
          multivariateGaussian ((if ξ k then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by rfl

instance instIsProbabilityMeasureRademacherSignLaw (d m : ℕ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (n₀ n_src : ℕ) (τ : ℝ) (ξ : Fin m → Bool) :
    IsProbabilityMeasure (rademacherSignLaw d m α v n₀ n_src τ ξ) := by
  have hprob := isProbabilityMeasure_fin_cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun j : Fin m ↦
      multivariateGaussian ((if ξ j then (1 : ℝ) else -1) • (α • v))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [rademacherSignLaw_apply]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Bias configuration vector `h(ξ)_k = 0` when `ξ_k = true` and `2 |α|` when `ξ_k = false`. -/
def rademacherBiasVec {m : ℕ} (α : ℝ) (ξ : Fin m → Bool) (k : Fin m) : ℝ :=
  if ξ k then 0 else 2 * |α|

lemma rademacherBiasVec_def {m : ℕ} (α : ℝ) (ξ : Fin m → Bool) :
    rademacherBiasVec α ξ = fun k ↦ if ξ k then 0 else 2 * |α| := by rfl

@[simp, grind =]
theorem rademacherBiasVec_apply {m : ℕ} (α : ℝ) (ξ : Fin m → Bool) (k : Fin m) :
    rademacherBiasVec α ξ k = if ξ k then 0 else 2 * |α| := by rfl

/-- When `2 * |α| ≤ 1`, `rademacherBiasVec α ξ` belongs to `unitCubeBiasClass m`. -/
theorem rademacherBiasVec_mem_unitCubeBiasClass {m : ℕ} {α : ℝ} (hα : 2 * |α| ≤ 1)
    (ξ : Fin m → Bool) : rademacherBiasVec α ξ ∈ unitCubeBiasClass m := by
  rw [mem_unitCubeBiasClass_iff]
  intro k
  rw [rademacherBiasVec_apply]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by positivity, hα⟩

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Equal-weight finite-mixture identity expressing `rademacherTwoClusterMixture` as the uniform
average of `rademacherSignLaw ... ξ` over `ξ : Fin m → Bool`. -/
theorem rademacherTwoClusterMixture_eq_average (d m : ℕ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (n₀ n_src : ℕ) (τ : ℝ) :
    rademacherTwoClusterMixture d m α v n₀ n_src τ =
      ((2 : ℝ≥0∞) ^ m)⁻¹ • ∑ ξ : Fin m → Bool, rademacherSignLaw d m α v n₀ n_src τ ξ := by
  have hprob₀ := isProbabilityMeasure_fin_cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      symmGaussianMixture (α • v) ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  have hprob : ∀ ξ : Fin m → Bool, ∀ k : Fin (m + 1), IsProbabilityMeasure (Fin.cases
      (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (fun j : Fin m ↦
        multivariateGaussian ((if ξ j then (1 : ℝ) else -1) • (α • v))
          ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      k) := fun ξ ↦ isProbabilityMeasure_fin_cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun j : Fin m ↦
      multivariateGaussian ((if ξ j then (1 : ℝ) else -1) • (α • v))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [rademacherTwoClusterMixture_def]
  refine Measure.pi_eq fun s _ ↦ ?_
  have hmix : ∀ k : Fin m,
      symmGaussianMixture (α • v) ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
          (s k.succ) =
        (2 : ℝ≥0∞)⁻¹ *
          ∑ b : Bool,
            multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
              ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ) := by
    intro k
    rw [symmGaussianMixture_def, add_apply, smul_apply, smul_apply, Fintype.sum_bool,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    have hcoe : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [hcoe]
    simp only [↓reduceIte, one_smul, Bool.false_eq_true, neg_one_smul]
    rw [← mul_add]
  rw [smul_apply, measure_finset_sum_apply, smul_eq_mul]
  have hsum : ∑ ξ : Fin m → Bool, rademacherSignLaw d m α v n₀ n_src τ ξ (Set.univ.pi s) =
      (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
          (s 0)) *
        ∑ ξ : Fin m → Bool, ∏ k : Fin m,
          multivariateGaussian ((if ξ k then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [rademacherSignLaw_apply, Measure.pi_pi, Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
  let g : Fin m → Bool → ℝ≥0∞ := fun k b ↦
    multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
      ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ)
  rw [hsum, (Fintype.prod_sum g).symm]
  have hmul_prod : (2 : ℝ≥0∞) ^ m *
      ∏ k : Fin m, (2 : ℝ≥0∞)⁻¹ *
        ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ) =
      ∏ k : Fin m,
        ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, hmix]
  have h2pow : ((2 : ℝ≥0∞) ^ m)⁻¹ * ((2 : ℝ≥0∞) ^ m *
      ∏ k : Fin m, (2 : ℝ≥0∞)⁻¹ *
        ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ)) =
      ∏ k : Fin m, (2 : ℝ≥0∞)⁻¹ *
        ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)),
      one_mul]
  calc ((2 : ℝ≥0∞) ^ m)⁻¹ * (multivariateGaussian (α • v)
          ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s 0) *
        ∏ k : Fin m, ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ))
      = multivariateGaussian (α • v)
          ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s 0) *
        (((2 : ℝ≥0∞) ^ m)⁻¹ * ∏ k : Fin m, ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ)) := by ring
    _ = multivariateGaussian (α • v)
          ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s 0) *
        ∏ k : Fin m, (2 : ℝ≥0∞)⁻¹ * ∑ b : Bool,
          multivariateGaussian ((if b then (1 : ℝ) else -1) • (α • v))
            ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (s k.succ) := by
        rw [← hmul_prod, h2pow]

/-- Finite-mixture Lebesgue integral identity for `rademacherTwoClusterMixture`. -/
theorem lintegral_rademacherTwoClusterMixture {d m : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} {n₀ n_src : ℕ} {τ : ℝ}
    (f : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂rademacherTwoClusterMixture d m α v n₀ n_src τ =
      ((2 : ℝ≥0∞) ^ m)⁻¹ *
        ∑ ξ : Fin m → Bool, ∫⁻ ω, f ω ∂rademacherSignLaw d m α v n₀ n_src τ ξ := by
  rw [rademacherTwoClusterMixture_eq_average, lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hsum : ∀ (s : Finset (Fin m → Bool))
      (μ : (Fin m → Bool) → Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))),
      ∫⁻ ω, f ω ∂(∑ ξ ∈ s, μ ξ) = ∑ ξ ∈ s, ∫⁻ ω, f ω ∂(μ ξ) := by
    intro s μ
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]
  exact hsum Finset.univ (rademacherSignLaw d m α v n₀ n_src τ)

private def rademacherMeanTuple {d m : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → Bool) : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases (α • v) (fun k : Fin m ↦ (if ξ k then (1 : ℝ) else -1) • (α • v))

private lemma rademacherSignLaw_eq_pi (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) (ξ : Fin m → Bool) :
    rademacherSignLaw d m α v n₀ n_src τ ξ =
      Measure.pi (fun k : Fin (m + 1) ↦
        multivariateGaussian (rademacherMeanTuple α v ξ k)
          ((τ ^ 2 / ((Fin.cases n₀ (fun _ : Fin m ↦ n_src) k : ℕ) : ℝ)) •
            (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [rademacherSignLaw_apply]
  congr 1
  ext1 k
  cases k using Fin.cases with
  | zero => simp [rademacherMeanTuple]
  | succ j => simp [rademacherMeanTuple]

/-- Target mean of `rademacherSignLaw d m α v n₀ n_src τ ξ` equals `α • v`. -/
theorem targetMean_rademacherSignLaw (d m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (n₀ n_src : ℕ) (τ : ℝ) (ξ : Fin m → Bool) :
    targetMean (rademacherSignLaw d m α v n₀ n_src τ ξ) = α • v := by
  rw [targetMean_def, rademacherSignLaw_eq_pi]
  let θ := rademacherMeanTuple α v ξ
  let S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    (τ ^ 2 / ((Fin.cases n₀ (fun _ : Fin m ↦ n_src) k : ℕ) : ℝ)) •
      (1 : Matrix (Fin d) (Fin d) ℝ)
  have hmp := measurePreserving_eval (fun k ↦ multivariateGaussian (θ k) (S k)) 0
  have heq : (∫ ω, ω 0 ∂Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) =
      ∫ x, x ∂(Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)).map (Function.eval 0) :=
    (integral_map (μ := Measure.pi fun k ↦ multivariateGaussian (θ k) (S k))
      (φ := Function.eval 0) (f := id)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
  rw [heq, hmp.map_eq, integral_id_multivariateGaussian]
  simp [θ, rademacherMeanTuple]

/-- Each realization `rademacherSignLaw d m α v n₀ n_src τ ξ` belongs to
`transferClass d m (rademacherBiasVec α ξ) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ` whenever
`‖v‖ ≤ 1`, `1 ≤ n₀`, `1 ≤ n_src`, `0 < τ`, and `1 / 2 ≤ Cτ`. -/
theorem rademacherSignLaw_mem_transferClass {d m n₀ n_src : ℕ} (α : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src)
    {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) (ξ : Fin m → Bool) :
    rademacherSignLaw d m α v n₀ n_src τ ξ ∈
      transferClass d m (rademacherBiasVec α ξ) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ := by
  rw [rademacherSignLaw_eq_pi]
  refine multivariateGaussian_pi_mem_transferClass ?_ hτ hCτ (Fin.cases hn₀ (fun _ ↦ hn_src))
  rw [mem_biasBall_iff]
  intro k
  simp only [rademacherMeanTuple, Fin.cases_zero, Fin.cases_succ, rademacherBiasVec_apply]
  cases hk : ξ k
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul]
    rw [show -(α • v) - α • v = (-2 * α) • v by module, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos zero_lt_two]
    exact mul_le_of_le_one_right (by positivity) hv
  · simp

/-- Uniform-bias remark (`adapt-temp.tex:710-713`): the mean tuple of `rademacherSignLaw` lies in
`uniformBiasBall d m h {k | ξ k = true}` for any `h ≥ 0`, and when `‖v‖ ≤ 1` and `2 * |α| ≤ 1`,
`rademacherSignLaw` also belongs to `transferClass` under the uniform-bias envelope
`fun k ↦ if ξ k = true then h else 1`. -/
theorem rademacherSignLaw_mem_uniformBiasBall {d m n₀ n_src : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src)
    {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) (hα : 2 * |α| ≤ 1)
    {h : ℝ} (hh : 0 ≤ h) (ξ : Fin m → Bool) :
    (fun k ↦ ∫ ω, ω k ∂rademacherSignLaw d m α v n₀ n_src τ ξ) ∈
        uniformBiasBall d m h {k | ξ k = true} ∧
      rademacherSignLaw d m α v n₀ n_src τ ξ ∈
        transferClass d m (fun k ↦ if ξ k = true then h else 1)
          (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
  have hP := rademacherSignLaw_mem_transferClass α hv hn₀ hn_src hτ hCτ ξ
  have hmono : transferClass d m (rademacherBiasVec α ξ)
        (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ ⊆
      transferClass d m (fun k ↦ if ξ k = true then h else 1)
        (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ Cτ := by
    refine transferClass_mono_bias fun k ↦ ?_
    rw [rademacherBiasVec_apply]
    split_ifs
    · exact hh
    · exact hα
  refine ⟨?_, hmono hP⟩
  rw [mem_uniformBiasBall_iff]
  intro k hk
  have hball := (mem_biasBall_iff _ _ _ _).mp (integral_mem_biasBall_of_mem_transferClass hP) k
  have hk' : rademacherBiasVec α ξ k = 0 := by
    simp [rademacherBiasVec_apply, Set.mem_ofPred_eq.mp hk]
  rw [hk'] at hball
  exact hball.trans hh

private lemma posDef_const_smul_one_gm {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma inv_const_smul_one_gm {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Rademacher two-cluster KL upper bound**:
when `‖v‖ = 1`, `1 ≤ n₀`, `1 ≤ n_src`, `0 < τ`, and `n_src * α² ≤ τ²`,
`klDiv (rademacherTwoClusterMixture ...) (rademacherRefGaussian ...) ≤`
`ENNReal.ofReal (n₀ * α² / (2 * τ²) + m * (n_src * α² / τ²)²)`. -/
theorem klDiv_rademacherTwoClusterMixture_le {d m n₀ n_src : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src)
    {τ : ℝ} (hτ : 0 < τ) (hα : (n_src : ℝ) * α ^ 2 ≤ τ ^ 2) :
    klDiv (rademacherTwoClusterMixture d m α v n₀ n_src τ)
        (rademacherRefGaussian d m n₀ n_src τ) ≤
      ENNReal.ofReal ((n₀ : ℝ) * α ^ 2 / (2 * τ ^ 2) +
        (m : ℝ) * ((n_src : ℝ) * α ^ 2 / τ ^ 2) ^ 2) := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hnsrc_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hv₀_pos : 0 < τ ^ 2 / (n₀ : ℝ) := div_pos (sq_pos_of_pos hτ) hn₀_pos
  have hv₁_pos : 0 < τ ^ 2 / (n_src : ℝ) := div_pos (sq_pos_of_pos hτ) hnsrc_pos
  have hprob₁ := isProbabilityMeasure_fin_cases
    (multivariateGaussian (α • v) ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      symmGaussianMixture (α • v) ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  have hprob₂ := isProbabilityMeasure_fin_cases
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (fun _ : Fin m ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [rademacherTwoClusterMixture_def, rademacherRefGaussian_def, klDiv_pi_eq_sum,
    Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  have hS₀ : ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    posDef_const_smul_one_gm hv₀_pos
  have h0_eq : klDiv (multivariateGaussian (α • v)
        ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal ((n₀ : ℝ) * α ^ 2 / (2 * τ ^ 2)) := by
    rw [klDiv_multivariateGaussian_same_cov _ _ hS₀]
    congr 1
    rw [inv_const_smul_one_gm hv₀_pos.ne', map_smul, LinearMap.smul_apply,
      Matrix.toLpLin_one 2, LinearMap.id_apply, zero_sub, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, hv, mul_one,
      sq_abs, inv_div]
    ring
  have hnorm_αv : ‖α • v‖ ^ 2 = α ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
  have hμv : ‖α • v‖ ^ 2 ≤ τ ^ 2 / (n_src : ℝ) := by
    rw [hnorm_αv, le_div_iff₀ hnsrc_pos]; linarith
  have hsrc_le : klDiv (symmGaussianMixture (α • v)
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal (((n_src : ℝ) * α ^ 2 / τ ^ 2) ^ 2) := by
    refine (klDiv_symmGaussianMixture_smul_one_le_sq (α • v) hv₁_pos hμv).trans_eq ?_
    congr 2
    rw [hnorm_αv]
    field_simp [hnsrc_pos.ne', hτ.ne']
  have hsum_le : ∑ _k : Fin m, klDiv (symmGaussianMixture (α • v)
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((τ ^ 2 / (n_src : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal ((m : ℝ) * ((n_src : ℝ) * α ^ 2 / τ ^ 2) ^ 2) := by
    refine (Finset.sum_le_sum fun _ _ ↦ hsrc_le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  rw [h0_eq]
  refine (add_le_add le_rfl hsum_le).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end RademacherMixture

/-! ### 2. Exact Binomial Inverse-Sample-Size Bound and Average Oracle Rate -/

section BinomialOracleBound

/-- Number of source indices aligned with the target under Rademacher signs `ξ : Fin m → Bool`. -/
def rademacherAlignedCount {m : ℕ} (ξ : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ ξ k = true).card

lemma rademacherAlignedCount_def {m : ℕ} :
    (rademacherAlignedCount (m := m)) = fun ξ ↦
      (Finset.univ.filter fun k : Fin m ↦ ξ k = true).card := by rfl

@[simp, grind =]
theorem rademacherAlignedCount_apply {m : ℕ} (ξ : Fin m → Bool) :
    rademacherAlignedCount ξ = (Finset.univ.filter fun k : Fin m ↦ ξ k = true).card := by rfl

private lemma rademacherAlignedCount_le {m : ℕ} (ξ : Fin m → Bool) :
    rademacherAlignedCount ξ ≤ m := by
  rw [rademacherAlignedCount_apply]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma rademacherAlignedCount_eq_zero_iff {m : ℕ} (ξ : Fin m → Bool) :
    rademacherAlignedCount ξ = 0 ↔ ξ = fun _ ↦ false := by
  rw [rademacherAlignedCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; ext k
    have hk := h (Finset.mem_univ k)
    cases hxk : ξ k <;> simp_all
  · rintro rfl k _; simp

private lemma sum_rademacherAlignedCount_eq_sum_range {m : ℕ} (g : ℕ → ℝ) :
    ∑ ξ : Fin m → Bool, g (rademacherAlignedCount ξ) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * g k := by
  let toS : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun ξ ↦ Finset.univ.filter fun k ↦ ξ k = true
      invFun := fun s k ↦ decide (k ∈ s)
      left_inv := fun ξ ↦ by ext k; simp
      right_inv := fun s ↦ by ext k; simp }
  have h1 : ∑ ξ : Fin m → Bool, g (rademacherAlignedCount ξ) =
      ∑ s : Finset (Fin m), g s.card := by
    refine Fintype.sum_equiv toS _ _ fun ξ ↦ rfl
  rw [h1]
  have hmap : ∀ s ∈ (Finset.univ : Finset (Finset (Fin m))), s.card ∈ Finset.range (m + 1) :=
    fun s _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m)))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun s ↦ s.card = k) =
      (Finset.univ : Finset (Fin m)).powersetCard k := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const,
    hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact binomial identity/bound:
`∑ ξ : Fin m → Bool, (1 / ((rademacherAlignedCount ξ : ℝ) + 1)) ≤ 2 ^ (m + 1) / (m + 1)`. -/
theorem sum_rademacherAlignedCount_inv_add_one_le (m : ℕ) :
    ∑ ξ : Fin m → Bool, (1 : ℝ) / ((rademacherAlignedCount ξ : ℝ) + 1) ≤
      (2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [sum_rademacherAlignedCount_eq_sum_range (fun k ↦ (1 : ℝ) / ((k : ℝ) + 1))]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * (1 / ((k : ℝ) + 1)) =
        (Nat.choose (m + 1) (k + 1) : ℝ) / ((m : ℝ) + 1) := fun k _ ↦ by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hchoose : (m + 1) * Nat.choose m k = Nat.choose (m + 1) (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq m k
    have hchoose_r : ((m : ℝ) + 1) * (Nat.choose m k : ℝ) =
        (Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hchoose
    rw [mul_one_div, div_eq_div_iff hk1_pos.ne' hm1_pos.ne']
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hm1_pos.le
  have hsucc : ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) (k + 1) : ℝ)) +
        (Nat.choose (m + 1) 0 : ℝ) :=
    Finset.sum_range_succ' (fun j ↦ (Nat.choose (m + 1) j : ℝ)) (m + 1)
  have hshift : ∑ k ∈ Finset.range (m + 1), (Nat.choose (m + 1) (k + 1) : ℝ) ≤
      ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (m + 1) 0)]
  refine hshift.trans_eq ?_
  exact_mod_cast Nat.sum_range_choose (m + 1)

/-- Exact binomial expectation bound on `(n₀ + K(ξ) * n_src)⁻¹` over Rademacher signs
`ξ : Fin m → Bool` (without Hoeffding concentration):
`2⁻ᵐ * ∑ ξ, 1 / (n₀ + K(ξ) * n_src) ≤ 2⁻ᵐ / n₀ + 4 / (n₀ + m * n_src)`. -/
theorem avg_rademacher_inv_sampleSize_le {m n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀) :
    ((2 : ℝ) ^ m)⁻¹ *
        ∑ ξ : Fin m → Bool, (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) ≤
      (2 : ℝ)⁻¹ ^ m / (n₀ : ℝ) + 4 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hden_pos : ∀ ξ : Fin m → Bool,
      0 < (n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ) := fun ξ ↦ by positivity
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by positivity
  let S₀ : Finset (Fin m → Bool) := Finset.univ.filter fun ξ ↦ rademacherAlignedCount ξ = 0
  have hsplit : ∑ ξ : Fin m → Bool,
        (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) =
      (∑ ξ ∈ S₀, (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ))) +
        ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → Bool ↦ rademacherAlignedCount ξ ≠ 0),
          (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) := by
    simpa only [S₀] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ξ : Fin m → Bool ↦ rademacherAlignedCount ξ = 0)
      (fun ξ ↦ (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)))).symm
  have hS₀_eq : S₀ = {fun _ ↦ false} := by
    ext ξ
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and,
      rademacherAlignedCount_eq_zero_iff, Finset.mem_singleton]
  have hzero_term : ∑ ξ ∈ S₀,
        (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) =
      1 / (n₀ : ℝ) := by
    rw [hS₀_eq, Finset.sum_singleton, (rademacherAlignedCount_eq_zero_iff _).mpr rfl]
    simp
  have hpos_term : ∀ ξ ∈ Finset.univ.filter (fun ξ : Fin m → Bool ↦ rademacherAlignedCount ξ ≠ 0),
      (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) ≤
        (2 * ((m : ℝ) + 1) / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) *
          (1 / ((rademacherAlignedCount ξ : ℝ) + 1)) := by
    intro ξ hξ
    have hk_ge1 : 1 ≤ rademacherAlignedCount ξ := Nat.pos_of_ne_zero (Finset.mem_filter.mp hξ).2
    have hk_le_m : rademacherAlignedCount ξ ≤ m := rademacherAlignedCount_le ξ
    have hk_ge1_r : (1 : ℝ) ≤ (rademacherAlignedCount ξ : ℝ) := by exact_mod_cast hk_ge1
    have hk_le_m_r : (rademacherAlignedCount ξ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_m
    set k : ℝ := (rademacherAlignedCount ξ : ℝ)
    have hdiff : 0 ≤ 2 * ((m : ℝ) + 1) * ((n₀ : ℝ) + k * (n_src : ℝ)) -
        (k + 1) * ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) := by
      have hid : 2 * ((m : ℝ) + 1) * ((n₀ : ℝ) + k * (n_src : ℝ)) -
            (k + 1) * ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) =
          (2 * (m : ℝ) + 1 - k) * (n₀ : ℝ) + ((k - 1) * (m : ℝ) + 2 * k) * (n_src : ℝ) := by
        ring
      rw [hid]
      have h1 : 0 ≤ 2 * (m : ℝ) + 1 - k := by linarith
      have h2 : 0 ≤ (k - 1) * (m : ℝ) + 2 * k := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk_ge1_r) (Nat.cast_nonneg (α := ℝ) m)]
      positivity
    rw [show (2 * ((m : ℝ) + 1) / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) * (1 / (k + 1)) =
        (2 * ((m : ℝ) + 1)) / ((k + 1) * ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) by
      field_simp [hN_pos.ne', (by positivity : k + 1 ≠ 0)]]
    rw [div_le_div_iff₀ (hden_pos ξ) (mul_pos (by positivity) hN_pos)]
    linarith
  have hpos_sum : ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → Bool ↦ rademacherAlignedCount ξ ≠ 0),
        (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) ≤
      (2 * ((m : ℝ) + 1) / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) *
        ((2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) := by
    refine (Finset.sum_le_sum hpos_term).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_univ_sum_of_nonneg fun ξ ↦ by positivity).trans
      (sum_rademacherAlignedCount_inv_add_one_le m)
  rw [hsplit, hzero_term, mul_add]
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  refine add_le_add ?_ ?_
  · rw [inv_pow, one_div, div_eq_mul_inv]
  · refine (mul_le_mul_of_nonneg_left hpos_sum (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp [hm1_ne, h2m_ne, hN_pos.ne']
    ring

private lemma oracleRate_rademacherBiasVec_le {d m n₀ n_src : ℕ}
    (α τ : ℝ) (ξ : Fin m → Bool) :
    oracleRate d m (rademacherBiasVec α ξ) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ ≤
      (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) := by
  let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ ξ k = true
  let S : Finset (Fin (m + 1)) := insert 0 (A.image Fin.succ)
  have hS_mem : S ∈ sourceSubsets m := by simp [S]
  have hsup : (insert 0 S).sup' (Finset.insert_nonempty 0 S)
      (padBias (rademacherBiasVec α ξ)) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_self 0 _)] at hk
      rcases Finset.mem_insert.mp hk with rfl | hkA
      · simp
      · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hkA
        simp [rademacherBiasVec_apply, (Finset.mem_filter.mp hjA).2]
    · have h0 := Finset.le_sup' (padBias (rademacherBiasVec α ξ)) (Finset.mem_insert_self 0 S)
      rwa [padBias_zero] at h0
  have hsum : ∑ k ∈ S, ((Fin.cases n₀ (fun _ : Fin m ↦ n_src) k : ℕ) : ℝ) =
      (n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ) := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq)]
    simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const, nsmul_eq_mul,
      rademacherAlignedCount_apply, A]
  refine (oracleRate_le d m (rademacherBiasVec α ξ) _ τ hS_mem).trans_eq ?_
  rw [oracleRateTerm_def, hsup, zero_pow two_ne_zero, add_zero, hsum]

/-- Expected oracle rate upper bound `2⁻ᵐ * ∑ ξ, oracleRate(h(ξ)) ≤ 5 d τ² / (n₀ + m n_src)`
whenever `2⁻ᵐ * (n₀ + m n_src) ≤ n₀`. -/
theorem avg_oracleRate_rademacherBiasVec_le {d m n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀)
    (hsmall_m : (2 : ℝ)⁻¹ ^ m * ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) ≤ (n₀ : ℝ))
    (α τ : ℝ) :
    ((2 : ℝ) ^ m)⁻¹ *
        ∑ ξ : Fin m → Bool,
          oracleRate d m (rademacherBiasVec α ξ) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ ≤
      5 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by positivity
  have hsum_le : ∑ ξ : Fin m → Bool,
        oracleRate d m (rademacherBiasVec α ξ) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ ≤
      ((d : ℝ) * τ ^ 2) * ∑ ξ : Fin m → Bool,
        (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ ↦ ?_
    exact (oracleRate_rademacherBiasVec_le α τ ξ).trans_eq (by ring)
  have hinv_le : (2 : ℝ)⁻¹ ^ m / (n₀ : ℝ) ≤ 1 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) := by
    rw [div_le_div_iff₀ hn₀_pos hN_pos, one_mul]
    exact hsmall_m
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ ξ : Fin m → Bool,
        oracleRate d m (rademacherBiasVec α ξ) (Fin.cases n₀ (fun _ : Fin m ↦ n_src)) τ
      ≤ ((d : ℝ) * τ ^ 2) * (((2 : ℝ) ^ m)⁻¹ * ∑ ξ : Fin m → Bool,
          (1 : ℝ) / ((n₀ : ℝ) + (rademacherAlignedCount ξ : ℝ) * (n_src : ℝ))) := by
        rw [← mul_assoc, mul_comm ((d : ℝ) * τ ^ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ((d : ℝ) * τ ^ 2) *
          ((2 : ℝ)⁻¹ ^ m / (n₀ : ℝ) + 4 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) :=
        mul_le_mul_of_nonneg_left (avg_rademacher_inv_sampleSize_le hn₀) (by positivity)
    _ ≤ ((d : ℝ) * τ ^ 2) *
          (1 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) + 4 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv_le le_rfl) (by positivity)
    _ = 5 * (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) := by ring

end BinomialOracleBound

end Papers.arxiv_2605_09471

end
