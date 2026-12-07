module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Fazla, Abolfazl Hashemi, "Mitigating
   Spurious Correlations with Memorization-Guided Dataset De-Biasing", arXiv:2606.02830 (v1),
   https://arxiv.org/abs/2606.02830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2606_02830.NTKDecomposition
public import Papers.arxiv_2606_02830.ProblemSetting
public import Papers.arxiv_2606_02830.SpikedDynamics

import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Heterogeneous Spiked Covariance NTK Dynamics and Gradient-Flow Realization

This module formalizes Appendix Section A.2 (`appendix/sec_a.tex`) of Fazla and Hashemi
(`arXiv:2606.02830v1`) together with a continuous-time gradient-flow non-vacuity realization:

- **Heterogeneous Spiked Model (Section A.2)**:
  `IsHetSpikedKernel` (`assum:het_spike`), `posSemidef_hetSpikedKernel`, global dataset statistics
  `hetScc`, `hetSsc`, `hetQcc`, `hetQss`, `hetQcs`, `hetCCore`, `hetCSpur` (`def:global_stats`),
  `hasDerivAt_expected_het_sublogits` (`thm:global_velocity`), `hasDerivAt_expected_het_margin` &
  `het_minority_loss_divergence_iff` (`cor:global_bias_condition`), `hetLinearizedAccel` &
  `hetLinearizedAccel_eq` (`thm:global_acceleration`), and `het_majority_deceleration` /
  `het_minority_accel_iff` / `het_relative_saturation_strength` /
  `het_relative_saturation_strength_iff` / `hetCSpur_pos_of_Ssc_Qcs_pos` /
  `exists_het_relative_saturation_counterexample` (`cor:global_accel_dynamics`).
- **Intended-Domain Realization**: `exists_homo_spiked_ode_witness`, instantiating the full
  homogeneous spiked NTK dynamics via `ODE.globalSolution` under `(gaussianReal 0 1).prod ...`
  weight initialization.

Note on linearization (Theorem 4): `hetLinearizedAccel` formalizes the paper's linearized
acceleration operator substituting `σ'(0) = 1 / 4` (Eq. (22) / `appendix/sec_a.tex:334`). In
Corollary 4 Part 1, the hypotheses `0 < hetSsc y a βs` and `0 < hetQcs y a βc βs` match
`appendix/sec_a.tex:366`; in Part 3 (`appendix/sec_a.tex:376–380`), `0 < hetCSpur y a βc βs`
is the sharp necessary-and-sufficient positivity condition (implied by `0 < S_{sc}, Q_{cs}`, and
falsified without it by `exists_het_relative_saturation_counterexample`); see `README.md`
(`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Gradient InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_02830

/-! ### 1. Heterogeneous Spiked Model (`assum:het_spike` through `cor:global_accel_dynamics`) -/

section HeterogeneousSpiked

/-- **Assumption 5 (`assum:het_spike`)**: heterogeneous rank-1 spiked NTK decomposition
`K_c(j, i) = βc_i * βc_j * y_i * y_j`, `K_s(j, i) = βs_i * βs_j * a_i * a_j` with bounded positive
sample strengths `bc ≤ βc_i ≤ Bc` and `bs ≤ βs_i ≤ Bs`. -/
def IsHetSpikedKernel {n : ℕ} (Kc Ks : Fin n → Fin n → ℝ) (y a βc βs : Fin n → ℝ)
    (bc Bc bs Bs : ℝ) : Prop :=
  0 < bc ∧ 0 < bs ∧
    (∀ i, bc ≤ βc i ∧ βc i ≤ Bc) ∧
    (∀ i, bs ≤ βs i ∧ βs i ≤ Bs) ∧
    (∀ j i, Kc j i = (βc i * βc j) * y i * y j) ∧
    (∀ j i, Ks j i = (βs i * βs j) * a i * a j)

/-- Unfolding lemma for `IsHetSpikedKernel`. -/
lemma isHetSpikedKernel_def {n : ℕ} (Kc Ks : Fin n → Fin n → ℝ) (y a βc βs : Fin n → ℝ)
    (bc Bc bs Bs : ℝ) :
    IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs =
      (0 < bc ∧ 0 < bs ∧ (∀ i, bc ≤ βc i ∧ βc i ≤ Bc) ∧
        (∀ i, bs ≤ βs i ∧ βs i ≤ Bs) ∧
        (∀ j i, Kc j i = (βc i * βc j) * y i * y j) ∧
        (∀ j i, Ks j i = (βs i * βs j) * a i * a j)) := by rfl

/-- Under `IsHetSpikedKernel`, the combined kernel matrix is positive semidefinite. -/
theorem posSemidef_hetSpikedKernel {n : ℕ} {Kc Ks : Fin n → Fin n → ℝ}
    {y a βc βs : Fin n → ℝ} {bc Bc bs Bs : ℝ}
    (hk : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs) :
    (Matrix.of fun j i ↦ Kc j i + Ks j i).PosSemidef := by
  have heq : (Matrix.of fun j i ↦ Kc j i + Ks j i) =
      twoSpikeNTK (fun i ↦ βc i * y i) (fun i ↦ βs i * a i) 1 1 := by
    ext j i
    simp [twoSpikeNTK_apply, hk.2.2.2.2.1 j i, hk.2.2.2.2.2 j i]
    ring
  rw [heq]
  exact posSemidef_twoSpikeNTK _ _ zero_le_one zero_le_one

/-- **Definition 1 (`def:global_stats`)**: global core strength `S_{cc} = ∑ i, βc i`. -/
@[expose] def hetScc {n : ℕ} (βc : Fin n → ℝ) : ℝ := ∑ i : Fin n, βc i

/-- Unfolding lemma for `hetScc`. -/
lemma hetScc_def {n : ℕ} (βc : Fin n → ℝ) :
    hetScc βc = ∑ i : Fin n, βc i := by rfl

/-- **Definition 1 (`def:global_stats`)**: global spurious-label alignment
`S_{sc} = ∑ i, βs i * a i * y i`. -/
@[expose] def hetSsc {n : ℕ} (y a βs : Fin n → ℝ) : ℝ := ∑ i : Fin n, βs i * a i * y i

/-- Unfolding lemma for `hetSsc`. -/
lemma hetSsc_def {n : ℕ} (y a βs : Fin n → ℝ) :
    hetSsc y a βs = ∑ i : Fin n, βs i * a i * y i := by rfl

/-- **Definition 1 (`def:global_stats`)**: global core squared strength `Q_{cc} = ∑ i, (βc i)^2`. -/
@[expose] def hetQcc {n : ℕ} (βc : Fin n → ℝ) : ℝ := ∑ i : Fin n, (βc i) ^ 2

/-- Unfolding lemma for `hetQcc`. -/
lemma hetQcc_def {n : ℕ} (βc : Fin n → ℝ) :
    hetQcc βc = ∑ i : Fin n, (βc i) ^ 2 := by rfl

/-- **Definition 1 (`def:global_stats`)**: global spurious squared strength
`Q_{ss} = ∑ i, (βs i)^2`. -/
@[expose] def hetQss {n : ℕ} (βs : Fin n → ℝ) : ℝ := ∑ i : Fin n, (βs i) ^ 2

/-- Unfolding lemma for `hetQss`. -/
lemma hetQss_def {n : ℕ} (βs : Fin n → ℝ) :
    hetQss βs = ∑ i : Fin n, (βs i) ^ 2 := by rfl

/-- **Definition 1 (`def:global_stats`)**: global core-spurious cross-moment
`Q_{cs} = ∑ i, βc i * βs i * a i * y i`. -/
@[expose] def hetQcs {n : ℕ} (y a βc βs : Fin n → ℝ) : ℝ := ∑ i : Fin n, βc i * βs i * a i * y i

/-- Unfolding lemma for `hetQcs`. -/
lemma hetQcs_def {n : ℕ} (y a βc βs : Fin n → ℝ) :
    hetQcs y a βc βs = ∑ i : Fin n, βc i * βs i * a i * y i := by rfl

/-- **Definition 1 (`def:global_stats`)**: global core energy
`C_{core} = S_{cc} Q_{cc} + S_{sc} Q_{cs}`. -/
@[expose] def hetCCore {n : ℕ} (y a βc βs : Fin n → ℝ) : ℝ :=
  hetScc βc * hetQcc βc + hetSsc y a βs * hetQcs y a βc βs

/-- Unfolding lemma for `hetCCore`. -/
lemma hetCCore_def {n : ℕ} (y a βc βs : Fin n → ℝ) :
    hetCCore y a βc βs = hetScc βc * hetQcc βc + hetSsc y a βs * hetQcs y a βc βs := by rfl

/-- **Definition 1 (`def:global_stats`)**: global spurious energy
`C_{spur} = S_{cc} Q_{cs} + S_{sc} Q_{ss}`. -/
@[expose] def hetCSpur {n : ℕ} (y a βc βs : Fin n → ℝ) : ℝ :=
  hetScc βc * hetQcs y a βc βs + hetSsc y a βs * hetQss βs

/-- Unfolding lemma for `hetCSpur`. -/
lemma hetCSpur_def {n : ℕ} (y a βc βs : Fin n → ℝ) :
    hetCSpur y a βc βs = hetScc βc * hetQcs y a βc βs + hetSsc y a βs * hetQss βs := by rfl

/-- Group-split formula Eq. (28): `S_{sc} = ∑_{i ∈ G₁} βs_i - ∑_{i ∈ G₂} βs_i`. -/
theorem hetSsc_eq_sub {n : ℕ} {y a : Fin n → ℝ} (hy : IsBinarySign y) (ha : IsBinarySign a)
    (βs : Fin n → ℝ) :
    hetSsc y a βs = (∑ i ∈ majorityGroup y a, βs i) - (∑ i ∈ minorityGroup y a, βs i) := by
  have hpart : hetSsc y a βs =
      (∑ i ∈ majorityGroup y a, βs i * a i * y i) +
        (∑ i ∈ minorityGroup y a, βs i * a i * y i) := by
    rw [hetSsc, ← Finset.sum_union (majorityGroup_disjoint ha),
      majorityGroup_union_minorityGroup hy ha]
  have h1 : ∑ i ∈ majorityGroup y a, βs i * a i * y i = ∑ i ∈ majorityGroup y a, βs i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(mem_majorityGroup_iff y a i).mp hi, mul_assoc, ha.mul_self i, mul_one]
  have h2 : ∑ i ∈ minorityGroup y a, βs i * a i * y i = -(∑ i ∈ minorityGroup y a, βs i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(mem_minorityGroup_iff y a i).mp hi, mul_neg, mul_assoc, ha.mul_self i, mul_one]
  rw [hpart, h1, h2, sub_eq_add_neg]

/-- Group-split formula Eq. (31): `Q_{cs} = ∑_{i ∈ G₁} βc_i βs_i - ∑_{i ∈ G₂} βc_i βs_i`. -/
theorem hetQcs_eq_sub {n : ℕ} {y a : Fin n → ℝ} (hy : IsBinarySign y) (ha : IsBinarySign a)
    (βc βs : Fin n → ℝ) :
    hetQcs y a βc βs =
      (∑ i ∈ majorityGroup y a, βc i * βs i) - (∑ i ∈ minorityGroup y a, βc i * βs i) := by
  simpa [hetQcs, hetSsc, mul_assoc] using hetSsc_eq_sub hy ha (fun i ↦ βc i * βs i)

lemma hetScc_pos {n : ℕ} (hn : 0 < n) {βc : Fin n → ℝ} (hβc : ∀ i, 0 < βc i) :
    0 < hetScc βc := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ ↦ hβc i) Finset.univ_nonempty

lemma hetQcc_pos {n : ℕ} (hn : 0 < n) {βc : Fin n → ℝ} (hβc : ∀ i, 0 < βc i) :
    0 < hetQcc βc := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hβc i)) Finset.univ_nonempty

lemma hetQss_pos {n : ℕ} (hn : 0 < n) {βs : Fin n → ℝ} (hβs : ∀ i, 0 < βs i) :
    0 < hetQss βs := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hβs i)) Finset.univ_nonempty

/-- **Theorem 3 (`thm:global_velocity`, Appendix A.2)**: initial expected subnetwork logit
velocities under the heterogeneous spiked NTK model. -/
theorem hasDerivAt_expected_het_sublogits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hc hs : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a βc βs : Fin n → ℝ) {α bc Bc bs Bs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0))
    (h_measc : ∀ k, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc k ω t) P)
    (h_meass : ∀ k, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs k ω t) P)
    (h_intc : ∀ k, Integrable (fun ω ↦ hc k ω 0) P)
    (h_ints : ∀ k, Integrable (fun ω ↦ hs k ω 0) P)
    (h_odec : ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc k ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc k i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    (h_odes : ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs k ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks k i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) :
    ∀ k : Fin n,
      HasDerivAt (fun t ↦ ∫ ω, hc k ω t ∂P) (hetScc βc / (2 * (n : ℝ)) * βc k * y k) 0 ∧
      HasDerivAt (fun t ↦ ∫ ω, hs k ω t ∂P) (hetSsc y a βs / (2 * (n : ℝ)) * βs k * a k) 0 ∧
      HasDerivAt (fun t ↦ ∫ ω, (hc k ω t + hs k ω t) ∂P)
        (hetScc βc / (2 * (n : ℝ)) * βc k * y k +
          hetSsc y a βs / (2 * (n : ℝ)) * βs k * a k) 0 := by
  intro k
  have hmeasi : ∀ i, AEStronglyMeasurable (fun ω ↦ hc i ω 0 + hs i ω 0) P := fun i ↦
    (h_intc i).aestronglyMeasurable.add (h_ints i).aestronglyMeasurable
  have hinit : ∀ i : Fin n,
      ∫ ω, logisticLossDeriv (y i) (hc i ω 0 + hs i ω 0) ∂P = -(1 / 2) * y i :=
    fun i ↦ expected_init_grad_eq P (hsym i) (y i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hdc : HasDerivAt (fun t ↦ ∫ ω, hc k ω t ∂P) (hetScc βc / (2 * (n : ℝ)) * βc k * y k) 0 := by
    refine (hasDerivAt_expectedSublogit_of_ode P (hc k)
      (fun i ω t ↦ hc i ω t + hs i ω t) (Kc k) y hr (h_measc k) hmeasi (h_intc k)
      (h_odec k)).congr_deriv ?_
    simp_rw [hinit, hkern.2.2.2.2.1 k]
    have hsum : ∑ i : Fin n, βc i * βc k * y i * y k * (-(1 / 2) * y i) =
        -(βc k * y k / 2) * ∑ i : Fin n, βc i * (y i * y i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    have hyy : ∑ i : Fin n, βc i * (y i * y i) = hetScc βc := by
      simp_rw [hdata.2.1.mul_self, mul_one]; rfl
    rw [hyy]
    field_simp [hn_pos.ne']
  have hds : HasDerivAt (fun t ↦ ∫ ω, hs k ω t ∂P)
      (hetSsc y a βs / (2 * (n : ℝ)) * βs k * a k) 0 := by
    refine (hasDerivAt_expectedSublogit_of_ode P (hs k)
      (fun i ω t ↦ hc i ω t + hs i ω t) (Ks k) y hr (h_meass k) hmeasi (h_ints k)
      (h_odes k)).congr_deriv ?_
    simp_rw [hinit, hkern.2.2.2.2.2 k]
    have hsum : ∑ i : Fin n, βs i * βs k * a i * a k * (-(1 / 2) * y i) =
        -(βs k * a k / 2) * ∑ i : Fin n, βs i * a i * y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, ← hetSsc]
    field_simp [hn_pos.ne']
  have hmeas_sum : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc k ω t + hs k ω t) P :=
    (h_measc k).and (h_meass k) |>.mono fun _ ht ↦ ht.1.add ht.2
  have hode_sum : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (fun s ↦ hc k ω s + hs k ω s)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, (Kc k i + Ks k i) *
          logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t := by
    filter_upwards [h_odec k, h_odes k] with ω hωc hωs t ht
    refine ((hωc t ht).add (hωs t ht)).congr_deriv ?_
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  have hdsum : HasDerivAt (fun t ↦ ∫ ω, (hc k ω t + hs k ω t) ∂P)
      (hetScc βc / (2 * (n : ℝ)) * βc k * y k +
        hetSsc y a βs / (2 * (n : ℝ)) * βs k * a k) 0 := by
    refine (hasDerivAt_expectedSublogit_of_ode P (fun ω s ↦ hc k ω s + hs k ω s)
      (fun i ω t ↦ hc i ω t + hs i ω t) (fun i ↦ Kc k i + Ks k i) y hr
      hmeas_sum hmeasi ((h_intc k).add (h_ints k)) hode_sum).congr_deriv ?_
    simp_rw [hinit, hkern.2.2.2.2.1 k, hkern.2.2.2.2.2 k, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, βc i * βc k * y i * y k * (-(1 / 2) * y i) =
        -(βc k * y k * hetScc βc / 2) := by
      calc ∑ i : Fin n, βc i * βc k * y i * y k * (-(1 / 2) * y i)
          = -(βc k * y k / 2) * ∑ i : Fin n, βc i * (y i * y i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -(βc k * y k * hetScc βc / 2) := by
            simp_rw [hdata.2.1.mul_self, mul_one]; rw [← hetScc]; ring
    have h2 : ∑ i : Fin n, βs i * βs k * a i * a k * (-(1 / 2) * y i) =
        -(βs k * a k * hetSsc y a βs / 2) := by
      calc ∑ i : Fin n, βs i * βs k * a i * a k * (-(1 / 2) * y i)
          = -(βs k * a k / 2) * ∑ i : Fin n, βs i * a i * y i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -(βs k * a k * hetSsc y a βs / 2) := by rw [← hetSsc]; ring
    rw [h1, h2]
    field_simp [hn_pos.ne']
    ring
  exact ⟨hdc, hds, hdsum⟩

/-- **Corollary 3 (`cor:global_bias_condition`)**: heterogeneous initial margin velocity and exact
minority sample-wise simplicity bias condition `βs_k * S_{sc} > βc_k * S_{cc}`. -/
theorem hasDerivAt_expected_het_margin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hc hs : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a βc βs : Fin n → ℝ) {α bc Bc bs Bs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0))
    (h_measc : ∀ k, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc k ω t) P)
    (h_meass : ∀ k, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs k ω t) P)
    (h_intc : ∀ k, Integrable (fun ω ↦ hc k ω 0) P)
    (h_ints : ∀ k, Integrable (fun ω ↦ hs k ω 0) P)
    (h_odec : ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc k ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc k i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    (h_odes : ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs k ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks k i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) :
    ∀ k : Fin n,
      HasDerivAt (fun t ↦ expectedMargin P (fun j ω s ↦ hc j ω s + hs j ω s) y k t)
        ((1 / (2 * (n : ℝ))) * (hetScc βc * βc k + hetSsc y a βs * βs k * (y k * a k))) 0 := by
  have hvel := hasDerivAt_expected_het_sublogits P hc hs Kc Ks y a βc βs hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes
  intro k
  have hd := (hvel k).2.2.const_mul (y k)
  rw [show (fun t ↦ y k * ∫ ω, (hc k ω t + hs k ω t) ∂P) =
      fun t ↦ expectedMargin P (fun j ω s ↦ hc j ω s + hs j ω s) y k t from
    funext fun t ↦ (expectedMargin_eq_mul_integral P
      (fun j ω s ↦ hc j ω s + hs j ω s) y k t).symm] at hd
  refine hd.congr_deriv ?_
  calc y k * (hetScc βc / (2 * (n : ℝ)) * βc k * y k +
          hetSsc y a βs / (2 * (n : ℝ)) * βs k * a k)
      = (1 / (2 * (n : ℝ))) *
          (hetScc βc * βc k * (y k * y k) + hetSsc y a βs * βs k * (y k * a k)) := by ring
    _ = (1 / (2 * (n : ℝ))) * (hetScc βc * βc k + hetSsc y a βs * βs k * (y k * a k)) := by
        rw [hdata.2.1.mul_self k, mul_one]

/-- For a minority sample `k ∈ minorityGroup y a`, the heterogeneous expected margin decreases
and logistic margin loss exceeds `log 2` initially whenever `βs k * S_{sc} > βc k * S_{cc}`
(`cor:global_bias_condition`). -/
theorem het_minority_loss_divergence_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hc hs : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a βc βs : Fin n → ℝ) {α bc Bc bs Bs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0))
    (h_measc : ∀ k, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc k ω t) P)
    (h_meass : ∀ k, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs k ω t) P)
    (h_intc : ∀ k, Integrable (fun ω ↦ hc k ω 0) P)
    (h_ints : ∀ k, Integrable (fun ω ↦ hs k ω 0) P)
    (h_odec : ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc k ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc k i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    (h_odes : ∀ k, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs k ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks k i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    {k : Fin n} (hk : k ∈ minorityGroup y a) (hbias : βs k * hetSsc y a βs > βc k * hetScc βc) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T,
      expectedMargin P (fun j ω s ↦ hc j ω s + hs j ω s) y k t < 0 ∧
      Real.log 2 < marginLoss (expectedMargin P (fun j ω s ↦ hc j ω s + hs j ω s) y k t) := by
  let h := fun j ω s ↦ hc j ω s + hs j ω s
  have hm0 : expectedMargin P h y k 0 = 0 :=
    expectedMargin_zero_eq_zero P h y k (hsym k) ((h_intc k).add (h_ints k))
  have hd := hasDerivAt_expected_het_margin P hc hs Kc Ks y a βc βs hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes k
  have hya : y k * a k = -1 :=
    (hdata.2.1.mul_eq_neg_one_iff hdata.2.2.1 k).mpr ((mem_minorityGroup_iff y a k).mp hk)
  rw [hya, mul_neg_one] at hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hdneg : (1 / (2 * (n : ℝ))) * (hetScc βc * βc k + -(hetSsc y a βs * βs k)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  obtain ⟨T, hT, hneg⟩ := exists_neg_of_hasDerivAt_zero_neg hm0 hd hdneg
  exact ⟨T, hT, fun t ht ↦ ⟨hneg t ht, marginLoss_gt_log_two_iff.mpr (hneg t ht)⟩⟩

/-- **Theorem 4 (`thm:global_acceleration`)**: heterogeneous linearized initial acceleration
operator `-(1 / (4 * n)) * (K_c + K_s) *ᵥ ((1 / (2 * n)) * (K_c + K_s) *ᵥ y)`. -/
@[expose] noncomputable def hetLinearizedAccel {n : ℕ} (y a βc βs : Fin n → ℝ) : Fin n → ℝ :=
  homoLinearizedAccel (twoSpikeNTK (fun i ↦ βc i * y i) (fun i ↦ βs i * a i) 1 1) y

/-- Unfolding lemma for `hetLinearizedAccel`. -/
lemma hetLinearizedAccel_def {n : ℕ} (y a βc βs : Fin n → ℝ) :
    hetLinearizedAccel y a βc βs =
      homoLinearizedAccel (twoSpikeNTK (fun i ↦ βc i * y i) (fun i ↦ βs i * a i) 1 1) y := by
  rfl

/-- **Theorem 4 (`thm:global_acceleration`)**: closed-form heterogeneous linearized acceleration
`-(1 / (8 * n ^ 2)) * (βc k * C_{core} * y k + βs k * C_{spur} * a k)`. -/
theorem hetLinearizedAccel_eq {n : ℕ} {y a : Fin n → ℝ} (hy : IsBinarySign y)
    (ha : IsBinarySign a) (βc βs : Fin n → ℝ) (hn : 0 < n) (k : Fin n) :
    hetLinearizedAccel y a βc βs k =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k * hetCCore y a βc βs * y k +
        βs k * hetCSpur y a βc βs * a k) := by
  let uc : Fin n → ℝ := fun i ↦ βc i * y i
  let us : Fin n → ℝ := fun i ↦ βs i * a i
  let K := twoSpikeNTK uc us 1 1
  have huc_y : ∑ i : Fin n, uc i * y i = hetScc βc := by
    simp only [uc, hetScc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, hy.mul_self i, mul_one]
  have hus_y : ∑ i : Fin n, us i * y i = hetSsc y a βs := by
    simp only [us, hetSsc, mul_assoc]
  have hKy : K *ᵥ y = hetScc βc • uc + hetSsc y a βs • us := by
    ext j
    simp only [K, Matrix.mulVec, dotProduct, twoSpikeNTK_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    calc ∑ i : Fin n, (uc j * uc i + us j * us i) * y i
        = ∑ i : Fin n, (uc j * (uc i * y i) + us j * (us i * y i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = uc j * ∑ i : Fin n, uc i * y i + us j * ∑ i : Fin n, us i * y i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = hetScc βc * uc j + hetSsc y a βs * us j := by rw [huc_y, hus_y]; ring
  have huc_uc : ∑ i : Fin n, uc i * uc i = hetQcc βc := by
    simp only [uc, hetQcc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc βc i * y i * (βc i * y i) = (βc i) ^ 2 * (y i * y i) := by ring
      _ = (βc i) ^ 2 := by rw [hy.mul_self i, mul_one]
  have hus_us : ∑ i : Fin n, us i * us i = hetQss βs := by
    simp only [us, hetQss]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc βs i * a i * (βs i * a i) = (βs i) ^ 2 * (a i * a i) := by ring
      _ = (βs i) ^ 2 := by rw [ha.mul_self i, mul_one]
  have huc_us : ∑ i : Fin n, uc i * us i = hetQcs y a βc βs := by
    simp only [uc, us, hetQcs]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hKuc : K *ᵥ uc = hetQcc βc • uc + hetQcs y a βc βs • us := by
    ext j
    simp only [K, Matrix.mulVec, dotProduct, twoSpikeNTK_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    calc ∑ i : Fin n, (uc j * uc i + us j * us i) * uc i
        = ∑ i : Fin n, (uc j * (uc i * uc i) + us j * (uc i * us i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = uc j * ∑ i : Fin n, uc i * uc i + us j * ∑ i : Fin n, uc i * us i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = hetQcc βc * uc j + hetQcs y a βc βs * us j := by rw [huc_uc, huc_us]; ring
  have hKus : K *ᵥ us = hetQcs y a βc βs • uc + hetQss βs • us := by
    ext j
    simp only [K, Matrix.mulVec, dotProduct, twoSpikeNTK_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    calc ∑ i : Fin n, (uc j * uc i + us j * us i) * us i
        = ∑ i : Fin n, (uc j * (uc i * us i) + us j * (us i * us i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = uc j * ∑ i : Fin n, uc i * us i + us j * ∑ i : Fin n, us i * us i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = hetQcs y a βc βs * uc j + hetQss βs * us j := by rw [huc_us, hus_us]; ring
  have hK2y : K *ᵥ (K *ᵥ y) = hetCCore y a βc βs • uc + hetCSpur y a βc βs • us := by
    rw [hKy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hKuc, hKus]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hetCCore, hetCSpur]
    ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hetLinearizedAccel]
  change -((1 / (4 * (n : ℝ))) • (K *ᵥ ((1 / (2 * (n : ℝ))) • (K *ᵥ y)))) k = _
  rw [Matrix.mulVec_smul, hK2y]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, uc, us]
  field_simp [hn_pos.ne']
  ring

/-- **Corollary 4 (`cor:global_accel_dynamics`)**: margin acceleration `A_k = y_k * a_{0,k}` in the
heterogeneous spiked model. -/
@[expose] noncomputable def hetMarginAccel {n : ℕ} (y a βc βs : Fin n → ℝ) (k : Fin n) : ℝ :=
  y k * hetLinearizedAccel y a βc βs k

/-- Unfolding lemma for `hetMarginAccel`. -/
lemma hetMarginAccel_def {n : ℕ} (y a βc βs : Fin n → ℝ) (k : Fin n) :
    hetMarginAccel y a βc βs k = y k * hetLinearizedAccel y a βc βs k := by rfl

/-- Closed-form heterogeneous margin acceleration. -/
theorem hetMarginAccel_eq {n : ℕ} {y a : Fin n → ℝ} (hy : IsBinarySign y) (ha : IsBinarySign a)
    (βc βs : Fin n → ℝ) (hn : 0 < n) (k : Fin n) :
    hetMarginAccel y a βc βs k =
      -(1 / (8 * (n : ℝ) ^ 2)) *
        (βc k * hetCCore y a βc βs + βs k * hetCSpur y a βc βs * (y k * a k)) := by
  rw [hetMarginAccel, hetLinearizedAccel_eq hy ha βc βs hn k]
  calc y k * (-(1 / (8 * (n : ℝ) ^ 2)) * (βc k * hetCCore y a βc βs * y k +
          βs k * hetCSpur y a βc βs * a k))
      = -(1 / (8 * (n : ℝ) ^ 2)) *
          (βc k * hetCCore y a βc βs * (y k * y k) + βs k * hetCSpur y a βc βs * (y k * a k)) := by
        ring
    _ = -(1 / (8 * (n : ℝ) ^ 2)) *
          (βc k * hetCCore y a βc βs + βs k * hetCSpur y a βc βs * (y k * a k)) := by
        rw [hy.mul_self k, mul_one]

/-- **Corollary 4 (`cor:global_accel_dynamics`, Part 1)**: assuming `S_{sc} > 0` and `Q_{cs} > 0`
(as stated in `sec_a.tex:366`), every majority sample decelerates (`A_k < 0`). -/
theorem het_majority_deceleration {n : ℕ} {y a βc βs : Fin n → ℝ} {α bc Bc bs Bs : ℝ}
    {Kc Ks : Fin n → Fin n → ℝ}
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    (hSsc : 0 < hetSsc y a βs) (hQcs : 0 < hetQcs y a βc βs)
    {k : Fin n} (hk : k ∈ majorityGroup y a) :
    hetMarginAccel y a βc βs k =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k * hetCCore y a βc βs + βs k * hetCSpur y a βc βs) ∧
    hetMarginAccel y a βc βs k < 0 := by
  have hβc_pos : ∀ i, 0 < βc i := fun i ↦ lt_of_lt_of_le hkern.1 (hkern.2.2.1 i).1
  have hβs_pos : ∀ i, 0 < βs i := fun i ↦ lt_of_lt_of_le hkern.2.1 (hkern.2.2.2.1 i).1
  have hya : y k * a k = 1 :=
    (hdata.2.1.mul_eq_one_iff hdata.2.2.1 k).mpr ((mem_majorityGroup_iff y a k).mp hk)
  have heq : hetMarginAccel y a βc βs k =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k * hetCCore y a βc βs + βs k * hetCSpur y a βc βs) := by
    rw [hetMarginAccel_eq hdata.2.1 hdata.2.2.1 βc βs hdata.1 k, hya, mul_one]
  have hCcore : 0 < hetCCore y a βc βs := by
    have hScc := hetScc_pos hdata.1 hβc_pos
    have hQcc := hetQcc_pos hdata.1 hβc_pos
    exact add_pos (mul_pos hScc hQcc) (mul_pos hSsc hQcs)
  have hCspur : 0 < hetCSpur y a βc βs := by
    have hScc := hetScc_pos hdata.1 hβc_pos
    have hQss := hetQss_pos hdata.1 hβs_pos
    exact add_pos (mul_pos hScc hQcs) (mul_pos hSsc hQss)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (by positivity))
    (add_pos (mul_pos (hβc_pos k) hCcore) (mul_pos (hβs_pos k) hCspur))

/-- **Corollary 4 (`cor:global_accel_dynamics`, Part 2)**: a minority sample accelerates (`A_k > 0`)
iff `βs_k * C_{spur} > βc_k * C_{core}`. -/
theorem het_minority_accel_iff {n : ℕ} {y a : Fin n → ℝ} (hy : IsBinarySign y)
    (ha : IsBinarySign a) (βc βs : Fin n → ℝ) (hn : 0 < n)
    {k : Fin n} (hk : k ∈ minorityGroup y a) :
    0 < hetMarginAccel y a βc βs k ↔ βc k * hetCCore y a βc βs < βs k * hetCSpur y a βc βs := by
  have hya : y k * a k = -1 :=
    (hy.mul_eq_neg_one_iff ha k).mpr ((mem_minorityGroup_iff y a k).mp hk)
  have heq : hetMarginAccel y a βc βs k =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k * hetCCore y a βc βs - βs k * hetCSpur y a βc βs) := by
    rw [hetMarginAccel_eq hy ha βc βs hn k, hya]
    ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [heq]
  have hfactor : 0 < (1 / (8 * (n : ℝ) ^ 2)) := by positivity
  constructor
  · intro h
    have : βc k * hetCCore y a βc βs - βs k * hetCSpur y a βc βs < 0 := by nlinarith
    linarith
  · intro h
    nlinarith

/-- Under `IsSpuriousDataset` and `IsHetSpikedKernel`, `S_{sc} > 0` and `Q_{cs} > 0`
(the explicit assumptions of Corollary 4 Part 1, `appendix/sec_a.tex:366`) imply `C_{spur} > 0`. -/
theorem hetCSpur_pos_of_Ssc_Qcs_pos {n : ℕ} {y a βc βs : Fin n → ℝ} {α bc Bc bs Bs : ℝ}
    {Kc Ks : Fin n → Fin n → ℝ}
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    (hSsc : 0 < hetSsc y a βs) (hQcs : 0 < hetQcs y a βc βs) :
    0 < hetCSpur y a βc βs := by
  have hβc_pos : ∀ i, 0 < βc i := fun i ↦ lt_of_lt_of_le hkern.1 (hkern.2.2.1 i).1
  have hβs_pos : ∀ i, 0 < βs i := fun i ↦ lt_of_lt_of_le hkern.2.1 (hkern.2.2.2.1 i).1
  exact add_pos (mul_pos (hetScc_pos hdata.1 hβc_pos) hQcs)
    (mul_pos hSsc (hetQss_pos hdata.1 hβs_pos))

/-- Necessary and sufficient characterization for **Corollary 4 (`cor:global_accel_dynamics`,
Part 3)**: when `k₁ ∈ G₁` and `k₂ ∈ G₂` have matching local strengths and both decelerate
(`A_{k₁} < 0`, `A_{k₂} < 0`), `|A_{k₁}| - |A_{k₂}| = (1 / (4 * n ^ 2)) * βs_{k₂} * C_{spur}`
and `|A_{k₂}| < |A_{k₁}| ↔ 0 < C_{spur}`. -/
theorem het_relative_saturation_strength_iff {n : ℕ} {y a βc βs : Fin n → ℝ}
    {α bc Bc bs Bs : ℝ} {Kc Ks : Fin n → Fin n → ℝ}
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    {k₁ k₂ : Fin n} (hk₁ : k₁ ∈ majorityGroup y a) (hk₂ : k₂ ∈ minorityGroup y a)
    (hmatch_c : βc k₁ = βc k₂) (hmatch_s : βs k₁ = βs k₂)
    (hmaj_neg : hetMarginAccel y a βc βs k₁ < 0)
    (hmin_neg : hetMarginAccel y a βc βs k₂ < 0) :
    |hetMarginAccel y a βc βs k₁| - |hetMarginAccel y a βc βs k₂| =
      (1 / (4 * (n : ℝ) ^ 2)) * (βs k₂ * hetCSpur y a βc βs) ∧
    (|hetMarginAccel y a βc βs k₂| < |hetMarginAccel y a βc βs k₁| ↔
      0 < hetCSpur y a βc βs) := by
  have hβs_pos : 0 < βs k₂ := lt_of_lt_of_le hkern.2.1 (hkern.2.2.2.1 k₂).1
  have hya₁ : y k₁ * a k₁ = 1 :=
    (hdata.2.1.mul_eq_one_iff hdata.2.2.1 k₁).mpr ((mem_majorityGroup_iff y a k₁).mp hk₁)
  have hya₂ : y k₂ * a k₂ = -1 :=
    (hdata.2.1.mul_eq_neg_one_iff hdata.2.2.1 k₂).mpr ((mem_minorityGroup_iff y a k₂).mp hk₂)
  have hmaj_eq : hetMarginAccel y a βc βs k₁ =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k₂ * hetCCore y a βc βs + βs k₂ * hetCSpur y a βc βs) := by
    rw [hetMarginAccel_eq hdata.2.1 hdata.2.2.1 βc βs hdata.1 k₁, hya₁, mul_one,
      hmatch_c, hmatch_s]
  have hmin_eq : hetMarginAccel y a βc βs k₂ =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k₂ * hetCCore y a βc βs - βs k₂ * hetCSpur y a βc βs) := by
    rw [hetMarginAccel_eq hdata.2.1 hdata.2.2.1 βc βs hdata.1 k₂, hya₂]; ring
  have hdiff : |hetMarginAccel y a βc βs k₁| - |hetMarginAccel y a βc βs k₂| =
      (1 / (4 * (n : ℝ) ^ 2)) * (βs k₂ * hetCSpur y a βc βs) := by
    rw [abs_of_neg hmaj_neg, abs_of_neg hmin_neg, hmaj_eq, hmin_eq]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hfactor : 0 < (1 / (4 * (n : ℝ) ^ 2)) * βs k₂ := by positivity
  refine ⟨hdiff, ?_⟩
  rw [← sub_pos, hdiff]
  constructor
  · intro hpos
    have hmul : 0 < ((1 / (4 * (n : ℝ) ^ 2)) * βs k₂) * hetCSpur y a βc βs := by linarith
    exact (mul_pos_iff_of_pos_left hfactor).mp hmul
  · intro hCspur
    have hmul : 0 < ((1 / (4 * (n : ℝ) ^ 2)) * βs k₂) * hetCSpur y a βc βs :=
      mul_pos hfactor hCspur
    linarith

/-- **Corollary 4 (`cor:global_accel_dynamics`, Part 3, sharp repair)**: assuming
`0 < hetCSpur y a βc βs` (strictly weaker than Part 1's `0 < S_{sc}, 0 < Q_{cs}` via
`hetCSpur_pos_of_Ssc_Qcs_pos`, and sharp by `het_relative_saturation_strength_iff`), for matching
local strengths `(βc k₁ = βc k₂, βs k₁ = βs k₂)` where `k₁ ∈ G₁` and `k₂ ∈ G₂` with `A_{k₂} < 0`,
`|A_{k₁}| - |A_{k₂}| = (1 / (4 * n ^ 2)) * βs_{k₂} * C_{spur} > 0`. -/
theorem het_relative_saturation_strength {n : ℕ} {y a βc βs : Fin n → ℝ} {α bc Bc bs Bs : ℝ}
    {Kc Ks : Fin n → Fin n → ℝ}
    (hdata : IsSpuriousDataset n y a α)
    (hkern : IsHetSpikedKernel Kc Ks y a βc βs bc Bc bs Bs)
    (hCspur : 0 < hetCSpur y a βc βs)
    {k₁ k₂ : Fin n} (hk₁ : k₁ ∈ majorityGroup y a) (hk₂ : k₂ ∈ minorityGroup y a)
    (hmatch_c : βc k₁ = βc k₂) (hmatch_s : βs k₁ = βs k₂)
    (hmin_neg : hetMarginAccel y a βc βs k₂ < 0) :
    |hetMarginAccel y a βc βs k₁| - |hetMarginAccel y a βc βs k₂| =
      (1 / (4 * (n : ℝ) ^ 2)) * (βs k₂ * hetCSpur y a βc βs) ∧
    |hetMarginAccel y a βc βs k₂| < |hetMarginAccel y a βc βs k₁| := by
  have hβs_pos : 0 < βs k₂ := lt_of_lt_of_le hkern.2.1 (hkern.2.2.2.1 k₂).1
  have hya₁ : y k₁ * a k₁ = 1 :=
    (hdata.2.1.mul_eq_one_iff hdata.2.2.1 k₁).mpr ((mem_majorityGroup_iff y a k₁).mp hk₁)
  have hya₂ : y k₂ * a k₂ = -1 :=
    (hdata.2.1.mul_eq_neg_one_iff hdata.2.2.1 k₂).mpr ((mem_minorityGroup_iff y a k₂).mp hk₂)
  have hmaj_eq : hetMarginAccel y a βc βs k₁ =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k₂ * hetCCore y a βc βs + βs k₂ * hetCSpur y a βc βs) := by
    rw [hetMarginAccel_eq hdata.2.1 hdata.2.2.1 βc βs hdata.1 k₁, hya₁, mul_one,
      hmatch_c, hmatch_s]
  have hmin_eq : hetMarginAccel y a βc βs k₂ =
      -(1 / (8 * (n : ℝ) ^ 2)) * (βc k₂ * hetCCore y a βc βs - βs k₂ * hetCSpur y a βc βs) := by
    rw [hetMarginAccel_eq hdata.2.1 hdata.2.2.1 βc βs hdata.1 k₂, hya₂]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hfactor : 0 < 1 / (8 * (n : ℝ) ^ 2) := by positivity
  have hmin_pos : 0 < βc k₂ * hetCCore y a βc βs - βs k₂ * hetCSpur y a βc βs := by
    rw [hmin_eq] at hmin_neg
    nlinarith
  have hsp_pos : 0 < βs k₂ * hetCSpur y a βc βs := mul_pos hβs_pos hCspur
  have hmaj_neg : hetMarginAccel y a βc βs k₁ < 0 := by
    rw [hmaj_eq]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hfactor) (by linarith)
  have hiff := het_relative_saturation_strength_iff hdata hkern hk₁ hk₂ hmatch_c hmatch_s
    hmaj_neg hmin_neg
  exact ⟨hiff.1, hiff.2.mpr hCspur⟩

/-- Genuine-carrier counterexample to the remark following Definition 1 (`appendix/sec_a.tex:287`)
and the unguarded statement of Corollary 4 Part 3 (`appendix/sec_a.tex:376–380`): for `n = 5`,
`α = 3 / 5 > 1 / 2`, `y = ![1, 1, 1, -1, -1]`, `a = ![1, 1, 1, 1, 1]`, `βc = ![1, 1, 1, 1, 1]`,
and `βs = ![1, 1, 1, 1, 3]`, Assumptions 3 and 5 hold, `k₁ = 0 ∈ G₁` and `k₂ = 3 ∈ G₂` have
identical local strengths and both decelerate (`A_0 < 0` and `A_3 < 0`), yet
`S_{sc} = Q_{cs} = -1 < 0`, `C_{spur} = -18 < 0`, and `|A_0| < |A_3|`. -/
theorem exists_het_relative_saturation_counterexample :
    ∃ (y a βc βs : Fin 5 → ℝ) (Kc Ks : Fin 5 → Fin 5 → ℝ) (k₁ k₂ : Fin 5),
      IsSpuriousDataset 5 y a (3 / 5) ∧
      IsHetSpikedKernel Kc Ks y a βc βs 1 1 1 3 ∧
      k₁ ∈ majorityGroup y a ∧ k₂ ∈ minorityGroup y a ∧
      βc k₁ = βc k₂ ∧ βs k₁ = βs k₂ ∧
      hetMarginAccel y a βc βs k₁ < 0 ∧
      hetMarginAccel y a βc βs k₂ < 0 ∧
      hetSsc y a βs < 0 ∧
      hetQcs y a βc βs < 0 ∧
      hetCSpur y a βc βs < 0 ∧
      |hetMarginAccel y a βc βs k₁| < |hetMarginAccel y a βc βs k₂| := by
  let y : Fin 5 → ℝ := ![1, 1, 1, -1, -1]
  let a : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
  let βc : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
  let βs : Fin 5 → ℝ := ![1, 1, 1, 1, 3]
  let Kc : Fin 5 → Fin 5 → ℝ := fun j i ↦ (βc i * βc j) * y i * y j
  let Ks : Fin 5 → Fin 5 → ℝ := fun j i ↦ (βs i * βs j) * a i * a j
  have hy : IsBinarySign y := fun i ↦ by fin_cases i <;> simp [y]
  have ha : IsBinarySign a := fun i ↦ by fin_cases i <;> simp [a]
  have hdata : IsSpuriousDataset 5 y a (3 / 5) := by
    refine ⟨by norm_num, hy, ha, ?_, by norm_num, by norm_num⟩
    rw [majorityFraction_def, majorityGroup_def]
    have hcard : (Finset.univ.filter fun i : Fin 5 ↦ y i = a i).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      simp only [y, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num
    rw [hcard]; norm_num
  have hkern : IsHetSpikedKernel Kc Ks y a βc βs 1 1 1 3 := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_, fun i ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · fin_cases i <;> simp [βc]
    · fin_cases i <;> simp [βs]
  have hk₁ : (0 : Fin 5) ∈ majorityGroup y a := by simp [majorityGroup_def, y, a]
  have hk₂ : (3 : Fin 5) ∈ minorityGroup y a := by simp [minorityGroup_def, y, a]
  have hScc : hetScc βc = 5 := by simp [hetScc, Fin.sum_univ_five, βc]; norm_num
  have hSsc : hetSsc y a βs = -1 := by
    simp [hetSsc, Fin.sum_univ_five, y, a, βs]; norm_num
  have hQcc : hetQcc βc = 5 := by simp [hetQcc, Fin.sum_univ_five, βc]; norm_num
  have hQss : hetQss βs = 13 := by simp [hetQss, Fin.sum_univ_five, βs]; norm_num
  have hQcs : hetQcs y a βc βs = -1 := by
    simp [hetQcs, Fin.sum_univ_five, y, a, βc, βs]; norm_num
  have hCcore : hetCCore y a βc βs = 26 := by
    simp [hetCCore, hScc, hQcc, hSsc, hQcs]; norm_num
  have hCspur : hetCSpur y a βc βs = -18 := by
    simp [hetCSpur, hScc, hQcs, hSsc, hQss]; norm_num
  have hA0 : hetMarginAccel y a βc βs 0 = -(1 / 25) := by
    rw [hetMarginAccel_eq hy ha βc βs (by norm_num) 0, hCcore, hCspur]
    simp [y, a, βc, βs]; norm_num
  have hA3 : hetMarginAccel y a βc βs 3 = -(11 / 50) := by
    rw [hetMarginAccel_eq hy ha βc βs (by norm_num) 3, hCcore, hCspur]
    simp [y, a, βc, βs]; norm_num
  refine ⟨y, a, βc, βs, Kc, Ks, 0, 3, hdata, hkern, hk₁, hk₂, rfl, rfl,
    by rw [hA0]; norm_num, by rw [hA3]; norm_num, by rw [hSsc]; norm_num,
    by rw [hQcs]; norm_num, by rw [hCspur]; norm_num, ?_⟩
  rw [hA0, hA3]
  norm_num

end HeterogeneousSpiked

/-! ### 2. Intended-Domain Non-Vacuity Realization via Gradient Flow (`ODE.globalSolution`) -/

section NonVacuityWitness

private lemma lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt)
    fun x ↦ ?_
  rw [(Real.hasDerivAt_sigmoid x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact (abs_sigmoid_mul_one_sub_le x).trans_eq (by norm_num)

private lemma integrable_id_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp ((1 : ℝ) * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ ↦ Real.exp ((-1 : ℝ) * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (-1)
  refine ((h1.add h2).mono aestronglyMeasurable_id (.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, Pi.add_apply, one_mul, neg_one_mul, Real.norm_of_nonneg (by positivity)]
  have hle1 : x ≤ Real.exp x := le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp x)
  have hle2 : -x ≤ Real.exp (-x) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (-x))
  exact abs_le.mpr ⟨by linarith [Real.exp_pos x], by linarith [Real.exp_pos (-x)]⟩

/-- Concrete `n = 4`, `gaussianReal 0 1` two-layer linear gradient-flow trajectory constructed
via `ODE.globalSolution`, witnessing joint satisfiability of every hypothesis and conclusion of
`hasDerivAt_expected_homo_sublogits` and `exists_time_homo_margin_and_loss_divergence` for
`α = 3 / 4`, `βc = 1`, `βs = 4` (`βs * (2 * α - 1) = 2 > 1 = βc`). -/
theorem exists_homo_spiked_ode_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (hc hs : Fin 4 → Ω → ℝ → ℝ) (Kc Ks : Fin 4 → Fin 4 → ℝ) (y a : Fin 4 → ℝ),
      IsSpuriousDataset 4 y a (3 / 4) ∧
      IsHomoSpikedKernel Kc Ks y a 1 4 ∧
      (∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0)) ∧
      (∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P) ∧
      (∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs j ω t) P) ∧
      (∀ j, Integrable (fun ω ↦ hc j ω 0) P) ∧
      (∀ j, Integrable (fun ω ↦ hs j ω 0) P) ∧
      (∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (hc j ω)
          (-(4 : ℝ)⁻¹ * ∑ i : Fin 4,
            Kc j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) ∧
      (∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (hs j ω)
          (-(4 : ℝ)⁻¹ * ∑ i : Fin 4,
            Ks j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := μ.prod μ
  let y : Fin 4 → ℝ := ![1, 1, -1, 1]
  let a : Fin 4 → ℝ := ![1, 1, -1, -1]
  let Kc : Fin 4 → Fin 4 → ℝ := fun j i ↦ 1 * y j * y i
  let Ks : Fin 4 → Fin 4 → ℝ := fun j i ↦ 4 * a j * a i
  have hy : IsBinarySign y := fun i ↦ by fin_cases i <;> simp [y]
  have ha : IsBinarySign a := fun i ↦ by fin_cases i <;> simp [a]
  have hdata : IsSpuriousDataset 4 y a (3 / 4) := by
    refine ⟨by norm_num, hy, ha, ?_, by norm_num, by norm_num⟩
    rw [majorityFraction_def, majorityGroup_def]
    have hcard : (Finset.univ.filter fun i : Fin 4 ↦ y i = a i).card = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp only [y, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
    rw [hcard]; norm_num
  have hkern : IsHomoSpikedKernel Kc Ks y a 1 4 :=
    ⟨by norm_num, by norm_num, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let u : Fin 4 → WithLp 2 (ℝ × ℝ) := fun i ↦ WithLp.toLp 2 (y i, 2 * a i)
  let V : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := fun w ↦
    -((4 : ℝ)⁻¹ • ∑ i : Fin 4,
      logisticLossDeriv (y i) (w.fst * y i + w.snd * (2 * a i)) • u i)
  have hu_norm_sq : ∀ i : Fin 4, ‖u i‖ ^ 2 = 5 := by
    intro i
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change |y i| ^ 2 + |2 * a i| ^ 2 = 5
    rw [sq_abs, sq_abs]
    calc y i ^ 2 + (2 * a i) ^ 2 = 1 + 4 * a i ^ 2 := by rw [hy.sq_eq_one i]; ring
      _ = 5 := by rw [ha.sq_eq_one i]; ring
  have hV_lip : LipschitzWith 2 V := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : V w₁ - V w₂ = -((4 : ℝ)⁻¹ • ∑ i : Fin 4,
        (logisticLossDeriv (y i) (w₁.fst * y i + w₁.snd * (2 * a i)) -
          logisticLossDeriv (y i) (w₂.fst * y i + w₂.snd * (2 * a i))) • u i) := by
      simp only [V]
      rw [show -((4 : ℝ)⁻¹ • ∑ i : Fin 4,
              logisticLossDeriv (y i) (w₁.fst * y i + w₁.snd * (2 * a i)) • u i) -
            -((4 : ℝ)⁻¹ • ∑ i : Fin 4,
              logisticLossDeriv (y i) (w₂.fst * y i + w₂.snd * (2 * a i)) • u i) =
          -((4 : ℝ)⁻¹ • (∑ i : Fin 4,
              logisticLossDeriv (y i) (w₁.fst * y i + w₁.snd * (2 * a i)) • u i -
            ∑ i : Fin 4,
              logisticLossDeriv (y i) (w₂.fst * y i + w₂.snd * (2 * a i)) • u i)) by
        rw [smul_sub]; abel]
      simp only [← Finset.sum_sub_distrib, ← sub_smul]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hterm : ∀ i : Fin 4,
        ‖(logisticLossDeriv (y i) (w₁.fst * y i + w₁.snd * (2 * a i)) -
            logisticLossDeriv (y i) (w₂.fst * y i + w₂.snd * (2 * a i))) • u i‖ ≤
          (5 / 4 : ℝ) * ‖w₁ - w₂‖ := by
      intro i
      rw [norm_smul, Real.norm_eq_abs]
      have hld : |logisticLossDeriv (y i) (w₁.fst * y i + w₁.snd * (2 * a i)) -
          logisticLossDeriv (y i) (w₂.fst * y i + w₂.snd * (2 * a i))| ≤
          (1 / 4 : ℝ) * ‖w₁ - w₂‖ * ‖u i‖ := by
        simp only [logisticLossDeriv_def, ← mul_sub, abs_mul, abs_neg, hy.abs_eq_one i, one_mul]
        have hsig := lipschitzWith_sigmoid.dist_le_mul
          (-y i * (w₁.fst * y i + w₁.snd * (2 * a i)))
          (-y i * (w₂.fst * y i + w₂.snd * (2 * a i)))
        rw [Real.dist_eq, Real.dist_eq] at hsig
        have harg : |-y i * (w₁.fst * y i + w₁.snd * (2 * a i)) -
            (-y i * (w₂.fst * y i + w₂.snd * (2 * a i)))| = |⟪w₁ - w₂, u i⟫_ℝ| := by
          have hlin : -y i * (w₁.fst * y i + w₁.snd * (2 * a i)) -
              (-y i * (w₂.fst * y i + w₂.snd * (2 * a i))) = -y i * ⟪w₁ - w₂, u i⟫_ℝ := by
            simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
            change _ = -y i * (y i * (w₁.fst - w₂.fst) + (2 * a i) * (w₁.snd - w₂.snd))
            ring
          rw [hlin, abs_mul, abs_neg, hy.abs_eq_one i, one_mul]
        rw [harg] at hsig
        have hcs : |⟪w₁ - w₂, u i⟫_ℝ| ≤ ‖w₁ - w₂‖ * ‖u i‖ := abs_real_inner_le_norm _ _
        have h4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
        rw [h4] at hsig
        linarith
      calc |logisticLossDeriv (y i) (w₁.fst * y i + w₁.snd * (2 * a i)) -
              logisticLossDeriv (y i) (w₂.fst * y i + w₂.snd * (2 * a i))| * ‖u i‖
          ≤ ((1 / 4 : ℝ) * ‖w₁ - w₂‖ * ‖u i‖) * ‖u i‖ :=
            mul_le_mul_of_nonneg_right hld (norm_nonneg _)
        _ = (1 / 4 : ℝ) * ‖w₁ - w₂‖ * ‖u i‖ ^ 2 := by ring
        _ = (5 / 4 : ℝ) * ‖w₁ - w₂‖ := by rw [hu_norm_sq i]; ring
    calc (4 : ℝ)⁻¹ * ‖∑ i : Fin 4, _‖
        ≤ (4 : ℝ)⁻¹ * ∑ i : Fin 4, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (4 : ℝ)⁻¹ * ∑ _i : Fin 4, ((5 / 4 : ℝ) * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
      _ = (5 / 4 : ℝ) * ‖w₁ - w₂‖ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((2 : ℝ≥0) : ℝ) * ‖w₁ - w₂‖ := by
          norm_num; linarith [norm_nonneg (w₁ - w₂)]
  let wTraj : ℝ × ℝ → ℝ → WithLp 2 (ℝ × ℝ) := fun ω t ↦
    ODE.globalSolution V hV_lip (WithLp.toLp 2 ω) t
  let hc : Fin 4 → (ℝ × ℝ) → ℝ → ℝ := fun j ω t ↦ (wTraj ω t).fst * y j
  let hs : Fin 4 → (ℝ × ℝ) → ℝ → ℝ := fun j ω t ↦ (wTraj ω t).snd * (2 * a j)
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, hc, hs, Kc, Ks, y, a, hdata, hkern, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i
    have hm0 : Measurable (fun ω : ℝ × ℝ ↦ hc i ω 0 + hs i ω 0) := by
      have hfst : (fun ω : ℝ × ℝ ↦ hc i ω 0 + hs i ω 0) =
          fun ω ↦ ω.1 * y i + ω.2 * (2 * a i) := by
        ext ω; simp only [hc, hs, wTraj, ODE.globalSolution_zero]; rfl
      rw [hfst]
      fun_prop
    refine ⟨hm0.aemeasurable, ?_⟩
    let flip : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg Neg.neg
    have hP_flip : P.map flip = P := by
      have hμ_neg : μ.map Neg.neg = μ := by
        have hlaw : HasLaw (-id : ℝ → ℝ) (gaussianReal (-0) 1) μ :=
          ProbabilityTheory.gaussianReal_neg ⟨aemeasurable_id, Measure.map_id⟩
        rw [neg_zero] at hlaw
        exact hlaw.map_eq
      change (μ.prod μ).map (Prod.map Neg.neg Neg.neg) = μ.prod μ
      rw [← Measure.map_prod_map μ μ measurable_neg measurable_neg, hμ_neg]
    have hcomp : (fun ω : ℝ × ℝ ↦ -(hc i ω 0 + hs i ω 0)) =
        (fun ω : ℝ × ℝ ↦ hc i ω 0 + hs i ω 0) ∘ flip := by
      ext ω
      simp only [Function.comp_apply, hc, hs, wTraj, ODE.globalSolution_zero, flip]
      change -(ω.1 * y i + ω.2 * (2 * a i)) = (-ω.1) * y i + (-ω.2) * (2 * a i)
      ring
    rw [hcomp, ← Measure.map_map hm0 (measurable_neg.prodMap measurable_neg), hP_flip]
  · intro j
    refine .of_forall fun t ↦ ?_
    have hw : Continuous fun ω : ℝ × ℝ ↦ wTraj ω t :=
      (ODE.continuous_globalSolution V hV_lip).comp
        (continuous_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous)
    have hcont : Continuous fun ω : ℝ × ℝ ↦ hc j ω t :=
      ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp hw).mul continuous_const
    exact hcont.aestronglyMeasurable
  · intro j
    refine .of_forall fun t ↦ ?_
    have hw : Continuous fun ω : ℝ × ℝ ↦ wTraj ω t :=
      (ODE.continuous_globalSolution V hV_lip).comp
        (continuous_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous)
    have hcont : Continuous fun ω : ℝ × ℝ ↦ hs j ω t :=
      ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp hw).mul continuous_const
    exact hcont.aestronglyMeasurable
  · intro j
    have hint_fst : Integrable (fun ω : ℝ × ℝ ↦ ω.1) P := by
      have hmap : P.map Prod.fst = μ := by simp [P, Measure.map_fst_prod]
      exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp
        (by rw [hmap]; exact integrable_id_gaussianReal 1)
    have heq : (fun ω : ℝ × ℝ ↦ hc j ω 0) = fun ω ↦ ω.1 * y j := by
      ext ω; simp only [hc, wTraj, ODE.globalSolution_zero]; rfl
    rw [heq]
    exact hint_fst.mul_const (y j)
  · intro j
    have hint_snd : Integrable (fun ω : ℝ × ℝ ↦ ω.2) P := by
      have hmap : P.map Prod.snd = μ := by simp [P, Measure.map_snd_prod]
      exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp
        (by rw [hmap]; exact integrable_id_gaussianReal 1)
    have heq : (fun ω : ℝ × ℝ ↦ hs j ω 0) = fun ω ↦ ω.2 * (2 * a j) := by
      ext ω; simp only [hs, wTraj, ODE.globalSolution_zero]; rfl
    rw [heq]
    exact hint_snd.mul_const (2 * a j)
  · intro j
    refine .of_forall fun ω t _ ↦ ?_
    have hwt := ODE.hasDerivAt_globalSolution V hV_lip (WithLp.toLp 2 ω) t
    have hfst := (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hwt
    have hcomp := hfst.mul_const (y j)
    refine hcomp.congr_deriv ?_
    simp only [WithLp.fstL_apply, V, map_neg, map_smul, map_sum, u]
    change -((4 : ℝ)⁻¹ * ∑ i : Fin 4,
      logisticLossDeriv (y i) ((wTraj ω t).fst * y i + (wTraj ω t).snd * (2 * a i)) * y i) *
        y j = -(4 : ℝ)⁻¹ * ∑ i : Fin 4,
      Kc j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)
    rw [neg_mul, mul_assoc, Finset.sum_mul, ← neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hc, hs, Kc]
    ring
  · intro j
    refine .of_forall fun ω t _ ↦ ?_
    have hwt := ODE.hasDerivAt_globalSolution V hV_lip (WithLp.toLp 2 ω) t
    have hsnd := (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hwt
    have hcomp := hsnd.mul_const (2 * a j)
    refine hcomp.congr_deriv ?_
    simp only [WithLp.sndL_apply, V, map_neg, map_smul, map_sum, u]
    change -((4 : ℝ)⁻¹ * ∑ i : Fin 4,
      logisticLossDeriv (y i) ((wTraj ω t).fst * y i + (wTraj ω t).snd * (2 * a i)) *
        (2 * a i)) * (2 * a j) = -(4 : ℝ)⁻¹ * ∑ i : Fin 4,
      Ks j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)
    rw [neg_mul, mul_assoc, Finset.sum_mul, ← neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hc, hs, Ks]
    ring

end NonVacuityWitness

end Papers.arxiv_2606_02830
