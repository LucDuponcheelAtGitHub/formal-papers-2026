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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2606_22406.Model

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Optimization Landscape Geometry: Smoothness and Global Lipschitz Bounds

Formalizes the Gaussian moment/integrability API and Lemma 1 of
Lan V. Truong, *Asymptotic Signal Subspace Recovery in Softmax Attention Models*
(`arXiv:2606.22406v2`).

## Main declarations

* Gaussian moment and integrability API: `IsStdGaussianVec.memLp_coord`,
  `IsStdGaussianVec.integrable_norm_pow`, `IsStdGaussianVec.integral_norm_pow_six`,
  `IsStdGaussianVec.integral_norm_pow_six_le`, `IsStdGaussianVec.hasLaw_inner`,
  `IsTokenNoise.iid_inner`, `IsTokenNoise.integrable_maxTokenNorm_pow`,
  `IsTokenNoise.integrable_one_add_maxTokenNorm_pow`.
* Lemma 1: `contDiff_populationObjective`,
  `contDiffOn_populationObjective_sphere`, `hasGradientAt_populationObjective`,
  `gradient_populationObjective_eq_integral`, `exists_lipschitz_gradient_populationObjective`,
  `exists_lipschitz_driftField_sphere`.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Section 4.1 & Section 7.1: `contDiff_populationObjective`,
    `contDiffOn_populationObjective_sphere`, `hasGradientAt_populationObjective`,
    `gradient_populationObjective_eq_integral`, `exists_lipschitz_gradient_populationObjective`,
    `exists_lipschitz_driftField_sphere`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal

namespace Papers.arxiv_2606_22406

/-! ### 1. Gaussian Moment and Integrability API -/

section GaussianMoments

variable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost everywhere measurability of an isotropic standard Gaussian vector. -/
lemma IsStdGaussianVec.aemeasurable {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) : AEMeasurable z P := by
  have hpi : AEMeasurable (fun ω (c : Fin d) ↦ z ω c) P :=
    aemeasurable_pi_iff.mpr fun c ↦ (hz.1 c).aemeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable hpi

/-- Almost everywhere strong measurability of an isotropic standard Gaussian vector. -/
lemma IsStdGaussianVec.aestronglyMeasurable {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) : AEStronglyMeasurable z P :=
  hz.aemeasurable.aestronglyMeasurable

/-- Almost everywhere measurability of an i.i.d. sequence of standard Gaussian vectors. -/
lemma IsTokenNoise.aemeasurable {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : IsTokenNoise P z) : AEMeasurable z P :=
  aemeasurable_pi_iff.mpr fun i ↦ (hz.1 i).aemeasurable

/-- Almost everywhere strong measurability of an i.i.d. sequence of standard Gaussian vectors. -/
lemma IsTokenNoise.aestronglyMeasurable {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : IsTokenNoise P z) : AEStronglyMeasurable z P :=
  hz.aemeasurable.aestronglyMeasurable

/-- Every coordinate `z ω c` of an isotropic Gaussian vector belongs to `L^p(P)` for all `p ≠ ∞`. -/
lemma IsStdGaussianVec.memLp_coord {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) (c : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ z ω c) p P :=
  (hz.1 c).memLp (memLp_id_gaussianReal' p hp)

/-- Every integer power `(z ω c)^m` of a coordinate of an isotropic Gaussian vector is
integrable. -/
lemma IsStdGaussianVec.integrable_coord_pow {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) (c : Fin d) (m : ℕ) :
    Integrable (fun ω ↦ (z ω c) ^ m) P := by
  by_cases hm : m = 0
  · subst hm
    have : IsProbabilityMeasure P := (hz.1 c).isProbabilityMeasure
    simp
  · have hmem := hz.memLp_coord c (p := (m : ℝ≥0∞)) (ENNReal.natCast_ne_top m)
    have hnorm := hmem.integrable_norm_pow (Nat.pos_of_ne_zero hm).ne'
    refine hnorm.mono' ((hz.1 c).aemeasurable.pow_const m).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω ↦ by simp [norm_pow]

/-- Even raw moment identity `𝔼[X^{2n}] = v^n (2n - 1)!!` for `X ~ 𝒩(0, v)`. -/
private lemma integral_pow_two_mul_of_hasLaw_gaussianReal_zero {X : Ω → ℝ} {v : NNReal}
    (hX : HasLaw X (gaussianReal 0 v) P) (n : ℕ) :
    ∫ ω, X ω ^ (2 * n) ∂P = (v : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have hcomp : ∫ ω, X ω ^ (2 * n) ∂P = ∫ x, x ^ (2 * n) ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ (2 * n))
      ((continuous_id.pow (2 * n)).aestronglyMeasurable)
  rw [hcomp]
  simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n

/-- An isotropic standard Gaussian vector belongs to `L^p(P)` for all `p ≠ ∞`. -/
lemma IsStdGaussianVec.memLp {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp z p P := by
  classical
  have heq : z = fun ω ↦ ∑ c : Fin d, (z ω c) • EuclideanSpace.single c (1 : ℝ) := by
    ext ω c
    simp [Pi.single_apply]
  rw [heq]
  refine memLp_finsetSum Finset.univ fun c _ ↦ ?_
  let Lc : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single c (1 : ℝ))
  exact Lc.comp_memLp' (hz.memLp_coord c hp)

/-- Every integer power `‖z ω‖^m` of the Euclidean norm of a standard Gaussian vector is
integrable. -/
lemma IsStdGaussianVec.integrable_norm_pow [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z) (m : ℕ) :
    Integrable (fun ω ↦ ‖z ω‖ ^ m) P := by
  by_cases hm : m = 0
  · subst hm
    simp
  · exact (hz.memLp (p := (m : ℝ≥0∞)) (ENNReal.natCast_ne_top m)).integrable_norm_pow
      (Nat.pos_of_ne_zero hm).ne'

/-- Exact cube expansion for finite sums in a commutative ring. -/
private lemma finset_sum_cube {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ s, y i) ^ 3 =
      (∑ i ∈ s, y i ^ 3) +
        3 * (∑ i ∈ s, ∑ j ∈ s.erase i, y i ^ 2 * y j) +
        (∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, y i * y j * y k) := by
  have h1 : (∑ i ∈ s, y i) ^ 3 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, y i * y j * y k := by
    calc (∑ i ∈ s, y i) ^ 3
        = (∑ i ∈ s, y i) * ((∑ j ∈ s, y j) * (∑ k ∈ s, y k)) := by ring
      _ = ∑ i ∈ s, y i * ((∑ j ∈ s, y j) * (∑ k ∈ s, y k)) := Finset.sum_mul _ _ _
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, y i * y j * y k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1]
  have hsplit : ∀ i ∈ s, (∑ j ∈ s, ∑ k ∈ s, y i * y j * y k) =
      y i ^ 3 + (∑ k ∈ s.erase i, y i ^ 2 * y k) +
      (∑ j ∈ s.erase i, y i ^ 2 * y j) +
      (∑ j ∈ s.erase i, y j ^ 2 * y i) +
      (∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, y i * y j * y k) := by
    intro i hi
    rw [← Finset.add_sum_erase s _ hi]
    have hdiag : (∑ k ∈ s, y i * y i * y k) = y i ^ 3 + ∑ k ∈ s.erase i, y i ^ 2 * y k := by
      rw [← Finset.add_sum_erase s _ hi]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hoff : (∑ j ∈ s.erase i, ∑ k ∈ s, y i * y j * y k) =
        (∑ j ∈ s.erase i, y i ^ 2 * y j) +
        (∑ j ∈ s.erase i, y j ^ 2 * y i) +
        (∑ j ∈ s.erase i, ∑ k ∈ (s.erase i).erase j, y i * y j * y k) := by
      have hterm : ∀ j ∈ s.erase i, (∑ k ∈ s, y i * y j * y k) =
          y i ^ 2 * y j + y j ^ 2 * y i + ∑ k ∈ (s.erase i).erase j, y i * y j * y k := by
        intro j hj
        rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase (s.erase i) _ hj]
        have h1' : y i * y j * y i = y i ^ 2 * y j := by ring
        have h2' : y i * y j * y j = y j ^ 2 * y i := by ring
        rw [h1', h2']
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib]
    rw [hdiag, hoff]
    ring
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib]
  have hswap : (∑ i ∈ s, ∑ j ∈ s.erase i, y j ^ 2 * y i) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, y i ^ 2 * y j := by
    refine Finset.sum_comm' fun i j ↦ ?_
    simp only [Finset.mem_erase]
    tauto
  rw [hswap]
  ring

/-- Exact sixth moment `𝔼[‖z‖⁶] = d(d + 2)(d + 4)` for `z ~ 𝒩(0, I_d)`. -/
theorem IsStdGaussianVec.integral_norm_pow_six
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z) :
    ∫ ω, ‖z ω‖ ^ 6 ∂P = (d : ℝ) * (d + 2) * (d + 4) := by
  classical
  let Y : Fin d → Ω → ℝ := fun c ω ↦ (z ω c) ^ 2
  have hY_indep : iIndepFun Y P := hz.2.comp (fun _ x ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
  have hY_int1 : ∀ c, Integrable (Y c) P := fun c ↦ hz.integrable_coord_pow c 2
  have hY_int2 : ∀ c, Integrable (fun ω ↦ (Y c ω) ^ 2) P := fun c ↦ by
    simpa [Y, ← pow_mul] using hz.integrable_coord_pow c 4
  have hY_int3 : ∀ c, Integrable (fun ω ↦ (Y c ω) ^ 3) P := fun c ↦ by
    simpa [Y, ← pow_mul] using hz.integrable_coord_pow c 6
  have hY_m1 : ∀ c, ∫ ω, Y c ω ∂P = 1 := fun c ↦ by
    simpa [Y] using integral_pow_two_mul_of_hasLaw_gaussianReal_zero (hz.1 c) 1
  have hY_m2 : ∀ c, ∫ ω, (Y c ω) ^ 2 ∂P = 3 := fun c ↦ by
    have hdf : Nat.doubleFactorial (2 * 2 - 1) = 3 := by decide
    simpa [Y, ← pow_mul, hdf] using integral_pow_two_mul_of_hasLaw_gaussianReal_zero (hz.1 c) 2
  have hY_m3 : ∀ c, ∫ ω, (Y c ω) ^ 3 ∂P = 15 := fun c ↦ by
    have hdf : Nat.doubleFactorial (2 * 3 - 1) = 15 := by decide
    simpa [Y, ← pow_mul, hdf] using integral_pow_two_mul_of_hasLaw_gaussianReal_zero (hz.1 c) 3
  have hY2_indep : ∀ {i j : Fin d}, i ≠ j → IndepFun (fun ω ↦ (Y i ω) ^ 2) (Y j) P :=
    fun hij ↦ (hY_indep.indepFun hij).comp (measurable_id.pow_const 2) measurable_id
  have hY2_int : ∀ {i j : Fin d}, i ≠ j → Integrable (fun ω ↦ (Y i ω) ^ 2 * Y j ω) P :=
    fun {i j} hij ↦ (hY2_indep hij).integrable_mul (hY_int2 i) (hY_int1 j)
  have hY2_exp : ∀ {i j : Fin d}, i ≠ j → ∫ ω, (Y i ω) ^ 2 * Y j ω ∂P = 3 := by
    intro i j hij
    have h := (hY2_indep hij).integral_mul_eq_mul_integral (hY_int2 i).aestronglyMeasurable
      (hY_int1 j).aestronglyMeasurable
    change ∫ ω, (Y i ω) ^ 2 * Y j ω ∂P = (∫ ω, (Y i ω) ^ 2 ∂P) * (∫ ω, Y j ω ∂P) at h
    rw [h, hY_m2 i, hY_m1 j, mul_one]
  have hY3_indep : ∀ {i j k : Fin d}, i ≠ j → i ≠ k → j ≠ k →
      IndepFun (fun ω ↦ Y i ω * Y j ω) (Y k) P := fun {i j k} _ hik hjk ↦
    (hY_indep.indepFun_prodMk₀ (fun c ↦ (hz.1 c).aemeasurable.pow_const 2) i j k hik hjk).comp
      measurable_mul measurable_id
  have hY3_int : ∀ {i j k : Fin d}, i ≠ j → i ≠ k → j ≠ k →
      Integrable (fun ω ↦ Y i ω * Y j ω * Y k ω) P := fun {i j k} hij hik hjk ↦
    (hY3_indep hij hik hjk).integrable_mul
      ((hY_indep.indepFun hij).integrable_mul (hY_int1 i) (hY_int1 j)) (hY_int1 k)
  have hY3_exp : ∀ {i j k : Fin d}, i ≠ j → i ≠ k → j ≠ k →
      ∫ ω, Y i ω * Y j ω * Y k ω ∂P = 1 := by
    intro i j k hij hik hjk
    have hij_ind : IndepFun (Y i) (Y j) P := hY_indep.indepFun hij
    have hij_int := hij_ind.integrable_mul (hY_int1 i) (hY_int1 j)
    have h1 := (hY3_indep hij hik hjk).integral_mul_eq_mul_integral hij_int.aestronglyMeasurable
      (hY_int1 k).aestronglyMeasurable
    change ∫ ω, Y i ω * Y j ω * Y k ω ∂P = (∫ ω, Y i ω * Y j ω ∂P) * (∫ ω, Y k ω ∂P) at h1
    have h2 := hij_ind.integral_mul_eq_mul_integral (hY_int1 i).aestronglyMeasurable
      (hY_int1 j).aestronglyMeasurable
    change ∫ ω, Y i ω * Y j ω ∂P = (∫ ω, Y i ω ∂P) * (∫ ω, Y j ω ∂P) at h2
    rw [h1, h2, hY_m1 i, hY_m1 j, hY_m1 k]; ring
  have hnorm6 : (fun ω ↦ ‖z ω‖ ^ 6) = fun ω ↦ (∑ c : Fin d, Y c ω) ^ 3 := by
    ext ω
    have hsq : ‖z ω‖ ^ 2 = ∑ c : Fin d, Y c ω := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Y, Real.norm_eq_abs, sq_abs]
    rw [show ‖z ω‖ ^ 6 = (‖z ω‖ ^ 2) ^ 3 by ring, hsq]
  rw [hnorm6]
  simp_rw [finset_sum_cube (Finset.univ : Finset (Fin d))]
  have hi1 : Integrable (fun ω ↦ ∑ i : Fin d, (Y i ω) ^ 3) P :=
    integrable_finsetSum _ fun i _ ↦ hY_int3 i
  have hi2 : Integrable (fun ω ↦ 3 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      (Y i ω) ^ 2 * Y j ω) P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
      hY2_int (Finset.ne_of_mem_erase hj).symm).const_mul 3
  have hi3 : Integrable (fun ω ↦ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ (Finset.univ.erase i).erase j, Y i ω * Y j ω * Y k ω) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦
        hY3_int (Finset.ne_of_mem_erase hj).symm
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
          (Finset.ne_of_mem_erase hk).symm
  have hadd1 := integral_add (hi1.add hi2) hi3
  have hadd2 := integral_add hi1 hi2
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have hi3_sum := integral_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
    integrable_finsetSum (Finset.univ.erase i) fun j hj ↦
      integrable_finsetSum ((Finset.univ.erase i).erase j) fun k hk ↦
        hY3_int (Finset.ne_of_mem_erase hj).symm
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
          (Finset.ne_of_mem_erase hk).symm
  rw [hadd1, hadd2, integral_const_mul, integral_finsetSum _ fun i _ ↦ hY_int3 i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
      hY2_int (Finset.ne_of_mem_erase hj).symm, hi3_sum]
  simp_rw [hY_m3]
  have hsum2 : (∑ i : Fin d, ∫ ω, ∑ j ∈ Finset.univ.erase i, (Y i ω) ^ 2 * Y j ω ∂P) =
      (d : ℝ) * ((d : ℝ) - 1) * 3 := by
    have hinner : ∀ i : Fin d, (∫ ω, ∑ j ∈ Finset.univ.erase i, (Y i ω) ^ 2 * Y j ω ∂P) =
        ((d : ℝ) - 1) * 3 := fun i ↦ by
      rw [integral_finsetSum _ fun j hj ↦ hY2_int (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_congr rfl fun j hj ↦ hY2_exp (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      cases d with
      | zero => exact Fin.elim0 i
      | succ d' => simp [Nat.cast_add_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum3 : (∑ i : Fin d, ∫ ω, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ (Finset.univ.erase i).erase j, Y i ω * Y j ω * Y k ω ∂P) =
      (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
    have houter : ∀ i : Fin d, (∫ ω, ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, Y i ω * Y j ω * Y k ω ∂P) =
        ((d : ℝ) - 1) * ((d : ℝ) - 2) := fun i ↦ by
      rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦
        hY3_int (Finset.ne_of_mem_erase hj).symm
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
          (Finset.ne_of_mem_erase hk).symm]
      have hmid : ∀ j ∈ Finset.univ.erase i,
          (∫ ω, ∑ k ∈ (Finset.univ.erase i).erase j, Y i ω * Y j ω * Y k ω ∂P) =
          (d : ℝ) - 2 := fun j hj ↦ by
        rw [integral_finsetSum _ fun k hk ↦
          hY3_int (Finset.ne_of_mem_erase hj).symm
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
            (Finset.ne_of_mem_erase hk).symm,
          Finset.sum_congr rfl fun k hk ↦
            hY3_exp (Finset.ne_of_mem_erase hj).symm
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
              (Finset.ne_of_mem_erase hk).symm,
          Finset.sum_const, Finset.card_erase_of_mem hj,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rcases d with _ | _ | d'
        · exact Fin.elim0 i
        · exact absurd (Fin.ext (by omega : j.1 = i.1)) (Finset.ne_of_mem_erase hj)
        · simp [Nat.cast_add_one]; ring
      rw [Finset.sum_congr rfl hmid, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      cases d with
      | zero => exact Fin.elim0 i
      | succ d' => simp [Nat.cast_add_one]
    rw [Finset.sum_congr rfl fun i _ ↦ houter i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum2, hsum3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Polynomial upper bound `𝔼[‖z‖⁶] ≤ 15 d³` for `z ~ 𝒩(0, I_d)`. -/
theorem IsStdGaussianVec.integral_norm_pow_six_le
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : IsStdGaussianVec P z) :
    ∫ ω, ‖z ω‖ ^ 6 ∂P ≤ 15 * (d : ℝ) ^ 3 := by
  rw [hz.integral_norm_pow_six]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    nlinarith [sq_nonneg (d : ℝ)]

/-- For any unit vector `q ∈ S^{d-1}`, the projection `⟨q, z⟩` of `z ~ 𝒩(0, I_d)` has standard
normal law `𝒩(0, 1)`. -/
theorem IsStdGaussianVec.hasLaw_inner {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsStdGaussianVec P z) {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) :
    HasLaw (fun ω ↦ inner ℝ q (z ω)) (gaussianReal 0 1) P := by
  classical
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0
    have hq0 : q = 0 := Subsingleton.elim q 0
    rw [hq0, norm_zero] at hq; norm_num at hq
  have : IsProbabilityMeasure P := (hz.1 ⟨0, hd_pos⟩).isProbabilityMeasure
  let v : Fin d → NNReal := fun c ↦ NNReal.mk ((q c) ^ 2) (sq_nonneg _)
  have hsum_law : ∀ s : Finset (Fin d),
      HasLaw (fun ω ↦ ∑ c ∈ s, q c * z ω c) (gaussianReal 0 (∑ c ∈ s, v c)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨aemeasurable_const, by simp [gaussianReal_zero_var]⟩
    | @insert a s ha ih =>
      have ha_law : HasLaw (fun ω ↦ q a * z ω a) (gaussianReal 0 (v a)) P := by
        have h := gaussianReal_const_mul (hz.1 a) (q a)
        rwa [mul_zero, mul_one] at h
      have hind_all : iIndepFun (fun c ω ↦ q c * z ω c) P :=
        hz.2.comp (fun c x ↦ q c * x) (fun c ↦ measurable_const.mul measurable_id)
      have hind_pair : IndepFun (fun ω ↦ q a * z ω a) (fun ω ↦ ∑ c ∈ s, q c * z ω c) P := by
        have hsum := (hind_all.indepFun_finsetSum_of_notMem₀
          (fun c ↦ (hz.1 c).aemeasurable.const_mul (q c)) ha).symm
        have heq_s : (∑ j ∈ s, fun ω ↦ q j * z ω j) = fun ω ↦ ∑ c ∈ s, q c * z ω c := by
          ext ω; simp
        rwa [heq_s] at hsum
      have hadd : HasLaw ((fun ω ↦ q a * z ω a) + (fun ω ↦ ∑ c ∈ s, q c * z ω c))
          (gaussianReal (0 + 0) (v a + ∑ c ∈ s, v c)) P :=
        ⟨ha_law.aemeasurable.add ih.aemeasurable,
          gaussianReal_add_gaussianReal_of_indepFun hind_pair ha_law ih⟩
      rw [zero_add, ← Finset.sum_insert ha] at hadd
      exact hadd.congr (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])
  have huniv := hsum_law Finset.univ
  have hv : (∑ c : Fin d, v c) = 1 := by
    ext
    rw [NNReal.coe_sum, NNReal.coe_one]
    have hsq : ∑ c : Fin d, (q c) ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    calc ∑ x : Fin d, (v x : ℝ) = ∑ c : Fin d, (q c) ^ 2 := rfl
      _ = 1 := by rw [hsq, hq, one_pow]
  have hinner : (fun ω ↦ inner ℝ q (z ω)) = fun ω ↦ ∑ c : Fin d, q c * z ω c := by
    ext ω; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]
  rw [hv] at huniv
  rwa [hinner]

/-- For an i.i.d. sequence `z_1, …, z_L ~ 𝒩(0, I_d)` and unit vector `q ∈ S^{d-1}`, the inner
products `⟨q, z_i⟩` are i.i.d. standard normal random variables. -/
theorem IsTokenNoise.iid_inner {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)}
    (hz : IsTokenNoise P z) {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) :
    (∀ i : Fin L, HasLaw (fun ω ↦ inner ℝ q (z ω i)) (gaussianReal 0 1) P) ∧
      iIndepFun (fun i ω ↦ inner ℝ q (z ω i)) P :=
  ⟨fun i ↦ (hz.1 i).hasLaw_inner hq,
    hz.2.comp (fun _ v ↦ inner ℝ q v) fun _ ↦ (innerSL ℝ q).continuous.measurable⟩

/-- Every integer power `(max_{1 ≤ j ≤ L} ‖x_j‖)^m` is integrable under `IsTokenNoise`. -/
theorem IsTokenNoise.integrable_maxTokenNorm_pow [IsProbabilityMeasure P] [NeZero L]
    (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) (m : ℕ) :
    Integrable (fun ω ↦ (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ m) P := by
  let C₀ : ℝ := (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |v j * θ|)) * ‖ξ‖
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    ((abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |v j * θ|) (Finset.mem_univ 0)))
    (norm_nonneg _)
  have hbound : ∀ ω, maxTokenNorm (tokenMatrix v θ ξ (z ω)) ≤ C₀ + ∑ j : Fin L, ‖z ω j‖ := by
    intro ω; rw [maxTokenNorm_def, Finset.sup'_le_iff]; intro j _
    have hc₀ : |v j * θ| * ‖ξ‖ ≤ C₀ := mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun k ↦ |v k * θ|) (Finset.mem_univ j)) (norm_nonneg _)
    have hzj : ‖z ω j‖ ≤ ∑ k : Fin L, ‖z ω k‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (z ω k)) (Finset.mem_univ j)
    calc ‖tokenMatrix v θ ξ (z ω) j‖ ≤ ‖(v j * θ) • ξ‖ + ‖z ω j‖ := norm_add_le _ _
      _ = |v j * θ| * ‖ξ‖ + ‖z ω j‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C₀ + ∑ k : Fin L, ‖z ω k‖ := by linarith
  have hdom : Integrable (fun ω ↦ (C₀ + ∑ j : Fin L, ‖z ω j‖) ^ m) P := by
    by_cases hm : m = 0
    · subst hm; simp
    · have hp : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
      have hmem : MemLp (fun ω ↦ C₀ + ∑ j : Fin L, ‖z ω j‖) (m : ℝ≥0∞) P :=
        (memLp_const C₀).add (memLp_finsetSum Finset.univ fun j _ ↦ ((hz.1 j).memLp hp).norm)
      refine (hmem.integrable_norm_pow (Nat.pos_of_ne_zero hm).ne').congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ C₀ + ∑ j : Fin L, ‖z ω j‖ :=
        add_nonneg hC₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      simp [Real.norm_of_nonneg hnn]
  have hmeas : AEStronglyMeasurable (fun ω ↦ (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ m) P := by
    have hcont : Continuous (fun w : Fin L → EuclideanSpace ℝ (Fin d) ↦
        (maxTokenNorm (tokenMatrix v θ ξ w)) ^ m) := by
      simp_rw [maxTokenNorm_def]
      exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
        continuous_norm.comp (continuous_const.add (continuous_apply j))).pow m
    exact hcont.comp_aestronglyMeasurable (IsTokenNoise.aestronglyMeasurable hz)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (maxTokenNorm_nonneg _) m)]
  exact pow_le_pow_left₀ (maxTokenNorm_nonneg _) (hbound ω) m

/-- Every integer power `(1 + max_{1 ≤ j ≤ L} ‖x_j‖)^m` is integrable under `IsTokenNoise`. -/
theorem IsTokenNoise.integrable_one_add_maxTokenNorm_pow [IsProbabilityMeasure P] [NeZero L]
    (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) (m : ℕ) :
    Integrable (fun ω ↦ (1 + maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ m) P := by
  have hdom : Integrable
      (fun ω ↦ (2 : ℝ) ^ m * (1 + (maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ m)) P :=
    ((integrable_const (1 : ℝ)).add
      (IsTokenNoise.integrable_maxTokenNorm_pow v θ ξ hz m)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (1 + maxTokenNorm (tokenMatrix v θ ξ (z ω))) ^ m) P := by
    have hcont : Continuous (fun w : Fin L → EuclideanSpace ℝ (Fin d) ↦
        (1 + maxTokenNorm (tokenMatrix v θ ξ w)) ^ m) := by
      simp_rw [maxTokenNorm_def]
      exact (continuous_const.add (Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
        continuous_norm.comp (continuous_const.add (continuous_apply j)))).pow m
    exact hcont.comp_aestronglyMeasurable (IsTokenNoise.aestronglyMeasurable hz)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  set M := maxTokenNorm (tokenMatrix v θ ξ (z ω))
  have hM : 0 ≤ M := maxTokenNorm_nonneg _
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) m)]
  by_cases hM1 : M ≤ 1
  · calc (1 + M) ^ m ≤ (2 : ℝ) ^ m * 1 := by
          rw [mul_one]; exact pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ (2 : ℝ) ^ m * (1 + M ^ m) := by gcongr; linarith [pow_nonneg hM m]
  · push Not at hM1
    calc (1 + M) ^ m ≤ (2 * M) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = (2 : ℝ) ^ m * M ^ m := mul_pow 2 M m
      _ ≤ (2 : ℝ) ^ m * (1 + M ^ m) := by gcongr; linarith

end GaussianMoments

/-! ### 2. Lemma 1: Smoothness, Gradient, and Global Lipschitz Bounds -/

section SmoothnessAndGradient

variable {d L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma norm_iteratedFDeriv_finset_sum_le {ι E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ∑ i ∈ s, f i y) x‖ ≤
      ∑ i ∈ s, ‖iteratedFDeriv ℝ n (f i) x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases n with
    | zero => simp
    | succ m => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : ContDiffAt ℝ n (f a) x :=
      ((hf a (Finset.mem_insert_self a s)).of_le (by exact_mod_cast le_top)).contDiffAt
    have hfs : ContDiffAt ℝ n (fun y ↦ ∑ i ∈ s, f i y) x :=
      ContDiffAt.sum fun i hi ↦
        ((hf i (Finset.mem_insert_of_mem hi)).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [show (fun y ↦ f a y + ∑ i ∈ s, f i y) = f a + (fun y ↦ ∑ i ∈ s, f i y) from rfl,
      iteratedFDeriv_add_apply hfa hfs]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Uniform polynomial envelope on iterated derivatives of `q ↦ attentionWeight β q X i` and
`q ↦ pooledOutput β q X`. -/
private lemma exists_iteratedFDeriv_attention_bounds [NeZero L] (β : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L) (q : EuclideanSpace ℝ (Fin d)),
        ‖iteratedFDeriv ℝ n (fun q' ↦ attentionWeight β q' X i) q‖ ≤
          C * (1 + maxTokenNorm X) ^ n) ∧
      (∀ (X : Fin L → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)),
        ‖iteratedFDeriv ℝ n (fun q' ↦ pooledOutput β q' X) q‖ ≤
          (L : ℝ) * C * (1 + maxTokenNorm X) ^ (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    choose C hC_nn hCa hCf using fun k (hk : k < n) ↦ ih k hk
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, ?_, ?_⟩
      · intro X i q
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (attentionWeight_nonneg β q X i)]
        simpa using attentionWeight_le_one β q X i
      · intro X q
        rw [norm_iteratedFDeriv_zero]
        have hM : 0 ≤ maxTokenNorm X := maxTokenNorm_nonneg X
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
        calc ‖pooledOutput β q X‖ ≤ maxTokenNorm X := norm_pooledOutput_le β q X
          _ ≤ 1 * (1 + maxTokenNorm X) := by linarith
          _ ≤ (L : ℝ) * 1 * (1 + maxTokenNorm X) ^ 1 := by nlinarith
    | succ m =>
      let M : ℝ := 1 + ∑ j ∈ Finset.attach (Finset.range (m + 1)),
        C j.1 (by have := Finset.mem_range.mp j.2; omega)
      have hM_ge1 : 1 ≤ M := by
        dsimp [M]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.attach (Finset.range (m + 1))) ↦
          hC_nn j.1 (by have := Finset.mem_range.mp j.2; omega)]
      have hCa_M : ∀ k, (hk : k ≤ m) → ∀ (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L)
          (q : EuclideanSpace ℝ (Fin d)),
          ‖iteratedFDeriv ℝ k (fun q' ↦ attentionWeight β q' X i) q‖ ≤
            M * (1 + maxTokenNorm X) ^ k := by
        intro k hk X i q
        refine (hCa k (by omega) X i q).trans
          (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [maxTokenNorm_nonneg X]) k))
        have hmem : (⟨k, Finset.mem_range.mpr (by omega)⟩ :
            {x // x ∈ Finset.range (m + 1)}) ∈ Finset.attach (Finset.range (m + 1)) :=
          Finset.mem_attach _ _
        have hle := Finset.single_le_sum
          (fun j _ ↦ hC_nn j.1 (by have := Finset.mem_range.mp j.2; omega)) hmem
        dsimp [M] at *
        linarith
      have hCf_M : ∀ k, (hk : k ≤ m) → ∀ (X : Fin L → EuclideanSpace ℝ (Fin d))
          (q : EuclideanSpace ℝ (Fin d)),
          ‖iteratedFDeriv ℝ k (fun q' ↦ pooledOutput β q' X) q‖ ≤
            (L : ℝ) * M * (1 + maxTokenNorm X) ^ (k + 1) := by
        intro k hk X q
        refine (hCf k (by omega) X q).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L))
            (pow_nonneg (by linarith [maxTokenNorm_nonneg X]) (k + 1)))
        have hmem : (⟨k, Finset.mem_range.mpr (by omega)⟩ :
            {x // x ∈ Finset.range (m + 1)}) ∈ Finset.attach (Finset.range (m + 1)) :=
          Finset.mem_attach _ _
        have hle := Finset.single_le_sum
          (fun j _ ↦ hC_nn j.1 (by have := Finset.mem_range.mp j.2; omega)) hmem
        dsimp [M] at *
        linarith
      let Ca : ℝ := |β| * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * M * (1 + (L : ℝ) * M)
      have hCa_nn : 0 ≤ Ca := by
        dsimp [Ca]
        positivity
      have ha_step : ∀ (X : Fin L → EuclideanSpace ℝ (Fin d)) (i : Fin L)
          (q : EuclideanSpace ℝ (Fin d)),
          ‖iteratedFDeriv ℝ (m + 1) (fun q' ↦ attentionWeight β q' X i) q‖ ≤
            Ca * (1 + maxTokenNorm X) ^ (m + 1) := by
        intro X i q
        rw [← norm_iteratedFDeriv_fderiv]
        have hfeq : fderiv ℝ (fun q' ↦ attentionWeight β q' X i) =
            fun q' ↦ (β * attentionWeight β q' X i) •
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
                (X i - pooledOutput β q' X)) := by
          ext q' h
          rw [(hasFDerivAt_attentionWeight β X i q').fderiv]
          simp [InnerProductSpace.toDual_apply_apply]
        rw [hfeq]
        have hf_cd : ContDiff ℝ m (fun q' ↦ β * attentionWeight β q' X i) :=
          (contDiff_const.mul (contDiff_attentionWeight β X i)).of_le (by exact_mod_cast le_top)
        let g : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
          fun q' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (X i - pooledOutput β q' X)
        have hg_cd : ContDiff ℝ m g :=
          ((InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.contDiff.comp
            (contDiff_const.sub (contDiff_pooledOutput β X))).of_le (by exact_mod_cast le_top)
        have hsmul := norm_iteratedFDeriv_smul_le hf_cd hg_cd q (n := m) le_rfl
        refine hsmul.trans ?_
        have hterm : ∀ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' ↦ β * attentionWeight β q' X i) q‖ *
              ‖iteratedFDeriv ℝ (m - j) g q‖ ≤
            (m.choose j : ℝ) * (|β| * M * (1 + (L : ℝ) * M) * (1 + maxTokenNorm X) ^ (m + 1)) := by
          intro j hj
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : ‖iteratedFDeriv ℝ j (fun q' ↦ β * attentionWeight β q' X i) q‖ ≤
              |β| * M * (1 + maxTokenNorm X) ^ j := by
            have hcd_a : ContDiffAt ℝ j (fun q' ↦ attentionWeight β q' X i) q :=
              ((contDiff_attentionWeight β X i).of_le (by exact_mod_cast le_top)).contDiffAt
            have heq_mul : (fun q' ↦ β * attentionWeight β q' X i) =
                β • (fun q' ↦ attentionWeight β q' X i) := rfl
            rw [heq_mul, iteratedFDeriv_const_smul_apply hcd_a, norm_smul, Real.norm_eq_abs,
              mul_assoc]
            exact mul_le_mul_of_nonneg_left (hCa_M j hj_le X i q) (abs_nonneg β)
          have h2 : ‖iteratedFDeriv ℝ (m - j) g q‖ ≤
              (1 + (L : ℝ) * M) * (1 + maxTokenNorm X) ^ (m - j + 1) := by
            let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry
            have hg_eq : g = D ∘ (fun q' ↦ X i - pooledOutput β q' X) := rfl
            set k' := m - j
            have hsub_cd : ContDiff ℝ k' (fun q' ↦ X i - pooledOutput β q' X) :=
              (contDiff_const.sub (contDiff_pooledOutput β X)).of_le (by exact_mod_cast le_top)
            have hD_norm : ‖iteratedFDeriv ℝ k' g q‖ =
                ‖iteratedFDeriv ℝ k' (fun q' ↦ X i - pooledOutput β q' X) q‖ := by
              rw [hg_eq]
              exact D.norm_iteratedFDeriv_comp_left hsub_cd.contDiffAt le_rfl
            rw [hD_norm]
            have hX_le : ‖X i‖ ≤ 1 + maxTokenNorm X := by
              linarith [norm_le_maxTokenNorm X i]
            rcases Nat.eq_zero_or_pos k' with hmj0 | hmj_pos
            · rw [hmj0, norm_iteratedFDeriv_zero]
              calc ‖X i - pooledOutput β q X‖
                  ≤ ‖X i‖ + ‖pooledOutput β q X‖ := norm_sub_le _ _
                _ ≤ (1 + maxTokenNorm X) + (L : ℝ) * M * (1 + maxTokenNorm X) := by
                    have hp0 := hCf_M 0 (Nat.zero_le m) X q
                    rw [norm_iteratedFDeriv_zero, zero_add, pow_one] at hp0
                    linarith
                _ = (1 + (L : ℝ) * M) * (1 + maxTokenNorm X) ^ (0 + 1) := by ring
            · have hc_cd : ContDiffAt ℝ k' (fun _ : EuclideanSpace ℝ (Fin d) ↦ X i) q :=
                contDiffAt_const
              have hp_cd : ContDiffAt ℝ k' (fun q' ↦ pooledOutput β q' X) q :=
                ((contDiff_pooledOutput β X).of_le (by exact_mod_cast le_top)).contDiffAt
              rw [show (fun q' ↦ X i - pooledOutput β q' X) =
                  (fun _ ↦ X i) - (fun q' ↦ pooledOutput β q' X) from rfl,
                iteratedFDeriv_sub_apply hc_cd hp_cd,
                iteratedFDeriv_const_of_ne hmj_pos.ne', Pi.zero_apply, zero_sub, norm_neg]
              calc ‖iteratedFDeriv ℝ k' (fun q' ↦ pooledOutput β q' X) q‖
                  ≤ (L : ℝ) * M * (1 + maxTokenNorm X) ^ (k' + 1) :=
                    hCf_M k' (Nat.sub_le m j) X q
                _ ≤ (1 + (L : ℝ) * M) * (1 + maxTokenNorm X) ^ (k' + 1) :=
                    mul_le_mul_of_nonneg_right (by linarith)
                      (pow_nonneg (by linarith [maxTokenNorm_nonneg X]) (k' + 1))
          have hM_nn : 0 ≤ 1 + maxTokenNorm X := by linarith [maxTokenNorm_nonneg X]
          calc (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' ↦ β * attentionWeight β q' X i) q‖ *
                ‖iteratedFDeriv ℝ (m - j) g q‖
              ≤ (m.choose j : ℝ) * (|β| * M * (1 + maxTokenNorm X) ^ j) *
                  ((1 + (L : ℝ) * M) * (1 + maxTokenNorm X) ^ (m - j + 1)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                  (norm_nonneg _) ?_
                exact mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (pow_nonneg hM_nn j))
            _ = (m.choose j : ℝ) * (|β| * M * (1 + (L : ℝ) * M) *
                  ((1 + maxTokenNorm X) ^ j * (1 + maxTokenNorm X) ^ (m - j + 1))) := by ring
            _ = (m.choose j : ℝ) * (|β| * M * (1 + (L : ℝ) * M) *
                  (1 + maxTokenNorm X) ^ (m + 1)) := by
                rw [← pow_add (1 + maxTokenNorm X) j (m - j + 1),
                  show j + (m - j + 1) = m + 1 by omega]
        calc ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' ↦ β * attentionWeight β q' X i) q‖ *
                ‖iteratedFDeriv ℝ (m - j) g q‖
            ≤ ∑ j ∈ Finset.range (m + 1),
                (m.choose j : ℝ) * (|β| * M * (1 + (L : ℝ) * M) * (1 + maxTokenNorm X) ^ (m + 1)) :=
              Finset.sum_le_sum hterm
          _ = Ca * (1 + maxTokenNorm X) ^ (m + 1) := by
              rw [← Finset.sum_mul]; dsimp [Ca]; ring
      refine ⟨Ca, hCa_nn, ha_step, ?_⟩
      intro X q
      have hf_eq : (fun q' ↦ pooledOutput β q' X) =
          fun q' ↦ ∑ i : Fin L, attentionWeight β q' X i • X i :=
        funext fun q' ↦ pooledOutput_def β q' X
      rw [hf_eq]
      have hsum_le := norm_iteratedFDeriv_finset_sum_le Finset.univ
        (fun i _ ↦ (contDiff_attentionWeight β X i).smul
          (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : EuclideanSpace ℝ (Fin d) ↦ X i))
        q (m + 1)
      refine hsum_le.trans ?_
      have hterm_f : ∀ i : Fin L,
          ‖iteratedFDeriv ℝ (m + 1) (fun q' ↦ attentionWeight β q' X i • X i) q‖ ≤
            Ca * (1 + maxTokenNorm X) ^ (m + 2) := by
        intro i
        have hsmul_i := norm_iteratedFDeriv_smul_le
          ((contDiff_attentionWeight β X i).of_le (by exact_mod_cast le_top))
          (contDiff_const : ContDiff ℝ (m + 1 : ℕ) fun _ ↦ X i) q (n := m + 1) le_rfl
        have hcollapse : (∑ j ∈ Finset.range (m + 2),
            ((m + 1).choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun q' ↦ attentionWeight β q' X i) q‖ *
              ‖iteratedFDeriv ℝ (m + 1 - j) (fun _ ↦ X i) q‖) =
            ‖iteratedFDeriv ℝ (m + 1) (fun q' ↦ attentionWeight β q' X i) q‖ * ‖X i‖ := by
          rw [Finset.sum_range_succ]
          have hzero : ∑ j ∈ Finset.range (m + 1),
              ((m + 1).choose j : ℝ) *
                ‖iteratedFDeriv ℝ j (fun q' ↦ attentionWeight β q' X i) q‖ *
                ‖iteratedFDeriv ℝ (m + 1 - j) (fun _ ↦ X i) q‖ = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : m + 1 - j ≠ 0 := by
              have := Finset.mem_range.mp hj; omega
            rw [iteratedFDeriv_const_of_ne hne, Pi.zero_apply, norm_zero, mul_zero]
          rw [hzero, zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
            norm_iteratedFDeriv_zero]
        have hX_le : ‖X i‖ ≤ 1 + maxTokenNorm X := by linarith [norm_le_maxTokenNorm X i]
        have hM_nn : 0 ≤ 1 + maxTokenNorm X := by linarith [maxTokenNorm_nonneg X]
        calc ‖iteratedFDeriv ℝ (m + 1) (fun q' ↦ attentionWeight β q' X i • X i) q‖
            ≤ ‖iteratedFDeriv ℝ (m + 1) (fun q' ↦ attentionWeight β q' X i) q‖ * ‖X i‖ := by
              rwa [hcollapse] at hsmul_i
          _ ≤ (Ca * (1 + maxTokenNorm X) ^ (m + 1)) * (1 + maxTokenNorm X) :=
              mul_le_mul (ha_step X i q) hX_le (norm_nonneg _)
                (mul_nonneg hCa_nn (pow_nonneg hM_nn _))
          _ = Ca * (1 + maxTokenNorm X) ^ (m + 2) := by ring
      calc ∑ i : Fin L, ‖iteratedFDeriv ℝ (m + 1) (fun q' ↦ attentionWeight β q' X i • X i) q‖
          ≤ ∑ _i : Fin L, Ca * (1 + maxTokenNorm X) ^ (m + 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm_f i
        _ = (L : ℝ) * Ca * (1 + maxTokenNorm X) ^ (m + 2) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Uniform polynomial envelope on iterated derivatives of `q ↦ ‖pooledOutput β q X‖²`. -/
private lemma exists_iteratedFDeriv_norm_sq_pooledOutput_bound [NeZero L] (β : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Fin L → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ n (fun q' ↦ ‖pooledOutput β q' X‖ ^ 2) q‖ ≤
        C * (1 + maxTokenNorm X) ^ (n + 2) := by
  choose Cf hCf_nn _ hCf using fun k ↦ exists_iteratedFDeriv_attention_bounds (d := d) (L := L) β k
  let C : ℝ := ‖(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ((L : ℝ) * Cf j) * ((L : ℝ) * Cf (n - j))
  have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCf_nn j)))
      (mul_nonneg (Nat.cast_nonneg _) (hCf_nn (n - j))))
  refine ⟨C, hC_nn, ?_⟩
  intro X q
  have heq : (fun q' ↦ ‖pooledOutput β q' X‖ ^ 2) =
      fun q' ↦ innerSL ℝ (pooledOutput β q' X) (pooledOutput β q' X) := by
    ext q'; exact (real_inner_self_eq_norm_sq _).symm
  rw [heq]
  have hf_cd : ContDiff ℝ n (fun q' ↦ pooledOutput β q' X) :=
    (contDiff_pooledOutput β X).of_le (by exact_mod_cast le_top)
  have hbil := (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).norm_iteratedFDeriv_le_of_bilinear hf_cd hf_cd q le_rfl
  refine hbil.trans ?_
  have hsum : (∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' ↦ pooledOutput β q' X) q‖ *
        ‖iteratedFDeriv ℝ (n - j) (fun q' ↦ pooledOutput β q' X) q‖) ≤
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((L : ℝ) * Cf j) * ((L : ℝ) * Cf (n - j))) *
        (1 + maxTokenNorm X) ^ (n + 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := hCf j X q
    have h2 := hCf (n - j) X q
    have hM_nn : 0 ≤ 1 + maxTokenNorm X := by linarith [maxTokenNorm_nonneg X]
    have hC1_nn : 0 ≤ (L : ℝ) * Cf j := mul_nonneg (Nat.cast_nonneg L) (hCf_nn j)
    calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' ↦ pooledOutput β q' X) q‖ *
          ‖iteratedFDeriv ℝ (n - j) (fun q' ↦ pooledOutput β q' X) q‖
        ≤ (n.choose j : ℝ) * ((L : ℝ) * Cf j * (1 + maxTokenNorm X) ^ (j + 1)) *
            ((L : ℝ) * Cf (n - j) * (1 + maxTokenNorm X) ^ (n - j + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (norm_nonneg _) ?_
          positivity
      _ = (n.choose j : ℝ) * ((L : ℝ) * Cf j) * ((L : ℝ) * Cf (n - j)) *
            ((1 + maxTokenNorm X) ^ (j + 1) * (1 + maxTokenNorm X) ^ (n - j + 1)) := by ring
      _ = (n.choose j : ℝ) * ((L : ℝ) * Cf j) * ((L : ℝ) * Cf (n - j)) *
            (1 + maxTokenNorm X) ^ (n + 2) := by
          rw [← pow_add, show (j + 1) + (n - j + 1) = n + 2 by omega]
  calc ‖(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q' ↦ pooledOutput β q' X) q‖ *
            ‖iteratedFDeriv ℝ (n - j) (fun q' ↦ pooledOutput β q' X) q‖
      ≤ ‖(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ *
          ((∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * ((L : ℝ) * Cf j) * ((L : ℝ) * Cf (n - j))) *
            (1 + maxTokenNorm X) ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = C * (1 + maxTokenNorm X) ^ (n + 2) := by dsimp [C]; ring

/-- Joint smoothness of `(X, q) ↦ ‖pooledOutput β q X‖²` on `(Fin L → ℝ^d) × ℝ^d`. -/
private lemma contDiff_joint_norm_sq_pooledOutput [NeZero L] (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        ‖pooledOutput β p.2 p.1‖ ^ 2) := by
  have hproj : ∀ j : Fin L, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ p.1 j) :=
    fun j ↦ (contDiff_apply ℝ (fun _ : Fin L ↦ EuclideanSpace ℝ (Fin d)) j).comp contDiff_fst
  have hexp : ∀ j : Fin L, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (β * inner ℝ (p.1 j) p.2)) := fun j ↦
    Real.contDiff_exp.comp (contDiff_const.mul (ContDiff.inner (𝕜 := ℝ) (hproj j) contDiff_snd))
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        softmaxDenom β p.2 p.1) := by
    have h : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin L, Real.exp (β * inner ℝ (p.1 j) p.2)) :=
      ContDiff.sum fun j _ ↦ hexp j
    rwa [show (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        softmaxDenom β p.2 p.1) =
        fun p ↦ ∑ j : Fin L, Real.exp (β * inner ℝ (p.1 j) p.2) from
      funext fun p ↦ softmaxDenom_def β p.2 p.1]
  have ha : ∀ i : Fin L, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        attentionWeight β p.2 p.1 i) := fun i ↦ by
    have h : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (β * inner ℝ (p.1 i) p.2) / softmaxDenom β p.2 p.1) :=
      (hexp i).div hden fun p ↦ (softmaxDenom_pos β p.2 p.1).ne'
    rwa [show (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        attentionWeight β p.2 p.1 i) =
        fun p ↦ Real.exp (β * inner ℝ (p.1 i) p.2) / softmaxDenom β p.2 p.1 from
      funext fun p ↦ attentionWeight_def β p.2 p.1 i]
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        pooledOutput β p.2 p.1) := by
    have h : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin L, attentionWeight β p.2 p.1 i • p.1 i) :=
      ContDiff.sum fun i _ ↦ (ha i).smul (hproj i)
    rwa [show (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        pooledOutput β p.2 p.1) =
        fun p ↦ ∑ i : Fin L, attentionWeight β p.2 p.1 i • p.1 i from
      funext fun p ↦ pooledOutput_def β p.2 p.1]
  have hsq : (fun p : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ‖pooledOutput β p.2 p.1‖ ^ 2) =
      fun p ↦ inner ℝ (pooledOutput β p.2 p.1) (pooledOutput β p.2 p.1) := by
    ext p; exact (real_inner_self_eq_norm_sq _).symm
  rw [hsq]
  exact ContDiff.inner (𝕜 := ℝ) hf hf

/-- Almost everywhere strong measurability of `ω ↦ iteratedFDeriv ℝ k (q ↦ ‖f_q(X ω)‖²) q`. -/
private lemma aestronglyMeasurable_iteratedFDeriv_norm_sq_pooledOutput [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun ω ↦ iteratedFDeriv ℝ k
        (fun q' ↦ ‖pooledOutput β q' (tokenMatrix v θ ξ (z ω))‖ ^ 2) q) P := by
  let inr := ContinuousLinearMap.inr ℝ (Fin L → EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))
  let Φ : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ‖pooledOutput β p.2 p.1‖ ^ 2
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_joint_norm_sq_pooledOutput β
  have hcont : Continuous (fun w : Fin L → EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ k (fun q' ↦ Φ (w, q')) q) := by
    have heq : (fun w : Fin L → EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (fun q' ↦ Φ (w, q')) q) =
        fun w ↦ (iteratedFDeriv ℝ k Φ (w, q)).compContinuousLinearMap (fun _ ↦ inr) := by
      ext w m
      let Φw : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun p ↦ Φ (p.1 + w, p.2)
      have hΦw : ContDiff ℝ (⊤ : ℕ∞) Φw :=
        hΦ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
      have h1 : iteratedFDeriv ℝ k (fun q' ↦ Φ (w, q')) q =
          (iteratedFDeriv ℝ k Φw (0, q)).compContinuousLinearMap (fun _ ↦ inr) := by
        have hcomp1 : (fun q' ↦ Φ (w, q')) = Φw ∘ inr := by ext q'; simp [Φw, inr]
        rw [hcomp1]
        exact inr.iteratedFDeriv_comp_right hΦw q (by exact_mod_cast le_top)
      let a₀ : (Fin L → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) := (w, 0)
      have hΦw_eq : Φw = fun p ↦ Φ (p + a₀) := by
        funext ⟨p₁, p₂⟩; simp [Φw, a₀]
      have h2 : iteratedFDeriv ℝ k Φw (0, q) = iteratedFDeriv ℝ k Φ (w, q) := by
        rw [hΦw_eq, iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Φ) k a₀ (0, q)]
        simp [a₀]
      rw [h1, h2]
    rw [heq]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
      (fun _ : Fin k ↦ inr)).continuous.comp
      ((hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_id.prodMk continuous_const))
  have hX_meas : AEStronglyMeasurable (fun ω ↦ tokenMatrix v θ ξ (z ω)) P := by
    have htm_cont : Continuous (tokenMatrix v θ ξ) :=
      continuous_pi fun i ↦ continuous_const.add (continuous_apply i)
    exact htm_cont.comp_aestronglyMeasurable (IsTokenNoise.aestronglyMeasurable hz)
  exact hcont.comp_aestronglyMeasurable hX_meas

/-- Differentiation under the expectation for iterated derivatives of `J_d(q)`. -/
private theorem iteratedFDeriv_populationObjective_eq_integral [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ k (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) q =
        ∫ ω, iteratedFDeriv ℝ k
          (fun q' ↦ ‖pooledOutput β q' (tokenMatrix v θ ξ (z ω))‖ ^ 2) q ∂P ∧
      HasFDerivAt
        (fun y ↦ ∫ ω, iteratedFDeriv ℝ k
          (fun q' ↦ ‖pooledOutput β q' (tokenMatrix v θ ξ (z ω))‖ ^ 2) y ∂P)
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
          (∫ ω, iteratedFDeriv ℝ (k + 1)
            (fun q' ↦ ‖pooledOutput β q' (tokenMatrix v θ ξ (z ω))‖ ^ 2) q ∂P)) q := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let u : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2
  have step_fderiv : ∀ (m : ℕ) (q : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun y ↦ ∫ ω, iteratedFDeriv ℝ m (u ω) y ∂P)
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
          (∫ ω, iteratedFDeriv ℝ (m + 1) (u ω) q ∂P)) q := by
    intro m q
    let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
    obtain ⟨C₀, _, hC₀⟩ := exists_iteratedFDeriv_norm_sq_pooledOutput_bound (d := d) (L := L) β m
    obtain ⟨C₁, _, hC₁⟩ :=
      exists_iteratedFDeriv_norm_sq_pooledOutput_bound (d := d) (L := L) β (m + 1)
    have hcomm : e (∫ ω, iteratedFDeriv ℝ (m + 1) (u ω) q ∂P) =
        ∫ ω, e (iteratedFDeriv ℝ (m + 1) (u ω) q) ∂P :=
      (e.toLinearIsometry.integral_comp_comm _).symm
    rw [hcomm]
    have hb₀ : Integrable (fun ω ↦ C₀ * (1 + maxTokenNorm (X ω)) ^ (m + 2)) P :=
      (IsTokenNoise.integrable_one_add_maxTokenNorm_pow v θ ξ hz (m + 2)).const_mul C₀
    have hb₁ : Integrable (fun ω ↦ C₁ * (1 + maxTokenNorm (X ω)) ^ (m + 3)) P :=
      (IsTokenNoise.integrable_one_add_maxTokenNorm_pow v θ ξ hz (m + 3)).const_mul C₁
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
      (F' := fun y ω ↦ e (iteratedFDeriv ℝ (m + 1) (u ω) y)) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦
        aestronglyMeasurable_iteratedFDeriv_norm_sq_pooledOutput β v θ ξ hz m y)
      (hb₀.mono' (aestronglyMeasurable_iteratedFDeriv_norm_sq_pooledOutput β v θ ξ hz m q)
        (Filter.Eventually.of_forall fun ω ↦ hC₀ (X ω) q))
      (e.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_norm_sq_pooledOutput β v θ ξ hz (m + 1) q))
      (Filter.Eventually.of_forall fun ω y _ ↦ by
        rw [LinearIsometryEquiv.norm_map]; exact hC₁ (X ω) y)
      hb₁
      (Filter.Eventually.of_forall fun ω y _ ↦ ?_)
    have hcd_u : ContDiff ℝ (m + 1 : ℕ) (u ω) :=
      (contDiff_norm_sq_pooledOutput β (X ω)).of_le (by exact_mod_cast le_top)
    exact (hcd_u.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m) y).hasFDerivAt
  intro k
  induction k with
  | zero =>
    intro q
    refine ⟨?_, step_fderiv 0 q⟩
    have hpop : populationObjective P β X = fun y ↦ ∫ ω, u ω y ∂P :=
      funext fun y ↦ populationObjective_def P β X y
    rw [hpop, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ
      (EuclideanSpace ℝ (Fin d)) ℝ).symm.toLinearIsometry.integral_comp_comm _).symm
  | succ k ih =>
    intro q
    refine ⟨?_, step_fderiv (k + 1) q⟩
    have heq : iteratedFDeriv ℝ k (populationObjective P β X) =
        fun y ↦ ∫ ω, iteratedFDeriv ℝ k (u ω) y ∂P := funext fun y ↦ (ih y).1
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq, (step_fderiv k q).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

/-- Lemma 1: The unsupervised population objective `J_d(q)` is `C^∞` smooth on
`ℝ^d` (and hence smooth on the unit sphere `S^{d-1}`). -/
theorem contDiff_populationObjective [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ContDiff ℝ (⊤ : ℕ∞) (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  refine contDiff_iff_continuous_differentiable.mpr ⟨fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · have heq : iteratedFDeriv ℝ k (populationObjective P β X) =
        fun q ↦ ∫ ω, iteratedFDeriv ℝ k (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q ∂P :=
      funext fun q ↦ (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz k q).1
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun q ↦
      (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz k q).2.continuousAt
  · intro q
    have heq : iteratedFDeriv ℝ k (populationObjective P β X) =
        fun y ↦ ∫ ω, iteratedFDeriv ℝ k (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) y ∂P :=
      funext fun y ↦ (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz k y).1
    rw [heq]
    exact (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz k q).2.differentiableAt

/-- Corollary of Lemma 1: `J_d(q)` is `C^∞` smooth on `S^{d-1}`. -/
theorem contDiffOn_populationObjective_sphere [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (contDiff_populationObjective β v θ ξ hz).contDiffOn

/-- Exact gradient identity `∇_q J_d(q) = 𝔼[g(q, X)]` via differentiation under the integral. -/
theorem hasGradientAt_populationObjective [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (q : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω)))
      (∫ ω, empiricalGradient β q (tokenMatrix v θ ξ (z ω)) ∂P) q := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let e1 := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz 0 q).2
  have heq_0 : (fun y ↦ ∫ ω, iteratedFDeriv ℝ 0
      (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) y ∂P) =
      e0.symm ∘ populationObjective P β X := by
    ext y m
    have h := (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz 0 y).1
    rw [← h, iteratedFDeriv_zero_eq_comp]
  rw [heq_0] at h0
  have h_unj := e0.toContinuousLinearEquiv.hasFDerivAt.comp q h0
  have hf_eq : (e0.toContinuousLinearEquiv ∘ (e0.symm ∘ populationObjective P β X)) =
      populationObjective P β X := by
    ext y; simp [e0]
  rw [hf_eq] at h_unj
  refine h_unj.congr_fderiv ?_
  have hcomm1 : e1 (∫ ω, iteratedFDeriv ℝ 1 (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q ∂P) =
      ∫ ω, e1 (iteratedFDeriv ℝ 1 (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q) ∂P :=
    (e1.toLinearIsometry.integral_comp_comm _).symm
  have hcomm2 : D (∫ ω, empiricalGradient β q (X ω) ∂P) =
      ∫ ω, D (empiricalGradient β q (X ω)) ∂P :=
    (D.toLinearIsometry.integral_comp_comm _).symm
  have hint1 : Integrable (fun ω ↦ e1 (iteratedFDeriv ℝ 1
      (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q)) P := by
    obtain ⟨C₁, _, hC₁⟩ := exists_iteratedFDeriv_norm_sq_pooledOutput_bound (d := d) (L := L) β 1
    exact ((IsTokenNoise.integrable_one_add_maxTokenNorm_pow v θ ξ hz 3).const_mul C₁).mono'
      (e1.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_norm_sq_pooledOutput β v θ ξ hz 1 q))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [LinearIsometryEquiv.norm_map]; exact hC₁ (X ω) q)
  let L0 := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) [×0]→L[ℝ] ℝ) ℝ
    e0.toContinuousLinearEquiv.toContinuousLinearMap
  change L0 (e1 (∫ ω, iteratedFDeriv ℝ 1 (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q ∂P)) =
    D (∫ ω, empiricalGradient β q (X ω) ∂P)
  rw [hcomm1, hcomm2, ← L0.integral_comp_comm hint1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  ext h
  have hfd := (hasGradientAt_norm_sq_pooledOutput β (X ω) q).hasFDerivAt.fderiv
  simp [L0, e0, e1, D, iteratedFDeriv_one_apply, hfd]

/-- Pointwise identity `∇_q J_d(q) = 𝔼[g(q, X)]`. -/
theorem gradient_populationObjective_eq_integral [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z)
    (q : EuclideanSpace ℝ (Fin d)) :
    gradient (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) q =
      ∫ ω, empiricalGradient β q (tokenMatrix v θ ξ (z ω)) ∂P :=
  (hasGradientAt_populationObjective β v θ ξ hz q).gradient

/-- Global Lipschitz continuity (uniform Hessian operator-norm bound) of `∇_q J_d` on `ℝ^d`. -/
theorem exists_lipschitz_gradient_populationObjective [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ∃ C > 0, ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
      ‖gradient (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) q₁ -
        gradient (populationObjective P β (fun ω ↦ tokenMatrix v θ ξ (z ω))) q₂‖ ≤
        C * ‖q₁ - q₂‖ := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let J := populationObjective P β X
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_iteratedFDeriv_norm_sq_pooledOutput_bound (d := d) (L := L) β 2
  have hint4 : Integrable (fun ω ↦ C₂ * (1 + maxTokenNorm (X ω)) ^ 4) P :=
    (IsTokenNoise.integrable_one_add_maxTokenNorm_pow v θ ξ hz 4).const_mul C₂
  let C : ℝ := 1 + ∫ ω, C₂ * (1 + maxTokenNorm (X ω)) ^ 4 ∂P
  have hint_nn : 0 ≤ ∫ ω, C₂ * (1 + maxTokenNorm (X ω)) ^ 4 ∂P :=
    integral_nonneg fun ω ↦
      mul_nonneg hC₂_nn (pow_nonneg (by linarith [maxTokenNorm_nonneg (X ω)]) 4)
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, fun q₁ q₂ ↦ ?_⟩
  have hJ_cd : ContDiff ℝ (⊤ : ℕ∞) J := contDiff_populationObjective β v θ ξ hz
  have hgrad_diff : Differentiable ℝ (gradient J) := by
    have hcd : ContDiff ℝ (1 : ℕ∞) (gradient J) :=
      D.symm.contDiff.comp (hJ_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num))
    exact hcd.differentiable one_ne_zero
  have hderiv_le : ∀ q ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖fderiv ℝ (gradient J) q‖ ≤ C := by
    intro q _
    have hfJ_diff : DifferentiableAt ℝ (fderiv ℝ J) q :=
      (hJ_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero q
    have heq_grad : gradient J = D.symm.toContinuousLinearMap ∘ fderiv ℝ J := rfl
    have hcomp_fd : fderiv ℝ (gradient J) q =
        D.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ J) q) := by
      rw [heq_grad]
      exact D.symm.toContinuousLinearMap.hasFDerivAt.comp q hfJ_diff.hasFDerivAt |>.fderiv
    have hnorm_eq : ‖fderiv ℝ (gradient J) q‖ = ‖fderiv ℝ (fderiv ℝ J) q‖ := by
      rw [hcomp_fd]
      exact D.symm.toLinearIsometry.norm_toContinuousLinearMap_comp
    rw [hnorm_eq, ← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ J), norm_iteratedFDeriv_fderiv]
    have h2 := (iteratedFDeriv_populationObjective_eq_integral β v θ ξ hz 2 q).1
    change iteratedFDeriv ℝ 2 J q = _ at h2
    rw [h2]
    calc ‖∫ ω, iteratedFDeriv ℝ 2 (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q ∂P‖
        ≤ ∫ ω, ‖iteratedFDeriv ℝ 2 (fun q' ↦ ‖pooledOutput β q' (X ω)‖ ^ 2) q‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, C₂ * (1 + maxTokenNorm (X ω)) ^ 4 ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint4 (Filter.Eventually.of_forall fun ω ↦ hC₂ (X ω) q)
      _ ≤ C := by dsimp [C]; linarith
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ ↦ hgrad_diff q) hderiv_le (Set.mem_univ q₂) (Set.mem_univ q₁)
  simpa [norm_sub_rev] using hmvt

/-- Global Lipschitz continuity of the projected spherical drift field `H_d(q)` on `S^{d-1}`
(directly supplying the Lipschitz hypothesis for Lemma 7). -/
theorem exists_lipschitz_driftField_sphere [IsProbabilityMeasure P] [NeZero L]
    (β : ℝ) (v : Fin L → ℝ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin d)} (hz : IsTokenNoise P z) :
    ∃ L_H > 0, ∀ q₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ q₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q₁ -
          driftField P β (fun ω ↦ tokenMatrix v θ ξ (z ω)) q₂‖ ≤ L_H * ‖q₁ - q₂‖ := by
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin d) := fun ω ↦ tokenMatrix v θ ξ (z ω)
  let J := populationObjective P β X
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_lipschitz_gradient_populationObjective β v θ ξ hz
  have hint3 : Integrable (fun ω ↦ 4 * |β| * (maxTokenNorm (X ω)) ^ 3) P :=
    (IsTokenNoise.integrable_maxTokenNorm_pow v θ ξ hz 3).const_mul (4 * |β|)
  let M : ℝ := ∫ ω, 4 * |β| * (maxTokenNorm (X ω)) ^ 3 ∂P
  have hM_nn : 0 ≤ M := integral_nonneg fun ω ↦
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg β))
      (pow_nonneg (maxTokenNorm_nonneg (X ω)) 3)
  have hgrad_le : ∀ q, ‖gradient J q‖ ≤ M := by
    intro q
    rw [gradient_populationObjective_eq_integral β v θ ξ hz q]
    calc ‖∫ ω, empiricalGradient β q (X ω) ∂P‖
        ≤ ∫ ω, ‖empiricalGradient β q (X ω)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ M := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint3 (Filter.Eventually.of_forall fun ω ↦ norm_empiricalGradient_le β q (X ω))
  refine ⟨Cg + 2 * M, by positivity, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm] at hq₁ hq₂
  rw [driftField_def, driftField_def, tangentProj_def, tangentProj_def]
  have hdecomp : (gradient J q₁ - inner ℝ q₁ (gradient J q₁) • q₁) -
      (gradient J q₂ - inner ℝ q₂ (gradient J q₂) • q₂) =
      tangentProj q₁ (gradient J q₁ - gradient J q₂) -
        inner ℝ (q₁ - q₂) (gradient J q₂) • q₁ -
        inner ℝ q₂ (gradient J q₂) • (q₁ - q₂) := by
    rw [tangentProj_def, inner_sub_left, inner_sub_right, sub_smul, sub_smul, smul_sub]
    abel
  rw [hdecomp]
  have ht1 : ‖tangentProj q₁ (gradient J q₁ - gradient J q₂)‖ ≤ Cg * ‖q₁ - q₂‖ :=
    (norm_tangentProj_le hq₁ _).trans (hCg q₁ q₂)
  have ht2 : ‖inner ℝ (q₁ - q₂) (gradient J q₂) • q₁‖ ≤ M * ‖q₁ - q₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, hq₁, mul_one]
    calc |inner ℝ (q₁ - q₂) (gradient J q₂)|
        ≤ ‖q₁ - q₂‖ * ‖gradient J q₂‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖q₁ - q₂‖ * M := mul_le_mul_of_nonneg_left (hgrad_le q₂) (norm_nonneg _)
      _ = M * ‖q₁ - q₂‖ := mul_comm _ _
  have ht3 : ‖inner ℝ q₂ (gradient J q₂) • (q₁ - q₂)‖ ≤ M * ‖q₁ - q₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |inner ℝ q₂ (gradient J q₂)|
        ≤ ‖q₂‖ * ‖gradient J q₂‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient J q₂‖ := by rw [hq₂, one_mul]
      _ ≤ M := hgrad_le q₂
  calc ‖tangentProj q₁ (gradient J q₁ - gradient J q₂) -
        inner ℝ (q₁ - q₂) (gradient J q₂) • q₁ -
        inner ℝ q₂ (gradient J q₂) • (q₁ - q₂)‖
      ≤ ‖tangentProj q₁ (gradient J q₁ - gradient J q₂) -
          inner ℝ (q₁ - q₂) (gradient J q₂) • q₁‖ +
          ‖inner ℝ q₂ (gradient J q₂) • (q₁ - q₂)‖ := norm_sub_le _ _
    _ ≤ ‖tangentProj q₁ (gradient J q₁ - gradient J q₂)‖ +
          ‖inner ℝ (q₁ - q₂) (gradient J q₂) • q₁‖ +
          ‖inner ℝ q₂ (gradient J q₂) • (q₁ - q₂)‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ Cg * ‖q₁ - q₂‖ + M * ‖q₁ - q₂‖ + M * ‖q₁ - q₂‖ :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = (Cg + 2 * M) * ‖q₁ - q₂‖ := by ring

end SmoothnessAndGradient

end Papers.arxiv_2606_22406
