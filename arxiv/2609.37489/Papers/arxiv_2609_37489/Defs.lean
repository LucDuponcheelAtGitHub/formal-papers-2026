module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Definitions for Two-Stage Stochastic Facility Location with Endogenous Demand Learning

Core definitions and canonical carriers for Abtahi, Rahimian, and Khademi,
*A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
(`arXiv:2609.37489v1`):

1. **Standard normal loss and feasible sets**: `normalLoss` (`Ψ`), `facilitySet` (`X`), and
   `learningBox` (`N = [0, b]^k`).
2. **Second-stage recourse LP and dual**: `recourseFeasible`, `recourseCost`, `recourseCostTop`,
   `totalRecourseCost`, `recourseDualFeasible`, `cExt`, `recourseIntercept`, `recourseThreshold`,
   and `recourseMaxAffine`.
3. **Endogenous standard deviation learning and benchmark**: `IsLearningStdDev` (Assumption 1),
   `benchmarkStdDev` (`σ / √(1 + ω n)`), and `isLearningStdDev_benchmarkStdDev`.
4. **Abstract model, customer subproblem, and regularity/stationarity notions**:
   `abstractNonlinearTerm`, `abstractNonlinearObj`, `abstractObj`, `facilityLocationLearningObj`,
   `customerSubproblemObj`, `HasQuadraticGrowthAt`, `IsBlockwiseLocalMin`, `blockStationarySet`,
   `IsLocalRegularAt`, `IsLocalStableAt`, and `IsProximalBCDSeq`.
5. **SAA, PWLA, and evaluation metrics**: `saaNonlinearObj`, `saaObj`, `pwlInterp`, `pwlObj`,
   `pwlBlockStationarySet`, `valueOfLearning`, and `algGap`.

## Main declarations

- `Papers.arxiv_2609_37489.normalLoss`
- `Papers.arxiv_2609_37489.facilitySet`
- `Papers.arxiv_2609_37489.learningBox`
- `Papers.arxiv_2609_37489.recourseCost`
- `Papers.arxiv_2609_37489.recourseMaxAffine`
- `Papers.arxiv_2609_37489.IsLearningStdDev`
- `Papers.arxiv_2609_37489.benchmarkStdDev`
- `Papers.arxiv_2609_37489.abstractObj`
- `Papers.arxiv_2609_37489.customerSubproblemObj`
- `Papers.arxiv_2609_37489.IsBlockwiseLocalMin`
- `Papers.arxiv_2609_37489.blockStationarySet`
- `Papers.arxiv_2609_37489.IsProximalBCDSeq`
- `Papers.arxiv_2609_37489.saaObj`
- `Papers.arxiv_2609_37489.pwlInterp`
- `Papers.arxiv_2609_37489.pwlObj`

## Source correspondence

- `eq: FL_DI_first`, `eq: FL_DI_second`: `facilitySet`, `recourseFeasible`, `recourseCost`,
  `totalRecourseCost`.
- `assum:properties`: `IsLearningStdDev`; `sec: design`: `benchmarkStdDev`.
- `prop: recourse_j`, `eq:Psi`, `eq: abstract_model`, `eq: abstract_model_f`: `normalLoss`,
  `cExt`, `recourseIntercept`, `recourseThreshold`, `recourseMaxAffine`, `abstractNonlinearObj`,
  `abstractObj`, `facilityLocationLearningObj`.
- `assum:regularity`, `eq:subproblem`: `IsLocalRegularAt`, `customerSubproblemObj`.
- `eq:x_step`, `eq: n_step`, `assum:stability`, `alg:bcd`: `IsLocalStableAt`, `IsProximalBCDSeq`.
- `def: quadratic_growth`, `def:local_min`, `eq: abstract_SAA`, `eq: pwl`,
  `thm:saa_stationary_consistency`, `thm:pwl_stationary_consistency`: `HasQuadraticGrowthAt`,
  `IsBlockwiseLocalMin`, `blockStationarySet`, `saaObj`, `pwlInterp`, `pwlObj`,
  `pwlBlockStationarySet`.
- `eq: VoL`, `sec: comp`: `valueOfLearning`, `algGap`.

## Formalization Notes

None in definitions (see `README.md#formalization-notes` for compiled statement discrepancies).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### Standard Normal Loss Function `Ψ` -/

/-- The standard normal linear-loss function `Ψ(z) = z Φ(z) + φ(z)`, where `Φ` and `φ` are
the standard Gaussian cumulative distribution function and density. -/
@[expose] noncomputable def normalLoss (z : ℝ) : ℝ :=
  z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z

/-- Definitional unfolding of `normalLoss`. -/
theorem normalLoss_def (z : ℝ) :
    normalLoss z = z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z := rfl

/-- `Ψ(z) - z Φ(z) = φ(z)`. -/
@[simp, grind =]
theorem normalLoss_sub_mul_cdf (z : ℝ) :
    normalLoss z - z * cdf (gaussianReal 0 1) z = gaussianPDFReal 0 1 z := by
  simp [normalLoss]

/-- The derivative of `normalLoss` at `z` is `Φ(z) = cdf (gaussianReal 0 1) z`. -/
theorem hasDerivAt_normalLoss (z : ℝ) :
    HasDerivAt normalLoss (cdf (gaussianReal 0 1) z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * cdf (gaussianReal 0 1) t)
      (1 * cdf (gaussianReal 0 1) z + z * gaussianPDFReal 0 1 z) z :=
    (hasDerivAt_id z).mul (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z)
  have h2 : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
    simpa [sub_zero, NNReal.coe_one, div_one] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
  have hadd : HasDerivAt normalLoss
      ((1 * cdf (gaussianReal 0 1) z + z * gaussianPDFReal 0 1 z) +
        (-z * gaussianPDFReal 0 1 z)) z := h1.fun_add h2
  exact hadd.congr_deriv (by ring)

/-- `normalLoss` is differentiable on `ℝ`. -/
theorem differentiable_normalLoss : Differentiable ℝ normalLoss :=
  fun z ↦ (hasDerivAt_normalLoss z).differentiableAt

/-- `normalLoss` is continuous on `ℝ`. -/
theorem continuous_normalLoss : Continuous normalLoss :=
  differentiable_normalLoss.continuous

/-- The derivative of `normalLoss` is `cdf (gaussianReal 0 1)`. -/
@[simp, grind =]
theorem deriv_normalLoss (z : ℝ) :
    deriv normalLoss z = cdf (gaussianReal 0 1) z :=
  (hasDerivAt_normalLoss z).deriv

/-- `normalLoss` is `C¹` on `ℝ`. -/
theorem contDiff_normalLoss_one : ContDiff ℝ 1 normalLoss := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_normalLoss, ?_⟩
  rw [show deriv normalLoss = cdf (gaussianReal 0 1) from funext deriv_normalLoss]
  exact continuous_iff_continuousAt.2 fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- `normalLoss` is strictly increasing on `ℝ`. -/
theorem strictMono_normalLoss : StrictMono normalLoss :=
  strictMono_of_deriv_pos fun z ↦ by
    rw [deriv_normalLoss]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- `normalLoss` is monotone on `ℝ`. -/
theorem monotone_normalLoss : Monotone normalLoss :=
  strictMono_normalLoss.monotone

/-- `normalLoss` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_normalLoss : LipschitzWith 1 normalLoss := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_normalLoss fun z ↦ ?_
  rw [deriv_normalLoss, Real.nnNorm_of_nonneg (cdf_nonneg (gaussianReal 0 1) z)]
  exact_mod_cast cdf_le_one (gaussianReal 0 1) z

/-- `normalLoss` is convex on `ℝ`. -/
theorem convexOn_normalLoss : ConvexOn ℝ Set.univ normalLoss := by
  refine MonotoneOn.convexOn_of_deriv convex_univ differentiable_normalLoss.continuous.continuousOn
    differentiable_normalLoss.differentiableOn fun x _ y _ hxy ↦ ?_
  simp only [deriv_normalLoss]
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hxy

private lemma intervalIntegral_neg_mul_gaussianPDFReal (a b : ℝ) :
    ∫ t in a..b, (-t) * gaussianPDFReal 0 1 t =
      gaussianPDFReal 0 1 b - gaussianPDFReal 0 1 a := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (gaussianPDFReal 0 1) ((-t) * gaussianPDFReal 0 1 t) t := fun t _ ↦ by
    simpa [sub_zero, NNReal.coe_one, div_one] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
  have hint : IntervalIntegrable (fun t ↦ (-t) * gaussianPDFReal 0 1 t) volume a b :=
    ((continuous_id.neg).mul (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- `normalLoss` is strictly positive everywhere on `ℝ`. -/
theorem normalLoss_pos (z : ℝ) : 0 < normalLoss z := by
  rw [normalLoss_def]
  by_cases hz : 0 ≤ z
  · have h1 : 0 ≤ z * cdf (gaussianReal 0 1) z :=
      mul_nonneg hz (cdf_nonneg (gaussianReal 0 1) z)
    have h2 : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
    linarith
  · push Not at hz
    have htail : ∀ y < z - 1,
        (1 / 4 : ℝ) * gaussianPDFReal 0 1 (z - 1) ≤
          (gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 y) +
            z * (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) y) := by
      intro y hy
      have hsub1 : ∫ t in y..z, (-t) * gaussianPDFReal 0 1 t =
          gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 y :=
        intervalIntegral_neg_mul_gaussianPDFReal y z
      have hsub2 : ∫ t in y..z, (-z) * gaussianPDFReal 0 1 t =
          (-z) * (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) y) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal,
          TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero z,
          TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero y]
        simp only [sub_zero, NNReal.coe_one, mul_one]
        ring
      have hdiff : ∫ t in y..z, (z - t) * gaussianPDFReal 0 1 t =
          (gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 y) +
            z * (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) y) := by
        have hint1 : IntervalIntegrable (fun t ↦ (-t) * gaussianPDFReal 0 1 t) volume y z :=
          ((continuous_id.neg).mul (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable y z
        have hint2 : IntervalIntegrable (fun t ↦ (-z) * gaussianPDFReal 0 1 t) volume y z :=
          (continuous_const.mul (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable y z
        have heq : (fun t ↦ (z - t) * gaussianPDFReal 0 1 t) =
            fun t ↦ (-t) * gaussianPDFReal 0 1 t - (-z) * gaussianPDFReal 0 1 t := by
          ext t; ring
        rw [heq, intervalIntegral.integral_sub hint1 hint2, hsub1, hsub2]
        ring
      rw [← hdiff]
      have hsplit : ∫ t in y..z, (z - t) * gaussianPDFReal 0 1 t =
          (∫ t in y..(z - 1 / 2), (z - t) * gaussianPDFReal 0 1 t) +
            (∫ t in (z - 1 / 2)..z, (z - t) * gaussianPDFReal 0 1 t) := by
        symm
        apply intervalIntegral.integral_add_adjacent_intervals
        · exact ((continuous_const.sub continuous_id).mul
            (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable _ _
        · exact ((continuous_const.sub continuous_id).mul
            (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable _ _
      have hnonneg2 : 0 ≤ ∫ t in (z - 1 / 2)..z, (z - t) * gaussianPDFReal 0 1 t := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht
        exact mul_nonneg (sub_nonneg.2 ht.2) (gaussianPDFReal_nonneg 0 1 t)
      have hsplit1 : ∫ t in y..(z - 1 / 2), (z - t) * gaussianPDFReal 0 1 t =
          (∫ t in y..(z - 1), (z - t) * gaussianPDFReal 0 1 t) +
            (∫ t in (z - 1)..(z - 1 / 2), (z - t) * gaussianPDFReal 0 1 t) := by
        symm
        apply intervalIntegral.integral_add_adjacent_intervals
        · exact ((continuous_const.sub continuous_id).mul
            (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable _ _
        · exact ((continuous_const.sub continuous_id).mul
            (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable _ _
      have hnonneg1 : 0 ≤ ∫ t in y..(z - 1), (z - t) * gaussianPDFReal 0 1 t := by
        apply intervalIntegral.integral_nonneg hy.le
        intro t ht
        exact mul_nonneg (sub_nonneg.2 (by linarith [ht.2])) (gaussianPDFReal_nonneg 0 1 t)
      have hmid : (1 / 4 : ℝ) * gaussianPDFReal 0 1 (z - 1) ≤
          ∫ t in (z - 1)..(z - 1 / 2), (z - t) * gaussianPDFReal 0 1 t := by
        have hconst : (1 / 4 : ℝ) * gaussianPDFReal 0 1 (z - 1) =
            ∫ _t in (z - 1)..(z - 1 / 2), (1 / 2 : ℝ) * gaussianPDFReal 0 1 (z - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [hconst]
        apply intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable _ _)
          (((continuous_const.sub continuous_id).mul
            (by rw [gaussianPDFReal_def]; fun_prop)).intervalIntegrable _ _)
        intro t ht
        have hzt : (1 / 2 : ℝ) ≤ z - t := by linarith [ht.2]
        have hpdf : gaussianPDFReal 0 1 (z - 1) ≤ gaussianPDFReal 0 1 t := by
          have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
          rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 (z - 1),
            ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 t]
          exact hanti (show (0 : ℝ) ≤ -t by linarith [ht.2])
            (show (0 : ℝ) ≤ -(z - 1) by linarith [ht.1]) (by linarith [ht.1])
        change (1 / 2 : ℝ) * gaussianPDFReal 0 1 (z - 1) ≤ (z - t) * gaussianPDFReal 0 1 t
        exact mul_le_mul hzt hpdf (gaussianPDFReal_nonneg 0 1 (z - 1)) (by linarith)
      linarith
    have hc_pos : 0 < (1 / 4 : ℝ) * gaussianPDFReal 0 1 (z - 1) := by
      have hpdf := gaussianPDFReal_pos 0 1 (z - 1) one_ne_zero
      positivity
    have hlim_pdf : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
      have hcc := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atBot_le_cocompact
      have hdiv : Tendsto (fun y : ℝ ↦ (y * gaussianPDFReal 0 1 y) * y⁻¹) atBot (𝓝 (0 * 0)) :=
        hcc.mul tendsto_inv_atBot_zero
      rw [mul_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
      field_simp [hy.ne]
    have hlim_cdf : Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) :=
      tendsto_cdf_atBot (gaussianReal 0 1)
    have hlim_rhs : Tendsto (fun y : ℝ ↦ (gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 y) +
        z * (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) y)) atBot
        (𝓝 (gaussianPDFReal 0 1 z + z * cdf (gaussianReal 0 1) z)) := by
      simpa using (tendsto_const_nhds.sub hlim_pdf).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim_cdf))
    have hle : (1 / 4 : ℝ) * gaussianPDFReal 0 1 (z - 1) ≤
        gaussianPDFReal 0 1 z + z * cdf (gaussianReal 0 1) z :=
      ge_of_tendsto hlim_rhs ((eventually_lt_atBot (z - 1)).mono htail)
    linarith

/-- `normalLoss` is nonnegative everywhere on `ℝ`. -/
theorem normalLoss_nonneg (z : ℝ) : 0 ≤ normalLoss z :=
  (normalLoss_pos z).le

/-! ### Feasible Sets for Facility Locations and Learning Effort -/

/-- Binary cardinality-constrained facility location feasible set
`X = {x ∈ {0, 1}^m | ∑ i, x i ≤ p}` in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def facilitySet (m p : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ (p : ℝ)}

/-- Definitional unfolding of `facilitySet`. -/
theorem facilitySet_def (m p : ℕ) :
    facilitySet m p = {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ (p : ℝ)} := rfl

/-- Membership characterization for `facilitySet`. -/
@[simp, grind =]
theorem mem_facilitySet_iff {m p : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ facilitySet m p ↔ (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ (p : ℝ) := Iff.rfl

/-- The all-zero vector belongs to `facilitySet m p`, so `facilitySet m p` is nonempty. -/
theorem zero_mem_facilitySet (m p : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ facilitySet m p := by
  refine ⟨fun _ ↦ Or.inl rfl, ?_⟩
  simp

/-- `facilitySet m p` is nonempty. -/
theorem nonempty_facilitySet (m p : ℕ) : (facilitySet m p).Nonempty :=
  ⟨0, zero_mem_facilitySet m p⟩

/-- `facilitySet m p` is finite. -/
theorem finite_facilitySet (m p : ℕ) : (facilitySet m p).Finite := by
  refine Set.Finite.of_finite_image (f := fun x : EuclideanSpace ℝ (Fin m) ↦
    fun i : Fin m ↦ x i = 1) (Set.toFinite _) fun a ha b hb hab ↦ ?_
  ext i
  have hfun : (a i = 1) = (b i = 1) := congrFun hab i
  rcases ha.1 i with ha0 | ha1 <;> rcases hb.1 i with hb0 | hb1
  · rw [ha0, hb0]
  · have : a i = 1 := by simp [hfun, hb1]
    linarith
  · have : b i = 1 := by simp [← hfun, ha1]
    linarith
  · rw [ha1, hb1]

/-- `facilitySet m p` is compact. -/
theorem isCompact_facilitySet (m p : ℕ) : IsCompact (facilitySet m p) :=
  (finite_facilitySet m p).isCompact

/-- `facilitySet m p` is closed. -/
theorem isClosed_facilitySet (m p : ℕ) : IsClosed (facilitySet m p) :=
  (finite_facilitySet m p).isClosed

/-- Nonnegativity of entries of `x ∈ facilitySet m p`. -/
theorem facilitySet_nonneg {m p : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ facilitySet m p) (i : Fin m) : 0 ≤ x i := by
  rcases hx.1 i with h0 | h1 <;> linarith

/-- Box constraint `N = [0, b]^k` for continuous learning efforts in
`EuclideanSpace ℝ (Fin k)`. -/
@[expose] def learningBox (k : ℕ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {n | ∀ j, n j ∈ Set.Icc 0 b}

/-- Definitional unfolding of `learningBox`. -/
theorem learningBox_def (k : ℕ) (b : ℝ) :
    learningBox k b = {n | ∀ j, n j ∈ Set.Icc 0 b} := rfl

/-- Membership characterization for `learningBox`. -/
@[simp, grind =]
theorem mem_learningBox_iff {k : ℕ} {b : ℝ} {n : EuclideanSpace ℝ (Fin k)} :
    n ∈ learningBox k b ↔ ∀ j, n j ∈ Set.Icc 0 b := Iff.rfl

/-- `learningBox k b` is nonempty whenever `0 ≤ b`. -/
theorem nonempty_learningBox {k : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    (learningBox k b).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hb⟩⟩

/-- `learningBox k b` is convex. -/
theorem convex_learningBox (k : ℕ) (b : ℝ) : Convex ℝ (learningBox k b) := by
  intro x hx y hy a b' ha hb' hab j
  have h1 := hx j
  have h2 := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [h1.1, h2.1], ?_⟩
  have hsum : a * x j + b' * y j ≤ a * b + b' * b :=
    add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb')
  linarith [show a * b + b' * b = b by rw [← add_mul, hab, one_mul]]

/-- `learningBox k b` is closed. -/
theorem isClosed_learningBox (k : ℕ) (b : ℝ) : IsClosed (learningBox k b) := by
  have heq : learningBox k b =
      ⋂ j : Fin k, (fun n : EuclideanSpace ℝ (Fin k) ↦ n j) ⁻¹' Set.Icc 0 b := by
    ext n; simp [learningBox]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

/-- `learningBox k b` is compact. -/
theorem isCompact_learningBox (k : ℕ) (b : ℝ) : IsCompact (learningBox k b) := by
  by_cases hb : 0 ≤ b
  · have hsub : learningBox k b ⊆ Metric.closedBall 0 (√k * b) := by
      intro n hn
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖n‖ ^ 2 ≤ (√k * b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin k, ‖n j‖ ^ 2
            ≤ ∑ _j : Fin k, b ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hj := hn j
              rw [Real.norm_of_nonneg hj.1]
              exact sq_le_sq' (by linarith [hj.1]) hj.2
          _ = k * b ^ 2 := by simp
          _ = (√k * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      exact le_of_sq_le_sq hsq (by positivity)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (√k * b)).of_isClosed_subset
      (isClosed_learningBox k b) hsub
  · by_cases hk : k = 0
    · subst hk
      exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
    · have hemp : learningBox k b = ∅ := by
        ext n
        simp only [mem_learningBox_iff, mem_Icc, mem_empty_iff_false, iff_false,
          not_forall, not_and]
        let _ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
        exact ⟨Classical.arbitrary (Fin k), fun h0 hb' ↦ hb (h0.trans hb')⟩
      rw [hemp]
      exact isCompact_empty

/-! ### Second-Stage Recourse LP, Dual, and Max-Affine Form -/

/-- Feasible set for the single-customer second-stage recourse linear program
(with allocation `y : Fin m → ℝ` and unmet demand `s : ℝ`). -/
@[expose] def recourseFeasible (m : ℕ) (D : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) :
    Set ((Fin m → ℝ) × ℝ) :=
  {ys | (∀ i, 0 ≤ ys.1 i ∧ ys.1 i ≤ D i * x i) ∧ 0 ≤ ys.2 ∧ ∑ i, ys.1 i + ys.2 = ξ}

/-- Definitional unfolding of `recourseFeasible`. -/
theorem recourseFeasible_def (m : ℕ) (D : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) :
    recourseFeasible m D x ξ =
      {ys | (∀ i, 0 ≤ ys.1 i ∧ ys.1 i ≤ D i * x i) ∧ 0 ≤ ys.2 ∧ ∑ i, ys.1 i + ys.2 = ξ} := rfl

/-- Membership characterization for `recourseFeasible`. -/
@[simp, grind =]
theorem mem_recourseFeasible_iff {m : ℕ} {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ} {ys : (Fin m → ℝ) × ℝ} :
    ys ∈ recourseFeasible m D x ξ ↔
      (∀ i, 0 ≤ ys.1 i ∧ ys.1 i ≤ D i * x i) ∧ 0 ≤ ys.2 ∧ ∑ i, ys.1 i + ys.2 = ξ := Iff.rfl

/-- Real-valued optimal cost of the single-customer second-stage recourse LP (returning `0` on
infeasible inputs; see `recourseCostTop` for the extended-real guard). -/
@[expose] noncomputable def recourseCost (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) : ℝ :=
  sInf {v | ∃ ys ∈ recourseFeasible m D x ξ, v = ∑ i, c i * ys.1 i + c0 * ys.2}

/-- Definitional unfolding of `recourseCost`. -/
theorem recourseCost_def (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) :
    recourseCost m c c0 D x ξ =
      sInf {v | ∃ ys ∈ recourseFeasible m D x ξ, v = ∑ i, c i * ys.1 i + c0 * ys.2} := rfl

/-- Extended-real optimal cost of the single-customer second-stage recourse LP, taking `⊤` when
the feasible region is empty (e.g., when `ξ < 0`). -/
@[expose] noncomputable def recourseCostTop (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) : EReal :=
  ⨅ ys ∈ recourseFeasible m D x ξ, ((∑ i, c i * ys.1 i + c0 * ys.2 : ℝ) : EReal)

/-- Definitional unfolding of `recourseCostTop`. -/
theorem recourseCostTop_def (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) :
    recourseCostTop m c c0 D x ξ =
      ⨅ ys ∈ recourseFeasible m D x ξ, ((∑ i, c i * ys.1 i + c0 * ys.2 : ℝ) : EReal) := rfl

/-- Total second-stage recourse cost summed across all customers `j : Fin k`. -/
@[expose] noncomputable def totalRecourseCost (m k : ℕ) (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ)
    (D : Fin m → Fin k → ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, recourseCost m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x (ξ j)

/-- Definitional unfolding of `totalRecourseCost`. -/
theorem totalRecourseCost_def (m k : ℕ) (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ)
    (D : Fin m → Fin k → ℝ) (x : EuclideanSpace ℝ (Fin m)) (ξ : Fin k → ℝ) :
    totalRecourseCost m k c c0 D x ξ =
      ∑ j : Fin k, recourseCost m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x (ξ j) := rfl

/-- Dual feasible set `{ (α, β) | β ≤ c0 ∧ ∀ i, α i ≤ 0 ∧ β + α i ≤ c i }` for the
single-customer recourse LP. -/
@[expose] def recourseDualFeasible (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) : Set ((Fin m → ℝ) × ℝ) :=
  {αβ | αβ.2 ≤ c0 ∧ ∀ i, αβ.1 i ≤ 0 ∧ αβ.2 + αβ.1 i ≤ c i}

/-- Definitional unfolding of `recourseDualFeasible`. -/
theorem recourseDualFeasible_def (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) :
    recourseDualFeasible m c c0 =
      {αβ | αβ.2 ≤ c0 ∧ ∀ i, αβ.1 i ≤ 0 ∧ αβ.2 + αβ.1 i ≤ c i} := rfl

/-- Membership characterization for `recourseDualFeasible`. -/
@[simp, grind =]
theorem mem_recourseDualFeasible_iff {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ}
    {αβ : (Fin m → ℝ) × ℝ} :
    αβ ∈ recourseDualFeasible m c c0 ↔
      αβ.2 ≤ c0 ∧ ∀ i, αβ.1 i ≤ 0 ∧ αβ.2 + αβ.1 i ≤ c i := Iff.rfl

/-- Prepends `c0` at index `0` to the facility cost vector `c : Fin m → ℝ`. -/
@[expose] def cExt {m : ℕ} (c0 : ℝ) (c : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons c0 c

/-- At `0`, `cExt c0 c 0 = c0`. -/
@[simp, grind =]
theorem cExt_zero {m : ℕ} (c0 : ℝ) (c : Fin m → ℝ) : cExt c0 c 0 = c0 := rfl

/-- At `i.succ`, `cExt c0 c i.succ = c i`. -/
@[simp, grind =]
theorem cExt_succ {m : ℕ} (c0 : ℝ) (c : Fin m → ℝ) (i : Fin m) : cExt c0 c i.succ = c i := rfl

/-- Intercept `a_k(x) = ∑_{i ≥ k} D_i (c_i - c_k) x_i` for `k : Fin (m + 1)` (with `a_m(x) = 0`).
-/
@[expose] def recourseIntercept (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if k.1 ≤ i.1 then D i * (c i - cExt c0 c k) * x i else 0

/-- Definitional unfolding of `recourseIntercept`. -/
theorem recourseIntercept_def (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin (m + 1)) :
    recourseIntercept m c c0 D x k =
      ∑ i : Fin m, if k.1 ≤ i.1 then D i * (c i - cExt c0 c k) * x i else 0 := rfl

/-- At `k = Fin.last m`, `recourseIntercept` vanishes identically. -/
@[simp, grind =]
theorem recourseIntercept_last (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    recourseIntercept m c c0 D x (Fin.last m) = 0 := by
  simp only [recourseIntercept]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h (Nat.not_le_of_lt i.isLt)

/-- Breakpoint threshold `ξ̂_k(x) = ∑_{i ≥ k} D_i x_i` for `k : Fin (m + 1)` (zero at
`Fin.last m`). -/
@[expose] def recourseThreshold (m : ℕ) (D : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (k : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if k.1 ≤ i.1 then D i * x i else 0

/-- Definitional unfolding of `recourseThreshold`. -/
theorem recourseThreshold_def (m : ℕ) (D : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (k : Fin (m + 1)) :
    recourseThreshold m D x k = ∑ i : Fin m, if k.1 ≤ i.1 then D i * x i else 0 := rfl

/-- At `k = Fin.last m`, `recourseThreshold` vanishes identically. -/
@[simp, grind =]
theorem recourseThreshold_last (m : ℕ) (D : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    recourseThreshold m D x (Fin.last m) = 0 := by
  simp only [recourseThreshold]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h (Nat.not_le_of_lt i.isLt)

/-- Closed-form max-affine recourse function `max_{k=0}^m (a_k(x) + c_k ξ)`, agreeing with
`recourseCost` on `ξ ≥ 0` and extending linearly for `ξ < 0`. -/
@[expose] def recourseMaxAffine (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦
    recourseIntercept m c c0 D x k + cExt c0 c k * ξ

/-- Definitional unfolding of `recourseMaxAffine`. -/
theorem recourseMaxAffine_def (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) :
    recourseMaxAffine m c c0 D x ξ =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦
        recourseIntercept m c c0 D x k + cExt c0 c k * ξ := rfl

/-! ### Standard Deviation Learning Function and Benchmark -/

/-- Structural properties of a customer standard deviation function `h(n; σ)` (Assumption 1):
positive, strictly convex, decreasing, and `C¹` in `n ≥ 0` for each `σ > 0`, with
`∂h/∂σ > 0` and `∂²h/(∂n ∂σ) < 0` on `[0, ∞) × (0, ∞)`. -/
@[expose] def IsLearningStdDev (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ σ > 0, ∀ n ≥ 0, 0 < h n σ) ∧
    (∀ σ > 0, StrictConvexOn ℝ (Set.Ici 0) (fun n ↦ h n σ)) ∧
    (∀ σ > 0, AntitoneOn (fun n ↦ h n σ) (Set.Ici 0)) ∧
    (∀ σ > 0, ContDiffOn ℝ 1 (fun n ↦ h n σ) (Set.Ici 0)) ∧
    (∀ n ≥ 0, ∀ σ > 0, DifferentiableAt ℝ (fun s ↦ h n s) σ ∧ 0 < deriv (fun s ↦ h n s) σ) ∧
    (∀ n ≥ 0, ∀ σ > 0, DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ h t s) σ) n ∧
      deriv (fun t ↦ deriv (fun s ↦ h t s) σ) n < 0)

/-- Definitional unfolding of `IsLearningStdDev`. -/
theorem isLearningStdDev_def (h : ℝ → ℝ → ℝ) :
    IsLearningStdDev h ↔
      (∀ σ > 0, ∀ n ≥ 0, 0 < h n σ) ∧
      (∀ σ > 0, StrictConvexOn ℝ (Set.Ici 0) (fun n ↦ h n σ)) ∧
      (∀ σ > 0, AntitoneOn (fun n ↦ h n σ) (Set.Ici 0)) ∧
      (∀ σ > 0, ContDiffOn ℝ 1 (fun n ↦ h n σ) (Set.Ici 0)) ∧
      (∀ n ≥ 0, ∀ σ > 0, DifferentiableAt ℝ (fun s ↦ h n s) σ ∧ 0 < deriv (fun s ↦ h n s) σ) ∧
      (∀ n ≥ 0, ∀ σ > 0, DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ h t s) σ) n ∧
        deriv (fun t ↦ deriv (fun s ↦ h t s) σ) n < 0) := Iff.rfl

/-- Canonical benchmark standard deviation function `h(n; σ) = σ / √(1 + ω n)` for `ω > 0`. -/
@[expose] noncomputable def benchmarkStdDev (ω n σ : ℝ) : ℝ :=
  σ / Real.sqrt (1 + ω * n)

/-- Definitional unfolding of `benchmarkStdDev`. -/
theorem benchmarkStdDev_def (ω n σ : ℝ) :
    benchmarkStdDev ω n σ = σ / Real.sqrt (1 + ω * n) := rfl

private lemma hasDerivAt_inv_sqrt_one_add {ω n : ℝ} (hpos : 0 < 1 + ω * n) :
    HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + ω * t))⁻¹)
      (-(ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) n := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + ω * t) ω n := by
    simpa using ((hasDerivAt_id n).const_mul ω).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + ω * t))
      (ω / (2 * Real.sqrt (1 + ω * n))) n :=
    h1.sqrt hpos.ne'
  have hsqrt_ne : Real.sqrt (1 + ω * n) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hinv := h2.inv hsqrt_ne
  convert hinv using 1
  field_simp
  rw [Real.sq_sqrt hpos.le]

/-- The benchmark learning standard deviation `σ / √(1 + ω n)` (`ω > 0`) satisfies all
structural conditions of `IsLearningStdDev`. -/
theorem isLearningStdDev_benchmarkStdDev {ω : ℝ} (hω : 0 < ω) :
    IsLearningStdDev (benchmarkStdDev ω) := by
  have hpos_arg : ∀ n ≥ (0 : ℝ), 0 < 1 + ω * n := fun n hn ↦ by positivity
  have hderiv_n : ∀ σ, ∀ n ≥ (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ benchmarkStdDev ω t σ)
        (-(σ * ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹) n := by
    intro σ n hn
    have hd := (hasDerivAt_inv_sqrt_one_add (hpos_arg n hn)).const_mul σ
    convert hd using 1
    · ext t; simp [benchmarkStdDev, div_eq_mul_inv]
    · ring
  have hanti : ∀ σ > 0, AntitoneOn (fun n ↦ benchmarkStdDev ω n σ) (Set.Ici 0) := by
    intro σ hσ x hx y hy hxy
    simp only [benchmarkStdDev]
    exact div_le_div_of_nonneg_left hσ.le (Real.sqrt_pos.2 (hpos_arg x hx))
      (Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hxy hω.le]))
  have hstrict_deriv : ∀ σ > 0,
      StrictMonoOn (fun n ↦ -(σ * ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹)
        (Set.Ici 0) := by
    intro σ hσ x hx y hy hxy
    have hxpos : 0 < 1 + ω * x := hpos_arg x hx
    have hypos : 0 < 1 + ω * y := hpos_arg y hy
    have hlt1 : 1 + ω * x < 1 + ω * y := by linarith [mul_lt_mul_of_pos_left hxy hω]
    have hinv : (1 + ω * y)⁻¹ < (1 + ω * x)⁻¹ := inv_strictAnti₀ hxpos hlt1
    have hsqrt : (Real.sqrt (1 + ω * y))⁻¹ < (Real.sqrt (1 + ω * x))⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.2 hxpos) (Real.sqrt_lt_sqrt hxpos.le hlt1)
    have hprod : (1 + ω * y)⁻¹ * (Real.sqrt (1 + ω * y))⁻¹ <
        (1 + ω * x)⁻¹ * (Real.sqrt (1 + ω * x))⁻¹ :=
      mul_lt_mul' hinv.le hsqrt (by positivity) (by positivity)
    nlinarith [mul_pos hσ hω]
  refine ⟨fun σ hσ n hn ↦ div_pos hσ (Real.sqrt_pos.2 (hpos_arg n hn)), ?_, hanti, ?_, ?_, ?_⟩
  · intro σ hσ
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_
    · exact continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt)
        fun x hx ↦ (Real.sqrt_pos.2 (hpos_arg x hx)).ne'
    · intro x hx y hy hxy
      rw [(hderiv_n σ x (interior_subset hx)).deriv,
        (hderiv_n σ y (interior_subset hy)).deriv]
      exact hstrict_deriv σ hσ (interior_subset hx) (interior_subset hy) hxy
  · intro σ hσ
    have hlin : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 + ω * t) (Set.Ici 0) :=
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
    have hsqrt : ContDiffOn ℝ 1 (fun t : ℝ ↦ Real.sqrt (1 + ω * t)) (Set.Ici 0) :=
      hlin.sqrt fun t ht ↦ (hpos_arg t ht).ne'
    exact contDiffOn_const.div hsqrt fun t ht ↦ (Real.sqrt_pos.2 (hpos_arg t ht)).ne'
  · intro n hn σ hσ
    have hd : HasDerivAt (fun s ↦ benchmarkStdDev ω n s)
        (1 / Real.sqrt (1 + ω * n)) σ := by
      simpa [benchmarkStdDev] using (hasDerivAt_id σ).div_const (Real.sqrt (1 + ω * n))
    exact ⟨hd.differentiableAt,
      by rw [hd.deriv]; exact one_div_pos.2 (Real.sqrt_pos.2 (hpos_arg n hn))⟩
  · intro n hn σ hσ
    have heq : (fun t ↦ deriv (fun s ↦ benchmarkStdDev ω t s) σ) =
        fun t ↦ (Real.sqrt (1 + ω * t))⁻¹ := by
      ext t
      have hd : HasDerivAt (fun s ↦ benchmarkStdDev ω t s)
          (1 / Real.sqrt (1 + ω * t)) σ := by
        simpa [benchmarkStdDev] using (hasDerivAt_id σ).div_const (Real.sqrt (1 + ω * t))
      rw [hd.deriv, one_div]
    rw [heq]
    have hd := hasDerivAt_inv_sqrt_one_add (hpos_arg n hn)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have h1 : 0 < 1 + ω * n := hpos_arg n hn
    have h2 : 0 < Real.sqrt (1 + ω * n) := Real.sqrt_pos.2 h1
    have hpos : 0 < (ω / 2) * (1 + ω * n)⁻¹ * (Real.sqrt (1 + ω * n))⁻¹ := by positivity
    linarith

/-! ### Abstract Objective, Customer Subproblem, Regularity, and Stationarity -/

/-- Single-customer nonlinear expected-recourse term
`f_j(x, n_j) = h(n_j; σ) * ∑ i, q_i * Ψ(g_i(x) / h(n_j; σ))`. -/
@[expose] noncomputable def abstractNonlinearTerm {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : ℝ) : ℝ :=
  h n σ * ∑ i : Fin m, q i * normalLoss (g i x / h n σ)

/-- Definitional unfolding of `abstractNonlinearTerm`. -/
theorem abstractNonlinearTerm_def {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : ℝ) :
    abstractNonlinearTerm h q g σ x n =
      h n σ * ∑ i : Fin m, q i * normalLoss (g i x / h n σ) := rfl

/-- Full nonlinear expected-recourse sum `f(x, n) = ∑ j, f_j(x, n_j)` across customers. -/
@[expose] noncomputable def abstractNonlinearObj {m k : ℕ} (h : Fin k → ℝ → ℝ → ℝ)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j : Fin k, abstractNonlinearTerm (h j) (q j) (g j) (σ j) x (n j)

/-- Definitional unfolding of `abstractNonlinearObj`. -/
theorem abstractNonlinearObj_def {m k : ℕ} (h : Fin k → ℝ → ℝ → ℝ)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    abstractNonlinearObj h q g σ x n =
      ∑ j : Fin k, abstractNonlinearTerm (h j) (q j) (g j) (σ j) x (n j) := rfl

/-- Abstract nonconvex MIP objective `F(x, n) = e + dᵀ n + rᵀ x + f(x, n)`. -/
@[expose] noncomputable def abstractObj {m k : ℕ} (e : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  e + (∑ j : Fin k, d j * n j) + inner ℝ r x + abstractNonlinearObj h q g σ x n

/-- Definitional unfolding of `abstractObj`. -/
theorem abstractObj_def {m k : ℕ} (e : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    abstractObj e d r h q g σ x n =
      e + (∑ j : Fin k, d j * n j) + inner ℝ r x + abstractNonlinearObj h q g σ x n := rfl

/-- Two-stage stochastic FLP objective with endogenous demand learning `N(μ_j, h_j(n_j; σ_j)^2)`,
written directly in terms of the installation costs `u`, sampling costs `d`, and expected
second-stage recourse `∫ R(x, ξ) dN(μ, Σ_n)`. -/
@[expose] noncomputable def facilityLocationLearningObj {m k : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (d : Fin k → ℝ)
    (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ) (D : Fin m → Fin k → ℝ)
    (μ : Fin k → ℝ) (h : Fin k → ℝ → ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  inner ℝ u x + (∑ j : Fin k, d j * n j) +
    ∑ j : Fin k, ∫ ξ, recourseMaxAffine m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x ξ
      ∂gaussianReal (μ j) ⟨(h j (n j) (σ j)) ^ 2, sq_nonneg _⟩

/-- Definitional unfolding of `facilityLocationLearningObj`. -/
theorem facilityLocationLearningObj_def {m k : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (d : Fin k → ℝ)
    (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ) (D : Fin m → Fin k → ℝ)
    (μ : Fin k → ℝ) (h : Fin k → ℝ → ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    facilityLocationLearningObj u d c c0 D μ h σ x n =
      inner ℝ u x + (∑ j : Fin k, d j * n j) +
        ∑ j : Fin k, ∫ ξ, recourseMaxAffine m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x ξ
          ∂gaussianReal (μ j) ⟨(h j (n j) (σ j)) ^ 2, sq_nonneg _⟩ := rfl

/-- Univariate customer subproblem objective `φ_j(n_j; d_j, σ_j) = d_j n_j + f_j(x, n_j)`. -/
@[expose] noncomputable def customerSubproblemObj {m : ℕ} (d : ℝ) (h : ℝ → ℝ → ℝ)
    (q : Fin m → ℝ) (g : Fin m → ℝ) (σ n : ℝ) : ℝ :=
  d * n + h n σ * ∑ i : Fin m, q i * normalLoss (g i / h n σ)

/-- Definitional unfolding of `customerSubproblemObj`. -/
theorem customerSubproblemObj_def {m : ℕ} (d : ℝ) (h : ℝ → ℝ → ℝ)
    (q : Fin m → ℝ) (g : Fin m → ℝ) (σ n : ℝ) :
    customerSubproblemObj d h q g σ n =
      d * n + h n σ * ∑ i : Fin m, q i * normalLoss (g i / h n σ) := rfl

/-- Splitting identity `abstractObj = e + ⟨r, x⟩ + ∑ j, customerSubproblemObj`. -/
theorem abstractObj_eq_sum_customerSubproblemObj {m k : ℕ} (e : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    abstractObj e d r h q g σ x n =
      e + inner ℝ r x +
        ∑ j : Fin k, customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x) (σ j) (n j) := by
  simp only [abstractObj, abstractNonlinearObj, abstractNonlinearTerm, customerSubproblemObj,
    Finset.sum_add_distrib]
  ring

/-- Quadratic growth of `φ : E → EReal` at `x₀ ∈ S` on `S`: there exist `ε > 0` and `c > 0`
such that `φ(y) ≥ φ(x₀) + (c / 2) ‖y - x₀‖²` for all `y ∈ S ∩ ball(x₀, ε)`. -/
@[expose] def HasQuadraticGrowthAt {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) (S : Set E) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ y ∈ S ∩ Metric.ball x₀ ε,
      φ x₀ + ((c / 2 * ‖y - x₀‖ ^ 2 : ℝ) : EReal) ≤ φ y

/-- Definitional unfolding of `HasQuadraticGrowthAt`. -/
theorem hasQuadraticGrowthAt_def {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) (S : Set E) (x₀ : E) :
    HasQuadraticGrowthAt φ S x₀ ↔
      x₀ ∈ S ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
      ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ y ∈ S ∩ Metric.ball x₀ ε,
        φ x₀ + ((c / 2 * ‖y - x₀‖ ^ 2 : ℝ) : EReal) ≤ φ y := Iff.rfl

/-- Blockwise local minimum (Definition 3): `x₀ ∈ argmin_{x ∈ X} F(x, n₀)` and `n₀` is a
local minimizer of `F(x₀, ·)` on `N`. -/
@[expose] def IsBlockwiseLocalMin {m k : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (N : Set (EuclideanSpace ℝ (Fin k)))
    (x₀ : EuclideanSpace ℝ (Fin m)) (n₀ : EuclideanSpace ℝ (Fin k)) : Prop :=
  x₀ ∈ X ∧ n₀ ∈ N ∧ (∀ x ∈ X, F x₀ n₀ ≤ F x n₀) ∧
    ∃ ε > (0 : ℝ), ∀ n ∈ N ∩ Metric.ball n₀ ε, F x₀ n₀ ≤ F x₀ n

/-- Definitional unfolding of `IsBlockwiseLocalMin`. -/
theorem isBlockwiseLocalMin_def {m k : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (N : Set (EuclideanSpace ℝ (Fin k)))
    (x₀ : EuclideanSpace ℝ (Fin m)) (n₀ : EuclideanSpace ℝ (Fin k)) :
    IsBlockwiseLocalMin F X N x₀ n₀ ↔
      x₀ ∈ X ∧ n₀ ∈ N ∧ (∀ x ∈ X, F x₀ n₀ ≤ F x n₀) ∧
        ∃ ε > (0 : ℝ), ∀ n ∈ N ∩ Metric.ball n₀ ε, F x₀ n₀ ≤ F x₀ n := Iff.rfl

/-- Set of blockwise stationary points
`{(x, n) ∈ X × N | 0 ∈ ∂_n (F(x, ·) + i_N)(n) ∧ x ∈ argmin_{z ∈ X} F(z, n)}`. -/
@[expose] def blockStationarySet {m k : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (N : Set (EuclideanSpace ℝ (Fin k))) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ N ∧
    (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun n ↦ (F p.1 n : EReal) + VariationalAnalysis.charIndicator N n) p.2 ∧
    ∀ z ∈ X, F p.1 p.2 ≤ F z p.2}

/-- Membership characterization for `blockStationarySet`. -/
@[simp, grind =]
theorem mem_blockStationarySet_iff {m k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)} :
    p ∈ blockStationarySet F X N ↔
      p.1 ∈ X ∧ p.2 ∈ N ∧
      (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun n ↦ (F p.1 n : EReal) + VariationalAnalysis.charIndicator N n) p.2 ∧
      ∀ z ∈ X, F p.1 p.2 ≤ F z p.2 := Iff.rfl

/-- Local regularity condition (Assumption 2): on an open neighborhood `T` of `θ₀`, a
parametrized family `F(θ)` admits blockwise local minima `(x*(θ), n*(θ))` with fixed discrete
decision `x*(θ) = x₀` and interior continuous learning decision `n*(θ)_j ∈ (0, b)`. -/
@[expose] def IsLocalRegularAt {m k : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (T : Set ℝ) (θ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (nStar : ℝ → EuclideanSpace ℝ (Fin k)) : Prop :=
  IsOpen T ∧ θ₀ ∈ T ∧
    ∀ θ ∈ T, IsBlockwiseLocalMin (F θ) X (learningBox k b) x₀ (nStar θ) ∧
      ∀ j, nStar θ j ∈ Set.Ioo 0 b

/-- Definitional unfolding of `IsLocalRegularAt`. -/
theorem isLocalRegularAt_def {m k : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (T : Set ℝ) (θ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (nStar : ℝ → EuclideanSpace ℝ (Fin k)) :
    IsLocalRegularAt F X b T θ₀ x₀ nStar ↔
      IsOpen T ∧ θ₀ ∈ T ∧
      ∀ θ ∈ T, IsBlockwiseLocalMin (F θ) X (learningBox k b) x₀ (nStar θ) ∧
        ∀ j, nStar θ j ∈ Set.Ioo 0 b := Iff.rfl

/-- Local stability condition for the discrete update (Assumption 3): along any sequence `n_k → n̄`,
the discrete iterates stabilize at a constant `x̄ ∈ argmin_{z ∈ X} P(z, n_k)` for `k > K`. -/
@[expose] def IsLocalStableAt {m k : ℕ}
    (P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (x : ℕ → EuclideanSpace ℝ (Fin m)) (n : ℕ → EuclideanSpace ℝ (Fin k))
    (nBar : EuclideanSpace ℝ (Fin k)) : Prop :=
  Tendsto n atTop (𝓝 nBar) →
    ∃ xBar ∈ X, ∃ K : ℕ, ∀ k > K, x k = xBar ∧ ∀ z ∈ X, P xBar (n k) ≤ P z (n k)

/-- Definitional unfolding of `IsLocalStableAt`. -/
theorem isLocalStableAt_def {m k : ℕ}
    (P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (x : ℕ → EuclideanSpace ℝ (Fin m)) (n : ℕ → EuclideanSpace ℝ (Fin k))
    (nBar : EuclideanSpace ℝ (Fin k)) :
    IsLocalStableAt P X x n nBar ↔
      (Tendsto n atTop (𝓝 nBar) →
        ∃ xBar ∈ X, ∃ K : ℕ, ∀ k > K, x k = xBar ∧ ∀ z ∈ X, P xBar (n k) ≤ P z (n k)) :=
  Iff.rfl

/-- Proximal block coordinate descent sequence (Algorithm 1) alternating between
exact global `X`-minimization of `P` and proximal `N`-minimization of `Q`. -/
@[expose] def IsProximalBCDSeq {m k : ℕ}
    (P Q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (N : Set (EuclideanSpace ℝ (Fin k)))
    (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin m)) (n : ℕ → EuclideanSpace ℝ (Fin k)) :
    Prop :=
  n 0 ∈ N ∧ (∀ k, 0 < lam k) ∧
    (∀ k, x (k + 1) ∈ X ∧ ∀ z ∈ X, P (x (k + 1)) (n k) ≤ P z (n k)) ∧
    (∀ k, n (k + 1) ∈ N ∧ ∀ z ∈ N,
      Q (x (k + 1)) (n (k + 1)) + (lam k / 2) * ‖n (k + 1) - n k‖ ^ 2 ≤
        Q (x (k + 1)) z + (lam k / 2) * ‖z - n k‖ ^ 2)

/-- Definitional unfolding of `IsProximalBCDSeq`. -/
theorem isProximalBCDSeq_def {m k : ℕ}
    (P Q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (N : Set (EuclideanSpace ℝ (Fin k)))
    (lam : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin m)) (n : ℕ → EuclideanSpace ℝ (Fin k)) :
    IsProximalBCDSeq P Q X N lam x n ↔
      n 0 ∈ N ∧ (∀ k, 0 < lam k) ∧
      (∀ k, x (k + 1) ∈ X ∧ ∀ z ∈ X, P (x (k + 1)) (n k) ≤ P z (n k)) ∧
      (∀ k, n (k + 1) ∈ N ∧ ∀ z ∈ N,
        Q (x (k + 1)) (n (k + 1)) + (lam k / 2) * ‖n (k + 1) - n k‖ ^ 2 ≤
          Q (x (k + 1)) z + (lam k / 2) * ‖z - n k‖ ^ 2) := Iff.rfl

/-! ### Sample Average Approximation (SAA), Piecewise-Linear Approximation (PWLA), and Metrics -/

/-- Sample-average approximation of the nonlinear expected recourse term using `M` realizations
`ζ 0, ..., ζ (M - 1)`. -/
@[expose] noncomputable def saaNonlinearObj {m k : ℕ} (h : Fin k → ℝ → ℝ → ℝ)
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : Fin k → ℝ) (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ t ∈ Finset.range M,
    ∑ j : Fin k, h j (n j) (σ j) * ∑ i : Fin m, q j i * max 0 (ζ t + g j i x / h j (n j) (σ j))

/-- Definitional unfolding of `saaNonlinearObj`. -/
theorem saaNonlinearObj_def {m k : ℕ} (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    saaNonlinearObj h q g σ ζ M x n =
      ((M : ℝ)⁻¹) * ∑ t ∈ Finset.range M,
        ∑ j : Fin k, h j (n j) (σ j) *
          ∑ i : Fin m, q j i * max 0 (ζ t + g j i x / h j (n j) (σ j)) := rfl

/-- Full SAA objective `F_M(x, n) = e + dᵀ n + rᵀ x + f_M(x, n)`. -/
@[expose] noncomputable def saaObj {m k : ℕ} (e : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  e + (∑ j : Fin k, d j * n j) + inner ℝ r x + saaNonlinearObj h q g σ ζ M x n

/-- Definitional unfolding of `saaObj`. -/
theorem saaObj_def {m k : ℕ} (e : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    saaObj e d r h q g σ ζ M x n =
      e + (∑ j : Fin k, d j * n j) + inner ℝ r x + saaNonlinearObj h q g σ ζ M x n := rfl

/-- Continuous piecewise-linear interpolation of `f : ℝ → ℝ` on sorted breakpoints
`bp 0 < bp 1 < ... < bp M`. -/
@[expose] noncomputable def pwlInterp (bp : ℕ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, _ => f (bp 0)
  | t + 1, f, z =>
    if z ≤ bp t then pwlInterp bp t f z
    else ((bp (t + 1) - z) * f (bp t) + (z - bp t) * f (bp (t + 1))) / (bp (t + 1) - bp t)

/-- Base equation `pwlInterp bp 0 f z = f (bp 0)`. -/
@[simp, grind =]
theorem pwlInterp_zero (bp : ℕ → ℝ) (f : ℝ → ℝ) (z : ℝ) :
    pwlInterp bp 0 f z = f (bp 0) := rfl

/-- Recursive step equation for `pwlInterp`. -/
theorem pwlInterp_succ (bp : ℕ → ℝ) (t : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    pwlInterp bp (t + 1) f z =
      if z ≤ bp t then pwlInterp bp t f z
      else ((bp (t + 1) - z) * f (bp t) + (z - bp t) * f (bp (t + 1))) / (bp (t + 1) - bp t) :=
  rfl

/-- Piecewise-linear approximation objective `S_M(x, n)` built from `pwlInterp bp M normalLoss`. -/
@[expose] noncomputable def pwlObj {m k : ℕ} (e : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) : ℝ :=
  e + (∑ j : Fin k, d j * n j) + inner ℝ r x +
    ∑ j : Fin k, h j (n j) (σ j) *
      ∑ i : Fin m, q j i * pwlInterp bp M normalLoss (g j i x / h j (n j) (σ j))

/-- Definitional unfolding of `pwlObj`. -/
theorem pwlObj_def {m k : ℕ} (e : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m))
    (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (bp : ℕ → ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) (n : EuclideanSpace ℝ (Fin k)) :
    pwlObj e d r h q g σ bp M x n =
      e + (∑ j : Fin k, d j * n j) + inner ℝ r x +
        ∑ j : Fin k, h j (n j) (σ j) *
          ∑ i : Fin m, q j i * pwlInterp bp M normalLoss (g j i x / h j (n j) (σ j)) := rfl

/-- Hybrid PWLA stationary set: `n`-stationarity with respect to `F(x, ·)` and `x`-optimality
with respect to `S_M(·, n)`. -/
@[expose] def pwlBlockStationarySet {m k : ℕ}
    (F S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (N : Set (EuclideanSpace ℝ (Fin k))) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ N ∧
    (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun n ↦ (F p.1 n : EReal) + VariationalAnalysis.charIndicator N n) p.2 ∧
    ∀ z ∈ X, S p.1 p.2 ≤ S z p.2}

/-- Membership characterization for `pwlBlockStationarySet`. -/
@[simp, grind =]
theorem mem_pwlBlockStationarySet_iff {m k : ℕ}
    {F S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)} :
    p ∈ pwlBlockStationarySet F S X N ↔
      p.1 ∈ X ∧ p.2 ∈ N ∧
      (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun n ↦ (F p.1 n : EReal) + VariationalAnalysis.charIndicator N n) p.2 ∧
      ∀ z ∈ X, S p.1 p.2 ≤ S z p.2 := Iff.rfl

/-- Value of learning (VoL) in percentage, `((objNoLearn - objLearn) / objNoLearn) * 100`. -/
@[expose] noncomputable def valueOfLearning (objNoLearn objLearn : ℝ) : ℝ :=
  (objNoLearn - objLearn) / objNoLearn * 100

/-- Definitional unfolding of `valueOfLearning`. -/
theorem valueOfLearning_def (objNoLearn objLearn : ℝ) :
    valueOfLearning objNoLearn objLearn = (objNoLearn - objLearn) / objNoLearn * 100 := rfl

/-- Relative optimality gap of an algorithm's objective value against a reference objective
value. -/
@[expose] noncomputable def algGap (objAlg objRef : ℝ) : ℝ :=
  (objAlg - objRef) / objRef * 100

/-- Definitional unfolding of `algGap`. -/
theorem algGap_def (objAlg objRef : ℝ) :
    algGap objAlg objRef = (objAlg - objRef) / objRef * 100 := rfl

end Papers.arxiv_2609_37489
