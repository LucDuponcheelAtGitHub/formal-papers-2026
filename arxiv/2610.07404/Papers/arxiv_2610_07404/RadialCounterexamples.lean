module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2610_07404.RadialOrders

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Two-Point Radial Thresholds and Counterexamples

This module formalizes Section 2.3.2 of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`), building on
`Papers.«arxiv-2610.07404».RadialOrders`:

1. **Two-point radius laws and multivariate threshold (Proposition 5)**:
   `twoPointRadiusLaw01`, `twoPointRadiusLawAB`, `radialCxThreshold`, and `radial_cx_threshold_iff`
   characterize multivariate convex order for two-point radii by
   $p \le p_{\mathrm{cx}} = \frac{q(b - a)}{1 - a}$.
2. **Stop-loss kernel and projected threshold (Proposition 6)**:
   `radialStopLossKernel`, `radialProjRatio`, `radialProjThreshold`, and
   `projected_radial_threshold_iff` show that the threshold $p_{\mathrm{proj}}$ is attained at an
   interior point $t_0 \in (0, 1)$, satisfies $0 < p_{\mathrm{proj}} < \mathbb{E}[S] < 1$, and
   characterizes $R U_d \lesssim_{\mathrm{1d-proj-cx}} S U_d \iff p \le p_{\mathrm{proj}}$.
3. **Strict threshold gap and radial counterexamples (Proposition 7, Theorem 2, Remark)**:
   `radial_threshold_strict_gap` proves $p_{\mathrm{cx}} < p_{\mathrm{proj}}$ via strict convexity
   of $r \mapsto K_d(t, r)$ on $(t, \infty)$, yielding `radial_two_point_counterexample`,
   `radial_two_point_explicit_witness` (using $x \mapsto (\|x\| - a)_+$), and
   `exists_radial_counterexample_in_dim` in every dimension $d \ge 2$.

## Main declarations

* `Papers.«arxiv-2610.07404».twoPointRadiusLaw01`,
  `Papers.«arxiv-2610.07404».twoPointRadiusLawAB`: two-point radius distributions.
* `Papers.«arxiv-2610.07404».radialCxThreshold`,
  `Papers.«arxiv-2610.07404».radial_cx_threshold_iff`: Proposition 5.
* `Papers.«arxiv-2610.07404».radialStopLossKernel`,
  `Papers.«arxiv-2610.07404».radialProjThreshold`,
  `Papers.«arxiv-2610.07404».projected_radial_threshold_iff`: Proposition 6.
* `Papers.«arxiv-2610.07404».radial_threshold_strict_gap`: Proposition 7.
* `Papers.«arxiv-2610.07404».radial_two_point_counterexample`,
  `Papers.«arxiv-2610.07404».radial_two_point_explicit_witness`,
  `Papers.«arxiv-2610.07404».exists_radial_counterexample_in_dim`: Theorem 2 and Remark 9.

## Source correspondence

* Section 2.3.2, Eq. (8) and Proposition 5: `twoPointRadiusLaw01`, `twoPointRadiusLawAB`,
  `radialCxThreshold`, `radialCxThreshold_bounds`, `radial_cx_threshold_iff`.
* Section 2.3.2, Proposition 6:
  `radialStopLossKernel`, `radialProjRatio`, `radialProjThreshold`,
  `radialProjThreshold_attained`, `projected_radial_threshold_iff`.
* Section 2.3.2, Proposition 7: `radial_threshold_strict_gap`.
* Section 2.3.2, Theorem 2 and Remark 9:
  `radial_thresholds_chain`, `radial_two_point_counterexample`,
  `radial_two_point_explicit_witness`, `exists_radial_counterexample_in_dim`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

private lemma ae_norm_eq_one_of_hasLaw_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    ∀ᵐ ω ∂P, ‖U ω‖ = 1 := by
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [← ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ = 1) hU.aemeasurable hm,
    hU.map_eq]
  exact ae_norm_eq_one_uniformSphereMeasure hd

private lemma integrable_smul_of_hasLaw_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {R : Ω → ℝ} (hR : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    Integrable (fun ω ↦ R ω • U ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ R ω • U ω) P :=
    hR.aestronglyMeasurable.smul hU.aemeasurable.aestronglyMeasurable
  refine hR.norm.mono' hmeas ?_
  filter_upwards [ae_norm_eq_one_of_hasLaw_sphere hd hU] with ω hω
  rw [norm_smul, hω, mul_one]

private lemma map_pair_eq_prod_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR_meas : AEMeasurable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P)
    (hRU : ProbabilityTheory.IndepFun R U P) :
    P.map (fun ω ↦ (R ω, U ω)) = (P.map R).prod (uniformSphereMeasure d) := by
  rw [← hU.map_eq]
  exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hR_meas hU.aemeasurable).mp hRU

private lemma integrable_mul_firstCoord_of_hasLaw_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {R : Ω → ℝ} (hR : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    Integrable (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) P :=
    hR.aestronglyMeasurable.mul
      (((continuous_apply (⟨0, hd⟩ : Fin d)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp_aemeasurable
        hU.aemeasurable).aestronglyMeasurable
  refine hR.norm.mono' hm ?_
  filter_upwards [ae_norm_eq_one_of_hasLaw_sphere hd hU] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  have hcoord : |(U ω).ofLp ⟨0, hd⟩| ≤ 1 := by
    have hle := PiLp.norm_apply_le (U ω) (⟨0, hd⟩ : Fin d)
    simpa [Real.norm_eq_abs, hω] using hle
  exact mul_le_of_le_one_right (abs_nonneg _) hcoord

/-! ### 3. Two-point radius laws and multivariate threshold (Proposition 5) -/

section TwoPointLaws

/-- Two-point radius distribution `(1 - p) δ₀ + p δ₁` on `ℝ`. -/
def twoPointRadiusLaw01 (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- Definitional unfolding of `twoPointRadiusLaw01`. -/
lemma twoPointRadiusLaw01_def (p : ℝ) :
    twoPointRadiusLaw01 p =
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := by
  rfl

@[simp, grind =]
lemma twoPointRadiusLaw01_apply (p : ℝ) (s : Set ℝ) :
    twoPointRadiusLaw01 p s =
      ENNReal.ofReal (1 - p) * Measure.dirac 0 s + ENNReal.ofReal p * Measure.dirac 1 s := by
  simp [twoPointRadiusLaw01]

/-- `twoPointRadiusLaw01 p` is a probability measure for `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_twoPointRadiusLaw01 {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointRadiusLaw01 p) := by
  refine ⟨?_⟩
  rw [twoPointRadiusLaw01_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Every real-valued function is integrable with respect to `twoPointRadiusLaw01 p`. -/
theorem integrable_twoPointRadiusLaw01 (p : ℝ) (f : ℝ → ℝ) :
    Integrable f (twoPointRadiusLaw01 p) := by
  rw [twoPointRadiusLaw01_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Expectation formula under `twoPointRadiusLaw01 p` for `p ∈ [0, 1]`. -/
theorem integral_twoPointRadiusLaw01 {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ r, f r ∂(twoPointRadiusLaw01 p) = (1 - p) * f 0 + p * f 1 := by
  rw [twoPointRadiusLaw01_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1,
    smul_eq_mul, smul_eq_mul]

/-- Almost every sample from `twoPointRadiusLaw01 p` is nonnegative. -/
theorem ae_nonneg_twoPointRadiusLaw01 (p : ℝ) :
    ∀ᵐ r ∂(twoPointRadiusLaw01 p), 0 ≤ r := by
  rw [ae_iff, twoPointRadiusLaw01_apply]
  simp

/-- Two-point radius distribution `(1 - q) δ_a + q δ_b` on `ℝ`. -/
def twoPointRadiusLawAB (a b q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b

/-- Definitional unfolding of `twoPointRadiusLawAB`. -/
lemma twoPointRadiusLawAB_def (a b q : ℝ) :
    twoPointRadiusLawAB a b q =
      ENNReal.ofReal (1 - q) • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b := by
  rfl

@[simp, grind =]
lemma twoPointRadiusLawAB_apply (a b q : ℝ) (s : Set ℝ) :
    twoPointRadiusLawAB a b q s =
      ENNReal.ofReal (1 - q) * Measure.dirac a s + ENNReal.ofReal q * Measure.dirac b s := by
  simp [twoPointRadiusLawAB]

/-- `twoPointRadiusLawAB a b q` is a probability measure for `q ∈ [0, 1]`. -/
theorem isProbabilityMeasure_twoPointRadiusLawAB (a b : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointRadiusLawAB a b q) := by
  refine ⟨?_⟩
  rw [twoPointRadiusLawAB_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hq.2) hq.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Every real-valued function is integrable with respect to `twoPointRadiusLawAB a b q`. -/
theorem integrable_twoPointRadiusLawAB (a b q : ℝ) (f : ℝ → ℝ) :
    Integrable f (twoPointRadiusLawAB a b q) := by
  rw [twoPointRadiusLawAB_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Expectation formula under `twoPointRadiusLawAB a b q` for `q ∈ [0, 1]`. -/
theorem integral_twoPointRadiusLawAB (a b : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ r, f r ∂(twoPointRadiusLawAB a b q) = (1 - q) * f a + q * f b := by
  rw [twoPointRadiusLawAB_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2), ENNReal.toReal_ofReal hq.1,
    smul_eq_mul, smul_eq_mul]

/-- Almost every sample from `twoPointRadiusLawAB a b q` is nonnegative when `0 ≤ a` and
`0 ≤ b`. -/
theorem ae_nonneg_twoPointRadiusLawAB {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℝ) :
    ∀ᵐ r ∂(twoPointRadiusLawAB a b q), 0 ≤ r := by
  rw [ae_iff, twoPointRadiusLawAB_apply]
  have ha' : ¬ a < 0 := not_lt.mpr ha
  have hb' : ¬ b < 0 := not_lt.mpr hb
  simp [ha', hb']

private lemma integrable_of_hasLaw_twoPointRadiusLaw01 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω → ℝ} {p : ℝ}
    (hR : ProbabilityTheory.HasLaw R (twoPointRadiusLaw01 p) P) : Integrable R P :=
  (integrable_map_measure aestronglyMeasurable_id hR.aemeasurable).mp
    (hR.map_eq ▸ integrable_twoPointRadiusLaw01 p id)

private lemma integrable_of_hasLaw_twoPointRadiusLawAB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} {a b q : ℝ}
    (hS : ProbabilityTheory.HasLaw S (twoPointRadiusLawAB a b q) P) : Integrable S P :=
  (integrable_map_measure aestronglyMeasurable_id hS.aemeasurable).mp
    (hS.map_eq ▸ integrable_twoPointRadiusLawAB a b q id)

private lemma ae_nonneg_of_hasLaw_twoPointRadiusLaw01 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω → ℝ} {p : ℝ}
    (hR : ProbabilityTheory.HasLaw R (twoPointRadiusLaw01 p) P) : ∀ᵐ ω ∂P, 0 ≤ R ω := by
  rw [← ae_map_iff (p := fun r : ℝ ↦ 0 ≤ r) hR.aemeasurable
    (isClosed_le continuous_const continuous_id).measurableSet, hR.map_eq]
  exact ae_nonneg_twoPointRadiusLaw01 p

private lemma ae_nonneg_of_hasLaw_twoPointRadiusLawAB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ProbabilityTheory.HasLaw S (twoPointRadiusLawAB a b q) P) : ∀ᵐ ω ∂P, 0 ≤ S ω := by
  rw [← ae_map_iff (p := fun s : ℝ ↦ 0 ≤ s) hS.aemeasurable
    (isClosed_le continuous_const continuous_id).measurableSet, hS.map_eq]
  exact ae_nonneg_twoPointRadiusLawAB ha hb q

/-- Multivariate convex order threshold `p_cx = q * (b - a) / (1 - a)` for two-point radii. -/
def radialCxThreshold (a b q : ℝ) : ℝ :=
  q * (b - a) / (1 - a)

/-- Definitional unfolding of `radialCxThreshold`. -/
lemma radialCxThreshold_def (a b q : ℝ) :
    radialCxThreshold a b q = q * (b - a) / (1 - a) := by
  rfl

@[simp, grind =]
lemma radialCxThreshold_apply (a b q : ℝ) :
    radialCxThreshold a b q = q * (b - a) / (1 - a) := by
  rfl

private lemma q_lt_one_of_lt_div {a b q : ℝ} (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) : q ∈ Ioo (0 : ℝ) 1 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hba : 0 < b - a := by linarith
  have hdiv_lt : (1 - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
  exact ⟨hq0, hq1.trans hdiv_lt⟩

/-- **Proposition 5, threshold bounds**: for `0 < a < 1 < b` and
`0 < q < (1 - a) / (b - a)`, the threshold `p_cx = q * (b - a) / (1 - a)` satisfies
`0 < p_cx < (1 - q) * a + q * b < 1`. -/
theorem radialCxThreshold_bounds {a b q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) :
    0 < radialCxThreshold a b q ∧
      radialCxThreshold a b q < (1 - q) * a + q * b ∧
      (1 - q) * a + q * b < 1 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hba : 0 < b - a := by linarith
  have hmean_lt : (1 - q) * a + q * b < 1 := by
    have hqba : q * (b - a) < 1 - a := (lt_div_iff₀ hba).mp hq1
    linarith
  have hpcx_pos : 0 < radialCxThreshold a b q := by
    rw [radialCxThreshold_apply]
    positivity
  have hpcx_lt_mean : radialCxThreshold a b q < (1 - q) * a + q * b := by
    rw [radialCxThreshold_apply, div_lt_iff₀ h1a]
    nlinarith
  exact ⟨hpcx_pos, hpcx_lt_mean, hmean_lt⟩

/-- **Proposition 5**: for `d ≥ 2`, `0 < a < 1 < b`,
`0 < q < (1 - a) / (b - a)`, `p ∈ (0, 1)`, `R ~ (1 - p) δ₀ + p δ₁`, `S ~ (1 - q) δ_a + q δ_b`
independent of `U_d ~ Unif(𝕊^{d-1})`, we have `R U_d ≲_cx S U_d ↔ p ≤ p_cx`. -/
theorem radial_cx_threshold_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {d : ℕ} (hd : 2 ≤ d)
    {a b q p : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) (hp : p ∈ Ioo (0 : ℝ) 1)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {R : Ω₁ → ℝ} {S : Ω₂ → ℝ}
    {U₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {U₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hR : ProbabilityTheory.HasLaw R (twoPointRadiusLaw01 p) ℙ₁)
    (hS : ProbabilityTheory.HasLaw S (twoPointRadiusLawAB a b q) ℙ₂)
    (hU₁ : ProbabilityTheory.HasLaw U₁ (uniformSphereMeasure d) ℙ₁)
    (hU₂ : ProbabilityTheory.HasLaw U₂ (uniformSphereMeasure d) ℙ₂)
    (hRU₁ : ProbabilityTheory.IndepFun R U₁ ℙ₁)
    (hSU₂ : ProbabilityTheory.IndepFun S U₂ ℙ₂) :
    ConvexOrderRV ℙ₁ (fun ω ↦ R ω • U₁ ω) ℙ₂ (fun ω ↦ S ω • U₂ ω) ↔
      p ≤ radialCxThreshold a b q := by
  have hq : q ∈ Ioo (0 : ℝ) 1 := q_lt_one_of_lt_div ha1 hb hq0 hq1
  have hR_int := integrable_of_hasLaw_twoPointRadiusLaw01 hR
  have hS_int := integrable_of_hasLaw_twoPointRadiusLawAB hS
  have hR_nn := ae_nonneg_of_hasLaw_twoPointRadiusLaw01 hR
  have hS_nn := ae_nonneg_of_hasLaw_twoPointRadiusLawAB ha.le (by linarith) hS
  have hrad := radial_convexOrderRV_iff hd hR_int hS_int hR_nn hS_nn hU₁ hU₂ hRU₁ hSU₂
    (ProbabilityTheory.IdentDistrib.refl (hR.aemeasurable.smul hU₁.aemeasurable))
    (ProbabilityTheory.IdentDistrib.refl (hS.aemeasurable.smul hU₂.aemeasurable))
  rw [hrad, increasingConvexOrderRV_iff_stopLoss_nonneg hR_int hS_int hR_nn hS_nn]
  have hCR (t : ℝ) (ht : 0 ≤ t) :
      ∫ ω, max (R ω - t) 0 ∂ℙ₁ = p * max (1 - t) 0 := by
    have hm : Continuous (fun r : ℝ ↦ max (r - t) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [← integral_map hR.aemeasurable hm.aestronglyMeasurable, hR.map_eq,
      integral_twoPointRadiusLaw01 ⟨hp.1.le, hp.2.le⟩,
      max_eq_right (by linarith : 0 - t ≤ 0), mul_zero, zero_add]
  have hCS (t : ℝ) :
      ∫ ω, max (S ω - t) 0 ∂ℙ₂ = (1 - q) * max (a - t) 0 + q * max (b - t) 0 := by
    have hm : Continuous (fun s : ℝ ↦ max (s - t) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [← integral_map hS.aemeasurable hm.aestronglyMeasurable, hS.map_eq,
      integral_twoPointRadiusLawAB a b ⟨hq.1.le, hq.2.le⟩]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  refine ⟨fun h ↦ ?_, fun hp_le t ht ↦ ?_⟩
  · have hta := h a ha.le
    rw [hCR a ha.le, hCS a, sub_self, max_self, mul_zero, zero_add,
      max_eq_left h1a.le, max_eq_left (by linarith : 0 ≤ b - a)] at hta
    rw [radialCxThreshold_apply, le_div_iff₀ h1a]
    exact hta
  · have hbounds := radialCxThreshold_bounds ha ha1 hb hq0 hq1
    have hp_mean : p ≤ (1 - q) * a + q * b := hp_le.trans hbounds.2.1.le
    have hp_cond : p * (1 - a) ≤ q * (b - a) := (le_div_iff₀ h1a).mp hp_le
    rw [hCR t ht, hCS t]
    rcases le_or_gt t a with hta | hat
    · have ht1 : t ≤ 1 := hta.trans ha1.le
      have htb : t ≤ b := ht1.trans hb.le
      rw [max_eq_left (sub_nonneg.mpr ht1), max_eq_left (sub_nonneg.mpr hta),
        max_eq_left (sub_nonneg.mpr htb)]
      have hdiff : (1 - q) * (a - t) + q * (b - t) - p * (1 - t) =
          (1 - t / a) * ((1 - q) * a + q * b - p) +
            (t / a) * (q * (b - a) - p * (1 - a)) := by
        field_simp [ha.ne']; ring
      have ht_div_nn : 0 ≤ t / a := div_nonneg ht ha.le
      have ht_div_le : t / a ≤ 1 := (div_le_one ha).mpr hta
      have hrhs_nn : 0 ≤ (1 - t / a) * ((1 - q) * a + q * b - p) +
          (t / a) * (q * (b - a) - p * (1 - a)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht_div_le) (sub_nonneg.mpr hp_mean))
          (mul_nonneg ht_div_nn (sub_nonneg.mpr hp_cond))
      linarith
    · rcases le_or_gt t 1 with ht1 | h1t
      · have htb : t ≤ b := ht1.trans hb.le
        rw [max_eq_right (sub_nonpos.mpr hat.le), mul_zero, zero_add,
          max_eq_left (sub_nonneg.mpr ht1), max_eq_left (sub_nonneg.mpr htb)]
        have hid : (1 - a) * (q * (b - t) - p * (1 - t)) =
            (1 - t) * (q * (b - a) - p * (1 - a)) + (t - a) * (q * (b - 1)) := by
          ring
        have hrhs_nn : 0 ≤ (1 - t) * (q * (b - a) - p * (1 - a)) + (t - a) * (q * (b - 1)) :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hp_cond))
            (mul_nonneg (sub_nonneg.mpr hat.le) (mul_nonneg hq.1.le (sub_nonneg.mpr hb.le)))
        have hmul_nn : 0 ≤ (1 - a) * (q * (b - t) - p * (1 - t)) := hid ▸ hrhs_nn
        have hdiff_nn : 0 ≤ q * (b - t) - p * (1 - t) :=
          nonneg_of_mul_nonneg_right hmul_nn h1a
        linarith
      · rw [max_eq_right (sub_nonpos.mpr h1t.le), mul_zero]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2.le) (le_max_right _ _))
          (mul_nonneg hq.1.le (le_max_right _ _))

end TwoPointLaws

/-! ### 4. Stop-loss kernel and projected threshold (Proposition 6) -/

section ProjectedThreshold

/-- **Angular stop-loss kernel** $K_d(t, r) = \mathbb{E}[(r |V_d| - t)_+]$ for $d \ge 2$,
where $V_d = e_1' U_d$ has law `firstCoordSphereLaw d _`. -/
def radialStopLossKernel (d : ℕ) (hd : 2 ≤ d) (t r : ℝ) : ℝ :=
  ∫ v, max (r * |v| - t) 0 ∂(firstCoordSphereLaw d (by omega))

/-- Definitional unfolding of `radialStopLossKernel`. -/
lemma radialStopLossKernel_def (d : ℕ) (hd : 2 ≤ d) (t r : ℝ) :
    radialStopLossKernel d hd t r =
      ∫ v, max (r * |v| - t) 0 ∂(firstCoordSphereLaw d (by omega)) := by
  rfl

@[simp, grind =]
lemma radialStopLossKernel_apply (d : ℕ) (hd : 2 ≤ d) (t r : ℝ) :
    radialStopLossKernel d hd t r =
      ∫ v, max (r * |v| - t) 0 ∂(firstCoordSphereLaw d (by omega)) := by
  rfl

private lemma integrable_stopLoss_abs {d : ℕ} (hd : 2 ≤ d) (t r : ℝ) :
    Integrable (fun v : ℝ ↦ max (r * |v| - t) 0) (firstCoordSphereLaw d (by omega)) := by
  have : IsProbabilityMeasure (firstCoordSphereLaw d (by omega)) :=
    isProbabilityMeasure_firstCoordSphereLaw (by omega)
  have hcont : Continuous (fun v : ℝ ↦ max (r * |v| - t) 0) :=
    ((continuous_const.mul continuous_abs).sub continuous_const).max continuous_const
  refine ((integrable_const (|r| + |t|)).mono' hcont.aestronglyMeasurable ?_)
  filter_upwards [ae_abs_lt_one_firstCoordSphereLaw hd] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have habs_v : |v| ≤ 1 := hv.le
  have h1 : r * |v| - t ≤ |r| + |t| := by
    have hmul : r * |v| ≤ |r| := by
      calc r * |v| ≤ abs (r * |v|) := le_abs_self _
        _ = |r| * |v| := by rw [abs_mul, abs_abs]
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left habs_v (abs_nonneg r)
        _ = |r| := mul_one _
    linarith [neg_abs_le t]
  exact max_le h1 (add_nonneg (abs_nonneg r) (abs_nonneg t))

private lemma radialStopLossKernel_nonneg {d : ℕ} (hd : 2 ≤ d) (t r : ℝ) :
    0 ≤ radialStopLossKernel d hd t r :=
  integral_nonneg fun _ ↦ le_max_right _ _

private lemma radialStopLossKernel_zero_left {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    radialStopLossKernel d hd 0 r = r * ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) := by
  rw [radialStopLossKernel_apply]
  have heq : (fun v : ℝ ↦ max (r * |v| - 0) 0) = fun v ↦ r * |v| := funext fun v ↦ by
    rw [sub_zero, max_eq_left (mul_nonneg hr (abs_nonneg v))]
  rw [heq, integral_const_mul]

private lemma radialStopLossKernel_eq_zero_of_le {d : ℕ} (hd : 2 ≤ d) {t r : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    radialStopLossKernel d hd t r = 0 := by
  rw [radialStopLossKernel_apply]
  have hae : (fun v : ℝ ↦ max (r * |v| - t) 0) =ᵐ[firstCoordSphereLaw d (by omega)] 0 := by
    filter_upwards [ae_abs_lt_one_firstCoordSphereLaw hd] with v hv
    have hle : r * |v| ≤ t := by nlinarith [abs_nonneg v]
    exact max_eq_right (sub_nonpos.mpr hle)
  simp [integral_congr_ae hae]

private lemma radialStopLossKernel_continuous {d : ℕ} (hd : 2 ≤ d) :
    Continuous (fun p : ℝ × ℝ ↦ radialStopLossKernel d hd p.1 p.2) := by
  have : IsProbabilityMeasure (firstCoordSphereLaw d (by omega)) :=
    isProbabilityMeasure_firstCoordSphereLaw (by omega)
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, r₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨t, r⟩ hdist ↦ ?_⟩
  have hdt : |t - t₀| < ε / 2 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hdist
    exact hdist.1
  have hdr : |r - r₀| < ε / 2 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hdist
    exact hdist.2
  rw [Real.dist_eq, radialStopLossKernel_apply, radialStopLossKernel_apply,
    ← integral_sub (integrable_stopLoss_abs hd t r) (integrable_stopLoss_abs hd t₀ r₀)]
  have hpt : ∀ᵐ v ∂(firstCoordSphereLaw d (by omega)),
      ‖max (r * |v| - t) 0 - max (r₀ * |v| - t₀) 0‖ ≤ |r - r₀| + |t - t₀| := by
    filter_upwards [ae_abs_lt_one_firstCoordSphereLaw hd] with v hv
    rw [Real.norm_eq_abs]
    have hmax : |max (r * |v| - t) 0 - max (r₀ * |v| - t₀) 0| ≤
        |(r * |v| - t) - (r₀ * |v| - t₀)| := by
      have hlip : LipschitzWith 1 (fun x : ℝ ↦ max x 0) :=
        LipschitzWith.id.max_const 0
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        hlip.dist_le_mul (r * |v| - t) (r₀ * |v| - t₀)
    have hdiff : |(r * |v| - t) - (r₀ * |v| - t₀)| ≤ |r - r₀| + |t - t₀| := by
      have heq : (r * |v| - t) - (r₀ * |v| - t₀) = (r - r₀) * |v| - (t - t₀) := by ring
      rw [heq]
      calc |(r - r₀) * |v| - (t - t₀)|
          ≤ abs ((r - r₀) * |v|) + |t - t₀| := abs_sub _ _
        _ = |r - r₀| * |v| + |t - t₀| := by rw [abs_mul, abs_abs]
        _ ≤ |r - r₀| * 1 + |t - t₀| :=
            add_le_add_left (mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)) _
        _ = |r - r₀| + |t - t₀| := by rw [mul_one]
    exact hmax.trans hdiff
  calc |∫ v, (max (r * |v| - t) 0 - max (r₀ * |v| - t₀) 0)
        ∂(firstCoordSphereLaw d (by omega))|
      ≤ ∫ v, ‖max (r * |v| - t) 0 - max (r₀ * |v| - t₀) 0‖
          ∂(firstCoordSphereLaw d (by omega)) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (|r - r₀| + |t - t₀|) ∂(firstCoordSphereLaw d (by omega)) :=
        integral_mono_ae ((integrable_stopLoss_abs hd t r).sub
          (integrable_stopLoss_abs hd t₀ r₀)).norm (integrable_const _) hpt
    _ = |r - r₀| + |t - t₀| := by rw [integral_const, probReal_univ, one_smul]
    _ < ε / 2 + ε / 2 := add_lt_add hdr hdt
    _ = ε := add_halves ε

private lemma firstCoordSphereLaw_abs_mem_Ioo_pos {d : ℕ} (hd : 2 ≤ d)
    {u w : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w ≤ 1) :
    0 < firstCoordSphereLaw d (by omega) {v : ℝ | u < |v| ∧ |v| < w} := by
  have hpre : abs ⁻¹' Ioo u w = {v : ℝ | u < |v| ∧ |v| < w} := rfl
  rw [← hpre, ← Measure.map_apply continuous_abs.measurable measurableSet_Ioo,
    firstCoordSphereLaw_abs_density hd, withDensity_apply _ measurableSet_Ioo, pos_iff_ne_zero]
  intro hzero
  let fd : ℝ → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (if 0 < v ∧ v < 1 then
      2 * Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) *
        (1 - v ^ 2) ^ (((d : ℝ) - 3) / 2)
    else 0)
  have hfd_meas : Measurable fd :=
    (Measurable.ite (measurableSet_Ioo : MeasurableSet {v : ℝ | 0 < v ∧ v < 1})
      (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))
      measurable_const).ennreal_ofReal
  have hae := (setLIntegral_eq_zero_iff measurableSet_Ioo hfd_meas).mp hzero
  have hnull : volume (Ioo u w) = 0 := by
    have hcompl : ∀ᵐ v ∂volume, v ∉ Ioo u w := by
      refine hae.mono fun v hv hmem ↦ ?_
      have h0v : 0 < v := hu.trans_lt hmem.1
      have hv1 : v < 1 := hmem.2.trans_le hw
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hden_pos : 0 < Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) :=
        mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith))
      have hC_pos : 0 < 2 * Real.Gamma ((d : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) :=
        div_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity))) hden_pos
      have h1v : 0 < 1 - v ^ 2 := by nlinarith
      have hval_pos : 0 < 2 * Real.Gamma ((d : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) *
          (1 - v ^ 2) ^ (((d : ℝ) - 3) / 2) :=
        mul_pos hC_pos (Real.rpow_pos_of_pos h1v _)
      have hfd_ne : fd v ≠ 0 := by
        dsimp only [fd]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h0v, hv1⟩)]
        exact (ENNReal.ofReal_pos.mpr hval_pos).ne'
      exact hfd_ne (hv hmem)
    simp only [ae_iff, not_not] at hcompl
    exact hcompl
  rw [Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huw)).ne' hnull

private lemma radialStopLossKernel_pos {d : ℕ} (hd : 2 ≤ d) {t r : ℝ}
    (ht : 0 ≤ t) (htr : t < r) :
    0 < radialStopLossKernel d hd t r := by
  have hr : 0 < r := ht.trans_lt htr
  let m : ℝ := (t / r + 1) / 2
  have hm_ge : 0 ≤ m := by positivity
  have hm_lt1 : m < 1 := by
    have hdiv : t / r < 1 := (div_lt_one hr).mpr htr
    dsimp only [m]; linarith
  let A : Set ℝ := {v : ℝ | m < |v| ∧ |v| < 1}
  have hA_pos : 0 < firstCoordSphereLaw d (by omega) A :=
    firstCoordSphereLaw_abs_mem_Ioo_pos hd hm_ge hm_lt1 le_rfl
  rw [radialStopLossKernel_apply]
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
    (integrable_stopLoss_abs hd t r)).mpr ?_
  refine lt_of_lt_of_le hA_pos (measure_mono fun v hv ↦ ?_)
  rw [Function.mem_support]
  have hrm : t < r * m := by
    have heq : r * m = (t + r) / 2 := by dsimp only [m]; field_simp [hr.ne']
    linarith
  have hpos : 0 < r * |v| - t := by
    nlinarith [hv.1]
  exact (lt_max_of_lt_left hpos).ne'

private lemma integral_abs_firstCoordSphereLaw_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) := by
  have h01 := radialStopLossKernel_pos hd (t := 0) (r := 1) le_rfl zero_lt_one
  rw [radialStopLossKernel_zero_left hd zero_le_one, one_mul] at h01
  exact h01

private lemma radialStopLossKernel_hasDerivWithinAt_zero {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (hr : 0 < r) :
    HasDerivWithinAt (fun t ↦ radialStopLossKernel d hd t r) (-1) (Ici 0) 0 := by
  have : IsProbabilityMeasure (firstCoordSphereLaw d (by omega)) :=
    isProbabilityMeasure_firstCoordSphereLaw (by omega)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIci : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hIci]
  let F : ℝ → ℝ → ℝ := fun t v ↦ (max (r * |v| - t) 0 - max (r * |v| - 0) 0) / t
  have hslope_eq : ∀ t ∈ Ioi (0 : ℝ),
      slope (fun t' ↦ radialStopLossKernel d hd t' r) 0 t =
        ∫ v, F t v ∂(firstCoordSphereLaw d (by omega)) := by
    intro t ht
    rw [slope_def_field, sub_zero, radialStopLossKernel_apply, radialStopLossKernel_apply,
      ← integral_sub (integrable_stopLoss_abs hd t r) (integrable_stopLoss_abs hd 0 r),
      div_eq_inv_mul, ← integral_const_mul]
    congr 1; ext v
    dsimp only [F]; ring
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hslope_eq t ht).symm) ?_
  have hF_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F t) (firstCoordSphereLaw d (by omega)) :=
    Eventually.of_forall fun t ↦
      ((((continuous_const.mul continuous_abs).sub continuous_const).max continuous_const).sub
        (((continuous_const.mul continuous_abs).sub continuous_const).max
          continuous_const)).div_const t |>.aestronglyMeasurable
  have hF_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ᵐ v ∂(firstCoordSphereLaw d (by omega)), ‖F t v‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine ae_of_all _ fun v ↦ ?_
    dsimp only [F]
    rw [sub_zero, max_eq_left (mul_nonneg hr.le (abs_nonneg v)), Real.norm_eq_abs,
      abs_le]
    have hge : -1 ≤ (max (r * |v| - t) 0 - r * |v|) / t := by
      rw [le_div_iff₀ ht]
      linarith [le_max_left (r * |v| - t) 0]
    have hle : (max (r * |v| - t) 0 - r * |v|) / t ≤ 1 := by
      rw [div_le_one ht]
      have hmax : max (r * |v| - t) 0 ≤ r * |v| :=
        max_le (by linarith) (mul_nonneg hr.le (abs_nonneg v))
      linarith
    exact ⟨hge, hle⟩
  have hF_lim : ∀ᵐ v ∂(firstCoordSphereLaw d (by omega)),
      Tendsto (fun t ↦ F t v) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    filter_upwards [ae_abs_pos_firstCoordSphereLaw hd] with v hv
    have hrv : 0 < r * |v| := mul_pos hr hv
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t v = -1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hrv)] with t (ht0 : 0 < t) (ht1 : t < r * |v|)
      dsimp only [F]
      rw [sub_zero, max_eq_left (mul_nonneg hr.le (abs_nonneg v)),
        max_eq_left (sub_nonneg.mpr ht1.le)]
      have htne : t ≠ 0 := ht0.ne'
      field_simp [htne]; ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas hF_bound (integrable_const (1 : ℝ)) hF_lim

/-- **Projected threshold ratio function**
$H_d(t) = \frac{(1 - q) K_d(t, a) + q K_d(t, b)}{K_d(t, 1)}$. -/
def radialProjRatio (d : ℕ) (hd : 2 ≤ d) (a b q t : ℝ) : ℝ :=
  ((1 - q) * radialStopLossKernel d hd t a + q * radialStopLossKernel d hd t b) /
    radialStopLossKernel d hd t 1

/-- Definitional unfolding of `radialProjRatio`. -/
lemma radialProjRatio_def (d : ℕ) (hd : 2 ≤ d) (a b q t : ℝ) :
    radialProjRatio d hd a b q t =
      ((1 - q) * radialStopLossKernel d hd t a + q * radialStopLossKernel d hd t b) /
        radialStopLossKernel d hd t 1 := by
  rfl

@[simp, grind =]
lemma radialProjRatio_apply (d : ℕ) (hd : 2 ≤ d) (a b q t : ℝ) :
    radialProjRatio d hd a b q t =
      ((1 - q) * radialStopLossKernel d hd t a + q * radialStopLossKernel d hd t b) /
        radialStopLossKernel d hd t 1 := by
  rfl

/-- **Projected convex order threshold**
$p_{\mathrm{proj}} = \inf_{t \in [0, 1)} H_d(t)$. -/
def radialProjThreshold (d : ℕ) (hd : 2 ≤ d) (a b q : ℝ) : ℝ :=
  sInf (radialProjRatio d hd a b q '' Set.Ico 0 1)

/-- Definitional unfolding of `radialProjThreshold`. -/
lemma radialProjThreshold_def (d : ℕ) (hd : 2 ≤ d) (a b q : ℝ) :
    radialProjThreshold d hd a b q =
      sInf (radialProjRatio d hd a b q '' Set.Ico 0 1) := by
  rfl

@[simp, grind =]
lemma radialProjThreshold_apply (d : ℕ) (hd : 2 ≤ d) (a b q : ℝ) :
    radialProjThreshold d hd a b q =
      sInf (radialProjRatio d hd a b q '' Set.Ico 0 1) := by
  rfl

private lemma radialProjRatio_continuousOn {d : ℕ} (hd : 2 ≤ d) (a b q : ℝ) :
    ContinuousOn (radialProjRatio d hd a b q) (Ico 0 1) := by
  have hK (r : ℝ) : Continuous (fun t ↦ radialStopLossKernel d hd t r) :=
    (radialStopLossKernel_continuous hd).comp (continuous_id.prodMk continuous_const)
  refine ContinuousOn.div ?_ (hK 1).continuousOn fun t ht ↦
    (radialStopLossKernel_pos hd ht.1 ht.2).ne'
  exact ((continuous_const.mul (hK a)).add (continuous_const.mul (hK b))).continuousOn

private lemma radialProjRatio_zero {d : ℕ} (hd : 2 ≤ d) {a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    radialProjRatio d hd a b q 0 = (1 - q) * a + q * b := by
  have hmean_pos : 0 < ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) :=
    integral_abs_firstCoordSphereLaw_pos hd
  rw [radialProjRatio_apply, radialStopLossKernel_zero_left hd ha,
    radialStopLossKernel_zero_left hd hb, radialStopLossKernel_zero_left hd zero_le_one, one_mul]
  field_simp [hmean_pos.ne']

private lemma exists_lt_at_zero_radialProjRatio {d : ℕ} (hd : 2 ≤ d)
    {a b q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, radialProjRatio d hd a b q t < radialProjRatio d hd a b q 0 := by
  have hmean_pos : 0 < ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) :=
    integral_abs_firstCoordSphereLaw_pos hd
  have hmean_lt : (1 - q) * a + q * b < 1 :=
    (radialCxThreshold_bounds ha ha1 hb hq0 hq1).2.2
  let num : ℝ → ℝ := fun t ↦
    (1 - q) * radialStopLossKernel d hd t a + q * radialStopLossKernel d hd t b
  let den : ℝ → ℝ := fun t ↦ radialStopLossKernel d hd t 1
  have hnum_d : HasDerivWithinAt num (-1) (Ici 0) 0 := by
    have h1 := (radialStopLossKernel_hasDerivWithinAt_zero hd ha).const_mul (1 - q)
    have h2 := (radialStopLossKernel_hasDerivWithinAt_zero hd (zero_lt_one.trans hb)).const_mul q
    convert h1.add h2 using 1
    ring
  have hden_d : HasDerivWithinAt den (-1) (Ici 0) 0 :=
    radialStopLossKernel_hasDerivWithinAt_zero hd zero_lt_one
  have hden0 : den 0 = ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) := by
    dsimp only [den]
    rw [radialStopLossKernel_zero_left hd zero_le_one, one_mul]
  have hnum0 : num 0 = ((1 - q) * a + q * b) *
      ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) := by
    dsimp only [num]
    rw [radialStopLossKernel_zero_left hd ha.le,
      radialStopLossKernel_zero_left hd (zero_le_one.trans hb.le)]
    ring
  have hdiv_d := hnum_d.div hden_d (hden0.symm ▸ hmean_pos.ne')
  have hderiv_val :
      ((-1) * den 0 - num 0 * (-1)) / den 0 ^ 2 =
        ((1 - q) * a + q * b - 1) / ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) := by
    rw [hden0, hnum0]
    field_simp [hmean_pos.ne']
    ring
  rw [hderiv_val] at hdiv_d
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hdiv_d)
  have hIci : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hIci] at hslope
  have hneg : ((1 - q) * a + q * b - 1) / ∫ v, |v| ∂(firstCoordSphereLaw d (by omega)) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hmean_lt) hmean_pos
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (radialProjRatio d hd a b q t - radialProjRatio d hd a b q 0) / t < 0 := by
    have hlt := hslope.eventually (Iio_mem_nhds hneg)
    refine hlt.mono fun t ht ↦ ?_
    simpa [slope_def_field, sub_zero, radialProjRatio, num, den] using ht
  have hev_lt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨t, ht_gt0, ht_slope, ht_lt1⟩ :=
    @Filter.Eventually.exists _ _ _ hne
      (Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and hev_neg hev_lt1))
  refine ⟨t, ⟨ht_gt0, ht_lt1⟩, ?_⟩
  have hsub_neg : radialProjRatio d hd a b q t - radialProjRatio d hd a b q 0 < 0 :=
    (div_neg_iff.mp ht_slope).elim (fun ⟨_, ht0⟩ ↦ absurd ht_gt0 (not_lt.mpr ht0.le))
      (fun ⟨h1, _⟩ ↦ h1)
  linarith

private lemma tendsto_radialProjRatio_nhdsLT_one {d : ℕ} (hd : 2 ≤ d)
    {a b q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) :
    Tendsto (radialProjRatio d hd a b q) (𝓝[<] 1) atTop := by
  have hq := q_lt_one_of_lt_div ha1 hb hq0 hq1
  have hK (r : ℝ) : Continuous (fun t ↦ radialStopLossKernel d hd t r) :=
    (radialStopLossKernel_continuous hd).comp (continuous_id.prodMk continuous_const)
  let num : ℝ → ℝ := fun t ↦
    (1 - q) * radialStopLossKernel d hd t a + q * radialStopLossKernel d hd t b
  let den : ℝ → ℝ := fun t ↦ radialStopLossKernel d hd t 1
  have hnum_cont : Continuous num :=
    (continuous_const.mul (hK a)).add (continuous_const.mul (hK b))
  have hnum_lim : Tendsto num (𝓝[<] 1) (𝓝 (num 1)) :=
    hnum_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnum1_pos : 0 < num 1 := by
    dsimp only [num]
    rw [radialStopLossKernel_eq_zero_of_le hd ha.le ha1.le, mul_zero, zero_add]
    exact mul_pos hq.1 (radialStopLossKernel_pos hd zero_le_one hb)
  have hden_lim : Tendsto den (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t ↦ radialStopLossKernel d hd t 1) (𝓝[<] 1)
          (𝓝 (radialStopLossKernel d hd 1 1)) :=
        (hK 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [radialStopLossKernel_eq_zero_of_le hd zero_le_one le_rfl] at h1
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with t
        (ht1 : t < 1) (ht0 : 1 / 2 < t)
      exact radialStopLossKernel_pos hd (by linarith) ht1
  have hinv : Tendsto (fun t ↦ (den t)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_lim
  have hprod : Tendsto (fun t ↦ num t * (den t)⁻¹) (𝓝[<] 1) atTop :=
    hnum_lim.pos_mul_atTop hnum1_pos hinv
  have hfun : radialProjRatio d hd a b q = fun t ↦ num t * (den t)⁻¹ :=
    funext fun t ↦ by simp [radialProjRatio_apply, num, den, div_eq_mul_inv]
  rwa [hfun]

/-- **Proposition 6, attainment and bounds**: for
`d ≥ 2`, `0 < a < 1 < b`, `0 < q < (1 - a) / (b - a)`, the infimum `p_proj` of `H_d` on `[0, 1)`
is attained at some `t₀ ∈ (0, 1)`, every minimizer on `[0, 1)` lies in `(0, 1)`, and
`0 < p_proj < (1 - q) * a + q * b < 1`. -/
theorem radialProjThreshold_attained {d : ℕ} (hd : 2 ≤ d)
    {a b q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) :
    (∃ t₀ ∈ Ioo (0 : ℝ) 1,
      IsMinOn (radialProjRatio d hd a b q) (Ico 0 1) t₀ ∧
        radialProjRatio d hd a b q t₀ = radialProjThreshold d hd a b q) ∧
    (∀ t ∈ Ico (0 : ℝ) 1,
      IsMinOn (radialProjRatio d hd a b q) (Ico 0 1) t → t ∈ Ioo (0 : ℝ) 1) ∧
    0 < radialProjThreshold d hd a b q ∧
    radialProjThreshold d hd a b q < (1 - q) * a + q * b ∧
    (1 - q) * a + q * b < 1 := by
  have hq := q_lt_one_of_lt_div ha1 hb hq0 hq1
  have htend := tendsto_radialProjRatio_nhdsLT_one hd ha ha1 hb hq0 hq1
  have hev := (tendsto_atTop.mp htend) (radialProjRatio d hd a b q 0 + 1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let c : ℝ := max (1 / 2 : ℝ) (1 - min δ (1 / 2) / 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_lt1 : c < 1 := by
    rw [max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    have hmin : 0 < min δ (1 / 2) := lt_min hδ_pos (by norm_num)
    linarith
  have hcomp : IsCompact (Icc 0 c) := isCompact_Icc
  have hne : (Icc (0 : ℝ) c).Nonempty := ⟨0, le_rfl, hc_pos.le⟩
  have hcont_c : ContinuousOn (radialProjRatio d hd a b q) (Icc 0 c) :=
    (radialProjRatio_continuousOn hd a b q).mono (Icc_subset_Ico_right hc_lt1)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hcomp.exists_isMinOn hne hcont_c
  have ht₀_Ico : t₀ ∈ Ico (0 : ℝ) 1 := ⟨ht₀_mem.1, ht₀_mem.2.trans_lt hc_lt1⟩
  have ht₀_min_Ico : IsMinOn (radialProjRatio d hd a b q) (Ico 0 1) t₀ := by
    intro t ht
    rcases le_or_gt t c with htc | hct
    · exact ht₀_min ⟨ht.1, htc⟩
    · have ht_dist : dist t 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
        have h1 : 1 - min δ (1 / 2) / 2 ≤ c := le_max_right _ _
        have h2 : min δ (1 / 2) ≤ δ := min_le_left _ _
        linarith
      have hge := hδ ht_dist ht.2
      have ht₀_le0 : radialProjRatio d hd a b q t₀ ≤ radialProjRatio d hd a b q 0 :=
        ht₀_min ⟨le_rfl, hc_pos.le⟩
      exact ht₀_le0.trans ((le_add_of_le_of_nonneg le_rfl zero_le_one).trans hge)
  obtain ⟨t₁, ht₁_Ioo, ht₁_lt⟩ := exists_lt_at_zero_radialProjRatio hd ha ha1 hb hq0 hq1
  have hall_Ioo : ∀ t ∈ Ico (0 : ℝ) 1,
      IsMinOn (radialProjRatio d hd a b q) (Ico 0 1) t → t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht hmin
    have hlt0 : radialProjRatio d hd a b q t < radialProjRatio d hd a b q 0 :=
      lt_of_le_of_lt (hmin ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩) ht₁_lt
    have hne0 : t ≠ 0 := fun heq ↦ by rw [heq] at hlt0; exact lt_irrefl _ hlt0
    exact ⟨lt_of_le_of_ne ht.1 hne0.symm, ht.2⟩
  have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) 1 := hall_Ioo t₀ ht₀_Ico ht₀_min_Ico
  have hp_eq : radialProjRatio d hd a b q t₀ = radialProjThreshold d hd a b q := by
    rw [radialProjThreshold_apply]
    refine (IsLeast.csInf_eq (s := radialProjRatio d hd a b q '' Ico 0 1)
      (a := radialProjRatio d hd a b q t₀) ⟨⟨t₀, ht₀_Ico, rfl⟩, ?_⟩).symm
    rintro y ⟨t, ht, rfl⟩
    exact ht₀_min_Ico ht
  have hratio_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < radialProjRatio d hd a b q t := fun t ht ↦ by
    rw [radialProjRatio_apply]
    refine div_pos ?_ (radialStopLossKernel_pos hd ht.1 ht.2)
    have hb_pos : 0 < radialStopLossKernel d hd t b :=
      radialStopLossKernel_pos hd ht.1 (ht.2.trans hb)
    have ha_nn : 0 ≤ (1 - q) * radialStopLossKernel d hd t a :=
      mul_nonneg (sub_nonneg.mpr hq.2.le) (radialStopLossKernel_nonneg hd t a)
    linarith [mul_pos hq.1 hb_pos]
  have hp_pos : 0 < radialProjThreshold d hd a b q := by
    rw [← hp_eq]
    exact hratio_pos t₀ ht₀_Ico
  have hp_lt_mean : radialProjThreshold d hd a b q < (1 - q) * a + q * b := by
    rw [← hp_eq, ← radialProjRatio_zero hd ha.le (zero_le_one.trans hb.le)]
    exact (ht₀_min_Ico ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩).trans_lt ht₁_lt
  have hmean_lt : (1 - q) * a + q * b < 1 :=
    (radialCxThreshold_bounds ha ha1 hb hq0 hq1).2.2
  exact ⟨⟨t₀, ht₀_Ioo, ht₀_min_Ico, hp_eq⟩, hall_Ioo, hp_pos, hp_lt_mean, hmean_lt⟩

private lemma integral_stopLoss_mul_abs_sphere {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 2 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR_int : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P)
    (hRU : ProbabilityTheory.IndepFun R U P) (t : ℝ) :
    ∫ ω, max (R ω * |(U ω).ofLp ⟨0, by omega⟩| - t) 0 ∂P =
      ∫ r, radialStopLossKernel d hd t r ∂(P.map R) := by
  have hd1 : 1 ≤ d := by omega
  have : IsProbabilityMeasure (uniformSphereMeasure d) :=
    isProbabilityMeasure_uniformSphereMeasure hd1
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR_int.aemeasurable).mpr inferInstance
  let i₀ : Fin d := ⟨0, hd1⟩
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ max (p.1 * |p.2.ofLp i₀| - t) 0
  have hF_cont : Continuous F :=
    ((continuous_fst.mul (continuous_abs.comp ((continuous_apply i₀).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_snd)))).sub
      continuous_const).max continuous_const
  have hF_int : Integrable F ((P.map R).prod (uniformSphereMeasure d)) := by
    have hR_abs : Integrable (fun r : ℝ ↦ |r|) (P.map R) :=
      (integrable_map_measure continuous_abs.aestronglyMeasurable
        hR_int.aemeasurable).mpr hR_int.abs
    have hU_abs : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ |u.ofLp i₀|)
        (uniformSphereMeasure d) := by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ |u.ofLp i₀|) := by fun_prop
      refine ((integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_)
      filter_upwards [ae_norm_eq_one_uniformSphereMeasure hd1] with u hu
      rw [Real.norm_eq_abs, abs_abs]
      have hle := PiLp.norm_apply_le u i₀
      simpa [Real.norm_eq_abs, hu] using hle
    have hprod_mul : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        |p.1| * |p.2.ofLp i₀|) ((P.map R).prod (uniformSphereMeasure d)) := by
      simpa only [smul_eq_mul] using hR_abs.smul_prod hU_abs
    refine ((integrable_const |t|).add hprod_mul).mono' hF_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h1 : p.1 * |p.2.ofLp i₀| - t ≤ |t| + |p.1| * |p.2.ofLp i₀| := by
      have hmul : p.1 * |p.2.ofLp i₀| ≤ |p.1| * |p.2.ofLp i₀| := by
        calc p.1 * |p.2.ofLp i₀| ≤ abs (p.1 * |p.2.ofLp i₀|) := le_abs_self _
          _ = |p.1| * |p.2.ofLp i₀| := by rw [abs_mul, abs_abs]
      linarith [neg_abs_le t]
    exact max_le h1 (add_nonneg (abs_nonneg t) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hinner (r : ℝ) :
      ∫ u, F (r, u) ∂(uniformSphereMeasure d) = radialStopLossKernel d hd t r := by
    rw [radialStopLossKernel_apply, firstCoordSphereLaw_def]
    have hcont_v : Continuous (fun v : ℝ ↦ max (r * |v| - t) 0) :=
      ((continuous_const.mul continuous_abs).sub continuous_const).max continuous_const
    exact (integral_map (((continuous_apply i₀).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.aemeasurable)
      hcont_v.aestronglyMeasurable).symm
  calc ∫ ω, max (R ω * |(U ω).ofLp i₀| - t) 0 ∂P
      = ∫ p, F p ∂(P.map (fun ω ↦ (R ω, U ω))) :=
          (integral_map (hR_int.aemeasurable.prodMk hU.aemeasurable)
            hF_cont.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((P.map R).prod (uniformSphereMeasure d)) := by
          rw [map_pair_eq_prod_sphere hR_int.aemeasurable hU hRU]
    _ = ∫ r, (∫ u, F (r, u) ∂(uniformSphereMeasure d)) ∂(P.map R) := integral_prod F hF_int
    _ = ∫ r, radialStopLossKernel d hd t r ∂(P.map R) := by simp_rw [hinner]

/-- **Proposition 6**: for `d ≥ 2`, `0 < a < 1 < b`,
`0 < q < (1 - a) / (b - a)`, `p ∈ (0, 1)`, `R ~ (1 - p) δ₀ + p δ₁`, `S ~ (1 - q) δ_a + q δ_b`
independent of `U_d ~ Unif(𝕊^{d-1})`, we have
`R U_d ≲_{1d-proj-cx} S U_d ↔ p ≤ p_proj`. -/
theorem projected_radial_threshold_iff {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ} (hd : 2 ≤ d)
    {a b q p : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) (hp : p ∈ Ioo (0 : ℝ) 1)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {R : Ω₁ → ℝ} {S : Ω₂ → ℝ}
    {U₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {U₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hR : ProbabilityTheory.HasLaw R (twoPointRadiusLaw01 p) ℙ₁)
    (hS : ProbabilityTheory.HasLaw S (twoPointRadiusLawAB a b q) ℙ₂)
    (hU₁ : ProbabilityTheory.HasLaw U₁ (uniformSphereMeasure d) ℙ₁)
    (hU₂ : ProbabilityTheory.HasLaw U₂ (uniformSphereMeasure d) ℙ₂)
    (hRU₁ : ProbabilityTheory.IndepFun R U₁ ℙ₁)
    (hSU₂ : ProbabilityTheory.IndepFun S U₂ ℙ₂) :
    ProjectedConvexOrderRV ℙ₁ (fun ω ↦ R ω • U₁ ω) ℙ₂ (fun ω ↦ S ω • U₂ ω) ↔
      p ≤ radialProjThreshold d hd a b q := by
  have hd1 : 1 ≤ d := by omega
  have hq := q_lt_one_of_lt_div ha1 hb hq0 hq1
  have hR_int := integrable_of_hasLaw_twoPointRadiusLaw01 hR
  have hS_int := integrable_of_hasLaw_twoPointRadiusLawAB hS
  have hR_nn := ae_nonneg_of_hasLaw_twoPointRadiusLaw01 hR
  have hS_nn := ae_nonneg_of_hasLaw_twoPointRadiusLawAB ha.le (by linarith) hS
  have hproj_tfae := (radial_projectedConvexOrderRV_iff hd hR_int hS_int hR_nn hS_nn hU₁ hU₂ hRU₁
    hSU₂ (ProbabilityTheory.IdentDistrib.refl (hR.aemeasurable.smul hU₁.aemeasurable))
    (ProbabilityTheory.IdentDistrib.refl (hS.aemeasurable.smul hU₂.aemeasurable))).out 1 3
  rw [hproj_tfae]
  have hRV_int : Integrable (fun ω ↦ R ω * |(U₁ ω).ofLp ⟨0, hd1⟩|) ℙ₁ :=
    (integrable_mul_firstCoord_of_hasLaw_sphere hd1 hR_int hU₁).abs.congr
      (hR_nn.mono fun ω hω ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hω])
  have hSV_int : Integrable (fun ω ↦ S ω * |(U₂ ω).ofLp ⟨0, hd1⟩|) ℙ₂ :=
    (integrable_mul_firstCoord_of_hasLaw_sphere hd1 hS_int hU₂).abs.congr
      (hS_nn.mono fun ω hω ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hω])
  have hRV_nn : ∀ᵐ ω ∂ℙ₁, 0 ≤ R ω * |(U₁ ω).ofLp ⟨0, hd1⟩| :=
    hR_nn.mono fun ω hω ↦ mul_nonneg hω (abs_nonneg _)
  have hSV_nn : ∀ᵐ ω ∂ℙ₂, 0 ≤ S ω * |(U₂ ω).ofLp ⟨0, hd1⟩| :=
    hS_nn.mono fun ω hω ↦ mul_nonneg hω (abs_nonneg _)
  rw [increasingConvexOrderRV_iff_stopLoss_nonneg hRV_int hSV_int hRV_nn hSV_nn]
  have hLHS (t : ℝ) (ht : 0 ≤ t) :
      ∫ ω, max (R ω * |(U₁ ω).ofLp ⟨0, hd1⟩| - t) 0 ∂ℙ₁ =
        p * radialStopLossKernel d hd t 1 := by
    rw [integral_stopLoss_mul_abs_sphere hd hR_int hU₁ hRU₁ t, hR.map_eq,
      integral_twoPointRadiusLaw01 ⟨hp.1.le, hp.2.le⟩,
      radialStopLossKernel_eq_zero_of_le hd le_rfl ht, mul_zero, zero_add]
  have hRHS (t : ℝ) :
      ∫ ω, max (S ω * |(U₂ ω).ofLp ⟨0, hd1⟩| - t) 0 ∂ℙ₂ =
        (1 - q) * radialStopLossKernel d hd t a + q * radialStopLossKernel d hd t b := by
    rw [integral_stopLoss_mul_abs_sphere hd hS_int hU₂ hSU₂ t, hS.map_eq,
      integral_twoPointRadiusLawAB a b ⟨hq.1.le, hq.2.le⟩]
  obtain ⟨⟨t₀, ht₀_Ioo, ht₀_min, ht₀_eq⟩, _⟩ :=
    radialProjThreshold_attained hd ha ha1 hb hq0 hq1
  refine ⟨fun h ↦ ?_, fun hp_le t ht ↦ ?_⟩
  · have ht₀ := h t₀ ht₀_Ioo.1.le
    rw [hLHS t₀ ht₀_Ioo.1.le, hRHS t₀] at ht₀
    rw [← ht₀_eq, radialProjRatio_apply]
    exact (le_div_iff₀ (radialStopLossKernel_pos hd ht₀_Ioo.1.le ht₀_Ioo.2)).mpr ht₀
  · rw [hLHS t ht, hRHS t]
    rcases lt_or_ge t 1 with ht1 | h1t
    · have hp_t : p ≤ radialProjRatio d hd a b q t :=
        hp_le.trans (ht₀_eq ▸ ht₀_min ⟨ht, ht1⟩)
      rw [radialProjRatio_apply] at hp_t
      exact (le_div_iff₀ (radialStopLossKernel_pos hd ht ht1)).mp hp_t
    · rw [radialStopLossKernel_eq_zero_of_le hd zero_le_one h1t, mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2.le) (radialStopLossKernel_nonneg hd t a))
        (mul_nonneg hq.1.le (radialStopLossKernel_nonneg hd t b))

end ProjectedThreshold

/-! ### 5. Strict gap between the thresholds (Proposition 7) -/

section StrictGap

private lemma radialStopLossKernel_convexOn {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    ConvexOn ℝ Set.univ (fun r ↦ radialStopLossKernel d hd t r) := by
  refine ⟨convex_univ, fun r₁ _ r₂ _ α β hα hβ hαβ ↦ ?_⟩
  dsimp only
  rw [radialStopLossKernel_apply, radialStopLossKernel_apply, radialStopLossKernel_apply]
  have hpt : (fun v : ℝ ↦ max ((α * r₁ + β * r₂) * |v| - t) 0) ≤
      fun v ↦ α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0 := fun v ↦ by
    dsimp only
    have heq : (α * r₁ + β * r₂) * |v| - t = α * (r₁ * |v| - t) + β * (r₂ * |v| - t) := by
      calc (α * r₁ + β * r₂) * |v| - t
          = (α * r₁ + β * r₂) * |v| - (α + β) * t := by rw [hαβ, one_mul]
        _ = α * (r₁ * |v| - t) + β * (r₂ * |v| - t) := by ring
    rw [heq]
    have h1 : α * (r₁ * |v| - t) + β * (r₂ * |v| - t) ≤
        α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
    have h2 : 0 ≤ α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0 :=
      add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _))
    exact max_le h1 h2
  have hint_rhs : Integrable (fun v ↦ α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0)
      (firstCoordSphereLaw d (by omega)) :=
    ((integrable_stopLoss_abs hd t r₁).const_mul α).add
      ((integrable_stopLoss_abs hd t r₂).const_mul β)
  have hmono := integral_mono (integrable_stopLoss_abs hd t (α * r₁ + β * r₂)) hint_rhs hpt
  rw [integral_add ((integrable_stopLoss_abs hd t r₁).const_mul α)
    ((integrable_stopLoss_abs hd t r₂).const_mul β),
    integral_const_mul, integral_const_mul] at hmono
  simpa only [smul_eq_mul] using hmono

private lemma radialStopLossKernel_strictConvexOn_Ioi {d : ℕ} (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 < t) :
    StrictConvexOn ℝ (Ioi t) (fun r ↦ radialStopLossKernel d hd t r) := by
  refine ⟨convex_Ioi t, fun r₁ hr₁ r₂ hr₂ hne α β hα hβ hαβ ↦ ?_⟩
  wlog hr_lt : r₁ < r₂ generalizing r₁ r₂ α β
  · have hlt : r₂ < r₁ := lt_of_le_of_ne (le_of_not_gt hr_lt) hne.symm
    have h := this r₂ hr₂ r₁ hr₁ hne.symm β α hβ hα (by linarith) hlt
    simpa only [smul_eq_mul, add_comm] using h
  have ht_r1 : t < r₁ := hr₁
  have hr1_pos : 0 < r₁ := ht.trans ht_r1
  have hr2_pos : 0 < r₂ := hr1_pos.trans hr_lt
  have hdiv_pos : 0 < t / r₂ := div_pos ht hr2_pos
  have hdiv_lt : t / r₂ < t / r₁ := div_lt_div_of_pos_left ht hr1_pos hr_lt
  have hdiv_lt1 : t / r₁ < 1 := (div_lt_one hr1_pos).mpr ht_r1
  let g : ℝ → ℝ := fun v ↦
    α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0 - max ((α * r₁ + β * r₂) * |v| - t) 0
  have hg_nn : ∀ v : ℝ, 0 ≤ g v := fun v ↦ by
    dsimp only [g]
    have heq : (α * r₁ + β * r₂) * |v| - t = α * (r₁ * |v| - t) + β * (r₂ * |v| - t) := by
      calc (α * r₁ + β * r₂) * |v| - t
          = (α * r₁ + β * r₂) * |v| - (α + β) * t := by rw [hαβ, one_mul]
        _ = α * (r₁ * |v| - t) + β * (r₂ * |v| - t) := by ring
    rw [heq]
    have h1 : α * (r₁ * |v| - t) + β * (r₂ * |v| - t) ≤
        α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα.le)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.le)
    have h2 : 0 ≤ α * max (r₁ * |v| - t) 0 + β * max (r₂ * |v| - t) 0 :=
      add_nonneg (mul_nonneg hα.le (le_max_right _ _)) (mul_nonneg hβ.le (le_max_right _ _))
    linarith [max_le h1 h2]
  have hg_int : Integrable g (firstCoordSphereLaw d (by omega)) :=
    (((integrable_stopLoss_abs hd t r₁).const_mul α).add
      ((integrable_stopLoss_abs hd t r₂).const_mul β)).sub
      (integrable_stopLoss_abs hd t (α * r₁ + β * r₂))
  let A : Set ℝ := {v : ℝ | t / r₂ < |v| ∧ |v| < t / r₁}
  have hA_pos : 0 < firstCoordSphereLaw d (by omega) A :=
    firstCoordSphereLaw_abs_mem_Ioo_pos hd hdiv_pos.le hdiv_lt hdiv_lt1.le
  have hA_sub : A ⊆ Function.support g := fun v hv ↦ by
    rw [Function.mem_support]
    have hv1 : r₁ * |v| - t < 0 := by nlinarith [(lt_div_iff₀ hr1_pos).mp hv.2]
    have hv2 : 0 < r₂ * |v| - t := by nlinarith [(div_lt_iff₀ hr2_pos).mp hv.1]
    have hm1 : max (r₁ * |v| - t) 0 = 0 := max_eq_right hv1.le
    have hm2 : max (r₂ * |v| - t) 0 = r₂ * |v| - t := max_eq_left hv2.le
    have hcomb_lt : (α * r₁ + β * r₂) * |v| - t < β * (r₂ * |v| - t) := by
      have heq : (α * r₁ + β * r₂) * |v| - t = α * (r₁ * |v| - t) + β * (r₂ * |v| - t) := by
        calc (α * r₁ + β * r₂) * |v| - t
            = (α * r₁ + β * r₂) * |v| - (α + β) * t := by rw [hαβ, one_mul]
          _ = α * (r₁ * |v| - t) + β * (r₂ * |v| - t) := by ring
      rw [heq]
      linarith [mul_neg_of_pos_of_neg hα hv1]
    have hrhs_pos : 0 < β * (r₂ * |v| - t) := mul_pos hβ hv2
    have hm3 : max ((α * r₁ + β * r₂) * |v| - t) 0 < β * (r₂ * |v| - t) :=
      max_lt hcomb_lt hrhs_pos
    dsimp only [g]
    rw [hm1, mul_zero, zero_add, hm2]
    linarith
  have hg_pos : 0 < ∫ v, g v ∂(firstCoordSphereLaw d (by omega)) :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nn) hg_int).mpr
      (lt_of_lt_of_le hA_pos (measure_mono hA_sub))
  have hg_eval : ∫ v, g v ∂(firstCoordSphereLaw d (by omega)) =
      α * radialStopLossKernel d hd t r₁ + β * radialStopLossKernel d hd t r₂ -
        radialStopLossKernel d hd t (α * r₁ + β * r₂) := by
    have hint₁ := (integrable_stopLoss_abs hd t r₁).const_mul α
    have hint₂ := (integrable_stopLoss_abs hd t r₂).const_mul β
    have hint₃ := integrable_stopLoss_abs hd t (α * r₁ + β * r₂)
    have hsub := integral_sub (hint₁.add hint₂) hint₃
    have hadd := integral_add hint₁ hint₂
    simp only [Pi.add_apply, integral_const_mul] at hsub hadd
    dsimp only [g]
    rw [hsub, hadd, radialStopLossKernel_apply, radialStopLossKernel_apply,
      radialStopLossKernel_apply]
  rw [hg_eval] at hg_pos
  simpa only [smul_eq_mul] using sub_pos.mp hg_pos

/-- **Proposition 7**: for `d ≥ 2`, `0 < a < 1 < b`, and
`0 < q < (1 - a) / (b - a)`, the projected convex order threshold strictly exceeds the
multivariate convex order threshold: `p_cx < p_proj`. -/
theorem radial_threshold_strict_gap {d : ℕ} (hd : 2 ≤ d)
    {a b q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) :
    radialCxThreshold a b q < radialProjThreshold d hd a b q := by
  obtain ⟨⟨t₀, ht₀_Ioo, _, ht₀_eq⟩, _⟩ :=
    radialProjThreshold_attained hd ha ha1 hb hq0 hq1
  rw [← ht₀_eq]
  let pcx : ℝ := radialCxThreshold a b q
  have hpcx_bounds := radialCxThreshold_bounds ha ha1 hb hq0 hq1
  have hpcx_lt1 : pcx < 1 := hpcx_bounds.2.1.trans hpcx_bounds.2.2
  let θ : ℝ := (1 - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr ha1) hba
  have hθ_lt1 : θ < 1 := (div_lt_one hba).mpr (by linarith)
  have hcomb : (1 - θ) * a + θ * b = 1 := by
    dsimp only [θ]; field_simp [hba.ne']; ring
  have hq_eq : q = pcx * θ := by
    dsimp only [pcx, θ, radialCxThreshold]
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
    field_simp [h1a, hba.ne']
  have hK1_pos : 0 < radialStopLossKernel d hd t₀ 1 :=
    radialStopLossKernel_pos hd ht₀_Ioo.1.le ht₀_Ioo.2
  have hconv : radialStopLossKernel d hd t₀ 1 ≤
      (1 - θ) * radialStopLossKernel d hd t₀ a + θ * radialStopLossKernel d hd t₀ b := by
    have h := (radialStopLossKernel_convexOn hd t₀).2 (mem_univ a) (mem_univ b)
      (sub_nonneg.mpr hθ_lt1.le) hθ_pos.le (by ring)
    simpa only [smul_eq_mul, hcomb] using h
  have hdecomp : radialProjRatio d hd a b q t₀ - pcx =
      ((1 - pcx) * radialStopLossKernel d hd t₀ a +
        pcx * ((1 - θ) * radialStopLossKernel d hd t₀ a +
          θ * radialStopLossKernel d hd t₀ b - radialStopLossKernel d hd t₀ 1)) /
        radialStopLossKernel d hd t₀ 1 := by
    rw [radialProjRatio_apply, hq_eq]
    field_simp [hK1_pos.ne']
    ring
  rw [← sub_pos, hdecomp]
  refine div_pos ?_ hK1_pos
  rcases lt_or_ge t₀ a with hta | hat
  · have hKa_pos : 0 < radialStopLossKernel d hd t₀ a :=
      radialStopLossKernel_pos hd ht₀_Ioo.1.le hta
    have h1 : 0 < (1 - pcx) * radialStopLossKernel d hd t₀ a :=
      mul_pos (sub_pos.mpr hpcx_lt1) hKa_pos
    have h2 : 0 ≤ pcx * ((1 - θ) * radialStopLossKernel d hd t₀ a +
        θ * radialStopLossKernel d hd t₀ b - radialStopLossKernel d hd t₀ 1) :=
      mul_nonneg hpcx_bounds.1.le (sub_nonneg.mpr hconv)
    linarith
  · have h1 : 0 ≤ (1 - pcx) * radialStopLossKernel d hd t₀ a :=
      mul_nonneg (sub_nonneg.mpr hpcx_lt1.le) (radialStopLossKernel_nonneg hd t₀ a)
    let m : ℝ := (1 + b) / 2
    have hm_gt1 : 1 < m := by dsimp only [m]; linarith
    have hm_ltb : m < b := by dsimp only [m]; linarith
    have hstrict_m : radialStopLossKernel d hd t₀ m <
        (1 / 2 : ℝ) * radialStopLossKernel d hd t₀ 1 +
          (1 / 2 : ℝ) * radialStopLossKernel d hd t₀ b := by
      have hm_eq : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * b = m := by dsimp only [m]; ring
      have hsc := (radialStopLossKernel_strictConvexOn_Ioi hd ht₀_Ioo.1).2
      have h := hsc ht₀_Ioo.2 (ht₀_Ioo.2.trans hb) hb.ne
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simpa only [smul_eq_mul, hm_eq] using h
    let lam : ℝ := (1 - a) / (m - a)
    have hma_pos : 0 < m - a := by linarith
    have hlam_pos : 0 < lam := div_pos (sub_pos.mpr ha1) hma_pos
    have hlam_lt1 : lam < 1 := (div_lt_one hma_pos).mpr (by linarith)
    have hlam_comb : (1 - lam) * a + lam * m = 1 := by
      dsimp only [lam]; field_simp [hma_pos.ne']; ring
    have hconv_1 : radialStopLossKernel d hd t₀ 1 ≤
        (1 - lam) * radialStopLossKernel d hd t₀ a + lam * radialStopLossKernel d hd t₀ m := by
      have h := (radialStopLossKernel_convexOn hd t₀).2 (mem_univ a) (mem_univ m)
        (sub_nonneg.mpr hlam_lt1.le) hlam_pos.le (by ring)
      simpa only [smul_eq_mul, hlam_comb] using h
    have hstrict_1 : radialStopLossKernel d hd t₀ 1 <
        (1 - θ) * radialStopLossKernel d hd t₀ a + θ * radialStopLossKernel d hd t₀ b := by
      have h1_lt : radialStopLossKernel d hd t₀ 1 <
          (1 - lam) * radialStopLossKernel d hd t₀ a +
            (lam / 2) * radialStopLossKernel d hd t₀ 1 +
            (lam / 2) * radialStopLossKernel d hd t₀ b := by
        nlinarith [mul_lt_mul_of_pos_left hstrict_m hlam_pos]
      have hden_pos : 0 < 1 - lam / 2 := by linarith
      have hlam_eq : lam * (1 + b - 2 * a) = 2 * (1 - a) := by
        dsimp only [lam, m]
        have h1 : 1 + b - 2 * a ≠ 0 := by linarith
        field_simp [hma_pos.ne', h1]
        exact div_self (by linarith)
      have hcoef₁ : 1 - θ = (1 - lam) / (1 - lam / 2) := by
        rw [eq_div_iff hden_pos.ne']
        dsimp only [θ]
        field_simp [hba.ne']
        linarith [hlam_eq]
      have hcoef₂ : θ = (lam / 2) / (1 - lam / 2) := by
        rw [eq_div_iff hden_pos.ne']
        dsimp only [θ]
        field_simp [hba.ne']
        linarith [hlam_eq]
      have hmul : (1 - lam / 2) * radialStopLossKernel d hd t₀ 1 <
          (1 - lam) * radialStopLossKernel d hd t₀ a +
            (lam / 2) * radialStopLossKernel d hd t₀ b := by
        linarith
      have hid : (1 - θ) * radialStopLossKernel d hd t₀ a +
            θ * radialStopLossKernel d hd t₀ b =
          ((1 - lam) * radialStopLossKernel d hd t₀ a +
            (lam / 2) * radialStopLossKernel d hd t₀ b) / (1 - lam / 2) := by
        rw [hcoef₁, hcoef₂]; ring
      rw [hid, lt_div_iff₀ hden_pos]
      linarith
    have h2 : 0 < pcx * ((1 - θ) * radialStopLossKernel d hd t₀ a +
        θ * radialStopLossKernel d hd t₀ b - radialStopLossKernel d hd t₀ 1) :=
      mul_pos hpcx_bounds.1 (sub_pos.mpr hstrict_1)
    linarith

end StrictGap

/-! ### 6. Two-point radial counterexamples in every dimension (Theorem 2 & Remark) -/

section Counterexamples

/-- Chain of strict inequalities for the radial thresholds in Theorem 2:
`0 < p_cx < p_proj < (1 - q) * a + q * b < 1`. -/
theorem radial_thresholds_chain {d : ℕ} (hd : 2 ≤ d)
    {a b q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a)) :
    0 < radialCxThreshold a b q ∧
      radialCxThreshold a b q < radialProjThreshold d hd a b q ∧
      radialProjThreshold d hd a b q < (1 - q) * a + q * b ∧
      (1 - q) * a + q * b < 1 := by
  have h1 := radialCxThreshold_bounds ha ha1 hb hq0 hq1
  have h2 := radial_threshold_strict_gap hd ha ha1 hb hq0 hq1
  have h3 := radialProjThreshold_attained hd ha ha1 hb hq0 hq1
  exact ⟨h1.1, h2, h3.2.2.2.1, h3.2.2.2.2⟩

/-- **Theorem 2**: for every `d ≥ 2`, `0 < a < 1 < b`,
`0 < q < (1 - a) / (b - a)`, and `p ∈ (p_cx, p_proj]`, independent `R ~ (1 - p) δ₀ + p δ₁`,
`S ~ (1 - q) δ_a + q δ_b`, and `U_d ~ Unif(𝕊^{d-1})` satisfy
`R U_d ≲_{1d-proj-cx} S U_d` while `¬ (R U_d ≲_cx S U_d)`. -/
theorem radial_two_point_counterexample {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ} (hd : 2 ≤ d)
    {a b q p : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a))
    (hp : p ∈ Ioc (radialCxThreshold a b q) (radialProjThreshold d hd a b q))
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {R : Ω₁ → ℝ} {S : Ω₂ → ℝ}
    {U₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {U₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hR : ProbabilityTheory.HasLaw R (twoPointRadiusLaw01 p) ℙ₁)
    (hS : ProbabilityTheory.HasLaw S (twoPointRadiusLawAB a b q) ℙ₂)
    (hU₁ : ProbabilityTheory.HasLaw U₁ (uniformSphereMeasure d) ℙ₁)
    (hU₂ : ProbabilityTheory.HasLaw U₂ (uniformSphereMeasure d) ℙ₂)
    (hRU₁ : ProbabilityTheory.IndepFun R U₁ ℙ₁)
    (hSU₂ : ProbabilityTheory.IndepFun S U₂ ℙ₂) :
    0 < radialCxThreshold a b q ∧
      radialCxThreshold a b q < radialProjThreshold d hd a b q ∧
      radialProjThreshold d hd a b q < (1 - q) * a + q * b ∧
      (1 - q) * a + q * b < 1 ∧
      ProjectedConvexOrderRV ℙ₁ (fun ω ↦ R ω • U₁ ω) ℙ₂ (fun ω ↦ S ω • U₂ ω) ∧
      ¬ ConvexOrderRV ℙ₁ (fun ω ↦ R ω • U₁ ω) ℙ₂ (fun ω ↦ S ω • U₂ ω) := by
  have hchain := radial_thresholds_chain hd ha ha1 hb hq0 hq1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨hchain.1.trans hp.1, hp.2.trans_lt (hchain.2.2.1.trans hchain.2.2.2)⟩
  have hproj :=
    (projected_radial_threshold_iff hd ha ha1 hb hq0 hq1 hp_Ioo hR hS hU₁ hU₂ hRU₁ hSU₂).mpr hp.2
  have hnot_cx : ¬ ConvexOrderRV ℙ₁ (fun ω ↦ R ω • U₁ ω) ℙ₂ (fun ω ↦ S ω • U₂ ω) := by
    rw [radial_cx_threshold_iff hd ha ha1 hb hq0 hq1 hp_Ioo hR hS hU₁ hU₂ hRU₁ hSU₂]
    exact not_le_of_gt hp.1
  exact ⟨hchain.1, hchain.2.1, hchain.2.2.1, hchain.2.2.2, hproj, hnot_cx⟩

/-- **Remark after Theorem 2 (explicit convex test witness)**: for `p > p_cx` in Theorem 2, the
convex function `φ(x) = (‖x‖ - a)_+` satisfies
`𝔼[φ(R U_d)] - 𝔼[φ(S U_d)] = p(1 - a) - q(b - a) = (p - p_cx)(1 - a) > 0`. -/
theorem radial_two_point_explicit_witness {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ} (hd : 2 ≤ d)
    {a b q p : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hq0 : 0 < q) (hq1 : q < (1 - a) / (b - a))
    (hp : p ∈ Ioc (radialCxThreshold a b q) (radialProjThreshold d hd a b q))
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {R : Ω₁ → ℝ} {S : Ω₂ → ℝ}
    {U₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {U₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hR : ProbabilityTheory.HasLaw R (twoPointRadiusLaw01 p) ℙ₁)
    (hS : ProbabilityTheory.HasLaw S (twoPointRadiusLawAB a b q) ℙ₂)
    (hU₁ : ProbabilityTheory.HasLaw U₁ (uniformSphereMeasure d) ℙ₁)
    (hU₂ : ProbabilityTheory.HasLaw U₂ (uniformSphereMeasure d) ℙ₂) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (‖x‖ - a) 0
    ConvexOn ℝ Set.univ φ ∧
      Integrable (fun ω ↦ φ (R ω • U₁ ω)) ℙ₁ ∧
      Integrable (fun ω ↦ φ (S ω • U₂ ω)) ℙ₂ ∧
      ∫ ω, φ (R ω • U₁ ω) ∂ℙ₁ - ∫ ω, φ (S ω • U₂ ω) ∂ℙ₂ = p * (1 - a) - q * (b - a) ∧
      p * (1 - a) - q * (b - a) = (p - radialCxThreshold a b q) * (1 - a) ∧
      0 < ∫ ω, φ (R ω • U₁ ω) ∂ℙ₁ - ∫ ω, φ (S ω • U₂ ω) ∂ℙ₂ := by
  intro φ
  have hd1 : 1 ≤ d := by omega
  have hchain := radial_thresholds_chain hd ha ha1 hb hq0 hq1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨hchain.1.trans hp.1, hp.2.trans_lt (hchain.2.2.1.trans hchain.2.2.2)⟩
  have hq : q ∈ Ioo (0 : ℝ) 1 := q_lt_one_of_lt_div ha1 hb hq0 hq1
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    dsimp only [φ]
    have htri : ‖α • x + β • y‖ - a ≤ α * (‖x‖ - a) + β * (‖y‖ - a) := by
      have hn : ‖α • x + β • y‖ ≤ α * ‖x‖ + β * ‖y‖ :=
        (norm_add_le (α • x) (β • y)).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
      linarith [show α * a + β * a = a by rw [← add_mul, hαβ, one_mul]]
    have hle : α * (‖x‖ - a) + β * (‖y‖ - a) ≤ α * max (‖x‖ - a) 0 + β * max (‖y‖ - a) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
    have hnn : 0 ≤ α * max (‖x‖ - a) 0 + β * max (‖y‖ - a) 0 :=
      add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _))
    simpa only [smul_eq_mul] using max_le (htri.trans hle) hnn
  have hR_int : Integrable R ℙ₁ := integrable_of_hasLaw_twoPointRadiusLaw01 hR
  have hS_int : Integrable S ℙ₂ := integrable_of_hasLaw_twoPointRadiusLawAB hS
  have hR_nn : ∀ᵐ ω ∂ℙ₁, 0 ≤ R ω := ae_nonneg_of_hasLaw_twoPointRadiusLaw01 hR
  have hS_nn : ∀ᵐ ω ∂ℙ₂, 0 ≤ S ω := ae_nonneg_of_hasLaw_twoPointRadiusLawAB ha.le (by linarith) hS
  have hae₁ : (fun ω ↦ φ (R ω • U₁ ω)) =ᵐ[ℙ₁] fun ω ↦ max (R ω - a) 0 := by
    filter_upwards [hR_nn, ae_norm_eq_one_of_hasLaw_sphere hd1 hU₁] with ω hR0 hU0
    dsimp only [φ]
    rw [norm_smul, hU0, mul_one, Real.norm_of_nonneg hR0]
  have hae₂ : (fun ω ↦ φ (S ω • U₂ ω)) =ᵐ[ℙ₂] fun ω ↦ max (S ω - a) 0 := by
    filter_upwards [hS_nn, ae_norm_eq_one_of_hasLaw_sphere hd1 hU₂] with ω hS0 hU0
    dsimp only [φ]
    rw [norm_smul, hU0, mul_one, Real.norm_of_nonneg hS0]
  have hφ₁ : Integrable (fun ω ↦ φ (R ω • U₁ ω)) ℙ₁ :=
    ((hR_int.sub (integrable_const a)).pos_part).congr hae₁.symm
  have hφ₂ : Integrable (fun ω ↦ φ (S ω • U₂ ω)) ℙ₂ :=
    ((hS_int.sub (integrable_const a)).pos_part).congr hae₂.symm
  have hint₁ : ∫ ω, φ (R ω • U₁ ω) ∂ℙ₁ = p * (1 - a) := by
    have hm : Continuous (fun r : ℝ ↦ max (r - a) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [integral_congr_ae hae₁, ← integral_map hR.aemeasurable hm.aestronglyMeasurable,
      hR.map_eq, integral_twoPointRadiusLaw01 ⟨hp_Ioo.1.le, hp_Ioo.2.le⟩,
      max_eq_right (by linarith : 0 - a ≤ 0), mul_zero, zero_add,
      max_eq_left (sub_nonneg.mpr ha1.le)]
  have hint₂ : ∫ ω, φ (S ω • U₂ ω) ∂ℙ₂ = q * (b - a) := by
    have hm : Continuous (fun s : ℝ ↦ max (s - a) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [integral_congr_ae hae₂, ← integral_map hS.aemeasurable hm.aestronglyMeasurable,
      hS.map_eq, integral_twoPointRadiusLawAB a b ⟨hq.1.le, hq.2.le⟩,
      sub_self, max_self, mul_zero, zero_add, max_eq_left (by linarith : 0 ≤ b - a)]
  have heq1 : ∫ ω, φ (R ω • U₁ ω) ∂ℙ₁ - ∫ ω, φ (S ω • U₂ ω) ∂ℙ₂ = p * (1 - a) - q * (b - a) := by
    rw [hint₁, hint₂]
  have heq2 : p * (1 - a) - q * (b - a) = (p - radialCxThreshold a b q) * (1 - a) := by
    rw [radialCxThreshold_apply]
    have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
    field_simp [h1a]
  have hpos : 0 < ∫ ω, φ (R ω • U₁ ω) ∂ℙ₁ - ∫ ω, φ (S ω • U₂ ω) ∂ℙ₂ := by
    rw [heq1, heq2]
    exact mul_pos (sub_pos.mpr hp.1) (sub_pos.mpr ha1)
  exact ⟨hφ_conv, hφ₁, hφ₂, heq1, heq2, hpos⟩

private lemma isRadialMeasure_map_smul_prod {d : ℕ} (hd : 1 ≤ d) (μR : Measure ℝ) :
    IsRadialMeasure ((μR.prod (uniformSphereMeasure d)).map
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1 • z.2)) := by
  have : IsProbabilityMeasure (uniformSphereMeasure d) :=
    isProbabilityMeasure_uniformSphereMeasure hd
  rw [isRadialMeasure_iff]
  intro O
  have hsmul : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1 • z.2) :=
    continuous_fst.smul continuous_snd |>.measurable
  rw [Measure.map_map O.continuous.measurable hsmul]
  have hcomp : (⇑O ∘ fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1 • z.2) =
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1 • z.2) ∘ Prod.map id O := by
    ext z; simp [O.map_smul]
  have hprod : (μR.prod (uniformSphereMeasure d)).map (Prod.map id O) =
      μR.prod (uniformSphereMeasure d) := by
    rw [← Measure.map_prod_map μR (uniformSphereMeasure d) measurable_id O.continuous.measurable,
      Measure.map_id, isRadialMeasure_iff.mp (isRadialMeasure_uniformSphereMeasure d) O]
  rw [hcomp, ← Measure.map_map hsmul (measurable_id.prodMap O.continuous.measurable), hprod]

/-- **Existence of radial counterexamples in every dimension `d ≥ 2`**: for every `d ≥ 2`, there
exist radial probability measures `μX, μY` on `EuclideanSpace ℝ (Fin d)` such that
`ProjectedConvexOrderRV μX id μY id` holds while `ConvexOrderRV μX id μY id` fails. -/
theorem exists_radial_counterexample_in_dim {d : ℕ} (hd : 2 ≤ d) :
    ∃ (μX μY : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      IsRadialMeasure μX ∧ IsRadialMeasure μY ∧
      ProjectedConvexOrderRV μX id μY id ∧ ¬ ConvexOrderRV μX id μY id := by
  have hd1 : 1 ≤ d := by omega
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hb : (1 : ℝ) < 2 := by norm_num
  have hq0 : (0 : ℝ) < 1 / 6 := by norm_num
  have hq1 : (1 / 6 : ℝ) < (1 - 1 / 2) / (2 - 1 / 2) := by norm_num
  have hchain := radial_thresholds_chain hd ha ha1 hb hq0 hq1
  let p : ℝ := radialProjThreshold d hd (1 / 2) 2 (1 / 6)
  have hp_Ioc : p ∈ Ioc (radialCxThreshold (1 / 2) 2 (1 / 6))
      (radialProjThreshold d hd (1 / 2) 2 (1 / 6)) := ⟨hchain.2.1, le_rfl⟩
  have hp_Icc : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(hchain.1.trans hchain.2.1).le, (hchain.2.2.1.trans hchain.2.2.2).le⟩
  have hq_Icc : (1 / 6 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have : IsProbabilityMeasure (twoPointRadiusLaw01 p) :=
    isProbabilityMeasure_twoPointRadiusLaw01 hp_Icc
  have : IsProbabilityMeasure (twoPointRadiusLawAB (1 / 2) 2 (1 / 6)) :=
    isProbabilityMeasure_twoPointRadiusLawAB (1 / 2) 2 hq_Icc
  have : IsProbabilityMeasure (uniformSphereMeasure d) :=
    isProbabilityMeasure_uniformSphereMeasure hd1
  have hprob1 : (twoPointRadiusLaw01 p) univ = 1 := measure_univ
  have hprob2 : (twoPointRadiusLawAB (1 / 2) 2 (1 / 6)) univ = 1 := measure_univ
  have hprobS : (uniformSphereMeasure d) univ = 1 := measure_univ
  let ℙ₁ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (twoPointRadiusLaw01 p).prod (uniformSphereMeasure d)
  let ℙ₂ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (twoPointRadiusLawAB (1 / 2) 2 (1 / 6)).prod (uniformSphereMeasure d)
  have hR : ProbabilityTheory.HasLaw (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (twoPointRadiusLaw01 p) ℙ₁ :=
    ⟨measurable_fst.aemeasurable, by simp only [ℙ₁, Measure.map_fst_prod, hprobS, one_smul]⟩
  have hS : ProbabilityTheory.HasLaw (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (twoPointRadiusLawAB (1 / 2) 2 (1 / 6)) ℙ₂ :=
    ⟨measurable_fst.aemeasurable, by simp only [ℙ₂, Measure.map_fst_prod, hprobS, one_smul]⟩
  have hU₁ : ProbabilityTheory.HasLaw (Prod.snd : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (uniformSphereMeasure d) ℙ₁ :=
    ⟨measurable_snd.aemeasurable, by simp only [ℙ₁, Measure.map_snd_prod, hprob1, one_smul]⟩
  have hU₂ : ProbabilityTheory.HasLaw (Prod.snd : ℝ × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (uniformSphereMeasure d) ℙ₂ :=
    ⟨measurable_snd.aemeasurable, by simp only [ℙ₂, Measure.map_snd_prod, hprob2, one_smul]⟩
  have hRU₁ : ProbabilityTheory.IndepFun (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      Prod.snd ℙ₁ := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp only [ℙ₁, Measure.map_fst_prod, Measure.map_snd_prod, hprob1, hprobS, one_smul]
    have hid_fun : (fun ω : ℝ × EuclideanSpace ℝ (Fin d) ↦ (ω.1, ω.2)) = id :=
      funext fun _ ↦ rfl
    rw [hid_fun, Measure.map_id]
  have hSU₂ : ProbabilityTheory.IndepFun (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      Prod.snd ℙ₂ := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp only [ℙ₂, Measure.map_fst_prod, Measure.map_snd_prod, hprob2, hprobS, one_smul]
    have hid_fun : (fun ω : ℝ × EuclideanSpace ℝ (Fin d) ↦ (ω.1, ω.2)) = id :=
      funext fun _ ↦ rfl
    rw [hid_fun, Measure.map_id]
  have hthm := radial_two_point_counterexample hd ha ha1 hb hq0 hq1 hp_Ioc hR hS hU₁ hU₂ hRU₁ hSU₂
  let f : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ z.1 • z.2
  have hf_meas : Measurable f := (continuous_fst.smul continuous_snd).measurable
  let μX : Measure (EuclideanSpace ℝ (Fin d)) := ℙ₁.map f
  let μY : Measure (EuclideanSpace ℝ (Fin d)) := ℙ₂.map f
  have hprobX : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hprobY : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hidX : ProbabilityTheory.IdentDistrib f id ℙ₁ μX :=
    ⟨hf_meas.aemeasurable, measurable_id.aemeasurable, by simp [μX, Measure.map_id]⟩
  have hidY : ProbabilityTheory.IdentDistrib f id ℙ₂ μY :=
    ⟨hf_meas.aemeasurable, measurable_id.aemeasurable, by simp [μY, Measure.map_id]⟩
  refine ⟨μX, μY, hprobX, hprobY,
    isRadialMeasure_map_smul_prod hd1 (twoPointRadiusLaw01 p),
    isRadialMeasure_map_smul_prod hd1 (twoPointRadiusLawAB (1 / 2) 2 (1 / 6)), ?_, ?_⟩
  · exact (IdentDistrib.projectedConvexOrderRV_iff hidX hidY).mp hthm.2.2.2.2.1
  · intro hcx
    exact hthm.2.2.2.2.2 ((IdentDistrib.convexOrderRV_iff hidX hidY).mpr hcx)

end Counterexamples

end Papers.arxiv_2610_07404
