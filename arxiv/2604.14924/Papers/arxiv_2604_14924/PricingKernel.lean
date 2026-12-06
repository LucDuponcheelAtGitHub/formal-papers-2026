module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Black–Scholes Market, Pricing Kernel, and Risk-Neutral Measure

Formalization of the Black–Scholes market model, market price of risk, pricing kernel `ξ_t`,
truncated pricing kernel ratio `Z_{t,s} = ξ_s / ξ_t`, exact real-power moments, equivalent
risk-neutral measure `ℚ_t`, and lognormal CDF/PDF of `Z_{t,T}` from
`main.tex`:

## Main declarations

* `Papers.arxiv_2604_14924.BlackScholesMarket`,
  `Papers.arxiv_2604_14924.BlackScholesMarket.det_vol_ne_zero`,
  `Papers.arxiv_2604_14924.BlackScholesMarket.marketPriceOfRisk`,
  `Papers.arxiv_2604_14924.BlackScholesMarket.marketPriceOfRisk_ne_zero_iff`.
* `Papers.arxiv_2604_14924.pricingKernel`, `Papers.arxiv_2604_14924.pricingRatio`,
  `Papers.arxiv_2604_14924.indep_pricingRatio`,
  `Papers.arxiv_2604_14924.integrable_rpow_pricingRatio`,
  `Papers.arxiv_2604_14924.integral_rpow_pricingRatio`,
  `Papers.arxiv_2604_14924.integral_pricingRatio`,
  `Papers.arxiv_2604_14924.riskNeutralMeasure`,
  `Papers.arxiv_2604_14924.isProbabilityMeasure_riskNeutralMeasure`.
* `Papers.arxiv_2604_14924.stdNormalCDF`, `Papers.arxiv_2604_14924.stdNormalPDF`,
  `Papers.arxiv_2604_14924.dHat`, `Papers.arxiv_2604_14924.pricingRatioCDF`,
  `Papers.arxiv_2604_14924.pricingRatioPDF`,
  `Papers.arxiv_2604_14924.weightedPricingRatioPDF`,
  `Papers.arxiv_2604_14924.probReal_pricingRatio_le_eq_cdf`,
  `Papers.arxiv_2604_14924.map_pricingRatio_eq_withDensity`,
  `Papers.arxiv_2604_14924.integral_comp_pricingRatio`.
* `Papers.arxiv_2604_14924.benchmarkMarket`,
  `Papers.arxiv_2604_14924.benchmarkMarket_marketPriceOfRisk_ne_zero`.

## Source correspondence

Corresponds to `main.tex`:
* Section 2 (lines 303–340, 536–556, 613–615): Black–Scholes market, `θ`, `ξ_t`,
  `Z_{t,s}`, `𝔼[Z_{t,s}] = e^{-r(s-t)}`, and `ℚ_t`.
* Section 5.1 (lines 1032–1066): lognormal CDF `F_{Z_{t,T}}`, PDF
  `f_{Z_{t,T}}`, and weighted density `ψ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 2: Black–Scholes Market and Market Price of Risk -/

section Market

/-- A `d`-dimensional Black–Scholes financial market with horizon `T > 0`, risk-free rate `r`,
asset drift vector `μ`, and volatility matrix `σ` satisfying uniform ellipticity. -/
structure BlackScholesMarket (d : ℕ) where
  /-- Investment horizon `T`. -/
  horizon : ℝ
  /-- Positivity of the investment horizon `T > 0`. -/
  horizon_pos : 0 < horizon
  /-- Constant risk-free interest rate `r`. -/
  rate : ℝ
  /-- Constant risky-asset drift vector `μ ∈ ℝᵈ`. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- Constant `d × d` volatility matrix `σ`. -/
  vol : Matrix (Fin d) (Fin d) ℝ
  /-- Uniform ellipticity `ηᵀ (σ σᵀ) η ≥ ε ‖η‖₂²` for some `ε > 0`. -/
  ellipticity_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ η : EuclideanSpace ℝ (Fin d),
    ε * ‖η‖ ^ 2 ≤ ⟪η, Matrix.toEuclideanLin (vol * vol.transpose) η⟫

variable {d : ℕ}

/-- The investment horizon as a nonnegative real number. -/
def BlackScholesMarket.horizonNNReal (M : BlackScholesMarket d) : ℝ≥0 :=
  ⟨M.horizon, M.horizon_pos.le⟩

@[simp]
theorem BlackScholesMarket.coe_horizonNNReal (M : BlackScholesMarket d) :
    (M.horizonNNReal : ℝ) = M.horizon := by rfl

theorem BlackScholesMarket.horizonNNReal_pos (M : BlackScholesMarket d) :
    0 < M.horizonNNReal := M.horizon_pos

/-- Quadratic form identity `⟪η, (σ σᵀ) η⟫ = ∑ j, (σᵀ η)_j²`. -/
theorem BlackScholesMarket.inner_vol_mul_transpose_self (M : BlackScholesMarket d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ⟪η, Matrix.toEuclideanLin (M.vol * M.vol.transpose) η⟫ =
      ∑ j : Fin d, (M.vol.transpose.mulVec η.ofLp j) ^ 2 := by
  rw [PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin d, (∑ k : Fin d, (∑ j : Fin d, M.vol i j * M.vol k j) * η k) * η i
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (M.vol i j * η i) * (M.vol k j * η k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin d, (∑ i : Fin d, M.vol i j * η i) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

/-- Uniform ellipticity implies `M.vol.det ≠ 0`. -/
theorem BlackScholesMarket.det_vol_ne_zero (M : BlackScholesMarket d) : M.vol.det ≠ 0 := by
  intro hdet
  have hdetT : M.vol.transpose.det = 0 := by simpa [Matrix.det_transpose] using hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let η : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  obtain ⟨ε, hε, hellip⟩ := M.ellipticity_exists
  have hle := hellip η
  rw [M.inner_vol_mul_transpose_self] at hle
  have hsum0 : (∑ j : Fin d, (M.vol.transpose.mulVec η.ofLp j) ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have h0 : M.vol.transpose.mulVec v j = 0 := congrFun hv_zero j
      change (M.vol.transpose.mulVec v j) ^ 2 = 0; rw [h0, sq, mul_zero]
  rw [hsum0] at hle
  have hη0 : η = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hε) (sq_nonneg _)))
  exact hv_ne (congrArg WithLp.ofLp hη0)

/-- The determinant of `M.vol` is a unit in `ℝ`. -/
theorem BlackScholesMarket.isUnit_det_vol (M : BlackScholesMarket d) : IsUnit M.vol.det :=
  M.det_vol_ne_zero.isUnit

/-- Canonical `Invertible` instance on `M.vol` derived from uniform ellipticity. -/
@[instance_reducible]
def BlackScholesMarket.invertibleVol (M : BlackScholesMarket d) : Invertible M.vol :=
  let _ : Invertible M.vol.det := M.isUnit_det_vol.invertible
  Matrix.invertibleOfDetInvertible M.vol

@[simp]
theorem BlackScholesMarket.vol_mul_inv (M : BlackScholesMarket d) : M.vol * M.vol⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M.vol M.isUnit_det_vol

@[simp]
theorem BlackScholesMarket.inv_mul_vol (M : BlackScholesMarket d) : M.vol⁻¹ * M.vol = 1 :=
  Matrix.nonsing_inv_mul M.vol M.isUnit_det_vol

/-- The all-ones vector `𝟏_d ∈ ℝᵈ`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

@[simp, grind =]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- The market price of risk vector `θ := σ⁻¹ (μ - r 𝟏_d)`. -/
def BlackScholesMarket.marketPriceOfRisk (M : BlackScholesMarket d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (M.vol⁻¹.mulVec (M.drift - M.rate • onesVec d).ofLp)

theorem BlackScholesMarket.marketPriceOfRisk_def (M : BlackScholesMarket d) :
    M.marketPriceOfRisk = WithLp.toLp 2 (M.vol⁻¹.mulVec (M.drift - M.rate • onesVec d).ofLp) :=
  by rfl

@[simp]
theorem BlackScholesMarket.vol_mulVec_marketPriceOfRisk (M : BlackScholesMarket d) :
    M.vol.mulVec M.marketPriceOfRisk.ofLp = (M.drift - M.rate • onesVec d).ofLp := by
  change M.vol.mulVec (M.vol⁻¹.mulVec (M.drift - M.rate • onesVec d).ofLp) = _
  rw [Matrix.mulVec_mulVec, M.vol_mul_inv, Matrix.one_mulVec]

theorem BlackScholesMarket.toEuclideanLin_vol_marketPriceOfRisk (M : BlackScholesMarket d) :
    Matrix.toEuclideanLin M.vol M.marketPriceOfRisk = M.drift - M.rate • onesVec d := by
  ext i
  change M.vol.mulVec M.marketPriceOfRisk.ofLp i = _
  rw [M.vol_mulVec_marketPriceOfRisk]

/-- `θ ≠ 0` if and only if `μ ≠ r 𝟏_d`. -/
theorem BlackScholesMarket.marketPriceOfRisk_ne_zero_iff (M : BlackScholesMarket d) :
    M.marketPriceOfRisk ≠ 0 ↔ M.drift ≠ M.rate • onesVec d := by
  refine ⟨fun hθ heq ↦ hθ ?_, fun hμ hθ ↦ hμ ?_⟩
  · ext i; simp [BlackScholesMarket.marketPriceOfRisk, heq]
  · have h := M.vol_mulVec_marketPriceOfRisk
    rw [hθ] at h
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero] at h
    exact sub_eq_zero.mp (WithLp.ofLp_injective (p := (2 : ℝ≥0∞)) h.symm)

end Market

/-! ### Pricing Kernel, Truncated Ratio, Moments, and Risk-Neutral Measure -/

section PricingKernel

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Black–Scholes pricing kernel
`ξ_t = exp (-(r + ‖θ‖₂² / 2) t - ∑ i, θ_i W_{i,t})`. -/
def pricingKernel (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (t : ℝ) -
    ∑ i : Fin d, M.marketPriceOfRisk i * W i t ω)

theorem pricingKernel_def (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    pricingKernel M W = fun (t : ℝ≥0) (ω : Ω) ↦
      Real.exp (-(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (t : ℝ) -
        ∑ i : Fin d, M.marketPriceOfRisk i * W i t ω) := by rfl

@[simp, grind =]
theorem pricingKernel_apply (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    pricingKernel M W t ω =
      Real.exp (-(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (t : ℝ) -
        ∑ i : Fin d, M.marketPriceOfRisk i * W i t ω) := by rfl

theorem pricingKernel_pos (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 < pricingKernel M W t ω := by
  rw [pricingKernel_apply M]; exact Real.exp_pos _

theorem pricingKernel_zero (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    {ω : Ω} (hW0 : ∀ i : Fin d, W i 0 ω = 0) :
    pricingKernel M W 0 ω = 1 := by
  rw [pricingKernel_apply M]; simp [hW0]

/-- The truncated pricing kernel ratio `Z_{t,s} := ξ_s / ξ_t`. -/
def pricingRatio (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) : ℝ :=
  pricingKernel M W s ω / pricingKernel M W t ω

theorem pricingRatio_def (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    pricingRatio M W = fun t s ω ↦ pricingKernel M W s ω / pricingKernel M W t ω := by rfl

@[simp, grind =]
theorem pricingRatio_apply (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) :
    pricingRatio M W t s ω = pricingKernel M W s ω / pricingKernel M W t ω := by rfl

theorem pricingRatio_pos (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) : 0 < pricingRatio M W t s ω :=
  div_pos (pricingKernel_pos M W s ω) (pricingKernel_pos M W t ω)

theorem pricingRatio_self (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : pricingRatio M W t t ω = 1 :=
  div_self (pricingKernel_pos M W t ω).ne'

theorem pricingRatio_eq_exp (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) :
    pricingRatio M W t s ω =
      Real.exp (-(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * ((s : ℝ) - (t : ℝ)) -
        ∑ i : Fin d, M.marketPriceOfRisk i * (W i s ω - W i t ω)) := by
  rw [pricingRatio_apply M, pricingKernel_apply M, pricingKernel_apply M, ← Real.exp_sub]
  congr 1; simp only [mul_sub, Finset.sum_sub_distrib]; ring

theorem pricingKernel_mul_pricingRatio (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) :
    pricingKernel M W t ω * pricingRatio M W t s ω = pricingKernel M W s ω :=
  mul_div_cancel₀ _ (pricingKernel_pos M W t ω).ne'

theorem pricingKernel_zero_ae_eq_one {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    pricingKernel M W 0 =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin d, W i 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ (hW.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero
  filter_upwards [hae] with ω hω
  exact pricingKernel_zero M W hω

theorem pricingKernel_measurable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t : ℝ≥0) :
    Measurable[ℱ t] (pricingKernel M W t) := by
  rw [pricingKernel_def M]
  exact Measurable.exp (measurable_const.sub
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hW.2.2.1 i t)))

/-- For `t ≤ s`, `Z_{t,s}` is independent of `ℱ t` under `P`. -/
theorem indep_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) :
    Indep (MeasurableSpace.comap (pricingRatio M W t s) inferInstance) (ℱ t) P := by
  let g : (Fin d → ℝ) → ℝ := fun v ↦
    Real.exp (-(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * ((s : ℝ) - (t : ℝ)) -
      ∑ i : Fin d, M.marketPriceOfRisk i * v i)
  have hg : Measurable g := Measurable.exp (measurable_const.sub
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)))
  have hcomp : pricingRatio M W t s = g ∘ (fun ω i ↦ W i s ω - W i t ω) := by
    ext ω; exact pricingRatio_eq_exp M W t s ω
  refine indep_of_indep_of_le_left (hW.2.2.2 hst).2 ?_
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- For `t ≤ s`, `Z_{t,s}` is independent of `ξ_t` under `P`. -/
theorem indepFun_pricingRatio_pricingKernel {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) :
    IndepFun (pricingRatio M W t s) (pricingKernel M W t) P :=
  (IndepFun_iff_Indep _ _ P).mpr
    (indep_of_indep_of_le_right (indep_pricingRatio M hW hst)
      (pricingKernel_measurable M hW t).comap_le)

private lemma hasLaw_finsetSum_gaussianReal {ι : Type*} (J : Finset ι) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hind : iIndepFun X P) (hlaw : ∀ i ∈ J, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    HasLaw (fun ω ↦ ∑ i ∈ J, X i ω) (gaussianReal 0 (∑ i ∈ J, v i)) P := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]; exact ⟨aemeasurable_const, by simp⟩
  | insert a J ha ih =>
    have hlaw_J := ih fun i hi ↦ hlaw i (Finset.mem_insert_of_mem hi)
    have hlaw_a := hlaw a (Finset.mem_insert_self a J)
    have hind_aJ : IndepFun (X a) (fun ω ↦ ∑ i ∈ J, X i ω) P := by
      let f : ↥(insert a J : Finset ι) → Ω → ℝ := fun j ↦ X j.1
      have hf_ind : iIndepFun f P :=
        hind.precomp (g := (Subtype.val : ↥(insert a J : Finset ι) → ι)) Subtype.coe_injective
      have hf_meas : ∀ j, AEMeasurable (f j) P := fun j ↦ (hlaw j.1 j.2).aemeasurable
      have h1 := hf_ind.indepFun_finsetSum_of_notMem₀ hf_meas
        (s := Finset.univ.filter fun j : ↥(insert a J : Finset ι) ↦ j.1 ∈ J)
        (i := ⟨a, Finset.mem_insert_self a J⟩) (by simpa using ha)
      have hsum_eq :
          (∑ j ∈ Finset.univ.filter fun j : ↥(insert a J : Finset ι) ↦ j.1 ∈ J, f j) =
          fun ω ↦ ∑ i ∈ J, X i ω := by
        ext ω
        simp only [Finset.sum_apply]
        refine Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_insert_of_mem hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩) (fun _ _ ↦ rfl)
      exact hsum_eq ▸ h1.symm
    refine ⟨by
      simp_rw [Finset.sum_insert ha]; exact hlaw_a.aemeasurable.add hlaw_J.aemeasurable, ?_⟩
    have heq : (fun ω ↦ ∑ i ∈ insert a J, X i ω) = X a + (fun ω ↦ ∑ i ∈ J, X i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hind_aJ hlaw_a hlaw_J, zero_add,
      Finset.sum_insert ha]

/-- For `t ≤ s`, `ω ↦ ∑ i, θ_i (W_{i,s} - W_{i,t})` is centered Gaussian with variance
`‖θ‖² (s - t)`. -/
theorem hasLaw_sum_marketPriceOfRisk_mul_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) :
    HasLaw (fun ω ↦ ∑ i : Fin d, M.marketPriceOfRisk i * (W i s ω - W i t ω))
      (gaussianReal 0 (Real.toNNReal (‖M.marketPriceOfRisk‖ ^ 2 * ((s : ℝ) - (t : ℝ))))) P := by
  have := hW.isProbabilityMeasure
  let X : Fin d → Ω → ℝ := fun i ω ↦ M.marketPriceOfRisk i * (W i s ω - W i t ω)
  let v : Fin d → ℝ≥0 := fun i ↦ ⟨M.marketPriceOfRisk i ^ 2, sq_nonneg _⟩ * (s - t)
  have hind : iIndepFun X P :=
    (hW.2.2.2 hst).1.comp (fun i x ↦ M.marketPriceOfRisk i * x) (fun _ ↦ measurable_const_mul _)
  have hlaw : ∀ i : Fin d, HasLaw (X i) (gaussianReal 0 (v i)) P := fun i ↦ by
    have h0 := gaussianReal_const_mul
      ((hW.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hst) (M.marketPriceOfRisk i)
    have h0' : HasLaw (fun ω ↦ M.marketPriceOfRisk i * (W i s ω - W i t ω))
        (gaussianReal (M.marketPriceOfRisk i * 0)
          (⟨M.marketPriceOfRisk i ^ 2, sq_nonneg _⟩ * (s - t))) P := h0
    simpa [X, v, mul_zero] using h0'
  convert hasLaw_finsetSum_gaussianReal Finset.univ hind fun i _ ↦ hlaw i using 2
  ext
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hst))),
    EuclideanSpace.norm_sq_eq]
  simp only [NNReal.coe_sum, Real.norm_eq_abs, sq_abs]
  have hmul : (∑ i : Fin d, (M.marketPriceOfRisk.ofLp i ^ 2 * ((s : ℝ) - (t : ℝ)))) =
      (∑ i : Fin d, M.marketPriceOfRisk.ofLp i ^ 2) * ((s : ℝ) - (t : ℝ)) :=
    (Finset.sum_mul Finset.univ (fun i ↦ M.marketPriceOfRisk.ofLp i ^ 2) _).symm
  rw [← hmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (v i : ℝ) = ((⟨M.marketPriceOfRisk.ofLp i ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) *
      ((s - t : ℝ≥0) : ℝ) := NNReal.coe_mul _ _
  have h2 : ((s - t : ℝ≥0) : ℝ) = (s : ℝ) - (t : ℝ) := NNReal.coe_sub hst
  rw [h1, h2]

/-- Every real power `Z_{t,s}^p` is integrable under `P` for `t ≤ s`. -/
theorem integrable_rpow_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) (p : ℝ) :
    Integrable (fun ω ↦ pricingRatio M W t s ω ^ p) P := by
  have hlaw := hasLaw_sum_marketPriceOfRisk_mul_sub M hW hst
  set m : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * ((s : ℝ) - (t : ℝ))
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin d, M.marketPriceOfRisk i * (W i s ω - W i t ω)
  have heq : (fun ω ↦ pricingRatio M W t s ω ^ p) =
      fun ω ↦ Real.exp (p * m) * Real.exp ((-p) * Y ω) := by
    ext ω; rw [pricingRatio_eq_exp, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  rw [heq]
  have hint : Integrable ((fun x ↦ Real.exp (-p * x)) ∘ Y) P :=
    hlaw.integrable_comp (integrable_exp_mul_gaussianReal (-p))
  exact hint.const_mul (Real.exp (p * m))

/-- Exact formula for `𝔼[Z_{t,s}^p]` for all `p : ℝ` and `t ≤ s`. -/
theorem integral_rpow_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) (p : ℝ) :
    ∫ ω, pricingRatio M W t s ω ^ p ∂P =
      Real.exp ((-p * (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) +
        p ^ 2 * ‖M.marketPriceOfRisk‖ ^ 2 / 2) * ((s : ℝ) - (t : ℝ))) := by
  have hlaw := hasLaw_sum_marketPriceOfRisk_mul_sub M hW hst
  set m : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * ((s : ℝ) - (t : ℝ))
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin d, M.marketPriceOfRisk i * (W i s ω - W i t ω)
  have heq : (fun ω ↦ pricingRatio M W t s ω ^ p) =
      fun ω ↦ Real.exp (p * m) * Real.exp ((-p) * Y ω) := by
    ext ω; rw [pricingRatio_eq_exp, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul]
  change Real.exp (p * m) * mgf Y P (-p) = _
  rw [mgf_gaussianReal hlaw (-p), ← Real.exp_add]
  congr 1
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hst)))]
  simp only [m]; ring

theorem integrable_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) :
    Integrable (pricingRatio M W t s) P := by
  simpa only [Real.rpow_one] using integrable_rpow_pricingRatio M hW hst 1

/-- `𝔼[Z_{t,s}] = e^{-r(s - t)}` for `t ≤ s`. -/
theorem integral_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hst : t ≤ s) :
    ∫ ω, pricingRatio M W t s ω ∂P = Real.exp (-M.rate * ((s : ℝ) - (t : ℝ))) := by
  have h := integral_rpow_pricingRatio M hW hst 1
  simp only [Real.rpow_one, neg_mul, one_mul, one_pow] at h
  rw [h]; congr 1; ring

theorem integral_exp_mul_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, Real.exp (M.rate * ((T : ℝ) - (t : ℝ))) * pricingRatio M W t T ω ∂P = 1 := by
  rw [integral_const_mul, integral_pricingRatio M hW htT, ← Real.exp_add]; simp

/-- The equivalent risk-neutral probability measure `ℚ_t` with Radon–Nikodym derivative
`dℚ_t / dℙ = e^{r(T - t)} Z_{t,T}`. -/
def riskNeutralMeasure (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t T : ℝ≥0) (P : Measure Ω) : Measure Ω :=
  P.withDensity fun ω ↦
    ENNReal.ofReal (Real.exp (M.rate * ((T : ℝ) - (t : ℝ))) * pricingRatio M W t T ω)

theorem riskNeutralMeasure_def (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t T : ℝ≥0) (P : Measure Ω) :
    riskNeutralMeasure M W t T P = P.withDensity fun ω ↦
      ENNReal.ofReal (Real.exp (M.rate * ((T : ℝ) - (t : ℝ))) * pricingRatio M W t T ω) := by rfl

lemma aemeasurable_pricingRatio {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T) :
    AEMeasurable (pricingRatio M W t T) P :=
  (integrable_pricingRatio M hW htT).aemeasurable

/-- `ℚ_t` is a probability measure whenever `t ≤ T`. -/
theorem isProbabilityMeasure_riskNeutralMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T) :
    IsProbabilityMeasure (riskNeutralMeasure M W t T P) := by
  refine ⟨?_⟩
  rw [riskNeutralMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun ω ↦ Real.exp (M.rate * ((T : ℝ) - (t : ℝ))) *
      pricingRatio M W t T ω) P :=
    (integrable_pricingRatio M hW htT).const_mul _
  have hnn : 0 ≤ᵐ[P] fun ω ↦ Real.exp (M.rate * ((T : ℝ) - (t : ℝ))) *
      pricingRatio M W t T ω :=
    Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (pricingRatio_pos M W t T ω).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_mul_pricingRatio M hW htT,
    ENNReal.ofReal_one]

theorem riskNeutralMeasure_absolutelyContinuous (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t T : ℝ≥0) (P : Measure Ω) :
    riskNeutralMeasure M W t T P ≪ P := by
  rw [riskNeutralMeasure_def M]; exact withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous_riskNeutralMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t T : ℝ≥0} (htT : t ≤ T) :
    P ≪ riskNeutralMeasure M W t T P :=
  withDensity_absolutelyContinuous'
    ((aemeasurable_pricingRatio M hW htT).const_mul _).ennreal_ofReal
    (Eventually.of_forall fun ω ↦
      (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (pricingRatio_pos M W t T ω))).ne')

end PricingKernel

/-! ### Lognormal CDF, PDF, and Density Pushforward -/

section LognormalDensity

variable {d : ℕ}

/-- Standard normal cumulative distribution function `Φ`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- Standard normal probability density function `Φ'`. -/
def stdNormalPDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

theorem stdNormalPDF_def (x : ℝ) :
    stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := by rfl

theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  gaussianPDFReal_nonneg 0 1 x

theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The lognormal standardization argument
`d̂(t, z) := -(log z + (r + ‖θ‖₂² / 2)(T - t)) / (‖θ‖₂ √(T - t))`. -/
def dHat (M : BlackScholesMarket d) (t z : ℝ) : ℝ :=
  -(1 / (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) *
    (Real.log z + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t))

theorem dHat_def (M : BlackScholesMarket d) (t z : ℝ) :
    dHat M t z = -(1 / (‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) *
      (Real.log z + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t)) := by rfl

/-- Cumulative distribution function `F_{Z_{t,T}}(z)` of the truncated pricing kernel ratio
`Z_{t,T}`: `1 - Φ(d̂(t, z))` for `z > 0` and `0` otherwise. -/
def pricingRatioCDF (M : BlackScholesMarket d) (t z : ℝ) : ℝ :=
  if 0 < z then 1 - stdNormalCDF (dHat M t z) else 0

theorem pricingRatioCDF_def (M : BlackScholesMarket d) (t z : ℝ) :
    pricingRatioCDF M t z = if 0 < z then 1 - stdNormalCDF (dHat M t z) else 0 := by rfl

/-- Probability density function `f_{Z_{t,T}}(z)` of `Z_{t,T}`:
`(z ‖θ‖₂ √(T - t))⁻¹ Φ'(d̂(t, z))` for `z > 0` and `0` otherwise. -/
def pricingRatioPDF (M : BlackScholesMarket d) (t z : ℝ) : ℝ :=
  if 0 < z then
    (1 / (z * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) * stdNormalPDF (dHat M t z)
  else 0

theorem pricingRatioPDF_def (M : BlackScholesMarket d) (t z : ℝ) :
    pricingRatioPDF M t z =
      if 0 < z then
        (1 / (z * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t))) * stdNormalPDF (dHat M t z)
      else 0 := by rfl

/-- Weighted density `ψ(z) := z f_{Z_{t,T}}(z)`. -/
def weightedPricingRatioPDF (M : BlackScholesMarket d) (t z : ℝ) : ℝ :=
  z * pricingRatioPDF M t z

theorem weightedPricingRatioPDF_def (M : BlackScholesMarket d) (t z : ℝ) :
    weightedPricingRatioPDF M t z = z * pricingRatioPDF M t z := by rfl

theorem pricingRatioCDF_nonpos (M : BlackScholesMarket d) (t : ℝ) {z : ℝ} (hz : z ≤ 0) :
    pricingRatioCDF M t z = 0 := by simp [pricingRatioCDF_def M, hz.not_gt]

theorem pricingRatioPDF_nonpos (M : BlackScholesMarket d) (t : ℝ) {z : ℝ} (hz : z ≤ 0) :
    pricingRatioPDF M t z = 0 := by simp [pricingRatioPDF_def M, hz.not_gt]

theorem pricingRatioPDF_nonneg (M : BlackScholesMarket d) (t z : ℝ) :
    0 ≤ pricingRatioPDF M t z := by
  by_cases hz : 0 < z
  · simp only [pricingRatioPDF_def M, hz, ↓reduceIte]
    exact mul_nonneg (by positivity) (stdNormalPDF_nonneg _)
  · simp [pricingRatioPDF_def M, hz]

theorem pricingRatioPDF_pos (M : BlackScholesMarket d) {t z : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) (hz : 0 < z) :
    0 < pricingRatioPDF M t z := by
  simp only [pricingRatioPDF, hz, ↓reduceIte]
  have hnorm : 0 < ‖M.marketPriceOfRisk‖ := norm_pos_iff.mpr hθ
  have hrt : 0 < Real.sqrt (M.horizon - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  exact mul_pos (by positivity) (stdNormalPDF_pos _)

private lemma measurable_pricingRatioPDF (M : BlackScholesMarket d) (t : ℝ) :
    Measurable (pricingRatioPDF M t) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine (measurable_const.div ((measurable_id.mul measurable_const).mul measurable_const)).mul ?_
  exact (measurable_gaussianPDFReal 0 1).comp
    (measurable_const.mul ((Real.measurable_log).add measurable_const))

theorem hasDerivAt_pricingRatioCDF_pos (M : BlackScholesMarket d) {t z : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) (hz : 0 < z) :
    HasDerivAt (pricingRatioCDF M t) (pricingRatioPDF M t z) z := by
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  have hdHat : HasDerivAt (dHat M t) (-(1 / (z * σ))) z := by
    have hlog := (Real.hasDerivAt_log hz.ne').add_const
      ((M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - t))
    convert hlog.const_mul (-(1 / σ)) using 1
    · ext w; simp [dHat, σ]
    · field_simp [hz.ne', hσ.ne']
  have hcdf := ((hasDerivAt_stdNormalCDF (dHat M t z)).comp z hdHat).const_sub 1
  have hcongr : pricingRatioCDF M t =ᶠ[𝓝 z] fun w ↦ 1 - stdNormalCDF (dHat M t w) := by
    filter_upwards [Ioi_mem_nhds hz] with w (hw : 0 < w); simp [pricingRatioCDF, hw]
  refine (hcdf.congr_of_eventuallyEq hcongr).congr_deriv ?_
  simp only [pricingRatioPDF, hz, ↓reduceIte]
  change -(stdNormalPDF (dHat M t z) * -(1 / (z * σ))) =
    1 / (z * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - t)) * stdNormalPDF (dHat M t z)
  simp only [σ]; field_simp [hz.ne', hσ.ne']

theorem hasDerivAt_pricingRatioCDF_ne_zero (M : BlackScholesMarket d) {t z : ℝ}
    (hθ : M.marketPriceOfRisk ≠ 0) (ht : t < M.horizon) (hz : z ≠ 0) :
    HasDerivAt (pricingRatioCDF M t) (pricingRatioPDF M t z) z := by
  rcases hz.lt_or_gt with hlt | hgt
  · rw [pricingRatioPDF_nonpos M t hlt.le]
    exact (hasDerivAt_const z 0).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with w (hw : w < 0)
      exact pricingRatioCDF_nonpos M t hw.le)
  · exact hasDerivAt_pricingRatioCDF_pos M hθ ht hgt

/-- Under `θ ≠ 0` and `t < T = M.horizon`, `pricingRatioCDF` is the exact CDF of `Z_{t,T}`. -/
theorem probReal_pricingRatio_le_eq_cdf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    (z : ℝ) :
    P.real {ω | pricingRatio M W t T ω ≤ z} = pricingRatioCDF M (t : ℝ) z := by
  rcases le_or_gt z 0 with hz | hz
  · have hempty : {ω | pricingRatio M W t T ω ≤ z} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hz.trans_lt (pricingRatio_pos M W t T ω)
    rw [hempty, measureReal_empty, pricingRatioCDF_nonpos M (t : ℝ) hz]
  · simp only [pricingRatioCDF, hz, ↓reduceIte]
    have hht : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
    set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - (t : ℝ))
    have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr hht))
    set v : ℝ≥0 := Real.toNNReal (‖M.marketPriceOfRisk‖ ^ 2 * ((T : ℝ) - (t : ℝ)))
    have hv_coe : (v : ℝ) = σ ^ 2 := by
      rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast ht.le)))]
      simp only [σ, hT, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hht.le)]
    have hv_ne : v ≠ 0 := fun hv0 ↦
      hσ.ne' (sq_eq_zero_iff.mp (hv_coe ▸ congrArg NNReal.toReal hv0))
    have hsqrtv : Real.sqrt (v : ℝ) = σ := by rw [hv_coe, Real.sqrt_sq hσ.le]
    let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin d, M.marketPriceOfRisk i * (W i T ω - W i t ω)
    have hlaw := hasLaw_sum_marketPriceOfRisk_mul_sub M hW ht.le
    set x : ℝ := dHat M (t : ℝ) z * σ
    have hset : {ω | pricingRatio M W t T ω ≤ z} = {ω | x ≤ Y ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, pricingRatio_eq_exp]
      rw [← Real.le_log_iff_exp_le hz]
      have hx_eq : x = -(Real.log z + (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) *
          (M.horizon - (t : ℝ))) := by
        simp only [x, dHat, σ]
        field_simp [hσ.ne']
      rw [hx_eq, hT]; constructor <;> intro h <;> linarith
    rw [hset, hlaw.measureReal_eq (p := fun y : ℝ ↦ x ≤ y) measurableSet_Ici]
    have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
    have hIoi : (gaussianReal 0 v).real (Ici x) = (gaussianReal 0 v).real (Ioi x) := by
      have hdisj : Disjoint (Ioi x) {x} := Set.disjoint_singleton_right.mpr self_notMem_Ioi
      rw [← Ioi_union_left, measureReal_union hdisj (measurableSet_singleton x)
        (measure_ne_top _ _) (measure_ne_top _ _),
        show (gaussianReal 0 v).real {x} = 0 from by
          simp [measureReal_def, measure_singleton],
        add_zero]
    change (gaussianReal 0 v).real (Ici x) = 1 - stdNormalCDF (dHat M (t : ℝ) z)
    rw [hIoi, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne x,
      zero_sub, hsqrtv, show -x / σ = -(dHat M (t : ℝ) z) by simp only [x]; field_simp [hσ.ne']]
    exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg _

/-- Under `θ ≠ 0` and `t < T = M.horizon`, the law of `Z_{t,T}` under `P` has Lebesgue density
`pricingRatioPDF M (t : ℝ)`. -/
theorem map_pricingRatio_eq_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T) :
    Measure.map (pricingRatio M W t T) P =
      volume.withDensity fun z ↦ ENNReal.ofReal (pricingRatioPDF M (t : ℝ) z) := by
  have := hW.isProbabilityMeasure
  have hht : (t : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht)
  set σ : ℝ := ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - (t : ℝ))
  have hσ : 0 < σ := mul_pos (norm_pos_iff.mpr hθ) (Real.sqrt_pos.mpr (sub_pos.mpr hht))
  set m : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) * (M.horizon - (t : ℝ))
  set v : ℝ≥0 := Real.toNNReal (‖M.marketPriceOfRisk‖ ^ 2 * ((T : ℝ) - (t : ℝ)))
  have hv_coe : (v : ℝ) = σ ^ 2 := by
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast ht.le)))]
    simp only [σ, hT, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hht.le)]
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hσ.ne' (sq_eq_zero_iff.mp (hv_coe ▸ congrArg NNReal.toReal hv0))
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin d, M.marketPriceOfRisk i * (W i T ω - W i t ω)
  have hlaw_log : HasLaw (fun ω ↦ m - Y ω) (gaussianReal m v) P := by
    simpa [sub_zero] using
      gaussianReal_const_sub (hasLaw_sum_marketPriceOfRisk_mul_sub M hW ht.le) m
  have hexp_eq : pricingRatio M W t T = Real.exp ∘ (fun ω ↦ m - Y ω) := by
    ext ω
    change pricingRatio M W t T ω = Real.exp (m - Y ω)
    rw [pricingRatio_eq_exp, hT]
  have hmap : Measure.map (pricingRatio M W t T) P = (gaussianReal m v).map Real.exp := by
    have hmp : HasLaw Real.exp ((gaussianReal m v).map Real.exp) (gaussianReal m v) :=
      { aemeasurable := Real.continuous_exp.measurable.aemeasurable
        map_eq := rfl }
    rw [hexp_eq, (hmp.comp hlaw_log).map_eq]
  have hdens_eq : ∀ y : ℝ, pricingRatioPDF M (t : ℝ) (Real.exp y) * Real.exp y =
      gaussianPDFReal m v y := fun y ↦ by
    have hrt2 : Real.sqrt (2 * π * σ ^ 2) = Real.sqrt (2 * π) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hdhat : dHat M (t : ℝ) (Real.exp y) = -(y - m) / σ := by
      simp only [dHat, Real.log_exp, m, σ]; field_simp [hσ.ne']; ring
    simp only [pricingRatioPDF, Real.exp_pos, ↓reduceIte, stdNormalPDF, gaussianPDFReal,
      NNReal.coe_one, mul_one, sub_zero, hv_coe]
    change (1 / (Real.exp y * ‖M.marketPriceOfRisk‖ *
        Real.sqrt (M.horizon - (t : ℝ))) *
        ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(dHat M (t : ℝ) (Real.exp y)) ^ 2 / 2))) *
          Real.exp y =
      (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2))
    rw [show Real.exp y * ‖M.marketPriceOfRisk‖ * Real.sqrt (M.horizon - (t : ℝ)) =
        Real.exp y * σ by simp only [σ]; ring, hrt2, hdhat,
      show -((-(y - m) / σ) ^ 2) / 2 = -(y - m) ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
    field_simp [hσ.ne', (Real.exp_pos y).ne']
  have hint_pdf : Integrable (pricingRatioPDF M (t : ℝ)) := by
    have h1 : Integrable (fun y ↦ Real.exp y • pricingRatioPDF M (t : ℝ) (Real.exp y)) :=
      (integrable_gaussianPDFReal m v).congr (Eventually.of_forall fun y ↦ by
        change gaussianPDFReal m v y = Real.exp y * pricingRatioPDF M (t : ℝ) (Real.exp y)
        rw [mul_comm, hdens_eq y])
    rw [integrable_comp_exp] at h1
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
    exact (integrableOn_zero.congr_fun (fun z hz ↦ (pricingRatioPDF_nonpos M (t : ℝ) hz).symm)
      measurableSet_Iic).union h1
  rw [hmap]
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs,
    gaussianReal_apply_eq_integral m hv_ne, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint_pdf.integrableOn
      (ae_of_all _ fun z ↦ pricingRatioPDF_nonneg M (t : ℝ) z)]
  congr 1
  have heq_ind : (fun x ↦ Real.exp x • s.indicator (pricingRatioPDF M (t : ℝ)) (Real.exp x)) =
      fun x ↦ (Real.exp ⁻¹' s).indicator (gaussianPDFReal m v) x := by
    ext y
    by_cases hy : Real.exp y ∈ s
    · simp only [mem_preimage, hy, indicator_of_mem, smul_eq_mul]; rw [mul_comm, hdens_eq]
    · simp [mem_preimage, hy, indicator_of_notMem]
  have heq_rhs : (Ioi (0 : ℝ)).indicator (s.indicator (pricingRatioPDF M (t : ℝ))) =
      s.indicator (pricingRatioPDF M (t : ℝ)) := by
    ext z
    by_cases hz : 0 < z
    · simp [hz]
    · simp only [mem_Ioi, hz, not_false_eq_true, indicator_of_notMem]
      by_cases hzs : z ∈ s
      · simp [hzs, pricingRatioPDF_nonpos M (t : ℝ) (not_lt.mp hz)]
      · simp [hzs]
  rw [← integral_indicator (Real.continuous_exp.measurable hs), ← heq_ind,
    integral_comp_exp (fun z ↦ s.indicator (pricingRatioPDF M (t : ℝ)) z),
    ← integral_indicator measurableSet_Ioi, heq_rhs, integral_indicator hs]

/-- Expectation of `F(Z_{t,T})` written as `(0, ∞)`-integral against `pricingRatioPDF M (t : ℝ)`. -/
theorem integral_comp_pricingRatio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (M : BlackScholesMarket d) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hθ : M.marketPriceOfRisk ≠ 0) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {F : ℝ → ℝ} (hFm : AEStronglyMeasurable F (Measure.map (pricingRatio M W t T) P)) :
    ∫ ω, F (pricingRatio M W t T ω) ∂P =
      ∫ z in Set.Ioi 0, F z * pricingRatioPDF M (t : ℝ) z := by
  have hmeas_Z := aemeasurable_pricingRatio M hW ht.le
  rw [← integral_map hmeas_Z hFm, map_pricingRatio_eq_withDensity M hW hθ hT ht,
    integral_withDensity_eq_integral_toReal_smul (measurable_pricingRatioPDF M _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : 0 < z
  · simp [hz, ENNReal.toReal_ofReal (pricingRatioPDF_nonneg M (t : ℝ) z), smul_eq_mul, mul_comm]
  · simp [hz, pricingRatioPDF_nonpos M (t : ℝ) (not_lt.mp hz)]

end LognormalDensity

/-! ### Non-Vacuity Benchmark Market Witness -/

section Witnesses

/-- Canonical 1-dimensional Black–Scholes benchmark market (`T = 10, r = 0.05, μ = 0.086, σ = 0.3`)
with non-zero market price of risk `θ = 0.12`. -/
@[expose]
def benchmarkMarket : BlackScholesMarket 1 where
  horizon := 10
  horizon_pos := by norm_num
  rate := 0.05
  drift := WithLp.toLp 2 (fun _ : Fin 1 ↦ (0.086 : ℝ))
  vol := Matrix.of ![![(0.3 : ℝ)]]
  ellipticity_exists := ⟨0.09, by norm_num, fun η ↦ by
    have h : ⟪η, Matrix.toEuclideanLin (Matrix.of ![![(0.3 : ℝ)]] *
        (Matrix.of ![![(0.3 : ℝ)]]).transpose) η⟫ = 0.09 * (η 0) ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      ring
    rw [h, EuclideanSpace.norm_sq_eq]; simp⟩

@[simp]
theorem benchmarkMarket_horizon : benchmarkMarket.horizon = 10 := by rfl

theorem benchmarkMarket_marketPriceOfRisk_ne_zero :
    benchmarkMarket.marketPriceOfRisk ≠ 0 := by
  rw [BlackScholesMarket.marketPriceOfRisk_ne_zero_iff]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  norm_num [benchmarkMarket, onesVec] at h0

end Witnesses

attribute [nolint defsWithUnderscore]
  BlackScholesMarket.horizon BlackScholesMarket.rate BlackScholesMarket.drift
  BlackScholesMarket.vol BlackScholesMarket.horizonNNReal BlackScholesMarket.invertibleVol
  onesVec BlackScholesMarket.marketPriceOfRisk pricingKernel pricingRatio riskNeutralMeasure
  stdNormalCDF stdNormalPDF dHat pricingRatioCDF pricingRatioPDF weightedPricingRatioPDF
  benchmarkMarket

end Papers.arxiv_2604_14924
