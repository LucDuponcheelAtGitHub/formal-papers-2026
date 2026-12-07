module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs
public import Papers.arxiv_2609_30515.SmallMRegime

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2609_30515.ExponentialKernel
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Small-`m` Composite Profile, Peak Lag Branches, and Appendix B Repairs (`arXiv:2609.30515v1`)

Formalizes the remaining small-`m` (`ε² ≪ m ≪ ε`) results from Appendix B of Gomez and Plotkin:
1. the matched composite asymptotic profile `smallMRComp` (Eq. (35)) and outer exponential
   component `smallMOuterR`, together with its exact derivative and peak condition
   (`arxiv-submission-01.tex:753–799`);
2. existence and uniqueness of the approximate peak root Eq. (36) (`L802`), the two
   distinguished scaling branches (`log` for `ε^{3/2} √|log ε| ≪ m ≪ ε` and `Real.lambertW`
   for `ε² ≪ m ≪ ε^{3/2} √|log ε|`, noting the `ε² √|log ε|` misprint at `L816, 819`),
   negativity, strict `m`-monotonicity (`L458–459`), and `O(√(ε |log ε|))` scaling (`L823`);
3. Appendix B discrepancy proofs, counterexamples, and repairs at `arxiv-submission-01.tex:770`,
   `788`, `816`, and `819` (see `KernelErrata.lean` for the kernel-assumption counterexamples at
   `L150, 282, 299, 305, 775, 780`).

## Main declarations

* `Papers.arxiv_2609_30515.smallMOuterR`, `smallMRComp`, `hasDerivAt_smallMRComp`,
  `smallMRComp_deriv_eq_zero_iff`:
  Composite asymptotic recovered profile, derivative, and stationary-point equation.
* `Papers.arxiv_2609_30515.smallMPeakResidual`, `existsUnique_smallMPeak_root`,
  `smallMPeakLog`, `smallMPeakSepLog`, `smallMPeak_log_eq_iff`, `smallMPeakSepLog_neg`,
  `strictAntiOn_smallMPeakLog_m`, `strictMonoOn_smallMPeakSepLog_m`,
  `smallMPeak_root_lt_of_lt_m`, `smallMPeak_root_u_neg`:
  Peak equation uniqueness, negativity, logarithmic branch, and strict `m`-monotonicity of lag.
* `Papers.arxiv_2609_30515.smallMPeakLambertWArg`, `smallMPeakLambertW`,
  `smallMPeakSepLambertW`, `smallMPeak_lambertW_eq_iff`, `smallMPeakSepLambertW_neg`,
  `tendsto_smallMPeakSepLambertW_div`, `tendsto_smallMPeakSepLambertW_div_sqrt_eps_log`,
  `isBigO_smallMPeakSepLambertW_sqrt_eps_log`, `isBigO_smallMPeakSepLambertW_leading`,
  `isBigO_smallMPeakSepLog_sqrt_eps_log`, `tendsto_smallMPeakSepLog_div_sqrt_eps_log`,
  `isBigO_smallMPeakSepLog_leading`, `lambertW_crossover_threshold_verified`:
  Lambert-W and logarithmic branch peak-separation asymptotics (`O(√(ε |log ε|))`) and crossover.
* `Papers.arxiv_2609_30515.erratum_L770_exact_expansion`, `erratum_L770_counterexample`,
  `erratum_L770_downstream_sound`, `erratum_L788_outer_integral_eq`,
  `erratum_L788_downstream_consistency`, `erratum_L788_expKernel_counterexample`,
  `erratum_L788_asymptotic_divergence`, `erratum_L788_composite_integral_tendsto`:
  Appendix B discrepancy verifications and repairs at `L770` and `L788`.

## Source correspondence

Corresponds to `arxiv-submission-01.tex` (§2.4 and Appendix B, Eqs. (35)–(37), lines 458–459
and 751–824, `arXiv:2609.30515v1`).

## Formalization Notes

Verifies and repairs local display discrepancies in Appendix B (`arXiv:2609.30515v1`):
* `arxiv-submission-01.tex:770`: printed `-m / (R₀ c_asy)` and `+I_asy σ_asy² / (4 R₀)` instead
  of `+m / (R₀ c_asy)` and `+R₀ I_asy σ_asy² / 4`.
* `arxiv-submission-01.tex:788`: omitted factor `I_asy` in the leading-order RHS.
* `arxiv-submission-01.tex:816, 819`: printed upper bound `ε² √|log ε|` for the Lambert-W branch,
  whereas `m / c_asy ≪ σ_asy z` (`L808`) gives `m ≪ ε^{3/2} √|log ε|`.
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Composite Profile `smallMRComp` and Stationary-Point Equation -/

/-- Outer asymptotic recovered profile in the `ε² ≪ m ≪ ε` regime
(`arxiv-submission-01.tex:753`). -/
noncomputable def smallMOuterR (K : ℝ → ℝ) (R₀ m w c_asy I_asy u : ℝ) : ℝ :=
  (1 - m - w) / c_asy * I_asy *
    Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z)

/-- Unfolding formula for `smallMOuterR`. -/
theorem smallMOuterR_def :
    smallMOuterR = fun K R₀ m w c_asy I_asy u ↦
      (1 - m - w) / c_asy * I_asy *
        Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) := by
  rfl

/-- Pointwise evaluation formula for `smallMOuterR`. -/
@[simp]
theorem smallMOuterR_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy u : ℝ) :
    smallMOuterR K R₀ m w c_asy I_asy u =
      (1 - m - w) / c_asy * I_asy *
        Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) := by
  rfl

/-- Matched composite asymptotic recovered distribution `r_comp(u)` in the `ε² ≪ m ≪ ε`
regime (Eq. (35)). -/
noncomputable def smallMRComp (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) : ℝ :=
  (1 - m - w) / c_asy * I_asy *
    (Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) +
      1 / 2 * TauCeti.Real.erfc (u / (σ_asy * Real.sqrt 2)) - 1)

/-- Unfolding formula for `smallMRComp`. -/
theorem smallMRComp_def :
    smallMRComp = fun K R₀ m w c_asy I_asy σ_asy u ↦
      (1 - m - w) / c_asy * I_asy *
        (Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) +
          1 / 2 * TauCeti.Real.erfc (u / (σ_asy * Real.sqrt 2)) - 1) := by
  rfl

/-- Pointwise evaluation formula for `smallMRComp`. -/
@[simp]
theorem smallMRComp_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    smallMRComp K R₀ m w c_asy I_asy σ_asy u =
      (1 - m - w) / c_asy * I_asy *
        (Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) +
          1 / 2 * TauCeti.Real.erfc (u / (σ_asy * Real.sqrt 2)) - 1) := by
  rfl

/-- Decomposition of `smallMRComp` into its outer exponential part and inner `erfc` correction. -/
theorem smallMRComp_eq_outer_add_inner (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy u : ℝ) :
    smallMRComp K R₀ m w c_asy I_asy σ_asy u =
      smallMOuterR K R₀ m w c_asy I_asy u +
        (1 - m - w) / c_asy * I_asy *
          (1 / 2 * TauCeti.Real.erfc (u / (σ_asy * Real.sqrt 2)) - 1) := by
  rw [smallMRComp_apply, smallMOuterR_apply]
  ring

/-- Derivative of `smallMRComp` for any continuous kernel `K` and `σ_asy ≠ 0`. -/
theorem hasDerivAt_smallMRComp {K : ℝ → ℝ} (hK_cont : Continuous K)
    {R₀ m w c_asy I_asy σ_asy : ℝ} (hσ : σ_asy ≠ 0) (u : ℝ) :
    HasDerivAt (fun x ↦ smallMRComp K R₀ m w c_asy I_asy σ_asy x)
      ((1 - m - w) / c_asy * I_asy *
        ((m / c_asy + R₀ * I_asy / c_asy * K (-u)) *
            Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) -
          1 / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)))) u := by
  let Φ : ℝ → ℝ := fun y ↦ ∫ z in (0 : ℝ)..y, K z
  have hΦ : HasDerivAt (fun x ↦ Φ (-x)) (-K (-u)) u := by
    have h1 := (hK_cont.integral_hasStrictDerivAt 0 (-u)).hasDerivAt
    exact (h1.comp u (hasDerivAt_id' u).neg).congr_deriv (by simp)
  have hexp_arg : HasDerivAt
      (fun x ↦ m / c_asy * x - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-x), K z)
      (m / c_asy + R₀ * I_asy / c_asy * K (-u)) u := by
    have hlin : HasDerivAt (fun x ↦ m / c_asy * x) (m / c_asy) u := by
      simpa using (hasDerivAt_id' u).const_mul (m / c_asy)
    have h2 : HasDerivAt (fun x ↦ R₀ * I_asy / c_asy * Φ (-x))
        (R₀ * I_asy / c_asy * (-K (-u))) u := hΦ.const_mul (R₀ * I_asy / c_asy)
    convert hlin.sub h2 using 1; ring
  have hexp : HasDerivAt
      (fun x ↦ Real.exp (m / c_asy * x - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-x), K z))
      ((m / c_asy + R₀ * I_asy / c_asy * K (-u)) *
        Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z)) u :=
    hexp_arg.exp.congr_deriv (by ring)
  have herfc : HasDerivAt (fun x ↦ 1 / 2 * TauCeti.Real.erfc (x / (σ_asy * Real.sqrt 2)))
      (-(1 / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2)))) u := by
    have hdiv :
        HasDerivAt (fun x : ℝ ↦ x / (σ_asy * Real.sqrt 2)) (1 / (σ_asy * Real.sqrt 2)) u := by
      simpa using (hasDerivAt_id' u).div_const (σ_asy * Real.sqrt 2)
    have hd := ((TauCeti.Real.hasDerivAt_erfc (u / (σ_asy * Real.sqrt 2))).comp u hdiv).const_mul
      (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    rw [Real.sqrt_mul zero_le_two Real.pi]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hex : -(u / (σ_asy * Real.sqrt 2)) ^ 2 = -u ^ 2 / (2 * σ_asy ^ 2) := by
      field_simp [hσ, (Real.sqrt_ne_zero'.mpr zero_lt_two)]; rw [hsq2]
    rw [hex]
    field_simp [hσ, (Real.sqrt_ne_zero'.mpr Real.pi_pos), (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have htot := ((hexp.add herfc).sub_const 1).const_mul ((1 - m - w) / c_asy * I_asy)
  refine htot.congr_deriv ?_
  ring

/-- Stationarity equivalence for `smallMRComp` matching `arxiv-submission-01.tex:798`. -/
theorem smallMRComp_deriv_eq_zero_iff {K : ℝ → ℝ} (hK_cont : Continuous K)
    {R₀ m w c_asy I_asy σ_asy u : ℝ} (hc : c_asy ≠ 0) (hσ : 0 < σ_asy)
    (hI : I_asy ≠ 0) (hmw : 1 - m - w ≠ 0) :
    deriv (fun x ↦ smallMRComp K R₀ m w c_asy I_asy σ_asy x) u = 0 ↔
      (m / c_asy + R₀ * I_asy / c_asy * K (-u)) *
          Real.exp (u ^ 2 / (2 * σ_asy ^ 2) + m / c_asy * u -
            R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) -
        1 / (σ_asy * Real.sqrt (2 * Real.pi)) = 0 := by
  rw [(hasDerivAt_smallMRComp hK_cont hσ.ne' u).deriv]
  have hpre : (1 - m - w) / c_asy * I_asy ≠ 0 := mul_ne_zero (div_ne_zero hmw hc) hI
  have hprod_eq : Real.exp (u ^ 2 / (2 * σ_asy ^ 2) + m / c_asy * u -
        R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) =
      Real.exp (u ^ 2 / (2 * σ_asy ^ 2)) *
        Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE_ne : Real.exp (u ^ 2 / (2 * σ_asy ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hid :
      (m / c_asy + R₀ * I_asy / c_asy * K (-u)) *
          (Real.exp (u ^ 2 / (2 * σ_asy ^ 2)) *
            Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z)) -
        1 / (σ_asy * Real.sqrt (2 * Real.pi)) =
      Real.exp (u ^ 2 / (2 * σ_asy ^ 2)) *
        ((m / c_asy + R₀ * I_asy / c_asy * K (-u)) *
            Real.exp (m / c_asy * u - R₀ * I_asy / c_asy * ∫ z in (0 : ℝ)..(-u), K z) -
          1 / (σ_asy * Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ_asy ^ 2))) := by
    rw [show -u ^ 2 / (2 * σ_asy ^ 2) = -(u ^ 2 / (2 * σ_asy ^ 2)) by ring, Real.exp_neg]
    field_simp [hE_ne]
  rw [mul_eq_zero, or_iff_right hpre, hprod_eq, hid, mul_eq_zero, or_iff_right hE_ne]

/-! ### Approximate Peak Equation and Logarithmic / Lambert-W Branches -/

/-- Approximate peak equation residual (Eq. (36)) in rescaled coordinate
`u = -σ_asy √2 z`. -/
noncomputable def smallMPeakResidual (R₀ m c_asy I_asy σ_asy z : ℝ) : ℝ :=
  (m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2) -
    1 / (σ_asy * Real.sqrt (2 * Real.pi))

/-- Unfolding formula for `smallMPeakResidual`. -/
theorem smallMPeakResidual_def :
    smallMPeakResidual = fun R₀ m c_asy I_asy σ_asy z ↦
      (m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2) -
        1 / (σ_asy * Real.sqrt (2 * Real.pi)) := by rfl

/-- Pointwise evaluation formula for `smallMPeakResidual`. -/
@[simp]
theorem smallMPeakResidual_apply (R₀ m c_asy I_asy σ_asy z : ℝ) :
    smallMPeakResidual R₀ m c_asy I_asy σ_asy z =
      (m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2) -
        1 / (σ_asy * Real.sqrt (2 * Real.pi)) := by rfl

/-- Existence and uniqueness of a positive root `z > 0` to Eq. (36) when
`m / c_asy < 1 / (σ_asy * √(2π))`. -/
theorem existsUnique_smallMPeak_root {R₀ m c_asy I_asy σ_asy : ℝ}
    (hR₀ : 0 < R₀) (hm : 0 < m) (hc : 0 < c_asy) (hI : 0 < I_asy) (hσ : 0 < σ_asy)
    (hmc : m / c_asy < 1 / (σ_asy * Real.sqrt (2 * Real.pi))) :
    ∃! z : ℝ, 0 < z ∧ smallMPeakResidual R₀ m c_asy I_asy σ_asy z = 0 := by
  let f : ℝ → ℝ := fun z ↦
    (m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2)
  let target : ℝ := 1 / (σ_asy * Real.sqrt (2 * Real.pi))
  have hf_cont : Continuous f := by fun_prop
  have hf_strictMono : StrictMonoOn f (Set.Ici 0) := by
    intro z₁ hz₁ z₂ _ hz
    have hcoeff : 0 < Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy := by positivity
    have ha_lt : m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₁ <
        m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₂ := by
      nlinarith
    have hlin_nn : 0 ≤ m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₁ := by
      have : 0 ≤ (z₁ : ℝ) := hz₁; positivity
    have hexp_le : Real.exp (z₁ ^ 2) ≤ Real.exp (z₂ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hz₁.out])
    exact mul_lt_mul ha_lt hexp_le (Real.exp_pos _) (by linarith)
  have hf_top : Tendsto f atTop atTop := by
    have hlin_ge : ∀ᶠ z in atTop, m / c_asy ≤
        m / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun z hz ↦ by
        have : 0 ≤ Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z := by positivity
        linarith
    have hexp_top : Tendsto (fun z : ℝ ↦ Real.exp (z ^ 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (n := 2) (by norm_num))
    exact tendsto_atTop_mono' atTop (hlin_ge.mono fun z hz ↦
      mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)
      (hexp_top.const_mul_atTop (div_pos hm hc))
  obtain ⟨b, hb_pos, hb_gt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and
    (hf_top.eventually (eventually_gt_atTop target))).exists
  have hf0 : f 0 = m / c_asy := by simp [f]
  have hf0_lt : f 0 < target := by simpa [hf0, target] using hmc
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hb_pos.le hf_cont.continuousOn
    ⟨hf0_lt.le, hb_gt.le⟩
  have hz_pos : 0 < z := by
    rcases hz_mem.1.eq_or_lt with rfl | hz0
    · exfalso; linarith [hf0_lt, hz_eq]
    · exact hz0
  refine ⟨z, ⟨hz_pos, by rw [smallMPeakResidual_apply]; exact sub_eq_zero.mpr hz_eq⟩, ?_⟩
  rintro z' ⟨hz'0, hz'eq⟩
  have hz'eq' : f z' = target := by
    rw [smallMPeakResidual_apply] at hz'eq
    exact sub_eq_zero.mp hz'eq
  exact hf_strictMono.injOn hz'0.le hz_mem.1 (hz'eq'.trans hz_eq.symm)

/-- Rescaled logarithmic peak position `z` in the regime `ε^{3/2} √|log ε| ≪ m ≪ ε`. -/
noncomputable def smallMPeakLog (m c_asy σ_asy : ℝ) : ℝ :=
  Real.sqrt (Real.log (c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi))))

/-- Unfolding formula for `smallMPeakLog`. -/
theorem smallMPeakLog_def :
    smallMPeakLog = fun m c_asy σ_asy ↦
      Real.sqrt (Real.log (c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi)))) := by rfl

/-- Pointwise evaluation formula for `smallMPeakLog`. -/
@[simp]
theorem smallMPeakLog_apply (m c_asy σ_asy : ℝ) :
    smallMPeakLog m c_asy σ_asy =
      Real.sqrt (Real.log (c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi)))) := by rfl

/-- Peak separation `u_bar` in the logarithmic branch `ε^{3/2} √|log ε| ≪ m ≪ ε`
(Eq. (37), second case). -/
noncomputable def smallMPeakSepLog (m c_asy σ_asy : ℝ) : ℝ :=
  -σ_asy * Real.sqrt (2 * Real.log (c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi))))

/-- Unfolding formula for `smallMPeakSepLog`. -/
theorem smallMPeakSepLog_def :
    smallMPeakSepLog = fun m c_asy σ_asy ↦
      -σ_asy * Real.sqrt (2 * Real.log (c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi)))) := by
  rfl

/-- Pointwise evaluation formula for `smallMPeakSepLog`. -/
@[simp]
theorem smallMPeakSepLog_apply (m c_asy σ_asy : ℝ) :
    smallMPeakSepLog m c_asy σ_asy =
      -σ_asy * Real.sqrt (2 * Real.log (c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi)))) := by
  rfl

/-- Relation `-σ_asy √2 * smallMPeakLog = smallMPeakSepLog`. -/
theorem smallMPeakSepLog_eq (m c_asy σ_asy : ℝ) :
    -σ_asy * Real.sqrt 2 * smallMPeakLog m c_asy σ_asy = smallMPeakSepLog m c_asy σ_asy := by
  rw [smallMPeakLog_apply, smallMPeakSepLog_apply, mul_assoc, ← Real.sqrt_mul zero_le_two]

/-- Characterization of the logarithmic branch of Eq. (36) (`L806`). -/
theorem smallMPeak_log_eq_iff {m c_asy σ_asy z : ℝ} (hm : 0 < m) (hc : 0 < c_asy)
    (hσ : 0 < σ_asy) (hle : m * σ_asy * Real.sqrt (2 * Real.pi) ≤ c_asy) (hz : 0 ≤ z) :
    (m / c_asy) * Real.exp (z ^ 2) = 1 / (σ_asy * Real.sqrt (2 * Real.pi)) ↔
      z = smallMPeakLog m c_asy σ_asy := by
  let q : ℝ := c_asy / (m * σ_asy * Real.sqrt (2 * Real.pi))
  have hden_pos : 0 < m * σ_asy * Real.sqrt (2 * Real.pi) := by positivity
  have hq_ge : 1 ≤ q := (one_le_div hden_pos).mpr hle
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq_ge
  have hmc_pos : 0 < m / c_asy := div_pos hm hc
  have h_eq : (1 / (σ_asy * Real.sqrt (2 * Real.pi))) / (m / c_asy) = q := by
    dsimp [q]
    field_simp [hm.ne', hc.ne', hσ.ne', (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi))]
  rw [smallMPeakLog_apply]
  change (m / c_asy) * Real.exp (z ^ 2) = 1 / (σ_asy * Real.sqrt (2 * Real.pi)) ↔
    z = Real.sqrt (Real.log q)
  constructor
  · intro h
    have hexp : Real.exp (z ^ 2) = q := by
      rw [← h_eq, ← h, mul_div_cancel_left₀ _ hmc_pos.ne']
    have hsq : z ^ 2 = Real.log q := by rw [← hexp, Real.log_exp]
    rw [← hsq, Real.sqrt_sq hz]
  · intro h
    have hsq : z ^ 2 = Real.log q := by rw [h, Real.sq_sqrt hlog_nn]
    rw [hsq, Real.exp_log hq_pos, ← h_eq]
    field_simp [hmc_pos.ne']

/-- Dimensionless Lambert-W argument `c_asy² / (2π R₀² I_asy² σ_asy⁴)`. -/
noncomputable def smallMPeakLambertWArg (R₀ c_asy I_asy σ_asy : ℝ) : ℝ :=
  c_asy ^ 2 / (2 * Real.pi * R₀ ^ 2 * I_asy ^ 2 * σ_asy ^ 4)

/-- Unfolding formula for `smallMPeakLambertWArg`. -/
theorem smallMPeakLambertWArg_def :
    smallMPeakLambertWArg = fun R₀ c_asy I_asy σ_asy ↦
      c_asy ^ 2 / (2 * Real.pi * R₀ ^ 2 * I_asy ^ 2 * σ_asy ^ 4) := by rfl

/-- Pointwise evaluation formula for `smallMPeakLambertWArg`. -/
@[simp]
theorem smallMPeakLambertWArg_apply (R₀ c_asy I_asy σ_asy : ℝ) :
    smallMPeakLambertWArg R₀ c_asy I_asy σ_asy =
      c_asy ^ 2 / (2 * Real.pi * R₀ ^ 2 * I_asy ^ 2 * σ_asy ^ 4) := by rfl

/-- Rescaled Lambert-W peak position `z` in the regime `ε² ≪ m ≪ ε^{3/2} √|log ε|`
(`L814`; correcting the printed `ε² √|log ε|` bound at `L816`). -/
noncomputable def smallMPeakLambertW (R₀ c_asy I_asy σ_asy : ℝ) : ℝ :=
  Real.sqrt (1 / 2 * Real.lambertW (smallMPeakLambertWArg R₀ c_asy I_asy σ_asy))

/-- Unfolding formula for `smallMPeakLambertW`. -/
theorem smallMPeakLambertW_def :
    smallMPeakLambertW = fun R₀ c_asy I_asy σ_asy ↦
      Real.sqrt (1 / 2 * Real.lambertW (smallMPeakLambertWArg R₀ c_asy I_asy σ_asy)) := by rfl

/-- Pointwise evaluation formula for `smallMPeakLambertW`. -/
@[simp]
theorem smallMPeakLambertW_apply (R₀ c_asy I_asy σ_asy : ℝ) :
    smallMPeakLambertW R₀ c_asy I_asy σ_asy =
      Real.sqrt (1 / 2 * Real.lambertW (smallMPeakLambertWArg R₀ c_asy I_asy σ_asy)) := by rfl

/-- Peak separation `u_bar` in the Lambert-W branch `ε² ≪ m ≪ ε^{3/2} √|log ε|`
(Eq. (37), first case; correcting the printed `ε² √|log ε|` bound at `L819`). -/
noncomputable def smallMPeakSepLambertW (R₀ c_asy I_asy σ_asy : ℝ) : ℝ :=
  -σ_asy * Real.sqrt (Real.lambertW (smallMPeakLambertWArg R₀ c_asy I_asy σ_asy))

/-- Unfolding formula for `smallMPeakSepLambertW`. -/
theorem smallMPeakSepLambertW_def :
    smallMPeakSepLambertW = fun R₀ c_asy I_asy σ_asy ↦
      -σ_asy * Real.sqrt (Real.lambertW (smallMPeakLambertWArg R₀ c_asy I_asy σ_asy)) := by rfl

/-- Pointwise evaluation formula for `smallMPeakSepLambertW`. -/
@[simp]
theorem smallMPeakSepLambertW_apply (R₀ c_asy I_asy σ_asy : ℝ) :
    smallMPeakSepLambertW R₀ c_asy I_asy σ_asy =
      -σ_asy * Real.sqrt (Real.lambertW (smallMPeakLambertWArg R₀ c_asy I_asy σ_asy)) := by rfl

/-- Relation `-σ_asy √2 * smallMPeakLambertW = smallMPeakSepLambertW`. -/
theorem smallMPeakSepLambertW_eq (R₀ c_asy I_asy σ_asy : ℝ) :
    -σ_asy * Real.sqrt 2 * smallMPeakLambertW R₀ c_asy I_asy σ_asy =
      smallMPeakSepLambertW R₀ c_asy I_asy σ_asy := by
  rw [smallMPeakLambertW_apply, smallMPeakSepLambertW_apply, mul_assoc, ← Real.sqrt_mul zero_le_two]
  congr 2; ring

/-- Exact Lambert-W solution of the second branch of Eq. (36) (`L808–814`). -/
theorem smallMPeak_lambertW_eq_iff {R₀ c_asy I_asy σ_asy z : ℝ}
    (hR₀ : 0 < R₀) (hc : 0 < c_asy) (hI : 0 < I_asy) (hσ : 0 < σ_asy) (hz : 0 ≤ z) :
    (Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2) =
        1 / (σ_asy * Real.sqrt (2 * Real.pi)) ↔
      z = smallMPeakLambertW R₀ c_asy I_asy σ_asy := by
  let A : ℝ := smallMPeakLambertWArg R₀ c_asy I_asy σ_asy
  have hA_pos : 0 < A := by dsimp [A, smallMPeakLambertWArg]; positivity
  have hA_ge : -Real.exp (-1) ≤ A := by linarith [Real.exp_pos (-1 : ℝ)]
  have hW_pos : 0 < Real.lambertW A := Real.lambertW_pos hA_pos
  have hcoeff_pos : 0 < Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy := by positivity
  have hLHS_nn : 0 ≤ (Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2) := by
    positivity
  have hRHS_pos : 0 < 1 / (σ_asy * Real.sqrt (2 * Real.pi)) := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq_eq :
      ((Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2) =
          1 / (σ_asy * Real.sqrt (2 * Real.pi))) ↔
        (2 * z ^ 2) * Real.exp (2 * z ^ 2) = A := by
    rw [← sq_eq_sq₀ hLHS_nn hRHS_pos.le]
    have hlhs_sq :
        ((Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z) * Real.exp (z ^ 2)) ^ 2 =
          (R₀ ^ 2 * I_asy ^ 2 * σ_asy ^ 2 / c_asy ^ 2) * ((2 * z ^ 2) * Real.exp (2 * z ^ 2)) := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hsq2, ← Real.exp_nat_mul]
      ring_nf
    have hrhs_sq :
        (1 / (σ_asy * Real.sqrt (2 * Real.pi))) ^ 2 =
          (R₀ ^ 2 * I_asy ^ 2 * σ_asy ^ 2 / c_asy ^ 2) * A := by
      dsimp [A, smallMPeakLambertWArg]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      field_simp [hR₀.ne', hc.ne', hI.ne', hσ.ne', Real.pi_pos.ne']
    rw [hlhs_sq, hrhs_sq, mul_right_inj' (by positivity)]
  rw [hsq_eq, ← Real.lambertW_eq_iff hA_ge (by linarith [sq_nonneg z] : (-1 : ℝ) ≤ 2 * z ^ 2)]
  rw [smallMPeakLambertW_apply]
  change Real.lambertW A = 2 * z ^ 2 ↔ z = Real.sqrt (1 / 2 * Real.lambertW A)
  constructor
  · intro h
    have hz2 : z ^ 2 = 1 / 2 * Real.lambertW A := by linarith
    rw [← hz2, Real.sqrt_sq hz]
  · intro h
    rw [h, Real.sq_sqrt (by positivity)]; ring

/-- Large-argument Lambert-W scaling as `σ → 0⁺`: `W(C(σ) / σ⁴) / (4 log(1 / σ)) → 1`
whenever `C(σ) → C₀ > 0`. -/
theorem tendsto_lambertW_div_four_log_inv {C : ℝ → ℝ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : Tendsto C (𝓝[>] 0) (𝓝 C₀)) :
    Tendsto (fun σ : ℝ ↦ Real.lambertW (C σ / σ ^ 4) / (4 * Real.log (1 / σ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hC_pos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < C σ := hC.eventually (lt_mem_nhds hC₀)
  have hinv_top : Tendsto (fun σ : ℝ ↦ (1 / σ)) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hpow_top : Tendsto (fun σ : ℝ ↦ (σ ^ 4)⁻¹) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hinv_top).congr
      (fun σ ↦ by rw [Function.comp_apply, one_div, inv_pow])
  have harg_top : Tendsto (fun σ : ℝ ↦ C σ / σ ^ 4) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop hC₀ hC hpow_top
  have hW_div : Tendsto (fun σ : ℝ ↦
      Real.lambertW (C σ / σ ^ 4) / Real.log (C σ / σ ^ 4)) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp harg_top
  have hlog_inv_top : Tendsto (fun σ : ℝ ↦ Real.log (1 / σ)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hlog_C : Tendsto (fun σ : ℝ ↦ Real.log (C σ)) (𝓝[>] 0) (𝓝 (Real.log C₀)) :=
    (Real.continuousAt_log hC₀.ne').tendsto.comp hC
  have hlog_ratio : Tendsto (fun σ : ℝ ↦ Real.log (C σ / σ ^ 4) / (4 * Real.log (1 / σ)))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun σ : ℝ ↦ Real.log (C σ) / (4 * Real.log (1 / σ)) + 1)
        (𝓝[>] 0) (𝓝 (0 + 1)) :=
      (hlog_C.div_atTop (hlog_inv_top.const_mul_atTop zero_lt_four)).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    have h_lt : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hC_pos, h_lt] with σ (hσ : (0 : ℝ) < σ) hCσ hσ1
    have h1σ : 1 < 1 / σ := (one_lt_div hσ).mpr hσ1
    have hlog_pos : 0 < Real.log (1 / σ) := Real.log_pos h1σ
    have hlog_eq : Real.log (C σ / σ ^ 4) = Real.log (C σ) + 4 * Real.log (1 / σ) := by
      rw [div_eq_mul_inv, Real.log_mul hCσ.ne' (inv_ne_zero (pow_ne_zero 4 hσ.ne')),
        ← inv_pow, ← one_div, Real.log_pow]; ring
    rw [hlog_eq, add_div, div_self (by positivity)]
  have hprod := hW_div.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hC_pos,
    harg_top.eventually (eventually_gt_atTop (1 : ℝ))] with σ _ _ hA1
  have hlog_ne : Real.log (C σ / σ ^ 4) ≠ 0 := (Real.log_pos hA1).ne'
  field_simp [hlog_ne]

/-- Asymptotic equivalence `√(1/2 * W(C(σ) / σ⁴)) / √(2 log(1 / σ)) → 1` as `σ → 0⁺`
(`arxiv-submission-01.tex:814`). -/
theorem tendsto_smallMPeakLambertW_div_sqrt_two_log_inv {C : ℝ → ℝ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : Tendsto C (𝓝[>] 0) (𝓝 C₀)) :
    Tendsto (fun σ : ℝ ↦
      Real.sqrt (1 / 2 * Real.lambertW (C σ / σ ^ 4)) / Real.sqrt (2 * Real.log (1 / σ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h_root := (tendsto_lambertW_div_four_log_inv hC₀ hC).sqrt
  rw [Real.sqrt_one] at h_root
  refine h_root.congr' ?_
  have hC_pos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < C σ := hC.eventually (lt_mem_nhds hC₀)
  have h_lt : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hC_pos, h_lt] with σ (hσ : (0 : ℝ) < σ) hCσ hσ1
  have hlog_pos : 0 < Real.log (1 / σ) := Real.log_pos ((one_lt_div hσ).mpr hσ1)
  have hW_nn : 0 ≤ 1 / 2 * Real.lambertW (C σ / σ ^ 4) :=
    mul_nonneg (by norm_num) (Real.lambertW_nonneg (div_nonneg hCσ.le (by positivity)))
  rw [← Real.sqrt_div hW_nn]
  congr 1; ring

/-- Peak separation asymptotic in the Lambert-W branch (Eq. (37), `L819`):
when `σ(ε) → 0⁺` and `c(ε) / I(ε) → L > 0`, `smallMPeakSepLambertW` is asymptotic to
`-σ(ε) * √(4 log(1 / σ(ε)))`. -/
theorem tendsto_smallMPeakSepLambertW_div {R₀ L : ℝ} (hR₀ : 0 < R₀) (hL : 0 < L)
    {c I σ : ℝ → ℝ} (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto σ (𝓝[>] 0) (𝓝 0))
    (hcI_lim : Tendsto (fun ε ↦ c ε / I ε) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε : ℝ ↦
      smallMPeakSepLambertW R₀ (c ε) (I ε) (σ ε) /
        (-σ ε * Real.sqrt (4 * Real.log (1 / σ ε)))) (𝓝[>] 0) (𝓝 1) := by
  have hσ_gt : Tendsto σ (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσ_lim, hσ_pos⟩
  let C : ℝ → ℝ := fun ε ↦ (c ε / I ε) ^ 2 / (2 * Real.pi * R₀ ^ 2)
  have hC₀ : 0 < L ^ 2 / (2 * Real.pi * R₀ ^ 2) := by positivity
  have hC : Tendsto C (𝓝[>] 0) (𝓝 (L ^ 2 / (2 * Real.pi * R₀ ^ 2))) :=
    (hcI_lim.pow 2).div_const (2 * Real.pi * R₀ ^ 2)
  have harg_top : Tendsto (fun ε ↦ C ε / σ ε ^ 4) (𝓝[>] 0) atTop := by
    have hpow : Tendsto (fun ε ↦ (σ ε ^ 4)⁻¹) (𝓝[>] 0) atTop :=
      ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
        (tendsto_inv_nhdsGT_zero.comp hσ_gt)).congr
          (fun ε ↦ by rw [Function.comp_apply, Function.comp_apply, inv_pow])
    simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop hC₀ hC hpow
  have hW_div : Tendsto (fun ε ↦ Real.lambertW (C ε / σ ε ^ 4) / Real.log (C ε / σ ε ^ 4))
      (𝓝[>] 0) (𝓝 1) := Real.tendsto_lambertW_div_log_atTop.comp harg_top
  have hinv_top : Tendsto (fun ε ↦ 1 / σ ε) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hσ_gt).congr (fun ε ↦ (one_div _).symm)
  have hlog_inv_top : Tendsto (fun ε ↦ Real.log (1 / σ ε)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hlog_C : Tendsto (fun ε ↦ Real.log (C ε)) (𝓝[>] 0)
      (𝓝 (Real.log (L ^ 2 / (2 * Real.pi * R₀ ^ 2)))) :=
    (Real.continuousAt_log hC₀.ne').tendsto.comp hC
  have hlog_ratio : Tendsto (fun ε ↦ Real.log (C ε / σ ε ^ 4) / (4 * Real.log (1 / σ ε)))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ε ↦ Real.log (C ε) / (4 * Real.log (1 / σ ε)) + 1)
        (𝓝[>] 0) (𝓝 (0 + 1)) :=
      (hlog_C.div_atTop (hlog_inv_top.const_mul_atTop zero_lt_four)).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [hσ_pos, hσ_lim.eventually (gt_mem_nhds zero_lt_one),
      hC.eventually (lt_mem_nhds hC₀)] with ε hσε hσ1 hCε
    have hlog_pos : 0 < Real.log (1 / σ ε) := Real.log_pos ((one_lt_div hσε).mpr hσ1)
    have hlog_eq : Real.log (C ε / σ ε ^ 4) = Real.log (C ε) + 4 * Real.log (1 / σ ε) := by
      rw [div_eq_mul_inv, Real.log_mul hCε.ne' (inv_ne_zero (pow_ne_zero 4 hσε.ne')),
        ← inv_pow, ← one_div, Real.log_pow]; ring
    rw [hlog_eq, add_div, div_self (by positivity)]
  have hW_four : Tendsto (fun ε ↦
      Real.lambertW (C ε / σ ε ^ 4) / (4 * Real.log (1 / σ ε))) (𝓝[>] 0) (𝓝 1) := by
    have hprod := hW_div.mul hlog_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [harg_top.eventually (eventually_gt_atTop (1 : ℝ))] with ε hA1
    have hlog_ne : Real.log (C ε / σ ε ^ 4) ≠ 0 := (Real.log_pos hA1).ne'
    field_simp [hlog_ne]
  have hroot := hW_four.sqrt
  rw [Real.sqrt_one] at hroot
  refine hroot.congr' ?_
  filter_upwards [hσ_pos, hσ_lim.eventually (gt_mem_nhds zero_lt_one),
    hC.eventually (lt_mem_nhds hC₀)] with ε hσε hσ1 hCε
  have hlog_pos : 0 < Real.log (1 / σ ε) := Real.log_pos ((one_lt_div hσε).mpr hσ1)
  have hA_eq : smallMPeakLambertWArg R₀ (c ε) (I ε) (σ ε) = C ε / σ ε ^ 4 := by
    dsimp [C, smallMPeakLambertWArg]
    rw [div_pow, div_div, div_div]
    ring
  rw [smallMPeakSepLambertW_apply, hA_eq,
    Real.sqrt_div (Real.lambertW_nonneg (div_nonneg hCε.le (by positivity)))]
  have hlog_ne : Real.sqrt (4 * Real.log (1 / σ ε)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hσε.ne', hlog_ne]

/-- Positivity of the rescaled logarithmic peak coordinate `smallMPeakLog` when
`m * σ_asy * √(2π) < c_asy`. -/
theorem smallMPeakLog_pos {m c_asy σ_asy : ℝ} (hm : 0 < m)
    (hσ : 0 < σ_asy) (hlt : m * σ_asy * Real.sqrt (2 * Real.pi) < c_asy) :
    0 < smallMPeakLog m c_asy σ_asy := by
  rw [smallMPeakLog_apply]
  exact Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div (by positivity)).mpr hlt))

/-- Negativity of peak separation `smallMPeakSepLog` in the logarithmic branch (`L823`). -/
theorem smallMPeakSepLog_neg {m c_asy σ_asy : ℝ} (hm : 0 < m)
    (hσ : 0 < σ_asy) (hlt : m * σ_asy * Real.sqrt (2 * Real.pi) < c_asy) :
    smallMPeakSepLog m c_asy σ_asy < 0 := by
  rw [← smallMPeakSepLog_eq]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ) (Real.sqrt_pos.mpr zero_lt_two))
    (smallMPeakLog_pos hm hσ hlt)

/-- Positivity of the rescaled Lambert-W peak coordinate `smallMPeakLambertW`. -/
theorem smallMPeakLambertW_pos {R₀ c_asy I_asy σ_asy : ℝ}
    (hR₀ : 0 < R₀) (hc : 0 < c_asy) (hI : 0 < I_asy) (hσ : 0 < σ_asy) :
    0 < smallMPeakLambertW R₀ c_asy I_asy σ_asy := by
  rw [smallMPeakLambertW_apply]
  have hA : 0 < smallMPeakLambertWArg R₀ c_asy I_asy σ_asy := by
    rw [smallMPeakLambertWArg_apply]; positivity
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.lambertW_pos hA))

/-- Negativity of peak separation `smallMPeakSepLambertW` in the Lambert-W branch (`L823`). -/
theorem smallMPeakSepLambertW_neg {R₀ c_asy I_asy σ_asy : ℝ}
    (hR₀ : 0 < R₀) (hc : 0 < c_asy) (hI : 0 < I_asy) (hσ : 0 < σ_asy) :
    smallMPeakSepLambertW R₀ c_asy I_asy σ_asy < 0 := by
  rw [← smallMPeakSepLambertW_eq]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ) (Real.sqrt_pos.mpr zero_lt_two))
    (smallMPeakLambertW_pos hR₀ hc hI hσ)

/-- Negativity of the physical peak position `-σ_asy * √2 * z` on any nonnegative root of
`smallMPeakResidual` when `m / c_asy < 1 / (σ_asy * √(2π))` (`L823`). -/
theorem smallMPeak_root_u_neg {R₀ m c_asy I_asy σ_asy z : ℝ} (hσ : 0 < σ_asy)
    (hmc : m / c_asy < 1 / (σ_asy * Real.sqrt (2 * Real.pi))) (hz : 0 ≤ z)
    (hres : smallMPeakResidual R₀ m c_asy I_asy σ_asy z = 0) :
    -σ_asy * Real.sqrt 2 * z < 0 := by
  have hz_pos : 0 < z := by
    rcases hz.eq_or_lt with rfl | hlt
    · rw [smallMPeakResidual_apply, mul_zero, add_zero, zero_pow two_ne_zero,
        Real.exp_zero, mul_one] at hres
      linarith
    · exact hlt
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ) (Real.sqrt_pos.mpr zero_lt_two)) hz_pos

/-- As `m` increases on `(0, c_asy / (σ_asy * √(2π)))`, the logarithmic peak coordinate
`smallMPeakLog` strictly decreases (`L458–459`). -/
theorem strictAntiOn_smallMPeakLog_m {c_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) :
    StrictAntiOn (fun m ↦ smallMPeakLog m c_asy σ_asy)
      (Set.Ioo 0 (c_asy / (σ_asy * Real.sqrt (2 * Real.pi)))) := by
  intro m₁ hm₁ m₂ hm₂ hm
  dsimp only
  rw [smallMPeakLog_apply, smallMPeakLog_apply]
  have hden1 : 0 < m₁ * σ_asy * Real.sqrt (2 * Real.pi) :=
    mul_pos (mul_pos hm₁.1 hσ) (Real.sqrt_pos.mpr (by positivity))
  have hden2 : 0 < m₂ * σ_asy * Real.sqrt (2 * Real.pi) :=
    mul_pos (mul_pos hm₂.1 hσ) (Real.sqrt_pos.mpr (by positivity))
  have hq2 : 1 < c_asy / (m₂ * σ_asy * Real.sqrt (2 * Real.pi)) := by
    rw [one_lt_div hden2, mul_assoc]
    exact (lt_div_iff₀ (by positivity : 0 < σ_asy * Real.sqrt (2 * Real.pi))).mp hm₂.2
  have hq_lt : c_asy / (m₂ * σ_asy * Real.sqrt (2 * Real.pi)) <
      c_asy / (m₁ * σ_asy * Real.sqrt (2 * Real.pi)) :=
    div_lt_div_of_pos_left hc hden1
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm hσ) (Real.sqrt_pos.mpr (by positivity)))
  exact Real.sqrt_lt_sqrt (Real.log_pos hq2).le (Real.log_lt_log (by linarith) hq_lt)

/-- As `m` increases on `(0, c_asy / (σ_asy * √(2π)))`, `smallMPeakSepLog` strictly increases
(so the positive lag `-smallMPeakSepLog` strictly decreases, `L458–459`). -/
theorem strictMonoOn_smallMPeakSepLog_m {c_asy σ_asy : ℝ} (hc : 0 < c_asy) (hσ : 0 < σ_asy) :
    StrictMonoOn (fun m ↦ smallMPeakSepLog m c_asy σ_asy)
      (Set.Ioo 0 (c_asy / (σ_asy * Real.sqrt (2 * Real.pi)))) := by
  intro m₁ hm₁ m₂ hm₂ hm
  dsimp only
  rw [← smallMPeakSepLog_eq, ← smallMPeakSepLog_eq]
  exact mul_lt_mul_of_neg_left (strictAntiOn_smallMPeakLog_m hc hσ hm₁ hm₂ hm)
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ) (Real.sqrt_pos.mpr zero_lt_two))

/-- Monotonicity of the exact approximate peak root `z(m)` (Eq. (36)): larger `m`
yields strictly smaller `z` and strictly smaller lag `σ_asy √2 z` (`L458–459`). -/
theorem smallMPeak_root_lt_of_lt_m {R₀ m₁ m₂ c_asy I_asy σ_asy z₁ z₂ : ℝ}
    (hR₀ : 0 < R₀) (hc : 0 < c_asy) (hI : 0 < I_asy) (hσ : 0 < σ_asy)
    (hm : m₁ < m₂) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hres₁ : smallMPeakResidual R₀ m₁ c_asy I_asy σ_asy z₁ = 0)
    (hres₂ : smallMPeakResidual R₀ m₂ c_asy I_asy σ_asy z₂ = 0) :
    z₂ < z₁ ∧ σ_asy * Real.sqrt 2 * z₂ < σ_asy * Real.sqrt 2 * z₁ := by
  have hz_lt : z₂ < z₁ := by
    by_contra hle
    rw [not_lt] at hle
    rw [smallMPeakResidual_apply] at hres₁ hres₂
    have h1 : (m₁ / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₁) *
        Real.exp (z₁ ^ 2) = 1 / (σ_asy * Real.sqrt (2 * Real.pi)) := sub_eq_zero.mp hres₁
    have h2 : (m₂ / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₂) *
        Real.exp (z₂ ^ 2) = 1 / (σ_asy * Real.sqrt (2 * Real.pi)) := sub_eq_zero.mp hres₂
    have hpos2 : 0 < m₂ / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₂ := by
      have htar : (0 : ℝ) < 1 / (σ_asy * Real.sqrt (2 * Real.pi)) := by positivity
      nlinarith [Real.exp_pos (z₂ ^ 2)]
    have hlin : m₁ / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₁ <
        m₂ / c_asy + Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy * z₂ := by
      have hcoef : 0 ≤ Real.sqrt 2 * R₀ * I_asy * σ_asy / c_asy := by positivity
      linarith [div_lt_div_of_pos_right hm hc, mul_le_mul_of_nonneg_left hle hcoef]
    have hexp : Real.exp (z₁ ^ 2) ≤ Real.exp (z₂ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod := mul_lt_mul hlin hexp (Real.exp_pos _) hpos2.le
    linarith
  exact ⟨hz_lt, mul_lt_mul_of_pos_left hz_lt (mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two))⟩

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ |Real.log ε|) (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε (hε : (0 : ℝ) < ε) hε1
  rw [Function.comp_apply, abs_of_neg (Real.log_neg hε hε1)]

/-- Leading-order `√(ε |log ε|)` limit for the Lambert-W peak separation branch (`L819, L823`)
when `σ(ε)² / ε → S₀ > 0` and `c(ε) / I(ε) → L > 0`. -/
theorem tendsto_smallMPeakSepLambertW_div_sqrt_eps_log {R₀ L S₀ : ℝ}
    (hR₀ : 0 < R₀) (hL : 0 < L) (hS₀ : 0 < S₀) {c I σ : ℝ → ℝ}
    (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto (fun ε ↦ σ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 S₀))
    (hcI_lim : Tendsto (fun ε ↦ c ε / I ε) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε : ℝ ↦
      smallMPeakSepLambertW R₀ (c ε) (I ε) (σ ε) / Real.sqrt (ε * |Real.log ε|))
      (𝓝[>] 0) (𝓝 (-Real.sqrt (2 * S₀))) := by
  have hσ_sq_lim : Tendsto (fun ε ↦ σ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    have hprod := hσ_lim.mul hid
    rw [mul_zero] at hprod
    refine hprod.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : (0 : ℝ) < ε) ↦ ?_)
    exact div_mul_cancel₀ _ hε.ne'
  have hσ_lim0 : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
    have hrt := hσ_sq_lim.sqrt
    rw [Real.sqrt_zero] at hrt
    refine hrt.congr' (hσ_pos.mono fun ε hσε ↦ Real.sqrt_sq hσε.le)
  have hW_ratio := tendsto_smallMPeakSepLambertW_div hR₀ hL hσ_pos hσ_lim0 hcI_lim
  have hσ_div : Tendsto (fun ε ↦ -σ ε / Real.sqrt ε) (𝓝[>] 0) (𝓝 (-Real.sqrt S₀)) := by
    have hrt := hσ_lim.sqrt.neg
    refine hrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hσ_pos] with ε (hε : (0 : ℝ) < ε) hσε
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσε.le, neg_div]
  have hlog_ratio :
      Tendsto (fun ε ↦ Real.sqrt (4 * Real.log (1 / σ ε)) / Real.sqrt |Real.log ε|)
        (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    have hlogS₀ : Tendsto (fun ε ↦ Real.log (σ ε ^ 2 / ε)) (𝓝[>] 0) (𝓝 (Real.log S₀)) :=
      (Real.continuousAt_log hS₀.ne').tendsto.comp hσ_lim
    have hlin : Tendsto (fun ε ↦ (4 * Real.log (1 / σ ε)) / |Real.log ε|) (𝓝[>] 0) (𝓝 2) := by
      have h0 : Tendsto (fun ε ↦ 2 - 2 * Real.log (σ ε ^ 2 / ε) / |Real.log ε|)
          (𝓝[>] 0) (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub
          ((hlogS₀.const_mul 2).div_atTop tendsto_abs_log_nhdsGT_zero)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
        hσ_pos, tendsto_abs_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))]
        with ε (hε : (0 : ℝ) < ε) hε1 hσε hlog_pos
      have h_id : 4 * Real.log (1 / σ ε) = 2 * |Real.log ε| - 2 * Real.log (σ ε ^ 2 / ε) := by
        rw [one_div, Real.log_inv, Real.log_div (sq_pos_of_pos hσε).ne' hε.ne', Real.log_pow,
          abs_of_neg (Real.log_neg hε hε1)]
        push_cast; ring
      rw [h_id, sub_div, mul_div_cancel_right₀ _ hlog_pos.ne', mul_div_assoc]
    have hrt := hlin.sqrt
    refine hrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      hσ_pos, hσ_lim0.eventually (gt_mem_nhds zero_lt_one)] with ε (hε : (0 : ℝ) < ε) hε1 hσε hσ1
    have hlog1 : 0 ≤ 4 * Real.log (1 / σ ε) := by
      have := Real.log_pos ((one_lt_div hσε).mpr hσ1); linarith
    exact Real.sqrt_div hlog1 |Real.log ε|
  have hprod := (hW_ratio.mul hσ_div).mul hlog_ratio
  have hlim_eq : 1 * -Real.sqrt S₀ * Real.sqrt 2 = -Real.sqrt (2 * S₀) := by
    rw [one_mul, neg_mul, ← Real.sqrt_mul hS₀.le, mul_comm S₀ 2]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    hσ_pos, hσ_lim0.eventually (gt_mem_nhds zero_lt_one)] with ε (hε : (0 : ℝ) < ε) hε1 hσε hσ1
  have hlog_abs : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε hε1).ne
  have hlog_inv : 0 < Real.log (1 / σ ε) := Real.log_pos ((one_lt_div hσε).mpr hσ1)
  have hrt_log : Real.sqrt (4 * Real.log (1 / σ ε)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hrt_eps : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  have hrt_abs : Real.sqrt |Real.log ε| ≠ 0 := Real.sqrt_ne_zero'.mpr hlog_abs
  rw [Real.sqrt_mul hε.le]
  field_simp [hσε.ne', hrt_log, hrt_eps, hrt_abs]

/-- `O(√(ε |log ε|))` upper bound for the Lambert-W peak separation branch (`L823`). -/
theorem isBigO_smallMPeakSepLambertW_sqrt_eps_log {R₀ L S₀ : ℝ}
    (hR₀ : 0 < R₀) (hL : 0 < L) (hS₀ : 0 < S₀) {c I σ : ℝ → ℝ}
    (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto (fun ε ↦ σ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 S₀))
    (hcI_lim : Tendsto (fun ε ↦ c ε / I ε) (𝓝[>] 0) (𝓝 L)) :
    (fun ε : ℝ ↦ smallMPeakSepLambertW R₀ (c ε) (I ε) (σ ε)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt (ε * |Real.log ε|)) := by
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ (-Real.sqrt (2 * S₀))
    (tendsto_smallMPeakSepLambertW_div_sqrt_eps_log hR₀ hL hS₀ hσ_pos hσ_lim hcI_lim)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε (hε : (0 : ℝ) < ε) hε1 hzero
  have hne : Real.sqrt (ε * |Real.log ε|) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hε (abs_pos.mpr (Real.log_neg hε hε1).ne))
  exact (hne hzero).elim

/-- Concrete Eq. (27a) `O(√(ε |log ε|))` peak separation scaling in the Lambert-W branch using
`smallMC`, `smallMI`, and `√(smallMSigmaSq)` (`L823`). -/
theorem isBigO_smallMPeakSepLambertW_leading {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {R₀ w ζ_star : ℝ}
    (hR₀ : 1 < R₀) (hw : w < 1) (hζ : 0 < ζ_star) :
    (fun ε : ℝ ↦ smallMPeakSepLambertW R₀ (smallMC ε R₀) (smallMI ε R₀ ζ_star)
        (Real.sqrt (smallMSigmaSq K' K ε R₀ w ζ_star))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt (ε * |Real.log ε|)) := by
  have hR₀_pos : 0 < R₀ := by linarith
  have h1w : 0 < 1 - w := sub_pos.mpr hw
  have hH_pos : 0 < smallMFuncH K' K ζ_star := smallMFuncH_pos hK hK' hζ
  have hsq : Real.sqrt (R₀ - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hR₀)
  let S₀ : ℝ := 2 * Real.sqrt (R₀ - 1) / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star)
  have hS₀ : 0 < S₀ := by dsimp [S₀]; positivity
  refine isBigO_smallMPeakSepLambertW_sqrt_eps_log hR₀_pos (div_pos hR₀_pos hζ) hS₀ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    exact Real.sqrt_pos.mpr (smallMSigmaSq_pos hK hK' hε hR₀ hw hζ)
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only
    rw [Real.sq_sqrt (smallMSigmaSq_pos hK hK' hε hR₀ hw hζ).le, smallMSigmaSq_apply]
    dsimp [S₀]; field_simp [hε.ne', h1w.ne', hζ.ne', hH_pos.ne']
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only
    rw [smallMC_apply, smallMI_apply]; field_simp [hε.ne', hR₀_pos.ne', hsq]

/-- `O(√(ε |log ε|))` upper bound for the logarithmic peak separation branch (`L823`) under
`σ(ε)² / ε → S₀ > 0`, `c(ε) / ε → C₀ > 0`, and polynomial lower bound `M₀ ε^k ≤ m(ε)`. -/
theorem isBigO_smallMPeakSepLog_sqrt_eps_log {S₀ C₀ M₀ : ℝ} (k : ℝ)
    (hS₀ : 0 < S₀) (hC₀ : 0 < C₀) (hM₀ : 0 < M₀) {m c σ : ℝ → ℝ}
    (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto (fun ε ↦ σ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 S₀))
    (hc_lim : Tendsto (fun ε ↦ c ε / ε) (𝓝[>] 0) (𝓝 C₀))
    (hm_lb : ∀ᶠ ε in 𝓝[>] 0, M₀ * ε ^ k ≤ m ε)
    (hle : ∀ᶠ ε in 𝓝[>] 0, m ε * σ ε * Real.sqrt (2 * Real.pi) ≤ c ε) :
    (fun ε : ℝ ↦ smallMPeakSepLog (m ε) (c ε) (σ ε)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt (ε * |Real.log ε|)) := by
  let A₂ : ℝ := (2 * C₀) ^ 2 / (M₀ ^ 2 * (S₀ / 2) * (2 * Real.pi))
  have hA₂ : 0 < A₂ := by dsimp [A₂]; positivity
  let K_bd : ℝ := |Real.log A₂| + |2 * k - 1| + 1
  have hK_bd : 0 < K_bd := by dsimp [K_bd]; positivity
  refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (2 * S₀ * K_bd), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), hσ_pos,
    hσ_lim.eventually (Ioo_mem_nhds (by linarith : S₀ / 2 < S₀) (by linarith : S₀ < 2 * S₀)),
    hc_lim.eventually (gt_mem_nhds (by linarith : C₀ < 2 * C₀)), hm_lb, hle,
    tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop (1 : ℝ))]
    with ε (hε : (0 : ℝ) < ε) hε1 hσε hσ_bd hc_bd hmε hleε hlog_ge1
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
  have hεk_pos : 0 < ε ^ k := Real.rpow_pos_of_pos hε k
  have hm_pos : 0 < m ε := lt_of_lt_of_le (mul_pos hM₀ hεk_pos) hmε
  have hden_pos : 0 < m ε * σ ε * Real.sqrt (2 * Real.pi) := by positivity
  let q : ℝ := c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi))
  have hq_ge1 : 1 ≤ q := (one_le_div hden_pos).mpr hleε
  have hc_le : c ε ≤ 2 * C₀ * ε := (div_lt_iff₀ hε).mp hc_bd |>.le
  have hσ_sq_lo : S₀ / 2 * ε ≤ σ ε ^ 2 := ((lt_div_iff₀ hε).mp hσ_bd.1).le
  have hσ_sq_hi : σ ε ^ 2 ≤ 2 * S₀ * ε := ((div_lt_iff₀ hε).mp hσ_bd.2).le
  have hm_sq_lo : M₀ ^ 2 * (ε ^ k) ^ 2 ≤ m ε ^ 2 := by
    nlinarith [mul_pos hM₀ hεk_pos]
  have hq_sq_le : q ^ 2 ≤ A₂ * ε / (ε ^ k) ^ 2 := by
    have h1 : c ε ^ 2 ≤ (2 * C₀) ^ 2 * ε ^ 2 := by nlinarith [le_trans hden_pos.le hleε]
    have hden_sq_lo : M₀ ^ 2 * (ε ^ k) ^ 2 * (S₀ / 2 * ε) * (2 * Real.pi) ≤
        (m ε * σ ε * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      have h1' : M₀ ^ 2 * (ε ^ k) ^ 2 * (S₀ / 2 * ε) ≤ m ε ^ 2 * σ ε ^ 2 :=
        mul_le_mul hm_sq_lo hσ_sq_lo (by positivity) (by positivity)
      nlinarith [Real.pi_pos]
    have hdiv_le : q ^ 2 ≤ ((2 * C₀) ^ 2 * ε ^ 2) /
        (M₀ ^ 2 * (ε ^ k) ^ 2 * (S₀ / 2 * ε) * (2 * Real.pi)) := by
      rw [show q ^ 2 = c ε ^ 2 / (m ε * σ ε * Real.sqrt (2 * Real.pi)) ^ 2 by
        dsimp [q]; rw [div_pow]]
      exact div_le_div₀ (by positivity) h1 (by positivity) hden_sq_lo
    refine hdiv_le.trans_eq ?_
    dsimp [A₂]
    field_simp [hε.ne', hεk_pos.ne', hM₀.ne', hS₀.ne', Real.pi_pos.ne']
  have hlog_q_le : 2 * Real.log q ≤ K_bd * |Real.log ε| := by
    have h2 : 2 * Real.log q = Real.log (q ^ 2) := by rw [Real.log_pow]; push_cast; ring
    have hlog_le : Real.log (q ^ 2) ≤ Real.log (A₂ * ε / (ε ^ k) ^ 2) :=
      Real.log_le_log (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hq_ge1)) hq_sq_le
    have hlog_exp : Real.log (A₂ * ε / (ε ^ k) ^ 2) =
        Real.log A₂ + (2 * k - 1) * |Real.log ε| := by
      rw [Real.log_div (mul_pos hA₂ hε).ne' (pow_ne_zero 2 hεk_pos.ne'),
        Real.log_mul hA₂.ne' hε.ne', Real.log_pow, Real.log_rpow hε,
        abs_of_neg hlog_neg]
      push_cast; ring
    have h1' : Real.log A₂ ≤ |Real.log A₂| * |Real.log ε| :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog_ge1)
    have h2' : (2 * k - 1) * |Real.log ε| ≤ |2 * k - 1| * |Real.log ε| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    have h3' : 0 ≤ 1 * |Real.log ε| := by positivity
    dsimp [K_bd]; linarith
  have hσ_le : σ ε ≤ Real.sqrt (2 * S₀ * ε) := by
    rw [← Real.sqrt_sq hσε.le]
    exact Real.sqrt_le_sqrt hσ_sq_hi
  rw [smallMPeakSepLog_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_neg, abs_of_pos hσε,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc σ ε * Real.sqrt (2 * Real.log q)
      ≤ Real.sqrt (2 * S₀ * ε) * Real.sqrt (K_bd * |Real.log ε|) :=
        mul_le_mul hσ_le (Real.sqrt_le_sqrt hlog_q_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * S₀ * K_bd) * Real.sqrt (ε * |Real.log ε|) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring

/-- Exact `√(ε |log ε|)` limit for the logarithmic peak separation branch when
`log(m(ε)) / log ε → p` with `1 / 2 < p` (`L820, L823`). -/
theorem tendsto_smallMPeakSepLog_div_sqrt_eps_log {S₀ C₀ p : ℝ}
    (hS₀ : 0 < S₀) (hC₀ : 0 < C₀) (hp : 1 / 2 < p) {m c σ : ℝ → ℝ}
    (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto (fun ε ↦ σ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 S₀))
    (hc_lim : Tendsto (fun ε ↦ c ε / ε) (𝓝[>] 0) (𝓝 C₀))
    (hm_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < m ε)
    (hm_exp : Tendsto (fun ε ↦ Real.log (m ε) / Real.log ε) (𝓝[>] 0) (𝓝 p)) :
    Tendsto (fun ε : ℝ ↦
      smallMPeakSepLog (m ε) (c ε) (σ ε) / Real.sqrt (ε * |Real.log ε|))
      (𝓝[>] 0) (𝓝 (-Real.sqrt (2 * S₀ * (p - 1 / 2)))) := by
  have hσ_div : Tendsto (fun ε ↦ -σ ε / Real.sqrt ε) (𝓝[>] 0) (𝓝 (-Real.sqrt S₀)) := by
    have hrt := hσ_lim.sqrt.neg
    refine hrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hσ_pos] with ε (hε : (0 : ℝ) < ε) hσε
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσε.le, neg_div]
  let B : ℝ → ℝ := fun ε ↦ (c ε / ε) ^ 2 / ((σ ε ^ 2 / ε) * (2 * Real.pi))
  have hB₀ : 0 < C₀ ^ 2 / (S₀ * (2 * Real.pi)) := by positivity
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (C₀ ^ 2 / (S₀ * (2 * Real.pi)))) :=
    (hc_lim.pow 2).div (hσ_lim.mul_const (2 * Real.pi)) (mul_ne_zero hS₀.ne' (by positivity))
  have hlogB : Tendsto (fun ε ↦ Real.log (B ε)) (𝓝[>] 0)
      (𝓝 (Real.log (C₀ ^ 2 / (S₀ * (2 * Real.pi))))) :=
    (Real.continuousAt_log hB₀.ne').tendsto.comp hB
  have hlog_ratio :
      Tendsto (fun ε ↦
        (2 * Real.log (c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi)))) / |Real.log ε|)
        (𝓝[>] 0) (𝓝 (2 * (p - 1 / 2))) := by
    have h0 : Tendsto (fun ε ↦
        Real.log (B ε) / |Real.log ε| + (2 * (Real.log (m ε) / Real.log ε) - 1))
        (𝓝[>] 0) (𝓝 (0 + (2 * p - 1))) :=
      (hlogB.div_atTop tendsto_abs_log_nhdsGT_zero).add
        ((hm_exp.const_mul 2).sub_const 1)
    rw [zero_add, show 2 * p - 1 = 2 * (p - 1 / 2) by ring] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      hσ_pos, hm_pos, hc_lim.eventually (lt_mem_nhds hC₀)]
      with ε (hε : (0 : ℝ) < ε) hε1 hσε hmε hcε
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
    have hB_pos : 0 < B ε := by dsimp [B]; positivity
    have hc_pos : 0 < c ε := (div_pos_iff_of_pos_right hε).mp hcε
    have hq2 : (c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi))) ^ 2 =
        B ε * ε / m ε ^ 2 := by
      dsimp [B]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      field_simp [hε.ne', hσε.ne', hmε.ne', hS₀.ne', Real.pi_pos.ne']
    have h2log : 2 * Real.log (c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi))) =
        Real.log (B ε) + Real.log ε - 2 * Real.log (m ε) := by
      rw [show 2 * Real.log (c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi))) =
          Real.log ((c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi))) ^ 2) by
          rw [Real.log_pow]; push_cast; ring,
        hq2, Real.log_div (mul_pos hB_pos hε).ne' (pow_ne_zero 2 hmε.ne'),
        Real.log_mul hB_pos.ne' hε.ne', Real.log_pow]
      push_cast; ring
    rw [h2log, abs_of_neg hlog_neg]
    field_simp [hlog_neg.ne]
    ring
  have hrt_log : Tendsto (fun ε ↦
      Real.sqrt (2 * Real.log (c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi)))) /
        Real.sqrt |Real.log ε|) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * (p - 1 / 2)))) := by
    have hrt := hlog_ratio.sqrt
    refine hrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      hlog_ratio.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < 2 * (p - 1 / 2)))]
      with ε (hε : (0 : ℝ) < ε) hε1 hpos
    have habs_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε hε1).ne
    have hnum_nn : 0 ≤ 2 * Real.log (c ε / (m ε * σ ε * Real.sqrt (2 * Real.pi))) :=
      (div_pos_iff.mp hpos).elim (fun ⟨h1, _⟩ ↦ h1.le)
        (fun ⟨_, h2⟩ ↦ (not_lt_of_gt habs_pos h2).elim)
    exact Real.sqrt_div hnum_nn |Real.log ε|
  have hprod := hσ_div.mul hrt_log
  have hlim_eq : -Real.sqrt S₀ * Real.sqrt (2 * (p - 1 / 2)) =
      -Real.sqrt (2 * S₀ * (p - 1 / 2)) := by
    rw [neg_mul, ← Real.sqrt_mul hS₀.le]
    congr 2; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε (hε : (0 : ℝ) < ε) hε1
  have hrt_abs : Real.sqrt |Real.log ε| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Real.log_neg hε hε1).ne)
  have hrt_eps : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  rw [smallMPeakSepLog_apply, Real.sqrt_mul hε.le]
  field_simp [hrt_abs, hrt_eps]

/-- Concrete Eq. (27a) `O(√(ε |log ε|))` peak separation scaling in the logarithmic branch using
`smallMC`, `√(smallMSigmaSq)`, and `m ε = c_m * ε ^ p` for `1 / 2 < p` (`L820, L823`). -/
theorem isBigO_smallMPeakSepLog_leading {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {R₀ w ζ_star c_m p : ℝ}
    (hR₀ : 1 < R₀) (hw : w < 1) (hζ : 0 < ζ_star) (hcm : 0 < c_m) (hp : 1 / 2 < p) :
    (fun ε : ℝ ↦ smallMPeakSepLog (c_m * ε ^ p) (smallMC ε R₀)
        (Real.sqrt (smallMSigmaSq K' K ε R₀ w ζ_star))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt (ε * |Real.log ε|)) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw
  have hR₀1 : 0 < R₀ - 1 := sub_pos.mpr hR₀
  have hH_pos : 0 < smallMFuncH K' K ζ_star := smallMFuncH_pos hK hK' hζ
  let S₀ : ℝ := 2 * Real.sqrt (R₀ - 1) / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star)
  let C₀ : ℝ := 2 * Real.sqrt (R₀ - 1)
  have hS₀ : 0 < S₀ := by dsimp [S₀]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hp_sub : 0 < p - 1 / 2 := sub_pos.mpr hp
  have hrpow_zero : Tendsto (fun ε : ℝ ↦ ε ^ (p - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ ↦ Real.exp ((p - 1 / 2) * Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hp_sub)
    refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : (0 : ℝ) < ε) ↦ ?_)
    dsimp only; rw [Real.rpow_def_of_pos hε, mul_comm]
  have hprod_lim : Tendsto (fun ε : ℝ ↦
      c_m * Real.sqrt S₀ * Real.sqrt (2 * Real.pi) * ε ^ (p - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hrpow_zero.const_mul (c_m * Real.sqrt S₀ * Real.sqrt (2 * Real.pi))
  refine isBigO_smallMPeakSepLog_sqrt_eps_log p hS₀ hC₀ hcm ?_ ?_ ?_
    (Eventually.of_forall fun _ ↦ le_rfl) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    exact Real.sqrt_pos.mpr (smallMSigmaSq_pos hK hK' hε hR₀ hw hζ)
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only
    rw [Real.sq_sqrt (smallMSigmaSq_pos hK hK' hε hR₀ hw hζ).le, smallMSigmaSq_apply]
    dsimp [S₀]; field_simp [hε.ne', h1w.ne', hζ.ne', hH_pos.ne']
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only
    rw [smallMC_apply]; dsimp [C₀]; field_simp [hε.ne']
  · filter_upwards [self_mem_nhdsWithin, hprod_lim.eventually (gt_mem_nhds hC₀)]
      with ε (hε : (0 : ℝ) < ε) hleε
    have hσ_eq : Real.sqrt (smallMSigmaSq K' K ε R₀ w ζ_star) =
        Real.sqrt S₀ * Real.sqrt ε := by
      rw [← Real.sqrt_mul hS₀.le, smallMSigmaSq_apply]
      congr 1; dsimp [S₀]; ring
    have hrpow_eq : ε ^ p * Real.sqrt ε = ε ^ (p - 1 / 2) * ε := by
      calc ε ^ p * Real.sqrt ε
          = ε ^ p * ε ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
        _ = ε ^ (p - 1 / 2 + 1) := by rw [← Real.rpow_add hε]; congr 1; ring
        _ = ε ^ (p - 1 / 2) * ε ^ (1 : ℝ) := Real.rpow_add hε (p - 1 / 2) 1
        _ = ε ^ (p - 1 / 2) * ε := by rw [Real.rpow_one]
    rw [hσ_eq, smallMC_apply]
    calc c_m * ε ^ p * (Real.sqrt S₀ * Real.sqrt ε) * Real.sqrt (2 * Real.pi)
        = (c_m * Real.sqrt S₀ * Real.sqrt (2 * Real.pi) * ε ^ (p - 1 / 2)) * ε := by
          calc _ = c_m * Real.sqrt S₀ * Real.sqrt (2 * Real.pi) * (ε ^ p * Real.sqrt ε) := by ring
            _ = _ := by rw [hrpow_eq]; ring
      _ ≤ C₀ * ε := mul_le_mul_of_nonneg_right hleε.le hε.le
      _ = 2 * ε * Real.sqrt (R₀ - 1) := by dsimp [C₀]; ring

/-! ### Appendix B Discrepancies, Counterexamples, and Repairs (`L770`, `L788`, `L816`) -/

/-- Exact outer composite residual on the LHS of Eq. (20a) (`L762–766`). -/
noncomputable def smallMCompositeOuterResidual (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy : ℝ) :
    ℝ :=
  (1 - m - w) / c_asy * I_asy *
      (c_asy / (R₀ * I_asy) - m / (R₀ * I_asy) * smallMFuncK K (R₀ * I_asy / c_asy) -
        σ_asy ^ 2 / 4) +
    (m + w * I_asy) / (m + R₀ * I_asy) - 1 / R₀

/-- Unfolding formula for `smallMCompositeOuterResidual`. -/
theorem smallMCompositeOuterResidual_def :
    smallMCompositeOuterResidual = fun K R₀ m w c_asy I_asy σ_asy ↦
      (1 - m - w) / c_asy * I_asy *
          (c_asy / (R₀ * I_asy) - m / (R₀ * I_asy) * smallMFuncK K (R₀ * I_asy / c_asy) -
            σ_asy ^ 2 / 4) +
        (m + w * I_asy) / (m + R₀ * I_asy) - 1 / R₀ := by rfl

/-- Pointwise evaluation formula for `smallMCompositeOuterResidual`. -/
@[simp]
theorem smallMCompositeOuterResidual_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy : ℝ) :
    smallMCompositeOuterResidual K R₀ m w c_asy I_asy σ_asy =
      (1 - m - w) / c_asy * I_asy *
          (c_asy / (R₀ * I_asy) - m / (R₀ * I_asy) * smallMFuncK K (R₀ * I_asy / c_asy) -
            σ_asy ^ 2 / 4) +
        (m + w * I_asy) / (m + R₀ * I_asy) - 1 / R₀ := by rfl

/-- Literally printed truncated expression at `arxiv-submission-01.tex:770`. -/
noncomputable def printedL770Expr (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy : ℝ) : ℝ :=
  -(m / (R₀ * c_asy)) *
      (c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K (R₀ * I_asy / c_asy) -
        c_asy + I_asy * σ_asy ^ 2 / (4 * R₀)) -
    (1 - w) * (I_asy * σ_asy ^ 2 / (4 * c_asy))

/-- Unfolding formula for `printedL770Expr`. -/
theorem printedL770Expr_def :
    printedL770Expr = fun K R₀ m w c_asy I_asy σ_asy ↦
      -(m / (R₀ * c_asy)) *
          (c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K (R₀ * I_asy / c_asy) -
            c_asy + I_asy * σ_asy ^ 2 / (4 * R₀)) -
        (1 - w) * (I_asy * σ_asy ^ 2 / (4 * c_asy)) := by rfl

/-- Pointwise evaluation formula for `printedL770Expr`. -/
@[simp]
theorem printedL770Expr_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy : ℝ) :
    printedL770Expr K R₀ m w c_asy I_asy σ_asy =
      -(m / (R₀ * c_asy)) *
          (c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K (R₀ * I_asy / c_asy) -
            c_asy + I_asy * σ_asy ^ 2 / (4 * R₀)) -
        (1 - w) * (I_asy * σ_asy ^ 2 / (4 * c_asy)) := by rfl

/-- Repaired truncated expression at `arxiv-submission-01.tex:770` with prefactor `+m / (R₀ c_asy)`
and fourth term `+R₀ I_asy σ_asy² / 4`. -/
noncomputable def repairedL770Expr (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy : ℝ) : ℝ :=
  (m / (R₀ * c_asy)) *
      (c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K (R₀ * I_asy / c_asy) -
        c_asy + R₀ * I_asy * σ_asy ^ 2 / 4) -
    (1 - w) * (I_asy * σ_asy ^ 2 / (4 * c_asy))

/-- Unfolding formula for `repairedL770Expr`. -/
theorem repairedL770Expr_def :
    repairedL770Expr = fun K R₀ m w c_asy I_asy σ_asy ↦
      (m / (R₀ * c_asy)) *
          (c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K (R₀ * I_asy / c_asy) -
            c_asy + R₀ * I_asy * σ_asy ^ 2 / 4) -
        (1 - w) * (I_asy * σ_asy ^ 2 / (4 * c_asy)) := by rfl

/-- Pointwise evaluation formula for `repairedL770Expr`. -/
@[simp]
theorem repairedL770Expr_apply (K : ℝ → ℝ) (R₀ m w c_asy I_asy σ_asy : ℝ) :
    repairedL770Expr K R₀ m w c_asy I_asy σ_asy =
      (m / (R₀ * c_asy)) *
          (c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K (R₀ * I_asy / c_asy) -
            c_asy + R₀ * I_asy * σ_asy ^ 2 / 4) -
        (1 - w) * (I_asy * σ_asy ^ 2 / (4 * c_asy)) := by rfl

/-- Local repair (`arxiv-submission-01.tex:770`): exact algebraic expansion of the small-`m`
composite outer residual showing the true prefactor `+m / (R₀ c_asy)` and fourth term
`+R₀ I_asy σ_asy² / 4`, plus exact `O(m²)` remainder. -/
theorem erratum_L770_exact_expansion (K : ℝ → ℝ) {R₀ m w c_asy I_asy σ_asy : ℝ}
    (hR₀ : R₀ ≠ 0) (hc : c_asy ≠ 0) (hI : I_asy ≠ 0) (hmR : m + R₀ * I_asy ≠ 0) :
    smallMCompositeOuterResidual K R₀ m w c_asy I_asy σ_asy =
      repairedL770Expr K R₀ m w c_asy I_asy σ_asy +
        m ^ 2 / (R₀ * c_asy) * smallMFuncK K (R₀ * I_asy / c_asy) -
        m ^ 2 * (R₀ - w) / (R₀ ^ 2 * I_asy * (m + R₀ * I_asy)) := by
  dsimp only [smallMCompositeOuterResidual, repairedL770Expr]
  have h1 : (m + w * I_asy) / (m + R₀ * I_asy) - w / R₀ =
      m * (R₀ - w) / (R₀ * (m + R₀ * I_asy)) := by
    rw [div_sub_div _ _ hmR hR₀, div_eq_div_iff (mul_ne_zero hmR hR₀) (mul_ne_zero hR₀ hmR)]
    ring
  have h2 : m * (R₀ - w) / (R₀ * (m + R₀ * I_asy)) - m * (R₀ - w) / (R₀ ^ 2 * I_asy) =
      -(m ^ 2 * (R₀ - w) / (R₀ ^ 2 * I_asy * (m + R₀ * I_asy))) := by
    have hne1 : R₀ ^ 2 * I_asy ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR₀) hI
    have hne2 : R₀ * (m + R₀ * I_asy) ≠ 0 := mul_ne_zero hR₀ hmR
    have hne3 : R₀ ^ 2 * I_asy * (m + R₀ * I_asy) ≠ 0 := mul_ne_zero hne1 hmR
    rw [div_sub_div _ _ hne2 hne1, ← neg_div, div_eq_div_iff (mul_ne_zero hne2 hne1) hne3]
    ring
  have hpart : (m + w * I_asy) / (m + R₀ * I_asy) - 1 / R₀ =
      -(1 - w) / R₀ + m * (R₀ - w) / (R₀ ^ 2 * I_asy) -
        m ^ 2 * (R₀ - w) / (R₀ ^ 2 * I_asy * (m + R₀ * I_asy)) := by
    linarith [show (w / R₀ - 1 / R₀ : ℝ) = -(1 - w) / R₀ by ring]
  rw [add_sub_assoc, hpart]
  field_simp [hR₀, hc, hI]
  ring

/-- Downstream soundness of Eq. (27b) (`L774`) under the repaired `L770` expansion:
the leading `O(m / (R₀ c_asy))` coefficient `c_asy / (R₀ I_asy) * (R₀ - w) - (1 - w) * K(ζ)`
vanishes iff `ζ * K(ζ) - (R₀ - w) / (1 - w) = 0`. -/
theorem erratum_L770_downstream_sound (K : ℝ → ℝ) {R₀ w c_asy I_asy : ℝ}
    (hR₀ : 0 < R₀) (hw : w < 1) (hc : 0 < c_asy) (hI : 0 < I_asy) :
    let ζ := R₀ * I_asy / c_asy
    c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K ζ = 0 ↔
      ζ * smallMFuncK K ζ - (R₀ - w) / (1 - w) = 0 := by
  intro ζ
  have h1w : (1 - w) ≠ 0 := (sub_pos.mpr hw).ne'
  have hζ : ζ ≠ 0 := by dsimp [ζ]; positivity
  have hid : c_asy / (R₀ * I_asy) * (R₀ - w) - (1 - w) * smallMFuncK K ζ =
      -((1 - w) / ζ) * (ζ * smallMFuncK K ζ - (R₀ - w) / (1 - w)) := by
    dsimp [ζ]; field_simp [hR₀.ne', hc.ne', hI.ne', h1w]; ring
  rw [hid, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (div_ne_zero h1w hζ))]

/-- Counterexample at `arxiv-submission-01.tex:770` showing `printedL770Expr`
disagrees strictly with both `repairedL770Expr` and `smallMCompositeOuterResidual` for valid
normalized kernel `expKernel` and parameters `(R₀, m, w, c_asy, I_asy, σ_asy) =
(4, 1/1000, 0, 1/10, 1/40, 1/10)`. -/
theorem erratum_L770_counterexample :
    printedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) ≠
      repairedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) ∧
    printedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) ≠
      smallMCompositeOuterResidual expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) := by
  have hK_eq : smallMFuncK expKernel 1 = Real.exp 1 - 1 := by
    rw [smallMFuncK_expKernel_eq_lowerIncompleteGamma zero_lt_one]
    have hg : TauCeti.lowerIncompleteGamma 1 1 = 1 - Real.exp (-1) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral zero_le_one]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (t ^ ((1 : ℝ) - 1) * Real.exp (-t)) t :=
        fun t _ ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id' t).neg
          have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
            h1.exp.congr_deriv (by ring)
          exact h2.neg.congr_deriv (by simp [sub_self, Real.rpow_zero])
      have hint :
          IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-t)) volume 0 1 := by
        simpa using (ContinuousOn.intervalIntegrable (a := 0) (b := 1) (by fun_prop))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [Real.exp_zero]; ring
    rw [hg, Real.rpow_one, div_one, mul_sub, mul_one, ← Real.exp_add]; simp
  have hexp_lo : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_hi : Real.exp 1 < 4 := by
    have hneg : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have hhalf : Real.exp (1 / 2) < 2 := by
      rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    rw [show Real.exp 1 = Real.exp (1 / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have harg : (4 : ℝ) * (1 / 40) / (1 / 10) = 1 := by norm_num
  have hdiff1 :
      repairedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) -
        printedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) =
      (1 / 400) * (2 * (4 - smallMFuncK expKernel 1 - 1 / 10) +
        (4 + 1 / 4) * ((1 / 40) * (1 / 10) ^ 2 / 4)) := by
    dsimp only [repairedL770Expr, printedL770Expr]; rw [harg]; norm_num; ring
  have hlow1 : (1 / 1000 : ℝ) <
      repairedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) -
        printedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) := by
    rw [hdiff1, hK_eq]; linarith
  have hexp_res := erratum_L770_exact_expansion expKernel
    (R₀ := 4) (m := 1 / 1000) (w := 0) (c_asy := 1 / 10) (I_asy := 1 / 40) (σ_asy := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos2 : (0 : ℝ) <
      smallMCompositeOuterResidual expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) -
        printedL770Expr expKernel 4 (1 / 1000) 0 (1 / 10) (1 / 40) (1 / 10) := by
    rw [hexp_res, harg]
    have hrem_gt : (-1 / 1000 : ℝ) <
        (1 / 1000 : ℝ) ^ 2 / (4 * (1 / 10)) * smallMFuncK expKernel 1 -
          (1 / 1000) ^ 2 * (4 - 0) / (4 ^ 2 * (1 / 40) * (1 / 1000 + 4 * (1 / 40))) := by
      rw [hK_eq]; linarith
    linarith
  exact ⟨ne_of_lt (sub_pos.mp (by linarith)), ne_of_lt (sub_pos.mp hpos2)⟩

/-- Literally printed leading-order RHS at `arxiv-submission-01.tex:788` (omitting `I_asy`). -/
noncomputable def printedL788Expr (K' K : ℝ → ℝ) (w c_asy I_asy R₀ : ℝ) : ℝ :=
  (1 - w) / c_asy * smallMFuncH K' K (R₀ * I_asy / c_asy)

/-- Unfolding formula for `printedL788Expr`. -/
theorem printedL788Expr_def :
    printedL788Expr = fun K' K w c_asy I_asy R₀ ↦
      (1 - w) / c_asy * smallMFuncH K' K (R₀ * I_asy / c_asy) := by rfl

/-- Pointwise evaluation formula for `printedL788Expr`. -/
@[simp]
theorem printedL788Expr_apply (K' K : ℝ → ℝ) (w c_asy I_asy R₀ : ℝ) :
    printedL788Expr K' K w c_asy I_asy R₀ =
      (1 - w) / c_asy * smallMFuncH K' K (R₀ * I_asy / c_asy) := by rfl

/-- Repaired leading-order RHS at `arxiv-submission-01.tex:788` (restoring `I_asy`). -/
noncomputable def repairedL788Expr (K' K : ℝ → ℝ) (w c_asy I_asy R₀ : ℝ) : ℝ :=
  (1 - w) / c_asy * I_asy * smallMFuncH K' K (R₀ * I_asy / c_asy)

/-- Unfolding formula for `repairedL788Expr`. -/
theorem repairedL788Expr_def :
    repairedL788Expr = fun K' K w c_asy I_asy R₀ ↦
      (1 - w) / c_asy * I_asy * smallMFuncH K' K (R₀ * I_asy / c_asy) := by rfl

/-- Pointwise evaluation formula for `repairedL788Expr`. -/
@[simp]
theorem repairedL788Expr_apply (K' K : ℝ → ℝ) (w c_asy I_asy R₀ : ℝ) :
    repairedL788Expr K' K w c_asy I_asy R₀ =
      (1 - w) / c_asy * I_asy * smallMFuncH K' K (R₀ * I_asy / c_asy) := by rfl

/-- Exact outer derivative integral (`L788`), equaling `repairedL788Expr` at `m = 0`. -/
theorem erratum_L788_outer_integral_eq (K K' : ℝ → ℝ) (R₀ w c_asy I_asy : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), K' u * smallMOuterR K R₀ 0 w c_asy I_asy (-u) =
      repairedL788Expr K' K w c_asy I_asy R₀ := by
  have heq : (fun u : ℝ ↦ K' u * smallMOuterR K R₀ 0 w c_asy I_asy (-u)) =
      fun u ↦ ((1 - w) / c_asy * I_asy) *
        (K' u * Real.exp (-(R₀ * I_asy / c_asy) * ∫ z in (0 : ℝ)..u, K z)) := by
    ext u
    simp [smallMOuterR_apply]
    ring
  rw [heq, integral_const_mul, repairedL788Expr, smallMFuncH_apply]

/-- Consistency of `repairedL788Expr` with line 792 vs. the `1 / I_asy` mismatch of
`printedL788Expr`. -/
theorem erratum_L788_downstream_consistency (K' K : ℝ → ℝ) (w c_asy I_asy R₀ σ_asy : ℝ)
    (hc : c_asy ≠ 0) :
    σ_asy ^ 2 * R₀ * repairedL788Expr K' K w c_asy I_asy R₀ - c_asy =
      (1 - w) * σ_asy ^ 2 * (R₀ * I_asy / c_asy) * smallMFuncH K' K (R₀ * I_asy / c_asy) -
        c_asy ∧
    σ_asy ^ 2 * R₀ * printedL788Expr K' K w c_asy I_asy R₀ =
      (1 - w) * σ_asy ^ 2 * (R₀ / c_asy) * smallMFuncH K' K (R₀ * I_asy / c_asy) := by
  dsimp only [repairedL788Expr, printedL788Expr]
  constructor <;> field_simp [hc]

/-- Concrete `expKernel` counterexample at `arxiv-submission-01.tex:788`: `printedL788Expr`
is 20 times too large compared to the exact outer integral (`repairedL788Expr`). -/
theorem erratum_L788_expKernel_counterexample :
    ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * smallMOuterR expKernel 2 0 0 (1 / 10) (1 / 20) (-u) =
      repairedL788Expr (fun u ↦ Real.exp (-u)) expKernel 0 (1 / 10) (1 / 20) 2 ∧
    0 < repairedL788Expr (fun u ↦ Real.exp (-u)) expKernel 0 (1 / 10) (1 / 20) 2 ∧
    repairedL788Expr (fun u ↦ Real.exp (-u)) expKernel 0 (1 / 10) (1 / 20) 2 <
      printedL788Expr (fun u ↦ Real.exp (-u)) expKernel 0 (1 / 10) (1 / 20) 2 := by
  have hint_eq := erratum_L788_outer_integral_eq expKernel (fun u ↦ Real.exp (-u))
    2 0 (1 / 10) (1 / 20)
  have hH_pos : 0 < smallMFuncH (fun u ↦ Real.exp (-u)) expKernel (2 * (1 / 20) / (1 / 10)) :=
    smallMFuncH_pos isNormalizedKernel_expKernel
      (fun z hz ↦ hasDerivAt_expKernel_of_pos hz) (by norm_num)
  refine ⟨hint_eq, ?_, ?_⟩
  · dsimp only [repairedL788Expr]; positivity
  · dsimp only [repairedL788Expr, printedL788Expr]; linarith

/-- Asymptotic divergence at `arxiv-submission-01.tex:788`: along the leading-order scaling
`I = smallMI ε R₀ ζ_star`, `c = smallMC ε R₀`, `repairedL788Expr` equals the finite positive limit
`(1 - w) * ζ_star / R₀ * H(ζ_star)` while `printedL788Expr` diverges to `+∞` as `ε → 0⁺`. -/
theorem erratum_L788_asymptotic_divergence {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {R₀ w ζ_star : ℝ}
    (hR₀ : 1 < R₀) (hw : w < 1) (hζ : 0 < ζ_star) :
    (∀ ε > (0 : ℝ),
      repairedL788Expr K' K w (smallMC ε R₀) (smallMI ε R₀ ζ_star) R₀ =
        (1 - w) * ζ_star / R₀ * smallMFuncH K' K ζ_star) ∧
    0 < (1 - w) * ζ_star / R₀ * smallMFuncH K' K ζ_star ∧
    Tendsto (fun ε : ℝ ↦ printedL788Expr K' K w (smallMC ε R₀) (smallMI ε R₀ ζ_star) R₀)
      (𝓝[>] 0) atTop := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hsq : Real.sqrt (R₀ - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hR₀)
  have h1w : 0 < 1 - w := sub_pos.mpr hw
  have hH_pos : 0 < smallMFuncH K' K ζ_star := smallMFuncH_pos hK hK' hζ
  have hratio : ∀ {ε : ℝ}, ε ≠ 0 →
      R₀ * smallMI ε R₀ ζ_star / smallMC ε R₀ = ζ_star := fun {ε} hε ↦ by
    rw [smallMI_apply, smallMC_apply]; field_simp [hε, hR₀_pos.ne', hsq]
  refine ⟨fun ε hε ↦ ?_, by positivity, ?_⟩
  · dsimp only [repairedL788Expr]
    rw [hratio hε.ne', smallMI_apply, smallMC_apply]
    field_simp [hε.ne', hR₀_pos.ne', hsq]
  · have hc_pos : 0 < (1 - w) * smallMFuncH K' K ζ_star / (2 * Real.sqrt (R₀ - 1)) := by positivity
    have hinv : Tendsto (fun ε : ℝ ↦
        (1 - w) * smallMFuncH K' K ζ_star / (2 * Real.sqrt (R₀ - 1)) * ε⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos
    refine hinv.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : (0 : ℝ) < ε) ↦ ?_)
    dsimp only [printedL788Expr]
    rw [hratio hε.ne', smallMC_apply]
    field_simp [hε.ne', hsq]

/-- Composite integral convergence at `arxiv-submission-01.tex:788`: as `ε → 0⁺` with
`m ε / ε → 0`, `σ ε → 0⁺`, `c ε = smallMC ε R₀`, and `I ε = smallMI ε R₀ ζ_star`,
`∫₀^∞ K'(u) smallMRComp(-u) du` converges to the finite positive limit
`(1 - w) * ζ_star / R₀ * smallMFuncH K' K ζ_star` (matching `repairedL788Expr`). -/
theorem erratum_L788_composite_integral_tendsto {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z)
    {R₀ w ζ_star : ℝ} (hR₀ : 1 < R₀) (hζ : 0 < ζ_star) {m σ : ℝ → ℝ}
    (hm_nn : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ m ε)
    (hm_lim : Tendsto m (𝓝[>] 0) (𝓝 0))
    (hmc_lim : Tendsto (fun ε ↦ m ε / smallMC ε R₀) (𝓝[>] 0) (𝓝 0))
    (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto σ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
        K' u * smallMRComp K R₀ (m ε) w (smallMC ε R₀) (smallMI ε R₀ ζ_star) (σ ε) (-u))
      (𝓝[>] 0) (𝓝 ((1 - w) * ζ_star / R₀ * smallMFuncH K' K ζ_star)) := by
  have hK_norm := hK
  rw [isNormalizedKernel_iff] at hK
  have hcont_K : Continuous K := isCrossImmunityKernel_continuous_of_hasDerivAt hK hK'
  have hK'_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ K' u := fun u hu ↦ by
    rw [← (hK' u hu).deriv]; exact hK.monotone.deriv_nonneg
  have hint_K' : IntegrableOn K' (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont_K.continuousWithinAt
      (fun u hu ↦ hK' u hu) hK'_nn
      (tendsto_atTop_ciSup hK.monotone ⟨1, Set.forall_mem_range.mpr hK.le_one⟩)
  let F : ℝ → ℝ → ℝ := fun ε u ↦
    K' u * (Real.exp (-(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z) +
      1 / 2 * TauCeti.Real.erfc (-u / (σ ε * Real.sqrt 2)) - 1)
  have hF_dom_lim : Tendsto (fun ε ↦ ∫ u in Set.Ioi (0 : ℝ), F ε u)
      (𝓝[>] 0) (𝓝 (smallMFuncH K' K ζ_star)) := by
    rw [smallMFuncH_apply]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun u ↦ 2 * K' u) ?_ ?_ (hint_K'.const_mul 2) ?_
    · filter_upwards [hσ_pos] with ε _
      have hI := continuous_kernel_integral hK
      have hE := TauCeti.Real.continuous_erfc
      exact hint_K'.aestronglyMeasurable.mul (by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z) +
          1 / 2 * TauCeti.Real.erfc (-u / (σ ε * Real.sqrt 2)) - 1).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hm_nn, hσ_pos] with ε (hε : (0 : ℝ) < ε) hmε _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : (0 : ℝ) < u)
      have hc_pos : 0 < smallMC ε R₀ := smallMC_pos hε hR₀
      have hΦ_nn : 0 ≤ ∫ z in (0 : ℝ)..u, K z :=
        intervalIntegral.integral_nonneg hu.le fun z _ ↦ hK.nonneg z
      have hexp_le : Real.exp (-(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ (m ε / smallMC ε R₀) * u := mul_nonneg (div_nonneg hmε hc_pos.le) hu.le
          have h2 : 0 ≤ ζ_star * ∫ z in (0 : ℝ)..u, K z := mul_nonneg hζ.le hΦ_nn
          linarith)
      have herfc_le : TauCeti.Real.erfc (-u / (σ ε * Real.sqrt 2)) ≤ 2 := by
        rw [show -u / (σ ε * Real.sqrt 2) = -(u / (σ ε * Real.sqrt 2)) by ring,
          TauCeti.Real.erfc_neg]
        linarith [TauCeti.Real.erfc_pos (u / (σ ε * Real.sqrt 2))]
      have hbr_bd :
          |Real.exp (-(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z) +
              1 / 2 * TauCeti.Real.erfc (-u / (σ ε * Real.sqrt 2)) - 1| ≤ 2 :=
        abs_le.mpr ⟨by linarith [Real.exp_pos (-(m ε / smallMC ε R₀) * u -
          ζ_star * ∫ z in (0 : ℝ)..u, K z), TauCeti.Real.erfc_pos (-u / (σ ε * Real.sqrt 2))],
          by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK'_nn u hu)]
      nlinarith [hK'_nn u hu]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : (0 : ℝ) < u)
      have harg1 : Tendsto (fun ε ↦ -(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z)
          (𝓝[>] 0) (𝓝 (-ζ_star * ∫ z in (0 : ℝ)..u, K z)) := by
        have h0 := (hmc_lim.neg.mul_const u).sub
          (tendsto_const_nhds (x := ζ_star * ∫ z in (0 : ℝ)..u, K z))
        rw [neg_zero, zero_mul, zero_sub,
          show -(ζ_star * ∫ z in (0 : ℝ)..u, K z) = -ζ_star * ∫ z in (0 : ℝ)..u, K z by ring] at h0
        exact h0.congr (fun ε ↦ by ring)
      have hexp_lim : Tendsto (fun ε ↦
          Real.exp (-(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z))
          (𝓝[>] 0) (𝓝 (Real.exp (-ζ_star * ∫ z in (0 : ℝ)..u, K z))) :=
        Real.continuous_exp.continuousAt.tendsto.comp harg1
      have hσ_gt : Tendsto σ (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hσ_lim, hσ_pos⟩
      have hinv : Tendsto (fun ε ↦ u / (σ ε * Real.sqrt 2)) (𝓝[>] 0) atTop :=
        ((tendsto_inv_nhdsGT_zero.comp hσ_gt).const_mul_atTop
          (div_pos hu (Real.sqrt_pos.mpr zero_lt_two))).congr
          (fun ε ↦ by rw [Function.comp_apply]; ring)
      have herfc_lim : Tendsto (fun ε ↦ TauCeti.Real.erfc (-u / (σ ε * Real.sqrt 2)))
          (𝓝[>] 0) (𝓝 2) := by
        have ht := (TauCeti.Real.tendsto_erfc_atTop.comp hinv).const_sub (2 : ℝ)
        rw [sub_zero] at ht
        exact ht.congr' (Eventually.of_forall fun ε ↦ by
          dsimp only [Function.comp_apply]
          rw [show -u / (σ ε * Real.sqrt 2) = -(u / (σ ε * Real.sqrt 2)) by ring,
            TauCeti.Real.erfc_neg])
      have hbr_lim : Tendsto (fun ε ↦
          Real.exp (-(m ε / smallMC ε R₀) * u - ζ_star * ∫ z in (0 : ℝ)..u, K z) +
            1 / 2 * TauCeti.Real.erfc (-u / (σ ε * Real.sqrt 2)) - 1)
          (𝓝[>] 0) (𝓝 (Real.exp (-ζ_star * ∫ z in (0 : ℝ)..u, K z))) := by
        have h0 := (hexp_lim.add (herfc_lim.const_mul (1 / 2 : ℝ))).sub_const 1
        rw [show Real.exp (-ζ_star * ∫ z in (0 : ℝ)..u, K z) + (1 / 2 : ℝ) * 2 - 1 =
          Real.exp (-ζ_star * ∫ z in (0 : ℝ)..u, K z) by ring] at h0
        exact h0.congr (fun ε ↦ by ring)
      exact hbr_lim.const_mul (K' u)
  have hR₀_pos : 0 < R₀ := by linarith
  have hsq : Real.sqrt (R₀ - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hR₀)
  have hpre_lim : Tendsto (fun ε : ℝ ↦ (1 - m ε - w) / smallMC ε R₀ * smallMI ε R₀ ζ_star)
      (𝓝[>] 0) (𝓝 ((1 - w) * ζ_star / R₀)) := by
    have h1mw := (((tendsto_const_nhds (x := (1 : ℝ))).sub hm_lim).sub
      (tendsto_const_nhds (x := w))).mul_const (ζ_star / R₀)
    rw [sub_zero, ← mul_div_assoc] at h1mw
    exact h1mw.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : (0 : ℝ) < ε) ↦ by
      dsimp only; rw [smallMI_apply, smallMC_apply]; field_simp [hε.ne', hR₀_pos.ne', hsq])
  refine (hpre_lim.mul hF_dom_lim).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : (0 : ℝ) < ε) ↦ ?_)
  have hratio : R₀ * smallMI ε R₀ ζ_star / smallMC ε R₀ = ζ_star := by
    rw [smallMI_apply, smallMC_apply]; field_simp [hε.ne', hR₀_pos.ne', hsq]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  dsimp only [F]
  rw [smallMRComp_apply, neg_neg, hratio,
    show m ε / smallMC ε R₀ * -u = -(m ε / smallMC ε R₀) * u by ring]
  ring

/-- Verification of the Lambert-W crossover upper threshold (`arxiv-submission-01.tex:808, 816,
819`): under `c(ε) / ε → C₀ > 0`, `σ(ε)² / ε → S₀ > 0`, and `c(ε) / I(ε) → L > 0`, the dominance
threshold `c(ε) * σ(ε) * z(ε)` in `m / c_asy ≪ σ_asy z` scales as `ε^(3/2) √|log ε|` (positive
limit `C₀ √S₀`), whereas the misprinted `ε² √|log ε|` threshold is strictly negligible compared to
`c(ε) * σ(ε) * z(ε)` as `ε → 0⁺`. -/
theorem lambertW_crossover_threshold_verified {R₀ C₀ L S₀ : ℝ}
    (hR₀ : 0 < R₀) (hC₀ : 0 < C₀) (hL : 0 < L) (hS₀ : 0 < S₀) {c I σ : ℝ → ℝ}
    (hc_lim : Tendsto (fun ε ↦ c ε / ε) (𝓝[>] 0) (𝓝 C₀))
    (hσ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < σ ε)
    (hσ_lim : Tendsto (fun ε ↦ σ ε ^ 2 / ε) (𝓝[>] 0) (𝓝 S₀))
    (hcI_lim : Tendsto (fun ε ↦ c ε / I ε) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε : ℝ ↦
        (c ε * σ ε * smallMPeakLambertW R₀ (c ε) (I ε) (σ ε)) /
          (ε ^ (3 / 2 : ℝ) * Real.sqrt |Real.log ε|))
      (𝓝[>] 0) (𝓝 (C₀ * Real.sqrt S₀)) ∧
    Tendsto (fun ε : ℝ ↦
        (ε ^ 2 * Real.sqrt |Real.log ε|) /
          (c ε * σ ε * smallMPeakLambertW R₀ (c ε) (I ε) (σ ε)))
      (𝓝[>] 0) (𝓝 0) := by
  have hsep := tendsto_smallMPeakSepLambertW_div_sqrt_eps_log hR₀ hL hS₀ hσ_pos hσ_lim hcI_lim
  have h1 : Tendsto (fun ε : ℝ ↦
        (c ε * σ ε * smallMPeakLambertW R₀ (c ε) (I ε) (σ ε)) /
          (ε ^ (3 / 2 : ℝ) * Real.sqrt |Real.log ε|))
      (𝓝[>] 0) (𝓝 (C₀ * Real.sqrt S₀)) := by
    have hprod := (hc_lim.neg.mul hsep).div_const (Real.sqrt 2)
    have hlim : -C₀ * -Real.sqrt (2 * S₀) / Real.sqrt 2 = C₀ * Real.sqrt S₀ := by
      rw [neg_mul_neg, Real.sqrt_mul zero_le_two S₀]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with ε (hε : (0 : ℝ) < ε) hε1
    have hlog_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε hε1).ne
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hrt_eps : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hrt_log : Real.sqrt |Real.log ε| ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    have hrpow : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [(smallMPeakSepLambertW_eq R₀ (c ε) (I ε) (σ ε)).symm, Real.sqrt_mul hε.le, hrpow]
    field_simp [hε.ne', hrt2, hrt_eps, hrt_log]
  refine ⟨h1, ?_⟩
  have hsqrt_lim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Real.sqrt_zero] at h0
  have hratio_lim : Tendsto (fun ε : ℝ ↦
      Real.sqrt ε / ((c ε * σ ε * smallMPeakLambertW R₀ (c ε) (I ε) (σ ε)) /
        (ε ^ (3 / 2 : ℝ) * Real.sqrt |Real.log ε|)))
      (𝓝[>] 0) (𝓝 (0 / (C₀ * Real.sqrt S₀))) :=
    hsqrt_lim.div h1 (mul_pos hC₀ (Real.sqrt_pos.mpr hS₀)).ne'
  rw [zero_div] at hratio_lim
  refine hratio_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
  have hrpow : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow, div_div_eq_mul_div]
  congr 1
  rw [show ε ^ 2 = ε * (Real.sqrt ε * Real.sqrt ε) by rw [Real.mul_self_sqrt hε.le]; ring]
  ring

end

end Papers.arxiv_2609_30515
