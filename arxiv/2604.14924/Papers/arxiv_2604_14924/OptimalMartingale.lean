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

public import Papers.arxiv_2604_14924.DualMultiplierRegularity
public import Papers.arxiv_2604_14924.WealthDynamics

import Papers.arxiv_2604_14924.TimeSpaceIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Independence.CondExp

/-!
# Optimal Discounted Wealth Martingale and `L²`-Itô Energy Estimate

Develops the conditional expectation martingale and `L²`-stochastic-integral representation for the
optimal discounted wealth `N_s = Z_{t₀, s} g(s, y Z_{t₀, s})` on `[t₀, T)` in
`main.tex` (`arXiv:2604.14924v1`):

1. Conditional expectation representations of `Z_{t₀, T} I(y Z_{t₀, T})` given `ℱ s` and of
   `Z_{t, T} I(y ξ_t Z_{t, T})` given `σ(ξ_t)` (Eq. (5.16)).
2. `L²`-convergence of `N_s = Z_{t₀, s} g(s, y Z_{t₀, s})` to `N_T = Z_{t₀, T} I(y Z_{t₀, T})` as
   `s ↑ T`.
3. Space-time Itô representation of `N_s` on `[t₀, T₁]` (`T₁ < T`) via the dual parabolic PDE and
   `L²`-Brownian integrability (`BrownianIntegrable`) of `optimalDiscountedDiff`.

## Main declarations

* `condExp_pricingRatio_mul_conjPoint`,
  `condExp_comap_pricingKernel_pricingRatio_mul_conjPoint`.
* `tendsto_integral_sq_optimalDiscounted_terminal`,
  `tendsto_eLpNorm_optimalDiscounted_terminal`.
* `predictablePricingRatio`, `isStronglyPredictable_predictablePricingRatio`,
  `predictablePricingRatio_ae_eq`, `predictablePricingRatio_ae_eq_of_ge`.
* `optimalDiscountedDiff`, `optimalDiscountedDiff_ae_eq`, `optimalDiscounted_ito_on_Icc`,
  `brownianIntegrable_optimalDiscountedDiff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}

/-! ### Measurability, Continuity, and `L²`-Projection Helpers -/

private lemma measurable_pricingRatio_ambient (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t s : ℝ≥0) :
    Measurable (pricingRatio M W t s) := by
  rw [pricingRatio_def]
  exact ((pricingKernel_measurable M hW s).mono (ℱ.le s) le_rfl).div
    ((pricingKernel_measurable M hW t).mono (ℱ.le t) le_rfl)

/-- For `t ≤ s`, the truncated pricing kernel ratio `Z_{t, s}` is `ℱ s`-measurable. -/
theorem measurable_pricingRatio_filtration (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {t s : ℝ≥0} (hts : t ≤ s) :
    Measurable[ℱ s] (pricingRatio M W t s) := by
  rw [pricingRatio_def]
  exact (pricingKernel_measurable M hW s).div
    ((pricingKernel_measurable M hW t).mono (ℱ.mono hts) le_rfl)

/-- For continuous Brownian paths, `s ↦ Z_{t₀, s}` is almost surely continuous. -/
theorem ae_continuous_pricingRatio (M : BlackScholesMarket d)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun s ↦ pricingRatio M W t₀ s ω) := by
  refine (ae_continuous_pricingKernel M hc).mono fun ω hcξ ↦ ?_
  simp_rw [pricingRatio_apply]
  exact hcξ.div continuous_const fun _ ↦ (pricingKernel_pos M W t₀ ω).ne'

private lemma pricingRatio_mul_pricingRatio (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ s T : ℝ≥0) (ω : Ω) :
    pricingRatio M W t₀ s ω * pricingRatio M W s T ω = pricingRatio M W t₀ T ω := by
  simp only [pricingRatio_apply]
  field_simp [(pricingKernel_pos M W s ω).ne', (pricingKernel_pos M W t₀ ω).ne']

private lemma exists_measurable_eqOn_conjPoint {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ z : ℝ, 0 < z → conjPoint U z = g z := by
  let hsub : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ conjPoint U x.1
  have hanti : Antitone hsub := fun x y hxy ↦ antitoneOn_conjPoint hU hInada x.2 y.2 hxy
  refine ⟨fun z ↦ if hz : z ∈ Set.Ioi (0 : ℝ) then hsub ⟨z, hz⟩ else 0,
    Measurable.dite hanti.measurable measurable_const measurableSet_Ioi, fun z hz ↦ ?_⟩
  simp [hsub, hz]

private lemma abs_conjPoint_bound {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L)
    (hInada : HasEnvelopeInada U L) (hPoly : HasPolynomialDualGrowth U L) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧ ∀ y : ℝ, 0 < y →
      |conjPoint U y| ≤ (|L| + C) + C * y ^ (-(K : ℤ)) := by
  rw [hasPolynomialDualGrowth_def] at hPoly
  obtain ⟨δ, C₀, K, hδ, hC₀, hK, hbI, _⟩ := hPoly
  obtain ⟨C, hC, hbdd⟩ := global_conjPoint_poly_bound hU hInada hδ hC₀ hK hbI
  refine ⟨C, hC, K, hK, fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have := neg_abs_le L; have := (hbdd y hy).1
    have hpos : 0 ≤ C + C * y ^ (-(K : ℤ)) := by positivity
    linarith
  · have := abs_nonneg L; have := (hbdd y hy).2; linarith

private lemma integral_sq_sub_condExp_le {m : MeasurableSpace Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hg_sm : StronglyMeasurable[m] g) :
    ∫ ω, (f ω - P[f | m] ω) ^ 2 ∂P ≤ ∫ ω, (f ω - g ω) ^ 2 ∂P := by
  have hp : MemLp (P[f | m]) 2 P := hf.condExp one_le_two
  have hh_sm : StronglyMeasurable[m] (P[f | m] - g) := stronglyMeasurable_condExp.sub hg_sm
  have hh : MemLp (P[f | m] - g) 2 P := hp.sub hg
  have hfh : Integrable (fun ω ↦ f ω * (P[f | m] ω - g ω)) P := hf.integrable_mul hh
  have hph : Integrable (fun ω ↦ P[f | m] ω * (P[f | m] ω - g ω)) P := hp.integrable_mul hh
  have horth : ∫ ω, (f ω - P[f | m] ω) * (P[f | m] ω - g ω) ∂P = 0 := by
    have hce : P[fun ω ↦ f ω * (P[f | m] ω - g ω) | m] =ᵐ[P]
        fun ω ↦ P[f | m] ω * (P[f | m] ω - g ω) :=
      condExp_mul_of_stronglyMeasurable_right hh_sm hfh (hf.integrable one_le_two)
    have heq : ∫ ω, f ω * (P[f | m] ω - g ω) ∂P = ∫ ω, P[f | m] ω * (P[f | m] ω - g ω) ∂P := by
      rw [← integral_condExp hm]; exact integral_congr_ae hce
    rw [show (fun ω ↦ (f ω - P[f | m] ω) * (P[f | m] ω - g ω)) =
        fun ω ↦ f ω * (P[f | m] ω - g ω) - P[f | m] ω * (P[f | m] ω - g ω) from by ext ω; ring,
      integral_sub hfh hph, heq, sub_self]
  have hexp : ∫ ω, (f ω - g ω) ^ 2 ∂P =
      (∫ ω, (f ω - P[f | m] ω) ^ 2 ∂P) +
        2 * (∫ ω, (f ω - P[f | m] ω) * (P[f | m] ω - g ω) ∂P) +
        ∫ ω, (P[f | m] ω - g ω) ^ 2 ∂P := by
    have h1 : Integrable (fun ω ↦ (f ω - P[f | m] ω) ^ 2) P := (hf.sub hp).integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * ((f ω - P[f | m] ω) * (P[f | m] ω - g ω))) P :=
      ((hf.sub hp).integrable_mul hh).const_mul 2
    have h3 : Integrable (fun ω ↦ (P[f | m] ω - g ω) ^ 2) P := hh.integrable_sq
    have h12 : Integrable (fun ω ↦ (f ω - P[f | m] ω) ^ 2 +
        2 * ((f ω - P[f | m] ω) * (P[f | m] ω - g ω))) P := h1.add h2
    rw [← integral_const_mul, ← integral_add h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hnn : 0 ≤ ∫ ω, (P[f | m] ω - g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! ### Section 1: Conditional Expectation Identities (Eq. (5.16)) -/

/-- Conditional expectation identity for the optimal discounted payoff: for `t₀ ≤ s < T = M.horizon`
and `y > 0`, `𝔼[Z_{t₀, T} I(y Z_{t₀, T}) | ℱ s] = Z_{t₀, s} g(s, y Z_{t₀, s})` almost surely. -/
theorem condExp_pricingRatio_mul_conjPoint (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ s T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀s : t₀ ≤ s) (hsT : s < T) {y : ℝ} (hy : 0 < y) :
    P[fun ω ↦ pricingRatio M W t₀ T ω * conjPoint U (y * pricingRatio M W t₀ T ω) | ℱ s]
      =ᵐ[P] fun ω ↦ pricingRatio M W t₀ s ω *
        dualExpectation M U (s : ℝ) (y * pricingRatio M W t₀ s ω) := by
  have := hW.isProbabilityMeasure
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_eqOn_conjPoint hU hInada
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 * g (y * (p.1 * p.2))
  have hf_meas : Measurable f :=
    (measurable_fst.mul measurable_snd).mul
      (hgm.comp (measurable_const.mul (measurable_fst.mul measurable_snd)))
  have hX : Measurable[ℱ s] (pricingRatio M W t₀ s) :=
    measurable_pricingRatio_filtration M hW ht₀s
  have hY : Measurable (pricingRatio M W s T) := measurable_pricingRatio_ambient M hW s T
  have heq : (fun ω ↦ pricingRatio M W t₀ T ω * conjPoint U (y * pricingRatio M W t₀ T ω)) =
      fun ω ↦ f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω) := by
    ext ω; dsimp only [f]
    rw [pricingRatio_mul_pricingRatio, hgeq _ (mul_pos hy (pricingRatio_pos M W t₀ T ω))]
  have hint : Integrable (fun ω ↦ f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω)) P :=
    heq ▸ integrable_pricingRatio_mul_conjPoint M hW hU hInada hPoly (ht₀s.trans hsT.le) hy
  rw [heq]
  refine (condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le s) hX hY
    (indep_pricingRatio M hW hsT.le) hf_meas.stronglyMeasurable hint).mono fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, integral_map hY.aemeasurable
    (show Measurable (fun z : ℝ ↦ f (pricingRatio M W t₀ s ω, z)) from
      hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  have hpos : 0 < pricingRatio M W t₀ s ω := pricingRatio_pos M W t₀ s ω
  calc ∫ ω', f (pricingRatio M W t₀ s ω, pricingRatio M W s T ω') ∂P
      = ∫ ω', pricingRatio M W t₀ s ω * (pricingRatio M W s T ω' *
          conjPoint U ((y * pricingRatio M W t₀ s ω) * pricingRatio M W s T ω')) ∂P := by
        refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
        dsimp only [f]
        rw [← hgeq _ (mul_pos hy (mul_pos hpos (pricingRatio_pos M W s T ω'))), mul_assoc,
          mul_assoc]
    _ = pricingRatio M W t₀ s ω * ∫ ω', pricingRatio M W s T ω' *
          conjPoint U ((y * pricingRatio M W t₀ s ω) * pricingRatio M W s T ω') ∂P :=
        integral_const_mul _ _
    _ = pricingRatio M W t₀ s ω * dualExpectation M U (s : ℝ) (y * pricingRatio M W t₀ s ω) := by
        rw [integral_pricingRatio_mul_conjPoint_eq_dualExpectation M hW hθ hU hInada hT hsT
          (mul_pos hy hpos)]

/-- `σ(ξ_t)`-conditional expectation identity: for `t < T = M.horizon` and `y > 0`,
`𝔼[Z_{t, T} I(y ξ_t Z_{t, T}) | σ(ξ_t)] = g(t, y ξ_t)` almost surely. -/
theorem condExp_comap_pricingKernel_pricingRatio_mul_conjPoint (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t T : ℝ≥0} (hT : (T : ℝ) = M.horizon) (ht : t < T)
    {y : ℝ} (hy : 0 < y) :
    P[fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (y * pricingKernel M W t ω * pricingRatio M W t T ω) |
        MeasurableSpace.comap (pricingKernel M W t) inferInstance]
      =ᵐ[P] fun ω ↦ dualExpectation M U (t : ℝ) (y * pricingKernel M W t ω) := by
  have := hW.isProbabilityMeasure
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_eqOn_conjPoint hU hInada
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * g (y * p.1 * p.2)
  have hf_meas : Measurable f :=
    measurable_snd.mul (hgm.comp ((measurable_const.mul measurable_fst).mul measurable_snd))
  have hξ_amb : Measurable (pricingKernel M W t) :=
    (pricingKernel_measurable M hW t).mono (ℱ.le t) le_rfl
  have hZ : Measurable (pricingRatio M W t T) := measurable_pricingRatio_ambient M hW t T
  have heq : (fun ω ↦ pricingRatio M W t T ω *
        conjPoint U (y * pricingKernel M W t ω * pricingRatio M W t T ω)) =
      fun ω ↦ f (pricingKernel M W t ω, pricingRatio M W t T ω) := by
    ext ω; dsimp only [f]
    rw [hgeq _ (mul_pos (mul_pos hy (pricingKernel_pos M W t ω)) (pricingRatio_pos M W t T ω))]
  have hint : Integrable (fun ω ↦ f (pricingKernel M W t ω, pricingRatio M W t T ω)) P := by
    obtain ⟨C, _, K, _, hbdd⟩ := abs_conjPoint_bound hU hInada hPoly
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ f (pricingKernel M W t ω, pricingRatio M W t T ω)) P :=
      (hf_meas.comp (hξ_amb.prodMk hZ)).aestronglyMeasurable
    have hξ_rpow : Integrable (fun ω ↦ pricingKernel M W t ω ^ (-(K : ℝ))) P :=
      (integrable_rpow_pricingRatio M hW (zero_le : (0 : ℝ≥0) ≤ t) (-(K : ℝ))).congr <|
        (pricingKernel_zero_ae_eq_one M hW).mono fun ω h0 ↦ by
          dsimp only; rw [pricingRatio_apply, show pricingKernel M W 0 ω = 1 from h0, div_one]
    have hprod_int : Integrable
        (fun ω ↦ pricingRatio M W t T ω ^ (1 - (K : ℝ)) * pricingKernel M W t ω ^ (-(K : ℝ))) P :=
      ((indepFun_pricingRatio_pricingKernel M hW ht.le).comp
        (measurable_id.pow_const (1 - (K : ℝ))) (measurable_id.pow_const (-(K : ℝ)))).integrable_mul
        (integrable_rpow_pricingRatio M hW ht.le (1 - (K : ℝ))) hξ_rpow
    refine (((integrable_pricingRatio M hW ht.le).const_mul (|L| + C)).add
      (hprod_int.const_mul (C * y ^ (-(K : ℤ))))).mono' hmeas (.of_forall fun ω ↦ ?_)
    set ξ := pricingKernel M W t ω; set z := pricingRatio M W t T ω
    have hξp : 0 < ξ := pricingKernel_pos M W t ω
    have hzp : 0 < z := pricingRatio_pos M W t T ω
    have hfeq : f (ξ, z) = z * conjPoint U (y * ξ * z) := by
      dsimp only [f]; rw [← hgeq _ (mul_pos (mul_pos hy hξp) hzp)]
    rw [hfeq, Real.norm_eq_abs, abs_mul, abs_of_pos hzp]
    have hpow : z * (y * ξ * z) ^ (-(K : ℤ)) =
        y ^ (-(K : ℤ)) * (z ^ (1 - (K : ℝ)) * ξ ^ (-(K : ℝ))) := by
      rw [mul_zpow, mul_zpow, ← Real.rpow_intCast ξ (-(K : ℤ)),
        ← Real.rpow_intCast z (-(K : ℤ)), Int.cast_neg, Int.cast_natCast]
      have hz1 : z * z ^ (-(K : ℝ)) = z ^ (1 - (K : ℝ)) := by
        nth_rw 1 [← Real.rpow_one z]; rw [← Real.rpow_add hzp, sub_eq_add_neg]
      linear_combination y ^ (-(K : ℤ)) * ξ ^ (-(K : ℝ)) * hz1
    change z * |conjPoint U (y * ξ * z)| ≤
      (|L| + C) * z + C * y ^ (-(K : ℤ)) * (z ^ (1 - (K : ℝ)) * ξ ^ (-(K : ℝ)))
    calc z * |conjPoint U (y * ξ * z)|
        ≤ z * ((|L| + C) + C * (y * ξ * z) ^ (-(K : ℤ))) :=
            mul_le_mul_of_nonneg_left (hbdd _ (mul_pos (mul_pos hy hξp) hzp)) hzp.le
      _ = (|L| + C) * z + C * y ^ (-(K : ℤ)) * (z ^ (1 - (K : ℝ)) * ξ ^ (-(K : ℝ))) := by
            linear_combination C * hpow
  have hind : Indep (MeasurableSpace.comap (pricingRatio M W t T) inferInstance)
      (MeasurableSpace.comap (pricingKernel M W t) inferInstance) P :=
    indep_of_indep_of_le_right (indep_pricingRatio M hW ht.le)
      (pricingKernel_measurable M hW t).comap_le
  rw [heq]
  refine (condExp_comp_prodMk_ae_eq_integral_of_indep hξ_amb.comap_le
    (comap_measurable (pricingKernel M W t)) hZ hind hf_meas.stronglyMeasurable hint).mono
    fun ω hω ↦ ?_
  dsimp only at hω ⊢
  rw [hω, integral_map hZ.aemeasurable
    (show Measurable (fun z : ℝ ↦ f (pricingKernel M W t ω, z)) from
      hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  have hξp : 0 < pricingKernel M W t ω := pricingKernel_pos M W t ω
  calc ∫ ω', f (pricingKernel M W t ω, pricingRatio M W t T ω') ∂P
      = ∫ ω', pricingRatio M W t T ω' *
          conjPoint U ((y * pricingKernel M W t ω) * pricingRatio M W t T ω') ∂P := by
        refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
        dsimp only [f]
        rw [← hgeq _ (mul_pos (mul_pos hy hξp) (pricingRatio_pos M W t T ω'))]
    _ = dualExpectation M U (t : ℝ) (y * pricingKernel M W t ω) :=
        integral_pricingRatio_mul_conjPoint_eq_dualExpectation M hW hθ hU hInada hT ht
          (mul_pos hy hξp)

/-! ### Section 2: `L²`-Convergence of Optimal Discounted Wealth as `s ↑ T` -/

private lemma integral_pow_four_pricingRatio_mul_conjPoint_le (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} {y : ℝ} (hy : 0 < y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc t₀ T,
      Integrable (fun ω ↦ (pricingRatio M W t₀ s ω *
        conjPoint U (y * pricingRatio M W t₀ s ω)) ^ 4) P ∧
      ∫ ω, (pricingRatio M W t₀ s ω *
        conjPoint U (y * pricingRatio M W t₀ s ω)) ^ 4 ∂P ≤ B := by
  obtain ⟨C, _, K, _, hbdd⟩ := abs_conjPoint_bound hU hInada hPoly
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_eqOn_conjPoint hU hInada
  set A₁ : ℝ := |L| + C; set A₂ : ℝ := C * y ^ (-(K : ℤ))
  set p₂ : ℝ := 4 * (1 - (K : ℝ))
  let coeff (p : ℝ) : ℝ :=
    -p * (M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) + p ^ 2 * ‖M.marketPriceOfRisk‖ ^ 2 / 2
  set E₁ : ℝ := Real.exp (|coeff 4| * ((T : ℝ) - (t₀ : ℝ)))
  set E₂ : ℝ := Real.exp (|coeff p₂| * ((T : ℝ) - (t₀ : ℝ)))
  refine ⟨8 * A₁ ^ 4 * E₁ + 8 * A₂ ^ 4 * E₂, by positivity, fun s hs ↦ ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (pricingRatio M W t₀ s ω * conjPoint U (y * pricingRatio M W t₀ s ω)) ^ 4) P := by
    have hZ := measurable_pricingRatio_ambient M hW t₀ s
    have hm : Measurable
        (fun ω ↦ (pricingRatio M W t₀ s ω * g (y * pricingRatio M W t₀ s ω)) ^ 4) :=
      (hZ.mul (hgm.comp (measurable_const.mul hZ))).pow_const 4
    exact hm.aestronglyMeasurable.congr (.of_forall fun ω ↦ by
      dsimp only; rw [hgeq _ (mul_pos hy (pricingRatio_pos M W t₀ s ω))])
  have hpt (ω : Ω) : (pricingRatio M W t₀ s ω * conjPoint U (y * pricingRatio M W t₀ s ω)) ^ 4 ≤
      8 * A₁ ^ 4 * pricingRatio M W t₀ s ω ^ (4 : ℝ) +
        8 * A₂ ^ 4 * pricingRatio M W t₀ s ω ^ p₂ := by
    set z := pricingRatio M W t₀ s ω
    have hz : 0 < z := pricingRatio_pos M W t₀ s ω
    have h1 : |z * conjPoint U (y * z)| ≤ A₁ * z + A₂ * z ^ (1 - (K : ℝ)) := by
      rw [abs_mul, abs_of_pos hz]
      have hzpow : z * (y * z) ^ (-(K : ℤ)) = y ^ (-(K : ℤ)) * z ^ (1 - (K : ℝ)) := by
        rw [mul_zpow, mul_left_comm]; congr 1
        rw [← Real.rpow_intCast z (-(K : ℤ)), Int.cast_neg, Int.cast_natCast]
        nth_rw 1 [← Real.rpow_one z]; rw [← Real.rpow_add hz, sub_eq_add_neg]
      calc z * |conjPoint U (y * z)|
          ≤ z * (A₁ + C * (y * z) ^ (-(K : ℤ))) :=
              mul_le_mul_of_nonneg_left (hbdd (y * z) (mul_pos hy hz)) hz.le
        _ = A₁ * z + A₂ * z ^ (1 - (K : ℝ)) := by dsimp only [A₂]; linear_combination C * hzpow
    have hpow4 : (z * conjPoint U (y * z)) ^ 4 ≤ (A₁ * z + A₂ * z ^ (1 - (K : ℝ))) ^ 4 := by
      rw [show (z * conjPoint U (y * z)) ^ 4 = |z * conjPoint U (y * z)| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 4
    have h8 (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
      have hsq : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hsq2 : (2 * a ^ 2 + 2 * b ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
        _ ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ ≤ 8 * a ^ 4 + 8 * b ^ 4 := hsq2
    have hz4 : (A₁ * z) ^ 4 = A₁ ^ 4 * z ^ (4 : ℝ) := by
      rw [mul_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hzp2 : (A₂ * z ^ (1 - (K : ℝ))) ^ 4 = A₂ ^ 4 * z ^ p₂ := by
      rw [mul_pow, ← Real.rpow_natCast (z ^ (1 - (K : ℝ))) 4, ← Real.rpow_mul hz.le]
      congr 2; dsimp only [p₂]; push_cast; ring
    calc (z * conjPoint U (y * z)) ^ 4
        ≤ (A₁ * z + A₂ * z ^ (1 - (K : ℝ))) ^ 4 := hpow4
      _ ≤ 8 * (A₁ * z) ^ 4 + 8 * (A₂ * z ^ (1 - (K : ℝ))) ^ 4 := h8 _ _
      _ = 8 * A₁ ^ 4 * z ^ (4 : ℝ) + 8 * A₂ ^ 4 * z ^ p₂ := by rw [hz4, hzp2]; ring
  have hdom : Integrable (fun ω ↦ 8 * A₁ ^ 4 * pricingRatio M W t₀ s ω ^ (4 : ℝ) +
      8 * A₂ ^ 4 * pricingRatio M W t₀ s ω ^ p₂) P :=
    ((integrable_rpow_pricingRatio M hW hs.1 4).const_mul _).add
      ((integrable_rpow_pricingRatio M hW hs.1 p₂).const_mul _)
  have hint : Integrable (fun ω ↦ (pricingRatio M W t₀ s ω *
      conjPoint U (y * pricingRatio M W t₀ s ω)) ^ 4) P :=
    hdom.mono' hmeas (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  have hrpow_le (p : ℝ) : ∫ ω, pricingRatio M W t₀ s ω ^ p ∂P ≤
      Real.exp (|coeff p| * ((T : ℝ) - (t₀ : ℝ))) := by
    rw [integral_rpow_pricingRatio M hW hs.1 p]
    refine Real.exp_le_exp.mpr ?_
    have hd1 : 0 ≤ (s : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1)
    have hd2 : (s : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) - (t₀ : ℝ) :=
      sub_le_sub_right (NNReal.coe_le_coe.mpr hs.2) _
    calc coeff p * ((s : ℝ) - (t₀ : ℝ))
        ≤ |coeff p| * ((s : ℝ) - (t₀ : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) hd1
      _ ≤ |coeff p| * ((T : ℝ) - (t₀ : ℝ)) := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_add ((integrable_rpow_pricingRatio M hW hs.1 4).const_mul _)
      ((integrable_rpow_pricingRatio M hW hs.1 p₂).const_mul _),
    integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hrpow_le 4) (by positivity))
    (mul_le_mul_of_nonneg_left (hrpow_le p₂) (by positivity))

/-- `L²` convergence of the conditional expectation martingale
`N_s = Z_{t₀, s} g(s, y Z_{t₀, s})` to `N_T = Z_{t₀, T} I(y Z_{t₀, T})` as `s ↑ T`. -/
theorem tendsto_integral_sq_optimalDiscounted_terminal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {y : ℝ} (hy : 0 < y) {s : ℕ → ℝ≥0}
    (hs_mem : ∀ n, s n ∈ Set.Ico t₀ T) (hs_lim : Tendsto s atTop (𝓝 T)) :
    Tendsto (fun n ↦ ∫ ω,
      (pricingRatio M W t₀ T ω * conjPoint U (y * pricingRatio M W t₀ T ω) -
        pricingRatio M W t₀ (s n) ω *
          dualExpectation M U (s n : ℝ) (y * pricingRatio M W t₀ (s n) ω)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  let NT (ω : Ω) : ℝ := pricingRatio M W t₀ T ω * conjPoint U (y * pricingRatio M W t₀ T ω)
  let Y (n : ℕ) (ω : Ω) : ℝ :=
    pricingRatio M W t₀ (s n) ω * conjPoint U (y * pricingRatio M W t₀ (s n) ω)
  let N (n : ℕ) (ω : Ω) : ℝ := pricingRatio M W t₀ (s n) ω *
    dualExpectation M U (s n : ℝ) (y * pricingRatio M W t₀ (s n) ω)
  have hNT_L2 : MemLp NT 2 P :=
    memLp_two_pricingRatio_mul_conjPoint M hW hU hInada hPoly ht₀.le hy
  obtain ⟨g, hgm, hgeq⟩ := exists_measurable_eqOn_conjPoint hU hInada
  have hproj (n : ℕ) : ∫ ω, (NT ω - N n ω) ^ 2 ∂P ≤ ∫ ω, (NT ω - Y n ω) ^ 2 ∂P := by
    have hce := condExp_pricingRatio_mul_conjPoint M hW hθ hU hInada hPoly hT
      (hs_mem n).1 (hs_mem n).2 hy
    have hY_sm : StronglyMeasurable[ℱ (s n)] (Y n) := by
      have hZ := measurable_pricingRatio_filtration M hW (hs_mem n).1
      have hY_eq : Y n = fun ω ↦ pricingRatio M W t₀ (s n) ω *
          g (y * pricingRatio M W t₀ (s n) ω) := by
        ext ω; dsimp only [Y]; rw [hgeq _ (mul_pos hy (pricingRatio_pos M W t₀ (s n) ω))]
      rw [hY_eq]
      exact (hZ.mul (hgm.comp (measurable_const.mul hZ))).stronglyMeasurable
    have hY_L2 : MemLp (Y n) 2 P :=
      memLp_two_pricingRatio_mul_conjPoint M hW hU hInada hPoly (hs_mem n).1 hy
    have hcongr : ∫ ω, (NT ω - N n ω) ^ 2 ∂P = ∫ ω, (NT ω - P[NT | ℱ (s n)] ω) ^ 2 ∂P :=
      integral_congr_ae (hce.mono fun ω hω ↦ by dsimp only [N]; rw [hω])
    rw [hcongr]
    exact integral_sq_sub_condExp_le (ℱ.le (s n)) hNT_L2 hY_L2 hY_sm
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (NT ω - Y n ω) ^ 2) atTop (𝓝 0) := by
    let h_exp : ℝ → ℝ := fun u ↦ conjPoint U (Real.exp u)
    have hE_cnt : {u : ℝ | ¬ ContinuousAt h_exp u}.Countable :=
      (antitone_conjPoint_exp hU hInada).countable_not_continuousAt
    let D : Set ℝ := (fun u ↦ y⁻¹ * Real.exp u) '' {u : ℝ | ¬ ContinuousAt h_exp u}
    have hD_cnt : D.Countable := hE_cnt.image _
    have hD_null : P (pricingRatio M W t₀ T ⁻¹' D) = 0 := by
      rw [← Measure.map_apply (measurable_pricingRatio_ambient M hW t₀ T) hD_cnt.measurableSet,
        map_pricingRatio_eq_withDensity M hW hθ hT ht₀]
      exact withDensity_absolutelyContinuous _ _ (hD_cnt.measure_zero volume)
    filter_upwards [ae_continuous_pricingRatio M hc t₀, compl_mem_ae_iff.mpr hD_null]
      with ω hcZ hnotD
    have hZ_lim : Tendsto (fun n ↦ pricingRatio M W t₀ (s n) ω) atTop
        (𝓝 (pricingRatio M W t₀ T ω)) := (hcZ.tendsto T).comp hs_lim
    set z₀ := pricingRatio M W t₀ T ω
    have hz₀ : 0 < z₀ := pricingRatio_pos M W t₀ T ω
    have hcont_h : ContinuousAt h_exp (Real.log (y * z₀)) := by
      by_contra hnc
      apply hnotD
      refine ⟨Real.log (y * z₀), hnc, ?_⟩
      dsimp only
      rw [Real.exp_log (mul_pos hy hz₀), inv_mul_cancel_left₀ hy.ne']
    have hcont_I : ContinuousAt (fun z : ℝ ↦ conjPoint U (y * z)) z₀ := by
      have hlog : ContinuousAt (fun z : ℝ ↦ Real.log (y * z)) z₀ :=
        (Real.continuousAt_log (mul_pos hy hz₀).ne').comp
          (continuousAt_const.mul continuousAt_id)
      have h1 : ContinuousAt (fun z : ℝ ↦ h_exp (Real.log (y * z))) z₀ :=
        ContinuousAt.comp (g := h_exp) (f := fun z ↦ Real.log (y * z)) hcont_h hlog
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds hz₀] with z (hz : 0 < z)
      dsimp only [h_exp]; rw [Real.exp_log (mul_pos hy hz)]
    have hY_lim : Tendsto (fun n ↦ Y n ω) atTop (𝓝 (NT ω)) :=
      hZ_lim.mul (hcont_I.tendsto.comp hZ_lim)
    simpa only [sub_self, zero_pow two_ne_zero] using
      ((tendsto_const_nhds (x := NT ω)).sub hY_lim).pow 2
  obtain ⟨B, hB0, hB⟩ := integral_pow_four_pricingRatio_mul_conjPoint_le M hW hU hInada hPoly
    (t₀ := t₀) (T := T) hy
  have hY_sq_lim : Tendsto (fun n ↦ ∫ ω, (NT ω - Y n ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hbd (n : ℕ) :
        ∫⁻ ω, ‖(NT ω - Y n ω) ^ 2‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (16 * B) := by
      have hNT4 := hB T ⟨ht₀.le, le_rfl⟩
      have hYn4 := hB (s n) ⟨(hs_mem n).1, (hs_mem n).2.le⟩
      have h4_le (ω : Ω) : (NT ω - Y n ω) ^ 4 ≤ 8 * ((NT ω) ^ 4 + (Y n ω) ^ 4) := by
        have hsq : (NT ω - Y n ω) ^ 2 ≤ 2 * (NT ω) ^ 2 + 2 * (Y n ω) ^ 2 := by
          nlinarith [sq_nonneg (NT ω + Y n ω)]
        have hsq2 : (2 * (NT ω) ^ 2 + 2 * (Y n ω) ^ 2) ^ 2 ≤
            8 * ((NT ω) ^ 4 + (Y n ω) ^ 4) := by nlinarith [sq_nonneg ((NT ω) ^ 2 - (Y n ω) ^ 2)]
        calc (NT ω - Y n ω) ^ 4 = ((NT ω - Y n ω) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (NT ω) ^ 2 + 2 * (Y n ω) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
          _ ≤ 8 * ((NT ω) ^ 4 + (Y n ω) ^ 4) := hsq2
      have hdom4 : Integrable (fun ω ↦ 8 * ((NT ω) ^ 4 + (Y n ω) ^ 4)) P :=
        (hNT4.1.add hYn4.1).const_mul 8
      have hdiff_int : Integrable (fun ω ↦ (NT ω - Y n ω) ^ 4) P := by
        have hmeas : AEStronglyMeasurable (fun ω ↦ (NT ω - Y n ω) ^ 4) P :=
          ((hNT_L2.sub (memLp_two_pricingRatio_mul_conjPoint M hW hU hInada hPoly
            (hs_mem n).1 hy)).aestronglyMeasurable).pow 4
        exact hdom4.mono' hmeas (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact h4_le ω)
      have hrew : (fun ω ↦ ‖(NT ω - Y n ω) ^ 2‖ₑ ^ (2 : ℝ)) =
          fun ω ↦ ENNReal.ofReal ((NT ω - Y n ω) ^ 4) := by
        ext ω
        rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (sq_nonneg _) 2]; ring_nf
      rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hdiff_int (.of_forall fun _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmono := integral_mono hdiff_int hdom4 h4_le
      rw [integral_const_mul, integral_add hNT4.1 hYn4.1] at hmono
      linarith [hNT4.2, hYn4.2]
    have hmain := (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (p := (2 : ℝ))
      one_lt_two ENNReal.ofReal_ne_top
      (fun n ↦ (show AEStronglyMeasurable (fun ω ↦ (NT ω - Y n ω) ^ 2) P from
        ((hNT_L2.sub (memLp_two_pricingRatio_mul_conjPoint M hW hU hInada hPoly
          (hs_mem n).1 hy)).aestronglyMeasurable).pow 2))
      hbd hY_ae).2.2 Set.univ
    simpa only [Measure.restrict_univ, integral_zero] using hmain
  exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) hproj hY_sq_lim

/-- `eLpNorm`-form of `L²` convergence of `N_s = Z_{t₀, s} g(s, y Z_{t₀, s})` to
`N_T = Z_{t₀, T} I(y Z_{t₀, T})` as `s ↑ T`. -/
theorem tendsto_eLpNorm_optimalDiscounted_terminal (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {y : ℝ} (hy : 0 < y) {s : ℕ → ℝ≥0}
    (hs_mem : ∀ n, s n ∈ Set.Ico t₀ T) (hs_lim : Tendsto s atTop (𝓝 T)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦
      pricingRatio M W t₀ T ω * conjPoint U (y * pricingRatio M W t₀ T ω) -
        pricingRatio M W t₀ (s n) ω *
          dualExpectation M U (s n : ℝ) (y * pricingRatio M W t₀ (s n) ω)) 2 P)
      atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hNT := memLp_two_pricingRatio_mul_conjPoint M hW hU hInada hPoly ht₀.le hy
  refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun n ↦ ?_)
    (tendsto_integral_sq_optimalDiscounted_terminal M hW hc hθ hU hInada hPoly hT ht₀ hy
      hs_mem hs_lim)
  exact hNT.sub ((hNT.condExp (m := ℱ (s n)) one_le_two).ae_eq
    (condExp_pricingRatio_mul_conjPoint M hW hθ hU hInada hPoly hT (hs_mem n).1 (hs_mem n).2 hy))

/-! ### Section 3: Space-Time Itô Representation and `BrownianIntegrable` Diffusion -/

private lemma isStronglyPredictable_coe_time_or (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
  (show StronglyAdapted ℱ fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦
      NNReal.continuous_coe

private lemma measurable_indicator_open_cont_or {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V) {g : E → ℝ} (hg : ContinuousOn g V) :
    Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma contDiffOn_partial_snd_open {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun x ↦ F (p.1, x)) p.2) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

/-- Canonical raw-filtration strongly predictable representative of `s ↦ Z_{t₀, s}` extended
constantly by `1` on `[0, t₀]`. -/
def predictablePricingRatio (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ s : ℝ≥0) (ω : Ω) : ℝ :=
  predictableLeftSample (fun u ω' ↦ if u ≤ t₀ then 1 else pricingRatio M W t₀ u ω') s ω

/-- Definitional unfolding of `predictablePricingRatio`. -/
theorem predictablePricingRatio_def (M : BlackScholesMarket d) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (t₀ : ℝ≥0) :
    predictablePricingRatio M W t₀ =
      predictableLeftSample (fun u ω' ↦ if u ≤ t₀ then 1 else pricingRatio M W t₀ u ω') := by rfl

/-- `predictablePricingRatio` is strongly predictable on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_predictablePricingRatio (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (t₀ : ℝ≥0) :
    IsStronglyPredictable ℱ (predictablePricingRatio M W t₀) := by
  refine isStronglyPredictable_predictableLeftSample fun u ↦ ?_
  by_cases hu : u ≤ t₀
  · simp only [hu, ↓reduceIte]; exact stronglyMeasurable_const
  · simp only [hu, ↓reduceIte]
    exact (measurable_pricingRatio_filtration M hW (le_of_not_ge hu)).stronglyMeasurable

/-- On almost every continuous Brownian path, `predictablePricingRatio M W t₀ s ω` equals `1` on
`[0, t₀]` and `pricingRatio M W t₀ s ω` for `s ≥ t₀`. -/
theorem predictablePricingRatio_ae_eq (M : BlackScholesMarket d)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      predictablePricingRatio M W t₀ s ω = if s ≤ t₀ then 1 else pricingRatio M W t₀ s ω :=
  (ae_continuous_pricingRatio M hc t₀).mono fun ω hcZ s ↦ by
    have hcont : Continuous (fun u : ℝ≥0 ↦ if u ≤ t₀ then (1 : ℝ) else pricingRatio M W t₀ u ω) :=
      continuous_if_le continuous_id continuous_const continuousOn_const hcZ.continuousOn
        fun u hu ↦ by rw [hu, pricingRatio_self]
    exact predictableLeftSample_eq_of_continuous hcont s

/-- On almost every path, `predictablePricingRatio M W t₀ s ω = pricingRatio M W t₀ s ω` for all
`s ≥ t₀`. -/
theorem predictablePricingRatio_ae_eq_of_ge (M : BlackScholesMarket d)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s ≥ t₀, predictablePricingRatio M W t₀ s ω = pricingRatio M W t₀ s ω :=
  (predictablePricingRatio_ae_eq M hc t₀).mono fun ω hω s hs ↦ by
    rw [hω s]; split_ifs with hle
    · rw [le_antisymm hle hs, pricingRatio_self]
    · rfl

/-- The 1D projected-Brownian diffusion integrand of the optimal discounted wealth martingale
`N_s = Z_{t₀, s} g(s, Y(t₀, x) Z_{t₀, s})` on `(t₀, T)`. -/
def optimalDiscountedDiff (M : BlackScholesMarket d) (U : ℝ → EReal)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  let z := predictablePricingRatio M W t₀ s ω
  let y₀ := dualMultiplier M U (t₀ : ℝ) x
  if t₀ < s ∧ s < T ∧ 0 < z then
    -‖M.marketPriceOfRisk‖ * z *
      (dualExpectation M U (s : ℝ) (y₀ * z) +
        y₀ * z * deriv (dualExpectation M U (s : ℝ)) (y₀ * z))
  else 0

/-- Definitional unfolding of `optimalDiscountedDiff`. -/
theorem optimalDiscountedDiff_def (M : BlackScholesMarket d) (U : ℝ → EReal)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (t₀ T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    optimalDiscountedDiff M U W t₀ T x s ω =
      let z := predictablePricingRatio M W t₀ s ω
      let y₀ := dualMultiplier M U (t₀ : ℝ) x
      if t₀ < s ∧ s < T ∧ 0 < z then
        -‖M.marketPriceOfRisk‖ * z *
          (dualExpectation M U (s : ℝ) (y₀ * z) +
            y₀ * z * deriv (dualExpectation M U (s : ℝ)) (y₀ * z))
      else 0 := by
  rfl

/-- Almost-sure evaluation of `optimalDiscountedDiff` on `(t₀, T)` in terms of `pricingRatio`. -/
theorem optimalDiscountedDiff_ae_eq (M : BlackScholesMarket d) (U : ℝ → EReal)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (t₀ T : ℝ≥0) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioo t₀ T, optimalDiscountedDiff M U W t₀ T x s ω =
      -‖M.marketPriceOfRisk‖ * pricingRatio M W t₀ s ω *
        (dualExpectation M U (s : ℝ)
            (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω) +
          dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω *
            deriv (dualExpectation M U (s : ℝ))
              (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω)) :=
  (predictablePricingRatio_ae_eq_of_ge M hc t₀).mono fun ω hω s hs ↦ by
    simp only [optimalDiscountedDiff_def, hω s hs.1.le, hs.1, hs.2, pricingRatio_pos, and_self,
      ↓reduceIte]

private lemma isStronglyPredictable_optimalDiscountedDiff (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hθ : M.marketPriceOfRisk ≠ 0)
    {U : ℝ → EReal} {L : ℝ} (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    IsStronglyPredictable ℱ (optimalDiscountedDiff M U W t₀ T x) := by
  set y₀ : ℝ := dualMultiplier M U (t₀ : ℝ) x
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  let V : Set (ℝ × ℝ) := Set.Ioo (t₀ : ℝ) (T : ℝ) ×ˢ Set.Ioi 0
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioi
  let G : ℝ × ℝ → ℝ := fun p ↦ -‖M.marketPriceOfRisk‖ * p.2 *
    (dualExpectation M U p.1 (y₀ * p.2) + y₀ * p.2 * deriv (dualExpectation M U p.1) (y₀ * p.2))
  have hg_cd := contDiffOn_joint_dualExpectation M hU hInada hPoly hθ
  have hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (dualExpectation M U p.1) p.2)
      (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    (contDiffOn_partial_snd_open (isOpen_Iio.prod isOpen_Ioi) hg_cd).continuousOn
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, y₀ * p.2)) V (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    fun p hp ↦ ⟨hT ▸ hp.1.2, mul_pos hy₀ hp.2⟩
  have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, y₀ * p.2)) V :=
    (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
  have hG_cont : ContinuousOn G V :=
    (continuousOn_const.mul continuousOn_snd).mul
      ((hg_cd.continuousOn.comp hcomp_cont hmap).add
        ((continuousOn_const.mul continuousOn_snd).mul (hg'_cont.comp hcomp_cont hmap)))
  have hVm : Measurable (V.indicator G) := measurable_indicator_open_cont_or hV hG_cont
  have heq : Function.uncurry (optimalDiscountedDiff M U W t₀ T x) =
      fun p : ℝ≥0 × Ω ↦ V.indicator G ((p.1 : ℝ), predictablePricingRatio M W t₀ p.1 p.2) := by
    ext ⟨s, ω⟩
    simp only [Function.uncurry, optimalDiscountedDiff_def]
    by_cases hcond : t₀ < s ∧ s < T ∧ 0 < predictablePricingRatio M W t₀ s ω
    · have hmem : ((s : ℝ), predictablePricingRatio M W t₀ s ω) ∈ V :=
        ⟨⟨NNReal.coe_lt_coe.mpr hcond.1, NNReal.coe_lt_coe.mpr hcond.2.1⟩, hcond.2.2⟩
      simp only [hcond, and_self, ↓reduceIte, indicator_of_mem hmem, G, y₀]
    · have hnot : ((s : ℝ), predictablePricingRatio M W t₀ s ω) ∉ V := fun h ↦
        hcond ⟨NNReal.coe_lt_coe.mp h.1.1, NNReal.coe_lt_coe.mp h.1.2, h.2⟩
      simp only [hcond, ↓reduceIte, indicator_of_notMem hnot]
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry (optimalDiscountedDiff M U W t₀ T x))
  rw [heq]
  exact (hVm.comp ((isStronglyPredictable_coe_time_or ℱ).measurable.prodMk
    (isStronglyPredictable_predictablePricingRatio M hW t₀).measurable)).stronglyMeasurable

private lemma locallyBrownianIntegrable_ite_gt_one (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (t₀ : ℝ≥0) : LocallyBrownianIntegrable ℱ P (fun u (_ : Ω) ↦ if t₀ < u then (1 : ℝ) else 0) := by
  have h1 : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  rw [show (fun (u : ℝ≥0) (_ : Ω) ↦ if t₀ < u then (1 : ℝ) else 0) =
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) -
        fun (u : ℝ≥0) (_ : Ω) ↦ if (u : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then (1 : ℝ) else 0 from
    by
      ext u ω; simp only [Pi.sub_apply, WithTop.coe_le_coe]
      by_cases h : t₀ < u <;> simp [h, not_le_of_gt, not_lt.mp]]
  exact h1.sub (h1.ite_le (isStoppingTime_const ℱ t₀))

/-- Representation of the shifted projected Brownian motion `B^θ_s - B^θ_{s ∧ t₀}` as the local
Itô integral of `1_{(t₀, ∞)}`. -/
theorem projectedBrownian_sub_min_sde (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      projectedBrownian M W s ω - projectedBrownian M W (min s t₀) ω =
        (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral
          (fun u (_ : Ω) ↦ if t₀ < u then (1 : ℝ) else 0) s ω := by
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have h1 : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  have hdiff : (fun (u : ℝ≥0) (_ : Ω) ↦ if t₀ < u then (1 : ℝ) else 0) =
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) -
        fun (u : ℝ≥0) (_ : Ω) ↦ if (u : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
    ext u ω; simp only [Pi.sub_apply, WithTop.coe_le_coe]
    by_cases h : t₀ < u <;> simp [h, not_le_of_gt, not_lt.mp]
  rw [hdiff]
  filter_upwards [hB.localItoIntegral_sub_indist hcB h1 (h1.ite_le (isStoppingTime_const ℱ t₀)),
    hB.localItoIntegral_one_indist hcB,
    hB.localItoIntegral_ite_le_indist hcB h1 (isStoppingTime_const ℱ t₀)]
    with ω hsub h1ω hstop s
  have hs := hsub s; simp only [Pi.sub_apply] at hs
  rw [hs, hstop s, show hB.localItoIntegral (fun _ _ ↦ (1 : ℝ)) s ω = projectedBrownian M W s ω
    from h1ω s]
  change projectedBrownian M W s ω - projectedBrownian M W (min s t₀) ω =
    projectedBrownian M W s ω - hB.localItoIntegral (fun _ _ ↦ (1 : ℝ)) (min s t₀) ω
  rw [show hB.localItoIntegral (fun _ _ ↦ (1 : ℝ)) (min s t₀) ω =
    projectedBrownian M W (min s t₀) ω from h1ω (min s t₀)]

/-- Exponential representation of `Z_{t₀, s}` in terms of the 1D projected Brownian motion
`projectedBrownian M W`. -/
theorem pricingRatio_eq_exp_projectedBrownian (M : BlackScholesMarket d)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (hθ : M.marketPriceOfRisk ≠ 0) (t₀ s : ℝ≥0) (ω : Ω) :
    pricingRatio M W t₀ s ω = Real.exp (-(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2) *
      ((s : ℝ) - (t₀ : ℝ)) + (-‖M.marketPriceOfRisk‖) *
        (projectedBrownian M W s ω - projectedBrownian M W t₀ ω)) := by
  have hnorm_ne : ‖M.marketPriceOfRisk‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [pricingRatio_eq_exp, projectedBrownian_apply, projectedBrownian_apply]
  congr 1
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin d, M.marketPriceOfRisk i * (W i s ω - W i t₀ ω) =
      ∑ i : Fin d, (M.marketPriceOfRisk i * W i s ω - M.marketPriceOfRisk i * W i t₀ ω) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; field_simp [hnorm_ne]; ring

/-- Space-time Itô representation of the optimal discounted wealth martingale
`N_s = Z_{t₀, s} g(s, Y(t₀, x) Z_{t₀, s})` on `[t₀, T₁]` (`T₁ < T`) via the dual parabolic PDE. -/
theorem optimalDiscounted_ito_on_Icc (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T T₁ : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀T₁ : t₀ ≤ T₁) (hT₁T : T₁ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    let ψ₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
      if (s : WithTop ℝ≥0) ≤ (T₁ : WithTop ℝ≥0) then optimalDiscountedDiff M U W t₀ T x s ω else 0
    LocallyBrownianIntegrable ℱ P ψ₁ ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Icc t₀ T₁,
        pricingRatio M W t₀ s ω *
          dualExpectation M U (s : ℝ) (dualMultiplier M U (t₀ : ℝ) x * pricingRatio M W t₀ s ω) - x
        = (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral ψ₁ s ω) ∧
      (∀ᵐ ω ∂P, ∀ s ≤ t₀,
        (isFilteredPreBrownianReal_projectedBrownian M hW hθ).localItoIntegral ψ₁ s ω = 0) := by
  classical
  have := hW.isProbabilityMeasure
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have ht₀T : t₀ < T := ht₀T₁.trans_lt hT₁T
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀T)
  set y₀ : ℝ := dualMultiplier M U (t₀ : ℝ) x
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  set α : ℝ := -(M.rate + ‖M.marketPriceOfRisk‖ ^ 2 / 2)
  set β : ℝ := -‖M.marketPriceOfRisk‖
  let E : ℝ × ℝ → ℝ := fun p ↦ Real.exp (α * (p.1 - (t₀ : ℝ)) + β * p.2)
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 * dualExpectation M U p.1 (y₀ * p.2)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ F (p.1, E p)
  let V : Set (ℝ × ℝ) := Set.Iio M.horizon ×ˢ (Set.univ : Set ℝ)
  have hV : IsOpen V := isOpen_Iio.prod isOpen_univ
  have hE_cd : ContDiff ℝ (2 : ℕ) E := Real.contDiff_exp.comp
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).add (contDiff_const.mul contDiff_snd))
  have hF_cd : ContDiffOn ℝ (2 : ℕ) F (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
    contDiffOn_snd.mul ((contDiffOn_joint_dualExpectation M hU hInada hPoly hθ).comp
      (contDiffOn_fst.prodMk (contDiffOn_const.mul contDiffOn_snd))
      fun p hp ↦ ⟨hp.1, mul_pos hy₀ hp.2⟩)
  have hΦ_cd : ContDiffOn ℝ (2 : ℕ) Φ V :=
    hF_cd.comp (contDiffOn_fst.prodMk hE_cd.contDiffOn) fun p hp ↦ ⟨hp.1, Real.exp_pos _⟩
  have hE_dt (u v : ℝ) : HasDerivAt (fun s ↦ E (s, v)) (α * E (u, v)) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * (s - (t₀ : ℝ)) + β * v) α u := by
      have hlin := (((hasDerivAt_id u).sub_const (t₀ : ℝ)).const_mul α).add_const (β * v)
      exact hlin.congr_deriv (by ring)
    exact h1.exp.congr_deriv (by dsimp only [E]; ring)
  have hE_dv (u v : ℝ) : HasDerivAt (fun w ↦ E (u, w)) (β * E (u, v)) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ α * (u - (t₀ : ℝ)) + β * w) β v := by
      have hlin := ((hasDerivAt_id v).const_mul β).const_add (α * (u - (t₀ : ℝ)))
      exact hlin.congr_deriv (by ring)
    exact h1.exp.congr_deriv (by dsimp only [E]; ring)
  have hF_dz (u z : ℝ) (hu : u < M.horizon) (hz : 0 < z) :
      HasDerivAt (fun w ↦ F (u, w))
        (dualExpectation M U u (y₀ * z) + y₀ * z * deriv (dualExpectation M U u) (y₀ * z)) z := by
    have hgd : HasDerivAt (dualExpectation M U u) (deriv (dualExpectation M U u) (y₀ * z))
        (y₀ * z) := (((contDiffOn_dualExpectation M hU hInada hPoly hθ hu).contDiffAt
          (isOpen_Ioi.mem_nhds (mul_pos hy₀ hz))).differentiableAt (by simp)).hasDerivAt
    have hmul : HasDerivAt (fun w : ℝ ↦ y₀ * w) y₀ z :=
      ((hasDerivAt_id' z).const_mul y₀).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun w : ℝ ↦ dualExpectation M U u (y₀ * w))
        (deriv (dualExpectation M U u) (y₀ * z) * y₀) z := hgd.comp z hmul
    exact ((hasDerivAt_id' z).mul hcomp).congr_deriv (by ring)
  have hΦ_dv (u v : ℝ) (hu : u < M.horizon) :
      HasDerivAt (fun w ↦ Φ (u, w)) (deriv (fun w ↦ F (u, w)) (E (u, v)) * (β * E (u, v))) v := by
    have hFd : HasDerivAt (fun w ↦ F (u, w)) (deriv (fun w ↦ F (u, w)) (E (u, v))) (E (u, v)) :=
      (hF_dz u (E (u, v)) hu (Real.exp_pos _)).congr_deriv
        (hF_dz u (E (u, v)) hu (Real.exp_pos _)).deriv.symm
    exact hFd.comp v (hE_dv u v)
  have hΦ_drift (u v : ℝ) (hu : u < M.horizon) :
      deriv (fun s ↦ Φ (s, v)) u +
        (1 / 2) * deriv (fun w ↦ deriv (fun w' ↦ Φ (u, w')) w) v = 0 := by
    set z := E (u, v); have hz : 0 < z := Real.exp_pos _
    have hF_fd : HasFDerivAt F (fderiv ℝ F (u, z)) (u, z) :=
      ((hF_cd.contDiffAt ((isOpen_Iio.prod isOpen_Ioi).mem_nhds
        (show (u, z) ∈ Set.Iio M.horizon ×ˢ Set.Ioi (0 : ℝ) from ⟨hu, hz⟩))).differentiableAt
          (by simp)).hasFDerivAt
    have hF10 : fderiv ℝ F (u, z) (1, 0) = deriv (fun s ↦ F (s, z)) u :=
      (hF_fd.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u z))).deriv.symm
    have hF01 : fderiv ℝ F (u, z) (0, 1) = deriv (fun w ↦ F (u, w)) z :=
      (hF_fd.comp_hasDerivAt z ((hasDerivAt_const z u).prodMk (hasDerivAt_id' z))).deriv.symm
    have hdt : deriv (fun s ↦ Φ (s, v)) u =
        deriv (fun s ↦ F (s, z)) u + deriv (fun w ↦ F (u, w)) z * (α * z) := by
      have hcomp := (hF_fd.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hE_dt u v))).deriv
      change deriv (fun s ↦ Φ (s, v)) u = fderiv ℝ F (u, z) (1, α * z) at hcomp
      have hvec : ((1 : ℝ), α * z) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (α * z) • ((0 : ℝ), (1 : ℝ)) :=
        by ext <;> simp
      rw [hcomp, hvec, map_add, map_smul, map_smul, hF10, hF01, smul_eq_mul, smul_eq_mul]
      ring
    have hd2 : HasDerivAt (fun w ↦ deriv (fun w' ↦ Φ (u, w')) w)
        (deriv (deriv (fun w ↦ F (u, w))) z * (β * z) ^ 2 +
          deriv (fun w ↦ F (u, w)) z * (β ^ 2 * z)) v := by
      have hF_c2 : ContDiffOn ℝ (2 : ℕ) (fun w ↦ F (u, w)) (Set.Ioi 0) :=
        hF_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw ↦ ⟨hu, hw⟩
      have hFd_c1 : ContDiffOn ℝ (1 : ℕ) (deriv (fun w ↦ F (u, w))) (Set.Ioi 0) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 hF_c2).2.2
      have hFdd : HasDerivAt (deriv (fun w ↦ F (u, w))) (deriv (deriv (fun w ↦ F (u, w))) z) z :=
        ((hFd_c1.contDiffAt (isOpen_Ioi.mem_nhds hz)).differentiableAt (by simp)).hasDerivAt
      have hcomp := (hFdd.comp v (hE_dv u v)).mul ((hE_dv u v).const_mul β)
      refine (hcomp.congr_of_eventuallyEq (.of_forall fun w ↦ (hΦ_dv u w hu).deriv)).congr_deriv ?_
      dsimp only [Function.comp_apply, z]; ring
    rw [hdt, hd2.deriv]
    have hpde := dual_pde_mul_dualExpectation M hU hInada hPoly hθ hy₀ hu hz
    dsimp only [F, α, β] at hpde ⊢
    linear_combination hpde
  let XB (s : ℝ≥0) (ω : Ω) : ℝ := projectedBrownian M W s ω - projectedBrownian M W (min s t₀) ω
  have hXB_ad : Adapted ℱ XB := fun s ↦ (hB.adapted s).sub
    ((hB.adapted (min s t₀)).mono (ℱ.mono (min_le_left s t₀)) le_rfl)
  have hXB_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ XB s ω) :=
    hcB.mono fun _ hcω ↦ hcω.sub (hcω.comp (continuous_id.min continuous_const))
  have hXB_mem : ∀ᵐ ω ∂P, ∀ s, t₀ ≤ s → s ≤ T₁ → ((s : ℝ), XB s ω) ∈ V :=
    .of_forall fun _ s _ hsT₁ ↦ ⟨hT ▸ (by exact_mod_cast hsT₁.trans_lt hT₁T), trivial⟩
  have hσ_loc := locallyBrownianIntegrable_ite_gt_one ℱ P t₀
  have hito := ito_formula_spacetime_contDiffOn_Icc hB hcB hV hΦ_cd ht₀T₁ hXB_ad hXB_cont hXB_mem
    hσ_loc (.of_forall fun _ ↦ integrableOn_zero) (by
      filter_upwards [projectedBrownian_sub_min_sde M hW hc hθ t₀] with ω hω t _
      have h0 : XB 0 ω = 0 := by simp [XB]
      rw [h0, zero_add, integral_zero, add_zero]; exact hω t)
  let ψ₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if (s : WithTop ℝ≥0) ≤ (T₁ : WithTop ℝ≥0) then optimalDiscountedDiff M U W t₀ T x s ω else 0
  have hψ₁_pred : IsStronglyPredictable ℱ ψ₁ := by
    have hψ_pred := isStronglyPredictable_optimalDiscountedDiff M hW hθ hU hInada hPoly hT ht₀T hx
    have hrew : Function.uncurry ψ₁ = (Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry (optimalDiscountedDiff M U W t₀ T x)) := by
      ext ⟨s, ω⟩; simp only [Function.uncurry, ψ₁, WithTop.coe_le_coe]
      by_cases h1 : s ≤ T₁
      · by_cases h2 : t₀ < s
        · have hmem : (s, ω) ∈ Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω) := ⟨⟨h2, h1⟩, trivial⟩
          simp only [h1, ↓reduceIte, indicator_of_mem hmem, Function.uncurry]
        · have hnot : (s, ω) ∉ Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω) := fun h ↦ h2 h.1.1
          simp only [h1, ↓reduceIte, indicator_of_notMem hnot, optimalDiscountedDiff_def, h2,
            false_and]
      · have hnot : (s, ω) ∉ Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω) := fun h ↦ h1 h.1.2
        simp only [h1, ↓reduceIte, indicator_of_notMem hnot]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry ψ₁)
    rw [hrew]; exact hψ_pred.indicator (measurableSet_predictable_Ioc_prod t₀ T₁ MeasurableSet.univ)
  have hψ₁_loc : LocallyBrownianIntegrable ℱ P ψ₁ := by
    refine ⟨hψ₁_pred, ?_⟩
    have hg_cd := contDiffOn_joint_dualExpectation M hU hInada hPoly hθ
    have hg'_cont := (contDiffOn_partial_snd_open (isOpen_Iio.prod isOpen_Ioi) hg_cd).continuousOn
    let G : ℝ × ℝ → ℝ := fun p ↦ -‖M.marketPriceOfRisk‖ * p.2 *
      (dualExpectation M U p.1 (y₀ * p.2) + y₀ * p.2 * deriv (dualExpectation M U p.1) (y₀ * p.2))
    have hG_cont : ContinuousOn G (Set.Iio M.horizon ×ˢ Set.Ioi 0) := by
      have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, y₀ * p.2)) (Set.Iio M.horizon ×ˢ Set.Ioi 0)
          (Set.Iio M.horizon ×ˢ Set.Ioi 0) := fun p hp ↦ ⟨hp.1, mul_pos hy₀ hp.2⟩
      have hcm : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, y₀ * p.2))
          (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
      exact (continuousOn_const.mul continuousOn_snd).mul
        ((hg_cd.continuousOn.comp hcm hmap).add
          ((continuousOn_const.mul continuousOn_snd).mul (hg'_cont.comp hcm hmap)))
    filter_upwards [ae_continuous_pricingRatio M hc t₀,
      predictablePricingRatio_ae_eq_of_ge M hc t₀] with ω hcZ hZpred S
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀) (b := T₁)).exists_bound_of_continuousOn
      (hG_cont.comp (NNReal.continuous_coe.prodMk hcZ).continuousOn fun s hs ↦
        ⟨hT ▸ (by exact_mod_cast hs.2.trans_lt hT₁T), pricingRatio_pos M W t₀ s ω⟩)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht₀T₁⟩)
    have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ ψ₁ s ω)
        ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
      ((hψ₁_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
      exact ⟨by simp [TauCeti.nnvolume_Ioc]⟩
    refine MemLp.of_bound hsm C (.of_forall fun s ↦ ?_)
    simp only [ψ₁, WithTop.coe_le_coe]
    by_cases h1 : s ≤ T₁
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t₀ < s
      · have hsT : s < T := h1.trans_lt hT₁T
        simp only [optimalDiscountedDiff_def, hZpred s h2.le, h2, hsT, pricingRatio_pos, and_self,
          ↓reduceIte]
        exact hC s ⟨h2.le, h1⟩
      · simp only [optimalDiscountedDiff_def, h2, false_and, ↓reduceIte, norm_zero]; exact hC0
    · simp only [h1, ↓reduceIte, norm_zero]; exact hC0
  let H_ito (s : ℝ≥0) (ω : Ω) : ℝ := (Ioc t₀ T₁).indicator (fun _ ↦
    V.indicator (fun p : ℝ × ℝ ↦ deriv (fun w ↦ Φ (p.1, w)) p.2)
      ((s : ℝ), predictableLeftSample XB s ω) * (if t₀ < s then (1 : ℝ) else 0)) s
  have hH_ito_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, H_ito s ω = ψ₁ s ω := by
    filter_upwards [hXB_cont, predictablePricingRatio_ae_eq_of_ge M hc t₀] with ω hcXB hZpred s
    simp only [H_ito, ψ₁, WithTop.coe_le_coe]
    by_cases hs : s ∈ Ioc t₀ T₁
    · have hsT : s < T := hs.2.trans_lt hT₁T
      have hsH : (s : ℝ) < M.horizon := hT ▸ (by exact_mod_cast hsT)
      have hEs : E ((s : ℝ), XB s ω) = pricingRatio M W t₀ s ω := by
        dsimp only [E, XB]; rw [min_eq_right hs.1.le]
        exact (pricingRatio_eq_exp_projectedBrownian M W hθ t₀ s ω).symm
      rw [indicator_of_mem hs, predictableLeftSample_eq_of_continuous hcXB s,
        indicator_of_mem (show ((s : ℝ), XB s ω) ∈ V from ⟨hsH, trivial⟩)]
      simp only [hs.1, hs.2, ↓reduceIte, mul_one, optimalDiscountedDiff_def, hZpred s hs.1.le,
        hsT, pricingRatio_pos, and_self]
      rw [(hΦ_dv (s : ℝ) (XB s ω) hsH).deriv, hEs,
        (hF_dz (s : ℝ) (pricingRatio M W t₀ s ω) hsH (pricingRatio_pos M W t₀ s ω)).deriv]
      dsimp only [β]; ring
    · rw [indicator_of_notMem hs]; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with hle | hgt
      · split_ifs with h1
        · simp only [optimalDiscountedDiff_def, not_lt.mpr hle, false_and, ↓reduceIte]
        · rfl
      · simp only [not_le.mpr hgt, ↓reduceIte]
  have hH_ito_loc : LocallyBrownianIntegrable ℱ P H_ito := by
    have hΦv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun w ↦ Φ (p.1, w)) p.2) V :=
      (contDiffOn_partial_snd_open hV hΦ_cd).continuousOn
    have hH_pred : IsStronglyPredictable ℱ H_ito := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have h1 : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
          V.indicator (fun q : ℝ × ℝ ↦ deriv (fun w ↦ Φ (q.1, w)) q.2)
            ((p.1 : ℝ), predictableLeftSample XB p.1 p.2)) :=
        ((measurable_indicator_open_cont_or hV hΦv_cont).comp
          ((isStronglyPredictable_coe_time_or ℱ).measurable.prodMk
            (isStronglyPredictable_predictableLeftSample fun t ↦
              (hXB_ad t).stronglyMeasurable).measurable)).stronglyMeasurable
      have hrew : Function.uncurry H_ito = (Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω)).indicator
          (fun p : ℝ≥0 × Ω ↦ V.indicator (fun q : ℝ × ℝ ↦ deriv (fun w ↦ Φ (q.1, w)) q.2)
            ((p.1 : ℝ), predictableLeftSample XB p.1 p.2)) := by
        ext ⟨s, ω⟩; simp only [Function.uncurry, H_ito]
        by_cases hs : s ∈ Ioc t₀ T₁
        · have hmem : (s, ω) ∈ Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω) := ⟨hs, trivial⟩
          simp only [indicator_of_mem hs, indicator_of_mem hmem, hs.1, ↓reduceIte, mul_one]
        · have hnot : (s, ω) ∉ Ioc t₀ T₁ ×ˢ (Set.univ : Set Ω) := fun h ↦ hs h.1
          rw [indicator_of_notMem hs, indicator_of_notMem hnot]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry H_ito)
      rw [hrew]; exact h1.indicator (measurableSet_predictable_Ioc_prod t₀ T₁ MeasurableSet.univ)
    refine ⟨hH_pred, ?_⟩
    filter_upwards [hψ₁_loc.ae_memLp, hH_ito_eq] with ω hmem heq S
    exact (hmem S).ae_eq (.of_forall fun s ↦ (heq s).symm)
  have hcongr := hB.localItoIntegral_congr_indist hcB hH_ito_loc hψ₁_pred
    fun _ ↦ hH_ito_eq.mono fun _ hω ↦ .of_forall hω
  have hzero_le : ∀ᵐ ω ∂P, ∀ s ≤ t₀, hB.localItoIntegral ψ₁ s ω = 0 := by
    have hcut_eq : (fun (s : ℝ≥0) (ω : Ω) ↦
        if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then ψ₁ s ω else 0) = 0 := by
      ext s ω; simp only [ψ₁, Pi.zero_apply, WithTop.coe_le_coe]
      by_cases h1 : s ≤ t₀
      · simp only [h1, h1.trans ht₀T₁, ↓reduceIte, optimalDiscountedDiff_def, not_lt.mpr h1,
          false_and]
      · simp only [h1, ↓reduceIte]
    filter_upwards [hB.stoppedProcess_localItoIntegral_indist hcB hψ₁_loc
        (isStoppingTime_const ℱ t₀), hB.localItoIntegral_zero_indist hcB] with ω hst h0 s hs
    have h1 := hst s
    rw [hcut_eq, stoppedProcess_eq_of_le (τ := fun _ ↦ (t₀ : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr hs)] at h1
    exact h1.trans (h0 s)
  refine ⟨hψ₁_loc, ?_, hzero_le⟩
  filter_upwards [hito, hcongr] with ω hitoω hcgω s hs
  have hpt := hitoω s hs.1 hs.2
  have hEs : E ((s : ℝ), XB s ω) = pricingRatio M W t₀ s ω := by
    dsimp only [E, XB]; rw [min_eq_right hs.1]
    exact (pricingRatio_eq_exp_projectedBrownian M W hθ t₀ s ω).symm
  have hEt0 : E ((t₀ : ℝ), XB t₀ ω) = 1 := by simp [E, XB]
  have hΦs : Φ ((s : ℝ), XB s ω) = pricingRatio M W t₀ s ω *
      dualExpectation M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) := by
    dsimp only [Φ, F]; rw [hEs]
  have hΦt0 : Φ ((t₀ : ℝ), XB t₀ ω) = x := by
    dsimp only [Φ, F]; rw [hEt0, one_mul, mul_one]
    exact dualExpectation_dualMultiplier M hU hInada hPoly hθ ht₀' hx
  have hdrift0 : ∫ u in Ioc t₀ s, (deriv (fun r ↦ Φ (r, XB u ω)) (u : ℝ) +
      deriv (fun w ↦ Φ ((u : ℝ), w)) (XB u ω) * (0 : ℝ) +
      (1 / 2) * deriv (fun w ↦ deriv (fun w' ↦ Φ ((u : ℝ), w')) w) (XB u ω) *
        (if t₀ < u then (1 : ℝ) else 0) ^ 2) ∂nnvolume = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_, integral_zero]
    simp only [hu.1, ↓reduceIte, one_pow, mul_one, mul_zero, add_zero]
    exact hΦ_drift (u : ℝ) (XB u ω) (hT ▸ (by exact_mod_cast (hu.2.trans hs.2).trans_lt hT₁T))
  rw [hΦs, hΦt0, hdrift0, add_zero] at hpt
  exact hpt.trans (hcgω s)

/-- The optimal discounted diffusion integrand `optimalDiscountedDiff M U W t₀ T x` is
`BrownianIntegrable ℱ P` on every finite horizon (with total `L²` energy bounded by
`4 𝔼[(N_T - x)²]`). -/
theorem brownianIntegrable_optimalDiscountedDiff (M : BlackScholesMarket d)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hθ : M.marketPriceOfRisk ≠ 0) {U : ℝ → EReal} {L : ℝ}
    (hU : IsAdmissibleUtility U L) (hInada : HasEnvelopeInada U L)
    (hPoly : HasPolynomialDualGrowth U L) {t₀ T : ℝ≥0} (hT : (T : ℝ) = M.horizon)
    (ht₀ : t₀ < T) {x : ℝ} (hx : x ∈ discountedDom L M (t₀ : ℝ)) :
    BrownianIntegrable ℱ P (optimalDiscountedDiff M U W t₀ T x) := by
  classical
  have := hW.isProbabilityMeasure
  let hB := isFilteredPreBrownianReal_projectedBrownian M hW hθ
  have hcB := ae_continuous_projectedBrownian M hc
  have ht₀' : (t₀ : ℝ) < M.horizon := hT ▸ (by exact_mod_cast ht₀)
  set y₀ : ℝ := dualMultiplier M U (t₀ : ℝ) x
  have hy₀ : 0 < y₀ := dualMultiplier_pos M hU hInada hPoly hθ ht₀' hx
  let ψ := optimalDiscountedDiff M U W t₀ T x
  have hψ_pred : IsStronglyPredictable ℱ ψ :=
    isStronglyPredictable_optimalDiscountedDiff M hW hθ hU hInada hPoly hT ht₀ hx
  let FT (ω : Ω) : ℝ := pricingRatio M W t₀ T ω * conjPoint U (y₀ * pricingRatio M W t₀ T ω) - x
  have hFT_L2 : MemLp FT 2 P :=
    (memLp_two_pricingRatio_mul_conjPoint M hW hU hInada hPoly ht₀.le hy₀).sub (memLp_const x)
  set B_bound : ℝ≥0∞ := ENNReal.ofReal (4 * ∫ ω, (FT ω) ^ 2 ∂P)
  have hT₁_bound (T₁ : ℝ≥0) (ht₀T₁ : t₀ ≤ T₁) (hT₁T : T₁ < T) :
      ∫⁻ p, (Ioc 0 T₁ ×ˢ (Set.univ : Set Ω)).indicator (fun q : ℝ≥0 × Ω ↦ ‖ψ q.1 q.2‖ₑ ^ (2 : ℕ)) p
        ∂((timeMeasure T).prod P) ≤ B_bound := by
    let ψ₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ (T₁ : WithTop ℝ≥0) then ψ s ω else 0
    obtain ⟨hψ₁_loc, hito_Icc, hito_le⟩ :=
      optimalDiscounted_ito_on_Icc M hW hc hθ hU hInada hPoly hT ht₀T₁ hT₁T hx
    let M₁ (s : ℝ≥0) (ω : Ω) : ℝ :=
      if s ≤ t₀ then 0
      else if s ≤ T₁ then
        pricingRatio M W t₀ s ω * dualExpectation M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) - x
      else
        pricingRatio M W t₀ T₁ ω * dualExpectation M U (T₁ : ℝ) (y₀ * pricingRatio M W t₀ T₁ ω) - x
    have hM₁_ce_sub (s : ℝ≥0) (hts : t₀ ≤ s) (hsT : s < T) :
        (fun ω ↦ pricingRatio M W t₀ s ω *
          dualExpectation M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) - x) =ᵐ[P] P[FT | ℱ s] := by
      have hce := condExp_pricingRatio_mul_conjPoint M hW hθ hU hInada hPoly hT hts hsT hy₀
      filter_upwards [hce, condExp_sub
        (integrable_pricingRatio_mul_conjPoint M hW hU hInada hPoly ht₀.le hy₀)
        (integrable_const x) (ℱ s)] with ω h1 h2
      rw [show FT = (fun ω' ↦ pricingRatio M W t₀ T ω' *
          conjPoint U (y₀ * pricingRatio M W t₀ T ω')) - fun _ ↦ x from rfl]
      rw [h2, Pi.sub_apply, condExp_const (ℱ.le s) x, h1]
    have hM₁_ce (s : ℝ≥0) : M₁ s =ᵐ[P] P[P[FT | ℱ T₁] | ℱ s] := by
      by_cases h1 : s ≤ t₀
      · have h0 : P[FT | ℱ t₀] =ᵐ[P] 0 := by
          filter_upwards [hM₁_ce_sub t₀ le_rfl ht₀] with ω hω
          rw [← hω, pricingRatio_self, one_mul, mul_one,
            dualExpectation_dualMultiplier M hU hInada hPoly hθ ht₀' hx, sub_self]; rfl
        have hstep1 := condExp_condExp_of_le (ℱ.mono (h1.trans ht₀T₁)) (ℱ.le T₁) (f := FT) (μ := P)
        have hstep2 := condExp_condExp_of_le (ℱ.mono h1) (ℱ.le t₀) (f := FT) (μ := P)
        have hstep3 := condExp_congr_ae (m := ℱ s) h0
        filter_upwards [hstep1, hstep2, hstep3] with ω ha hb hc
        simp only [M₁, h1, ↓reduceIte]; rw [ha, ← hb, hc, condExp_zero]; rfl
      · by_cases h2 : s ≤ T₁
        · have hstep := condExp_condExp_of_le (ℱ.mono h2) (ℱ.le T₁) (f := FT) (μ := P)
          filter_upwards [hM₁_ce_sub s (le_of_not_ge h1) (h2.trans_lt hT₁T), hstep] with ω ha hb
          simp only [M₁, h1, h2, ↓reduceIte]; rw [hb, ← ha]
        · have hsm : StronglyMeasurable[ℱ s] (P[FT | ℱ T₁]) :=
            stronglyMeasurable_condExp.mono (ℱ.mono (le_of_not_ge h2))
          filter_upwards [hM₁_ce_sub T₁ ht₀T₁ hT₁T] with ω ha
          simp only [M₁, h1, h2, ↓reduceIte]; rw [condExp_of_stronglyMeasurable (ℱ.le s) hsm
            integrable_condExp, ← ha]
    have hM₁_sa : StronglyAdapted ℱ M₁ := fun s ↦ by
      have hsm_at (r : ℝ≥0) (htr : t₀ ≤ r) (hrT : r < T) :
          StronglyMeasurable[ℱ r] (fun ω ↦ pricingRatio M W t₀ r ω *
            dualExpectation M U (r : ℝ) (y₀ * pricingRatio M W t₀ r ω) - x) := by
        have hZ := measurable_pricingRatio_filtration M hW htr
        have hg_c : ContinuousOn (fun z : ℝ ↦ z * dualExpectation M U (r : ℝ) (y₀ * z) - x)
            (Set.Ioi 0) :=
          (continuousOn_id.mul ((contDiffOn_dualExpectation M hU hInada hPoly hθ
            (hT ▸ (by exact_mod_cast hrT))).continuousOn.comp
            (continuous_const.mul continuous_id).continuousOn fun _ hz ↦ mul_pos hy₀ hz)).sub
            continuousOn_const
        have hm := (measurable_indicator_open_cont_or isOpen_Ioi hg_c).comp hZ
        have heq : (fun ω ↦ pricingRatio M W t₀ r ω *
              dualExpectation M U (r : ℝ) (y₀ * pricingRatio M W t₀ r ω) - x) =
            ((Set.Ioi (0 : ℝ)).indicator
              (fun z : ℝ ↦ z * dualExpectation M U (r : ℝ) (y₀ * z) - x)) ∘
              pricingRatio M W t₀ r := by
          ext ω; dsimp only [Function.comp_apply]
          rw [indicator_of_mem (pricingRatio_pos M W t₀ r ω)]
        rw [heq]; exact hm.stronglyMeasurable
      by_cases h1 : s ≤ t₀
      · simp only [M₁, h1, ↓reduceIte]; exact stronglyMeasurable_const
      · by_cases h2 : s ≤ T₁
        · simp only [M₁, h1, h2, ↓reduceIte]; exact hsm_at s (le_of_not_ge h1) (h2.trans_lt hT₁T)
        · simp only [M₁, h1, h2, ↓reduceIte]
          exact (hsm_at T₁ ht₀T₁ hT₁T).mono (ℱ.mono (le_of_not_ge h2))
    have hM₁_mart : Martingale M₁ ℱ P := ⟨hM₁_sa, fun i j hij ↦
      (condExp_congr_ae (hM₁_ce j)).trans
        (((martingale_condExp (P[FT | ℱ T₁]) ℱ P).2 i j hij).trans (hM₁_ce i).symm)⟩
    have hM₁_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ M₁ s ω) := by
      have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * dualExpectation M U p.1 (y₀ * p.2) - x)
          (Set.Iio M.horizon ×ˢ Set.Ioi 0) :=
        (continuousOn_snd.mul
          ((contDiffOn_joint_dualExpectation M hU hInada hPoly hθ).continuousOn.comp
            (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
            (fun p (hp : p ∈ Set.Iio M.horizon ×ˢ Set.Ioi 0) ↦ ⟨hp.1, mul_pos hy₀ hp.2⟩))).sub
          continuousOn_const
      filter_upwards [ae_continuous_pricingRatio M hc t₀] with ω hcZ
      have hmid : ContinuousOn (fun s : ℝ≥0 ↦ pricingRatio M W t₀ s ω *
          dualExpectation M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) - x) (Set.Iic T₁) :=
        hF_cont.comp (NNReal.continuous_coe.prodMk hcZ).continuousOn fun s hs ↦
          ⟨hT ▸ (by exact_mod_cast hs.trans_lt hT₁T), pricingRatio_pos M W t₀ s ω⟩
      have hright_c : Continuous (fun s : ℝ≥0 ↦ if s ≤ T₁ then
          pricingRatio M W t₀ s ω * dualExpectation M U (s : ℝ) (y₀ * pricingRatio M W t₀ s ω) - x
          else pricingRatio M W t₀ T₁ ω *
            dualExpectation M U (T₁ : ℝ) (y₀ * pricingRatio M W t₀ T₁ ω) - x) :=
        continuous_if_le continuous_id continuous_const hmid continuousOn_const
          fun s hs ↦ by rw [hs]
      exact continuous_if_le continuous_id continuous_const continuousOn_const hright_c.continuousOn
        fun s hs ↦ by
          simp only [hs, ht₀T₁, ↓reduceIte, pricingRatio_self, one_mul, mul_one, y₀,
            dualExpectation_dualMultiplier M hU hInada hPoly hθ ht₀' hx, sub_self]
    have hM₁T₁_ce : M₁ T₁ =ᵐ[P] P[FT | ℱ T₁] := by
      filter_upwards [hM₁_ce T₁] with ω hω
      rw [hω, condExp_of_stronglyMeasurable (ℱ.le T₁) stronglyMeasurable_condExp integrable_condExp]
    have hM₁T₁_L2 : MemLp (M₁ T₁) 2 P := (hFT_L2.condExp one_le_two).ae_eq hM₁T₁_ce.symm
    have hM₁T₁_sq_le : ∫ ω, (M₁ T₁ ω) ^ 2 ∂P ≤ ∫ ω, (FT ω) ^ 2 ∂P := by
      have heLp_sq (f : Ω → ℝ) (hf : MemLp f 2 P) :
          eLpNorm f 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂P) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hf.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          show (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (f x ^ 2) from by
            ext ω; rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]]
        exact (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)).symm
      have hle : eLpNorm (M₁ T₁) 2 P ^ (2 : ℝ) ≤ eLpNorm FT 2 P ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow
          ((eLpNorm_congr_ae hM₁T₁_ce).le.trans (eLpNorm_condExp_le_eLpNorm FT one_le_two))
          (by norm_num)
      rw [heLp_sq (M₁ T₁) hM₁T₁_L2, heLp_sq FT hFT_L2] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hle
    have hito_eq_M₁ : ∀ᵐ ω ∂P, ∀ s ≤ T₁, hB.localItoIntegral ψ₁ s ω = M₁ s ω := by
      filter_upwards [hito_Icc, hito_le] with ω h1 h2 s hs
      by_cases hst : s ≤ t₀
      · simp only [M₁, hst, ↓reduceIte]; exact h2 s hst
      · simp only [M₁, hst, hs, ↓reduceIte]; exact (h1 s ⟨le_of_not_ge hst, hs⟩).symm
    obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hψ₁_loc.exists_isLocalizingSequence_brownianIntegrable
    let ψn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then ψ₁ s ω else 0
    have hstep (n : ℕ) :
        ∫⁻ p, ‖ψn n p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T₁).prod P) ≤ B_bound := by
      have hbi := hτ_bi n
      have hsq_eq : ∫ p, (ψn n p.1 p.2) ^ 2 ∂((timeMeasure T₁).prod P) =
          ∫ ω, (stoppedProcess (hB.localItoIntegral ψ₁) (τ n) T₁ ω) ^ 2 ∂P := by
        rw [← hB.integral_sq_itoIntegral hcB hbi T₁]
        exact integral_congr_ae
          (((hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcB hψ₁_loc
            (hτ_loc.isStoppingTime n) hbi).ae_eq_eval T₁).symm.mono fun _ hω ↦ by
            dsimp only; rw [hω])
      have hsup_L2 := hM₁_mart.memLp_sSup_abs_Icc hM₁_cont T₁ hM₁T₁_L2
      have hstop_le : ∀ᵐ ω ∂P, (stoppedProcess (hB.localItoIntegral ψ₁) (τ n) T₁ ω) ^ 2 ≤
          (sSup ((fun t ↦ |M₁ t ω|) '' Set.Icc 0 T₁)) ^ 2 := by
        filter_upwards [hito_eq_M₁, hM₁_cont] with ω hω hcM
        have hbdd : BddAbove ((fun t ↦ |M₁ t ω|) '' Set.Icc 0 T₁) :=
          (isCompact_Icc.image hcM.abs).bddAbove
        have hpt : |stoppedProcess (hB.localItoIntegral ψ₁) (τ n) T₁ ω| ≤
            sSup ((fun t ↦ |M₁ t ω|) '' Set.Icc 0 T₁) := by
          cases hτ : τ n ω with
          | top =>
            rw [stoppedProcess_eq_of_le (hτ ▸ le_top), hω T₁ le_rfl]
            exact le_csSup hbdd ⟨T₁, ⟨zero_le, le_rfl⟩, rfl⟩
          | coe u =>
            rcases le_total T₁ u with hTu | huT
            · rw [stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr hTu), hω T₁ le_rfl]
              exact le_csSup hbdd ⟨T₁, ⟨zero_le, le_rfl⟩, rfl⟩
            · rw [stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr huT), hτ]
              change |hB.localItoIntegral ψ₁ u ω| ≤ _
              rw [hω u huT]; exact le_csSup hbdd ⟨u, ⟨zero_le, huT⟩, rfl⟩
        rw [← sq_abs (stoppedProcess (hB.localItoIntegral ψ₁) (τ n) T₁ ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      have hstop_int : Integrable (fun ω ↦ (stoppedProcess (hB.localItoIntegral ψ₁) (τ n) T₁ ω) ^ 2)
          P := ((hB.memLp_itoIntegral hcB hbi T₁).ae_eq
        ((hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcB hψ₁_loc
          (hτ_loc.isStoppingTime n) hbi).ae_eq_eval T₁).symm).integrable_sq
      have hreal_le : ∫ p, (ψn n p.1 p.2) ^ 2 ∂((timeMeasure T₁).prod P) ≤
          4 * ∫ ω, (FT ω) ^ 2 ∂P := by
        rw [hsq_eq]
        exact (integral_mono_ae hstop_int hsup_L2.integrable_sq hstop_le).trans
          ((hM₁_mart.integral_sq_sSup_abs_Icc_le hM₁_cont T₁ hM₁T₁_L2).trans (by linarith))
      have hint_p : Integrable (fun p : ℝ≥0 × Ω ↦ (ψn n p.1 p.2) ^ 2) ((timeMeasure T₁).prod P) :=
        (hbi.memLp_timeMeasure T₁).integrable_sq
      have hrew : (fun p : ℝ≥0 × Ω ↦ ‖ψn n p.1 p.2‖ₑ ^ (2 : ℕ)) =
          fun p ↦ ENNReal.ofReal ((ψn n p.1 p.2) ^ 2) := by
        ext p; rw [← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hT₁_le : ∫⁻ p, ‖ψ₁ p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T₁).prod P) ≤ B_bound := by
      have hlim : ∀ᵐ p ∂((timeMeasure T₁).prod P),
          Tendsto (fun n ↦ ‖ψn n p.1 p.2‖ₑ ^ (2 : ℕ)) atTop (𝓝 (‖ψ₁ p.1 p.2‖ₑ ^ (2 : ℕ))) := by
        have hnull : ((timeMeasure T₁).prod P)
            (Set.univ ×ˢ {ω | ¬ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)}) = 0 := by
          rw [Measure.prod_prod, ae_iff.mp hτ_loc.tendsto_top, mul_zero]
        filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hp
        have htop : Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := by
          by_contra hnc; exact hp ⟨trivial, hnc⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top s))] with n hn
        simp only [ψn, hn.le, ↓reduceIte]
      have hmeas (n : ℕ) : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖ψn n p.1 p.2‖ₑ ^ (2 : ℕ))
          ((timeMeasure T₁).prod P) :=
        (((hτ_bi n).isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
          |>.eNorm.pow_const (2 : ℕ))
      calc ∫⁻ p, ‖ψ₁ p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T₁).prod P)
          = ∫⁻ p, liminf (fun n ↦ ‖ψn n p.1 p.2‖ₑ ^ (2 : ℕ)) atTop ∂((timeMeasure T₁).prod P) :=
            lintegral_congr_ae (hlim.mono fun _ h ↦ h.liminf_eq.symm)
        _ ≤ liminf (fun n ↦ ∫⁻ p, ‖ψn n p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T₁).prod P)) atTop :=
            lintegral_liminf_le' hmeas
        _ ≤ liminf (fun _ : ℕ ↦ B_bound) atTop := liminf_le_liminf (.of_forall hstep)
        _ = B_bound := liminf_const B_bound
    have hprod_res : (timeMeasure T₁).prod P =
        ((timeMeasure T).prod P).restrict (Ioc 0 T₁ ×ˢ Set.univ) := by
      rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_def, timeMeasure_def,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hT₁T.le)]
    rw [lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), ← hprod_res]
    refine (lintegral_mono_ae ?_).trans hT₁_le
    have hnull : ((timeMeasure T₁).prod P) ((Ioc 0 T₁)ᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hp
    have hs : s ∈ Ioc 0 T₁ := by simpa using hp
    simp only [ψ₁, WithTop.coe_le_coe, hs.2, ↓reduceIte]
    exact le_rfl
  let Tk (k : ℕ) : ℝ≥0 := t₀ + ((k : ℝ≥0) / ((k : ℝ≥0) + 1)) * (T - t₀)
  have hTk_mem (k : ℕ) : t₀ ≤ Tk k ∧ Tk k < T := by
    refine ⟨le_self_add, ?_⟩
    have hlt1 : (k : ℝ≥0) / ((k : ℝ≥0) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_one _)
    have hpos : (0 : ℝ≥0) < T - t₀ := tsub_pos_of_lt ht₀
    calc t₀ + ((k : ℝ≥0) / ((k : ℝ≥0) + 1)) * (T - t₀)
        < t₀ + 1 * (T - t₀) := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hlt1 hpos)
      _ = T := by rw [one_mul, add_tsub_cancel_of_le ht₀.le]
  have hTk_lim : Tendsto Tk atTop (𝓝 T) := by
    have hrat : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      calc (1 : ℝ) - 1 / ((k : ℝ) + 1) = ((k : ℝ) + 1 - 1) / ((k : ℝ) + 1) := by field_simp
        _ = (k : ℝ) / ((k : ℝ) + 1) := by ring
    rw [← NNReal.tendsto_coe]
    have hcoe : (fun k : ℕ ↦ (Tk k : ℝ)) =
        fun k : ℕ ↦ (t₀ : ℝ) + ((k : ℝ) / ((k : ℝ) + 1)) * ((T : ℝ) - (t₀ : ℝ)) := by
      ext k; simp [Tk, NNReal.coe_sub ht₀.le]
    rw [hcoe]
    have hlim : Tendsto (fun k : ℕ ↦ (t₀ : ℝ) + ((k : ℝ) / ((k : ℝ) + 1)) * ((T : ℝ) - (t₀ : ℝ)))
        atTop (𝓝 ((t₀ : ℝ) + 1 * ((T : ℝ) - (t₀ : ℝ)))) :=
      tendsto_const_nhds.add (hrat.mul tendsto_const_nhds)
    simpa only [one_mul, add_sub_cancel] using hlim
  have hT_lint : ∫⁻ p, ‖ψ p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T).prod P) ≤ B_bound := by
    let fk (k : ℕ) (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
      (Ioc 0 (Tk k) ×ˢ (Set.univ : Set Ω)).indicator (fun q ↦ ‖ψ q.1 q.2‖ₑ ^ (2 : ℕ)) p
    have hfk_lim : ∀ᵐ p ∂((timeMeasure T).prod P),
        Tendsto (fun k ↦ fk k p) atTop (𝓝 (‖ψ p.1 p.2‖ₑ ^ (2 : ℕ))) := by
      have hnull : ((timeMeasure T).prod P) ((Ioc 0 T)ᶜ ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          compl_inter_self, measure_empty, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hp
      have hs : s ∈ Ioc 0 T := by simpa using hp
      rcases lt_or_eq_of_le hs.2 with hlt | hsT
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hTk_lim.eventually (Ioi_mem_nhds hlt)] with k hk
        dsimp only [fk]
        exact (indicator_of_mem (show (s, ω) ∈ Ioc 0 (Tk k) ×ˢ (Set.univ : Set Ω) from
          ⟨⟨hs.1, hk.le⟩, trivial⟩) (fun q : ℝ≥0 × Ω ↦ ‖ψ q.1 q.2‖ₑ ^ (2 : ℕ))).symm
      · refine tendsto_const_nhds.congr fun k ↦ ?_
        dsimp only [fk]
        rw [hsT, indicator_of_notMem (fun (h : (T, ω) ∈ Ioc 0 (Tk k) ×ˢ (Set.univ : Set Ω)) ↦
          (hTk_mem k).2.not_ge h.1.2)]
        simp [ψ, optimalDiscountedDiff_def]
    have hfk_m (k : ℕ) : AEMeasurable (fk k) ((timeMeasure T).prod P) :=
      (((hψ_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable.eNorm.pow_const
        (2 : ℕ)).indicator (measurableSet_Ioc.prod MeasurableSet.univ))
    calc ∫⁻ p, ‖ψ p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T).prod P)
        = ∫⁻ p, liminf (fun k ↦ fk k p) atTop ∂((timeMeasure T).prod P) :=
          lintegral_congr_ae (hfk_lim.mono fun _ h ↦ h.liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ p, fk k p ∂((timeMeasure T).prod P)) atTop :=
          lintegral_liminf_le' hfk_m
      _ ≤ liminf (fun _ : ℕ ↦ B_bound) atTop :=
          liminf_le_liminf (.of_forall fun k ↦ hT₁_bound (Tk k) (hTk_mem k).1 (hTk_mem k).2)
      _ = B_bound := liminf_const B_bound
  refine ⟨hψ_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hsm : AEStronglyMeasurable (Function.uncurry ψ) ((timeMeasure S).prod P) :=
    (hψ_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  change eLpNorm (Function.uncurry ψ) 2 ((timeMeasure S).prod P) < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hle_T : ∫⁻ p, ‖Function.uncurry ψ p‖ₑ ^ (2 : ℕ) ∂((timeMeasure S).prod P) ≤
      ∫⁻ p, ‖ψ p.1 p.2‖ₑ ^ (2 : ℕ) ∂((timeMeasure T).prod P) := by
    have hsupp : (fun p : ℝ≥0 × Ω ↦ ‖ψ p.1 p.2‖ₑ ^ (2 : ℕ)) =
        (Ioc 0 T ×ˢ Set.univ).indicator (fun p : ℝ≥0 × Ω ↦ ‖ψ p.1 p.2‖ₑ ^ (2 : ℕ)) := by
      ext ⟨s, ω⟩; by_cases hs : s ∈ Ioc 0 T
      · rw [indicator_of_mem (show (s, ω) ∈ Ioc 0 T ×ˢ (Set.univ : Set Ω) from ⟨hs, trivial⟩)]
      · rw [indicator_of_notMem (fun (h : (s, ω) ∈ Ioc 0 T ×ˢ (Set.univ : Set Ω)) ↦ hs h.1)]
        have h0 : ψ s ω = 0 := by
          simp only [ψ, optimalDiscountedDiff_def]
          have hnot : ¬ (t₀ < s ∧ s < T ∧ 0 < predictablePricingRatio M W t₀ s ω) := fun h ↦
            hs ⟨zero_le.trans_lt h.1, h.2.1.le⟩
          simp only [hnot, ↓reduceIte]
        simp [h0]
    rw [show (fun p : ℝ≥0 × Ω ↦ ‖Function.uncurry ψ p‖ₑ ^ (2 : ℕ)) =
        fun p ↦ ‖ψ p.1 p.2‖ₑ ^ (2 : ℕ) from rfl, hsupp,
      lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine lintegral_mono' ?_ le_rfl
    rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ,
      timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_self]
    exact Measure.prod_mono (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
  exact (hle_T.trans hT_lint).trans_lt ENNReal.ofReal_lt_top |>.ne

attribute [nolint defsWithUnderscore] predictablePricingRatio optimalDiscountedDiff

end Papers.arxiv_2604_14924
