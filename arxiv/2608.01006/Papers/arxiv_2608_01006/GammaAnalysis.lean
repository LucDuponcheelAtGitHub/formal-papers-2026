module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Roy D. Yates, Marian
   Codreanu, Hamid R. Sadjadpour, "Age Dispersion and Higher-Order AoI in Status Update
   Systems", arXiv:2608.01006 (v1), https://arxiv.org/abs/2608.01006. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01006.MG11Preemption
public import TauCeti.Probability.Distributions.Gamma.Basic
public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.MonotoneHazard

import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Hazard
import TauCeti.Probability.Distributions.Gamma.PDF
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone

/-!
# Gamma Service-Time Analysis, Hazard-Rate Trichotomy, and Monotonicity Boundary Analysis

Specializes the M/G/1/1 probabilistic-preemption formulas of
`Papers.arxiv_2608_01006.MG11Preemption` to Gamma service-time laws
`TauCeti.Probability.gammaMeasure κ β` (Section IV of arXiv:2608.01006v1), under standard Lean
axioms: Gamma PDF and moments (`gammaPDFReal_eq_of_pos`, `integral_id_gammaMeasure_eq`,
`inv_integral_id_gammaMeasure_eq`, `variance_id_gammaMeasure_eq`), Laplace transforms, the
Barlow--Marshall--Proschan hazard-rate trichotomy (`IsDFR`/`IsIFR`), preemptive vs. non-preemptive
trichotomy, $\theta$- and $\lambda$-monotonicity, Section IV monotonicity boundary analyses and
sharp thresholds, Fig. 4(a)/5(a) theorems, and exact numerical benchmarks from Figs. 4--6.

## Source correspondence

* Section IV (`Age_Dispersion.tex:498-760`), Gamma PDF/moments (`Age_Dispersion.tex:641-646`),
  Figs. 4–6 (`Age_Dispersion.tex:503-628, 750-759`), hazard-rate trichotomy
  (`Age_Dispersion.tex:662-664`), preemptive vs. non-preemptive comparison
  (`Age_Dispersion.tex:725-745`).

## Formalization notes

Two qualitative monotonicity remarks in Section IV of `Age_Dispersion.tex` (`arXiv:2608.01006v1`)
have sharp boundary thresholds when evaluated on the full positive half-line; both counterexamples
and sharp repairs are proved here under standard Lean axioms:

1. For $\mathrm{Gamma}(\kappa, \kappa\mu)$ with $\kappa > 1$ and $\mu > 0$
   (`Age_Dispersion.tex:743-745`), $\overline{D}_{\mathrm{P}}(\lambda)$ is not monotone
   increasing on $(0, \infty)$ (`not_monotoneOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`,
   `mg11PreemptiveDispersion_gamma_two_two_counterexample`): it is strictly decreasing on
   $(0, \kappa\mu/(\kappa - 1)]$
   (`strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_Ioc_of_one_lt`),
   attains its unique global minimum at $\lambda^\star = \kappa\mu/(\kappa - 1)$
   (`isMinOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`), and is strictly increasing on
   $[\kappa\mu/(\kappa - 1), \infty)$
   (`strictMonoOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt`).
2. For $\mathrm{Gamma}(2, 2)$ at $\lambda = 2$ (`Age_Dispersion.tex:663`),
   $\Delta(\theta) + \alpha\overline{D}(\theta)$ is not monotone increasing on $(0, 1]$ whenever
   $0 \le \alpha < 1$ (`not_monotoneOn_mg11WeightedObjective_gamma_two_two_of_lt_one`,
   `not_monotoneOn_mg11WeightedObjective_gamma_two_two_zero`), and is strictly increasing on
   $(0, \infty)$ whenever $\alpha \ge 1$
   (`strictMonoOn_mg11WeightedObjective_gamma_two_two_of_one_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace Papers.arxiv_2608_01006

/-! ### Section 1: Gamma Service-Time Moments and Laplace Transform -/

/-- For $t > 0$, `gammaPDFReal κ β t = (β ^ κ / Γ(κ)) * t ^ (κ - 1) * exp (-β * t)`. -/
theorem gammaPDFReal_eq_of_pos (κ β : ℝ) {t : ℝ} (ht : 0 < t) :
    gammaPDFReal κ β t = (β ^ κ / Real.Gamma κ) * t ^ (κ - 1) * Real.exp (-β * t) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, neg_mul]

/-- The mean service time of `gammaMeasure κ β` ($\kappa, \beta > 0$) is $\kappa / \beta$. -/
theorem integral_id_gammaMeasure_eq {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    ∫ t, t ∂gammaMeasure κ β = κ / β :=
  TauCeti.Probability.integral_id_gammaMeasure hκ hβ

/-- The service rate $\mu = 1 / \mathbb{E}[S]$ of `gammaMeasure κ β` equals $\beta / \kappa$. -/
theorem inv_integral_id_gammaMeasure_eq {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    (∫ t, t ∂gammaMeasure κ β)⁻¹ = β / κ := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hκ hβ, inv_div]

/-- The variance of `gammaMeasure κ β` ($\kappa, \beta > 0$) is $\kappa / \beta^2$. -/
theorem variance_id_gammaMeasure_eq {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    variance id (gammaMeasure κ β) = κ / β ^ 2 :=
  TauCeti.Probability.variance_id_gammaMeasure hκ hβ

/-- Laplace transform of `gammaMeasure κ β` ($s > -\beta$): $L_S(s) = (1 + s / \beta)^{-\kappa}$. -/
theorem serviceLaplace_gammaMeasure {κ β s : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hs : -β < s) :
    serviceLaplace (gammaMeasure κ β) s = (1 + s / β) ^ (-κ) := by
  rw [serviceLaplace_eq_mgf, TauCeti.Probability.mgf_id_gammaMeasure hκ hβ (by linarith)]; ring_nf

/-- Ratio form of the Gamma Laplace transform: $L_S(s) = (\beta / (\beta + s))^\kappa$. -/
theorem serviceLaplace_gammaMeasure_eq_div_rpow {κ β s : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hs : -β < s) :
    serviceLaplace (gammaMeasure κ β) s = (β / (β + s)) ^ κ := by
  have hbs : 0 < β + s := by linarith
  rw [serviceLaplace_gammaMeasure hκ hβ hs,
    show 1 + s / β = (β + s) / β by have := hβ.ne'; field_simp,
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- Weighted Laplace transform of `gammaMeasure κ β`:
$L'_S(s) = \frac{\kappa}{\beta + s}\left(\frac{\beta}{\beta + s}\right)^\kappa$. -/
theorem serviceWeightedLaplace_gammaMeasure {κ β s : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (hs : -β < s) :
    serviceWeightedLaplace (gammaMeasure κ β) s = (κ / (β + s)) * (β / (β + s)) ^ κ := by
  have hbs : 0 < β + s := by linarith
  rw [serviceWeightedLaplace_def,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hκ hβ]
  simp only [smul_eq_mul]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      β ^ κ / Real.Gamma κ * x ^ (κ - 1) * Real.exp (-(β * x)) * (x * Real.exp (-s * x)) =
        (β ^ κ / Real.Gamma κ) * (x ^ ((κ + 1) - 1) * Real.exp (-((β + s) * x))) := fun x hx ↦ by
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hpow : x ^ (κ - 1) * x = x ^ ((κ + 1) - 1) := by
      rw [Real.rpow_sub_one hx0, div_mul_cancel₀ _ hx0]; ring_nf
    have hexp : Real.exp (-(β * x)) * Real.exp (-s * x) = Real.exp (-((β + s) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hpow, ← hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hbs, Real.Gamma_add_one hκ.ne',
    one_div, Real.inv_rpow hbs.le, Real.rpow_add_one hbs.ne' κ, Real.div_rpow hβ.le hbs.le]
  have := (Real.Gamma_pos_of_pos hκ).ne'; have := (Real.rpow_pos_of_pos hbs κ).ne'
  have := hbs.ne'; field_simp

/-- The Laplace transform of `gammaMeasure κ β` has derivative $-(\kappa / \beta)$ at $s = 0$. -/
theorem hasDerivAt_serviceLaplace_gammaMeasure_zero {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    HasDerivAt (serviceLaplace (gammaMeasure κ β)) (-(κ / β)) 0 := by
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + s / β) (1 / β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const β).const_add 1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 + s / β) ^ (-κ)) (-(κ / β)) 0 := by
    convert hu.rpow_const (p := -κ) (Or.inl (by norm_num)) using 1; simp [div_eq_mul_inv]; ring
  exact hrpow.congr_of_eventuallyEq <|
    Filter.mem_of_superset (Ioi_mem_nhds (neg_neg_of_pos hβ)) fun _ hs ↦
      serviceLaplace_gammaMeasure hκ hβ hs

/-- Under `gammaMeasure κ β` ($\kappa, \beta > 0$), as $\theta \to 0$ ($\theta \ne 0$),
$\overline{D}(\theta) \to \overline{D}_{\mathrm{NP}}$. -/
theorem tendsto_mg11MeanInterdeparture_gammaMeasure_nhdsNE_zero
    {κ β lam : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hlam : lam ≠ 0) :
    Tendsto (fun theta ↦ mg11MeanInterdeparture (gammaMeasure κ β) lam theta)
      (𝓝[≠] 0) (𝓝 (mg11NonPreemptiveDispersion (gammaMeasure κ β) lam)) := by
  have _ := isProbabilityMeasure_gammaMeasure hκ hβ
  exact tendsto_mg11MeanInterdeparture_nhdsNE_zero (gammaMeasure κ β) hlam
    (by rw [TauCeti.Probability.integral_id_gammaMeasure hκ hβ]
        exact hasDerivAt_serviceLaplace_gammaMeasure_zero hκ hβ)

/-! ### Section 2: Canonical Gamma Hazard-Rate Trichotomy -/

private lemma survivalFun_gammaMeasure_pos {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    0 < survivalFun (gammaMeasure κ β) t := by
  rw [survivalFun_def]; exact sub_pos.mpr (TauCeti.Probability.cdf_gammaMeasure_lt_one hκ hβ t)

private lemma continuous_survivalFun_gammaMeasure {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    Continuous (survivalFun (gammaMeasure κ β)) := by
  rw [show survivalFun (gammaMeasure κ β) = fun t ↦ 1 - cdf (gammaMeasure κ β) t from
    funext (survivalFun_def _)]
  exact continuous_const.sub (TauCeti.Probability.continuous_cdf_gammaMeasure hκ hβ)

private lemma hasDerivAt_cdf_gammaMeasure {κ β t : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (cdf (gammaMeasure κ β)) (gammaPDFReal κ β t) t := by
  have _ := isProbabilityMeasure_gammaMeasure hκ hβ
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
    (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal κ β)
    (measurable_gammaPDFReal κ β).aemeasurable (ae_of_all _ (gammaPDFReal_nonneg hκ hβ))
    ((TauCeti.Probability.continuousOn_gammaPDFReal κ β).continuousAt (Ioi_mem_nhds ht))

/-- At $t > 0$, the canonical hazard rate of `gammaMeasure κ β` is
$f_S(t) / \overline{F}_S(t)$. -/
theorem hazardRate_gammaMeasure_eq {κ β t : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (ht : 0 < t) :
    hazardRate (gammaMeasure κ β) t =
      gammaPDFReal κ β t / survivalFun (gammaMeasure κ β) t :=
  hazardRate_eq_div_of_hasDerivAt (hasDerivAt_cdf_gammaMeasure hκ hβ ht)
    (survivalFun_gammaMeasure_pos hκ hβ t)

private lemma hazardRate_gammaMeasure_pos {κ β t : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (ht : 0 < t) :
    0 < hazardRate (gammaMeasure κ β) t := by
  rw [hazardRate_gammaMeasure_eq hκ hβ ht]
  exact div_pos (by rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
                    have := Real.Gamma_pos_of_pos hκ; positivity)
    (survivalFun_gammaMeasure_pos hκ hβ t)

private lemma inv_gammaPDFReal_mul_shift {κ β t u : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (ht : 0 < t) (hu : 0 < u) :
    (gammaPDFReal κ β t)⁻¹ * gammaPDFReal κ β (t + u) =
      (1 + u / t) ^ (κ - 1) * Real.exp (-(β * u)) := by
  have htu : 0 < t + u := by linarith
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg htu.le,
    show Real.exp (-(β * (t + u))) = Real.exp (-(β * t)) * Real.exp (-(β * u)) by
      rw [← Real.exp_add]; congr 1; ring,
    show (1 + u / t) ^ (κ - 1) = (t + u) ^ (κ - 1) / t ^ (κ - 1) by
      rw [← Real.div_rpow htu.le ht.le]; congr 1; have := ht.ne'; field_simp]
  have := (div_pos (Real.rpow_pos_of_pos hβ κ) (Real.Gamma_pos_of_pos hκ)).ne'
  have := (Real.exp_pos (-(β * t))).ne'; have := (Real.rpow_pos_of_pos ht (κ - 1)).ne'
  field_simp

private lemma integrableOn_inv_hazard_kernel {κ β t : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ (1 + u / t) ^ (κ - 1) * Real.exp (-(β * u))) (Ioi 0) :=
  ((((TauCeti.Probability.integrable_gammaPDFReal hκ hβ).comp_add_left t).const_mul _).integrableOn
    ).congr_fun (fun _ hu ↦ inv_gammaPDFReal_mul_shift hκ hβ ht (mem_Ioi.mp hu)) measurableSet_Ioi

/-- Reciprocal hazard-rate integral for `gammaMeasure κ β` (Barlow--Marshall--Proschan):
$(h(t))^{-1} = \int_0^\infty (1 + u / t)^{\kappa - 1} e^{-\beta u}\,\mathrm{d}u$. -/
theorem inv_hazardRate_gammaMeasure_eq_integral {κ β t : ℝ}
    (hκ : 0 < κ) (hβ : 0 < β) (ht : 0 < t) :
    (hazardRate (gammaMeasure κ β) t)⁻¹ =
      ∫ u in Ioi (0 : ℝ), (1 + u / t) ^ (κ - 1) * Real.exp (-(β * u)) := by
  have _ := isProbabilityMeasure_gammaMeasure hκ hβ
  rw [hazardRate_gammaMeasure_eq hκ hβ ht, inv_div, div_eq_inv_mul]
  have hS : survivalFun (gammaMeasure κ β) t = ∫ s in Ioi t, gammaPDFReal κ β s := by
    rw [survivalFun_eq_measureReal_Ioi,
      show (gammaMeasure κ β).real (Ioi t) = ∫ _ in Ioi t, (1 : ℝ) ∂gammaMeasure κ β by simp,
      ← integral_indicator measurableSet_Ioi, TauCeti.Probability.integral_gammaMeasure_eq hκ hβ,
      show (fun s ↦ gammaPDFReal κ β s • (Ioi t).indicator (fun _ ↦ (1 : ℝ)) s) =
        (Ioi t).indicator (gammaPDFReal κ β) by ext s; by_cases hs : s ∈ Ioi t <;> simp [hs],
      integral_indicator measurableSet_Ioi]
  have hshift : ∫ s in Ioi t, gammaPDFReal κ β s =
      ∫ u in Ioi (0 : ℝ), gammaPDFReal κ β (t + u) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (fun s ↦ (Ioi t).indicator (gammaPDFReal κ β) s) t]
    congr 1; ext u; by_cases hu : 0 < u <;> simp [mem_Ioi, hu, lt_add_iff_pos_right]
  rw [hS, hshift, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun _ hu ↦ inv_gammaPDFReal_mul_shift hκ hβ ht (mem_Ioi.mp hu))

private lemma setIntegral_Ioi_lt_of_lt {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ u ∈ Ioi (0 : ℝ), f u < g u) :
    ∫ u in Ioi (0 : ℝ), f u < ∫ u in Ioi (0 : ℝ), g u := by
  have hsub : 0 < ∫ u in Ioi (0 : ℝ), (g u - f u) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ sub_nonneg.mpr (hlt u hu).le)
      (hg.sub hf), inter_eq_right.mpr fun u hu ↦ (sub_pos.mpr (hlt u hu)).ne', Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hg hf] at hsub; linarith

/-- **Decreasing hazard rate ($\kappa < 1$)**: `hazardRate (gammaMeasure κ β)` is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_hazardRate_gammaMeasure_of_lt_one {κ β : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hβ : 0 < β) :
    StrictAntiOn (hazardRate (gammaMeasure κ β)) (Ioi 0) := by
  intro a ha b hb hab; rw [mem_Ioi] at ha hb
  rw [← inv_lt_inv₀ (hazardRate_gammaMeasure_pos hκ0 hβ ha) (hazardRate_gammaMeasure_pos hκ0 hβ hb),
    inv_hazardRate_gammaMeasure_eq_integral hκ0 hβ ha,
    inv_hazardRate_gammaMeasure_eq_integral hκ0 hβ hb]
  refine setIntegral_Ioi_lt_of_lt (integrableOn_inv_hazard_kernel hκ0 hβ ha)
    (integrableOn_inv_hazard_kernel hκ0 hβ hb) fun u hu ↦ by
      have hu' : 0 < u := hu
      exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg (by positivity)
        (by linarith [div_lt_div_of_pos_left hu' ha hab]) (by linarith)) (Real.exp_pos _)

/-- **Constant hazard rate ($\kappa = 1$)**: `hazardRate (gammaMeasure 1 β) t = β` for $t > 0$. -/
theorem hazardRate_gammaMeasure_one {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    hazardRate (gammaMeasure 1 β) t = β := by
  have hinv := inv_hazardRate_gammaMeasure_eq_integral one_pos hβ ht
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.exp (-(β * u))) (fun _ _ ↦ by simp),
    Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hβ, Real.Gamma_one, Real.rpow_one] at hinv
  exact inv_injective (by simpa using hinv)

/-- **Increasing hazard rate ($\kappa > 1$)**: `hazardRate (gammaMeasure κ β)` is strictly
increasing on $(0, \infty)$. -/
theorem strictMonoOn_hazardRate_gammaMeasure_of_one_lt {κ β : ℝ} (hκ1 : 1 < κ) (hβ : 0 < β) :
    StrictMonoOn (hazardRate (gammaMeasure κ β)) (Ioi 0) := by
  have hκ0 : 0 < κ := by linarith
  intro a ha b hb hab; rw [mem_Ioi] at ha hb
  rw [← inv_lt_inv₀ (hazardRate_gammaMeasure_pos hκ0 hβ hb) (hazardRate_gammaMeasure_pos hκ0 hβ ha),
    inv_hazardRate_gammaMeasure_eq_integral hκ0 hβ hb,
    inv_hazardRate_gammaMeasure_eq_integral hκ0 hβ ha]
  refine setIntegral_Ioi_lt_of_lt (integrableOn_inv_hazard_kernel hκ0 hβ hb)
    (integrableOn_inv_hazard_kernel hκ0 hβ ha) fun u hu ↦ by
      have hu' : 0 < u := hu
      exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (by positivity)
        (by linarith [div_lt_div_of_pos_left hu' ha hab]) (by linarith)) (Real.exp_pos _)

/-- For $0 < \kappa \le 1$ and $\beta > 0$, `gammaMeasure κ β` satisfies `IsDFR`. -/
theorem isDFR_gammaMeasure {κ β : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) :
    IsDFR (gammaMeasure κ β) := by
  rw [isDFR_iff_antitoneOn_hazard (fun t _ ↦ survivalFun_gammaMeasure_pos hκ0 hβ t)
    (continuous_survivalFun_gammaMeasure hκ0 hβ).continuousOn
    (fun t ht ↦ hasDerivAt_cdf_gammaMeasure hκ0 hβ ht)]
  intro a ha b hb hab; dsimp only
  rw [← hazardRate_gammaMeasure_eq hκ0 hβ ha, ← hazardRate_gammaMeasure_eq hκ0 hβ hb]
  rcases hκ1.eq_or_lt with rfl | hlt
  · rw [hazardRate_gammaMeasure_one hβ ha, hazardRate_gammaMeasure_one hβ hb]
  · exact (strictAntiOn_hazardRate_gammaMeasure_of_lt_one hκ0 hlt hβ).antitoneOn ha hb hab

/-- For $\kappa \ge 1$ and $\beta > 0$, `gammaMeasure κ β` satisfies `IsIFR`. -/
theorem isIFR_gammaMeasure {κ β : ℝ} (hκ1 : 1 ≤ κ) (hβ : 0 < β) :
    IsIFR (gammaMeasure κ β) := by
  have hκ0 : 0 < κ := by linarith
  rw [isIFR_iff_monotoneOn_hazard (continuous_survivalFun_gammaMeasure hκ0 hβ).continuousOn
    (fun t ht _ ↦ hasDerivAt_cdf_gammaMeasure hκ0 hβ ht)]
  intro a ha b hb hab; dsimp only
  rw [← hazardRate_gammaMeasure_eq hκ0 hβ ha.1, ← hazardRate_gammaMeasure_eq hκ0 hβ hb.1]
  rcases hκ1.eq_or_lt with rfl | hlt
  · rw [hazardRate_gammaMeasure_one hβ ha.1, hazardRate_gammaMeasure_one hβ hb.1]
  · exact (strictMonoOn_hazardRate_gammaMeasure_of_one_lt hlt hβ).monotoneOn ha.1 hb.1 hab

/-! ### Section 3: Preemptive vs. Non-Preemptive Trichotomy -/

private lemma exists_rpow_one_add_sub_one_of_pos (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ c ∈ Ioo 0 x, (1 + x) ^ κ - 1 = κ * x * (1 + c) ^ (κ - 1) := by
  have hderiv : ∀ t ∈ Icc 0 x,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ κ) (κ * (1 + t) ^ (κ - 1)) t := fun t ht ↦ by
    simpa using ((hasDerivAt_id' t).const_add 1).rpow_const (p := κ) (Or.inl (by linarith [ht.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + t) ^ κ)
    (fun t : ℝ ↦ κ * (1 + t) ^ (κ - 1)) hx
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  refine ⟨c, hc, ?_⟩
  simp only [add_zero, one_rpow, sub_zero, eq_div_iff hx.ne'] at hslope; linarith

/-- For $0 < \kappa < 1$ and $x > 0$, $(1 + x)^\kappa < 1 + \kappa x$. -/
theorem rpow_one_add_lt_one_add_mul_of_lt_one {κ x : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hx : 0 < x) :
    (1 + x) ^ κ < 1 + κ * x := by
  obtain ⟨c, hc, hEq⟩ := exists_rpow_one_add_sub_one_of_pos κ hx
  have hpow : (1 + c) ^ (κ - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hc.1]) (by linarith)
  linarith [mul_lt_mul_of_pos_left hpow (mul_pos hκ0 hx)]

/-- For $\kappa > 1$ and $x > 0$, $1 + \kappa x < (1 + x)^\kappa$. -/
theorem one_add_mul_lt_rpow_one_add_of_one_lt {κ x : ℝ} (hκ1 : 1 < κ) (hx : 0 < x) :
    1 + κ * x < (1 + x) ^ κ := by
  obtain ⟨c, hc, hEq⟩ := exists_rpow_one_add_sub_one_of_pos κ hx
  have hpow : 1 < (1 + c) ^ (κ - 1) := Real.one_lt_rpow (by linarith [hc.1]) (by linarith)
  linarith [mul_lt_mul_of_pos_left hpow (mul_pos (show 0 < κ by linarith) hx)]

/-- Non-preemptive age dispersion for `gammaMeasure κ (κ * μ)`: $1/\mu + 1/\lambda$. -/
theorem mg11NonPreemptiveDispersion_gammaMeasure {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (lam : ℝ) :
    mg11NonPreemptiveDispersion (gammaMeasure κ (κ * μ)) lam = 1 / μ + 1 / lam := by
  rw [mg11NonPreemptiveDispersion_def,
    TauCeti.Probability.integral_id_gammaMeasure hκ (mul_pos hκ hμ)]
  have := hκ.ne'; field_simp

/-- Closed form of $\overline{D}_{\mathrm{P}}$ for `gammaMeasure κ (κ * μ)`. -/
theorem mg11PreemptiveDispersion_gammaMeasure {κ μ lam : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hlam : 0 < lam) :
    mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam = (1 + lam / (κ * μ)) ^ κ / lam := by
  rw [mg11PreemptiveDispersion_def,
    serviceLaplace_gammaMeasure hκ (mul_pos hκ hμ) (by linarith [mul_pos hκ hμ]),
    Real.rpow_neg (by positivity)]; field_simp

/-- DHR ($\kappa < 1$): $\overline{D}_{\mathrm{P}} < \overline{D}_{\mathrm{NP}}$. -/
theorem mg11PreemptiveDispersion_lt_nonPreemptive_gammaMeasure {κ μ lam : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hμ : 0 < μ) (hlam : 0 < lam) :
    mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam <
      mg11NonPreemptiveDispersion (gammaMeasure κ (κ * μ)) lam := by
  rw [mg11PreemptiveDispersion_gammaMeasure hκ0 hμ hlam,
    mg11NonPreemptiveDispersion_gammaMeasure hκ0 hμ lam,
    show 1 / μ + 1 / lam = (1 + κ * (lam / (κ * μ))) / lam by
      have := hκ0.ne'; have := hμ.ne'; have := hlam.ne'; field_simp; ring]
  exact div_lt_div_of_pos_right
    (rpow_one_add_lt_one_add_mul_of_lt_one hκ0 hκ1 (div_pos hlam (mul_pos hκ0 hμ))) hlam

/-- For exponential service ($\kappa = 1$, $\mu > 0$), $L_S(\lambda) = \mu / (\mu + \lambda)$. -/
theorem serviceLaplace_gammaMeasure_one {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    serviceLaplace (gammaMeasure 1 μ) lam = μ / (μ + lam) := by
  rw [serviceLaplace_gammaMeasure_eq_div_rpow one_pos hμ (by linarith), Real.rpow_one]

/-- Constant hazard ($\kappa = 1$): $\overline{D}_{\mathrm{P}} = \overline{D}_{\mathrm{NP}}$. -/
theorem mg11PreemptiveDispersion_eq_nonPreemptive_gammaMeasure {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) :
    mg11PreemptiveDispersion (gammaMeasure 1 (1 * μ)) lam =
      mg11NonPreemptiveDispersion (gammaMeasure 1 (1 * μ)) lam := by
  rw [mg11PreemptiveDispersion_gammaMeasure one_pos hμ hlam,
    mg11NonPreemptiveDispersion_gammaMeasure one_pos hμ lam, Real.rpow_one]
  have := hμ.ne'; have := hlam.ne'; field_simp; ring

/-- For exponential service ($\kappa = 1$), $\overline{D}(\theta) = 1/\mu + 1/\lambda$. -/
theorem mg11MeanInterdeparture_gammaMeasure_one {μ lam theta : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (htheta : 0 < theta) :
    mg11MeanInterdeparture (gammaMeasure 1 μ) lam theta = 1 / μ + 1 / lam := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  rw [mg11MeanInterdeparture_def, serviceLaplace_gammaMeasure_one hμ hs]
  have := hμ.ne'; have := hlam.ne'; have := htheta.ne'; have := (add_pos hμ hs).ne'
  field_simp; ring

/-- IHR ($\kappa > 1$): $\overline{D}_{\mathrm{NP}} < \overline{D}_{\mathrm{P}}$. -/
theorem mg11NonPreemptiveDispersion_lt_preemptive_gammaMeasure {κ μ lam : ℝ}
    (hκ1 : 1 < κ) (hμ : 0 < μ) (hlam : 0 < lam) :
    mg11NonPreemptiveDispersion (gammaMeasure κ (κ * μ)) lam <
      mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam := by
  have hκ0 : 0 < κ := by linarith
  rw [mg11PreemptiveDispersion_gammaMeasure hκ0 hμ hlam,
    mg11NonPreemptiveDispersion_gammaMeasure hκ0 hμ lam,
    show 1 / μ + 1 / lam = (1 + κ * (lam / (κ * μ))) / lam by
      have := hκ0.ne'; have := hμ.ne'; have := hlam.ne'; field_simp; ring]
  exact div_lt_div_of_pos_right
    (one_add_mul_lt_rpow_one_add_of_one_lt hκ1 (div_pos hlam (mul_pos hκ0 hμ))) hlam

/-! ### Section 4: Preemption-Probability ($\theta$) Monotonicity and Boundary Analysis -/

/-- Closed form of $\overline{D}(\theta)$ for `gammaMeasure κ (κ * μ)`
($\kappa, \mu, \lambda, \theta > 0$):
$\overline{D}(\theta) =
  1/\lambda + ((1 + \lambda\theta/(\kappa\mu))^\kappa - 1)/(\lambda\theta)$. -/
theorem mg11MeanInterdeparture_gammaMeasure {κ μ lam theta : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hlam : 0 < lam) (htheta : 0 < theta) :
    mg11MeanInterdeparture (gammaMeasure κ (κ * μ)) lam theta =
      1 / lam + ((1 + lam * theta / (κ * μ)) ^ κ - 1) / (lam * theta) := by
  have hβ : 0 < κ * μ := mul_pos hκ hμ
  have hs : 0 < lam * theta := mul_pos hlam htheta
  rw [mg11MeanInterdeparture_def, serviceLaplace_gammaMeasure hκ hβ (by linarith),
    Real.rpow_neg (by positivity)]
  have := (Real.rpow_pos_of_pos (show 0 < 1 + lam * theta / (κ * μ) by positivity) κ).ne'
  have := hlam.ne'; have := htheta.ne'; field_simp; ring

private lemma hasDerivAt_rpow_num (κ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ ↦ κ * x * (1 + x) ^ (κ - 1) - (1 + x) ^ κ + 1)
      (κ * (κ - 1) * u * (1 + u) ^ (κ - 2)) u := by
  have hu1 : 1 + u ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (κ - 1)) ((κ - 1) * (1 + u) ^ (κ - 2)) u :=
    (((hasDerivAt_id' u).const_add 1).rpow_const (p := κ - 1) (Or.inl hu1)).congr_deriv
      (by rw [one_mul, show κ - 1 - 1 = κ - 2 by ring])
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ κ) (κ * (1 + u) ^ (κ - 1)) u :=
    (((hasDerivAt_id' u).const_add 1).rpow_const (p := κ) (Or.inl hu1)).congr_deriv (by ring)
  exact (((((hasDerivAt_id' u).const_mul κ).mul h1).sub h2).add_const 1).congr_deriv (by ring)

private lemma hasDerivAt_rpow_quot (κ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ κ - 1) / x)
      ((κ * u * (1 + u) ^ (κ - 1) - (1 + u) ^ κ + 1) / u ^ 2) u := by
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ κ - 1) (κ * (1 + u) ^ (κ - 1)) u :=
    ((((hasDerivAt_id' u).const_add 1).rpow_const (p := κ) (Or.inl (by linarith))).sub_const
      1).congr_deriv (by ring)
  exact (hnum.div (hasDerivAt_id' u) hu.ne').congr_deriv (by ring)

private lemma mg11MeanInterdeparture_gammaMeasure_scale {κ μ lam t : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hlam : 0 < lam) (ht : 0 < t) :
    mg11MeanInterdeparture (gammaMeasure κ (κ * μ)) lam t =
      1 / lam + (1 / (κ * μ)) * (((1 + lam * t / (κ * μ)) ^ κ - 1) / (lam * t / (κ * μ))) := by
  rw [mg11MeanInterdeparture_gammaMeasure hκ hμ hlam ht]
  have := (mul_pos hκ hμ).ne'; have := hlam.ne'; have := ht.ne'; field_simp

/-- For $0 < \kappa < 1$, $\overline{D}(\theta)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_mg11MeanInterdeparture_theta_gammaMeasure_of_lt_one {κ μ lam : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hμ : 0 < μ) (hlam : 0 < lam) :
    StrictAntiOn (fun theta ↦ mg11MeanInterdeparture (gammaMeasure κ (κ * μ)) lam theta)
      (Ioi 0) := by
  have hg : StrictAntiOn (fun x : ℝ ↦ κ * x * (1 + x) ^ (κ - 1) - (1 + x) ^ κ + 1) (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun u hu ↦ (hasDerivAt_rpow_num κ hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ici] at hu; rw [(hasDerivAt_rpow_num κ hu.le).deriv]
      have : 0 < u * (1 + u) ^ (κ - 2) :=
        mul_pos hu (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp hu]) _)
      nlinarith [mul_neg_of_pos_of_neg hκ0 (show κ - 1 < 0 by linarith)]
  have hφ : StrictAntiOn (fun x : ℝ ↦ ((1 + x) ^ κ - 1) / x) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun u hu ↦ (hasDerivAt_rpow_quot κ hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ioi] at hu; rw [(hasDerivAt_rpow_quot κ hu).deriv]
      have hgu := hg (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
      simp only [mul_zero, add_zero, one_rpow, zero_mul, zero_sub, neg_add_cancel] at hgu
      exact div_neg_of_neg_of_pos hgu (sq_pos_of_pos hu)
  intro a ha b hb hab; rw [mem_Ioi] at ha hb; dsimp only
  rw [mg11MeanInterdeparture_gammaMeasure_scale hκ0 hμ hlam ha,
    mg11MeanInterdeparture_gammaMeasure_scale hκ0 hμ hlam hb]
  have hβ : 0 < κ * μ := mul_pos hκ0 hμ
  have hlt := hφ (div_pos (mul_pos hlam ha) hβ) (div_pos (mul_pos hlam hb) hβ)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hlam) hβ)
  dsimp only at hlt; linarith [mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hβ)]

/-- For $\kappa > 1$, $\overline{D}(\theta)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_mg11MeanInterdeparture_theta_gammaMeasure_of_one_lt {κ μ lam : ℝ}
    (hκ1 : 1 < κ) (hμ : 0 < μ) (hlam : 0 < lam) :
    StrictMonoOn (fun theta ↦ mg11MeanInterdeparture (gammaMeasure κ (κ * μ)) lam theta)
      (Ioi 0) := by
  have hκ0 : 0 < κ := by linarith
  have hg : StrictMonoOn (fun x : ℝ ↦ κ * x * (1 + x) ^ (κ - 1) - (1 + x) ^ κ + 1) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u hu ↦ (hasDerivAt_rpow_num κ hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ici] at hu; rw [(hasDerivAt_rpow_num κ hu.le).deriv]
      have : 0 < κ - 1 := by linarith
      have : 0 < (1 + u) ^ (κ - 2) := Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp hu]) _
      exact mul_pos (mul_pos (mul_pos hκ0 ‹_›) hu) ‹_›
  have hφ : StrictMonoOn (fun x : ℝ ↦ ((1 + x) ^ κ - 1) / x) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hasDerivAt_rpow_quot κ hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ioi] at hu; rw [(hasDerivAt_rpow_quot κ hu).deriv]
      have hgu := hg (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
      simp only [mul_zero, add_zero, one_rpow, zero_mul, zero_sub, neg_add_cancel] at hgu
      exact div_pos hgu (sq_pos_of_pos hu)
  intro a ha b hb hab; rw [mem_Ioi] at ha hb; dsimp only
  rw [mg11MeanInterdeparture_gammaMeasure_scale hκ0 hμ hlam ha,
    mg11MeanInterdeparture_gammaMeasure_scale hκ0 hμ hlam hb]
  have hβ : 0 < κ * μ := mul_pos hκ0 hμ
  have hlt := hφ (div_pos (mul_pos hlam ha) hβ) (div_pos (mul_pos hlam hb) hβ)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hlam) hβ)
  dsimp only at hlt; linarith [mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hβ)]

/-- Closed form of the M/G/1/1 average AoI for exponential service ($\kappa = 1$, rate $\mu > 0$):
$\Delta(\theta) = \frac{\lambda^2 + \lambda\mu + \mu^2}{\lambda\mu(\lambda + \mu)} +
\frac{1}{\lambda\theta + \mu}$. -/
theorem mg11MeanAoi_gammaMeasure_one {μ lam theta : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (htheta : 0 < theta) :
    mg11MeanAoi (gammaMeasure 1 μ) lam theta =
      (lam ^ 2 + lam * μ + μ ^ 2) / (lam * μ * (lam + μ)) + 1 / (lam * theta + μ) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have hLp : serviceWeightedLaplace (gammaMeasure 1 μ) (lam * theta) =
      (1 / (μ + lam * theta)) * (μ / (μ + lam * theta)) := by
    simpa [Real.rpow_one] using serviceWeightedLaplace_gammaMeasure one_pos hμ (by linarith)
  rw [mg11MeanAoi_def, serviceLaplace_gammaMeasure_one hμ hs, hLp]
  have hfac : lam * (theta ^ 2 - theta) * (μ / (μ + lam * theta)) ^ 2 +
      lam * theta * (μ / (μ + lam * theta)) =
      lam * theta ^ 2 * μ * (lam + μ) / (μ + lam * theta) ^ 2 := by
    have : μ + lam * theta ≠ 0 := (add_pos hμ hs).ne'; field_simp; ring
  rw [hfac]
  have := hμ.ne'; have := hlam.ne'; have := htheta.ne'
  have := (add_pos hlam hμ).ne'; have := (add_pos hμ hs).ne'; have := (add_pos hs hμ).ne'
  field_simp; ring

/-- For exponential service ($\kappa = 1$, rate $\mu > 0$) and any $\alpha \in \mathbb{R}$,
$\Delta(\theta) + \alpha\overline{D}(\theta)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_mg11WeightedObjective_theta_gammaMeasure_one {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (alpha : ℝ) :
    StrictAntiOn (fun theta ↦ mg11WeightedObjective (gammaMeasure 1 μ) lam theta alpha)
      (Ioi 0) := by
  intro a ha b hb hab; rw [mem_Ioi] at ha hb; dsimp only
  rw [mg11WeightedObjective_def, mg11WeightedObjective_def,
    mg11MeanAoi_gammaMeasure_one hμ hlam ha, mg11MeanAoi_gammaMeasure_one hμ hlam hb,
    mg11MeanInterdeparture_gammaMeasure_one hμ hlam ha,
    mg11MeanInterdeparture_gammaMeasure_one hμ hlam hb]
  linarith [one_div_lt_one_div_of_lt (show 0 < lam * a + μ by positivity)
    (show lam * a + μ < lam * b + μ by linarith [mul_lt_mul_of_pos_left hab hlam])]

/-- Closed form of the weighted objective for $(\kappa, \beta) = (1/2, 1/2)$ and $\lambda = 2$
in terms of $s = \sqrt{1 + 4\theta} > 1$. -/
theorem mg11WeightedObjective_gamma_half_half_eq {theta : ℝ} (htheta : 0 < theta) (alpha : ℝ) :
    let s := Real.sqrt (1 + 4 * theta)
    mg11WeightedObjective (gammaMeasure (1 / 2) (1 / 2)) 2 theta alpha =
      (s ^ 4 + 6 * s ^ 3 + 23 * s ^ 2 + 20 * s + 10) / (2 * s ^ 2 * (s + 1) * (s + 5)) +
        alpha * ((s + 5) / (2 * (s + 1))) := by
  intro s
  have h14 : 0 < 1 + 4 * theta := by linarith
  have hs_sq : s ^ 2 = 1 + 4 * theta := Real.sq_sqrt h14.le
  have hs1 : 1 < s := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have ⟨_, _, _, _⟩ : s ≠ 0 ∧ s + 1 ≠ 0 ∧ s + 5 ≠ 0 ∧ s - 1 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hth : theta = (s ^ 2 - 1) / 4 := by linarith
  have hL : serviceLaplace (gammaMeasure (1 / 2) (1 / 2)) (2 * theta) = 1 / s := by
    rw [serviceLaplace_gammaMeasure (by norm_num) (by norm_num) (by linarith),
      show 1 + 2 * theta / (1 / 2 : ℝ) = 1 + 4 * theta by ring,
      Real.rpow_neg h14.le, ← Real.sqrt_eq_rpow, one_div]
  have hLp : serviceWeightedLaplace (gammaMeasure (1 / 2) (1 / 2)) (2 * theta) = 1 / s ^ 3 := by
    rw [serviceWeightedLaplace_gammaMeasure (by norm_num) (by norm_num) (by linarith),
      show (1 / 2 : ℝ) / (1 / 2 + 2 * theta) = 1 / s ^ 2 by rw [hs_sq]; field_simp; ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
    ring
  rw [mg11WeightedObjective_def, mg11MeanAoi_def, mg11MeanInterdeparture_def, hL, hLp, hth,
    show 2 * (((s ^ 2 - 1) / 4) ^ 2 - (s ^ 2 - 1) / 4) * (1 / s) ^ 2 +
        2 * ((s ^ 2 - 1) / 4) * (1 / s) = (s - 1) ^ 2 * (s + 1) * (s + 5) / (8 * s ^ 2) by
      field_simp; ring]
  have : s ^ 2 - 1 ≠ 0 := by nlinarith
  congr 1 <;> (field_simp; ring)

/-- For $(\kappa, \beta) = (1/2, 1/2)$, $\lambda = 2$, and any $\alpha \ge 0$,
$\Delta(\theta) + \alpha \overline{D}(\theta)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_mg11WeightedObjective_theta_gamma_half_half {alpha : ℝ}
    (halpha : 0 ≤ alpha) :
    StrictAntiOn
      (fun theta ↦ mg11WeightedObjective (gammaMeasure (1 / 2) (1 / 2)) 2 theta alpha) (Ioi 0) := by
  intro a ha b hb hab; rw [mem_Ioi] at ha hb; dsimp only
  rw [mg11WeightedObjective_gamma_half_half_eq ha alpha,
    mg11WeightedObjective_gamma_half_half_eq hb alpha]
  set s1 := Real.sqrt (1 + 4 * a); set s2 := Real.sqrt (1 + 4 * b)
  have hs1 : 1 < s1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hlt : s1 < s2 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hs2 : 1 < s2 := hs1.trans hlt
  have hf : ∀ s : ℝ, 1 < s →
      (s ^ 4 + 6 * s ^ 3 + 23 * s ^ 2 + 20 * s + 10) / (2 * s ^ 2 * (s + 1) * (s + 5)) =
        1 / 2 + 9 / ((s + 1) * (s + 5)) + 10 / (s * (s + 1) * (s + 5)) +
          5 / (s ^ 2 * (s + 1) * (s + 5)) := fun s hs ↦ by
    have ⟨_, _, _⟩ : s ≠ 0 ∧ s + 1 ≠ 0 ∧ s + 5 ≠ 0 := ⟨by linarith, by linarith, by linarith⟩
    field_simp; ring
  have hg : ∀ s : ℝ, 1 < s → (s + 5) / (2 * (s + 1)) = 1 / 2 + 2 / (s + 1) := fun s hs ↦ by
    have : s + 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hf s1 hs1, hf s2 hs2, hg s1 hs1, hg s2 hs2]
  have : 9 / ((s2 + 1) * (s2 + 5)) < 9 / ((s1 + 1) * (s1 + 5)) := by gcongr
  have : 10 / (s2 * (s2 + 1) * (s2 + 5)) < 10 / (s1 * (s1 + 1) * (s1 + 5)) := by gcongr
  have : 5 / (s2 ^ 2 * (s2 + 1) * (s2 + 5)) < 5 / (s1 ^ 2 * (s1 + 1) * (s1 + 5)) := by gcongr
  have : 2 / (s2 + 1) ≤ 2 / (s1 + 1) := by gcongr
  nlinarith

/-- Closed form of the weighted objective for $(\kappa, \beta) = (2, 2)$ and $\lambda = 2$. -/
theorem mg11WeightedObjective_gamma_two_two_eq {theta : ℝ} (htheta : 0 < theta) (alpha : ℝ) :
    mg11WeightedObjective (gammaMeasure 2 2) 2 theta alpha =
      ((alpha + 1) * theta ^ 2 + (4 * alpha + 3) * theta + (3 * alpha + 4)) /
        (2 * (theta + 1)) := by
  have ⟨_, _, _⟩ : theta + 1 ≠ 0 ∧ 2 + 2 * theta ≠ 0 ∧ theta + 3 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hL : serviceLaplace (gammaMeasure 2 2) (2 * theta) = 1 / (theta + 1) ^ 2 := by
    rw [serviceLaplace_gammaMeasure_eq_div_rpow two_pos two_pos (by linarith)]
    norm_cast; field_simp; ring
  have hLp : serviceWeightedLaplace (gammaMeasure 2 2) (2 * theta) = 1 / (theta + 1) ^ 3 := by
    rw [serviceWeightedLaplace_gammaMeasure two_pos two_pos (by linarith)]
    norm_cast; field_simp; ring
  have hDisp : mg11MeanInterdeparture (gammaMeasure 2 2) 2 theta = (theta + 3) / 2 := by
    have h := mg11MeanInterdeparture_gammaMeasure (κ := 2) (μ := 1) two_pos one_pos two_pos htheta
    norm_num at h; rw [h]; have := htheta.ne'; field_simp; ring
  rw [mg11WeightedObjective_def, hDisp, mg11MeanAoi_def, hL, hLp,
    show 2 * (theta ^ 2 - theta) * (1 / (theta + 1) ^ 2) ^ 2 + 2 * theta * (1 / (theta + 1) ^ 2) =
      2 * theta ^ 2 * (theta + 3) / (theta + 1) ^ 4 by field_simp; ring]
  have := htheta.ne'; field_simp; ring

/-- **Monotonicity Boundary Analysis**: For $(\kappa, \beta) = (2, 2)$, $\lambda = 2$,
and $\alpha = 0$, the weighted objective is NOT monotone increasing on $(0, 1]$. -/
theorem not_monotoneOn_mg11WeightedObjective_gamma_two_two_zero :
    ¬ MonotoneOn (fun theta ↦ mg11WeightedObjective (gammaMeasure 2 2) 2 theta 0) (Ioc 0 1) := by
  intro hmono
  have hle := hmono (a := 1 / 4) (b := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  dsimp only at hle
  rw [mg11WeightedObjective_gamma_two_two_eq (by norm_num) 0,
    mg11WeightedObjective_gamma_two_two_eq (by norm_num) 0] at hle; norm_num at hle

/-- **Sharp Monotonicity Failure ($0 \le \alpha < 1$)**: For $(\kappa, \beta) = (2, 2)$,
$\lambda = 2$, and every $0 \le \alpha < 1$, the weighted objective is NOT monotone increasing on
$(0, 1]$. -/
theorem not_monotoneOn_mg11WeightedObjective_gamma_two_two_of_lt_one {alpha : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha < 1) :
    ¬ MonotoneOn (fun theta ↦ mg11WeightedObjective (gammaMeasure 2 2) 2 theta alpha)
      (Ioc 0 1) := by
  intro hmono
  set t := 1 - alpha
  have ht0 : 0 < t := sub_pos.mpr h1
  have ht1 : t ≤ 1 := by linarith
  have ha_pos : 0 < t / 8 := by positivity
  have hb_pos : 0 < t / 4 := by positivity
  have hab : t / 8 ≤ t / 4 := by linarith
  have hle := hmono ⟨ha_pos, by linarith⟩ ⟨hb_pos, by linarith⟩ hab
  dsimp only at hle
  rw [mg11WeightedObjective_gamma_two_two_eq ha_pos alpha,
    mg11WeightedObjective_gamma_two_two_eq hb_pos alpha] at hle
  have hdiff : ((alpha + 1) * (t / 4) ^ 2 + (4 * alpha + 3) * (t / 4) + (3 * alpha + 4)) /
        (2 * (t / 4 + 1)) -
      ((alpha + 1) * (t / 8) ^ 2 + (4 * alpha + 3) * (t / 8) + (3 * alpha + 4)) /
        (2 * (t / 8 + 1)) =
      -(t / 8) * (t * (8 + 10 * t + t ^ 2) / 32) / (2 * (t / 8 + 1) * (t / 4 + 1)) := by
    have ⟨_, _⟩ : t / 8 + 1 ≠ 0 ∧ t / 4 + 1 ≠ 0 := ⟨by linarith, by linarith⟩
    have halpha : alpha = 1 - t := by ring
    rw [halpha]
    field_simp
    ring
  have hneg : -(t / 8) * (t * (8 + 10 * t + t ^ 2) / 32) /
      (2 * (t / 8 + 1) * (t / 4 + 1)) < 0 := by
    have hnum : 0 < (t / 8) * (t * (8 + 10 * t + t ^ 2) / 32) := by positivity
    have hden : 0 < 2 * (t / 8 + 1) * (t / 4 + 1) := by positivity
    simpa [neg_div] using div_pos hnum hden
  linarith

/-- **Sharp Monotonicity Threshold**: For $(\kappa, \beta) = (2, 2)$ and $\lambda = 2$,
whenever $\alpha \ge 1$ the weighted objective is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_mg11WeightedObjective_gamma_two_two_of_one_le {alpha : ℝ}
    (halpha : 1 ≤ alpha) :
    StrictMonoOn (fun theta ↦ mg11WeightedObjective (gammaMeasure 2 2) 2 theta alpha) (Ioi 0) := by
  intro a ha b hb hab; rw [mem_Ioi] at ha hb; dsimp only
  rw [mg11WeightedObjective_gamma_two_two_eq ha alpha,
    mg11WeightedObjective_gamma_two_two_eq hb alpha]
  have hdiff : ((alpha + 1) * b ^ 2 + (4 * alpha + 3) * b + (3 * alpha + 4)) / (2 * (b + 1)) -
      ((alpha + 1) * a ^ 2 + (4 * alpha + 3) * a + (3 * alpha + 4)) / (2 * (a + 1)) =
      (b - a) * ((alpha + 1) * (a + 1) * (b + 1) - 2) / (2 * (a + 1) * (b + 1)) := by
    have ⟨_, _⟩ : a + 1 ≠ 0 ∧ b + 1 ≠ 0 := ⟨by linarith, by linarith⟩
    field_simp; ring
  have hpos : 0 < (b - a) * ((alpha + 1) * (a + 1) * (b + 1) - 2) / (2 * (a + 1) * (b + 1)) :=
    div_pos (mul_pos (sub_pos.mpr hab) (by nlinarith [show 1 < (a + 1) * (b + 1) by nlinarith]))
      (by positivity)
  linarith

/-! ### Section 5: Arrival-Rate ($\lambda$) Monotonicity and Boundary Analysis -/

/-- $\overline{D}_{\mathrm{NP}}(\lambda) = 1/\mu + 1/\lambda$ is strictly decreasing on
$(0, \infty)$ for all $\kappa, \mu > 0$. -/
theorem strictAntiOn_mg11NonPreemptiveDispersion_gammaMeasure {κ μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) :
    StrictAntiOn (fun lam ↦ mg11NonPreemptiveDispersion (gammaMeasure κ (κ * μ)) lam) (Ioi 0) := by
  intro a ha b hb hab; rw [mem_Ioi] at ha hb; dsimp only
  rw [mg11NonPreemptiveDispersion_gammaMeasure hκ hμ a,
    mg11NonPreemptiveDispersion_gammaMeasure hκ hμ b]
  linarith [one_div_lt_one_div_of_lt ha hab]

private def logPreemptiveGamma (κ μ x : ℝ) : ℝ :=
  κ * Real.log (1 + x / (κ * μ)) - Real.log x

private lemma hasDerivAt_logPreemptiveGamma {κ μ lam : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hlam : 0 < lam) :
    HasDerivAt (logPreemptiveGamma κ μ)
      (((κ - 1) * lam - κ * μ) / (lam * (κ * μ + lam))) lam := by
  have hβ : 0 < κ * μ := mul_pos hκ hμ
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x / (κ * μ)) (1 / (κ * μ)) lam := by
    simpa using ((hasDerivAt_id lam).div_const (κ * μ)).const_add 1
  refine (((h1.log (by positivity)).const_mul κ).sub (Real.hasDerivAt_log hlam.ne')).congr_deriv ?_
  have ⟨_, _⟩ : κ * μ + lam ≠ 0 ∧ 1 + lam / (κ * μ) ≠ 0 := ⟨by positivity, by positivity⟩
  have := hβ.ne'; have := hlam.ne'; field_simp; ring

private lemma exp_logPreemptiveGamma {κ μ lam : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hlam : 0 < lam) :
    Real.exp (logPreemptiveGamma κ μ lam) =
      mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam := by
  rw [logPreemptiveGamma, mg11PreemptiveDispersion_gammaMeasure hκ hμ hlam, Real.exp_sub,
    Real.exp_log hlam, mul_comm, ← Real.rpow_def_of_pos (by positivity)]

/-- When $0 < \kappa \le 1$ and $\mu > 0$, $\overline{D}_{\mathrm{P}}(\lambda)$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_of_le_one {κ μ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hμ : 0 < μ) :
    StrictAntiOn (fun lam ↦ mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam) (Ioi 0) := by
  have hh : StrictAntiOn (logPreemptiveGamma κ μ) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun lam hlam ↦ (hasDerivAt_logPreemptiveGamma hκ0 hμ hlam).continuousAt.continuousWithinAt)
      fun lam hlam ↦ by
        rw [interior_Ioi] at hlam; rw [(hasDerivAt_logPreemptiveGamma hκ0 hμ hlam).deriv]
        have hlam' : 0 < lam := hlam
        exact div_neg_of_neg_of_pos
          (by linarith [mul_nonpos_of_nonpos_of_nonneg (show κ - 1 ≤ 0 by linarith) hlam'.le,
            mul_pos hκ0 hμ])
          (mul_pos hlam' (add_pos (mul_pos hκ0 hμ) hlam'))
  intro a ha b hb hab; dsimp only
  rw [← exp_logPreemptiveGamma hκ0 hμ ha, ← exp_logPreemptiveGamma hκ0 hμ hb]
  exact Real.exp_lt_exp.mpr (hh ha hb hab)

/-- **Sharp Monotonicity Threshold**: When $\kappa > 1$ and $\mu > 0$,
$\overline{D}_{\mathrm{P}}(\lambda)$ is strictly decreasing on
$(0, \frac{\kappa\mu}{\kappa - 1}]$. -/
theorem strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_Ioc_of_one_lt {κ μ : ℝ}
    (hκ1 : 1 < κ) (hμ : 0 < μ) :
    StrictAntiOn (fun lam ↦ mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam)
      (Ioc 0 (κ * μ / (κ - 1))) := by
  have hκ0 : 0 < κ := by linarith
  have hκm1 : 0 < κ - 1 := by linarith
  have hh : StrictAntiOn (logPreemptiveGamma κ μ) (Ioc 0 (κ * μ / (κ - 1))) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 (κ * μ / (κ - 1)))
      (fun lam hlam ↦ (hasDerivAt_logPreemptiveGamma hκ0 hμ hlam.1).continuousAt.continuousWithinAt)
      fun lam hlam ↦ by
        rw [interior_Ioc] at hlam; rw [(hasDerivAt_logPreemptiveGamma hκ0 hμ hlam.1).deriv]
        exact div_neg_of_neg_of_pos (by linarith [(lt_div_iff₀ hκm1).mp hlam.2])
          (mul_pos hlam.1 (add_pos (mul_pos hκ0 hμ) hlam.1))
  intro a ha b hb hab; dsimp only
  rw [← exp_logPreemptiveGamma hκ0 hμ ha.1, ← exp_logPreemptiveGamma hκ0 hμ hb.1]
  exact Real.exp_lt_exp.mpr (hh ha hb hab)

/-- **Monotonicity Boundary Analysis**: For every $\kappa > 1$ and $\mu > 0$,
$\overline{D}_{\mathrm{P}}(\lambda)$ is NOT monotone increasing on $(0, \infty)$. -/
theorem not_monotoneOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt {κ μ : ℝ}
    (hκ1 : 1 < κ) (hμ : 0 < μ) :
    ¬ MonotoneOn (fun lam ↦ mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam) (Ioi 0) := by
  intro hmono
  have hstar : 0 < κ * μ / (κ - 1) := div_pos (mul_pos (by linarith) hμ) (by linarith)
  have hab : (κ * μ / (κ - 1)) / 2 < κ * μ / (κ - 1) := half_lt_self hstar
  exact not_lt_of_ge (hmono (mem_Ioi.mpr (by positivity)) hstar hab.le)
    (strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_Ioc_of_one_lt hκ1 hμ
      ⟨by positivity, hab.le⟩ ⟨hstar, le_rfl⟩ hab)

/-- Concrete witness: for $(\kappa, \beta) = (2, 2)$,
$\overline{D}_{\mathrm{P}}(2) = 2 < 9/4 = \overline{D}_{\mathrm{P}}(1)$. -/
theorem mg11PreemptiveDispersion_gamma_two_two_counterexample :
    mg11PreemptiveDispersion (gammaMeasure 2 2) 2 <
      mg11PreemptiveDispersion (gammaMeasure 2 2) 1 := by
  have h2 := mg11PreemptiveDispersion_gammaMeasure (κ := 2) (μ := 1) two_pos one_pos two_pos
  have h1 := mg11PreemptiveDispersion_gammaMeasure (κ := 2) (μ := 1) two_pos one_pos one_pos
  norm_num at h2 h1; rw [h2, h1]; norm_num

/-- When $\kappa > 1$ and $\mu > 0$, $\overline{D}_{\mathrm{P}}(\lambda)$ is strictly increasing
on $[\frac{\kappa\mu}{\kappa - 1}, \infty)$. -/
theorem strictMonoOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt {κ μ : ℝ}
    (hκ1 : 1 < κ) (hμ : 0 < μ) :
    StrictMonoOn (fun lam ↦ mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam)
      (Ici (κ * μ / (κ - 1))) := by
  have hκ0 : 0 < κ := by linarith
  have hκm1 : 0 < κ - 1 := by linarith
  have hstar : 0 < κ * μ / (κ - 1) := div_pos (mul_pos hκ0 hμ) hκm1
  have hh : StrictMonoOn (logPreemptiveGamma κ μ) (Ici (κ * μ / (κ - 1))) :=
    strictMonoOn_of_deriv_pos (convex_Ici (κ * μ / (κ - 1)))
      (fun lam hlam ↦ (hasDerivAt_logPreemptiveGamma hκ0 hμ
        (lt_of_lt_of_le hstar hlam)).continuousAt.continuousWithinAt) fun lam hlam ↦ by
        rw [interior_Ici] at hlam; have hlam0 : 0 < lam := hstar.trans hlam
        rw [(hasDerivAt_logPreemptiveGamma hκ0 hμ hlam0).deriv]
        exact div_pos (by linarith [(div_lt_iff₀ hκm1).mp hlam])
          (mul_pos hlam0 (add_pos (mul_pos hκ0 hμ) hlam0))
  intro a ha b hb hab; dsimp only
  rw [← exp_logPreemptiveGamma hκ0 hμ (lt_of_lt_of_le hstar ha),
    ← exp_logPreemptiveGamma hκ0 hμ (lt_of_lt_of_le hstar hb)]
  exact Real.exp_lt_exp.mpr (hh ha hb hab)

/-- When $\kappa > 1$ and $\mu > 0$, $\overline{D}_{\mathrm{P}}(\lambda)$ attains its global
minimum on $(0, \infty)$ at $\lambda^\star = \frac{\kappa\mu}{\kappa - 1}$. -/
theorem isMinOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt {κ μ : ℝ}
    (hκ1 : 1 < κ) (hμ : 0 < μ) :
    IsMinOn (fun lam ↦ mg11PreemptiveDispersion (gammaMeasure κ (κ * μ)) lam)
      (Ioi 0) (κ * μ / (κ - 1)) := fun lam hlam ↦
  (le_total lam (κ * μ / (κ - 1))).elim
    (fun hle ↦ (strictAntiOn_mg11PreemptiveDispersion_gammaMeasure_Ioc_of_one_lt hκ1 hμ).antitoneOn
      ⟨hlam, hle⟩ ⟨div_pos (mul_pos (by linarith) hμ) (by linarith), le_rfl⟩ hle)
    (fun hge ↦ (strictMonoOn_mg11PreemptiveDispersion_gammaMeasure_of_one_lt hκ1 hμ).monotoneOn
      le_rfl hge hge)

/-! ### Section 6: Concrete Numerical Benchmarks (Section IV, Figures 4--6) -/

/-- Benchmark from Figure 6: for $(\kappa, \beta) = (2, 2)$,
$\overline{D}_{\mathrm{P}}(\lambda) = 2 + (\lambda - 2)^2 / (4\lambda)$. -/
theorem mg11PreemptiveDispersion_gammaMeasure_two_two {lam : ℝ} (hlam : 0 < lam) :
    mg11PreemptiveDispersion (gammaMeasure 2 2) lam = 2 + (lam - 2) ^ 2 / (4 * lam) := by
  have h := mg11PreemptiveDispersion_gammaMeasure (κ := 2) (μ := 1) two_pos one_pos hlam
  norm_num at h; rw [h]; have := hlam.ne'; field_simp; ring

/-- Optimality from Figure 5(a): for $(\kappa, \beta) = (2, 2)$, $\theta = 1$, and any
$\alpha \ge 0$, $\Delta + \alpha \overline{D}$ attains its global minimum over
$\lambda \in (0, \infty)$ at $\lambda^\star = 2$. -/
theorem isMinOn_mg11WeightedObjective_gamma_two_two_theta_one {alpha : ℝ} (halpha : 0 ≤ alpha) :
    IsMinOn (fun lam ↦ mg11WeightedObjective (gammaMeasure 2 2) lam 1 alpha) (Ioi 0) 2 := by
  intro lam hlam
  change mg11WeightedObjective (gammaMeasure 2 2) 2 1 alpha ≤
    mg11WeightedObjective (gammaMeasure 2 2) lam 1 alpha
  rw [mg11WeightedObjective_def, mg11WeightedObjective_def, mg11MeanAoi_one, mg11MeanAoi_one,
    mg11MeanInterdeparture_one, mg11MeanInterdeparture_one,
    mg11PreemptiveDispersion_gammaMeasure_two_two two_pos,
    mg11PreemptiveDispersion_gammaMeasure_two_two hlam]
  have : 0 ≤ (lam - 2) ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by linarith [mem_Ioi.mp hlam])
  nlinarith

/-- Benchmark from Figures 5(a) and 6: for $(\kappa, \beta) = (2, 2)$,
$\overline{D}_{\mathrm{P}}(2) = 2$ and $\overline{D}_{\mathrm{NP}}(2) = 3/2$. -/
theorem mg11Dispersion_benchmark_gamma_two_two :
    mg11PreemptiveDispersion (gammaMeasure 2 2) 2 = 2 ∧
      mg11NonPreemptiveDispersion (gammaMeasure 2 2) 2 = 3 / 2 :=
  ⟨by rw [mg11PreemptiveDispersion_gammaMeasure_two_two two_pos]; norm_num,
   by have h := mg11NonPreemptiveDispersion_gammaMeasure (κ := 2) (μ := 1) two_pos one_pos 2
      norm_num at h; exact h⟩

/-- Benchmark from Figure 4(b): for $(\kappa, \beta) = (1, 1)$ and $\lambda = 2$, exact
evaluations at $\theta = 1$ and $\theta = 1/2$. -/
theorem mg11WeightedObjective_benchmark_gamma_one_one (alpha : ℝ) :
    mg11MeanInterdeparture (gammaMeasure 1 1) 2 1 = 3 / 2 ∧
      mg11MeanAoi (gammaMeasure 1 1) 2 1 = 3 / 2 ∧
      mg11WeightedObjective (gammaMeasure 1 1) 2 1 alpha = (3 / 2) * (1 + alpha) ∧
      mg11MeanInterdeparture (gammaMeasure 1 1) 2 (1 / 2) = 3 / 2 ∧
      mg11MeanAoi (gammaMeasure 1 1) 2 (1 / 2) = 5 / 3 :=
  ⟨by rw [mg11MeanInterdeparture_gammaMeasure_one one_pos two_pos one_pos]; norm_num,
   by rw [mg11MeanAoi_gammaMeasure_one one_pos two_pos one_pos]; norm_num,
   by rw [mg11WeightedObjective_def, mg11MeanAoi_gammaMeasure_one one_pos two_pos one_pos,
      mg11MeanInterdeparture_gammaMeasure_one one_pos two_pos one_pos]; ring,
   by rw [mg11MeanInterdeparture_gammaMeasure_one one_pos two_pos (by norm_num)]; norm_num,
   by rw [mg11MeanAoi_gammaMeasure_one one_pos two_pos (by norm_num)]; norm_num⟩

/-- Benchmark from Figures 4(c) and 5(a)--(b): for $(\kappa, \beta) = (2, 2)$ and $\lambda = 2$,
exact evaluations at $\theta = 1$ and $\theta = 1/2$. -/
theorem mg11WeightedObjective_benchmark_gamma_two_two (alpha : ℝ) :
    mg11MeanInterdeparture (gammaMeasure 2 2) 2 1 = 2 ∧
      mg11MeanAoi (gammaMeasure 2 2) 2 1 = 2 ∧
      mg11WeightedObjective (gammaMeasure 2 2) 2 1 alpha = 2 * (1 + alpha) ∧
      mg11MeanInterdeparture (gammaMeasure 2 2) 2 (1 / 2) = 7 / 4 ∧
      mg11MeanAoi (gammaMeasure 2 2) 2 (1 / 2) = 23 / 12 := by
  have hD : ∀ t > 0, mg11MeanInterdeparture (gammaMeasure 2 2) 2 t = (t + 3) / 2 := fun t ht ↦ by
    have h := mg11MeanInterdeparture_gammaMeasure (κ := 2) (μ := 1) two_pos one_pos two_pos ht
    norm_num at h; rw [h]; have := ht.ne'; field_simp; ring
  exact ⟨by rw [hD 1 one_pos]; norm_num,
    by rw [← mg11WeightedObjective_zero,
      mg11WeightedObjective_gamma_two_two_eq one_pos 0]; norm_num,
    by rw [mg11WeightedObjective_gamma_two_two_eq one_pos alpha]; ring,
    by rw [hD (1 / 2) (by norm_num)]; norm_num,
    by rw [← mg11WeightedObjective_zero, mg11WeightedObjective_gamma_two_two_eq (by norm_num) 0]
       norm_num⟩

end Papers.arxiv_2608_01006
