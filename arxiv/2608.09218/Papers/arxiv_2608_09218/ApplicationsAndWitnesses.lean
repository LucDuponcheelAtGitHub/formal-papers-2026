module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_09218.ConditionalGain
public import Papers.arxiv_2608_09218.ConvexityTransfer
public import Papers.arxiv_2608_09218.DynamicRegretDMD
public import Papers.arxiv_2608_09218.DynamicRegretOMD
public import Papers.arxiv_2608_09218.GaussianExamples
public import Papers.arxiv_2608_09218.LinkSpecializations
public import Papers.arxiv_2608_09218.MirrorGeometry
public import Papers.arxiv_2608_09218.OracleAndBregmanGeometry
public import Papers.arxiv_2608_09218.ScoreCondDiff
public import Papers.arxiv_2608_09218.ScorePullback

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Analytical Appendix Constructions, Exponential Families, and Joint Non-Vacuity

Formalization of Section 5.1 exponential-family convexity, Section 6 analytical derivations, and
Appendix B.1–B.4 of Fabrizio Lillo, Giulia Livieri, and Gianluca Palmari, *"Online Learning of
Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`), together with concrete
multivariate intended-domain inhabitation witnesses, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `mobilityPathCost`, `mobilityPathCost_nonneg`, `mobilityPathCost_eq_zero_iff`.
- `gainLocationFromIntercept`, `interceptFromGainLocation`, `qlikeLoss`,
  `integral_qlikeLoss_sub_eq`, `lognormalMeanForecast`, `integral_exp_gaussianReal_eq`,
  `exp_half_param_eq_and_ceilings`.
- `piecewiseSchedule`, `riccatiPredictedCov`, `riccatiInnovationVar`, `riccati_inversion_exact`.
- `bivariateWeightedLoss`, `bivariateWeightedLoss_diag_eq`, `bivariate_scaling_unc_minimizers`,
  `bivariate_common_gain_complete_square`.
- `expFamilyNegLogLik`, `convexOn_expFamilyNegLogLik`,
  `strongConvexOn_expFamilyNegLogLik_comp_hatLambda`.
- `witness_gainSet_and_locBox_props`, `joint_dynamic_regret_intended_domain_witness`.

## Source correspondence

- Section 5.1 (`rem::convexity_scope` exponential-family natural-parameter convexity).
- Section 6 (`subsec::one`, `subsec::two`, `eq::schedule`) and Appendix B (`app::protocol`,
  `app::estimation`, `app::fixedscore`, `app::bivariate`, `eq::exp1_qfromalpha`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real InnerProductSpace

noncomputable section

/-! ### 1. Mobility-Weighted Path Criterion and Estimation Equivalences -/

section ProtocolAndEstimation

/-- Pilot link-screening path cost from Appendix B.1 (`app::protocol`):
$\frac{1}{2} \sum_{t=0}^{T-1} \sum_{j=1}^k
\frac{(\alpha_{t+1,j} - \alpha_{t,j})^2}{g_j'(g_j^{-1}(\alpha_{t,j}))}$. -/
def mobilityPathCost {k : ℕ} (g : Fin k → ℝ → ℝ) (α : ℕ → EuclideanSpace ℝ (Fin k))
    (T : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, ∑ j : Fin k,
    (α (t + 1) j - α t j) ^ 2 / localMobility g j (α t j)

theorem mobilityPathCost_def {k : ℕ} (g : Fin k → ℝ → ℝ) (α : ℕ → EuclideanSpace ℝ (Fin k))
    (T : ℕ) :
    mobilityPathCost g α T =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, ∑ j : Fin k,
        (α (t + 1) j - α t j) ^ 2 / localMobility g j (α t j) := rfl

/-- Under `IsC1GainLink I g`, the mobility-weighted path criterion is non-negative
(`app::protocol`). -/
theorem mobilityPathCost_nonneg {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}
    (hg : IsC1GainLink I g) (α : ℕ → EuclideanSpace ℝ (Fin k)) (T : ℕ) :
    0 ≤ mobilityPathCost g α T := by
  rw [mobilityPathCost_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact div_nonneg (sq_nonneg _) (localMobility_pos hg j (α t j)).le

/-- Under `IsC1GainLink I g`, the mobility-weighted path cost vanishes if and only if the path is
constant (`app::protocol`). -/
theorem mobilityPathCost_eq_zero_iff {k : ℕ} {I : Fin k → Set ℝ} {g : Fin k → ℝ → ℝ}
    (hg : IsC1GainLink I g) (α : ℕ → EuclideanSpace ℝ (Fin k)) (T : ℕ) :
    mobilityPathCost g α T = 0 ↔ ∀ t ∈ Finset.range T, α (t + 1) = α t := by
  rw [mobilityPathCost_def, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or]
  have hterm_nonneg : ∀ t ∈ Finset.range T, ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ (α (t + 1) j - α t j) ^ 2 / localMobility g j (α t j) := fun t _ j _ ↦
    div_nonneg (sq_nonneg _) (localMobility_pos hg j (α t j)).le
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t ht ↦
    Finset.sum_nonneg fun j hj ↦ hterm_nonneg t ht j hj]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (hterm_nonneg t ht)).mp (h t ht) j
      (Finset.mem_univ j)
    have hmob : localMobility g j (α t j) ≠ 0 := (localMobility_pos hg j (α t j)).ne'
    rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hj
    exact hj.resolve_right hmob
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [h t ht]

/-- Gain-location reparameterization $\bar{\alpha} = g(\omega / (1 - \rho))$ (`app::estimation`). -/
def gainLocationFromIntercept {k : ℕ} (g : Fin k → ℝ → ℝ) (ρ : ℝ)
    (ω : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  vecLink g ((1 - ρ)⁻¹ • ω)

/-- Inverse gain-location reparameterization $\omega = (1 - \rho) g^{-1}(\bar{\alpha})$
(`app::estimation`). -/
def interceptFromGainLocation {k : ℕ} (g : Fin k → ℝ → ℝ) (ρ : ℝ)
    (α_bar : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (1 - ρ) • vecInvLink g α_bar

/-- When $\rho \ne 1$ and $\bar{\alpha} \in \mathcal{I}$, mapping $\bar{\alpha}$ to its dual
intercept $\omega = (1 - \rho) g^{-1}(\bar{\alpha})$ and back via $g(\omega/(1-\rho))$ recovers
$\bar{\alpha}$ (`app::estimation`). -/
theorem gainLocationFromIntercept_interceptFromGainLocation {k : ℕ} {I : Fin k → Set ℝ}
    {g : Fin k → ℝ → ℝ} (hg : IsC1GainLink I g) {ρ : ℝ} (hρ : ρ ≠ 1)
    {α_bar : EuclideanSpace ℝ (Fin k)} (hα : α_bar ∈ boxOpen I) :
    gainLocationFromIntercept g ρ (interceptFromGainLocation g ρ α_bar) = α_bar := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hsmul : (1 - ρ)⁻¹ • ((1 - ρ) • vecInvLink g α_bar) = vecInvLink g α_bar := by
    rw [smul_smul, inv_mul_cancel₀ h1ρ, one_smul]
  simp only [gainLocationFromIntercept, interceptFromGainLocation, hsmul]
  exact vecLink_vecInvLink hg hα

/-- When $\rho \ne 1$, mapping $\omega$ to $\bar{\alpha} = g(\omega/(1-\rho))$ and back via
$(1 - \rho) g^{-1}(\bar{\alpha})$ recovers $\omega$ (`app::estimation`). -/
theorem interceptFromGainLocation_gainLocationFromIntercept {k : ℕ} {I : Fin k → Set ℝ}
    {g : Fin k → ℝ → ℝ} (hg : IsC1GainLink I g) {ρ : ℝ} (hρ : ρ ≠ 1)
    (ω : EuclideanSpace ℝ (Fin k)) :
    interceptFromGainLocation g ρ (gainLocationFromIntercept g ρ ω) = ω := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hvec : vecInvLink g (vecLink g ((1 - ρ)⁻¹ • ω)) = (1 - ρ)⁻¹ • ω :=
    vecInvLink_vecLink hg _
  simp only [interceptFromGainLocation, gainLocationFromIntercept, hvec, smul_smul,
    mul_inv_cancel₀ h1ρ, one_smul]

/-- QLIKE predictive variance loss
$\ell_{\mathrm{QLIKE}}(v, \hat{v}) = v/\hat{v} - \log(v/\hat{v}) - 1$
(`app::estimation`, Patton 2011). -/
def qlikeLoss (v vHat : ℝ) : ℝ :=
  v / vHat - Real.log (v / vHat) - 1

theorem qlikeLoss_def (v vHat : ℝ) :
    qlikeLoss v vHat = v / vHat - Real.log (v / vHat) - 1 := rfl

/-- Non-negativity of the QLIKE loss for positive realized and forecast variances
($v, \hat{v} > 0$). -/
theorem qlikeLoss_nonneg {v vHat : ℝ} (hv : 0 < v) (hvHat : 0 < vHat) :
    0 ≤ qlikeLoss v vHat := by
  rw [qlikeLoss_def]
  have hr : 0 < v / vHat := div_pos hv hvHat
  have hlog := Real.log_le_sub_one_of_pos hr
  linarith

/-- Strict propriety of QLIKE: $\ell_{\mathrm{QLIKE}}(v, \hat{v}) = 0 \iff \hat{v} = v$ for
$v, \hat{v} > 0$. -/
theorem qlikeLoss_eq_zero_iff {v vHat : ℝ} (hv : 0 < v) (hvHat : 0 < vHat) :
    qlikeLoss v vHat = 0 ↔ vHat = v := by
  rw [qlikeLoss_def, sub_eq_zero]
  have hr : 0 < v / vHat := div_pos hv hvHat
  constructor
  · intro h
    have hlog : Real.log (v / vHat) = v / vHat - 1 := by linarith
    have hr1 : v / vHat = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hr hne
      linarith
    exact ((div_eq_one_iff_eq hvHat.ne').mp hr1).symm
  · rintro rfl
    rw [div_self hv.ne', Real.log_one]
    ring

/-- Expected QLIKE regret decomposition: for any positive integrable random variance $V$ with
integrable $\log V$ and any deterministic forecast $\hat{v} > 0$,
$\mathbb{E}[\ell_{\mathrm{QLIKE}}(V, \hat{v})] - \mathbb{E}[\ell_{\mathrm{QLIKE}}(V, \mathbb{E}[V])]
= \ell_{\mathrm{QLIKE}}(\mathbb{E}[V], \hat{v}) \ge 0$ (`app::estimation`). -/
theorem integral_qlikeLoss_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} (hV_pos : ∀ ω, 0 < V ω)
    (hV_int : Integrable V P) (hlog_int : Integrable (fun ω ↦ Real.log (V ω)) P)
    {vHat : ℝ} (hvHat : 0 < vHat) :
    let mV := ∫ ω, V ω ∂P
    (∫ ω, qlikeLoss (V ω) vHat ∂P) - (∫ ω, qlikeLoss (V ω) mV ∂P) = qlikeLoss mV vHat := by
  intro mV
  have hmV : 0 < mV := (integral_pos_iff_support_of_nonneg (fun ω ↦ (hV_pos ω).le) hV_int).mpr (by
    have hsupp : Function.support V = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ Function.mem_support.mpr (hV_pos ω).ne'
    rw [hsupp, measure_univ]
    exact one_pos)
  have h1 : Integrable (fun ω ↦ V ω / vHat - Real.log (V ω) + (Real.log vHat - 1)) P :=
    ((hV_int.div_const vHat).sub hlog_int).add (integrable_const _)
  have h2 : Integrable (fun ω ↦ V ω / mV - Real.log (V ω) + (Real.log mV - 1)) P :=
    ((hV_int.div_const mV).sub hlog_int).add (integrable_const _)
  have heq1 : (fun ω ↦ qlikeLoss (V ω) vHat) =
      (fun ω ↦ V ω / vHat - Real.log (V ω) + (Real.log vHat - 1)) := by
    ext ω
    rw [qlikeLoss_def, Real.log_div (hV_pos ω).ne' hvHat.ne']
    ring
  have heq2 : (fun ω ↦ qlikeLoss (V ω) mV) =
      (fun ω ↦ V ω / mV - Real.log (V ω) + (Real.log mV - 1)) := by
    ext ω
    rw [qlikeLoss_def, Real.log_div (hV_pos ω).ne' hmV.ne']
    ring
  rw [heq1, heq2, ← integral_sub h1 h2]
  have hdiff : (fun ω ↦ (V ω / vHat - Real.log (V ω) + (Real.log vHat - 1)) -
      (V ω / mV - Real.log (V ω) + (Real.log mV - 1))) =
      (fun ω ↦ V ω * (vHat⁻¹ - mV⁻¹) + (Real.log vHat - Real.log mV)) := by
    ext ω
    simp only [div_eq_mul_inv]
    ring
  rw [hdiff, integral_add (hV_int.mul_const _) (integrable_const _), integral_mul_const,
    integral_const, probReal_univ, one_smul, qlikeLoss_def, Real.log_div hmV.ne' hvHat.ne']
  change mV * (vHat⁻¹ - mV⁻¹) + (Real.log vHat - Real.log mV) =
    mV / vHat - (Real.log mV - Real.log vHat) - 1
  rw [mul_sub, mul_inv_cancel₀ hmV.ne', div_eq_mul_inv]
  ring

/-- Lognormal conditional mean variance forecast
$\widehat{\mathrm{RV}}^f_t = \exp(h_t + \tfrac{1}{2}\sigma^2)$ (`app::estimation` line 3032). -/
def lognormalMeanForecast (h σSq : ℝ) : ℝ :=
  Real.exp (h + σSq / 2)

theorem lognormalMeanForecast_def (h σSq : ℝ) :
    lognormalMeanForecast h σSq = Real.exp (h + σSq / 2) := rfl

/-- Under $z_t \sim \mathcal{N}(h_t, \sigma^2)$, the conditional expectation of $\exp(z_t)$ equals
$\widehat{\mathrm{RV}}^f_t = \exp(h_t + \tfrac{1}{2}\sigma^2)$ (`app::estimation` line 3032). -/
theorem integral_exp_gaussianReal_eq (h : ℝ) (σSq : ℝ≥0) :
    ∫ z, Real.exp z ∂gaussianReal h σSq = lognormalMeanForecast h (σSq : ℝ) := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := h) (v := σSq)) 1
  simpa [mgf, lognormalMeanForecast_def] using hmgf

/-- Rescaling correspondence between the two exponential-link parameterizations $\exp(f/2)$ and
$\exp(f)$ away from numerical clipping, and inequality of their clip ceilings $e^4 < e^5$
(`app::estimation` lines 2924–2931). -/
theorem exp_half_param_eq_and_ceilings (f : ℝ) :
    Real.exp ((2 * f) / 2) = Real.exp f ∧ Real.exp 4 < Real.exp 5 := by
  refine ⟨by ring_nf, Real.exp_lt_exp.mpr (by norm_num)⟩

end ProtocolAndEstimation

/-! ### 2. Piecewise Regime Schedule and Riccati Inversion -/

section ScheduleAndRiccati

/-- Piecewise-constant regime schedule $\mathcal{P}_t(c; b)$ from Eq. (`eq::schedule`): returns
`c k` at the first regime `k` with `t ≤ b k`. -/
def piecewiseSchedule {K : ℕ} (c : Fin K → ℝ) (b : Fin K → ℕ) (t : ℕ) : ℝ :=
  if h : ∃ n : ℕ, ∃ hn : n < K, t ≤ b ⟨n, hn⟩ then
    c ⟨Nat.find h, (Nat.find_spec h).1⟩
  else 0

theorem piecewiseSchedule_def {K : ℕ} (c : Fin K → ℝ) (b : Fin K → ℕ) (t : ℕ) :
    piecewiseSchedule c b t =
      if h : ∃ n : ℕ, ∃ hn : n < K, t ≤ b ⟨n, hn⟩ then
        c ⟨Nat.find h, (Nat.find_spec h).1⟩
      else 0 := rfl

/-- If `b` is ordered and `t ∈ (b_{k-1}, b_k]`, then
`piecewiseSchedule c b t = c k` (`eq::schedule`). -/
theorem piecewiseSchedule_of_mem_Ioc {K : ℕ} (c : Fin K → ℝ) (b : Fin K → ℕ)
    {k : Fin K} {t : ℕ} (ht_hi : t ≤ b k)
    (ht_lo : ∀ j : Fin K, j < k → b j < t) :
    piecewiseSchedule c b t = c k := by
  have hex : ∃ n : ℕ, ∃ hn : n < K, t ≤ b ⟨n, hn⟩ := ⟨k.val, k.isLt, ht_hi⟩
  simp only [piecewiseSchedule_def, hex, ↓reduceDIte]
  congr 1
  ext
  have hle : Nat.find hex ≤ k.val := Nat.find_min' hex ⟨k.isLt, ht_hi⟩
  have hspec := Nat.find_spec hex
  by_contra hne
  have hlt : Nat.find hex < k.val := lt_of_le_of_ne hle hne
  exact not_lt_of_ge hspec.2 (ht_lo ⟨Nat.find hex, hspec.1⟩ hlt)

/-- Kalman predicted variance $P_t = r \frac{\alpha_t^\star}{1 - \alpha_t^\star}$ implied by
target gain $\alpha_t^\star \in (0, 1)$ and observation variance $r > 0$ (`eq::exp1_qfromalpha`). -/
def riccatiPredictedCov (r α : ℝ) : ℝ :=
  r * (α / (1 - α))

theorem riccatiPredictedCov_def (r α : ℝ) :
    riccatiPredictedCov r α = r * (α / (1 - α)) := rfl

/-- Inverted state-innovation variance
$q_t = r \left(\frac{\alpha_{t+1}^\star}{1 - \alpha_{t+1}^\star} - \alpha_t^\star\right)$
from Eq. (`eq::exp1_qfromalpha`). -/
def riccatiInnovationVar (r α_cur α_next : ℝ) : ℝ :=
  r * (α_next / (1 - α_next) - α_cur)

theorem riccatiInnovationVar_def (r α_cur α_next : ℝ) :
    riccatiInnovationVar r α_cur α_next = r * (α_next / (1 - α_next) - α_cur) := rfl

/-- Equivalence
$q_t \ge 0 \iff \alpha_{t+1}^\star \ge \frac{\alpha_t^\star}{1 + \alpha_t^\star}$
for $r > 0$ and $\alpha_t^\star, \alpha_{t+1}^\star \in [0, 1)$
(`app::fixedscore` lines 3079–3080). -/
theorem riccatiInnovationVar_nonneg_iff {r α_cur α_next : ℝ} (hr : 0 < r)
    (hcur0 : 0 ≤ α_cur) (hnext1 : α_next < 1) :
    0 ≤ riccatiInnovationVar r α_cur α_next ↔ α_cur / (1 + α_cur) ≤ α_next := by
  have h1 : 0 < 1 - α_next := sub_pos.mpr hnext1
  have h2 : 0 < 1 + α_cur := by linarith
  rw [riccatiInnovationVar_def, mul_nonneg_iff_of_pos_left hr, sub_nonneg,
    le_div_iff₀ h1, div_le_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- Strict positivity $q_t > 0$ whenever the strict margin
$\alpha_{t+1}^\star > \frac{\alpha_t^\star}{1 + \alpha_t^\star}$ holds (in particular with the
$10^{-4}$ margin of `app::fixedscore`). -/
theorem riccatiInnovationVar_pos_of_margin {r α_cur α_next ε : ℝ} (hr : 0 < r)
    (hcur0 : 0 ≤ α_cur) (hnext1 : α_next < 1) (hε : 0 < ε)
    (hstep : α_cur / (1 + α_cur) + ε ≤ α_next) :
    0 < riccatiInnovationVar r α_cur α_next := by
  have h1 : 0 < 1 - α_next := sub_pos.mpr hnext1
  have h2 : 0 < 1 + α_cur := by linarith
  rw [riccatiInnovationVar_def]
  refine mul_pos hr (sub_pos.mpr ?_)
  rw [lt_div_iff₀ h1]
  have hmul : α_cur + ε * (1 + α_cur) ≤ α_next * (1 + α_cur) := by
    have := (div_le_iff₀ h2).mp (by linarith : α_cur / (1 + α_cur) ≤ α_next - ε)
    nlinarith
  nlinarith

/-- Exact forward Riccati verification (`app::fixedscore` lines 3070–3077): with
$P_t = r \frac{\alpha_t^\star}{1 - \alpha_t^\star}$ and
$q_t = r\left(\frac{\alpha_{t+1}^\star}{1 - \alpha_{t+1}^\star} - \alpha_t^\star\right)$, we have
$P_t / (P_t + r) = \alpha_t^\star$ and $(1 - \alpha_t^\star) P_t + q_t = P_{t+1}$. -/
theorem riccati_inversion_exact {r α_cur α_next : ℝ} (hr : r ≠ 0)
    (hcur1 : α_cur ≠ 1) (hnext1 : α_next ≠ 1) :
    let P_cur := riccatiPredictedCov r α_cur
    let P_next := riccatiPredictedCov r α_next
    let q_cur := riccatiInnovationVar r α_cur α_next
    P_cur / (P_cur + r) = α_cur ∧ (1 - α_cur) * P_cur + q_cur = P_next := by
  intro P_cur P_next q_cur
  have h1c : 1 - α_cur ≠ 0 := sub_ne_zero.mpr hcur1.symm
  have h1n : 1 - α_next ≠ 0 := sub_ne_zero.mpr hnext1.symm
  refine ⟨?_, ?_⟩
  · dsimp only [P_cur, riccatiPredictedCov_def]
    have hden : r * (α_cur / (1 - α_cur)) + r = r / (1 - α_cur) := by
      field_simp [h1c]
      ring
    rw [hden]
    field_simp [hr, h1c]
  · dsimp only [P_cur, P_next, q_cur, riccatiPredictedCov_def, riccatiInnovationVar_def]
    field_simp [h1c, h1n]
    ring

end ScheduleAndRiccati

/-! ### 3. Bivariate Weighted Quadratic State Loss and Scaling Geometry -/

section BivariateQuadraticDesign

/-- Designed weighted quadratic state loss in $\mathbb{R}^2$ from Subsection 6.2 and Appendix B.4
(`subsec::two`, `app::bivariate`):
$L_t(\alpha) = \frac{1}{2} \sum_{j=1}^2 \frac{(\delta_j - (H \alpha)_j)^2}{\Sigma_j}$. -/
def bivariateWeightedLoss {k : ℕ} (SigmaDiag δ : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin k) ℝ)
    (α : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 2, (δ j - (Matrix.toEuclideanLin H α) j) ^ 2 / SigmaDiag j

theorem bivariateWeightedLoss_def {k : ℕ} (SigmaDiag δ : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin k) ℝ)
    (α : EuclideanSpace ℝ (Fin k)) :
    bivariateWeightedLoss SigmaDiag δ H α =
      (1 / 2 : ℝ) * ∑ j : Fin 2, (δ j - (Matrix.toEuclideanLin H α) j) ^ 2 / SigmaDiag j := rfl

/-- Diagonal-gain exact quadratic decomposition (`subsec::two`): when $H = \mathrm{diag}(d)$ with
$d_j = b_j e_j \ne 0$ and $\delta_j = \beta_j e_j$, the unconstrained coordinatewise minimizer is
$\alpha_j^{\mathrm{unc}} = \delta_j / d_j = \beta_j / b_j$. -/
theorem bivariateWeightedLoss_diag_eq (SigmaDiag β e b : Fin 2 → ℝ) (hb : ∀ j, b j ≠ 0)
    (he : ∀ j, e j ≠ 0) (α : EuclideanSpace ℝ (Fin 2)) :
    let d : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j ↦ b j * e j)
    let δ : Fin 2 → ℝ := fun j ↦ β j * e j
    bivariateWeightedLoss SigmaDiag δ (diagLoading d) α =
      (1 / 2 : ℝ) * ∑ j : Fin 2, ((b j * e j) ^ 2 / SigmaDiag j) * (α j - β j / b j) ^ 2 := by
  intro d δ
  rw [bivariateWeightedLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : (Matrix.toEuclideanLin (diagLoading d) α) j = α j * (b j * e j) := by
    have h := hatLambda_diagLoading_eq 0 d α
    have hj := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h) j
    simpa [hatLambda_def, d] using hj
  rw [hd]
  have hbj : b j ≠ 0 := hb j
  have hej : e j ≠ 0 := he j
  dsimp only [δ]
  field_simp [hbj, hej]
  ring

/-- The three score-scaling laws of Subsection 6.2 (`subsec::two`, `app::bivariate`
lines 3196–3199): for $\Sigma = \mathrm{diag}(\tau^2, 1)$ with $\tau \ne 0$ and target speed
$\beta_1$:
1. Unit scaling ($b_1 = \tau^{-2}$) yields $\alpha_1^{\mathrm{unc}} = \beta_1 \tau^2$.
2. Inverse-square-root Fisher scaling ($b_1 = \tau^{-1}$) yields
$\alpha_1^{\mathrm{unc}} = \beta_1 \tau$.
3. Inverse-Fisher scaling ($b_1 = 1$) yields $\alpha_1^{\mathrm{unc}} = \beta_1$. -/
theorem bivariate_scaling_unc_minimizers {τ β₁ : ℝ} (hτ : τ ≠ 0) :
    β₁ / (τ ^ 2)⁻¹ = β₁ * τ ^ 2 ∧
      β₁ / τ⁻¹ = β₁ * τ ∧
      β₁ / (1 : ℝ) = β₁ := by
  refine ⟨?_, ?_, div_one β₁⟩
  · field_simp [hτ]
  · field_simp [hτ]

/-- Common scalar-gain completing-the-square identity for the bivariate weighted quadratic loss:
for $H = d \in \mathbb{R}^{2 \times 1}$ with $\chi = \sum_{j=1}^2 d_j^2 / \Sigma_j > 0$ and
$\zeta = \sum_{j=1}^2 d_j \delta_j / \Sigma_j$, setting $e^{\mathrm{eff}} = \sqrt{\chi}$,
$\delta^{\mathrm{eff}} = \zeta / \sqrt{\chi}$, and
$c = \frac{1}{2}\left(\sum_{j=1}^2 \delta_j^2 / \Sigma_j - \zeta^2 / \chi\right)$ yields
$L_t(\alpha) = \frac{1}{2}(\delta^{\mathrm{eff}} - \alpha_0 e^{\mathrm{eff}})^2 + c$
with $c \ge 0$. -/
theorem bivariate_common_gain_complete_square {SigmaDiag δ : Fin 2 → ℝ}
    (hSigma : ∀ j, 0 < SigmaDiag j) (d : EuclideanSpace ℝ (Fin 2))
    (hχ : 0 < ∑ j : Fin 2, (d j) ^ 2 / SigmaDiag j)
    (α : EuclideanSpace ℝ (Fin 1)) :
    let χ := ∑ j : Fin 2, (d j) ^ 2 / SigmaDiag j
    let ζ := ∑ j : Fin 2, d j * δ j / SigmaDiag j
    let e_eff := Real.sqrt χ
    let δ_eff := ζ / Real.sqrt χ
    let c := (1 / 2 : ℝ) * ((∑ j : Fin 2, (δ j) ^ 2 / SigmaDiag j) - ζ ^ 2 / χ)
    bivariateWeightedLoss SigmaDiag δ (scalarLoading d) α =
      (1 / 2 : ℝ) * (δ_eff - α 0 * e_eff) ^ 2 + c ∧ 0 ≤ c := by
  intro χ ζ e_eff δ_eff c
  have hχ_ne : χ ≠ 0 := hχ.ne'
  refine ⟨?_, ?_⟩
  · rw [bivariateWeightedLoss_def]
    have hload : ∀ j : Fin 2, (Matrix.toEuclideanLin (scalarLoading d) α) j = α 0 * d j := by
      intro j
      have h := hatLambda_scalarLoading_eq 0 d α
      have hj := congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) h) j
      simpa [hatLambda_def] using hj
    have hexpand :
        ∑ j : Fin 2, (δ j - (Matrix.toEuclideanLin (scalarLoading d) α) j) ^ 2 / SigmaDiag j =
          (∑ j : Fin 2, (δ j) ^ 2 / SigmaDiag j) - 2 * α 0 * ζ + (α 0) ^ 2 * χ := by
      simp_rw [hload]
      have hterm : ∀ j : Fin 2, (δ j - α 0 * d j) ^ 2 / SigmaDiag j =
          (δ j) ^ 2 / SigmaDiag j - 2 * α 0 * (d j * δ j / SigmaDiag j) +
            (α 0) ^ 2 * ((d j) ^ 2 / SigmaDiag j) := by
        intro j
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hexpand]
    dsimp only [δ_eff, e_eff, c]
    have h1 : (ζ / Real.sqrt χ - α 0 * Real.sqrt χ) ^ 2 =
        ζ ^ 2 / χ - 2 * α 0 * ζ + (α 0) ^ 2 * χ := by
      have hsq : Real.sqrt χ ^ 2 = χ := Real.sq_sqrt hχ.le
      have hrt_ne : Real.sqrt χ ≠ 0 := (Real.sqrt_pos.mpr hχ).ne'
      field_simp [hrt_ne, hχ_ne]
      rw [hsq]
      ring
    rw [h1]
    ring
  · dsimp only [c]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rw [div_le_iff₀ hχ]
    have h0 : 0 < SigmaDiag 0 := hSigma 0
    have h1 : 0 < SigmaDiag 1 := hSigma 1
    dsimp only [ζ, χ]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hcs : ((d 0 * δ 0 / SigmaDiag 0 + d 1 * δ 1 / SigmaDiag 1) ^ 2) *
          (SigmaDiag 0 * SigmaDiag 1) ≤
        ((δ 0) ^ 2 / SigmaDiag 0 + (δ 1) ^ 2 / SigmaDiag 1) *
          ((d 0) ^ 2 / SigmaDiag 0 + (d 1) ^ 2 / SigmaDiag 1) * (SigmaDiag 0 * SigmaDiag 1) := by
      have hlhs : (d 0 * δ 0 / SigmaDiag 0 + d 1 * δ 1 / SigmaDiag 1) ^ 2 *
            (SigmaDiag 0 * SigmaDiag 1) =
          (d 0 * δ 0 * SigmaDiag 1 + d 1 * δ 1 * SigmaDiag 0) ^ 2 /
            (SigmaDiag 0 * SigmaDiag 1) := by
        field_simp [h0.ne', h1.ne']
      have hrhs : ((δ 0) ^ 2 / SigmaDiag 0 + (δ 1) ^ 2 / SigmaDiag 1) *
          ((d 0) ^ 2 / SigmaDiag 0 + (d 1) ^ 2 / SigmaDiag 1) * (SigmaDiag 0 * SigmaDiag 1) =
          ((d 0) ^ 2 * SigmaDiag 1 + (d 1) ^ 2 * SigmaDiag 0) *
            ((δ 0) ^ 2 * SigmaDiag 1 + (δ 1) ^ 2 * SigmaDiag 0) /
            (SigmaDiag 0 * SigmaDiag 1) := by
        field_simp [h0.ne', h1.ne']
      rw [hlhs, hrhs]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg h0.le h1.le)
      nlinarith [sq_nonneg (d 0 * δ 1 - d 1 * δ 0), mul_nonneg h0.le h1.le]
    exact le_of_mul_le_mul_right hcs (mul_pos h0 h1)

end BivariateQuadraticDesign

/-! ### 4. Exponential-Family Natural-Parameter Convexity -/

section ExponentialFamilyConvexity

/-- Negative log-likelihood
$-\log p(y \mid \eta) = A(\eta) - \langle \eta, T(y) \rangle - \log h(y)$
of a canonical exponential family parameterized by its natural parameter $\eta$
(`rem::convexity_scope`). -/
def expFamilyNegLogLik {𝒴 : Type*} {m : ℕ} (h : 𝒴 → ℝ)
    (T : 𝒴 → EuclideanSpace ℝ (Fin m)) (A : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : 𝒴) (η : EuclideanSpace ℝ (Fin m)) : ℝ :=
  A η - inner ℝ η (T y) - Real.log (h y)

theorem expFamilyNegLogLik_def {𝒴 : Type*} {m : ℕ} (h : 𝒴 → ℝ)
    (T : 𝒴 → EuclideanSpace ℝ (Fin m)) (A : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : 𝒴) (η : EuclideanSpace ℝ (Fin m)) :
    expFamilyNegLogLik h T A y η = A η - inner ℝ η (T y) - Real.log (h y) := rfl

/-- When the log-partition function $A$ is convex on $S$, the exponential-family negative
log-likelihood is convex in the natural parameter $\eta$ on $S$ (`rem::convexity_scope`). -/
theorem convexOn_expFamilyNegLogLik {𝒴 : Type*} {m : ℕ} (h : 𝒴 → ℝ)
    (T : 𝒴 → EuclideanSpace ℝ (Fin m)) {A : EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hA : ConvexOn ℝ S A) (y : 𝒴) :
    ConvexOn ℝ S (expFamilyNegLogLik h T A y) := by
  refine ⟨hA.1, fun x hx z hz a b ha hb hab ↦ ?_⟩
  have hineq := hA.2 hx hz ha hb hab
  have hlog : Real.log (h y) = (a + b) * Real.log (h y) := by rw [hab, one_mul]
  simp only [expFamilyNegLogLik_def, inner_add_left, inner_smul_left, conj_trivial,
    smul_eq_mul] at hineq ⊢
  linarith

/-- When $A$ is $\mu$-strongly convex on $S$, the exponential-family negative log-likelihood is
$\mu$-strongly convex in $\eta$ on $S$, and transfers to gain space with sharp singular-value
modulus $\mu \sigma_{\min}(H)^2$ (`rem::convexity_scope`, `prop::convexity_transfer`). -/
theorem strongConvexOn_expFamilyNegLogLik_comp_hatLambda {𝒴 : Type*} {m k : ℕ} (h : 𝒴 → ℝ)
    (T : 𝒴 → EuclideanSpace ℝ (Fin m)) {A : EuclideanSpace ℝ (Fin m) → ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {μ : ℝ}
    (hA : StrongConvexOn (reachableSet b H 𝒜) μ A) (h𝒜 : Convex ℝ 𝒜) (hμ : 0 ≤ μ) (y : 𝒴) :
    StrongConvexOn 𝒜 (μ * H.minSingularValue ^ 2)
      (fun α ↦ expFamilyNegLogLik h T A y (hatLambda b H α)) := by
  have hA_sc : StrongConvexOn (reachableSet b H 𝒜) μ (expFamilyNegLogLik h T A y) := by
    refine ⟨hA.1, fun x hx z hz a b' ha hb hab ↦ ?_⟩
    have hineq := hA.2 hx hz ha hb hab
    have hlog : Real.log (h y) = (a + b') * Real.log (h y) := by rw [hab, one_mul]
    simp only [expFamilyNegLogLik_def, inner_add_left, inner_smul_left, conj_trivial,
      smul_eq_mul] at hineq ⊢
    linarith
  exact strongConvexOn_comp_hatLambda_minSingularValue hA_sc h𝒜 hμ

end ExponentialFamilyConvexity

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- Lower endpoint vector $(0.05, 0.05)$ of the 2-dimensional gain box (`def::gain_policy`). -/
def witnessLower : Fin 2 → ℝ := fun _ ↦ (1 / 20 : ℝ)
/-- Upper endpoint vector $(0.95, 0.95)$ of the 2-dimensional gain box (`def::gain_policy`). -/
def witnessUpper : Fin 2 → ℝ := fun _ ↦ (19 / 20 : ℝ)
/-- Concrete 2-dimensional bounded gain box $[0.05, 0.95]^2 \subset \mathbb{R}^2$
(`def::gain_policy`). -/
def witnessGainSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {α | ∀ j, α j ∈ Set.Icc (witnessLower j) (witnessUpper j)}

/-- Interior localization $\mathcal{A}_{0.05} = [0.095, 0.905]^2 \subset (0.05, 0.95)^2$
(`rem::geometry_constants`). -/
def witnessLocSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  locBox witnessLower witnessUpper (1 / 20 : ℝ)

/-- Verification that `[0.05, 0.95]^2` is an admissible gain set (`def::gain_policy`) and
`locBox [0.05, 0.95]^2 0.05` is non-empty, compact, convex, and strictly interior, with
logistic potential modulus $\sigma_\Psi = 4 / 0.9 > 0$ and finite Bregman diameter
(`rem::geometry_constants`). -/
theorem witness_gainSet_and_locBox_props :
    IsAdmissibleGainSet witnessGainSet ∧
      witnessLocSet.Nonempty ∧
      IsCompact witnessLocSet ∧
      Convex ℝ witnessLocSet ∧
      witnessLocSet ⊆ boxOpen (fun j ↦ Set.Ioo (witnessLower j) (witnessUpper j)) ∧
      StrongConvexOn witnessLocSet
        (logisticStrongConvexModulus (by decide : 0 < 2) witnessLower witnessUpper)
        (linkPotential (logisticLink witnessLower witnessUpper)
          (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))) ∧
      HasFiniteBregmanDiam
        (linkPotential (logisticLink witnessLower witnessUpper)
          (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))))
        witnessLocSet := by
  have hLH : ∀ j : Fin 2, witnessLower j < witnessUpper j := fun _ ↦ by
    dsimp [witnessLower, witnessUpper]; norm_num
  have hle : ∀ j : Fin 2, witnessLower j ≤ witnessUpper j := fun j ↦ (hLH j).le
  have hε0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hε1 : (1 / 20 : ℝ) ≤ 1 / 2 := by norm_num
  have hα₀ : (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) ∈
      boxOpen (fun j ↦ Set.Ioo (witnessLower j) (witnessUpper j)) := by
    intro j
    dsimp [witnessLower, witnessUpper]
    constructor <;> norm_num
  refine ⟨isAdmissibleGainSet_boxIcc hLH,
    nonempty_locBox hle hε1,
    isCompact_locBox witnessLower witnessUpper (1 / 20 : ℝ),
    convex_locBox witnessLower witnessUpper (1 / 20 : ℝ),
    locBox_subset_boxOpen hLH hε0,
    strongConvexOn_locBox_logisticLink (by decide : 0 < 2) hLH hα₀ hε0,
    hasFiniteBregmanDiam_iff.mpr
      ⟨(∑ j : Fin 2, (witnessUpper j - witnessLower j)) * Real.log ((1 / 20 : ℝ)⁻¹), ?_⟩⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact bregmanDivergence_logisticLink_le_inv_of_mem_locBox hLH hα₀ hε0 hx hy

/-- Joint non-vacuity of the main dynamic-regret theorems (`thm:dynamic_regret_biom`,
`eq:dynamic_regret_sqrt_stepsize`, `thm:dynamic_regret_dmd`, `cor::dmd_sqrt`,
`cor::dmd_coupled`): on the 2-dimensional logistic-link interior box
$\mathcal{K} = [0.095, 0.905]^2$, a non-constant comparator sequence $\gamma_t \in \mathcal{K}$
($\gamma_1 \ne \gamma_2$), clipped mirror iterates $\alpha_t \in \mathcal{K}$, and strictly
convex bivariate quadratic losses $\ell_t(\alpha) = \frac{1}{2} \|\alpha - \gamma_t\|^2$ with
non-zero gradients $g_t \ne 0$ jointly satisfy all theorem hypotheses with strictly positive
Bregman path variation $V_2^{\Psi_g, \mathcal{K}}(\gamma) > 0$. -/
theorem joint_dynamic_regret_intended_domain_witness :
    let α₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    let Ψ := linkPotential (logisticLink witnessLower witnessUpper) α₀
    let σ_Ψ := logisticStrongConvexModulus (by decide : 0 < 2) witnessLower witnessUpper
    let γ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ 1 then WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 5 : ℝ))
      else WithLp.toLp 2 (fun _ : Fin 2 ↦ (4 / 5 : ℝ))
    let ℓ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ (1 / 2 : ℝ) * ‖x - γ t‖ ^ 2
    ∃ (α g : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < σ_Ψ ∧
      HasFiniteBregmanDiam Ψ witnessLocSet ∧
      0 < bregmanPathVariation Ψ witnessLocSet γ 2 ∧
      (∀ t ∈ Finset.Icc 1 2, α t ∈ witnessLocSet ∧ γ t ∈ witnessLocSet ∧
        ConvexOn ℝ witnessLocSet (ℓ t) ∧
        innerSL ℝ (g t) ∈ restrictedSubdiff witnessLocSet (ℓ t) (α t) ∧
        g t ≠ 0) ∧
      ∑ t ∈ Finset.Icc 1 2, (ℓ t (α t) - ℓ t (γ t)) ≤
        (∑ j : Fin 2, (witnessUpper j - witnessLower j)) * Real.log ((1 / 20 : ℝ)⁻¹) / (1 / 2 : ℝ) +
          ∑ t ∈ Finset.Icc 2 2, bregmanPathInc Ψ witnessLocSet (γ t) (γ (t - 1)) / (1 / 2 : ℝ) +
          (1 / (2 * σ_Ψ)) * ∑ t ∈ Finset.Icc 1 2, (1 / 2 : ℝ) * ‖g t‖ ^ 2 := by
  intro α₀ Ψ σ_Ψ γ ℓ
  have hLH : ∀ j : Fin 2, witnessLower j < witnessUpper j := fun _ ↦ by
    dsimp [witnessLower, witnessUpper]; norm_num
  have hε0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hε1 : (1 / 20 : ℝ) ≤ 1 / 2 := by norm_num
  have hα₀ : α₀ ∈ boxOpen (fun j ↦ Set.Ioo (witnessLower j) (witnessUpper j)) := by
    intro j; dsimp [α₀, witnessLower, witnessUpper]; constructor <;> norm_num
  obtain ⟨_, _, _, hconv, hsub, hΨ_sc, hfin⟩ := witness_gainSet_and_locBox_props
  have hσ_pos : 0 < σ_Ψ := logisticStrongConvexModulus_pos (by decide : 0 < 2) hLH
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 5 : ℝ))
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (4 / 5 : ℝ))
  have hu₁ : u₁ ∈ witnessLocSet := by
    rw [witnessLocSet, mem_locBox]
    intro j; dsimp [u₁, witnessLower, witnessUpper]; constructor <;> norm_num
  have hu₂ : u₂ ∈ witnessLocSet := by
    rw [witnessLocSet, mem_locBox]
    intro j; dsimp [u₂, witnessLower, witnessUpper]; constructor <;> norm_num
  have hγ_mem : ∀ t, γ t ∈ witnessLocSet := fun t ↦ by
    dsimp only [γ]; split_ifs <;> assumption
  have hΨ_diff : ∀ x ∈ witnessLocSet, DifferentiableAt ℝ Ψ x := fun x hx ↦
    differentiableAt_linkPotential (isC1GainLink_logisticLink hLH) hα₀ (hsub hx)
  have hV_pos : 0 < bregmanPathVariation Ψ witnessLocSet γ 2 := by
    rw [bregmanPathVariation_def, Finset.Icc_self, Finset.sum_singleton]
    have hγ2 : γ 2 = u₂ := by dsimp [γ]
    have hγ1 : γ 1 = u₁ := by dsimp [γ]
    rw [hγ2, hγ1]
    have hΨ_conv : ConvexOn ℝ witnessLocSet Ψ :=
      (strictConvexOn_linkPotential (isC1GainLink_logisticLink hLH) hα₀).convexOn.subset
        hsub hconv
    have hbdd : BddAbove ((fun β ↦ bregmanDivergence Ψ u₂ β - bregmanDivergence Ψ u₁ β) ''
        witnessLocSet) := by
      refine ⟨bregmanDiam Ψ witnessLocSet, ?_⟩
      rintro _ ⟨β, hβ, rfl⟩
      have h1 := bregmanDivergence_nonneg_of_convexOn hΨ_conv hΨ_diff hu₁ hβ
      have h2 := bregmanDivergence_le_bregmanDiam hfin hu₂ hβ
      linarith
    have hbd : bregmanDivergence Ψ u₂ u₁ ≤ bregmanPathInc Ψ witnessLocSet u₂ u₁ :=
      bregmanDivergence_le_bregmanPathInc hbdd hu₁
    have hdiv_pos : 0 < bregmanDivergence Ψ u₂ u₁ := by
      have hconv_eq := bregmanDivergence_logisticLink_eq hLH hα₀ (hsub hu₂) (hsub hu₁)
      rw [hconv_eq, Fin.sum_univ_two]
      have hterm : ∀ j : Fin 2, 0 <
          (u₂ j - witnessLower j) *
            Real.log ((u₂ j - witnessLower j) / (u₁ j - witnessLower j)) +
          (witnessUpper j - u₂ j) *
            Real.log ((witnessUpper j - u₂ j) / (witnessUpper j - u₁ j)) := by
        intro j
        dsimp [u₁, u₂, witnessLower, witnessUpper]
        norm_num
        have hlog1 : (1 : ℝ) < Real.log 5 := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num))
        rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
        linarith
      linarith [hterm 0, hterm 1]
    linarith
  let a_lo : Fin 2 → ℝ := fun j ↦ witnessLower j + (1 / 20 : ℝ) * (witnessUpper j - witnessLower j)
  let a_hi : Fin 2 → ℝ := fun j ↦ witnessUpper j - (1 / 20 : ℝ) * (witnessUpper j - witnessLower j)
  have hab : ∀ j, a_lo j ≤ a_hi j := fun j ↦ by
    dsimp [a_lo, a_hi, witnessLower, witnessUpper]; norm_num
  have hbox_eq : witnessLocSet =
      {x : EuclideanSpace ℝ (Fin 2) | ∀ j, x j ∈ Set.Icc (a_lo j) (a_hi j)} := rfl
  let step : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun x t ↦
    clipBox a_lo a_hi (vecLink (logisticLink witnessLower witnessUpper)
      (vecInvLink (logisticLink witnessLower witnessUpper) x - (1 / 2 : ℝ) • (x - γ t)))
  let α : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec u₂ (fun t cur ↦ step cur t)
  have hα_mem : ∀ t, α t ∈ witnessLocSet := by
    intro t
    induction t with
    | zero => exact hu₂
    | succ t _ =>
      rw [hbox_eq]
      exact clipBox_mem_box hab _
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ α t - γ t
  have hℓ_grad : ∀ t x, HasGradientAt (ℓ t) (x - γ t) x := by
    intro t x
    have hf := (TauCeti.hasFDerivAt_norm_sq_sub (γ t) x).const_mul (1 / 2 : ℝ)
    have hgrad := hasFDerivAt_iff_hasGradientAt.mp hf
    have hvec : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        ((1 / 2 : ℝ) • (2 : ℕ) • innerSL ℝ (x - γ t)) = x - γ t := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      rw [LinearIsometryEquiv.apply_symm_apply, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
      norm_num
      rfl
    rwa [hvec] at hgrad
  have hℓ_conv : ∀ t, ConvexOn ℝ witnessLocSet (ℓ t) := fun t ↦ by
    refine ⟨hconv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsplit : (a • x + b • y) - γ t = a • (x - γ t) + b • (y - γ t) := by
      calc (a • x + b • y) - γ t = (a • x + b • y) - (a + b) • γ t := by rw [hab, one_smul]
        _ = a • (x - γ t) + b • (y - γ t) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖(a • x + b • y) - γ t‖ ≤ a * ‖x - γ t‖ + b * ‖y - γ t‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : (a * ‖x - γ t‖ + b * ‖y - γ t‖) ^ 2 ≤ a * ‖x - γ t‖ ^ 2 + b * ‖y - γ t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - γ t‖ - ‖y - γ t‖), mul_nonneg ha hb]
    have hsq2 : ‖(a • x + b • y) - γ t‖ ^ 2 ≤ (a * ‖x - γ t‖ + b * ‖y - γ t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp only [ℓ, smul_eq_mul]
    linarith
  have hg_mem : ∀ t, innerSL ℝ (g t) ∈ restrictedSubdiff witnessLocSet (ℓ t) (α t) := fun t ↦
    hasGradientAt_mem_restrictedSubdiff (hℓ_conv t) (hα_mem t) (hℓ_grad t (α t))
  have hα1_coord : α 1 0 = max (19 / 200)
      (min (181 / 200) (1 / 20 + 9 / 10 *
        (1 / (1 + Real.exp (-(Real.log 5 - 3 / 10)))))) := by
    have hstep1 : α 1 = step u₂ 0 := rfl
    rw [hstep1]
    have hinv : invCoord (logisticLink witnessLower witnessUpper 0) (u₂ 0) =
        Real.log ((u₂ 0 - witnessLower 0) / (witnessUpper 0 - u₂ 0)) :=
      invCoord_logisticLink 0 (hsub hu₂ 0)
    dsimp only [step]
    rw [clipBox_apply, vecLink_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecInvLink_apply, hinv, logisticLink_def]
    dsimp [a_lo, a_hi, u₂, γ, witnessLower, witnessUpper]
    rw [Real.sigmoid_def, one_div]
    norm_num
  have hg1_ne : g 1 ≠ 0 := by
    intro h0
    have hγ1 : γ 1 = u₁ := by dsimp [γ]
    have hα1_eq : α 1 = u₁ := by dsimp [g] at h0; rw [hγ1, sub_eq_zero] at h0; exact h0
    have hcoord : α 1 0 = 1 / 5 := by
      simpa [u₁] using congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) hα1_eq) 0
    rw [hα1_coord] at hcoord
    have hexp_pos : 0 < Real.exp (-(Real.log 5 - 3 / 10)) := Real.exp_pos _
    have hlog : (1 : ℝ) < Real.log 5 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num))
    have hexp_lt : Real.exp (-(Real.log 5 - 3 / 10)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hfrac_gt : (1 / 2 : ℝ) < 1 / (1 + Real.exp (-(Real.log 5 - 3 / 10))) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hmax_gt : (1 / 2 : ℝ) < max (19 / 200)
        (min (181 / 200) (1 / 20 + 9 / 10 *
          (1 / (1 + Real.exp (-(Real.log 5 - 3 / 10)))))) :=
      lt_max_of_lt_right (lt_min (by norm_num) (by linarith))
    linarith
  have hg2_ne : g 2 ≠ 0 := by
    intro h0
    have hγ2 : γ 2 = u₂ := by dsimp [γ]
    have hα2_eq : α 2 = u₂ := by dsimp [g] at h0; rw [hγ2, sub_eq_zero] at h0; exact h0
    have hcoord : α 2 0 = 4 / 5 := by
      simpa [u₂] using congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) hα2_eq) 0
    have hstep2 : α 2 = step (α 1) 1 := rfl
    rw [hstep2] at hcoord
    have hinv : invCoord (logisticLink witnessLower witnessUpper 0) (α 1 0) =
        Real.log ((α 1 0 - witnessLower 0) / (witnessUpper 0 - α 1 0)) :=
      invCoord_logisticLink 0 (hsub (hα_mem 1) 0)
    dsimp only [step] at hcoord
    rw [clipBox_apply, vecLink_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecInvLink_apply, hinv, logisticLink_def] at hcoord
    dsimp [a_lo, a_hi, γ, witnessLower, witnessUpper] at hcoord
    rw [Real.sigmoid_def] at hcoord
    norm_num at hcoord
    set z := Real.log ((α 1 0 - 1 / 20) / (19 / 20 - α 1 0)) - 1 / 2 * (α 1 0 - 1 / 5)
    have hneg : 1 / 2 * ((α 1 0) - 1 / 5) -
        Real.log (((α 1 0) - 1 / 20) / (19 / 20 - (α 1 0))) = -z := by
      dsimp only [z]; ring
    rw [hneg, ← one_div] at hcoord
    have hclip_eq :
        max (19 / 200) (min (181 / 200) (1 / 20 + 9 / 10 * (1 / (1 + Real.exp (-z))))) =
          4 / 5 := hcoord
    have hmin_eq : min (181 / 200) (1 / 20 + 9 / 10 * (1 / (1 + Real.exp (-z)))) = 4 / 5 := by
      by_cases hle : min (181 / 200) (1 / 20 + 9 / 10 * (1 / (1 + Real.exp (-z)))) ≤ 19 / 200
      · rw [max_eq_left hle] at hclip_eq; norm_num at hclip_eq
      · push Not at hle; rw [max_eq_right hle.le] at hclip_eq; exact hclip_eq
    have hinner_eq : 1 / 20 + 9 / 10 * (1 / (1 + Real.exp (-z))) = 4 / 5 := by
      by_cases hle : 181 / 200 ≤ 1 / 20 + 9 / 10 * (1 / (1 + Real.exp (-z)))
      · rw [min_eq_left hle] at hmin_eq; norm_num at hmin_eq
      · push Not at hle; rw [min_eq_right hle.le] at hmin_eq; exact hmin_eq
    have hexp_z : Real.exp (-z) = 1 / 5 := by
      have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos _
      have hden : 1 + Real.exp (-z) ≠ 0 := by linarith
      field_simp [hden] at hinner_eq
      linarith
    have hz_eq : z = Real.log 5 := by
      have h1 : -z = Real.log (1 / 5) := by rw [← hexp_z, Real.log_exp]
      rw [one_div, Real.log_inv] at h1
      linarith
    have hα1_lt : α 1 0 < 4 / 5 := by
      rw [hα1_coord]
      refine max_lt (by norm_num) (min_lt_iff.mpr (Or.inr ?_))
      have hexp_pos : 0 < Real.exp (-(Real.log 5 - 3 / 10)) := Real.exp_pos _
      have hfrac : 1 / (1 + Real.exp (-(Real.log 5 - 3 / 10))) < 5 / 6 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hgt : (1 / 5 : ℝ) < Real.exp (-(Real.log 5 - 3 / 10)) := by
          rw [neg_sub, Real.exp_sub, Real.exp_log (by norm_num)]
          have hexp3 : (1 : ℝ) < Real.exp (3 / 10) := Real.one_lt_exp_iff.mpr (by norm_num)
          linarith
        linarith
      linarith
    have hα1_gt_half : (1 / 2 : ℝ) < α 1 0 := by
      rw [hα1_coord]
      refine lt_max_of_lt_right (lt_min (by norm_num) ?_)
      have hexp_pos : 0 < Real.exp (-(Real.log 5 - 3 / 10)) := Real.exp_pos _
      have hlog : (1 : ℝ) < Real.log 5 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num))
      have hexp_lt : Real.exp (-(Real.log 5 - 3 / 10)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hfrac : (1 / 2 : ℝ) < 1 / (1 + Real.exp (-(Real.log 5 - 3 / 10))) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      linarith
    have hlog_lt : Real.log ((α 1 0 - 1 / 20) / (19 / 20 - α 1 0)) < Real.log 5 := by
      refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_lt_iff₀ (by linarith)]
      linarith
    dsimp only [z] at hz_eq
    linarith
  have hall : ∀ t ∈ Finset.Icc 1 2, α t ∈ witnessLocSet ∧ γ t ∈ witnessLocSet ∧
      ConvexOn ℝ witnessLocSet (ℓ t) ∧
      innerSL ℝ (g t) ∈ restrictedSubdiff witnessLocSet (ℓ t) (α t) ∧
      g t ≠ 0 := by
    intro t ht
    fin_cases ht
    · exact ⟨hα_mem 1, hγ_mem 1, hℓ_conv 1, hg_mem 1, hg1_ne⟩
    · exact ⟨hα_mem 2, hγ_mem 2, hℓ_conv 2, hg_mem 2, hg2_ne⟩
  refine ⟨α, g, hσ_pos, hfin, hV_pos, hall, ?_⟩
  exact dynamic_regret_omd_logistic_clipBox (by decide : 0 < 2) hLH hα₀ hε0 hε1
    (by decide : 1 ≤ 2) (fun _ _ ↦ by norm_num) (fun _ _ _ _ _ ↦ le_rfl)
    (hα_mem 1) (fun _ _ ↦ rfl) (fun t ht ↦ (hall t ht).2.2.2.1) (fun t ht ↦ (hall t ht).2.1)

end IntendedDomainWitnesses

end

end Papers.arxiv_2608_09218
