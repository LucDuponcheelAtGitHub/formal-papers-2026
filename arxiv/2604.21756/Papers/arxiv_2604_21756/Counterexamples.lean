module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gossrin Jean-Marc Bomisso, Ali Ouattara
   Kouma, Marie Esther Anassé, "Maximum principle and local stability for a class of coupled
   nonlinear thermo--reaction--phase systems", arXiv:2604.21756,
   https://arxiv.org/abs/2604.21756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21756.LocalStability

import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Intended-Domain Non-Vacuity Witness & Sharp PDE/Sobolev Counterexamples

Provides:
* `Papers.arxiv_2604_21756.exists_nondegenerate_admissible_equilibrium`: Joint inhabitation of
  `(H1)`–`(H10)`, `InAdmissibleDomain`, and `0 < poincareMeanZeroConst Ω_open` on a connected
  bounded $C^{1,1}$ ball (`TauCeti.PDE.isC11Domain_ball`) with non-constant conductivity
  $k(\phi) = 1 + \frac{\phi^2}{1 + \phi^2}$, Arrhenius rates `arrheniusKd`/`arrheniusKr`, and
  double-well potential `doubleWellF`.
* `Papers.arxiv_2604_21756.erratum_remark44_second_deriv_factor`: Counterexample for Remark 4.4
  (`README.md#formalization-notes` §1) showing $F''(0) = \frac{1}{2} \ne 1$.
* `Papers.arxiv_2604_21756.erratum_step6_thermal_mean_not_conserved`: Concrete weak solution
  $(\theta, c, \phi)$ of `IsThermoReactionPhaseSolution` on the connected bounded $C^{1,1}$ ball
  $\Omega = B(0, 1) \subset \mathbb{R}^1$ satisfying all standing hypotheses `(H1)`–`(H10)` and
  `InAdmissibleDomain` along $[0, \mathcal{T}]$, with $\int_\Omega u_0\,dx = 0$ yet
  $\int_\Omega u(t)\,dx \ne 0$ for all $t \in (0, \mathcal{T}]$ (`README.md#formalization-notes`
  §2).
* `Papers.arxiv_2604_21756.erratum_step5_reaction_destabilization_unweighted_energy`: Concrete
  mean-zero Sobolev perturbation $(u_0, v_0, 0)$ built from $f(x) = x_0 - \frac{1}{2}$ in
  `TauCeti.W1p volume Ω_open 2` on $\Omega = (0, 1) \subset \mathbb{R}^1$ with genuine distinct
  activation-energy Arrhenius rates ($E_d = 1, E_r = 300$), satisfying all standing hypotheses
  `(H1)`–`(H10)` and $\|u_0\|_{L^2} + \|v_0\|_{L^2} + \|w_0\|_{H^1} \le \delta$ for arbitrary
  $\delta > 0$, on which both the linearized and exact nonlinear initial dissipation rates of
  `relativeEnergy` are strictly positive (`README.md#formalization-notes` §3).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21756

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section NonVacuityAndCounterexamples

/-- Shared benchmark equilibrium $(\bar\theta, \bar c, \bar\phi) =
(1, \frac{17}{125}, \frac{1}{10})$ with exponential Arrhenius rates $K_d, K_r$, double-well
potential `doubleWellF`, and coupling margin $m_F$. -/
private lemma benchmark_equilibrium_props :
    HasKineticRateBounds (arrheniusKd (108 / 125) 1 1) (arrheniusKr (17 / 125) 1 1) ∧
    IsDoubleWellPotential doubleWellF ∧
    0 < doubleWellFSecondDeriv (1 / 10) / 4 ∧
    (∀ z : ℝ, |z| ≤ 1 / 10 →
      2 * (doubleWellFSecondDeriv (1 / 10) / 4) * z ^ 2 ≤
        (doubleWellFDeriv (1 / 10 + z) - doubleWellFDeriv (1 / 10)) * z) ∧
    InAdmissibleDomain 1 (17 / 125) (1 / 10) ∧
    (0 < (1 : ℝ) ∧ 0 ≤ (17 / 125 : ℝ) ∧ (17 / 125 : ℝ) ≤ 1 ∧
      0 ≤ (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ 1 ∧
      reactionRate 1 1 (arrheniusKd (108 / 125) 1 1) (arrheniusKr (17 / 125) 1 1) 1 (17 / 125) =
        0 ∧
      deriv doubleWellF (1 / 10) = 1 * (17 / 125 - 1 / 10)) ∧
    0 < deriv (deriv doubleWellF) (1 / 10) := by
  have hF_deriv_eq : deriv doubleWellF = doubleWellFDeriv := by
    ext y; exact (hasDerivAt_doubleWellF y).deriv
  have hF2_val : deriv (deriv doubleWellF) (1 / 10 : ℝ) = 23 / 100 := by
    rw [hF_deriv_eq, (hasDerivAt_doubleWellFDeriv (1 / 10 : ℝ)).deriv, doubleWellFSecondDeriv_def]
    norm_num
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact arrhenius_hasKineticRateBounds (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one zero_lt_one
  · rw [doubleWellFSecondDeriv_def]; norm_num
  · intro z hz
    have hdiff : doubleWellFDeriv (1 / 10 + z) - doubleWellFDeriv (1 / 10) =
        z * (23 / 100 - 6 / 5 * z + z ^ 2) := by
      rw [doubleWellFDeriv_def, doubleWellFDeriv_def]; ring
    rw [hdiff, doubleWellFSecondDeriv_def]
    rw [abs_le] at hz
    have hpos : 0 ≤ 23 / 200 - 6 / 5 * z + z ^ 2 := by nlinarith
    have hzsq : 0 ≤ z ^ 2 := sq_nonneg z
    nlinarith
  · rw [inAdmissibleDomain_iff]; norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [reactionRate_def, arrheniusKd_def, arrheniusKr_def]; ring
    · rw [hF_deriv_eq, doubleWellFDeriv_def]; norm_num
  · linarith

/-- **Intended-domain non-vacuity witness**: On the 1D connected bounded $C^{1,1}$ ball
$\Omega = B(0, 1) \subset \mathbb{R}^1$ (`TauCeti.PDE.isC11Domain_ball`), with non-constant
conductivity $k(\phi) = 1 + \frac{\phi^2}{1 + \phi^2}$, exponential Arrhenius rates $K_d, K_r$,
double-well potential $F(\phi) = \frac{1}{4}\phi^2(1 - \phi)^2$, and interior equilibrium
$(\bar\theta, \bar c, \bar\phi) = (1, \frac{17}{125}, \frac{1}{10})$, all hypotheses
`(H1)`–`(H10)`, `InAdmissibleDomain`, and `0 < poincareMeanZeroConst Ω_open` are jointly
satisfied. -/
theorem exists_nondegenerate_admissible_equilibrium :
    ∃ (Ω_open : Opens (EuclideanSpace ℝ (Fin 1)))
      (k K_d K_r F : ℝ → ℝ)
      (θ_bar c_bar φ_bar m_F : ℝ)
      (c₀ φ₀ : TauCeti.W1p volume Ω_open 2),
      TauCeti.PDE.IsC11Domain zero_lt_one (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      0 < poincareMeanZeroConst Ω_open ∧
      HasConductivityBounds k ∧
      HasKineticRateBounds K_d K_r ∧
      IsDoubleWellPotential F ∧
      HasPositiveParameters 1 1 1 1 1 1 1 1 0 1 1 ∧
      HasThermalSourceBounds (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) 1 (fun _ _ ↦ 0) ∧
      HasAdmissibleInitialData Ω_open (fun _ ↦ θ_bar) c₀ φ₀ ∧
      HasStabilityHypotheses Ω_open 1 1 1 1 1 1 1 1 0 1 1 1 2 m_F
        K_d K_r F (fun _ _ ↦ 0) (fun _ ↦ θ_bar) θ_bar c_bar φ_bar ∧
      InAdmissibleDomain θ_bar c_bar φ_bar := by
  obtain ⟨hK, hF, _, _, hadm, hH8, hF2⟩ := benchmark_equilibrium_props
  let Ω_open : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨by simp [Ω_open, measure_ball_lt_top]⟩
  have hΩ_c11 : TauCeti.PDE.IsC11Domain zero_lt_one (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) :=
    TauCeti.PDE.isC11Domain_ball zero_lt_one (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one
  have hΩ_conn : IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected
  let k : ℝ → ℝ := fun s ↦ 1 + s ^ 2 / (1 + s ^ 2)
  let c₀ : TauCeti.W1p volume Ω_open 2 := TauCeti.W1p.const (17 / 125 : ℝ)
  let φ₀ : TauCeti.W1p volume Ω_open 2 := TauCeti.W1p.const (1 / 10 : ℝ)
  refine ⟨Ω_open, k, arrheniusKd (108 / 125) 1 1, arrheniusKr (17 / 125) 1 1, doubleWellF,
    1, 17 / 125, 1 / 10, doubleWellFSecondDeriv (1 / 10) / 4, c₀, φ₀,
    hΩ_c11, hΩ_conn, poincareMeanZeroConst_pos_of_isC11Domain zero_lt_one hΩ_c11 hΩ_conn,
    ?_, hK, hF, ?_, ?_, ?_, ?_, hadm⟩
  · have hk_c1 : ContDiff ℝ 1 k :=
      contDiff_const.add ((contDiff_id.pow 2).div
        (contDiff_const.add (contDiff_id.pow 2)) fun s ↦ by positivity)
    refine ⟨hk_c1, 1, 2, zero_lt_one, by norm_num, fun s ↦ ?_⟩
    dsimp [k]
    have hs : 0 ≤ s ^ 2 := sq_nonneg s
    have hd : 0 < 1 + s ^ 2 := by linarith
    constructor
    · linarith [div_nonneg hs hd.le]
    · have : s ^ 2 / (1 + s ^ 2) ≤ 1 := (div_le_one hd).mpr (by linarith)
      linarith
  · rw [hasPositiveParameters_iff]; norm_num
  · exact ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num⟩
  · refine ⟨memLp_const (1 : ℝ), ⟨1, 1, zero_lt_one, Eventually.of_forall fun _ ↦ by norm_num⟩,
      ?_, ?_⟩
    · filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
          (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))) (17 / 125 : ℝ)] with x hx
      dsimp [c₀]
      rw [TauCeti.W1p.value_const, hx, Function.const_apply]
      norm_num
    · filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
          (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))) (1 / 10 : ℝ)] with x hx
      dsimp [φ₀]
      rw [TauCeti.W1p.value_const, hx, Function.const_apply]
      norm_num
  · refine ⟨fun _ _ ↦ rfl, hH8, hF2, by simp, ?_⟩
    rw [isBelowCouplingThreshold_iff, doubleWellFSecondDeriv_def]; norm_num

/-- **Counterexample 1 (Erratum to Remark 4.4, `english_version_trp.tex` line 1048)**: Remark 4.4
states $F''(\phi) = 1 - 6\phi + 6\phi^2$ for $F(\phi) = \frac{1}{4}\phi^2(1 - \phi)^2$, omitting
the leading factor $\frac{1}{2}$: $F''(\phi) = \frac{1}{2}(1 - 6\phi + 6\phi^2)$, so at $\phi = 0$
one has $F''(0) = \frac{1}{2} \ne 1$. -/
theorem erratum_remark44_second_deriv_factor :
    deriv (deriv doubleWellF) 0 = 1 / 2 ∧
      deriv (deriv doubleWellF) 0 ≠ 1 - 6 * (0 : ℝ) + 6 * (0 : ℝ) ^ 2 := by
  have h1 : deriv doubleWellF = doubleWellFDeriv := by
    ext y; exact (hasDerivAt_doubleWellF y).deriv
  have h2 : deriv (deriv doubleWellF) 0 = doubleWellFSecondDeriv 0 := by
    rw [h1]; exact (hasDerivAt_doubleWellFDeriv 0).deriv
  rw [h2, doubleWellFSecondDeriv_def]
  norm_num

/-- **Counterexample 2 (Erratum to Theorem 4.3 Step 6, `english_version_trp.tex` lines 293,
1029)**: Step 6 claims $\int_\Omega u(t)\,dx = 0$ is conserved for all $t \ge 0$ under `(H10)`
($\int_\Omega u_0\,dx = 0$). Derived directly from `theorem43_local_asymptotic_stability_false`
under **all** standing and local hypotheses `(H1)`–`(H10)`, `IsPreconnected`, and
`InAdmissibleDomain` along $[0, \mathcal{T}]$: on the connected bounded $C^{1,1}$ ball
$\Omega = B(0, 1) \subset \mathbb{R}^1$ (`TauCeti.PDE.isC11Domain_ball`), $\int_\Omega u_0\,dx = 0$
yet $\int_\Omega u(t)\,dx \ne 0$ for every $t \in (0, \mathcal{T}]$. -/
theorem erratum_step6_thermal_mean_not_conserved :
    ∃ (Ω_open : Opens (EuclideanSpace ℝ (Fin 1)))
      (k K_d K_r F : ℝ → ℝ)
      (θ_bar c_bar φ_bar m_F 𝒯 : ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c₀ φ₀ : TauCeti.W1p volume Ω_open 2)
      (θ c φ : ℝ → TauCeti.W1p volume Ω_open 2)
      (dt_θ dt_c dt_φ :
        ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))),
      0 < 𝒯 ∧
      TauCeti.PDE.IsC11Domain zero_lt_one (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      HasConductivityBounds k ∧
      (∀ s : ℝ, 1 ≤ k s ∧ k s ≤ 1) ∧
      HasKineticRateBounds K_d K_r ∧
      IsDoubleWellPotential F ∧
      HasPositiveParameters 1 1 1 1 1 1 1 1 (1 / 4) 1 1 ∧
      0 < m_F ∧
      (1 / 4 : ℝ) < alphaThreshold 1 1 1 1 1 1 1 m_F 1 1 ∧
      (∃ δ_F > 0, ∀ z : ℝ, |z| ≤ δ_F →
        m_F * z ^ 2 ≤ residualPotentialG F φ_bar z ∧
          2 * m_F * z ^ 2 ≤ (deriv F (φ_bar + z) - deriv F φ_bar) * z) ∧
      InAdmissibleDomain θ_bar c_bar φ_bar ∧
      HasThermalSourceBounds (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) 𝒯
        (fun t x ↦ (0 : ℝ) + (1 / 4) * 1 * dt_c t x + (1 / 4) * 1 * dt_φ t x) ∧
      HasAdmissibleInitialData Ω_open θ₀ c₀ φ₀ ∧
      HasStabilityHypotheses Ω_open 1 1 1 1 1 1 1 1 (1 / 4) 1 1 1 1 m_F
        K_d K_r F (fun _ _ ↦ 0) θ₀ θ_bar c_bar φ_bar ∧
      IsThermoReactionPhaseSolution Ω_open 1 1 1 1 1 1 1 1 (1 / 4) 1 1
        k K_d K_r F (fun _ _ ↦ 0) θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ ∧
      (∀ t ∈ Set.Icc 0 𝒯,
        ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))),
          InAdmissibleDomain (TauCeti.W1p.value (θ t) x)
            (TauCeti.W1p.value (c t) x) (TauCeti.W1p.value (φ t) x)) ∧
      (∫ x in Ω_open, (TauCeti.W1p.value (θ 0) x - θ_bar)) = 0 ∧
      (∀ t ∈ Set.Ioc 0 𝒯,
        (∫ x in Ω_open, (TauCeti.W1p.value (θ t) x - θ_bar)) ≠ 0) := by
  obtain ⟨Ω_open, k, K_d, K_r, F, θ_bar, c_bar, φ_bar, m_F,
    hC11, hconn, hfin, hk, hk_bnd, hK, hF, hparam, hmF_pos, hα_lt, hF_loc, hadm, hall⟩ :=
    theorem43_local_asymptotic_stability_false
  have := hfin
  obtain ⟨𝒯, θ₀, c₀, φ₀, θ, c, φ, dt_θ, dt_c, dt_φ,
    h𝒯_pos, hS, hinit, hstab, hsol, hdom, _, _, _, hmean_ne⟩ :=
    hall 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have hmean0 : (∫ x in Ω_open, (TauCeti.W1p.value (θ 0) x - θ_bar)) = 0 := by
    have hae : (fun x ↦ TauCeti.W1p.value (θ 0) x - θ_bar) =ᵐ[
        volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ θ₀ x - θ_bar := by
      filter_upwards [hsol.1.1] with x hx; rw [hx]
    rw [integral_congr_ae hae]
    exact hstab.2.2.2.1
  exact ⟨Ω_open, k, K_d, K_r, F, θ_bar, c_bar, φ_bar, m_F, 𝒯, θ₀, c₀, φ₀, θ, c, φ,
    dt_θ, dt_c, dt_φ, h𝒯_pos, hC11, hconn, hk, hk_bnd, hK, hF, hparam, hmF_pos, hα_lt,
    hF_loc, hadm, hS, hinit, hstab, hsol, hdom, hmean0, hmean_ne⟩

/-- Derivative of an Arrhenius rate `fun θ ↦ (a * exp E) * exp (-(E / (1 * θ)))` at `θ = 1`. -/
private lemma hasDerivAt_arrhenius_at_one (a E : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ (a * Real.exp E) * Real.exp (-(E / (1 * θ)))) (a * E) 1 := by
  have h1 : HasDerivAt (fun θ : ℝ ↦ (1 : ℝ) * θ) 1 1 := by
    simpa only [mul_one] using (hasDerivAt_id' (1 : ℝ)).const_mul (1 : ℝ)
  have hinv : HasDerivAt (fun θ : ℝ ↦ ((1 : ℝ) * θ)⁻¹) (-1) 1 := by
    have h := HasDerivAt.inv h1 (by norm_num : (1 : ℝ) * 1 ≠ 0)
    have hfn : ((fun θ : ℝ ↦ (1 : ℝ) * θ)⁻¹) = fun θ ↦ ((1 : ℝ) * θ)⁻¹ := rfl
    rw [hfn] at h
    simpa only [mul_one, one_pow, div_one] using h
  have hdiv : HasDerivAt (fun θ : ℝ ↦ -(E / ((1 : ℝ) * θ))) E 1 := by
    have h := (hinv.const_mul E).neg
    have hfn : (-fun y : ℝ ↦ E * ((1 : ℝ) * y)⁻¹) = fun θ ↦ -(E / ((1 : ℝ) * θ)) := by
      ext θ; simp only [Pi.neg_apply, div_eq_mul_inv]
    rw [hfn] at h
    simpa only [mul_neg, mul_one, neg_neg] using h
  have hexp : HasDerivAt (fun θ : ℝ ↦ Real.exp (-(E / ((1 : ℝ) * θ))))
      (Real.exp (-E) * E) 1 := by
    simpa only [mul_one, div_one] using hdiv.exp
  have hprod : (a * Real.exp E) * (Real.exp (-E) * E) = a * E := by
    calc (a * Real.exp E) * (Real.exp (-E) * E)
        = a * (Real.exp E * Real.exp (-E)) * E := by ring
      _ = a * 1 * E := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = a * E := by ring
  simpa only [hprod] using hexp.const_mul (a * Real.exp E)

/-- Exact values, derivatives, and local nonlinear lower bound for the distinct-activation-energy
Arrhenius pair ($E_d = 1, E_r = 300, R = 1, A_d = \frac{108}{125} e^1, A_r = \frac{17}{125}
e^{300}$) at $(\bar\theta, \bar c) = (1, \frac{17}{125})$. -/
private lemma arrhenius_step5_reaction_props :
    let K_d : ℝ → ℝ := arrheniusKd ((108 / 125) * Real.exp 1) 1 1
    let K_r : ℝ → ℝ := arrheniusKr ((17 / 125) * Real.exp 300) 300 1
    K_d 1 = 108 / 125 ∧
    K_r 1 = 17 / 125 ∧
    reactionRate 1 1 K_d K_r 1 (17 / 125) = 0 ∧
    deriv (fun θ ↦ reactionRate 1 1 K_d K_r θ (17 / 125)) 1 = 548964 / 15625 ∧
    HasKineticRateBounds K_d K_r ∧
    ∃ s₀ > 0, ∀ s : ℝ, |s| < s₀ →
      32 * s ^ 2 ≤ reactionRate 1 1 K_d K_r (1 + s) (17 / 125 + (15 / 13) * s) * s := by
  intro K_d K_r
  have hKd1 : K_d 1 = 108 / 125 := by
    dsimp [K_d]; rw [arrheniusKd_def]
    calc (108 / 125 : ℝ) * Real.exp 1 * Real.exp (-(1 / (1 * 1)))
        = (108 / 125) * (Real.exp 1 * Real.exp (-1)) := by norm_num; ring
      _ = 108 / 125 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hKr1 : K_r 1 = 17 / 125 := by
    dsimp [K_r]; rw [arrheniusKr_def]
    calc (17 / 125 : ℝ) * Real.exp 300 * Real.exp (-(300 / (1 * 1)))
        = (17 / 125) * (Real.exp 300 * Real.exp (-300)) := by norm_num; ring
      _ = 17 / 125 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hR_eq0 : reactionRate 1 1 K_d K_r 1 (17 / 125) = 0 := by
    rw [reactionRate_def, hKd1, hKr1]; norm_num
  have hKd_deriv : HasDerivAt K_d (108 / 125 : ℝ) 1 := by
    have hfn : K_d = fun θ ↦ (108 / 125 * Real.exp 1) * Real.exp (-(1 / (1 * θ))) := by
      ext θ; dsimp [K_d]; rw [arrheniusKd_def]
    rw [hfn]
    simpa only [mul_one] using hasDerivAt_arrhenius_at_one (108 / 125) 1
  have hKr_deriv : HasDerivAt K_r ((17 / 125 : ℝ) * 300) 1 := by
    have hfn : K_r = fun θ ↦ (17 / 125 * Real.exp 300) * Real.exp (-(300 / (1 * θ))) := by
      ext θ; dsimp [K_r]; rw [arrheniusKr_def]
    rw [hfn]
    exact hasDerivAt_arrhenius_at_one (17 / 125) 300
  have hRθ_deriv : HasDerivAt (fun θ ↦ reactionRate 1 1 K_d K_r θ (17 / 125))
      (548964 / 15625) 1 := by
    have hfn : (fun θ ↦ reactionRate 1 1 K_d K_r θ (17 / 125)) =
        fun θ ↦ (-(1 * (17 / 125 : ℝ))) * K_d θ + (1 * (1 - (17 / 125 : ℝ))) * K_r θ := by
      ext θ; rw [reactionRate_def]; ring
    rw [hfn]
    have hcomb := (hKd_deriv.const_mul (-(1 * (17 / 125 : ℝ)))).add
      (hKr_deriv.const_mul (1 * (1 - (17 / 125 : ℝ))))
    convert hcomb using 1
    norm_num
  have hK : HasKineticRateBounds K_d K_r :=
    arrhenius_hasKineticRateBounds (by positivity) (by positivity)
      zero_lt_one (by norm_num) zero_lt_one
  let r : ℝ → ℝ := fun s ↦ reactionRate 1 1 K_d K_r (1 + s) (17 / 125 + (15 / 13) * s)
  have hr0 : r 0 = 0 := by simpa [r] using hR_eq0
  have hr_deriv : HasDerivAt r (548964 / 15625 - 15 / 13) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (17 / 125 : ℝ) + (15 / 13) * s) (15 / 13) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (15 / 13 : ℝ)).const_add _
    have hKd_at : HasDerivAt K_d (108 / 125 : ℝ) (1 + 0) := by
      simpa only [add_zero] using hKd_deriv
    have hKr_at : HasDerivAt K_r ((17 / 125 : ℝ) * 300) (1 + 0) := by
      simpa only [add_zero] using hKr_deriv
    have hKd_comp : HasDerivAt (fun s ↦ K_d (1 + s)) (108 / 125) 0 := by
      have h := hKd_at.comp 0 h1
      have hfn : (K_d ∘ fun s : ℝ ↦ (1 : ℝ) + s) = fun s ↦ K_d (1 + s) := rfl
      rw [hfn] at h
      simpa only [mul_one] using h
    have hKr_comp : HasDerivAt (fun s ↦ K_r (1 + s)) ((17 / 125) * 300) 0 := by
      have h := hKr_at.comp 0 h1
      have hfn : (K_r ∘ fun s : ℝ ↦ (1 : ℝ) + s) = fun s ↦ K_r (1 + s) := rfl
      rw [hfn] at h
      simpa only [mul_one] using h
    have hfn : r = fun s ↦ -(K_d (1 + s) * (17 / 125 + (15 / 13) * s)) +
        K_r (1 + s) * (1 - (17 / 125 + (15 / 13) * s)) := by
      ext s; dsimp [r]; rw [reactionRate_def]; ring
    rw [hfn]
    have ht1 := (hKd_comp.mul h2).neg
    have ht2 := hKr_comp.mul (h2.const_sub 1)
    convert ht1.add ht2 using 1
    simp only [add_zero, mul_zero, hKd1, hKr1]; norm_num
  have hslope := hr_deriv.tendsto_slope_zero
  have hgt32 : (32 : ℝ) < 548964 / 15625 - 15 / 13 := by norm_num
  have hev_r : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (32 : ℝ) < s⁻¹ * r s := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hgt32)] with s hs
    simpa only [zero_add, hr0, sub_zero, smul_eq_mul] using hs
  rw [eventually_nhdsWithin_iff] at hev_r
  obtain ⟨s₀, hs₀_pos, hs₀_prop⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_r
  refine ⟨hKd1, hKr1, hR_eq0, hRθ_deriv.deriv, hK, s₀, hs₀_pos, fun s hs ↦ ?_⟩
  by_cases hs0 : s = 0
  · simp [hs0]
  · have hmem : s ∈ Metric.ball (0 : ℝ) s₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hlt : 32 < s⁻¹ * r s := hs₀_prop hmem hs0
    have hsq_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs0
    have hmul := mul_lt_mul_of_pos_right hlt hsq_pos
    have hlhs : s⁻¹ * r s * s ^ 2 = r s * s := by field_simp [hs0]
    linarith

/-- Mean-zero Sobolev mode $f(x) = x_0 - \frac{1}{2} \in H^1((0, 1))$ on the ball
$\Omega = B(\frac{1}{2}, \frac{1}{2}) \subset \mathbb{R}^1$, with $\int_\Omega f = 0$,
$\|f\|_{L^2}^2 = \frac{1}{12}$, and $\|\nabla f\|_{L^2}^2 = 1$. -/
private lemma unitInterval_mode_props
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    (hΩ_eq : (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2)) :
    ∃ f_w1p : TauCeti.W1p volume Ω_open 2,
      (TauCeti.W1p.value f_w1p =ᵐ[volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1 / 2) ∧
      (∫ x in Ω_open, TauCeti.W1p.value f_w1p x) = 0 ∧
      ‖TauCeti.W1p.value f_w1p‖ ^ 2 = 1 / 12 ∧
      ‖TauCeti.W1p.gradient f_w1p‖ ^ 2 = 1 := by
  let c_mid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))
  have hΩ_bdd : Bornology.IsBounded (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [hΩ_eq]; exact Metric.isBounded_ball
  obtain ⟨x_w1p, hx_val, hx_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (p := 2) (mu := volume)
      hΩ_bdd ℓ
  let f_w1p : TauCeti.W1p volume Ω_open 2 := x_w1p - TauCeti.W1p.const (1 / 2)
  have hf_val : TauCeti.W1p.value f_w1p =ᵐ[μ] fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 - 1 / 2 := by
    filter_upwards [TauCeti.W1p.value_sub_ae x_w1p
        (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume Ω_open 2),
      hx_val, Lp.coeFn_const (2 : ℝ≥0∞) μ (1 / 2 : ℝ)] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, TauCeti.W1p.value_const, h3, Function.const_apply]
    rfl
  have hf_grad : TauCeti.W1p.gradient f_w1p =ᵐ[μ]
      fun _ : EuclideanSpace ℝ (Fin 1) ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ := by
    have h1 : ⇑(TauCeti.W1p.gradient (x_w1p -
        (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        TauCeti.W1p.gradient x_w1p -
          TauCeti.W1p.gradient (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume Ω_open 2) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient x_w1p)
          (TauCeti.W1p.gradient (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume Ω_open 2))
    filter_upwards [h1, hx_grad, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 μ] with x h2 h3 h4
    change ⇑(TauCeti.W1p.gradient (x_w1p -
      (TauCeti.W1p.const (1 / 2) : TauCeti.W1p volume Ω_open 2))) x = _
    rw [h2, Pi.sub_apply, h3, TauCeti.W1p.gradient_const, h4, Pi.zero_apply, sub_zero]
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hemp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hdist_mid : ∀ x : EuclideanSpace ℝ (Fin 1), dist x c_mid = |x 0 - 1 / 2| := by
    intro x
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl
  have hpre : e ⁻¹' Set.Ioo (0 : ℝ) 1 = (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [hΩ_eq]; ext x
    have hex : e x = x 0 := rfl
    simp only [Set.mem_preimage, Set.mem_Ioo, Metric.mem_ball, hex]
    change 0 < x 0 ∧ x 0 < 1 ↔ dist x c_mid < 1 / 2
    rw [hdist_mid]
    constructor
    · rintro ⟨h0, h1⟩; rw [abs_lt]; constructor <;> linarith
    · intro hlt; rw [abs_lt] at hlt; constructor <;> linarith
  have hf_mean : (∫ x in Ω_open, TauCeti.W1p.value f_w1p x) = 0 := by
    rw [integral_congr_ae hf_val]
    dsimp [μ]
    rw [← hpre]
    change (∫ y in e ⁻¹' Set.Ioo 0 1, (fun z : ℝ ↦ z - 1 / 2) (e y)) = 0
    rw [hemp.setIntegral_preimage_emb e.measurableEmbedding (fun z : ℝ ↦ z - 1 / 2) (Set.Ioo 0 1),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hf_norm_sq : ‖TauCeti.W1p.value f_w1p‖ ^ 2 = 1 / 12 := by
    rw [lp_two_norm_sq_eq_integral_sq]
    have hae : (fun x ↦ (TauCeti.W1p.value f_w1p x) ^ 2) =ᵐ[μ]
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1 / 2) ^ 2 := by
      filter_upwards [hf_val] with x hx; rw [hx]
    rw [integral_congr_ae hae]
    dsimp [μ]
    rw [← hpre]
    change (∫ y in e ⁻¹' Set.Ioo 0 1, (fun z : ℝ ↦ (z - 1 / 2) ^ 2) (e y)) = 1 / 12
    rw [hemp.setIntegral_preimage_emb e.measurableEmbedding
        (fun z : ℝ ↦ (z - 1 / 2) ^ 2) (Set.Ioo 0 1),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hpoly : ∀ z : ℝ, (z - 1 / 2) ^ 2 = z ^ 2 - z + 1 / 4 := fun z ↦ by ring
    simp_rw [hpoly]
    rw [intervalIntegral.integral_add
        ((intervalIntegral.intervalIntegrable_pow 2).sub intervalIntegral.intervalIntegrable_id)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 2)
        intervalIntegral.intervalIntegrable_id,
      integral_pow, integral_id, intervalIntegral.integral_const]
    norm_num
  have hℓ_norm_sq : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ‖ ^ 2 = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    have h1 : ‖ℓ‖ = 1 := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul, Real.norm_eq_abs]
        simpa [ℓ] using PiLp.norm_apply_le v (0 : Fin 1)
      · have hv : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by simp
        have hle := ℓ.le_opNorm (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        have hℓ_single : ℓ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by simp [ℓ]
        rw [hℓ_single, hv, mul_one, Real.norm_eq_abs, abs_one] at hle
        exact hle
    rw [h1]; norm_num
  have hf_grad_sq : ‖TauCeti.W1p.gradient f_w1p‖ ^ 2 = 1 := by
    have hgnorm : ‖TauCeti.W1p.gradient f_w1p‖ ^ 2 =
        ∫ x in Ω_open, ‖TauCeti.W1p.gradient f_w1p x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    rw [hgnorm]
    have hae : (fun x ↦ ‖TauCeti.W1p.gradient f_w1p x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hf_grad] with x hx; rw [hx, hℓ_norm_sq]
    rw [integral_congr_ae hae]
    dsimp [μ]
    rw [← hpre,
      hemp.setIntegral_preimage_emb e.measurableEmbedding (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const]
    norm_num
  exact ⟨f_w1p, hf_val, hf_mean, hf_norm_sq, hf_grad_sq⟩

/-- **Counterexample 3 (Erratum to Theorem 4.3 Steps 5–6, `english_version_trp.tex` lines 799,
1021–1034)**: For the unweighted energy $\mathcal{E}(t)$ in `(4.2)` with $\alpha = 0$,
$H_{\mathrm{ext}} = 0$, $w_0 \equiv 0$, $k \equiv 1$, and genuine Arrhenius kinetics with distinct
activation energies $E_d = 1, E_r = 300, R = 1, A_d = \frac{108}{125} e^1, A_r = \frac{17}{125}
e^{300}$ (so $K_d(1) = \frac{108}{125}$, $K_r(1) = \frac{17}{125}$, $K_d(1) + K_r(1) = 1$, and
$\mathcal{R}_\theta(1, \frac{17}{125}) = \frac{548964}{15625} > 35$), on the connected bounded
$C^{1,1}$ domain $\Omega = (0, 1) \subset \mathbb{R}^1$ with mean-zero Sobolev mode
$f(x) = x_0 - \frac{1}{2} \in H^1(\Omega)$ (`TauCeti.W1p volume Ω_open 2`), for **every**
$\delta > 0$ there exists an admissible perturbation $(u_0, v_0, 0)$ (with initial states
$c_0 = \bar c + v_0$, $\phi_0 = \bar\phi + w_0$) satisfying **all** standing hypotheses
`(H1)`–`(H10)`, `HasAdmissibleInitialData`, $\int_\Omega u_0\,dx = 0$, and
$\|u_0\|_{L^2} + \|v_0\|_{L^2} + \|w_0\|_{H^1} \le \delta$, such that $\mathcal{E}(0) > 0$, yet
both the linearized dissipation rate (computed directly from `k φ_bar`, `K_d θ_bar + K_r θ_bar`,
and `deriv (fun θ ↦ reactionRate 1 1 K_d K_r θ c_bar) θ_bar`) and the exact nonlinear PDE
instantaneous dissipation rate
$$-\int_\Omega k(\bar\phi + w_0)|\nabla u_0|^2\,dx - \|\nabla v_0\|_{L^2}^2 +
  \int_\Omega \bigl(\mathcal{R}(\bar\theta + u_0, \bar c + v_0) -
  \mathcal{R}(\bar\theta, \bar c)\bigr) v_0\,dx$$
are strictly positive, refuting $\mathcal{E}'(0) \le -\kappa\mathcal{E}(0)$ for every
$\kappa > 0$. -/
theorem erratum_step5_reaction_destabilization_unweighted_energy
    {ρ c_p δ : ℝ} (hρ : 0 < ρ) (hcp : 0 < c_p) (hδ : 0 < δ) :
    ∃ (Ω_open : Opens (EuclideanSpace ℝ (Fin 1)))
      (k K_d K_r F : ℝ → ℝ)
      (θ_bar c_bar φ_bar m_F : ℝ)
      (c₀ φ₀ u₀ v₀ w₀ : TauCeti.W1p volume Ω_open 2),
      TauCeti.PDE.IsC11Domain zero_lt_one (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      HasConductivityBounds k ∧
      (∀ s : ℝ, 1 ≤ k s ∧ k s ≤ 1) ∧
      HasKineticRateBounds K_d K_r ∧
      IsDoubleWellPotential F ∧
      HasPositiveParameters ρ c_p 1 1 1 1 1 1 0 1 1 ∧
      0 < m_F ∧
      (∃ δ_F > 0, ∀ z : ℝ, |z| ≤ δ_F →
        m_F * z ^ 2 ≤ residualPotentialG F φ_bar z ∧
          2 * m_F * z ^ 2 ≤ (deriv F (φ_bar + z) - deriv F φ_bar) * z) ∧
      HasThermalSourceBounds (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) 1 (fun _ _ ↦ 0) ∧
      HasAdmissibleInitialData Ω_open (fun x ↦ θ_bar + TauCeti.W1p.value u₀ x) c₀ φ₀ ∧
      (TauCeti.W1p.value c₀ =ᵐ[volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ c_bar + TauCeti.W1p.value v₀ x) ∧
      (TauCeti.W1p.value φ₀ =ᵐ[volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ φ_bar + TauCeti.W1p.value w₀ x) ∧
      HasStabilityHypotheses Ω_open ρ c_p 1 1 1 1 1 1 0 1 1 1 1 m_F
        K_d K_r F (fun _ _ ↦ 0) (fun x ↦ θ_bar + TauCeti.W1p.value u₀ x) θ_bar c_bar φ_bar ∧
      InAdmissibleDomain θ_bar c_bar φ_bar ∧
      (∫ x in Ω_open, TauCeti.W1p.value u₀ x) = 0 ∧
      ‖TauCeti.W1p.value u₀‖ + ‖TauCeti.W1p.value v₀‖ +
        Real.sqrt (‖TauCeti.W1p.value w₀‖ ^ 2 + ‖TauCeti.W1p.gradient w₀‖ ^ 2) ≤ δ ∧
      (let E₀ := relativeEnergy Ω_open ρ c_p 1 1 0 1 1 F φ_bar u₀ v₀ w₀
       let dE₀_lin := -(k φ_bar) * ‖TauCeti.W1p.gradient u₀‖ ^ 2 -
         (1 : ℝ) * ‖TauCeti.W1p.gradient v₀‖ ^ 2 -
         (1 * K_d θ_bar + 1 * K_r θ_bar) * ‖TauCeti.W1p.value v₀‖ ^ 2 +
         deriv (fun θ ↦ reactionRate 1 1 K_d K_r θ c_bar) θ_bar *
           (∫ x in Ω_open, TauCeti.W1p.value u₀ x * TauCeti.W1p.value v₀ x)
       let dE₀_nonlin := -(∫ x in Ω_open,
           k (φ_bar + TauCeti.W1p.value w₀ x) * ‖TauCeti.W1p.gradient u₀ x‖ ^ 2) -
         (1 : ℝ) * ‖TauCeti.W1p.gradient v₀‖ ^ 2 +
         (∫ x in Ω_open,
           (reactionRate 1 1 K_d K_r (θ_bar + TauCeti.W1p.value u₀ x)
             (c_bar + TauCeti.W1p.value v₀ x) -
             reactionRate 1 1 K_d K_r θ_bar c_bar) * TauCeti.W1p.value v₀ x)
       0 < E₀ ∧ 0 < dE₀_lin ∧ 0 < dE₀_nonlin ∧
         (∀ κ : ℝ, 0 < κ → ¬ (dE₀_lin ≤ -κ * E₀)) ∧
         (∀ κ : ℝ, 0 < κ → ¬ (dE₀_nonlin ≤ -κ * E₀))) := by
  let c_mid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let Ω_open : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball c_mid (1 / 2), Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨by simp [Ω_open, measure_ball_lt_top]⟩
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  let k : ℝ → ℝ := fun _ ↦ 1
  let K_d : ℝ → ℝ := arrheniusKd ((108 / 125) * Real.exp 1) 1 1
  let K_r : ℝ → ℝ := arrheniusKr ((17 / 125) * Real.exp 300) 300 1
  let θ_bar : ℝ := 1
  let c_bar : ℝ := 17 / 125
  let φ_bar : ℝ := 1 / 10
  let m_F : ℝ := doubleWellFSecondDeriv φ_bar / 4
  obtain ⟨hKd1, hKr1, hR_eq0, hRθ_val, hK, s₀, hs₀_pos, hr_lb⟩ := arrhenius_step5_reaction_props
  obtain ⟨f_w1p, hf_val, hf_mean, hf_norm_sq, hf_grad_sq⟩ :=
    unitInterval_mode_props (Ω_open := Ω_open) rfl
  let a : ℝ := min (min (δ / 2) (1 / 20)) s₀
  have ha_pos : 0 < a := lt_min (lt_min (half_pos hδ) (by norm_num)) hs₀_pos
  have ha_le_δ : a ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ha_le_20 : a ≤ 1 / 20 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ha_le_s₀ : a ≤ s₀ := min_le_right _ _
  let u₀ : TauCeti.W1p volume Ω_open 2 := a • f_w1p
  let v₀ : TauCeti.W1p volume Ω_open 2 := (a * (15 / 13)) • f_w1p
  let w₀ : TauCeti.W1p volume Ω_open 2 := 0
  let c₀ : TauCeti.W1p volume Ω_open 2 := TauCeti.W1p.const c_bar + v₀
  let φ₀ : TauCeti.W1p volume Ω_open 2 := TauCeti.W1p.const φ_bar
  have hu₀_val_eq : TauCeti.W1p.value u₀ = a • TauCeti.W1p.value f_w1p := by
    simp only [u₀, ← TauCeti.W1p.valueL_apply, map_smul]
  have hv₀_val_eq : TauCeti.W1p.value v₀ = (a * (15 / 13)) • TauCeti.W1p.value f_w1p := by
    simp only [v₀, ← TauCeti.W1p.valueL_apply, map_smul]
  have hu₀_val : TauCeti.W1p.value u₀ =ᵐ[μ] fun x ↦ a * TauCeti.W1p.value f_w1p x := by
    rw [hu₀_val_eq]; exact Lp.coeFn_smul a (TauCeti.W1p.value f_w1p)
  have hv₀_val : TauCeti.W1p.value v₀ =ᵐ[μ]
      fun x ↦ (a * (15 / 13)) * TauCeti.W1p.value f_w1p x := by
    rw [hv₀_val_eq]; exact Lp.coeFn_smul (a * (15 / 13)) (TauCeti.W1p.value f_w1p)
  have hu₀_mean : (∫ x in Ω_open, TauCeti.W1p.value u₀ x) = 0 := by
    rw [integral_congr_ae hu₀_val, integral_const_mul, hf_mean, mul_zero]
  have hu₀_norm_sq : ‖TauCeti.W1p.value u₀‖ ^ 2 = a ^ 2 * (1 / 12) := by
    rw [hu₀_val_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hf_norm_sq]
  have hv₀_norm_sq : ‖TauCeti.W1p.value v₀‖ ^ 2 = (a * (15 / 13)) ^ 2 * (1 / 12) := by
    rw [hv₀_val_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hf_norm_sq]
  have hu₀_grad_sq : ‖TauCeti.W1p.gradient u₀‖ ^ 2 = a ^ 2 := by
    have hsmul : TauCeti.W1p.gradient u₀ = a • TauCeti.W1p.gradient f_w1p := by
      simp only [u₀, ← TauCeti.W1p.gradientL_apply, map_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hf_grad_sq, mul_one]
  have hv₀_grad_sq : ‖TauCeti.W1p.gradient v₀‖ ^ 2 = (a * (15 / 13)) ^ 2 := by
    have hsmul : TauCeti.W1p.gradient v₀ = (a * (15 / 13)) • TauCeti.W1p.gradient f_w1p := by
      simp only [v₀, ← TauCeti.W1p.gradientL_apply, map_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hf_grad_sq, mul_one]
  have huv_int : (∫ x in Ω_open, TauCeti.W1p.value u₀ x * TauCeti.W1p.value v₀ x) =
      a * (a * (15 / 13)) * (1 / 12) := by
    have hae : (fun x ↦ TauCeti.W1p.value u₀ x * TauCeti.W1p.value v₀ x) =ᵐ[μ]
        fun x ↦ (a * (a * (15 / 13))) * (TauCeti.W1p.value f_w1p x) ^ 2 := by
      filter_upwards [hu₀_val, hv₀_val] with x h1 h2; rw [h1, h2]; ring
    rw [integral_congr_ae hae, integral_const_mul, ← lp_two_norm_sq_eq_integral_sq, hf_norm_sq]
  have hdist_mid : ∀ x : EuclideanSpace ℝ (Fin 1), dist x c_mid = |x 0 - 1 / 2| := by
    intro x
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl
  have hmem_ball_ae : ∀ᵐ x ∂μ, |x 0 - 1 / 2| < 1 / 2 := by
    filter_upwards [ae_restrict_mem Ω_open.isOpen.measurableSet] with x hx
    simpa only [Ω_open, Opens.coe_mk, Metric.mem_ball, hdist_mid] using hx
  have hF_deriv_eq : deriv doubleWellF = doubleWellFDeriv := by
    ext y; exact (hasDerivAt_doubleWellF y).deriv
  have hF2_val : deriv (deriv doubleWellF) φ_bar = 23 / 100 := by
    rw [hF_deriv_eq, (hasDerivAt_doubleWellFDeriv φ_bar).deriv, doubleWellFSecondDeriv_def]
    dsimp [φ_bar]; norm_num
  have hmF_pos : 0 < m_F := by
    dsimp [m_F, φ_bar]; rw [doubleWellFSecondDeriv_def]; norm_num
  have hw₀_val_zero : TauCeti.W1p.value w₀ = 0 := by
    simp only [w₀, ← TauCeti.W1p.valueL_apply, map_zero]
  have hw₀_grad_zero : TauCeti.W1p.gradient w₀ = 0 := by
    simp only [w₀, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hc₀_val_ae : TauCeti.W1p.value c₀ =ᵐ[μ] fun x ↦ c_bar + TauCeti.W1p.value v₀ x := by
    have h1 : ⇑(TauCeti.W1p.value (TauCeti.W1p.const c_bar + v₀)) =ᵐ[μ]
        ⇑(TauCeti.W1p.value (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)) +
          ⇑(TauCeti.W1p.value v₀) := by
      simpa only [← TauCeti.W1p.valueL_apply, map_add] using
        Lp.coeFn_add (TauCeti.W1p.value
          (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)) (TauCeti.W1p.value v₀)
    filter_upwards [h1, Lp.coeFn_const (2 : ℝ≥0∞) μ c_bar] with x hx hc
    dsimp [c₀]
    rw [hx, Pi.add_apply, TauCeti.W1p.value_const, hc, Function.const_apply]
  have hφ₀_val_ae : TauCeti.W1p.value φ₀ =ᵐ[μ] fun x ↦ φ_bar + TauCeti.W1p.value w₀ x := by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ φ_bar, Lp.coeFn_zero ℝ 2 μ] with x hx hz
    dsimp [φ₀]
    rw [TauCeti.W1p.value_const, hx, Function.const_apply, hw₀_val_zero, hz, Pi.zero_apply,
      add_zero]
  refine ⟨Ω_open, k, K_d, K_r, doubleWellF, θ_bar, c_bar, φ_bar, m_F, c₀, φ₀, u₀, v₀, w₀,
    TauCeti.PDE.isC11Domain_ball zero_lt_one c_mid (by norm_num),
    (convex_ball c_mid (1 / 2)).isPreconnected,
    ⟨contDiff_const, 1, 1, zero_lt_one, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, hK, rfl,
    ⟨hρ, hcp, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      zero_lt_one, le_rfl, zero_le_one, zero_le_one⟩,
    hmF_pos, ?_,
    ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num⟩,
    ?_, hc₀_val_ae, hφ₀_val_ae, ?_,
    by rw [inAdmissibleDomain_iff]; dsimp [θ_bar, c_bar, φ_bar]; norm_num,
    hu₀_mean, ?_, ?_⟩
  · refine ⟨1 / 10, by norm_num, fun z hz ↦ ?_⟩
    rw [abs_le] at hz
    have hG_eq : residualPotentialG doubleWellF φ_bar z =
        z ^ 2 * (23 / 200 - 2 / 5 * z + 1 / 4 * z ^ 2) := by
      rw [residualPotentialG_def, hF_deriv_eq, doubleWellF_def, doubleWellF_def,
        doubleWellFDeriv_def]
      dsimp [φ_bar]; ring
    have hD_eq : (deriv doubleWellF (φ_bar + z) - deriv doubleWellF φ_bar) * z =
        z ^ 2 * (23 / 100 - 6 / 5 * z + z ^ 2) := by
      rw [hF_deriv_eq, doubleWellFDeriv_def, doubleWellFDeriv_def]
      dsimp [φ_bar]; ring
    have hmF_val : m_F = 23 / 400 := by
      dsimp [m_F, φ_bar]; rw [doubleWellFSecondDeriv_def]; norm_num
    rw [hG_eq, hD_eq, hmF_val]
    have h1 : (23 / 400 : ℝ) ≤ 23 / 200 - 2 / 5 * z + 1 / 4 * z ^ 2 := by
      have hzsq : 0 ≤ z ^ 2 := sq_nonneg z
      linarith only [hz.1, hz.2, hzsq]
    have h2 : (2 * (23 / 400) : ℝ) ≤ 23 / 100 - 6 / 5 * z + z ^ 2 := by
      have hsq : 0 ≤ (z - 3 / 5) ^ 2 := sq_nonneg (z - 3 / 5)
      have hlow : (1 / 2 : ℝ) ≤ 3 / 5 - z := by linarith only [hz.2]
      have hsq_ge : (1 / 4 : ℝ) ≤ (z - 3 / 5) ^ 2 := by
        nlinarith only [hlow, hsq]
      linarith only [hsq_ge]
    exact ⟨(mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg z)),
      (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg z))⟩
  · refine ⟨(memLp_const θ_bar).add (Lp.memLp (TauCeti.W1p.value u₀)),
      ⟨1 / 2, 2, by norm_num, ?_⟩, ?_, ?_⟩
    · filter_upwards [hu₀_val, hf_val, hmem_ball_ae] with x hu hf hb
      rw [hu, hf]; rw [abs_lt] at hb
      dsimp [θ_bar]
      refine ⟨by nlinarith only [ha_pos, ha_le_20, hb.1], ?_⟩
      rw [abs_le]
      exact ⟨by nlinarith only [ha_pos, ha_le_20, hb.1],
        by nlinarith only [ha_pos, ha_le_20, hb.2]⟩
    · filter_upwards [hc₀_val_ae, hv₀_val, hf_val, hmem_ball_ae] with x ha hv hf hb
      rw [ha, hv, hf]; rw [abs_lt] at hb
      dsimp [c_bar]
      exact ⟨by nlinarith only [ha_pos, ha_le_20, hb.1],
        by nlinarith only [ha_pos, ha_le_20, hb.2]⟩
    · filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ φ_bar] with x hx
      dsimp [φ₀]; rw [TauCeti.W1p.value_const, hx, Function.const_apply]
      dsimp [φ_bar]; norm_num
  · refine ⟨fun _ _ ↦ rfl, ?_, hF2_val.symm ▸ by norm_num, ?_, ?_⟩
    · refine ⟨by dsimp [θ_bar]; norm_num, by dsimp [c_bar]; norm_num, by dsimp [c_bar]; norm_num,
        by dsimp [φ_bar]; norm_num, by dsimp [φ_bar]; norm_num, hR_eq0, ?_⟩
      rw [hF_deriv_eq, doubleWellFDeriv_def]; dsimp [c_bar, φ_bar]; norm_num
    · have heq : (∫ x in Ω_open, (θ_bar + TauCeti.W1p.value u₀ x - θ_bar)) =
          ∫ x in Ω_open, TauCeti.W1p.value u₀ x :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [heq, hu₀_mean]
    · rw [isBelowCouplingThreshold_iff]
      dsimp [m_F, φ_bar]; rw [doubleWellFSecondDeriv_def]; norm_num
  · have hu_le : ‖TauCeti.W1p.value u₀‖ ≤ a / 2 := by
      have hsq : ‖TauCeti.W1p.value u₀‖ ^ 2 ≤ (a / 2) ^ 2 := by
        rw [hu₀_norm_sq]; nlinarith only [sq_nonneg a]
      nlinarith only [hsq, norm_nonneg (TauCeti.W1p.value u₀), ha_pos]
    have hv_le : ‖TauCeti.W1p.value v₀‖ ≤ a := by
      have hsq : ‖TauCeti.W1p.value v₀‖ ^ 2 ≤ a ^ 2 := by
        rw [hv₀_norm_sq]; nlinarith only [sq_nonneg a]
      nlinarith only [hsq, norm_nonneg (TauCeti.W1p.value v₀), ha_pos]
    rw [hw₀_val_zero, hw₀_grad_zero, norm_zero, norm_zero]
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
    linarith only [hu_le, hv_le, ha_le_δ, hδ]
  · dsimp only
    have hG0 :
        (∫ x in Ω_open, residualPotentialG doubleWellF φ_bar (TauCeti.W1p.value w₀ x)) = 0 := by
      have hae : (fun x ↦ residualPotentialG doubleWellF φ_bar (TauCeti.W1p.value w₀ x)) =ᵐ[μ]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hz
        rw [hw₀_val_zero, hz, Pi.zero_apply, residualPotentialG_def, add_zero, mul_zero,
          sub_self, sub_zero]
      rw [integral_congr_ae hae, integral_zero]
    have hw₀_val_norm : ‖TauCeti.W1p.value w₀‖ = 0 := by rw [hw₀_val_zero, norm_zero]
    have hw₀_grad_norm : ‖TauCeti.W1p.gradient w₀‖ = 0 := by rw [hw₀_grad_zero, norm_zero]
    have hE₀_eq : relativeEnergy Ω_open ρ c_p 1 1 0 1 1 doubleWellF φ_bar u₀ v₀ w₀ =
        (ρ * c_p / 2) * (a ^ 2 * (1 / 12)) + (1 / 2) * ((a * (15 / 13)) ^ 2 * (1 / 12)) := by
      rw [relativeEnergy_def, hu₀_norm_sq, hv₀_norm_sq, hw₀_val_norm, hw₀_grad_norm, hG0]
      ring
    have hdE₀_lin_eq : -(k φ_bar) * ‖TauCeti.W1p.gradient u₀‖ ^ 2 -
        (1 : ℝ) * ‖TauCeti.W1p.gradient v₀‖ ^ 2 -
        (1 * K_d θ_bar + 1 * K_r θ_bar) * ‖TauCeti.W1p.value v₀‖ ^ 2 +
        deriv (fun θ ↦ reactionRate 1 1 K_d K_r θ c_bar) θ_bar *
          (∫ x in Ω_open, TauCeti.W1p.value u₀ x * TauCeti.W1p.value v₀ x) =
        (152089 / 162500 : ℝ) * a ^ 2 := by
      dsimp [k, θ_bar, c_bar, K_d, K_r]
      rw [hu₀_grad_sq, hv₀_grad_sq, hv₀_norm_sq, huv_int, hKd1, hKr1, hRθ_val]
      ring
    have hk_grad_eq : (∫ x in Ω_open,
        k (φ_bar + TauCeti.W1p.value w₀ x) * ‖TauCeti.W1p.gradient u₀ x‖ ^ 2) = a ^ 2 := by
      have hgnorm : ‖TauCeti.W1p.gradient u₀‖ ^ 2 =
          ∫ x in Ω_open, ‖TauCeti.W1p.gradient u₀ x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
      dsimp [k]
      simp_rw [one_mul]
      rw [← hgnorm, hu₀_grad_sq]
    have hnonlin_lb : (40 / 13 : ℝ) * a ^ 2 ≤
        ∫ x in Ω_open,
          (reactionRate 1 1 K_d K_r (θ_bar + TauCeti.W1p.value u₀ x)
            (c_bar + TauCeti.W1p.value v₀ x) -
            reactionRate 1 1 K_d K_r θ_bar c_bar) * TauCeti.W1p.value v₀ x := by
      let g_rhs : EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun x ↦ (15 / 13 : ℝ) *
          (reactionRate 1 1 K_d K_r (1 + a * (x 0 - 1 / 2))
            (17 / 125 + (15 / 13) * (a * (x 0 - 1 / 2))) * (a * (x 0 - 1 / 2)))
      let g_lhs : EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun x ↦ ((480 / 13 : ℝ) * a ^ 2) * (x 0 - 1 / 2) ^ 2
      have hae_eq : (fun x ↦
          (reactionRate 1 1 K_d K_r (θ_bar + TauCeti.W1p.value u₀ x)
            (c_bar + TauCeti.W1p.value v₀ x) -
            reactionRate 1 1 K_d K_r θ_bar c_bar) * TauCeti.W1p.value v₀ x) =ᵐ[μ] g_rhs := by
        filter_upwards [hu₀_val, hv₀_val, hf_val] with x hu hv hf
        rw [hR_eq0, sub_zero, hu, hv, hf]
        dsimp [g_rhs, θ_bar, c_bar]
        have h1 : 17 / 125 + a * (15 / 13) * (x 0 - 1 / 2) =
            17 / 125 + (15 / 13) * (a * (x 0 - 1 / 2)) := by ring
        rw [h1]; ring
      have hg_lhs_int : Integrable g_lhs μ := by
        have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).continuous
        have hcont : ContinuousOn g_lhs (Metric.closedBall c_mid (1 / 2)) := by
          dsimp [g_lhs]; fun_prop
        exact (hcont.integrableOn_compact (isCompact_closedBall c_mid (1 / 2))).mono_set
          Metric.ball_subset_closedBall
      have hg_rhs_int : Integrable g_rhs μ := by
        have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).continuous
        have hden_ne : ∀ x ∈ Metric.closedBall c_mid (1 / 2),
            (1 : ℝ) * (1 + a * (x 0 - 1 / 2)) ≠ 0 := by
          intro x hx
          rw [Metric.mem_closedBall, hdist_mid, abs_le] at hx
          nlinarith only [ha_pos, ha_le_20, hx.1]
        have hlin : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (x 0 - 1 / 2))
            (Metric.closedBall c_mid (1 / 2)) :=
          continuousOn_const.mul (hproj.continuousOn.sub continuousOn_const)
        have hcont : ContinuousOn g_rhs (Metric.closedBall c_mid (1 / 2)) := by
          dsimp [g_rhs, K_d, K_r]
          simp_rw [reactionRate_def, arrheniusKd_def, arrheniusKr_def]
          refine continuousOn_const.mul ((ContinuousOn.add ?_ ?_).mul hlin)
          · exact (continuousOn_const.mul (continuousOn_const.mul
              (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
                (continuousOn_const.mul (continuousOn_const.add hlin)) hden_ne).neg))).mul
              (continuousOn_const.add (continuousOn_const.mul hlin))
          · exact (continuousOn_const.mul (continuousOn_const.mul
              (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
                (continuousOn_const.mul (continuousOn_const.add hlin)) hden_ne).neg))).mul
              (continuousOn_const.sub (continuousOn_const.add (continuousOn_const.mul hlin)))
        exact (hcont.integrableOn_compact (isCompact_closedBall c_mid (1 / 2))).mono_set
          Metric.ball_subset_closedBall
      have hle_ae : g_lhs ≤ᵐ[μ] g_rhs := by
        filter_upwards [hmem_ball_ae] with x hx
        have hs_lt : |a * (x 0 - 1 / 2)| < s₀ := by
          rw [abs_mul, abs_of_pos ha_pos]
          nlinarith only [ha_pos, ha_le_s₀, hx]
        have hstep := hr_lb (a * (x 0 - 1 / 2)) hs_lt
        dsimp [g_lhs, g_rhs]
        nlinarith only [hstep]
      have hint_lhs : (∫ x in Ω_open, g_lhs x) = (40 / 13 : ℝ) * a ^ 2 := by
        have hae_sq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1 / 2) ^ 2) =ᵐ[μ]
            fun x ↦ (TauCeti.W1p.value f_w1p x) ^ 2 := by
          filter_upwards [hf_val] with x hx; rw [hx]
        dsimp [g_lhs]
        rw [integral_const_mul, integral_congr_ae hae_sq, ← lp_two_norm_sq_eq_integral_sq,
          hf_norm_sq]
        ring
      rw [integral_congr_ae hae_eq, ← hint_lhs]
      exact integral_mono_ae hg_lhs_int hg_rhs_int hle_ae
    have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
    have hasq : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hE₀_pos : 0 < relativeEnergy Ω_open ρ c_p 1 1 0 1 1 doubleWellF φ_bar u₀ v₀ w₀ := by
      rw [hE₀_eq]; positivity
    have hdE₀_lin_pos : 0 < -(k φ_bar) * ‖TauCeti.W1p.gradient u₀‖ ^ 2 -
        (1 : ℝ) * ‖TauCeti.W1p.gradient v₀‖ ^ 2 -
        (1 * K_d θ_bar + 1 * K_r θ_bar) * ‖TauCeti.W1p.value v₀‖ ^ 2 +
        deriv (fun θ ↦ reactionRate 1 1 K_d K_r θ c_bar) θ_bar *
          (∫ x in Ω_open, TauCeti.W1p.value u₀ x * TauCeti.W1p.value v₀ x) := by
      rw [hdE₀_lin_eq]; positivity
    have hdE₀_nonlin_pos : 0 < -(∫ x in Ω_open,
        k (φ_bar + TauCeti.W1p.value w₀ x) * ‖TauCeti.W1p.gradient u₀ x‖ ^ 2) -
        (1 : ℝ) * ‖TauCeti.W1p.gradient v₀‖ ^ 2 +
        (∫ x in Ω_open,
          (reactionRate 1 1 K_d K_r (θ_bar + TauCeti.W1p.value u₀ x)
            (c_bar + TauCeti.W1p.value v₀ x) -
            reactionRate 1 1 K_d K_r θ_bar c_bar) * TauCeti.W1p.value v₀ x) := by
      rw [hk_grad_eq, hv₀_grad_sq]
      linarith only [hnonlin_lb, hasq]
    exact ⟨hE₀_pos, hdE₀_lin_pos, hdE₀_nonlin_pos,
      fun κ hκ hle ↦ by nlinarith only [hE₀_pos, hdE₀_lin_pos, hκ, hle],
      fun κ hκ hle ↦ by nlinarith only [hE₀_pos, hdE₀_nonlin_pos, hκ, hle]⟩

end NonVacuityAndCounterexamples

end Papers.arxiv_2604_21756

end
