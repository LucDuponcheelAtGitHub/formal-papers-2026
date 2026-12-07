module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irom Shashikanta Singh, Yumnam Mahendra
   Singh, "$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following
   Airplane Navigation", arXiv:2603.10556v1, https://arxiv.org/abs/2603.10556v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2603_10556.Defs
public import Papers.arxiv_2603_10556.SFContraction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Application to Terrain-Following Airplane Navigation

Formalizes Section 4 of `arXiv:2603.10556v1`: the flight-path feedback operator Eq. (28) on
$C([\xi_0, \xi_1], \mathbb{R})$ endowed with $d_p(f, g) = \|f - g\|_\infty^p$ ($p \ge 1$), the
nested exponential integral solving the third-order pitch-plane ODE Eq. (30), explicit
counterexamples to two gaps in Theorem 20, and sharp repaired convergence theorems.

## Main declarations

- `TrajectorySpace`, `flightFeedbackOp`, `isFixedPt_flightFeedbackOp_iff`: feedback operator
  Eq. (28) and characterization of fixed points as $\mathcal{G}K\varkappa = \gamma$.
- `iteratedAircraftAngle`, `iteratedAircraftAngle_ode`: nested exponential integral solving the
  third-order aircraft dynamics differential equation Eq. (30).
- `not_tendsto_of_appth_F1_F2`, `not_wardowski_step_of_pos_shift`,
  `not_isSFContraction_const_add_rpowDist`: counterexamples to Theorem 20 (one-sided division in
  `(F₂)` and positive shift $a > 0$ in $S(\xi, \zeta) = \zeta + a$).
- `flightFeedbackOp_isPicardOperator_of_isSFContraction_of_cauchy`,
  `flightFeedbackOp_isPicardOperator_of_isSFContraction`,
  `flightFeedbackOp_converges_of_twoSided_gain_bound`: sharp repaired fixed-point and uniform
  convergence theorems for Eq. (28).

## Source correspondence

- `sn-article.tex`:
  - Section 4 (`L1445–1486`): `TrajectorySpace`, `flightFeedbackOp`,
    `isFixedPt_flightFeedbackOp_iff`.
  - Section 4 (`L1498–1536`): `iteratedAircraftAngle`, `iteratedAircraftAngle_ode`.
  - Section 4 (`L1590–1710`): `not_tendsto_of_appth_F1_F2`, `not_wardowski_step_of_pos_shift`,
    `not_isSFContraction_const_add_rpowDist`,
    `flightFeedbackOp_isPicardOperator_of_isSFContraction_of_cauchy`,
    `flightFeedbackOp_isPicardOperator_of_isSFContraction`,
    `flightFeedbackOp_converges_of_twoSided_gain_bound`.

## Implementation notes

- Theorem 20 (`sn-article.tex:1590–1710`) has two issues: (1) `(F₂)` bounds
  $(\mathcal{G}K\varkappa_n - \mathcal{G}K\varkappa_{n-1}) / (\varkappa_n - \varkappa_{n-1} - a)$
  below $-1 + e^{(\Delta_n - \Delta_{n+1} - \omega)/p}$ only from above and Eqs. (33)–(34) divide
  by $\varkappa_n - \varkappa_{n-1} - a$ without sign control, allowing $\varkappa_n = (-2)^n$
  (`not_tendsto_of_appth_F1_F2`); (2) $S(\xi, \zeta) = \zeta + a$ with $a > 0$ forces
  $\mathrm{auxSum}(d_p, S, \varkappa_{n+1}, \varkappa_n) = \Delta_{n+1} + a^p \ge a^p > 0$,
  violating $\omega + F(u_{n+1}) \le F(u_n)$ (`not_wardowski_step_of_pos_shift`). Setting $a = 0$
  and using the two-sided gain bound restores $F(t) = \ln t + t$ contraction and convergence.
-/

public section

open Filter Function MeasureTheory Set PaperLib
open scoped Topology Interval

namespace Papers.arxiv_2603_10556

/-! ### Terrain-Following Trajectory Space and Feedback Operator -/

section FeedbackOperator
/-- Space of continuous aircraft trajectories on the horizontal interval $[\xi_0, \xi_1]$,
equipped with the supremum metric. -/
abbrev TrajectorySpace (ξ₀ ξ₁ : ℝ) : Type :=
  C(Set.Icc ξ₀ ξ₁, ℝ)

/-- Power-rescaled distance $d_p(f, g) = \|f - g\|_\infty^p$ on `TrajectorySpace ξ₀ ξ₁` is a
uniform super-metric with constant $s = 2^{p - 1}$ for every $p \ge 1$. -/
theorem trajectorySpace_isUniformSuperMetric_rpowDist (ξ₀ ξ₁ : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    SuperMetric.IsUniformSuperMetric ((2 : ℝ) ^ (p - 1))
      (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p) :=
  SuperMetric.isUniformSuperMetric_rpowDist hp

/-- Power-rescaled distance $d_p(f, g) = \|f - g\|_\infty^p$ on `TrajectorySpace ξ₀ ξ₁` is
complete for every $p \ge 1$. -/
theorem trajectorySpace_isComplete_rpowDist (ξ₀ ξ₁ : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    SuperMetric.IsComplete (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p) :=
  SuperMetric.isComplete_rpowDist hp

/-- Iterative terrain-following feedback operator Eq. (28):
$T(\varkappa) = -\gamma + \mathcal{G}K\varkappa + \varkappa$, where $\gamma$ is the desired
altitude trajectory and $\mathcal{G}K\varkappa$ is the realized altitude. -/
@[expose] def flightFeedbackOp {ξ₀ ξ₁ : ℝ} (γ : TrajectorySpace ξ₀ ξ₁)
    (GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁)
    (κ : TrajectorySpace ξ₀ ξ₁) : TrajectorySpace ξ₀ ξ₁ :=
  -γ + GK κ + κ

lemma flightFeedbackOp_def {ξ₀ ξ₁ : ℝ} (γ : TrajectorySpace ξ₀ ξ₁)
    (GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁) :
    flightFeedbackOp γ GK = fun κ ↦ -γ + GK κ + κ := rfl

@[simp, grind =]
lemma flightFeedbackOp_apply {ξ₀ ξ₁ : ℝ} (γ : TrajectorySpace ξ₀ ξ₁)
    (GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁)
    (κ : TrajectorySpace ξ₀ ξ₁) :
    flightFeedbackOp γ GK κ = -γ + GK κ + κ := rfl

lemma flightFeedbackOp_eval {ξ₀ ξ₁ : ℝ} (γ : TrajectorySpace ξ₀ ξ₁)
    (GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁)
    (κ : TrajectorySpace ξ₀ ξ₁) (ξ : Set.Icc ξ₀ ξ₁) :
    flightFeedbackOp γ GK κ ξ = -γ ξ + GK κ ξ + κ ξ := rfl

/-- Fixed points of the feedback operator Eq. (28) are precisely control functions $\varkappa$
whose realized altitude $\varpi = \mathcal{G}K\varkappa$ matches the desired trajectory $\gamma$. -/
theorem isFixedPt_flightFeedbackOp_iff {ξ₀ ξ₁ : ℝ} {γ : TrajectorySpace ξ₀ ξ₁}
    {GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁} {κ : TrajectorySpace ξ₀ ξ₁} :
    IsFixedPt (flightFeedbackOp γ GK) κ ↔ GK κ = γ := by
  rw [IsFixedPt, flightFeedbackOp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc GK κ = (-γ + GK κ + κ) + γ - κ := by abel
      _ = κ + γ - κ := by rw [h]
      _ = γ := by abel
  · rw [h]
    abel

end FeedbackOperator

/-! ### Third-Order Aircraft Dynamics Differential Equation -/

section AircraftDynamics
/-- Nested exponential integral representation (`sn-article.tex:1523–1530`) for the flight angle
$\sigma(t)$ solving the third-order pitch-plane aircraft dynamics ODE Eq. (30) with
characteristic roots $\alpha, \beta \in \mathbb{R}$ and initial condition $\sigma(t_0) = \sigma_0$,
$\sigma'(t_0) = \sigma''(t_0) = 0$. -/
@[expose] noncomputable def iteratedAircraftAngle (α β σ₀ t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  σ₀ + ∫ t₁ in t₀..t, Real.exp (β * t₁) *
    ∫ t₂ in t₀..t₁, Real.exp ((α - β) * t₂) *
      ∫ t₃ in t₀..t₂, Real.exp (-α * t₃) * f t₃

lemma iteratedAircraftAngle_def (α β σ₀ t₀ : ℝ) (f : ℝ → ℝ) :
    iteratedAircraftAngle α β σ₀ t₀ f = fun t ↦
      σ₀ + ∫ t₁ in t₀..t, Real.exp (β * t₁) *
        ∫ t₂ in t₀..t₁, Real.exp ((α - β) * t₂) *
          ∫ t₃ in t₀..t₂, Real.exp (-α * t₃) * f t₃ := rfl

@[simp, grind =]
lemma iteratedAircraftAngle_apply (α β σ₀ t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedAircraftAngle α β σ₀ t₀ f t =
      σ₀ + ∫ t₁ in t₀..t, Real.exp (β * t₁) *
        ∫ t₂ in t₀..t₁, Real.exp ((α - β) * t₂) *
          ∫ t₃ in t₀..t₂, Real.exp (-α * t₃) * f t₃ := rfl

private noncomputable def innerAngleInt1 (α t₀ : ℝ) (f : ℝ → ℝ) (t₂ : ℝ) : ℝ :=
  ∫ t₃ in t₀..t₂, Real.exp (-α * t₃) * f t₃

private noncomputable def innerAngleInt2 (α β t₀ : ℝ) (f : ℝ → ℝ) (t₁ : ℝ) : ℝ :=
  ∫ t₂ in t₀..t₁, Real.exp ((α - β) * t₂) * innerAngleInt1 α t₀ f t₂

private lemma hasDerivAt_integral_exp_mul {c t₀ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ u in t₀..s, Real.exp (c * u) * g u) (Real.exp (c * t) * g t) t := by
  have hcont : Continuous (fun u ↦ Real.exp (c * u) * g u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma hasDerivAt_innerAngleInt1 (α t₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (innerAngleInt1 α t₀ f) (Real.exp (-α * t) * f t) t :=
  hasDerivAt_integral_exp_mul hf t

private lemma hasDerivAt_innerAngleInt2 (α β t₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (innerAngleInt2 α β t₀ f) (Real.exp ((α - β) * t) * innerAngleInt1 α t₀ f t) t :=
  hasDerivAt_integral_exp_mul
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_innerAngleInt1 α t₀ hf s).continuousAt) t

private lemma hasDerivAt_iteratedAircraftAngle (α β σ₀ t₀ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (iteratedAircraftAngle α β σ₀ t₀ f)
      (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) t := by
  have hcont2 : Continuous (innerAngleInt2 α β t₀ f) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_innerAngleInt2 α β t₀ hf s).continuousAt
  simpa only [iteratedAircraftAngle_def, innerAngleInt2, innerAngleInt1] using
    (hasDerivAt_integral_exp_mul hcont2 t).const_add σ₀

private lemma deriv_iteratedAircraftAngle_eq (α β σ₀ t₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (iteratedAircraftAngle α β σ₀ t₀ f) =
      fun t ↦ Real.exp (β * t) * innerAngleInt2 α β t₀ f t :=
  funext fun t ↦ (hasDerivAt_iteratedAircraftAngle α β σ₀ t₀ hf t).deriv

private lemma hasDerivAt_deriv_iteratedAircraftAngle (α β σ₀ t₀ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (deriv (iteratedAircraftAngle α β σ₀ t₀ f))
      (β * (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) +
        Real.exp (α * t) * innerAngleInt1 α t₀ f t) t := by
  rw [deriv_iteratedAircraftAngle_eq α β σ₀ t₀ hf]
  have hexp : HasDerivAt (fun s ↦ Real.exp (β * s)) (Real.exp (β * t) * (β * 1)) t :=
    ((hasDerivAt_id t).const_mul β).exp
  convert hexp.mul (hasDerivAt_innerAngleInt2 α β t₀ hf t) using 1
  have hexp_mul : Real.exp (β * t) * Real.exp ((α - β) * t) = Real.exp (α * t) := by
    rw [← Real.exp_add]
    ring_nf
  calc β * (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) +
        Real.exp (α * t) * innerAngleInt1 α t₀ f t
      = Real.exp (β * t) * (β * 1) * innerAngleInt2 α β t₀ f t +
          Real.exp (β * t) * (Real.exp ((α - β) * t) * innerAngleInt1 α t₀ f t) := by
        rw [← hexp_mul]
        ring

private lemma deriv_two_iteratedAircraftAngle_eq (α β σ₀ t₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv^[2] (iteratedAircraftAngle α β σ₀ t₀ f) =
      fun t ↦ β * (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) +
        Real.exp (α * t) * innerAngleInt1 α t₀ f t := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact funext fun t ↦ (hasDerivAt_deriv_iteratedAircraftAngle α β σ₀ t₀ hf t).deriv

/-- Initial conditions satisfied by `iteratedAircraftAngle` at $t = t_0$:
$\sigma(t_0) = \sigma_0$ and $\sigma'(t_0) = \sigma''(t_0) = 0$. -/
theorem iteratedAircraftAngle_initial_conditions (α β σ₀ t₀ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    iteratedAircraftAngle α β σ₀ t₀ f t₀ = σ₀ ∧
      deriv (iteratedAircraftAngle α β σ₀ t₀ f) t₀ = 0 ∧
      deriv^[2] (iteratedAircraftAngle α β σ₀ t₀ f) t₀ = 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [deriv_iteratedAircraftAngle_eq α β σ₀ t₀ hf]
    simp [innerAngleInt2]
  · rw [deriv_two_iteratedAircraftAngle_eq α β σ₀ t₀ hf]
    simp [innerAngleInt2, innerAngleInt1]

/-- For every continuous forcing function $f : \mathbb{R} \to \mathbb{R}$,
$\sigma = \mathrm{iteratedAircraftAngle}(\alpha, \beta, \sigma_0, t_0, f)$ solves the third-order
aircraft dynamics differential equation Eq. (30):
$\sigma'''(t) - (\alpha + \beta)\sigma''(t) + (\alpha\beta)\sigma'(t) = f(t)$
for all $t \in \mathbb{R}$. -/
theorem iteratedAircraftAngle_ode (α β σ₀ t₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    deriv^[3] (iteratedAircraftAngle α β σ₀ t₀ f) t -
      (α + β) * deriv^[2] (iteratedAircraftAngle α β σ₀ t₀ f) t +
      (α * β) * deriv (iteratedAircraftAngle α β σ₀ t₀ f) t = f t := by
  have hd1 := (hasDerivAt_iteratedAircraftAngle α β σ₀ t₀ hf t).deriv
  have hd2 : deriv^[2] (iteratedAircraftAngle α β σ₀ t₀ f) t =
      β * (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) +
        Real.exp (α * t) * innerAngleInt1 α t₀ f t :=
    congrFun (deriv_two_iteratedAircraftAngle_eq α β σ₀ t₀ hf) t
  have hderiv3 : HasDerivAt (deriv^[2] (iteratedAircraftAngle α β σ₀ t₀ f))
      (β * (β * (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) +
        Real.exp (α * t) * innerAngleInt1 α t₀ f t) +
        (α * Real.exp (α * t) * innerAngleInt1 α t₀ f t + f t)) t := by
    rw [deriv_two_iteratedAircraftAngle_eq α β σ₀ t₀ hf]
    have hsub := hasDerivAt_deriv_iteratedAircraftAngle α β σ₀ t₀ hf t
    rw [deriv_iteratedAircraftAngle_eq α β σ₀ t₀ hf] at hsub
    have hexpα : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * (α * 1)) t :=
      ((hasDerivAt_id t).const_mul α).exp
    convert (hsub.const_mul β).add (hexpα.mul (hasDerivAt_innerAngleInt1 α t₀ hf t)) using 1
    have hexp_cancel : Real.exp (α * t) * (Real.exp (-α * t) * f t) = f t := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    linarith [show Real.exp (α * t) * (α * 1) * innerAngleInt1 α t₀ f t =
      α * Real.exp (α * t) * innerAngleInt1 α t₀ f t by ring]
  have hd3_fn : deriv^[3] (iteratedAircraftAngle α β σ₀ t₀ f) =
      deriv (deriv^[2] (iteratedAircraftAngle α β σ₀ t₀ f)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iterate_succ_apply']
  have hd3 : deriv^[3] (iteratedAircraftAngle α β σ₀ t₀ f) t =
      β * (β * (Real.exp (β * t) * innerAngleInt2 α β t₀ f t) +
        Real.exp (α * t) * innerAngleInt1 α t₀ f t) +
        (α * Real.exp (α * t) * innerAngleInt1 α t₀ f t + f t) := by
    rw [hd3_fn]
    exact HasDerivAt.deriv hderiv3
  rw [hd3, hd2, hd1]
  ring
end AircraftDynamics

/-! ### Errata Counterexamples for Theorem 20 -/

section AppthErrata
/-- **Erratum 1 for Theorem 20 (`sn-article.tex:1590–1710`)**:
Conditions `(F₁)` and `(F₂)` alone do not imply convergence of the feedback iteration Eq. (28).
On `TrajectorySpace 0 0 = C(Set.Icc (0 : ℝ) 0, ℝ)` with $\xi_0 = 0$, $\gamma = 0$, $GK = -3I$,
$\varkappa_0 \equiv 1$, and parameters $a = p = \omega = \delta = S = 1$, the iterates are
$\varkappa_n \equiv (-2)^n$, both `(F₁)` and `(F₂)` hold at every step, yet
$\|\varkappa_n\| = 2^n \to \infty$ and $\{\varkappa_n\}$ diverges. -/
theorem not_tendsto_of_appth_F1_F2 :
    ∃ (ξ₀ ξ₁ : ℝ) (_ : ξ₀ ≤ ξ₁) (γ : TrajectorySpace ξ₀ ξ₁)
      (GK : TrajectorySpace ξ₀ ξ₁ →ₗ[ℝ] TrajectorySpace ξ₀ ξ₁)
      (κ₀ : TrajectorySpace ξ₀ ξ₁) (ω δ a p S : ℝ)
      (Δ : ℕ → Set.Icc ξ₀ ξ₁ → ℝ),
      0 < ω ∧ 0 < δ ∧ 0 < a ∧ 1 ≤ p ∧ 0 < S ∧
      (let κ : ℕ → TrajectorySpace ξ₀ ξ₁ := fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀
       (∀ n : ℕ, ∀ ξ : Set.Icc ξ₀ ξ₁,
         Δ (n + 1) ξ = |κ (n + 1) ξ - κ n ξ - a| ^ p) ∧
       (∀ n : ℕ, ∀ ξ : Set.Icc ξ₀ ξ₁,
         ((ξ : ℝ) - ξ₀) * S * δ ≤ 1 + Real.exp ((Δ n ξ - Δ (n + 1) ξ - ω) / p)) ∧
       (∀ n : ℕ, ∀ ξ : Set.Icc ξ₀ ξ₁,
         (GK (κ (n + 1)) ξ - GK (κ n) ξ) / (κ (n + 1) ξ - κ n ξ - a) <
           -1 + Real.exp ((Δ (n + 1) ξ - Δ (n + 2) ξ - ω) / p)) ∧
       Tendsto (fun n ↦ ‖κ n‖) atTop atTop ∧
       ∀ κ_star : TrajectorySpace ξ₀ ξ₁, ¬ Tendsto κ atTop (nhds κ_star)) := by
  let ξ₀ : ℝ := 0
  let ξ₁ : ℝ := 0
  let γ : TrajectorySpace ξ₀ ξ₁ := 0
  let GK : TrajectorySpace ξ₀ ξ₁ →ₗ[ℝ] TrajectorySpace ξ₀ ξ₁ := (-3 : ℝ) • LinearMap.id
  let κ₀ : TrajectorySpace ξ₀ ξ₁ := 1
  let κ : ℕ → TrajectorySpace ξ₀ ξ₁ := fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀
  have hGK_apply : ∀ (m : ℕ) (ξ : Set.Icc ξ₀ ξ₁), GK (κ m) ξ = -3 * κ m ξ := fun m ξ ↦ by
    change ((-3 : ℝ) • κ m) ξ = -3 * κ m ξ
    simp [smul_eq_mul]
  have hκ_eq : ∀ (n : ℕ) (ξ : Set.Icc ξ₀ ξ₁), κ n ξ = (-2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => intro ξ; simp [κ, κ₀]
    | succ k ih =>
      intro ξ
      dsimp only [κ]
      rw [iterate_succ_apply' _ k κ₀, flightFeedbackOp_eval, hGK_apply k ξ, ih ξ, pow_succ']
      have hγ : γ ξ = 0 := rfl
      rw [hγ]
      ring
  have hnorm : ∀ n : ℕ, ‖κ n‖ = (2 : ℝ) ^ n := fun n ↦ by
    refine le_antisymm ((dist_zero_right (κ n)).symm ▸
      (ContinuousMap.dist_le (pow_nonneg (by norm_num) n)).mpr fun ξ ↦ by simp [hκ_eq n ξ]) ?_
    have hle := ContinuousMap.norm_coe_le_norm (κ n) ⟨0, ⟨le_rfl, le_rfl⟩⟩
    simpa [Real.norm_eq_abs, hκ_eq n _, abs_pow] using hle
  have hnorm_top : Tendsto (fun n ↦ ‖κ n‖) atTop atTop := by
    simp_rw [hnorm]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  let Δ : ℕ → Set.Icc ξ₀ ξ₁ → ℝ := fun n ξ ↦
    match n with
    | 0 => |κ 0 ξ - 1| ^ (1 : ℝ)
    | m + 1 => |κ (m + 1) ξ - κ m ξ - 1| ^ (1 : ℝ)
  refine ⟨ξ₀, ξ₁, le_rfl, γ, GK, κ₀, 1, 1, 1, 1, 1, Δ,
    zero_lt_one, zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, fun _ _ ↦ rfl, ?_, ?_,
    hnorm_top, fun _ hconv ↦ not_tendsto_atTop_of_tendsto_nhds hconv.norm hnorm_top⟩
  · intro n ξ
    have hξ0 : (ξ : ℝ) = 0 := le_antisymm ξ.2.2 ξ.2.1
    simp only [ξ₀, hξ0, sub_self, zero_mul, div_one]
    linarith [Real.exp_pos (Δ n ξ - Δ (n + 1) ξ - 1)]
  · intro n ξ
    simp only [div_one]
    rw [hGK_apply (n + 1) ξ, hGK_apply n ξ, hκ_eq (n + 1) ξ, hκ_eq n ξ, pow_succ']
    have hnum : -3 * (-2 * (-2 : ℝ) ^ n) - -3 * (-2 : ℝ) ^ n = 9 * (-2 : ℝ) ^ n := by ring
    have hden : -2 * (-2 : ℝ) ^ n - (-2 : ℝ) ^ n - 1 = -3 * (-2 : ℝ) ^ n - 1 := by ring
    rw [hnum, hden]
    have hratio : (9 * (-2 : ℝ) ^ n) / (-3 * (-2 : ℝ) ^ n - 1) < -1 := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hpos : (1 : ℝ) ≤ (-2 : ℝ) ^ (k + k) := by
          rw [← two_mul, pow_mul]
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (-2 : ℝ) ^ 2)
        rw [div_lt_iff_of_neg (by linarith)]
        linarith
      · have hneg : (-2 : ℝ) ^ (2 * k + 1) ≤ -2 := by
          rw [pow_succ', pow_mul]
          have hk : (1 : ℝ) ≤ ((-2 : ℝ) ^ 2) ^ k :=
            one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (-2 : ℝ) ^ 2)
          linarith
        rw [div_lt_iff₀ (by linarith)]
        linarith
    linarith [Real.exp_pos (Δ (n + 1) ξ - Δ (n + 2) ξ - 1)]

/-- **Erratum 2 for Theorem 20 (`sn-article.tex:1609–1613`)**:
When $S(\xi, \zeta) = \zeta + a$ with a strictly positive shift $a > 0$, any sequence
$u_n = M_{n+1} + a^p$ ($M_{n+1} \ge 0$, $p \in \mathbb{R}$) is bounded below by $a^p > 0$ and
therefore cannot converge to $0$; consequently, no Wardowski function $F \in \mathcal{F}$ and
$\omega > 0$ can satisfy $\omega + F(u_{n+1}) \le F(u_n)$ for all $n \in \mathbb{N}$. -/
theorem not_wardowski_step_of_pos_shift {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n)
    {a ω : ℝ} (p : ℝ) (ha : 0 < a) {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    (hω : 0 < ω) :
    ¬ ∀ n : ℕ, ω + F (M (n + 1) + a ^ p) ≤ F (M n + a ^ p) := by
  intro hstep
  let u : ℕ → ℝ := fun n ↦ M n + a ^ p
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp only [u]; linarith [hM n]
  have hiter : ∀ n : ℕ, F (u n) ≤ F (u 0) - (n : ℝ) * ω := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => have hk := hstep k; push_cast; linarith
  have htend_rhs : Tendsto (fun n : ℕ ↦ F (u 0) - (n : ℝ) * ω) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (tendsto_const_nhds (x := F (u 0))).add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hω))
  have hu_tend : Tendsto u atTop (nhds 0) :=
    (hF.tendsto_zero_iff_tendsto_atBot hu_pos).mpr (tendsto_atBot_mono hiter htend_rhs)
  have hle0 : a ^ p ≤ 0 :=
    ge_of_tendsto hu_tend (Eventually.of_forall fun n ↦ by dsimp only [u]; linarith [hM n])
  linarith

/-- Consequence of Erratum 2 on `TrajectorySpace ξ₀ ξ₁` ($\xi_0 \le \xi_1$): for any
$p \in \mathbb{R}$ and any constant positive shift $a > 0$, no operator $T$ on
`TrajectorySpace ξ₀ ξ₁` can be an $S^F$-contraction with respect to `SuperMetric.rpowDist p` and
$S(f, g) = g + a$. -/
theorem not_isSFContraction_const_add_rpowDist {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ ≤ ξ₁)
    (p : ℝ) {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ)
    (T : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁) :
    ¬ IsSFContraction (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p)
        (fun _ g ↦ g + ContinuousMap.const _ a) F T := by
  rintro ⟨ω, hF, hω, hcontr⟩
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  let S : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁ :=
    fun _ g ↦ g + ContinuousMap.const _ a
  let κ₀ : TrajectorySpace ξ₀ ξ₁ := 0
  let M : ℕ → ℝ := fun n ↦
    SuperMetric.rpowDist p (T^[n + 1] κ₀) (T^[n] κ₀ + ContinuousMap.const _ a)
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have hdist_const : dist (ContinuousMap.const (Set.Icc ξ₀ ξ₁) (0 : ℝ))
      (ContinuousMap.const (Set.Icc ξ₀ ξ₁) a) = a := by
    refine le_antisymm ((ContinuousMap.dist_le ha.le).mpr fun _ ↦ by
      simp [Real.dist_eq, abs_of_pos ha]) ?_
    let pt : Set.Icc ξ₀ ξ₁ := ⟨ξ₀, Set.left_mem_Icc.mpr hξ⟩
    have hle : dist (ContinuousMap.const (Set.Icc ξ₀ ξ₁) (0 : ℝ) pt)
        (ContinuousMap.const (Set.Icc ξ₀ ξ₁) a pt) ≤
        dist (ContinuousMap.const (Set.Icc ξ₀ ξ₁) (0 : ℝ))
          (ContinuousMap.const (Set.Icc ξ₀ ξ₁) a) := ContinuousMap.dist_apply_le_dist pt
    simpa [pt, Real.dist_eq, abs_of_pos ha] using hle
  have haux_eq : ∀ n : ℕ,
      auxSum (SuperMetric.rpowDist p) S (T^[n + 1] κ₀) (T^[n] κ₀) = M n + a ^ p := by
    intro n
    simp only [auxSum_apply, S, M, SuperMetric.rpowDist_apply]
    congr 1
    have hshift : dist (T^[n] κ₀) (T^[n] κ₀ + ContinuousMap.const _ a) =
        dist (ContinuousMap.const (Set.Icc ξ₀ ξ₁) (0 : ℝ))
          (ContinuousMap.const (Set.Icc ξ₀ ξ₁) a) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; ext ξ; simp
    rw [hshift, hdist_const]
  refine not_wardowski_step_of_pos_shift hM_nonneg p ha hF hω fun n ↦ ?_
  have hpos : auxSum (SuperMetric.rpowDist p) S (T (T^[n + 1] κ₀)) (T (T^[n] κ₀)) ≠ 0 := by
    rw [← iterate_succ_apply' T (n + 1) κ₀, ← iterate_succ_apply' T n κ₀, haux_eq (n + 1)]
    linarith [hM_nonneg (n + 1)]
  have hineq := (hcontr (T^[n + 1] κ₀) (T^[n] κ₀) hpos).2
  rwa [← iterate_succ_apply' T (n + 1) κ₀, ← iterate_succ_apply' T n κ₀,
    haux_eq (n + 1), haux_eq n] at hineq

end AppthErrata

/-! ### Sharp Repairs for Theorem 20 -/

section AppthRepairs

/-- **Sharp Repair 1 (general $p \ge 1$ with Cauchy orbits)**:
When the feedback operator `flightFeedbackOp γ GK` is an $S^F$-contraction on
`(TrajectorySpace ξ₀ ξ₁, SuperMetric.rpowDist p)` ($p \ge 1$) satisfying orbital sequential
continuity and having Cauchy Picard orbits, it is a Picard operator whose unique fixed point
$\varkappa^*$ satisfies $\mathcal{G}K\varkappa^* = \gamma$ and
$\lim_{n \to \infty} T^n \varkappa_0 = \varkappa^*$ uniformly on $[\xi_0, \xi_1]$. -/
theorem flightFeedbackOp_isPicardOperator_of_isSFContraction_of_cauchy {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ ≤ ξ₁)
    {p : ℝ} (hp : 1 ≤ p) {γ : TrajectorySpace ξ₀ ξ₁}
    {GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁}
    {S : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁} {F : ℝ → ℝ}
    (hSF : IsSFContraction (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p) S F
      (flightFeedbackOp γ GK))
    (hcont : HasOrbitalSequentialContinuity
      (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p) (flightFeedbackOp γ GK))
    (hcauchy : ∀ κ₀ : TrajectorySpace ξ₀ ξ₁,
      SuperMetric.IsCauchySeq (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p)
        (fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀)) :
    SuperMetric.IsPicardOperator (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) p)
      (flightFeedbackOp γ GK) ∧
      ∃! κ_star : TrajectorySpace ξ₀ ξ₁,
        GK κ_star = γ ∧
        ∀ κ₀ : TrajectorySpace ξ₀ ξ₁,
          Tendsto (fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀) atTop (nhds κ_star) := by
  have : Nonempty (Set.Icc ξ₀ ξ₁) := ⟨⟨ξ₀, Set.left_mem_Icc.mpr hξ⟩⟩
  have hp_pos : 0 < p := by linarith
  have hp_inv : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have hsm := (trajectorySpace_isUniformSuperMetric_rpowDist ξ₀ ξ₁ hp).1
  have hcomp := trajectorySpace_isComplete_rpowDist ξ₀ ξ₁ hp
  have hpic := isPicardOperator_of_isSFContraction_of_converges hsm hSF hcont
    (fun κ₀ ↦ hcomp _ (hcauchy κ₀))
  obtain ⟨κ_star, ⟨hfix, hconv_rpow⟩, huniq⟩ := hpic
  have hconv_nhds : ∀ κ₀ : TrajectorySpace ξ₀ ξ₁,
      Tendsto (fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀) atTop (nhds κ_star) := fun κ₀ ↦ by
    have h0 := SuperMetric.convergesTo_iff.mp (hconv_rpow κ₀)
    simp only [SuperMetric.rpowDist_apply] at h0
    rw [tendsto_iff_dist_tendsto_zero]
    have hrpow := h0.rpow_const (Or.inr hp_inv.le)
    rw [Real.zero_rpow hp_inv.ne'] at hrpow
    exact hrpow.congr fun n ↦ by
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  exact ⟨⟨κ_star, ⟨hfix, hconv_rpow⟩, huniq⟩, κ_star,
    ⟨isFixedPt_flightFeedbackOp_iff.mp hfix, hconv_nhds⟩,
    fun κ' ⟨hGK', _⟩ ↦
      eq_of_isFixedPt_isSFContraction hsm hSF (isFixedPt_flightFeedbackOp_iff.mpr hGK') hfix⟩

/-- **Sharp Repair 1 ($p = 1$ metric case, no extra Cauchy hypothesis needed)**:
When $p = 1$, every $S^F$-contraction `flightFeedbackOp γ GK` on
`(TrajectorySpace ξ₀ ξ₁, SuperMetric.rpowDist 1)` with orbital sequential continuity is a Picard
operator whose unique fixed point $\varkappa^*$ satisfies $\mathcal{G}K\varkappa^* = \gamma$ and
attracts every initial control $\varkappa_0$ uniformly on $[\xi_0, \xi_1]$. -/
theorem flightFeedbackOp_isPicardOperator_of_isSFContraction {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ ≤ ξ₁)
    {γ : TrajectorySpace ξ₀ ξ₁}
    {GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁}
    {S : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁} {F : ℝ → ℝ}
    (hSF : IsSFContraction (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) 1) S F
      (flightFeedbackOp γ GK))
    (hcont : HasOrbitalSequentialContinuity
      (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) 1) (flightFeedbackOp γ GK)) :
    SuperMetric.IsPicardOperator (SuperMetric.rpowDist (X := TrajectorySpace ξ₀ ξ₁) 1)
      (flightFeedbackOp γ GK) ∧
      ∃! κ_star : TrajectorySpace ξ₀ ξ₁,
        GK κ_star = γ ∧
        ∀ κ₀ : TrajectorySpace ξ₀ ξ₁,
          Tendsto (fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀) atTop (nhds κ_star) := by
  have : Nonempty (Set.Icc ξ₀ ξ₁) := ⟨⟨ξ₀, Set.left_mem_Icc.mpr hξ⟩⟩
  have hsm := (trajectorySpace_isUniformSuperMetric_rpowDist ξ₀ ξ₁ le_rfl).1
  have hcomp := trajectorySpace_isComplete_rpowDist ξ₀ ξ₁ le_rfl
  have htri : ∀ a b c : TrajectorySpace ξ₀ ξ₁,
      SuperMetric.rpowDist 1 a b ≤ SuperMetric.rpowDist 1 a c + SuperMetric.rpowDist 1 c b :=
    fun a b c ↦ by simpa [SuperMetric.rpowDist_apply] using dist_triangle a c b
  obtain ⟨κ_star, ⟨hfix, hconv_rpow⟩, huniq⟩ :=
    isPicardOperator_of_isSFContraction_of_triangle hsm hcomp htri hSF hcont
  exact ⟨⟨κ_star, ⟨hfix, hconv_rpow⟩, huniq⟩, κ_star,
    ⟨isFixedPt_flightFeedbackOp_iff.mp hfix, fun κ₀ ↦ tendsto_iff_dist_tendsto_zero.mpr (by
      simpa [SuperMetric.convergesTo_iff, SuperMetric.rpowDist_apply] using hconv_rpow κ₀)⟩,
    fun κ' ⟨hGK', _⟩ ↦
      eq_of_isFixedPt_isSFContraction hsm hSF (isFixedPt_flightFeedbackOp_iff.mpr hGK') hfix⟩

/-- **Sharp Repair 2 for Theorem 20 ($a = 0$, $S(f, g) = g$, $F(t) = \ln t + t$)**:
Under the two-sided gain bound
$|\mathcal{G}K\varkappa_n(\xi) - \mathcal{G}K\varkappa_{n-1}(\xi) + \varkappa_n(\xi) -
\varkappa_{n-1}(\xi)|^p \le e^{M_{n-1} - M_n - \omega} |\varkappa_n(\xi) - \varkappa_{n-1}(\xi)|^p$
for $p \ge 1$ and $\omega > 0$ (where $M_n = \|\varkappa_{n+1} - \varkappa_n\|_\infty^p$), the
successive step powers satisfy the Wardowski contraction inequality
$\omega + F(M_{n+1}) \le F(M_n)$ for $F(t) = \ln t + t$ whenever $M_{n+1} \ne 0$, the step
distances $\sum_{n=0}^\infty \|\varkappa_n - \varkappa_{n+1}\|_\infty$ are summable, and
$\{\varkappa_n\}$ converges uniformly on $[\xi_0, \xi_1]$ to a control $\varkappa^*$ satisfying
$\mathcal{G}K\varkappa^* = \gamma$ (whenever $\mathcal{G}K$ is continuous). -/
theorem flightFeedbackOp_converges_of_twoSided_gain_bound {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ ≤ ξ₁)
    {γ : TrajectorySpace ξ₀ ξ₁}
    {GK : TrajectorySpace ξ₀ ξ₁ → TrajectorySpace ξ₀ ξ₁} (hGK : Continuous GK)
    (κ₀ : TrajectorySpace ξ₀ ξ₁) {ω p : ℝ} (hω : 0 < ω) (hp : 1 ≤ p)
    (hgain :
      let κ : ℕ → TrajectorySpace ξ₀ ξ₁ := fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀
      let M : ℕ → ℝ := fun n ↦ SuperMetric.rpowDist p (κ (n + 1)) (κ n)
      ∀ n : ℕ, M (n + 1) ≠ 0 → ∀ ξ : Set.Icc ξ₀ ξ₁,
        |GK (κ (n + 1)) ξ - GK (κ n) ξ + κ (n + 1) ξ - κ n ξ| ^ p ≤
          Real.exp (M n - M (n + 1) - ω) * |κ (n + 1) ξ - κ n ξ| ^ p) :
    let κ : ℕ → TrajectorySpace ξ₀ ξ₁ := fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀
    let M : ℕ → ℝ := fun n ↦ SuperMetric.rpowDist p (κ (n + 1)) (κ n)
    (∀ n : ℕ, M (n + 1) ≠ 0 → ω + wardowskiF2 (M (n + 1)) ≤ wardowskiF2 (M n)) ∧
      Summable (fun n ↦ dist (κ n) (κ (n + 1))) ∧
      ∃ κ_star : TrajectorySpace ξ₀ ξ₁,
        Tendsto κ atTop (nhds κ_star) ∧ GK κ_star = γ := by
  dsimp only
  let κ : ℕ → TrajectorySpace ξ₀ ξ₁ := fun n ↦ (flightFeedbackOp γ GK)^[n] κ₀
  let M : ℕ → ℝ := fun n ↦ SuperMetric.rpowDist p (κ (n + 1)) (κ n)
  have : Nonempty (Set.Icc ξ₀ ξ₁) := ⟨⟨ξ₀, Set.left_mem_Icc.mpr hξ⟩⟩
  have hp_pos : 0 < p := by linarith
  have hp_inv : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have hκ_diff : ∀ (n : ℕ) (ξ : Set.Icc ξ₀ ξ₁),
      κ (n + 2) ξ - κ (n + 1) ξ = GK (κ (n + 1)) ξ - GK (κ n) ξ + κ (n + 1) ξ - κ n ξ := by
    intro n ξ; dsimp only [κ]
    rw [iterate_succ_apply', iterate_succ_apply', flightFeedbackOp_eval, flightFeedbackOp_eval]
    ring
  have hM_exp : ∀ n : ℕ, M (n + 1) ≠ 0 →
      M (n + 1) ≤ Real.exp (M n - M (n + 1) - ω) * M n := by
    intro n hne
    let C : ℝ := Real.exp (M n - M (n + 1) - ω) * M n
    have hC_nonneg : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (hM_nonneg n)
    have hdist_le : dist (κ (n + 2)) (κ (n + 1)) ≤ C ^ (1 / p) := by
      rw [ContinuousMap.dist_le (Real.rpow_nonneg hC_nonneg _)]
      intro ξ
      rw [Real.dist_eq, hκ_diff n ξ]
      have hpt : |GK (κ (n + 1)) ξ - GK (κ n) ξ + κ (n + 1) ξ - κ n ξ| ^ p ≤ C := by
        refine (hgain n hne ξ).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        have hcoe : dist (κ (n + 1) ξ) (κ n ξ) ≤ dist (κ (n + 1)) (κ n) :=
          ContinuousMap.dist_apply_le_dist ξ
        rw [Real.dist_eq] at hcoe
        exact Real.rpow_le_rpow (abs_nonneg _) hcoe hp_pos.le
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hpt hp_inv.le
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
    have hpow := Real.rpow_le_rpow dist_nonneg hdist_le hp_pos.le
    rwa [← Real.rpow_mul hC_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hpos0_of_hne : ∀ n : ℕ, M (n + 1) ≠ 0 → 0 < M n := by
    intro n hne
    have hpos1 : 0 < M (n + 1) := lt_of_le_of_ne (hM_nonneg (n + 1)) (Ne.symm hne)
    by_contra hle0
    have h0 : M n = 0 := le_antisymm (not_lt.mp hle0) (hM_nonneg n)
    have hexp := hM_exp n hne
    rw [h0, mul_zero] at hexp; linarith
  have hward : ∀ n : ℕ, M (n + 1) ≠ 0 →
      ω + wardowskiF2 (M (n + 1)) ≤ wardowskiF2 (M n) := by
    intro n hne
    have hpos1 : 0 < M (n + 1) := lt_of_le_of_ne (hM_nonneg (n + 1)) (Ne.symm hne)
    have hlog := Real.log_le_log hpos1 (hM_exp n hne)
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos0_of_hne n hne).ne', Real.log_exp] at hlog
    simp only [wardowskiF2_apply]; linarith
  have hmono : ∀ n : ℕ, M (n + 1) ≤ M n := fun n ↦ by
    by_cases hne : M (n + 1) = 0
    · rw [hne]; exact hM_nonneg n
    · exact (isWardowskiFunction_wardowskiF2.lt_of_add_le hω (hward n hne)
        (lt_of_le_of_ne (hM_nonneg (n + 1)) (Ne.symm hne)) (hpos0_of_hne n hne)).le
  have hsum : Summable (fun n ↦ dist (κ n) (κ (n + 1))) := by
    by_cases hzero : ∃ n₀ : ℕ, M n₀ = 0
    · obtain ⟨n₀, hn₀⟩ := hzero
      have hM_zero : ∀ k : ℕ, M (n₀ + k) = 0 := fun k ↦ by
        induction k with
        | zero => simpa using hn₀
        | succ m ih =>
          rw [← Nat.add_assoc]
          exact le_antisymm ((hmono (n₀ + m)).trans ih.le) (hM_nonneg _)
      rw [← summable_nat_add_iff n₀]
      have hterm0 : ∀ k : ℕ, dist (κ (k + n₀)) (κ (k + n₀ + 1)) = 0 := fun k ↦ by
        have hMk := hM_zero k
        simp only [M, SuperMetric.rpowDist_apply, Real.rpow_eq_zero dist_nonneg hp_pos.ne',
          dist_eq_zero] at hMk
        rw [Nat.add_comm k n₀, hMk, dist_self]
      simp_rw [hterm0]; exact summable_zero
    · push Not at hzero
      have hpos : ∀ n : ℕ, 0 < M n := fun n ↦ lt_of_le_of_ne (hM_nonneg n) (Ne.symm (hzero n))
      have hiter : ∀ n : ℕ, wardowskiF2 (M n) ≤ wardowskiF2 (M 0) - (n : ℝ) * ω := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => have hk := hward k (hzero (k + 1)); push_cast; linarith
      let C₀ : ℝ := (M 0 * Real.exp (M 0)) ^ (1 / p)
      let r : ℝ := Real.exp (-ω / p)
      have hgeom_sum : Summable (fun n : ℕ ↦ C₀ * r ^ n) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hω) hp_pos))).mul_left C₀
      refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hgeom_sum
      have hMn : (dist (κ n) (κ (n + 1))) ^ p ≤ (M 0 * Real.exp (M 0)) * (Real.exp (-ω)) ^ n := by
        have hle : M n ≤ (M 0 * Real.exp (M 0)) * (Real.exp (-ω)) ^ n := by
          have hlog_le : Real.log (M n) ≤ Real.log (M 0) + M 0 - (n : ℝ) * ω := by
            have hi := hiter n; simp only [wardowskiF2_apply] at hi; linarith [hpos n]
          calc M n = Real.exp (Real.log (M n)) := (Real.exp_log (hpos n)).symm
            _ ≤ Real.exp (Real.log (M 0) + M 0 - (n : ℝ) * ω) := Real.exp_le_exp.mpr hlog_le
            _ = (M 0 * Real.exp (M 0)) * (Real.exp (-ω)) ^ n := by
                rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (hpos 0),
                  ← Real.exp_nat_mul]; ring_nf
        simpa only [M, SuperMetric.rpowDist_apply, dist_comm] using hle
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hMn hp_inv.le
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow (mul_nonneg (hM_nonneg 0) (Real.exp_pos _).le)
          (pow_nonneg (Real.exp_pos _).le n),
        ← Real.rpow_natCast (Real.exp (-ω)) n, ← Real.rpow_mul (Real.exp_pos _).le,
        ← Real.exp_mul, mul_comm (n : ℝ) (1 / p), ← mul_assoc,
        Real.exp_mul, Real.rpow_natCast] at hrpow
      simpa only [C₀, r, neg_div, div_eq_mul_inv, one_mul] using hrpow
  obtain ⟨κ_star, hconv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  have hconv_next : Tendsto (fun n ↦ κ (n + 1)) atTop (nhds (flightFeedbackOp γ GK κ_star)) := by
    have hT_cont : Continuous (flightFeedbackOp γ GK) :=
      (continuous_const.neg.add hGK).add continuous_id
    simpa only [κ, Function.comp_def, iterate_succ_apply'] using
      (hT_cont.continuousAt.tendsto).comp hconv
  have hfix : IsFixedPt (flightFeedbackOp γ GK) κ_star :=
    tendsto_nhds_unique hconv_next (hconv.comp (tendsto_add_atTop_nat 1))
  exact ⟨hward, hsum, κ_star, hconv, isFixedPt_flightFeedbackOp_iff.mp hfix⟩

end AppthRepairs

end Papers.arxiv_2603_10556
