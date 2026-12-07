module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Degenerate Fisher–KPP Travelling Fronts and Phase-Space Formulations

Core definitions, wave speeds, travelling-wave ODE and PDE reductions, singular and
desingularised phase-space vector fields, equilibria, and reparametrization bridges for
$u_t = (u^n u_x)_x + u(1 - u^n)$ from Zak Sattar, *Geometric desingularisation of the
sharp-to-smooth travelling wave transition* (`arXiv:2608.23489v2`, Sections 1–2).

## Main declarations

- **Wave speeds**: `Papers.arxiv_2608_23489.minWaveSpeed`,
  `Papers.arxiv_2608_23489.pertWaveSpeed`, `Papers.arxiv_2608_23489.minWaveSpeed_sq`,
  `Papers.arxiv_2608_23489.one_add_mul_minWaveSpeed_sq`,
  `Papers.arxiv_2608_23489.one_add_mul_minWaveSpeed`,
  `Papers.arxiv_2608_23489.sqrt_mul_minWaveSpeed`.
- **PDE and travelling-wave ODE**: `Papers.arxiv_2608_23489.IsDegenerateFisherKPPSol`,
  `Papers.arxiv_2608_23489.IsTravellingWaveODESol`,
  `Papers.arxiv_2608_23489.IsSmoothMonotoneFront`,
  `Papers.arxiv_2608_23489.IsSmoothMonotonePDEFront`,
  `Papers.arxiv_2608_23489.IsTravellingWaveODESol.isDegenerateFisherKPPSol`,
  `Papers.arxiv_2608_23489.IsSmoothMonotoneFront.isSmoothMonotonePDEFront`.
- **Phase-space systems and reparametrization**:
  `Papers.arxiv_2608_23489.IsSingularODESolOn`,
  `Papers.arxiv_2608_23489.isSingularODESolOn_iff_of_isOpen`,
  `Papers.arxiv_2608_23489.isSingularODESolOn_univ_iff`,
  `Papers.arxiv_2608_23489.desingPhaseField`, `Papers.arxiv_2608_23489.pertPhaseField2D`,
  `Papers.arxiv_2608_23489.pertPhaseField`, `Papers.arxiv_2608_23489.pertPhaseField2D_shift`,
  `Papers.arxiv_2608_23489.pertPhaseField2D_drift_factor`,
  `Papers.arxiv_2608_23489.equilQMinus`, `Papers.arxiv_2608_23489.equilQPlus`,
  `Papers.arxiv_2608_23489.equilQZero`, `Papers.arxiv_2608_23489.IsHeteroclinicSolUW`,
  `Papers.arxiv_2608_23489.contDiff_of_autonomous`,
  `Papers.arxiv_2608_23489.reparam_pertPhaseField2D`,
  `Papers.arxiv_2608_23489.IsHeteroclinicSolUW.isSmoothMonotoneFront_reparam`.

## Source correspondence

- Section 1 (`\eqref{pde1}`): `IsDegenerateFisherKPPSol`, `minWaveSpeed`,
  `pertWaveSpeed`, `IsSmoothMonotoneFront`, `IsSmoothMonotonePDEFront`.
- Section 2 (`\eqref{tw ode}`–`\eqref{ode epsilon}`): `IsTravellingWaveODESol`,
  `IsSingularODESolOn`, `desingPhaseField`, `pertPhaseField2D`, `pertPhaseField`, `equilQMinus`,
  `equilQPlus`, `equilQZero`, `IsHeteroclinicSolUW`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23489

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Minimal and Perturbed Wave Speeds -/

/-- Minimal wave speed $c_{\min} = \frac{1}{\sqrt{1+n}}$ for $u_t = (u^n u_x)_x + u(1 - u^n)$. -/
noncomputable def minWaveSpeed (n : ℕ) : ℝ := 1 / √(1 + (n : ℝ))

/-- Definitional unfolding of `minWaveSpeed`. -/
theorem minWaveSpeed_def (n : ℕ) : minWaveSpeed n = 1 / √(1 + (n : ℝ)) := rfl

@[simp, grind =] theorem minWaveSpeed_apply (n : ℕ) : minWaveSpeed n = 1 / √(1 + (n : ℝ)) := rfl

private lemma one_add_natCast_pos (n : ℕ) : (0 : ℝ) < 1 + (n : ℝ) := by positivity

/-- The minimal wave speed $c_{\min} = \frac{1}{\sqrt{1+n}}$ is strictly positive. -/
theorem minWaveSpeed_pos (n : ℕ) : 0 < minWaveSpeed n := by rw [minWaveSpeed_def]; positivity

/-- The minimal wave speed $c_{\min} = \frac{1}{\sqrt{1+n}}$ is nonzero. -/
theorem minWaveSpeed_ne_zero (n : ℕ) : minWaveSpeed n ≠ 0 := (minWaveSpeed_pos n).ne'

/-- Squared minimal wave speed identity $c_{\min}^2 = \frac{1}{1+n}$. -/
theorem minWaveSpeed_sq (n : ℕ) : minWaveSpeed n ^ 2 = 1 / (1 + (n : ℝ)) := by
  rw [minWaveSpeed_def, div_pow, one_pow, Real.sq_sqrt (one_add_natCast_pos n).le]

/-- Product identity $(1 + n) c_{\min}^2 = 1$. -/
theorem one_add_mul_minWaveSpeed_sq (n : ℕ) : (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 1 := by
  rw [minWaveSpeed_sq, mul_one_div_cancel (one_add_natCast_pos n).ne']

/-- Product identity $(1 + n) c_{\min} = \sqrt{1 + n}$. -/
theorem one_add_mul_minWaveSpeed (n : ℕ) :
    (1 + (n : ℝ)) * minWaveSpeed n = √(1 + (n : ℝ)) := by
  have hpos : (0 : ℝ) < √(1 + (n : ℝ)) := Real.sqrt_pos.mpr (one_add_natCast_pos n)
  rw [minWaveSpeed_def, mul_one_div, div_eq_iff hpos.ne', ← sq,
    Real.sq_sqrt (one_add_natCast_pos n).le]

/-- Product identity $\sqrt{1 + n} \, c_{\min} = 1$. -/
theorem sqrt_mul_minWaveSpeed (n : ℕ) : √(1 + (n : ℝ)) * minWaveSpeed n = 1 := by
  have hpos : (0 : ℝ) < √(1 + (n : ℝ)) := Real.sqrt_pos.mpr (one_add_natCast_pos n)
  rw [minWaveSpeed_def, mul_one_div_cancel hpos.ne']

/-- Perturbed wave speed $c = c_{\min} + \varepsilon = \frac{1}{\sqrt{1+n}} + \varepsilon$. -/
noncomputable def pertWaveSpeed (n : ℕ) (ε : ℝ) : ℝ := minWaveSpeed n + ε

/-- Definitional unfolding of `pertWaveSpeed`. -/
theorem pertWaveSpeed_def (n : ℕ) (ε : ℝ) : pertWaveSpeed n ε = minWaveSpeed n + ε := rfl

@[simp, grind =] theorem pertWaveSpeed_apply (n : ℕ) (ε : ℝ) :
    pertWaveSpeed n ε = minWaveSpeed n + ε := rfl

/-- At zero perturbation $\varepsilon = 0$, `pertWaveSpeed` equals `minWaveSpeed`. -/
theorem pertWaveSpeed_zero (n : ℕ) : pertWaveSpeed n 0 = minWaveSpeed n := by
  rw [pertWaveSpeed_def, add_zero]

/-- For $\varepsilon \ge 0$, the perturbed wave speed $c_{\min} + \varepsilon$ is positive. -/
theorem pertWaveSpeed_pos (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 < pertWaveSpeed n ε := by
  rw [pertWaveSpeed_def]; linarith [minWaveSpeed_pos n]

/-! ### 2. Degenerate Fisher–KPP PDE and Travelling-Wave ODE -/

/-- Classical $C^2$ solution $u(x, t)$ of $u_t = (u^n u_x)_x + u(1 - u^n)$ on $\mathbb{R}^2$. -/
def IsDegenerateFisherKPPSol (n : ℕ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧ ∀ x t : ℝ, deriv (fun s ↦ u x s) t =
    deriv (fun y ↦ u y t ^ n * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t ^ n)

/-- Definitional unfolding of `IsDegenerateFisherKPPSol`. -/
theorem isDegenerateFisherKPPSol_def (n : ℕ) (u : ℝ → ℝ → ℝ) :
    IsDegenerateFisherKPPSol n u ↔ ContDiff ℝ 2 (Function.uncurry u) ∧
      ∀ x t : ℝ, deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ u y t ^ n * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t ^ n) := Iff.rfl

@[simp, grind =] theorem isDegenerateFisherKPPSol_iff {n : ℕ} {u : ℝ → ℝ → ℝ} :
    IsDegenerateFisherKPPSol n u ↔ ContDiff ℝ 2 (Function.uncurry u) ∧
      ∀ x t : ℝ, deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ u y t ^ n * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t ^ n) := Iff.rfl

/-- Joint $C^2$ regularity of a classical degenerate Fisher–KPP solution. -/
protected theorem IsDegenerateFisherKPPSol.contDiff {n : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : IsDegenerateFisherKPPSol n u) : ContDiff ℝ 2 (Function.uncurry u) := hu.1

/-- Pointwise degenerate Fisher–KPP PDE identity $u_t = (u^n u_x)_x + u(1 - u^n)$. -/
protected theorem IsDegenerateFisherKPPSol.pde_eq {n : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : IsDegenerateFisherKPPSol n u) (x t : ℝ) : deriv (fun s ↦ u x s) t =
      deriv (fun y ↦ u y t ^ n * deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t ^ n) := hu.2 x t

/-- Classical $C^2$ profile $U(\eta)$ solving $-c U' = (U^n U')' + U(1 - U^n)$. -/
def IsTravellingWaveODESol (n : ℕ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧
    ∀ η : ℝ, -c * deriv U η = deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n)

/-- Definitional unfolding of `IsTravellingWaveODESol`. -/
theorem isTravellingWaveODESol_def (n : ℕ) (c : ℝ) (U : ℝ → ℝ) :
    IsTravellingWaveODESol n c U ↔ ContDiff ℝ 2 U ∧ ∀ η : ℝ, -c * deriv U η =
      deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n) := Iff.rfl

@[simp, grind =] theorem isTravellingWaveODESol_iff {n : ℕ} {c : ℝ} {U : ℝ → ℝ} :
    IsTravellingWaveODESol n c U ↔ ContDiff ℝ 2 U ∧ ∀ η : ℝ, -c * deriv U η =
      deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n) := Iff.rfl

/-- $C^2$ regularity of a classical travelling-wave ODE solution. -/
protected theorem IsTravellingWaveODESol.contDiff {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsTravellingWaveODESol n c U) : ContDiff ℝ 2 U := hU.1

/-- Pointwise travelling-wave ODE identity $-c U' = (U^n U')' + U(1 - U^n)$. -/
protected theorem IsTravellingWaveODESol.ode_eq {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsTravellingWaveODESol n c U) (η : ℝ) :
    -c * deriv U η = deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n) := hU.2 η

/-- Smooth strictly decreasing travelling-wave front $U : \mathbb{R} \to \mathbb{R}$ of speed $c$
connecting $\lim_{\eta \to -\infty} U(\eta) = 1$ to $\lim_{\eta \to +\infty} U(\eta) = 0$ in
$(0, 1)$. -/
def IsSmoothMonotoneFront (n : ℕ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) U ∧ StrictAnti U ∧ (∀ η : ℝ, 0 < U η ∧ U η < 1) ∧
    Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧ IsTravellingWaveODESol n c U

/-- Definitional unfolding of `IsSmoothMonotoneFront`. -/
theorem isSmoothMonotoneFront_def (n : ℕ) (c : ℝ) (U : ℝ → ℝ) :
    IsSmoothMonotoneFront n c U ↔ ContDiff ℝ (⊤ : ℕ∞) U ∧ StrictAnti U ∧
      (∀ η : ℝ, 0 < U η ∧ U η < 1) ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      IsTravellingWaveODESol n c U := Iff.rfl

@[simp, grind =] theorem isSmoothMonotoneFront_iff {n : ℕ} {c : ℝ} {U : ℝ → ℝ} :
    IsSmoothMonotoneFront n c U ↔ ContDiff ℝ (⊤ : ℕ∞) U ∧ StrictAnti U ∧
      (∀ η : ℝ, 0 < U η ∧ U η < 1) ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      IsTravellingWaveODESol n c U := Iff.rfl

/-- $C^\infty$ smoothness of a smooth monotone travelling-wave front profile. -/
protected theorem IsSmoothMonotoneFront.contDiff {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) : ContDiff ℝ (⊤ : ℕ∞) U := hU.1

/-- Strict antitone monotonicity of a smooth monotone travelling-wave front profile. -/
protected theorem IsSmoothMonotoneFront.strictAnti {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) : StrictAnti U := hU.2.1

/-- Pointwise $(0, 1)$ bounds of a smooth monotone travelling-wave front profile. -/
protected theorem IsSmoothMonotoneFront.bounds {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (η : ℝ) : 0 < U η ∧ U η < 1 := hU.2.2.1 η

/-- Strict positivity $0 < U(\eta)$ of a smooth monotone travelling-wave front profile. -/
protected theorem IsSmoothMonotoneFront.pos {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (η : ℝ) : 0 < U η := (hU.bounds η).1

/-- Strict upper bound $U(\eta) < 1$ of a smooth monotone travelling-wave front profile. -/
protected theorem IsSmoothMonotoneFront.lt_one {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (η : ℝ) : U η < 1 := (hU.bounds η).2

/-- Left asymptotic state $\lim_{\eta \to -\infty} U(\eta) = 1$ of a smooth monotone front. -/
protected theorem IsSmoothMonotoneFront.tendsto_atBot {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) : Tendsto U atBot (𝓝 1) := hU.2.2.2.1

/-- Right asymptotic state $\lim_{\eta \to +\infty} U(\eta) = 0$ of a smooth monotone front. -/
protected theorem IsSmoothMonotoneFront.tendsto_atTop {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) : Tendsto U atTop (𝓝 0) := hU.2.2.2.2.1

/-- Travelling-wave ODE satisfaction of a smooth monotone front profile. -/
protected theorem IsSmoothMonotoneFront.isTravellingWaveODESol {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) : IsTravellingWaveODESol n c U := hU.2.2.2.2.2

/-- Smooth monotone travelling-front solution $u(x, t) = U(x - c t)$ of the degenerate Fisher–KPP
equation with wave speed $c$ connecting $u = 1$ to $u = 0$. -/
def IsSmoothMonotonePDEFront (n : ℕ) (c : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ U : ℝ → ℝ, IsSmoothMonotoneFront n c U ∧ ∀ x t : ℝ, u x t = U (x - c * t)

/-- Definitional unfolding of `IsSmoothMonotonePDEFront`. -/
theorem isSmoothMonotonePDEFront_def (n : ℕ) (c : ℝ) (u : ℝ → ℝ → ℝ) :
    IsSmoothMonotonePDEFront n c u ↔
      ∃ U : ℝ → ℝ, IsSmoothMonotoneFront n c U ∧ ∀ x t : ℝ, u x t = U (x - c * t) := Iff.rfl

@[simp, grind =] theorem isSmoothMonotonePDEFront_iff {n : ℕ} {c : ℝ} {u : ℝ → ℝ → ℝ} :
    IsSmoothMonotonePDEFront n c u ↔
      ∃ U : ℝ → ℝ, IsSmoothMonotoneFront n c U ∧ ∀ x t : ℝ, u x t = U (x - c * t) := Iff.rfl

/-- Every classical solution $U$ of the travelling-wave ODE $-c U' = (U^n U')' + U(1 - U^n)$
induces a classical $C^2$ solution $u(x, t) = U(x - c t)$ of the degenerate Fisher–KPP PDE
$u_t = (u^n u_x)_x + u(1 - u^n)$. -/
protected theorem IsTravellingWaveODESol.isDegenerateFisherKPPSol {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsTravellingWaveODESol n c U) :
    IsDegenerateFisherKPPSol n (fun x t ↦ U (x - c * t)) := by
  have hdiffU : Differentiable ℝ U := hU.contDiff.differentiable (by decide)
  have hdiffU' : Differentiable ℝ (deriv U) := hU.contDiff.differentiable_deriv_two
  refine ⟨hU.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ p.1 - c * p.2), ?_⟩
  intro x t
  have ht_inner : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  have hut : deriv (fun s ↦ U (x - c * s)) t = -c * deriv U (x - c * t) := by
    have hcomp : HasDerivAt (fun s ↦ U (x - c * s)) (-c * deriv U (x - c * t)) t := by
      simpa [Function.comp_def, smul_eq_mul] using (hdiffU (x - c * t)).hasDerivAt.scomp t ht_inner
    exact hcomp.deriv
  have hux : ∀ y : ℝ, deriv (fun z ↦ U (z - c * t)) y = deriv U (y - c * t) := fun y ↦ by
    have hcomp : HasDerivAt (fun z ↦ U (z - c * t)) (deriv U (y - c * t)) y := by
      simpa [Function.comp_def] using
        (hdiffU (y - c * t)).hasDerivAt.scomp y ((hasDerivAt_id y).sub_const (c * t))
    exact hcomp.deriv
  have hflux_at : HasDerivAt (fun s ↦ U s ^ n * deriv U s)
      (deriv (fun s ↦ U s ^ n * deriv U s) (x - c * t)) (x - c * t) :=
    (((hdiffU (x - c * t)).pow n).mul (hdiffU' (x - c * t))).hasDerivAt
  have hflux : deriv (fun y ↦ U (y - c * t) ^ n * deriv (fun z ↦ U (z - c * t)) y) x =
      deriv (fun s ↦ U s ^ n * deriv U s) (x - c * t) := by
    have heq : (fun y ↦ U (y - c * t) ^ n * deriv (fun z ↦ U (z - c * t)) y) =
        fun y ↦ (fun s ↦ U s ^ n * deriv U s) (y - c * t) := by ext y; rw [hux y]
    rw [heq]
    have hcomp : HasDerivAt (fun y ↦ (fun s ↦ U s ^ n * deriv U s) (y - c * t))
        (deriv (fun s ↦ U s ^ n * deriv U s) (x - c * t)) x := by
      simpa [Function.comp_def] using hflux_at.scomp x ((hasDerivAt_id x).sub_const (c * t))
    exact hcomp.deriv
  rw [hut, hflux, hU.ode_eq (x - c * t)]

/-- Every smooth monotone travelling-wave front $U$ induces a smooth monotone PDE front
$u(x, t) = U(x - c t)$. -/
protected theorem IsSmoothMonotoneFront.isSmoothMonotonePDEFront {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) :
    IsSmoothMonotonePDEFront n c (fun x t ↦ U (x - c * t)) := ⟨U, hU, fun _ _ ↦ rfl⟩

/-- Space-time $C^\infty$ smoothness of $u(x, t) = U(x - c t)$ for a smooth monotone front. -/
protected theorem IsSmoothMonotoneFront.contDiff_uncurry {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun x t ↦ U (x - c * t)) :=
  hU.contDiff.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦ p.1 - c * p.2)

/-- The travelling wave $u(x, t) = U(x - c t)$ of a smooth monotone front solves the PDE. -/
protected theorem IsSmoothMonotoneFront.isDegenerateFisherKPPSol {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) : IsDegenerateFisherKPPSol n (fun x t ↦ U (x - c * t)) :=
  hU.isTravellingWaveODESol.isDegenerateFisherKPPSol

/-- Spatial strict monotonicity of $x \mapsto U(x - c t)$ at every fixed time $t$. -/
protected theorem IsSmoothMonotoneFront.strictAnti_spatial {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (t : ℝ) : StrictAnti (fun x ↦ U (x - c * t)) :=
  fun _ _ hxy ↦ hU.strictAnti (sub_lt_sub_right hxy (c * t))

/-- At every fixed time $t$ and position $x$, $U(x - c t)$ takes values strictly in $(0, 1)$. -/
protected theorem IsSmoothMonotoneFront.bounds_spatial {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (t x : ℝ) : 0 < U (x - c * t) ∧ U (x - c * t) < 1 :=
  hU.bounds (x - c * t)

/-- At every fixed time $t$, $x \mapsto U(x - c t)$ converges to $1$ as $x \to -\infty$. -/
protected theorem IsSmoothMonotoneFront.tendsto_spatial_atBot {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (t : ℝ) :
    Tendsto (fun x ↦ U (x - c * t)) atBot (𝓝 1) :=
  hU.tendsto_atBot.comp (tendsto_atBot_add_const_right atBot (-(c * t)) tendsto_id)

/-- At every fixed time $t$, $x \mapsto U(x - c t)$ converges to $0$ as $x \to +\infty$. -/
protected theorem IsSmoothMonotoneFront.tendsto_spatial_atTop {n : ℕ} {c : ℝ} {U : ℝ → ℝ}
    (hU : IsSmoothMonotoneFront n c U) (t : ℝ) :
    Tendsto (fun x ↦ U (x - c * t)) atTop (𝓝 0) :=
  hU.tendsto_atTop.comp (tendsto_atTop_add_const_right atTop (-(c * t)) tendsto_id)

/-! ### 3. Singular, Desingularised, and Shifted Phase-Space Systems -/

/-- Solution $(U, V)$ on $s \subseteq \mathbb{R}$ of $U' = U^{1-n} V$,
$U^n V' = -c V - V^2 - U^n(1 - U^n)$ with $U > 0$, formulated via `HasDerivWithinAt`. -/
def IsSingularODESolOn (n : ℕ) (c : ℝ) (U V : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ η ∈ s, 0 < U η) ∧ (∀ η ∈ s, HasDerivWithinAt U (U η ^ ((1 : ℤ) - n) * V η) s η) ∧
    (∀ η ∈ s, ∃ v' : ℝ,
      HasDerivWithinAt V v' s η ∧ U η ^ n * v' = -c * V η - V η ^ 2 - U η ^ n * (1 - U η ^ n))

/-- Definitional unfolding of `IsSingularODESolOn`. -/
theorem isSingularODESolOn_def (n : ℕ) (c : ℝ) (U V : ℝ → ℝ) (s : Set ℝ) :
    IsSingularODESolOn n c U V s ↔ (∀ η ∈ s, 0 < U η) ∧
      (∀ η ∈ s, HasDerivWithinAt U (U η ^ ((1 : ℤ) - n) * V η) s η) ∧
      (∀ η ∈ s, ∃ v' : ℝ, HasDerivWithinAt V v' s η ∧
        U η ^ n * v' = -c * V η - V η ^ 2 - U η ^ n * (1 - U η ^ n)) := Iff.rfl

@[simp, grind =] theorem isSingularODESolOn_iff {n : ℕ} {c : ℝ} {U V : ℝ → ℝ} {s : Set ℝ} :
    IsSingularODESolOn n c U V s ↔ (∀ η ∈ s, 0 < U η) ∧
      (∀ η ∈ s, HasDerivWithinAt U (U η ^ ((1 : ℤ) - n) * V η) s η) ∧
      (∀ η ∈ s, ∃ v' : ℝ, HasDerivWithinAt V v' s η ∧
        U η ^ n * v' = -c * V η - V η ^ 2 - U η ^ n * (1 - U η ^ n)) := Iff.rfl

private lemma zpow_one_sub_mul_pow_pred {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    u ^ ((1 : ℤ) - n) * u ^ (n - 1) = 1 := by
  have hexp : ((1 : ℤ) - n) + ((n - 1 : ℕ) : ℤ) = 0 := by omega
  rw [← zpow_natCast u (n - 1), ← zpow_add₀ hu, hexp, zpow_zero]

private lemma zpow_one_sub_eq_inv_pow_pred (u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    u ^ ((1 : ℤ) - n) = (u ^ (n - 1))⁻¹ := by
  have hexp : (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]

/-- Equivalence on any open set $s \subseteq \mathbb{R}$ (for $n \ge 1$) between solving the
singular first-order system `IsSingularODESolOn n c U V s` and $U > 0$ being $C^2$ on $s$ with
$V = U^{n-1} U'$ and $-c U' = (U^n U')' + U(1 - U^n)$ on $s$. -/
theorem isSingularODESolOn_iff_of_isOpen {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {U V : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) :
    IsSingularODESolOn n c U V s ↔
      (∀ η ∈ s, 0 < U η) ∧ ContDiffOn ℝ 2 U s ∧ (∀ η ∈ s, V η = U η ^ (n - 1) * deriv U η) ∧
        (∀ η ∈ s,
          -c * deriv U η = deriv (fun τ ↦ U τ ^ n * deriv U τ) η + U η * (1 - U η ^ n)) := by
  have hpow_succ : ∀ u : ℝ, u ^ (n - 1) * u = u ^ n := fun u ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  constructor
  · rintro ⟨hpos, hU_deriv, hV_deriv⟩
    have hU_at : ∀ η ∈ s, HasDerivAt U (U η ^ ((1 : ℤ) - n) * V η) η :=
      fun η hη ↦ (hU_deriv η hη).hasDerivAt (hs.mem_nhds hη)
    have hV_eq : ∀ η ∈ s, V η = U η ^ (n - 1) * deriv U η := fun η hη ↦ by
      rw [(hU_at η hη).deriv, ← mul_assoc, mul_comm (U η ^ (n - 1)),
        zpow_one_sub_mul_pow_pred (hpos η hη).ne' hn, one_mul]
    have hU_diffOn : DifferentiableOn ℝ U s := fun η hη ↦ (hU_deriv η hη).differentiableWithinAt
    have hV_diffOn : DifferentiableOn ℝ V s := fun η hη ↦
      (hV_deriv η hη).choose_spec.1.differentiableWithinAt
    have hU_contOn : ContinuousOn U s := hU_diffOn.continuousOn
    have hV_contOn : ContinuousOn V s := hV_diffOn.continuousOn
    have hU_c1 : ContDiffOn ℝ 1 U s := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨hU_diffOn, by simp, contDiffOn_zero.mpr ?_⟩
      refine ContinuousOn.congr ?_ (fun η hη ↦ (hU_at η hη).deriv)
      exact (((hU_contOn.pow (n - 1)).inv₀ (fun η hη ↦ pow_ne_zero _ (hpos η hη).ne')).congr
        (fun η _ ↦ zpow_one_sub_eq_inv_pow_pred (U η) hn)).mul hV_contOn
    have hV_c1 : ContDiffOn ℝ 1 V s := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨hV_diffOn, by simp, contDiffOn_zero.mpr ?_⟩
      have hv_formula :
          ∀ η ∈ s, deriv V η = (-c * V η - V η ^ 2 - U η ^ n * (1 - U η ^ n)) / U η ^ n := by
        intro η hη; obtain ⟨v', hv', hv_eq⟩ := hV_deriv η hη
        rw [(hv'.hasDerivAt (hs.mem_nhds hη)).deriv,
          eq_div_iff (pow_ne_zero n (hpos η hη).ne'), mul_comm, hv_eq]
      refine ContinuousOn.congr ?_ hv_formula
      exact (((continuousOn_const.mul hV_contOn).sub (hV_contOn.pow 2)).sub
        ((hU_contOn.pow n).mul (continuousOn_const.sub (hU_contOn.pow n)))).div
        (hU_contOn.pow n) (fun η hη ↦ pow_ne_zero n (hpos η hη).ne')
    have hU_c2 : ContDiffOn ℝ 2 U s := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨hU_diffOn, by simp, ContDiffOn.congr ?_ (fun η hη ↦ (hU_at η hη).deriv)⟩
      exact (((hU_c1.pow (n - 1)).inv (fun η hη ↦ pow_ne_zero _ (hpos η hη).ne')).congr
        (fun η _ ↦ zpow_one_sub_eq_inv_pow_pred (U η) hn)).mul hV_c1
    refine ⟨hpos, hU_c2, hV_eq, fun η hη ↦ ?_⟩
    obtain ⟨v', hv', hv_eq⟩ := hV_deriv η hη
    have hprod_at : HasDerivAt (fun τ ↦ U τ * V τ)
        ((U η ^ ((1 : ℤ) - n) * V η) * V η + U η * v') η :=
      (hU_at η hη).mul (hv'.hasDerivAt (hs.mem_nhds hη))
    have hloc_eq : (fun τ ↦ U τ ^ n * deriv U τ) =ᶠ[𝓝 η] (fun τ ↦ U τ * V τ) := by
      filter_upwards [hs.mem_nhds hη] with τ hτ
      rw [hV_eq τ hτ, ← mul_assoc, mul_comm (U τ) (U τ ^ (n - 1)), hpow_succ (U τ)]
    have hderiv_flux : deriv (fun τ ↦ U τ ^ n * deriv U τ) η =
        (U η ^ ((1 : ℤ) - n) * V η) * V η + U η * v' := by rw [hloc_eq.deriv_eq, hprod_at.deriv]
    apply mul_left_cancel₀ (pow_ne_zero (n - 1) (hpos η hη).ne')
    have h1 : U η ^ (n - 1) * ((U η ^ ((1 : ℤ) - n) * V η) * V η + U η * v') =
        -c * V η - U η ^ n * (1 - U η ^ n) := by
      calc
        U η ^ (n - 1) * ((U η ^ ((1 : ℤ) - n) * V η) * V η + U η * v')
            = (U η ^ ((1 : ℤ) - n) * U η ^ (n - 1)) * V η ^ 2 +
                (U η ^ (n - 1) * U η) * v' := by ring
        _ = V η ^ 2 + U η ^ n * v' := by
            rw [zpow_one_sub_mul_pow_pred (hpos η hη).ne' hn, hpow_succ (U η), one_mul]
        _ = -c * V η - U η ^ n * (1 - U η ^ n) := by linarith [hv_eq]
    calc
      U η ^ (n - 1) * (-c * deriv U η) = -c * (U η ^ (n - 1) * deriv U η) := by ring
      _ = -c * V η := by rw [← hV_eq η hη]
      _ = (-c * V η - U η ^ n * (1 - U η ^ n)) + U η ^ n * (1 - U η ^ n) := by ring
      _ = U η ^ (n - 1) * deriv (fun τ ↦ U τ ^ n * deriv U τ) η +
            (U η ^ (n - 1) * U η) * (1 - U η ^ n) := by rw [hderiv_flux, h1, hpow_succ (U η)]
      _ = U η ^ (n - 1) * (deriv (fun τ ↦ U τ ^ n * deriv U τ) η +
            U η * (1 - U η ^ n)) := by ring
  · rintro ⟨hpos, hU_c2, hV_eq, hode⟩
    have hU_diff : ∀ η ∈ s, DifferentiableAt ℝ U η := fun η hη ↦
      (hU_c2.contDiffAt (hs.mem_nhds hη)).differentiableAt (by decide)
    have hU'_c1 : ContDiffOn ℝ 1 (deriv U) s := hU_c2.deriv_of_isOpen hs (by decide)
    have hU'_diff : ∀ η ∈ s, DifferentiableAt ℝ (deriv U) η := fun η hη ↦
      (hU'_c1.contDiffAt (hs.mem_nhds hη)).differentiableAt (by decide)
    refine ⟨hpos, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
    · have hd : U η ^ ((1 : ℤ) - n) * V η = deriv U η := by
        rw [hV_eq η hη, ← mul_assoc, zpow_one_sub_mul_pow_pred (hpos η hη).ne' hn, one_mul]
      rw [hd]; exact (hU_diff η hη).hasDerivAt.hasDerivWithinAt
    · have hV_loc : V =ᶠ[𝓝 η] fun τ ↦ U τ ^ (n - 1) * deriv U τ := by
        filter_upwards [hs.mem_nhds hη] with τ hτ; exact hV_eq τ hτ
      have hW_at :=
        (((hU_diff η hη).pow (n - 1)).mul (hU'_diff η hη)).hasDerivAt.congr_of_eventuallyEq hV_loc
      have hv_at : HasDerivAt V (deriv V η) η := hW_at.deriv ▸ hW_at
      refine ⟨deriv V η, hv_at.hasDerivWithinAt, ?_⟩
      have hprod_at : HasDerivAt (fun τ ↦ U τ * V τ) (deriv U η * V η + U η * deriv V η) η :=
        (hU_diff η hη).hasDerivAt.mul hv_at
      have hflux_loc : (fun τ ↦ U τ ^ n * deriv U τ) =ᶠ[𝓝 η] (fun τ ↦ U τ * V τ) := by
        filter_upwards [hs.mem_nhds hη] with τ hτ
        rw [hV_eq τ hτ, ← mul_assoc, mul_comm (U τ) (U τ ^ (n - 1)), hpow_succ (U τ)]
      have hderiv_flux : deriv (fun τ ↦ U τ ^ n * deriv U τ) η =
          deriv U η * V η + U η * deriv V η := by rw [hflux_loc.deriv_eq, hprod_at.deriv]
      have hmul := congr_arg (U η ^ (n - 1) * ·) (hode η hη)
      rw [hderiv_flux] at hmul
      calc
        U η ^ n * deriv V η = (U η ^ (n - 1) * U η) * deriv V η := by rw [hpow_succ (U η)]
        _ = U η ^ (n - 1) * (deriv U η * V η + U η * deriv V η + U η * (1 - U η ^ n)) -
              (U η ^ (n - 1) * deriv U η) * V η -
              (U η ^ (n - 1) * U η) * (1 - U η ^ n) := by ring
        _ = U η ^ (n - 1) * (-c * deriv U η) - V η * V η - U η ^ n * (1 - U η ^ n) := by
            rw [← hmul, ← hV_eq η hη, hpow_succ (U η)]
        _ = -c * (U η ^ (n - 1) * deriv U η) - V η ^ 2 - U η ^ n * (1 - U η ^ n) := by ring
        _ = -c * V η - V η ^ 2 - U η ^ n * (1 - U η ^ n) := by rw [← hV_eq η hη]

/-- Global equivalence on $\mathbb{R}$ (for $n \ge 1$) between solving the singular first-order
system `IsSingularODESolOn n c U V Set.univ` and $U > 0$ solving `IsTravellingWaveODESol n c U`
with $V(\eta) = U(\eta)^{n-1} U'(\eta)$. -/
theorem isSingularODESolOn_univ_iff {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {U V : ℝ → ℝ} :
    IsSingularODESolOn n c U V univ ↔
      (∀ η : ℝ, 0 < U η) ∧ IsTravellingWaveODESol n c U ∧
        ∀ η : ℝ, V η = U η ^ (n - 1) * deriv U η := by
  rw [isSingularODESolOn_iff_of_isOpen hn isOpen_univ]
  simp only [mem_univ, forall_true_left, contDiffOn_univ, isTravellingWaveODESol_iff]; tauto

/-- Desingularised planar phase-space vector field
$(\dot{U}, \dot{V}) = (U V, -c V - V^2 - U^n(1 - U^n))$ in the variable $\xi$ defined by
$\frac{\mathrm{d}}{\mathrm{d}\xi} = U^n \frac{\mathrm{d}}{\mathrm{d}\eta}$. -/
def desingPhaseField (n : ℕ) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2, -c * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n))

/-- Definitional unfolding of `desingPhaseField`. -/
theorem desingPhaseField_def (n : ℕ) (c : ℝ) (p : ℝ × ℝ) :
    desingPhaseField n c p = (p.1 * p.2, -c * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n)) := rfl

@[simp, grind =]
theorem desingPhaseField_apply (n : ℕ) (c : ℝ) (p : ℝ × ℝ) :
    desingPhaseField n c p = (p.1 * p.2, -c * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n)) := rfl

private lemma zero_pow_mul_one_sub_zero_pow (n : ℕ) : (0 : ℝ) ^ n * (1 - (0 : ℝ) ^ n) = 0 := by
  rcases n with _ | n <;> simp

/-- The origin $(0, 0)$ is an equilibrium of `desingPhaseField n c`. -/
theorem desingPhaseField_zero_zero (n : ℕ) (c : ℝ) : desingPhaseField n c (0, 0) = 0 := by
  ext <;> simp [zero_pow_mul_one_sub_zero_pow]

/-- The point $(0, -c)$ is an equilibrium of `desingPhaseField n c`. -/
theorem desingPhaseField_zero_neg (n : ℕ) (c : ℝ) : desingPhaseField n c (0, -c) = 0 := by
  ext; · simp
  · simp only [desingPhaseField_apply, Prod.snd_zero, zero_pow_mul_one_sub_zero_pow]; ring

/-- The point $(1, 0)$ is an equilibrium of `desingPhaseField n c`. -/
theorem desingPhaseField_one_zero (n : ℕ) (c : ℝ) : desingPhaseField n c (1, 0) = 0 := by
  ext <;> simp

/-- Shifted planar vector field in $(U, W)$ coordinates ($W = V + c_{\min}$,
$c = c_{\min} + \varepsilon$). -/
noncomputable def pertPhaseField2D (n : ℕ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (p.2 - minWaveSpeed n),
    minWaveSpeed n * ε + (minWaveSpeed n - ε) * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n))

/-- Definitional unfolding of `pertPhaseField2D`. -/
theorem pertPhaseField2D_def (n : ℕ) (ε : ℝ) (p : ℝ × ℝ) :
    pertPhaseField2D n ε p = (p.1 * (p.2 - minWaveSpeed n),
      minWaveSpeed n * ε + (minWaveSpeed n - ε) * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n)) := rfl

@[simp, grind =] theorem pertPhaseField2D_apply (n : ℕ) (ε : ℝ) (p : ℝ × ℝ) :
    pertPhaseField2D n ε p = (p.1 * (p.2 - minWaveSpeed n),
      minWaveSpeed n * ε + (minWaveSpeed n - ε) * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n)) := rfl

/-- Extended autonomous vector field on $(U, W, \varepsilon)$-space with $\dot{\varepsilon} = 0$. -/
noncomputable def pertPhaseField (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((pertPhaseField2D n p.2.2 (p.1, p.2.1)).1, (pertPhaseField2D n p.2.2 (p.1, p.2.1)).2, 0)

/-- Definitional unfolding of `pertPhaseField`. -/
theorem pertPhaseField_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    pertPhaseField n p = ((pertPhaseField2D n p.2.2 (p.1, p.2.1)).1,
      (pertPhaseField2D n p.2.2 (p.1, p.2.1)).2, 0) := rfl

@[simp, grind =] theorem pertPhaseField_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    pertPhaseField n p = ((pertPhaseField2D n p.2.2 (p.1, p.2.1)).1,
      (pertPhaseField2D n p.2.2 (p.1, p.2.1)).2, 0) := rfl

/-- Exact shift equivalence between `pertPhaseField2D` at $(U, V + c_{\min})$ and
`desingPhaseField` at wave speed $c_{\min} + \varepsilon$. -/
theorem pertPhaseField2D_shift (n : ℕ) (ε U V : ℝ) :
    pertPhaseField2D n ε (U, V + minWaveSpeed n) =
      desingPhaseField n (pertWaveSpeed n ε) (U, V) := by
  ext; · simp
  · simp only [pertPhaseField2D_def, desingPhaseField_def, pertWaveSpeed_def]; ring

/-- Factored drift identity $c_{\min}\varepsilon + (c_{\min} - \varepsilon) W - W^2 =
(c_{\min} - W)(W + \varepsilon)$. -/
theorem pertPhaseField2D_drift_factor (n : ℕ) (ε W : ℝ) :
    minWaveSpeed n * ε + (minWaveSpeed n - ε) * W - W ^ 2 =
      (minWaveSpeed n - W) * (W + ε) := by ring

/-- Back-state equilibrium $Q^- = (1, c_{\min})$ of `pertPhaseField2D`. -/
noncomputable def equilQMinus (n : ℕ) : ℝ × ℝ := (1, minWaveSpeed n)

/-- Definitional unfolding of `equilQMinus`. -/
theorem equilQMinus_def (n : ℕ) : equilQMinus n = (1, minWaveSpeed n) := rfl

@[simp, grind =] theorem equilQMinus_apply (n : ℕ) : equilQMinus n = (1, minWaveSpeed n) := rfl

/-- Leading-edge equilibrium $Q^+ = (0, c_{\min})$ of `pertPhaseField2D`. -/
noncomputable def equilQPlus (n : ℕ) : ℝ × ℝ := (0, minWaveSpeed n)

/-- Definitional unfolding of `equilQPlus`. -/
theorem equilQPlus_def (n : ℕ) : equilQPlus n = (0, minWaveSpeed n) := rfl

@[simp, grind =] theorem equilQPlus_apply (n : ℕ) : equilQPlus n = (0, minWaveSpeed n) := rfl

/-- Auxiliary saddle equilibrium $Q^0 = (0, -\varepsilon)$ of `pertPhaseField2D`. -/
def equilQZero (ε : ℝ) : ℝ × ℝ := (0, -ε)

/-- Definitional unfolding of `equilQZero`. -/
theorem equilQZero_def (ε : ℝ) : equilQZero ε = (0, -ε) := rfl

@[simp, grind =] theorem equilQZero_apply (ε : ℝ) : equilQZero ε = (0, -ε) := rfl

/-- $Q^- = (1, c_{\min})$ is an equilibrium of `pertPhaseField2D n ε`. -/
theorem pertPhaseField2D_equilQMinus (n : ℕ) (ε : ℝ) :
    pertPhaseField2D n ε (equilQMinus n) = 0 := by
  ext; · simp
  · simp only [pertPhaseField2D_def, equilQMinus_def, Prod.snd_zero, one_pow, sub_self, mul_zero,
      sub_zero]; ring

/-- $Q^+ = (0, c_{\min})$ is an equilibrium of `pertPhaseField2D n ε`. -/
theorem pertPhaseField2D_equilQPlus (n : ℕ) (ε : ℝ) :
    pertPhaseField2D n ε (equilQPlus n) = 0 := by
  ext; · simp
  · simp only [pertPhaseField2D_def, equilQPlus_def, Prod.snd_zero,
      zero_pow_mul_one_sub_zero_pow, sub_zero]; ring

/-- $Q^0 = (0, -\varepsilon)$ is an equilibrium of `pertPhaseField2D n ε`. -/
theorem pertPhaseField2D_equilQZero (n : ℕ) (ε : ℝ) :
    pertPhaseField2D n ε (equilQZero ε) = 0 := by
  ext; · simp
  · simp only [pertPhaseField2D_def, equilQZero_def, Prod.snd_zero,
      zero_pow_mul_one_sub_zero_pow, sub_zero]; ring

/-- Global heteroclinic integral curve $\gamma(\xi) = (U(\xi), W(\xi))$ of `pertPhaseField2D n ε`
connecting $Q^-$ at $-\infty$ to $Q^+$ at $+\infty$. -/
def IsHeteroclinicSolUW (n : ℕ) (ε : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurve γ (fun _ ↦ pertPhaseField2D n ε) ∧
    Tendsto γ atBot (𝓝 (equilQMinus n)) ∧ Tendsto γ atTop (𝓝 (equilQPlus n))

/-- Definitional unfolding of `IsHeteroclinicSolUW`. -/
theorem isHeteroclinicSolUW_def (n : ℕ) (ε : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsHeteroclinicSolUW n ε γ ↔ IsIntegralCurve γ (fun _ ↦ pertPhaseField2D n ε) ∧
      Tendsto γ atBot (𝓝 (equilQMinus n)) ∧ Tendsto γ atTop (𝓝 (equilQPlus n)) := Iff.rfl

@[simp, grind =] theorem isHeteroclinicSolUW_iff {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsHeteroclinicSolUW n ε γ ↔ IsIntegralCurve γ (fun _ ↦ pertPhaseField2D n ε) ∧
      Tendsto γ atBot (𝓝 (equilQMinus n)) ∧ Tendsto γ atTop (𝓝 (equilQPlus n)) := Iff.rfl

/-- Integral-curve property of a heteroclinic orbit in $(U, W)$-space. -/
protected theorem IsHeteroclinicSolUW.isIntegralCurve {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicSolUW n ε γ) : IsIntegralCurve γ (fun _ ↦ pertPhaseField2D n ε) := hγ.1

/-- Backward asymptotic limit $\lim_{\xi \to -\infty} \gamma(\xi) = Q^-$ of a heteroclinic orbit. -/
protected theorem IsHeteroclinicSolUW.tendsto_atBot {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicSolUW n ε γ) : Tendsto γ atBot (𝓝 (equilQMinus n)) := hγ.2.1

/-- Forward asymptotic limit $\lim_{\xi \to +\infty} \gamma(\xi) = Q^+$ of a heteroclinic orbit. -/
protected theorem IsHeteroclinicSolUW.tendsto_atTop {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsHeteroclinicSolUW n ε γ) : Tendsto γ atTop (𝓝 (equilQPlus n)) := hγ.2.2

/-- Polynomial $C^\infty$ smoothness of `pertPhaseField2D n ε`. -/
theorem contDiff_pertPhaseField2D (n : ℕ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (pertPhaseField2D n ε) := by
  rw [show pertPhaseField2D n ε = fun p : ℝ × ℝ ↦ (p.1 * (p.2 - minWaveSpeed n),
      minWaveSpeed n * ε + (minWaveSpeed n - ε) * p.2 - p.2 ^ 2 - p.1 ^ n * (1 - p.1 ^ n)) from rfl]
  fun_prop

/-- Autonomous ODE bootstrapping: every global integral curve $\gamma : \mathbb{R} \to E$ of a
$C^\infty$ autonomous vector field $F : E \to E$ on a real normed space is itself $C^\infty$. -/
theorem contDiff_of_autonomous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {F : E → E}
    (hγ : IsIntegralCurve γ (fun _ ↦ F)) (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) γ := by
  rw [contDiff_infty]; intro k
  induction k with
  | zero => exact contDiff_zero.mpr hγ.continuous
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hγ t).differentiableAt, by simp, ?_⟩
    rw [show deriv γ = F ∘ γ from funext fun t ↦ (hγ t).deriv]
    exact (contDiff_infty.mp hF k).comp ih

/-- Every global integral curve of `pertPhaseField2D n ε` is $C^\infty$ smooth. -/
theorem contDiff_of_isIntegralCurve_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ pertPhaseField2D n ε)) : ContDiff ℝ (⊤ : ℕ∞) γ :=
  contDiff_of_autonomous hγ (contDiff_pertPhaseField2D n ε)

private lemma hasDerivAt_fst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {v : F × G} {x : ℝ}
    (hf : HasDerivAt f v x) : HasDerivAt (fun t ↦ (f t).1) v.1 x := by
  simpa using hf.hasFDerivAt.fst.hasDerivAt

private lemma hasDerivAt_snd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {v : F × G} {x : ℝ}
    (hf : HasDerivAt f v x) : HasDerivAt (fun t ↦ (f t).2) v.2 x := by
  simpa using hf.hasFDerivAt.snd.hasDerivAt

/-- Reparametrization bridge from the desingularised $(U, W)$ system back to the travelling-wave
ODE along $\frac{\mathrm{d}\xi}{\mathrm{d}\eta} = U(\xi(\eta))^{-n}$ ($n \ge 1$). -/
theorem reparam_pertPhaseField2D {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsIntegralCurve γ (fun _ ↦ pertPhaseField2D n ε))
    (hU_pos : ∀ ξ : ℝ, 0 < (γ ξ).1) {ξ_of_η : ℝ → ℝ}
    (hξ : ∀ η : ℝ, HasDerivAt ξ_of_η (((γ (ξ_of_η η)).1 ^ n)⁻¹) η) :
    ContDiff ℝ (⊤ : ℕ∞) (fun η ↦ (γ (ξ_of_η η)).1) ∧
      (∀ η : ℝ, deriv (fun τ ↦ (γ (ξ_of_η τ)).1) η =
        (γ (ξ_of_η η)).1 ^ ((1 : ℤ) - n) * ((γ (ξ_of_η η)).2 - minWaveSpeed n)) ∧
      IsTravellingWaveODESol n (pertWaveSpeed n ε) (fun η ↦ (γ (ξ_of_η η)).1) := by
  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ := contDiff_of_isIntegralCurve_pertPhaseField2D hγ
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ ((γ ξ).1 ^ n)⁻¹) :=
    ((contDiff_fst.comp hγ_smooth).pow n).inv (fun ξ ↦ pow_ne_zero n (hU_pos ξ).ne')
  have hξ_ic : IsIntegralCurve ξ_of_η (fun _ ξ ↦ ((γ ξ).1 ^ n)⁻¹) := hξ
  have hξ_smooth : ContDiff ℝ (⊤ : ℕ∞) ξ_of_η := contDiff_of_autonomous hξ_ic hg_smooth
  let U_tw : ℝ → ℝ := fun η ↦ (γ (ξ_of_η η)).1
  let V_tw : ℝ → ℝ := fun η ↦ (γ (ξ_of_η η)).2 - minWaveSpeed n
  have hU_tw_smooth : ContDiff ℝ (⊤ : ℕ∞) U_tw := contDiff_fst.comp (hγ_smooth.comp hξ_smooth)
  have hU_tw_deriv : ∀ η : ℝ, HasDerivAt U_tw (U_tw η ^ ((1 : ℤ) - n) * V_tw η) η := fun η ↦ by
    refine ((hasDerivAt_fst (hγ (ξ_of_η η))).scomp η (hξ η)).congr_deriv (Eq.symm ?_)
    have hu : U_tw η ≠ 0 := (hU_pos (ξ_of_η η)).ne'
    calc
      U_tw η ^ ((1 : ℤ) - n) * V_tw η
          = (U_tw η ^ (1 : ℤ) * U_tw η ^ (-(n : ℤ))) * V_tw η := by
              rw [← zpow_add₀ hu, sub_eq_add_neg]
      _ = ((U_tw η ^ n)⁻¹) • (U_tw η * V_tw η) := by
          rw [zpow_neg, zpow_one, zpow_natCast, smul_eq_mul]; ring
  have hsing : IsSingularODESolOn n (pertWaveSpeed n ε) U_tw V_tw univ := by
    refine ⟨fun η _ ↦ hU_pos (ξ_of_η η), fun η _ ↦ (hU_tw_deriv η).hasDerivWithinAt, fun η _ ↦ ?_⟩
    have hshift : pertPhaseField2D n ε (γ (ξ_of_η η)) =
        desingPhaseField n (pertWaveSpeed n ε) (U_tw η, V_tw η) := by
      have hpair : γ (ξ_of_η η) = (U_tw η, V_tw η + minWaveSpeed n) := by ext <;> simp [U_tw, V_tw]
      rw [hpair, pertPhaseField2D_shift]
    have hW_ξ : HasDerivAt (fun ξ ↦ (γ ξ).2)
        (-pertWaveSpeed n ε * V_tw η - V_tw η ^ 2 - U_tw η ^ n * (1 - U_tw η ^ n)) (ξ_of_η η) := by
      have hsnd : HasDerivAt (fun ξ ↦ (γ ξ).2) (pertPhaseField2D n ε (γ (ξ_of_η η))).2
          (ξ_of_η η) := hasDerivAt_snd (hγ (ξ_of_η η))
      rwa [hshift, desingPhaseField_def] at hsnd
    have hV_η : HasDerivAt V_tw ((U_tw η ^ n)⁻¹ *
        (-pertWaveSpeed n ε * V_tw η - V_tw η ^ 2 - U_tw η ^ n * (1 - U_tw η ^ n))) η := by
      simpa [V_tw, Function.comp_def, smul_eq_mul] using
        (hW_ξ.scomp η (hξ η)).sub_const (minWaveSpeed n)
    refine ⟨_, hV_η.hasDerivWithinAt, ?_⟩
    have hunz : U_tw η ^ n ≠ 0 := pow_ne_zero n (hU_pos (ξ_of_η η)).ne'
    calc
      U_tw η ^ n * ((U_tw η ^ n)⁻¹ *
          (-pertWaveSpeed n ε * V_tw η - V_tw η ^ 2 - U_tw η ^ n * (1 - U_tw η ^ n)))
          = (U_tw η ^ n * (U_tw η ^ n)⁻¹) *
              (-pertWaveSpeed n ε * V_tw η - V_tw η ^ 2 - U_tw η ^ n * (1 - U_tw η ^ n)) := by ring
      _ = -pertWaveSpeed n ε * V_tw η - V_tw η ^ 2 - U_tw η ^ n * (1 - U_tw η ^ n) := by
          rw [mul_inv_cancel₀ hunz, one_mul]
  exact ⟨hU_tw_smooth, fun η ↦ (hU_tw_deriv η).deriv,
    ((isSingularODESolOn_univ_iff hn).mp hsing).2.1⟩

/-- Reparametrizing a heteroclinic orbit $\gamma$ of `pertPhaseField2D n ε` with $0 < U < 1$ and
$W < c_{\min}$ along $\xi'(\eta) = U(\xi(\eta))^{-n}$ produces a smooth monotone front. -/
protected theorem IsHeteroclinicSolUW.isSmoothMonotoneFront_reparam {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : IsHeteroclinicSolUW n ε γ)
    (hU_bounds : ∀ ξ : ℝ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1)
    (hW_lt : ∀ ξ : ℝ, (γ ξ).2 < minWaveSpeed n) {ξ_of_η : ℝ → ℝ}
    (hξ : ∀ η : ℝ, HasDerivAt ξ_of_η (((γ (ξ_of_η η)).1 ^ n)⁻¹) η)
    (hξ_bot : Tendsto ξ_of_η atBot atBot) (hξ_top : Tendsto ξ_of_η atTop atTop) :
    IsSmoothMonotoneFront n (pertWaveSpeed n ε) (fun η ↦ (γ (ξ_of_η η)).1) := by
  obtain ⟨hsmooth, hderiv, htw⟩ :=
    reparam_pertPhaseField2D hn hγ.isIntegralCurve (fun ξ ↦ (hU_bounds ξ).1) hξ
  have hanti : StrictAnti (fun η ↦ (γ (ξ_of_η η)).1) := strictAnti_of_deriv_neg fun η ↦ by
    rw [hderiv η]
    exact mul_neg_of_pos_of_neg (zpow_pos ((hU_bounds (ξ_of_η η)).1) _)
      (sub_neg.mpr (hW_lt (ξ_of_η η)))
  exact ⟨hsmooth, hanti, fun η ↦ hU_bounds (ξ_of_η η),
    (continuous_fst.tendsto (equilQMinus n)).comp (hγ.tendsto_atBot.comp hξ_bot),
    (continuous_fst.tendsto (equilQPlus n)).comp (hγ.tendsto_atTop.comp hξ_top), htw⟩

end Papers.arxiv_2608_23489
