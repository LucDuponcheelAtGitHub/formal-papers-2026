module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, Thomas Hillen,
   "Travelling waves in a mathematical model for oncolytic virotherapy", arXiv:2601.02568 (v2),
   https://arxiv.org/abs/2601.02568, DOI: https://doi.org/10.1016/j.jde.2026.114593. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Oncolytic Virotherapy Reaction–Diffusion Model, Linearization, and Dispersion Relations

Core definitions and elementary algebraic/monotone properties for the three-component oncolytic
virotherapy reaction–diffusion model of Mohammadnejad and Hillen (`arXiv:2601.02568v2`).

## Main declarations

* **PDE & ODE models**: `IsDimOvtPDE`, `IsOneDimOvtPDE`, `IsShiftedOvtPDE`,
  `isOneDimOvtPDE_of_isDimOvtPDE`, `isShiftedOvtPDE_iff_isOneDimOvtPDE`,
  `baseOvtField`, `eqE0`, `eqE1`, `eqE2`, `IsTravellingWaveOde`,
  `isOneDimOvtPDE_travellingWave_of_ode`.
* **Reaction nonlinearities**: `ovtSmallF1`, `ovtSmallF2`, `ovtSmallF3`, `ovtSmallF`,
  `ovtF1`, `ovtF2`, `ovtF3`, `ovtF`, `alphaMin`, monotonicity and pointwise comparison lemmas.
* **Linearization & dispersion**: `linMat`, `lambda1`, `lambda2`, `lambda3`, `nu1`, `nu2`, `nu3`,
  `speedCurve`, `H1`, `H2`, `H3`, `H4`, `minSpeed`, `minSpeedRho`, `critRhoStar`, `critRhoCheck`,
  `critRhoTilde`, `admissibleRhoBar`, `admissibleSpeedBar`.

## Source correspondence

* Section 2 (`sec:model`, `main.tex:146-263`): dimensional PDE `\eqref{eqn:main_PDE}`,
  non-dimensionalization, non-dimensional PDE `\eqref{eqn:immune}`, homogeneous ODE
  `\eqref{eqn:base model}`, equilibria `E_0, E_1, E_2`, and standing condition
  `\eqref{theta>agamma}`.
* Section 3.1 (`main.tex:292-362`): change of variables `B = 1 - C`, travelling-wave ODE
  `\eqref{ODE_B}`, `f(U)` in `\eqref{f_equation}`, `F(U) = \alpha U + f(U)`.
* Section 3.2–3.3 (`main.tex:378-752`): matrix `A(\rho)`, eigenvalues `\lambda_{1,2,3}`,
  eigenvectors `\nu_{1,2,3}`, speed curve `S(\rho)`, auxiliary curves `H_1..H_4`, and
  critical decay rates `\rho_m, \rho_*, \check\rho, \tilde\rho, \bar\rho, \bar c`.

-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2601_02568

/-! ### 1. Dimensional, Non-Dimensional, and Shifted PDEs -/

/-- The one-dimensional dimensional oncolytic virotherapy PDE `\eqref{eqn:main_PDE}` for
uninfected cancer cells `C`, infected cancer cells `I`, and free virus `V` on `ℝ × ℝ`. -/
def IsDimOvtPDE (D DV r L β η b ω : ℝ) (C I V : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun s ↦ C x s) t ∧
    DifferentiableAt ℝ (fun y ↦ C y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ I x s) t ∧
    DifferentiableAt ℝ (fun y ↦ I y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ I z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ V x s) t ∧
    DifferentiableAt ℝ (fun y ↦ V y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ V z t) y) x ∧
    deriv (fun s ↦ C x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ C z t) y) x +
        r * C x t * (1 - (C x t + I x t) / L) - β * C x t * V x t ∧
    deriv (fun s ↦ I x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ I z t) y) x + β * C x t * V x t - η * I x t ∧
    deriv (fun s ↦ V x s) t =
      DV * deriv (fun y ↦ deriv (fun z ↦ V z t) y) x + η * b * I x t - ω * V x t

theorem isDimOvtPDE_def (D DV r L β η b ω : ℝ) (C I V : ℝ → ℝ → ℝ) :
    IsDimOvtPDE D DV r L β η b ω C I V =
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun s ↦ C x s) t ∧
        DifferentiableAt ℝ (fun y ↦ C y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ I x s) t ∧
        DifferentiableAt ℝ (fun y ↦ I y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ I z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ V x s) t ∧
        DifferentiableAt ℝ (fun y ↦ V y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ V z t) y) x ∧
        deriv (fun s ↦ C x s) t =
          D * deriv (fun y ↦ deriv (fun z ↦ C z t) y) x +
            r * C x t * (1 - (C x t + I x t) / L) - β * C x t * V x t ∧
        deriv (fun s ↦ I x s) t =
          D * deriv (fun y ↦ deriv (fun z ↦ I z t) y) x + β * C x t * V x t - η * I x t ∧
        deriv (fun s ↦ V x s) t =
          DV * deriv (fun y ↦ deriv (fun z ↦ V z t) y) x + η * b * I x t - ω * V x t :=
  (rfl)

/-- The non-dimensional 1D oncolytic virotherapy PDE `\eqref{eqn:immune}` / `\eqref{eqn:mainPDE}`
on `ℝ × ℝ`. -/
def IsOneDimOvtPDE (D a γ θ : ℝ) (C I V : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun s ↦ C x s) t ∧
    DifferentiableAt ℝ (fun y ↦ C y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ I x s) t ∧
    DifferentiableAt ℝ (fun y ↦ I y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ I z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ V x s) t ∧
    DifferentiableAt ℝ (fun y ↦ V y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ V z t) y) x ∧
    deriv (fun s ↦ C x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ C z t) y) x +
        C x t * (1 - C x t - I x t) - C x t * V x t ∧
    deriv (fun s ↦ I x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ I z t) y) x + C x t * V x t - a * I x t ∧
    deriv (fun s ↦ V x s) t =
      deriv (fun y ↦ deriv (fun z ↦ V z t) y) x + θ * I x t - γ * V x t

theorem isOneDimOvtPDE_def (D a γ θ : ℝ) (C I V : ℝ → ℝ → ℝ) :
    IsOneDimOvtPDE D a γ θ C I V =
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun s ↦ C x s) t ∧
        DifferentiableAt ℝ (fun y ↦ C y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ C z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ I x s) t ∧
        DifferentiableAt ℝ (fun y ↦ I y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ I z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ V x s) t ∧
        DifferentiableAt ℝ (fun y ↦ V y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ V z t) y) x ∧
        deriv (fun s ↦ C x s) t =
          D * deriv (fun y ↦ deriv (fun z ↦ C z t) y) x +
            C x t * (1 - C x t - I x t) - C x t * V x t ∧
        deriv (fun s ↦ I x s) t =
          D * deriv (fun y ↦ deriv (fun z ↦ I z t) y) x + C x t * V x t - a * I x t ∧
        deriv (fun s ↦ V x s) t =
          deriv (fun y ↦ deriv (fun z ↦ V z t) y) x + θ * I x t - γ * V x t :=
  (rfl)

/-- Non-dimensionalization scaling from `\eqref{eqn:main_PDE}` to `\eqref{eqn:immune}`
(`main.tex:185, 199`): if `(C, I, V)` solves `IsDimOvtPDE`, then
`Ĉ(x̂, t̂) = C(√(DV/r) x̂, t̂/r) / L`, `Î(x̂, t̂) = I(√(DV/r) x̂, t̂/r) / L`,
`V̂(x̂, t̂) = (β/r) V(√(DV/r) x̂, t̂/r)` solves
`IsOneDimOvtPDE (D / DV) (η / r) (ω / r) (η * b * β * L / r ^ 2)`. -/
theorem isOneDimOvtPDE_of_isDimOvtPDE {D DV r L β η b ω : ℝ}
    (hDV : 0 < DV) (hr : 0 < r) (hL : L ≠ 0) (hβ : β ≠ 0) {C I V : ℝ → ℝ → ℝ}
    (hpde : IsDimOvtPDE D DV r L β η b ω C I V) :
    IsOneDimOvtPDE (D / DV) (η / r) (ω / r) (η * b * β * L / r ^ 2)
      (fun x t ↦ C (Real.sqrt (DV / r) * x) (t / r) / L)
      (fun x t ↦ I (Real.sqrt (DV / r) * x) (t / r) / L)
      (fun x t ↦ β / r * V (Real.sqrt (DV / r) * x) (t / r)) := by
  set κ : ℝ := Real.sqrt (DV / r)
  have hκ_sq : κ ^ 2 = DV / r := Real.sq_sqrt (div_pos hDV hr).le
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (div_pos hDV hr)
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hDV_ne : DV ≠ 0 := hDV.ne'
  have diff_t_scale : ∀ (u : ℝ → ℝ → ℝ) (k x t : ℝ),
      DifferentiableAt ℝ (fun s ↦ u (κ * x) s) (t / r) →
      DifferentiableAt ℝ (fun s ↦ k * u (κ * x) (s / r)) t ∧
        deriv (fun s ↦ k * u (κ * x) (s / r)) t =
          (k / r) * deriv (fun s ↦ u (κ * x) s) (t / r) := by
    intro u k x t hu
    have hlin : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t := by
      simpa using (hasDerivAt_id t).div_const r
    have hcomp : HasDerivAt (fun s ↦ k * u (κ * x) (s / r))
        (k * (deriv (fun s ↦ u (κ * x) s) (t / r) * (1 / r))) t :=
      (hu.hasDerivAt.comp t hlin).const_mul k
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [hcomp.deriv]
    ring
  have diff_xx_scale : ∀ (u : ℝ → ℝ → ℝ) (k x t : ℝ),
      (∀ y, DifferentiableAt ℝ (fun z ↦ u z (t / r)) y) →
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z (t / r)) y) (κ * x) →
      DifferentiableAt ℝ (fun y ↦ k * u (κ * y) (t / r)) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ k * u (κ * z) (t / r)) y) x ∧
        deriv (fun y ↦ deriv (fun z ↦ k * u (κ * z) (t / r)) y) x =
          (k * (DV / r)) * deriv (fun y ↦ deriv (fun z ↦ u z (t / r)) y) (κ * x) := by
    intro u k x t hu1 hu2
    have hfun : ∀ y, deriv (fun z ↦ k * u (κ * z) (t / r)) y =
        k * κ * deriv (fun z ↦ u z (t / r)) (κ * y) := by
      intro y
      have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ y := by
        simpa using (hasDerivAt_id y).const_mul κ
      have hc : HasDerivAt (fun z ↦ k * u (κ * z) (t / r))
          (k * (deriv (fun z ↦ u z (t / r)) (κ * y) * κ)) y :=
        ((hu1 (κ * y)).hasDerivAt.comp y hlin).const_mul k
      rw [hc.deriv]
      ring
    have h1 : DifferentiableAt ℝ (fun y ↦ k * u (κ * y) (t / r)) x := by
      have hlin : HasDerivAt (fun z : ℝ ↦ κ * z) κ x := by
        simpa using (hasDerivAt_id x).const_mul κ
      exact ((hu1 (κ * x)).hasDerivAt.comp x hlin).const_mul k |>.differentiableAt
    have hlin : HasDerivAt (fun y : ℝ ↦ κ * y) κ x := by
      simpa using (hasDerivAt_id x).const_mul κ
    have h2 : HasDerivAt (fun y ↦ k * κ * deriv (fun z ↦ u z (t / r)) (κ * y))
        ((k * κ) * (deriv (fun y ↦ deriv (fun z ↦ u z (t / r)) y) (κ * x) * κ)) x :=
      (hu2.hasDerivAt.comp x hlin).const_mul (k * κ)
    have h2d : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ k * u (κ * z) (t / r)) y) x := by
      simpa only [hfun] using h2.differentiableAt
    have h2val : deriv (fun y ↦ deriv (fun z ↦ k * u (κ * z) (t / r)) y) x =
        (k * κ) * (deriv (fun y ↦ deriv (fun z ↦ u z (t / r)) y) (κ * x) * κ) := by
      have heq : (fun y ↦ deriv (fun z ↦ k * u (κ * z) (t / r)) y) =
          fun y ↦ k * κ * deriv (fun z ↦ u z (t / r)) (κ * y) := funext hfun
      rw [heq, h2.deriv]
    refine ⟨h1, h2d, ?_⟩
    rw [h2val]
    have : k * κ * (deriv (fun y ↦ deriv (fun z ↦ u z (t / r)) y) (κ * x) * κ) =
        k * κ ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z (t / r)) y) (κ * x) := by ring
    rw [this, hκ_sq]
  intro x t
  have hC1 : ∀ y, DifferentiableAt ℝ (fun z ↦ C z (t / r)) y := fun y ↦ (hpde y (t / r)).2.1
  have hI1 : ∀ y, DifferentiableAt ℝ (fun z ↦ I z (t / r)) y := fun y ↦ (hpde y (t / r)).2.2.2.2.1
  have hV1 : ∀ y, DifferentiableAt ℝ (fun z ↦ V z (t / r)) y :=
    fun y ↦ (hpde y (t / r)).2.2.2.2.2.2.2.1
  obtain ⟨hCt, hCx, hCxx, hIt, hIx, hIxx, hVt, hVx, hVxx, eqC, eqI, eqV⟩ := hpde (κ * x) (t / r)
  obtain ⟨dCt, dCt_eq⟩ := diff_t_scale C L⁻¹ x t hCt
  obtain ⟨dIt, dIt_eq⟩ := diff_t_scale I L⁻¹ x t hIt
  obtain ⟨dVt, dVt_eq⟩ := diff_t_scale V (β / r) x t hVt
  obtain ⟨dCx, dCxx, dCxx_eq⟩ := diff_xx_scale C L⁻¹ x t hC1 hCxx
  obtain ⟨dIx, dIxx, dIxx_eq⟩ := diff_xx_scale I L⁻¹ x t hI1 hIxx
  obtain ⟨dVx, dVxx, dVxx_eq⟩ := diff_xx_scale V (β / r) x t hV1 hVxx
  have div_s : ∀ u : ℝ → ℝ → ℝ,
      (fun s ↦ u (κ * x) (s / r) / L) = (fun s ↦ L⁻¹ * u (κ * x) (s / r)) := by
    intro u; ext s; ring
  have div_z : ∀ u : ℝ → ℝ → ℝ,
      (fun z ↦ u (κ * z) (t / r) / L) = (fun z ↦ L⁻¹ * u (κ * z) (t / r)) := by
    intro u; ext z; ring
  refine ⟨by rw [div_s]; exact dCt, by rw [div_z]; exact dCx, by rw [div_z]; exact dCxx,
    by rw [div_s]; exact dIt, by rw [div_z]; exact dIx, by rw [div_z]; exact dIxx,
    dVt, dVx, dVxx, ?_, ?_, ?_⟩
  · rw [div_s, div_z, dCt_eq, dCxx_eq, eqC]
    field_simp [hL, hr_ne, hDV_ne]
    ring
  · rw [div_s, div_z, dIt_eq, dIxx_eq, eqI]
    field_simp [hL, hr_ne, hDV_ne]
  · rw [dVt_eq, dVxx_eq, eqV]
    field_simp [hr_ne, hβ]

/-- The shifted PDE `\eqref{eqn:mainPDE_B}` in `(B, I, V)` variables where `B = 1 - C`. -/
def IsShiftedOvtPDE (D a γ θ : ℝ) (B I V : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun s ↦ B x s) t ∧
    DifferentiableAt ℝ (fun y ↦ B y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ B z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ I x s) t ∧
    DifferentiableAt ℝ (fun y ↦ I y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ I z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ V x s) t ∧
    DifferentiableAt ℝ (fun y ↦ V y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ V z t) y) x ∧
    deriv (fun s ↦ B x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ B z t) y) x +
        (B x t - 1) * (B x t - I x t) + (1 - B x t) * V x t ∧
    deriv (fun s ↦ I x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ I z t) y) x + (1 - B x t) * V x t - a * I x t ∧
    deriv (fun s ↦ V x s) t =
      deriv (fun y ↦ deriv (fun z ↦ V z t) y) x + θ * I x t - γ * V x t

theorem isShiftedOvtPDE_def (D a γ θ : ℝ) (B I V : ℝ → ℝ → ℝ) :
    IsShiftedOvtPDE D a γ θ B I V =
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun s ↦ B x s) t ∧
        DifferentiableAt ℝ (fun y ↦ B y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ B z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ I x s) t ∧
        DifferentiableAt ℝ (fun y ↦ I y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ I z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ V x s) t ∧
        DifferentiableAt ℝ (fun y ↦ V y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ V z t) y) x ∧
        deriv (fun s ↦ B x s) t =
          D * deriv (fun y ↦ deriv (fun z ↦ B z t) y) x +
            (B x t - 1) * (B x t - I x t) + (1 - B x t) * V x t ∧
        deriv (fun s ↦ I x s) t =
          D * deriv (fun y ↦ deriv (fun z ↦ I z t) y) x + (1 - B x t) * V x t - a * I x t ∧
        deriv (fun s ↦ V x s) t =
          deriv (fun y ↦ deriv (fun z ↦ V z t) y) x + θ * I x t - γ * V x t :=
  (rfl)

/-- Equivalence between `IsShiftedOvtPDE` in `(B, I, V)` and `IsOneDimOvtPDE` in `(1 - B, I, V)`. -/
theorem isShiftedOvtPDE_iff_isOneDimOvtPDE (D a γ θ : ℝ) (B I V : ℝ → ℝ → ℝ) :
    IsShiftedOvtPDE D a γ θ B I V ↔ IsOneDimOvtPDE D a γ θ (fun x t ↦ 1 - B x t) I V := by
  have sub_t : ∀ x t,
      (DifferentiableAt ℝ (fun s ↦ B x s) t ↔
        DifferentiableAt ℝ (fun s ↦ 1 - B x s) t) ∧
      deriv (fun s ↦ 1 - B x s) t = -deriv (fun s ↦ B x s) t := by
    intro x t
    constructor
    · constructor
      · intro h; exact (differentiableAt_const (1 : ℝ)).sub h
      · intro h
        have : (fun s ↦ B x s) = fun s ↦ 1 - (1 - B x s) := by ext s; ring
        rw [this]
        exact (differentiableAt_const (1 : ℝ)).sub h
    · by_cases h : DifferentiableAt ℝ (fun s ↦ B x s) t
      · rw [deriv_const_sub]
      · have h' : ¬ DifferentiableAt ℝ (fun s ↦ 1 - B x s) t := fun hc ↦ h <| by
          have : (fun s ↦ B x s) = fun s ↦ 1 - (1 - B x s) := by ext s; ring
          rw [this]; exact (differentiableAt_const (1 : ℝ)).sub hc
        rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', neg_zero]
  have sub_x : ∀ t x,
      (DifferentiableAt ℝ (fun y ↦ B y t) x ↔
        DifferentiableAt ℝ (fun y ↦ 1 - B y t) x) ∧
      (fun y ↦ deriv (fun z ↦ 1 - B z t) y) = (fun y ↦ -deriv (fun z ↦ B z t) y) := by
    intro t x
    constructor
    · constructor
      · intro h; exact (differentiableAt_const (1 : ℝ)).sub h
      · intro h
        have : (fun y ↦ B y t) = fun y ↦ 1 - (1 - B y t) := by ext y; ring
        rw [this]
        exact (differentiableAt_const (1 : ℝ)).sub h
    · ext y
      by_cases h : DifferentiableAt ℝ (fun z ↦ B z t) y
      · rw [deriv_const_sub]
      · have h' : ¬ DifferentiableAt ℝ (fun z ↦ 1 - B z t) y := fun hc ↦ h <| by
          have : (fun z ↦ B z t) = fun z ↦ 1 - (1 - B z t) := by ext z; ring
          rw [this]; exact (differentiableAt_const (1 : ℝ)).sub hc
        rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', neg_zero]
  constructor
  · intro h x t
    obtain ⟨hBt, hBx, hBxx, hIt, hIx, hIxx, hVt, hVx, hVxx, eqB, eqI, eqV⟩ := h x t
    have hdt := (sub_t x t).2
    have hdx := (sub_x t x).2
    have hCt := (sub_t x t).1.mp hBt
    have hCx := (sub_x t x).1.mp hBx
    have hCxx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ 1 - B z t) y) x := by
      rw [hdx]; exact hBxx.neg
    refine ⟨hCt, hCx, hCxx, hIt, hIx, hIxx, hVt, hVx, hVxx, ?_, ?_, eqV⟩
    · rw [hdt, hdx, deriv.fun_neg, eqB]; ring
    · rw [eqI]
  · intro h x t
    obtain ⟨hCt, hCx, hCxx, hIt, hIx, hIxx, hVt, hVx, hVxx, eqC, eqI, eqV⟩ := h x t
    have hdt := (sub_t x t).2
    have hdx := (sub_x t x).2
    have hBt := (sub_t x t).1.mpr hCt
    have hBx := (sub_x t x).1.mpr hCx
    have hBxx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ B z t) y) x := by
      have : (fun y ↦ deriv (fun z ↦ B z t) y) = fun y ↦ -deriv (fun z ↦ 1 - B z t) y := by
        ext y; rw [congr_fun hdx y, neg_neg]
      rw [this]; exact hCxx.neg
    refine ⟨hBt, hBx, hBxx, hIt, hIx, hIxx, hVt, hVx, hVxx, ?_, ?_, eqV⟩
    · have : deriv (fun s ↦ B x s) t = -deriv (fun s ↦ 1 - B x s) t := by rw [hdt, neg_neg]
      rw [this, eqC, hdx, deriv.fun_neg]; ring
    · rw [eqI]

/-! ### 2. Spatially Homogeneous ODE and Equilibria -/

/-- Vector field of the spatially homogeneous ODE `\eqref{eqn:base model}`. -/
def baseOvtField (a γ θ : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.1 * (1 - u.1 - u.2.1) - u.1 * u.2.2, u.1 * u.2.2 - a * u.2.1, θ * u.2.1 - γ * u.2.2)

theorem baseOvtField_def (a γ θ : ℝ) :
    baseOvtField a γ θ = fun u ↦
      (u.1 * (1 - u.1 - u.2.1) - u.1 * u.2.2, u.1 * u.2.2 - a * u.2.1, θ * u.2.1 - γ * u.2.2) :=
  (rfl)

@[simp]
theorem baseOvtField_apply (a γ θ C I V : ℝ) :
    baseOvtField a γ θ (C, I, V) =
      (C * (1 - C - I) - C * V, C * V - a * I, θ * I - γ * V) :=
  (rfl)

/-- Trivial extinction equilibrium `E₀ = (0, 0, 0)` of `\eqref{eqn:base model}`. -/
def eqE0 : ℝ × ℝ × ℝ := (0, 0, 0)

theorem eqE0_def : eqE0 = (0, 0, 0) := (rfl)

/-- Cancer-only equilibrium `E₁ = (1, 0, 0)` of `\eqref{eqn:base model}`. -/
def eqE1 : ℝ × ℝ × ℝ := (1, 0, 0)

theorem eqE1_def : eqE1 = (1, 0, 0) := (rfl)

/-- Coexistence equilibrium `E₂ = (C*, I*, V*)` of `\eqref{eqn:base model}` (`main.tex:253`). -/
def eqE2 (a γ θ : ℝ) : ℝ × ℝ × ℝ :=
  (a * γ / θ, γ * (θ - a * γ) / (θ * (γ + θ)), (θ - a * γ) / (γ + θ))

theorem eqE2_def (a γ θ : ℝ) :
    eqE2 a γ θ = (a * γ / θ, γ * (θ - a * γ) / (θ * (γ + θ)), (θ - a * γ) / (γ + θ)) :=
  (rfl)

theorem baseOvtField_eqE0 (a γ θ : ℝ) : baseOvtField a γ θ eqE0 = (0, 0, 0) := by
  simp [eqE0]

theorem baseOvtField_eqE1 (a γ θ : ℝ) : baseOvtField a γ θ eqE1 = (0, 0, 0) := by
  simp [eqE1]

theorem baseOvtField_eqE2 {a γ θ : ℝ} (hθ : θ ≠ 0) (hγθ : γ + θ ≠ 0) :
    baseOvtField a γ θ (eqE2 a γ θ) = (0, 0, 0) := by
  rw [eqE2_def, baseOvtField_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · field_simp [hθ, hγθ]
    ring

theorem eqE2_sum_eq_one {a γ θ : ℝ} (hθ : θ ≠ 0) (hγθ : γ + θ ≠ 0) :
    (eqE2 a γ θ).1 + (eqE2 a γ θ).2.1 + (eqE2 a γ θ).2.2 = 1 := by
  rw [eqE2_def]
  field_simp [hθ, hγθ]
  ring

theorem eqE2_pos {a γ θ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hθ : a * γ < θ) :
    0 < (eqE2 a γ θ).1 ∧ 0 < (eqE2 a γ θ).2.1 ∧ 0 < (eqE2 a γ θ).2.2 := by
  have hθ_pos : 0 < θ := lt_trans (mul_pos ha hγ) hθ
  have hsub : 0 < θ - a * γ := sub_pos.mpr hθ
  have hsum : 0 < γ + θ := add_pos hγ hθ_pos
  rw [eqE2_def]
  exact ⟨div_pos (mul_pos ha hγ) hθ_pos,
    div_pos (mul_pos hγ hsub) (mul_pos hθ_pos hsum),
    div_pos hsub hsum⟩

/-! ### 3. Reaction Nonlinearities and Travelling-Wave ODE -/

/-- First component `f₁(B, I, V) = -B + B² - BI - BV + I + V` in `\eqref{f_equation}`. -/
def ovtSmallF1 (B I V : ℝ) : ℝ := -B + B ^ 2 - B * I - B * V + I + V

theorem ovtSmallF1_def (B I V : ℝ) :
    ovtSmallF1 B I V = -B + B ^ 2 - B * I - B * V + I + V := (rfl)

/-- Second component `f₂(B, I, V) = -a I + (1 - B) V` in `\eqref{f_equation}`. -/
def ovtSmallF2 (a B I V : ℝ) : ℝ := -a * I + (1 - B) * V

theorem ovtSmallF2_def (a B I V : ℝ) : ovtSmallF2 a B I V = -a * I + (1 - B) * V := (rfl)

/-- Third component `f₃(B, I, V) = θ I - γ V` in `\eqref{f_equation}`. -/
def ovtSmallF3 (γ θ I V : ℝ) : ℝ := θ * I - γ * V

theorem ovtSmallF3_def (γ θ I V : ℝ) : ovtSmallF3 γ θ I V = θ * I - γ * V := (rfl)

/-- Shifted reaction vector field `f(B, I, V)` in `\eqref{f_equation}`. -/
def ovtSmallF (a γ θ : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ovtSmallF1 u.1 u.2.1 u.2.2, ovtSmallF2 a u.1 u.2.1 u.2.2, ovtSmallF3 γ θ u.2.1 u.2.2)

theorem ovtSmallF_def (a γ θ : ℝ) :
    ovtSmallF a γ θ = fun u ↦
      (ovtSmallF1 u.1 u.2.1 u.2.2, ovtSmallF2 a u.1 u.2.1 u.2.2, ovtSmallF3 γ θ u.2.1 u.2.2) :=
  (rfl)

@[simp]
theorem ovtSmallF_apply (a γ θ B I V : ℝ) :
    ovtSmallF a γ θ (B, I, V) =
      (ovtSmallF1 B I V, ovtSmallF2 a B I V, ovtSmallF3 γ θ I V) :=
  (rfl)

/-- Modified first component `F₁(B, I, V) = α B + f₁(B, I, V)`. -/
def ovtF1 (α B I V : ℝ) : ℝ := α * B + ovtSmallF1 B I V

theorem ovtF1_def (α B I V : ℝ) : ovtF1 α B I V = α * B + ovtSmallF1 B I V := (rfl)

/-- Modified second component `F₂(B, I, V) = α I + f₂(B, I, V)`. -/
def ovtF2 (a α B I V : ℝ) : ℝ := α * I + ovtSmallF2 a B I V

theorem ovtF2_def (a α B I V : ℝ) : ovtF2 a α B I V = α * I + ovtSmallF2 a B I V := (rfl)

/-- Modified third component `F₃(B, I, V) = α V + f₃(B, I, V)`. -/
def ovtF3 (γ θ α I V : ℝ) : ℝ := α * V + ovtSmallF3 γ θ I V

theorem ovtF3_def (γ θ α I V : ℝ) : ovtF3 γ θ α I V = α * V + ovtSmallF3 γ θ I V := (rfl)

/-- Modified reaction vector field `F(U) = α U + f(U)` (`main.tex:357`). -/
def ovtF (a γ θ α : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ovtF1 α u.1 u.2.1 u.2.2, ovtF2 a α u.1 u.2.1 u.2.2, ovtF3 γ θ α u.2.1 u.2.2)

theorem ovtF_def (a γ θ α : ℝ) :
    ovtF a γ θ α = fun u ↦
      (ovtF1 α u.1 u.2.1 u.2.2, ovtF2 a α u.1 u.2.1 u.2.2, ovtF3 γ θ α u.2.1 u.2.2) :=
  (rfl)

@[simp]
theorem ovtF_apply (a γ θ α B I V : ℝ) :
    ovtF a γ θ α (B, I, V) = (ovtF1 α B I V, ovtF2 a α B I V, ovtF3 γ θ α I V) :=
  (rfl)

/-- Parameter choice `α = max {γ, a, 2 + θ / γ}` (`main.tex:1722`). -/
def alphaMin (a γ θ : ℝ) : ℝ := max γ (max a (2 + θ / γ))

theorem alphaMin_def (a γ θ : ℝ) : alphaMin a γ θ = max γ (max a (2 + θ / γ)) := (rfl)

theorem le_alphaMin_gamma (a γ θ : ℝ) : γ ≤ alphaMin a γ θ := le_max_left _ _

theorem le_alphaMin_a (a γ θ : ℝ) : a ≤ alphaMin a γ θ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem two_add_div_le_alphaMin (a γ θ : ℝ) : 2 + θ / γ ≤ alphaMin a γ θ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem alphaMin_pos {a γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) : 0 < alphaMin a γ θ := by
  have h : 0 < 2 + θ / γ := by positivity
  exact lt_of_lt_of_le h (two_add_div_le_alphaMin a γ θ)

/-- Exact identity `F₁(B, I, V) - F₂(B, I, V) = (α - 1 + B) (B - I) + a I`. -/
theorem ovtF1_sub_ovtF2_eq (a α B I V : ℝ) :
    ovtF1 α B I V - ovtF2 a α B I V = (α - 1 + B) * (B - I) + a * I := by
  rw [ovtF1_def, ovtF2_def, ovtSmallF1_def, ovtSmallF2_def]
  ring

/-- Monotonicity of `F₁` on `[0, 1] × [0, 1] × [0, θ / γ]` when `2 + θ / γ ≤ α`. -/
theorem ovtF1_mono_of_le {γ θ α B₁ B₂ I₁ I₂ V₁ V₂ : ℝ} (hα : 2 + θ / γ ≤ α)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hB₂ : B₂ ≤ 1)
    (hI : I₁ ≤ I₂) (hI₂ : I₂ ≤ 1)
    (hV : V₁ ≤ V₂) (hV₂ : V₂ ≤ θ / γ) :
    ovtF1 α B₁ I₁ V₁ ≤ ovtF1 α B₂ I₂ V₂ := by
  rw [ovtF1_def, ovtF1_def, ovtSmallF1_def, ovtSmallF1_def]
  have hdiff :
      (α * B₂ + (-B₂ + B₂ ^ 2 - B₂ * I₂ - B₂ * V₂ + I₂ + V₂)) -
        (α * B₁ + (-B₁ + B₁ ^ 2 - B₁ * I₁ - B₁ * V₁ + I₁ + V₁)) =
      (B₂ - B₁) * (α - 1 + B₁ + B₂ - I₂ - V₂) + (1 - B₁) * (I₂ - I₁) + (1 - B₁) * (V₂ - V₁) := by
    ring
  have h1 : 0 ≤ (B₂ - B₁) * (α - 1 + B₁ + B₂ - I₂ - V₂) :=
    mul_nonneg (sub_nonneg.mpr hB) (by linarith)
  have h2 : 0 ≤ (1 - B₁) * (I₂ - I₁) :=
    mul_nonneg (sub_nonneg.mpr (hB.trans hB₂)) (sub_nonneg.mpr hI)
  have h3 : 0 ≤ (1 - B₁) * (V₂ - V₁) :=
    mul_nonneg (sub_nonneg.mpr (hB.trans hB₂)) (sub_nonneg.mpr hV)
  linarith

/-- Nonnegativity of `F₁(B, I, V)` on `[0, 1] × [0, ∞) × [0, ∞)` when `1 ≤ α`. -/
theorem ovtF1_nonneg {α B I V : ℝ} (hα : 1 ≤ α) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hI : 0 ≤ I) (hV : 0 ≤ V) :
    0 ≤ ovtF1 α B I V := by
  rw [ovtF1_def, ovtSmallF1_def]
  have heq : α * B + (-B + B ^ 2 - B * I - B * V + I + V) =
      (α - 1) * B + B ^ 2 + (1 - B) * I + (1 - B) * V := by ring
  rw [heq]
  have h1 : 0 ≤ (α - 1) * B := mul_nonneg (sub_nonneg.mpr hα) hB0
  have h2 : 0 ≤ B ^ 2 := sq_nonneg B
  have h3 : 0 ≤ (1 - B) * I := mul_nonneg (sub_nonneg.mpr hB1) hI
  have h4 : 0 ≤ (1 - B) * V := mul_nonneg (sub_nonneg.mpr hB1) hV
  linarith

/-- Linearization upper bound `F₁(B, I, V) ≤ α B - B + I + V` when `B ≤ I + V` and `0 ≤ B`. -/
theorem ovtF1_le_linear {α B I V : ℝ} (hB : 0 ≤ B) (hBI : B ≤ I + V) :
    ovtF1 α B I V ≤ α * B - B + I + V := by
  rw [ovtF1_def, ovtSmallF1_def]
  have hle : B * (B - I - V) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hB (by linarith)
  linarith

/-- Upper bound for `F₂(B, I, V)` using `0 ≤ B`. -/
theorem ovtF2_le_of_le {a α B I V Ibar Vbar : ℝ} (hα : a ≤ α) (hB : 0 ≤ B)
    (hI : I ≤ Ibar) (hV0 : 0 ≤ V) (hV : V ≤ Vbar) :
    ovtF2 a α B I V ≤ (α - a) * Ibar + Vbar := by
  rw [ovtF2_def, ovtSmallF2_def]
  have h1 : (α - a) * I ≤ (α - a) * Ibar := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hα)
  have h2 : (1 - B) * V ≤ 1 * V := mul_le_mul_of_nonneg_right (by linarith) hV0
  linarith

/-- Upper bound `F₂(B, I, V) ≤ α` when `0 ≤ I ≤ B`, `I ≤ 1`, and `0 ≤ V ≤ θ / γ`
(used to repair `T₂ ≤ \bar I` on `\xi ≥ \bar\xi_2`). -/
theorem ovtF2_le_alpha_of_le {a γ θ α B I V : ℝ} (ha : 0 ≤ a) (hαθ : θ / γ ≤ α)
    (hIB : I ≤ B) (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (hV0 : 0 ≤ V) (hV : V ≤ θ / γ) :
    ovtF2 a α B I V ≤ α := by
  rw [ovtF2_def, ovtSmallF2_def]
  have h1 : (1 - B) * V ≤ (1 - I) * (θ / γ) := by
    calc (1 - B) * V ≤ (1 - I) * V := mul_le_mul_of_nonneg_right (by linarith) hV0
      _ ≤ (1 - I) * (θ / γ) := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hI1)
  have h2 : (α - a) * I ≤ α * I := mul_le_mul_of_nonneg_right (by linarith) hI0
  have h3 : α * I + (1 - I) * (θ / γ) ≤ α * I + (1 - I) * α := by
    linarith [mul_le_mul_of_nonneg_left hαθ (sub_nonneg.mpr hI1)]
  linarith

/-- Lower bound for `F₂(B, I, V)` when `B ≤ Bbar ≤ 1`, `Iunder ≤ I`, and `0 ≤ Vunder ≤ V`. -/
theorem ovtF2_ge_of_le {a α B Bbar I Iunder V Vunder : ℝ} (hα : a ≤ α)
    (hB : B ≤ Bbar) (hBbar : Bbar ≤ 1) (hI : Iunder ≤ I) (hVu0 : 0 ≤ Vunder) (hV : Vunder ≤ V) :
    (α - a) * Iunder + (1 - Bbar) * Vunder ≤ ovtF2 a α B I V := by
  rw [ovtF2_def, ovtSmallF2_def]
  have h1 : (α - a) * Iunder ≤ (α - a) * I := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hα)
  have h2 : (1 - Bbar) * Vunder ≤ (1 - B) * Vunder :=
    mul_le_mul_of_nonneg_right (by linarith) hVu0
  have h3 : (1 - B) * Vunder ≤ (1 - B) * V :=
    mul_le_mul_of_nonneg_left hV (by linarith)
  linarith

/-- Monotonicity of `F₃(B, I, V)` when `γ ≤ α` and `0 ≤ θ`. -/
theorem ovtF3_mono {γ θ α I₁ I₂ V₁ V₂ : ℝ} (hα : γ ≤ α) (hθ : 0 ≤ θ)
    (hI : I₁ ≤ I₂) (hV : V₁ ≤ V₂) :
    ovtF3 γ θ α I₁ V₁ ≤ ovtF3 γ θ α I₂ V₂ := by
  rw [ovtF3_def, ovtF3_def, ovtSmallF3_def, ovtSmallF3_def]
  nlinarith

/-- Classical `C²` travelling-wave ODE system `\eqref{ODE_B}` (`main.tex:314-316`). -/
def IsTravellingWaveOde (D a γ θ c : ℝ) (B I V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 B ∧ ContDiff ℝ 2 I ∧ ContDiff ℝ 2 V ∧
  ∀ ξ : ℝ,
    c * deriv B ξ = D * deriv (deriv B) ξ + ovtSmallF1 (B ξ) (I ξ) (V ξ) ∧
    c * deriv I ξ = D * deriv (deriv I) ξ + ovtSmallF2 a (B ξ) (I ξ) (V ξ) ∧
    c * deriv V ξ = deriv (deriv V) ξ + ovtSmallF3 γ θ (I ξ) (V ξ)

theorem isTravellingWaveOde_def (D a γ θ c : ℝ) (B I V : ℝ → ℝ) :
    IsTravellingWaveOde D a γ θ c B I V =
      (ContDiff ℝ 2 B ∧ ContDiff ℝ 2 I ∧ ContDiff ℝ 2 V ∧
        ∀ ξ : ℝ,
          c * deriv B ξ = D * deriv (deriv B) ξ + ovtSmallF1 (B ξ) (I ξ) (V ξ) ∧
          c * deriv I ξ = D * deriv (deriv I) ξ + ovtSmallF2 a (B ξ) (I ξ) (V ξ) ∧
          c * deriv V ξ = deriv (deriv V) ξ + ovtSmallF3 γ θ (I ξ) (V ξ)) :=
  (rfl)

/-- Any `C²` solution `(B, I, V)` of `IsTravellingWaveOde` yields a self-similar solution
`(1 - B(x + c t), I(x + c t), V(x + c t))` of `IsOneDimOvtPDE`. -/
theorem isOneDimOvtPDE_travellingWave_of_ode {D a γ θ c : ℝ} {B I V : ℝ → ℝ}
    (hode : IsTravellingWaveOde D a γ θ c B I V) :
    IsOneDimOvtPDE D a γ θ
      (fun x t ↦ 1 - B (x + c * t))
      (fun x t ↦ I (x + c * t))
      (fun x t ↦ V (x + c * t)) := by
  obtain ⟨hB, hI, hV, heq⟩ := hode
  have hB1 : Differentiable ℝ B := hB.differentiable (by simp)
  have hI1 : Differentiable ℝ I := hI.differentiable (by simp)
  have hV1 : Differentiable ℝ V := hV.differentiable (by simp)
  have deriv_diff : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Differentiable ℝ (deriv u) := by
    intro u hu
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u at hu
    exact (contDiff_succ_iff_deriv.mp hu).2.2.differentiable (by simp)
  have hB2 : Differentiable ℝ (deriv B) := deriv_diff B hB
  have hI2 : Differentiable ℝ (deriv I) := deriv_diff I hI
  have hV2 : Differentiable ℝ (deriv V) := deriv_diff V hV
  have tw_ops : ∀ (u : ℝ → ℝ), Differentiable ℝ u → Differentiable ℝ (deriv u) → ∀ x t : ℝ,
      DifferentiableAt ℝ (fun s ↦ u (x + c * s)) t ∧
      DifferentiableAt ℝ (fun y ↦ u (y + c * t)) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u (z + c * t)) y) x ∧
      deriv (fun s ↦ u (x + c * s)) t = c * deriv u (x + c * t) ∧
      deriv (fun y ↦ deriv (fun z ↦ u (z + c * t)) y) x = deriv (deriv u) (x + c * t) := by
    intro u hu1 hu2 x t
    have hts : HasDerivAt (fun s : ℝ ↦ x + c * s) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_add x
    have ht : HasDerivAt (fun s ↦ u (x + c * s)) (deriv u (x + c * t) * c) t := by
      simpa [Function.comp_def] using (hu1 (x + c * t)).hasDerivAt.comp t hts
    have hx_fn : ∀ y : ℝ, deriv (fun z ↦ u (z + c * t)) y = deriv u (y + c * t) := by
      intro y
      have hzs : HasDerivAt (fun z : ℝ ↦ z + c * t) 1 y := by
        simpa using (hasDerivAt_id y).add_const (c * t)
      have hz : HasDerivAt (fun z ↦ u (z + c * t)) (deriv u (y + c * t) * 1) y := by
        simpa [Function.comp_def] using (hu1 (y + c * t)).hasDerivAt.comp y hzs
      simpa using hz.deriv
    have hx1 : DifferentiableAt ℝ (fun y ↦ u (y + c * t)) x := by
      have hxs : HasDerivAt (fun y : ℝ ↦ y + c * t) 1 x := by
        simpa using (hasDerivAt_id x).add_const (c * t)
      have hxu : HasDerivAt (fun y ↦ u (y + c * t)) (deriv u (x + c * t) * 1) x := by
        simpa [Function.comp_def] using (hu1 (x + c * t)).hasDerivAt.comp x hxs
      exact hxu.differentiableAt
    have hxs2 : HasDerivAt (fun y : ℝ ↦ y + c * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (c * t)
    have hxx : HasDerivAt (fun y ↦ deriv u (y + c * t)) (deriv (deriv u) (x + c * t) * 1) x := by
      simpa [Function.comp_def] using (hu2 (x + c * t)).hasDerivAt.comp x hxs2
    have hxx_d : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u (z + c * t)) y) x := by
      have heqf : (fun y ↦ deriv (fun z ↦ u (z + c * t)) y) = fun y ↦ deriv u (y + c * t) :=
        funext hx_fn
      rw [heqf]; exact hxx.differentiableAt
    have hxx_eq : deriv (fun y ↦ deriv (fun z ↦ u (z + c * t)) y) x =
        deriv (deriv u) (x + c * t) := by
      have heqf : (fun y ↦ deriv (fun z ↦ u (z + c * t)) y) = fun y ↦ deriv u (y + c * t) :=
        funext hx_fn
      rw [heqf, hxx.deriv, mul_one]
    exact ⟨ht.differentiableAt, hx1, hxx_d, by rw [ht.deriv]; ring, hxx_eq⟩
  refine (isShiftedOvtPDE_iff_isOneDimOvtPDE D a γ θ
    (fun x t ↦ B (x + c * t)) (fun x t ↦ I (x + c * t)) (fun x t ↦ V (x + c * t))).mp ?_
  intro x t
  obtain ⟨hBt, hBx, hBxx, dBt, dBxx⟩ := tw_ops B hB1 hB2 x t
  obtain ⟨hIt, hIx, hIxx, dIt, dIxx⟩ := tw_ops I hI1 hI2 x t
  obtain ⟨hVt, hVx, hVxx, dVt, dVxx⟩ := tw_ops V hV1 hV2 x t
  obtain ⟨eqB, eqI, eqV⟩ := heq (x + c * t)
  rw [ovtSmallF1_def] at eqB
  rw [ovtSmallF2_def] at eqI
  rw [ovtSmallF3_def] at eqV
  refine ⟨hBt, hBx, hBxx, hIt, hIx, hIxx, hVt, hVx, hVxx, ?_, ?_, ?_⟩
  · rw [dBt, dBxx, eqB]; ring
  · rw [dIt, dIxx, eqI]; ring
  · rw [dVt, dVxx, eqV]; ring

/-! ### 4. Linearization Matrix, Eigenvalues, Speed Curve, and Thresholds -/

/-- Linearization matrix `A(ρ) = D_mat ρ² + f'(0, 0, 0)` (`main.tex:401`). -/
def linMat (D a γ θ ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => D * ρ ^ 2 - 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => 0
    | 1, 1 => D * ρ ^ 2 - a
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => θ
    | 2, 2 => ρ ^ 2 - γ

theorem linMat_apply (D a γ θ ρ : ℝ) (i j : Fin 3) :
    linMat D a γ θ ρ i j = match i, j with
      | 0, 0 => D * ρ ^ 2 - 1
      | 0, 1 => 1
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => D * ρ ^ 2 - a
      | 1, 2 => 1
      | 2, 0 => 0
      | 2, 1 => θ
      | 2, 2 => ρ ^ 2 - γ :=
  (rfl)

/-- First eigenvalue `λ₁(ρ) = D ρ² - 1` of `A(ρ)`. -/
def lambda1 (D ρ : ℝ) : ℝ := D * ρ ^ 2 - 1

theorem lambda1_def (D ρ : ℝ) : lambda1 D ρ = D * ρ ^ 2 - 1 := (rfl)

/-- Second (principal invasion) eigenvalue `λ₂(ρ)` of `A(ρ)` (`main.tex:407`). -/
def lambda2 (D a γ θ ρ : ℝ) : ℝ :=
  (ρ ^ 2 + D * ρ ^ 2 - a - γ + Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)) / 2

theorem lambda2_def (D a γ θ ρ : ℝ) :
    lambda2 D a γ θ ρ =
      (ρ ^ 2 + D * ρ ^ 2 - a - γ + Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)) / 2 :=
  (rfl)

/-- Third eigenvalue `λ₃(ρ)` of `A(ρ)` (`main.tex:407`). -/
def lambda3 (D a γ θ ρ : ℝ) : ℝ :=
  (ρ ^ 2 + D * ρ ^ 2 - a - γ - Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)) / 2

theorem lambda3_def (D a γ θ ρ : ℝ) :
    lambda3 D a γ θ ρ =
      (ρ ^ 2 + D * ρ ^ 2 - a - γ - Real.sqrt ((ρ ^ 2 - D * ρ ^ 2 + a - γ) ^ 2 + 4 * θ)) / 2 :=
  (rfl)

/-- First eigenvector `ν₁ = (1, 0, 0)` of `A(ρ)`. -/
def nu1 : Fin 3 → ℝ := ![1, 0, 0]

theorem nu1_def : nu1 = ![1, 0, 0] := (rfl)

/-- Second eigenvector `ν₂(ρ)` associated with `λ₂(ρ)` (`main.tex:415`). -/
def nu2 (D a γ θ ρ : ℝ) : Fin 3 → ℝ :=
  ![(lambda2 D a γ θ ρ + 1 + a - D * ρ ^ 2) /
      ((lambda2 D a γ θ ρ + a - D * ρ ^ 2) * (lambda2 D a γ θ ρ + 1 - D * ρ ^ 2)),
    1 / (lambda2 D a γ θ ρ + a - D * ρ ^ 2),
    1]

theorem nu2_def (D a γ θ ρ : ℝ) :
    nu2 D a γ θ ρ =
      ![(lambda2 D a γ θ ρ + 1 + a - D * ρ ^ 2) /
          ((lambda2 D a γ θ ρ + a - D * ρ ^ 2) * (lambda2 D a γ θ ρ + 1 - D * ρ ^ 2)),
        1 / (lambda2 D a γ θ ρ + a - D * ρ ^ 2),
        1] :=
  (rfl)

/-- Third eigenvector `ν₃(ρ)` associated with `λ₃(ρ)` (`main.tex:417`). -/
def nu3 (D a γ θ ρ : ℝ) : Fin 3 → ℝ :=
  ![(lambda3 D a γ θ ρ + 1 + a - D * ρ ^ 2) /
      ((lambda3 D a γ θ ρ + a - D * ρ ^ 2) * (lambda3 D a γ θ ρ + 1 - D * ρ ^ 2)),
    1 / (lambda3 D a γ θ ρ + a - D * ρ ^ 2),
    1]

theorem nu3_def (D a γ θ ρ : ℝ) :
    nu3 D a γ θ ρ =
      ![(lambda3 D a γ θ ρ + 1 + a - D * ρ ^ 2) /
          ((lambda3 D a γ θ ρ + a - D * ρ ^ 2) * (lambda3 D a γ θ ρ + 1 - D * ρ ^ 2)),
        1 / (lambda3 D a γ θ ρ + a - D * ρ ^ 2),
        1] :=
  (rfl)

/-- Dispersion wave speed curve `S(ρ) = λ₂(ρ) / ρ` (`main.tex:428`). -/
def speedCurve (D a γ θ ρ : ℝ) : ℝ := lambda2 D a γ θ ρ / ρ

theorem speedCurve_def (D a γ θ ρ : ℝ) : speedCurve D a γ θ ρ = lambda2 D a γ θ ρ / ρ := (rfl)

/-- Auxiliary curve `H₁(ρ) = D ρ - 1 / ρ` (`main.tex:623`). -/
def H1 (D ρ : ℝ) : ℝ := D * ρ - 1 / ρ

theorem H1_def (D ρ : ℝ) : H1 D ρ = D * ρ - 1 / ρ := (rfl)

/-- Auxiliary curve `H₂(ρ) = D ρ - a / ρ` (`main.tex:671`). -/
def H2 (D a ρ : ℝ) : ℝ := D * ρ - a / ρ

theorem H2_def (D a ρ : ℝ) : H2 D a ρ = D * ρ - a / ρ := (rfl)

/-- Auxiliary curve `H₃(ρ) = D ρ` (`main.tex:709`). -/
def H3 (D ρ : ℝ) : ℝ := D * ρ

theorem H3_def (D ρ : ℝ) : H3 D ρ = D * ρ := (rfl)

/-- Auxiliary curve `H₄(ρ) = -a / ρ + θ / (γ ρ) + D ρ` (`main.tex:713`). -/
def H4 (D a γ θ ρ : ℝ) : ℝ := -a / ρ + θ / (γ * ρ) + D * ρ

theorem H4_def (D a γ θ ρ : ℝ) : H4 D a γ θ ρ = -a / ρ + θ / (γ * ρ) + D * ρ := (rfl)

/-- Minimum speed `c_m = inf_{ρ > 0} S(ρ)` (`main.tex:434`). -/
def minSpeed (D a γ θ : ℝ) : ℝ := sInf (speedCurve D a γ θ '' Ioi 0)

theorem minSpeed_def (D a γ θ : ℝ) :
    minSpeed D a γ θ = sInf (speedCurve D a γ θ '' Ioi 0) :=
  (rfl)

/-- Smallest global minimizer `ρ_m = min {ρ > 0 | S(ρ) = c_m}` (`main.tex:450`). -/
def minSpeedRho (D a γ θ : ℝ) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ speedCurve D a γ θ ρ = minSpeed D a γ θ }

theorem minSpeedRho_def (D a γ θ : ℝ) :
    minSpeedRho D a γ θ = sInf { ρ : ℝ | 0 < ρ ∧ speedCurve D a γ θ ρ = minSpeed D a γ θ } :=
  (rfl)

/-- Smallest positive intersection `ρ_*` of `H₁` and `S` (`main.tex:684`), when nonempty. -/
def critRhoStar (D a γ θ : ℝ) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ }

theorem critRhoStar_def (D a γ θ : ℝ) :
    critRhoStar D a γ θ = sInf { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } :=
  (rfl)

/-- Smallest positive intersection `check{ρ}` of `H₃` and `S` (`main.tex:720`), when nonempty. -/
def critRhoCheck (D a γ θ : ℝ) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ }

theorem critRhoCheck_def (D a γ θ : ℝ) :
    critRhoCheck D a γ θ = sInf { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ } :=
  (rfl)

/-- Smallest positive intersection `tilde{ρ}` of `H₄` and `S` (`main.tex:729`), when nonempty. -/
def critRhoTilde (D a γ θ : ℝ) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ }

theorem critRhoTilde_def (D a γ θ : ℝ) :
    critRhoTilde D a γ θ = sInf { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ } :=
  (rfl)

/-- Admissible decay-rate upper bound `\bar ρ = min {ρ_m, ρ_*, \check ρ, \tilde ρ}`
taking the infimum over `{ρ_m}` together with whichever intersection sets are nonempty
(`main.tex:746`). -/
def admissibleRhoBar (D a γ θ : ℝ) : ℝ :=
  sInf ({minSpeedRho D a γ θ} ∪
    { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } ∪
    { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ } ∪
    { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ })

theorem admissibleRhoBar_def (D a γ θ : ℝ) :
    admissibleRhoBar D a γ θ =
      sInf ({minSpeedRho D a γ θ} ∪
        { ρ : ℝ | 0 < ρ ∧ H1 D ρ = speedCurve D a γ θ ρ } ∪
        { ρ : ℝ | 0 < ρ ∧ H3 D ρ = speedCurve D a γ θ ρ } ∪
        { ρ : ℝ | 0 < ρ ∧ H4 D a γ θ ρ = speedCurve D a γ θ ρ }) :=
  (rfl)

/-- Critical minimal proved wave speed `\bar c = S(\bar ρ)` (`main.tex:749`). -/
def admissibleSpeedBar (D a γ θ : ℝ) : ℝ := speedCurve D a γ θ (admissibleRhoBar D a γ θ)

theorem admissibleSpeedBar_def (D a γ θ : ℝ) :
    admissibleSpeedBar D a γ θ = speedCurve D a γ θ (admissibleRhoBar D a γ θ) :=
  (rfl)

end Papers.arxiv_2601_02568
