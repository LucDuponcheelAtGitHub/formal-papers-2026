module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Sandra Carillo,
   "Ermakov-Painleve' II Symmetry Reduction of a Class of Moving Boundary Problems for a
   Reciprocal Extended mKdV Equation", arXiv:2608.00681 (v2), https://arxiv.org/abs/2608.00681.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Ermakov
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Governing PDEs, Nonlinear Source Term, and Ermakov–Painlevé II Equations

Partial derivative operators in `(space, time)` coordinates, the nonlinear source term `Δ`,
the reciprocal extended mKdV evolution equation, the extended mKdV evolution equation, and the
Ermakov–Painlevé II ordinary differential equations.

## Main declarations

* `Papers.arxiv_2608_00681.dt`, `dy`, `dyy`, `dyyy`, `dx`, `dxx`, `dxxx`:
  temporal and iterated spatial partial derivatives of bivariate real functions.
* `Papers.arxiv_2608_00681.sourceTerm`, `hasDerivAt_sourceTerm`, `dx_sourceTerm`:
  the nonlinear source potential `Δ(x, t) = ν * x ^ 2 / 2 + λ * (t + a) ^ μ * x ^ (-4)` and its
  spatial derivative `Δ_x`.
* `Papers.arxiv_2608_00681.IsReciprocalExtendedMKdVSolOn`:
  classical solution predicate for `Φ_t = (1 / 2) * (Φ ^ (-2))_xxx + Δ_x`.
* `Papers.arxiv_2608_00681.IsExtendedMKdVSolOn`, `IsSpecializedExtendedMKdVSolOn`:
  classical solution predicates for the extended mKdV equation
  `x_t + x_yyy + (ν / 2) * x ^ 2 * x_y + λ * (t + a) ^ μ * x ^ (-4) * x_y = 0` and its
  specialization `ν = -12`, `μ = -2`.
* `Papers.arxiv_2608_00681.IsErmakovPainleveIIProfileOn`,
  `IsCanonicalWaveErmakovPainleveIIOn`:
  second-order Ermakov–Painlevé II ODEs and their equivalences with `ODE.IsErmakovSolOn`.

## Source correspondence

* `Colin-San-22ago.tex` (`arXiv:2608.00681v2`, Section 2):
  * Equation `(2.1)`–`(2.2)`: `sourceTerm`, `IsReciprocalExtendedMKdVSolOn`.
  * Equation `(2.6)`: `IsExtendedMKdVSolOn`, `IsSpecializedExtendedMKdVSolOn`.
  * Equation `(2.9)`: `IsErmakovPainleveIIProfileOn`,
    `isErmakovPainleveIIProfileOn_zero_iff_isErmakovSolOn`.
  * Equation `(2.10)`: `IsCanonicalWaveErmakovPainleveIIOn`,
    `isCanonicalWaveErmakovPainleveIIOn_iff_isErmakovSolOn`.
-/

public section

open Set PaperLib

namespace Papers.arxiv_2608_00681

/-! ### 1. Spatial and Temporal Partial Derivatives -/

/-- First temporal partial derivative `u_t(s, t)` of a bivariate function `u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dt (u : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  deriv (fun τ ↦ u s τ) t

/-- Definitional unfolding of `dt`. -/
theorem dt_def (u : ℝ → ℝ → ℝ) :
    dt u = fun s t ↦ deriv (fun τ ↦ u s τ) t := rfl

/-- Evaluation lemma for `dt`. -/
@[simp]
theorem dt_apply (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    dt u s t = deriv (fun τ ↦ u s τ) t := rfl

/-- First spatial partial derivative `u_y(y, t)` of a bivariate function `u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dy (u : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  deriv (fun η ↦ u η t) y

/-- Definitional unfolding of `dy`. -/
theorem dy_def (u : ℝ → ℝ → ℝ) :
    dy u = fun y t ↦ deriv (fun η ↦ u η t) y := rfl

/-- Evaluation lemma for `dy`. -/
@[simp]
theorem dy_apply (u : ℝ → ℝ → ℝ) (y t : ℝ) :
    dy u y t = deriv (fun η ↦ u η t) y := rfl

/-- Second spatial partial derivative `u_yy(y, t)` of a bivariate function `u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dyy (u : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  deriv (fun η ↦ dy u η t) y

/-- Definitional unfolding of `dyy`. -/
theorem dyy_def (u : ℝ → ℝ → ℝ) :
    dyy u = fun y t ↦ deriv (fun η ↦ dy u η t) y := rfl

/-- Evaluation lemma for `dyy`. -/
@[simp]
theorem dyy_apply (u : ℝ → ℝ → ℝ) (y t : ℝ) :
    dyy u y t = deriv (fun η ↦ dy u η t) y := rfl

/-- Third spatial partial derivative `u_yyy(y, t)` of a bivariate function `u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def dyyy (u : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  deriv (fun η ↦ dyy u η t) y

/-- Definitional unfolding of `dyyy`. -/
theorem dyyy_def (u : ℝ → ℝ → ℝ) :
    dyyy u = fun y t ↦ deriv (fun η ↦ dyy u η t) y := rfl

/-- Evaluation lemma for `dyyy`. -/
@[simp]
theorem dyyy_apply (u : ℝ → ℝ → ℝ) (y t : ℝ) :
    dyyy u y t = deriv (fun η ↦ dyy u η t) y := rfl

/-- First spatial partial derivative `u_x(x, t)` in the reciprocal spatial coordinate `x`. -/
@[expose] noncomputable def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dy u x t

/-- Definitional unfolding of `dx`. -/
theorem dx_def (u : ℝ → ℝ → ℝ) :
    dx u = fun x t ↦ deriv (fun ξ ↦ u ξ t) x := rfl

/-- Evaluation lemma for `dx`. -/
@[simp]
theorem dx_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx u x t = deriv (fun ξ ↦ u ξ t) x := rfl

/-- Second spatial partial derivative `u_xx(x, t)` in the reciprocal spatial coordinate `x`. -/
@[expose] noncomputable def dxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dyy u x t

/-- Definitional unfolding of `dxx`. -/
theorem dxx_def (u : ℝ → ℝ → ℝ) :
    dxx u = fun x t ↦ deriv (fun ξ ↦ dx u ξ t) x := rfl

/-- Evaluation lemma for `dxx`. -/
@[simp]
theorem dxx_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dxx u x t = deriv (fun ξ ↦ dx u ξ t) x := rfl

/-- Third spatial partial derivative `u_xxx(x, t)` in the reciprocal spatial coordinate `x`. -/
@[expose] noncomputable def dxxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dyyy u x t

/-- Definitional unfolding of `dxxx`. -/
theorem dxxx_def (u : ℝ → ℝ → ℝ) :
    dxxx u = fun x t ↦ deriv (fun ξ ↦ dxx u ξ t) x := rfl

/-- Evaluation lemma for `dxxx`. -/
@[simp]
theorem dxxx_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dxxx u x t = deriv (fun ξ ↦ dxx u ξ t) x := rfl

/-- Pointwise identity `dx = dy`. -/
theorem dx_eq_dy (u : ℝ → ℝ → ℝ) (x t : ℝ) : dx u x t = dy u x t := rfl

/-- Pointwise identity `dxx = dyy`. -/
theorem dxx_eq_dyy (u : ℝ → ℝ → ℝ) (x t : ℝ) : dxx u x t = dyy u x t := rfl

/-- Pointwise identity `dxxx = dyyy`. -/
theorem dxxx_eq_dyyy (u : ℝ → ℝ → ℝ) (x t : ℝ) : dxxx u x t = dyyy u x t := rfl

/-! ### 2. Nonlinear Source Potential (Equation (2.2)) -/

/-- The nonlinear source potential
`Δ(x, t) = ν * (x ^ 2 / 2) + λ * (t + a) ^ μ * x ^ (-4)` from Equation `(2.2)`. -/
@[expose] noncomputable def sourceTerm (ν lam μ a x t : ℝ) : ℝ :=
  ν * (x ^ 2 / 2) + lam * Real.rpow (t + a) μ * x ^ (-4 : ℤ)

/-- Definitional unfolding of `sourceTerm`. -/
theorem sourceTerm_def (ν lam μ a : ℝ) :
    sourceTerm ν lam μ a =
      fun x t ↦ ν * (x ^ 2 / 2) + lam * Real.rpow (t + a) μ * x ^ (-4 : ℤ) := rfl

/-- Evaluation lemma for `sourceTerm`. -/
@[simp]
theorem sourceTerm_apply (ν lam μ a x t : ℝ) :
    sourceTerm ν lam μ a x t =
      ν * (x ^ 2 / 2) + lam * Real.rpow (t + a) μ * x ^ (-4 : ℤ) := rfl

/-- Spatial derivative `HasDerivAt` of the nonlinear source term `x ↦ Δ(x, t)` for `x ≠ 0`. -/
theorem hasDerivAt_sourceTerm (ν lam μ a t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun ξ ↦ sourceTerm ν lam μ a ξ t)
      (ν * x - 4 * lam * Real.rpow (t + a) μ * x ^ (-5 : ℤ)) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ ν * (ξ ^ 2 / 2)) (ν * (2 * x / 2)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_pow 2 x).div_const 2).const_mul ν
  have h2 : HasDerivAt (fun ξ : ℝ ↦ lam * Real.rpow (t + a) μ * ξ ^ (-4 : ℤ))
      (lam * Real.rpow (t + a) μ * ((-4 : ℤ) * x ^ (-4 - 1 : ℤ))) x :=
    (hasDerivAt_zpow (-4) x (Or.inl hx)).const_mul (lam * Real.rpow (t + a) μ)
  have hsum : HasDerivAt (fun ξ : ℝ ↦ ν * (ξ ^ 2 / 2) + lam * Real.rpow (t + a) μ * ξ ^ (-4 : ℤ))
      (ν * (2 * x / 2) + lam * Real.rpow (t + a) μ * ((-4 : ℤ) * x ^ (-4 - 1 : ℤ))) x :=
    h1.add h2
  convert hsum using 1
  · rfl
  · norm_num
    ring

/-- Spatial partial derivative `Δ_x` of the nonlinear source term for `x ≠ 0`. -/
theorem dx_sourceTerm (ν lam μ a t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    dx (sourceTerm ν lam μ a) x t =
      ν * x - 4 * lam * Real.rpow (t + a) μ * x ^ (-5 : ℤ) :=
  (hasDerivAt_sourceTerm ν lam μ a t hx).deriv

/-- Specialization of `sourceTerm` to `ν = -12`, `μ = -2`. -/
theorem sourceTerm_specialized (lam a x t : ℝ) :
    sourceTerm (-12) lam (-2) a x t = -6 * x ^ 2 + lam * (t + a) ^ (-2 : ℤ) * x ^ (-4 : ℤ) := by
  have hr : Real.rpow (t + a) (-2 : ℝ) = (t + a) ^ (-2 : ℤ) := by simp
  simp only [sourceTerm_apply, hr]
  ring

/-! ### 3. Governing PDEs (Equations (2.1) and (2.6)) -/

/-- Auxiliary inverse-square profile `(Φ(x, t)) ^ (-2)` appearing in Equation `(2.1)`. -/
@[expose] noncomputable def invSqProfile (Φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (Φ x t) ^ (-2 : ℤ)

/-- Evaluation lemma for `invSqProfile`. -/
@[simp]
theorem invSqProfile_apply (Φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    invSqProfile Φ x t = (Φ x t) ^ (-2 : ℤ) := rfl

/-- A function `Φ : ℝ → ℝ → ℝ` is a classical solution of the reciprocal extended mKdV
equation `(2.1)`:
`Φ_t = (1 / 2) * (Φ ^ (-2))_xxx + Δ_x`
on a spacetime set `Ω ⊆ ℝ × ℝ` if on `Ω` we have `Φ x t ≠ 0`, `x ≠ 0`, `Φ` is `C^3` in `x`
and `C^1` in `t`, and the evolution equation holds pointwise. -/
@[expose]
def IsReciprocalExtendedMKdVSolOn (ν lam μ a : ℝ) (Φ : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    Φ p.1 p.2 ≠ 0 ∧
    p.1 ≠ 0 ∧
    ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ p.2) p.1 ∧
    DifferentiableAt ℝ (fun τ ↦ Φ p.1 τ) p.2 ∧
    dt Φ p.1 p.2 = (1 / 2 : ℝ) * dxxx (invSqProfile Φ) p.1 p.2 + dx (sourceTerm ν lam μ a) p.1 p.2

/-- Pointwise characterization of `IsReciprocalExtendedMKdVSolOn`. -/
@[simp]
theorem isReciprocalExtendedMKdVSolOn_iff {ν lam μ a : ℝ} {Φ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsReciprocalExtendedMKdVSolOn ν lam μ a Φ Ω ↔
      ∀ p ∈ Ω,
        Φ p.1 p.2 ≠ 0 ∧
        p.1 ≠ 0 ∧
        ContDiffAt ℝ 3 (fun ξ ↦ Φ ξ p.2) p.1 ∧
        DifferentiableAt ℝ (fun τ ↦ Φ p.1 τ) p.2 ∧
        dt Φ p.1 p.2 =
          (1 / 2 : ℝ) * dxxx (invSqProfile Φ) p.1 p.2 + dx (sourceTerm ν lam μ a) p.1 p.2 :=
  Iff.rfl

/-- A function `x : ℝ → ℝ → ℝ` is a classical solution of the extended mKdV equation `(2.6)`:
`x_t + x_yyy + (ν / 2) * x ^ 2 * x_y + λ * (t + a) ^ μ * x ^ (-4) * x_y = 0`
on a spacetime set `Ω ⊆ ℝ × ℝ` if on `Ω` we have `x y t ≠ 0`, `x` is `C^3` in `y` and `C^1` in
`t`, and the evolution equation holds pointwise. -/
@[expose] def IsExtendedMKdVSolOn (ν lam μ a : ℝ) (x : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    x p.1 p.2 ≠ 0 ∧
    ContDiffAt ℝ 3 (fun η ↦ x η p.2) p.1 ∧
    DifferentiableAt ℝ (fun τ ↦ x p.1 τ) p.2 ∧
    dt x p.1 p.2 + dyyy x p.1 p.2 +
      (ν / 2 : ℝ) * (x p.1 p.2) ^ 2 * dy x p.1 p.2 +
      lam * Real.rpow (p.2 + a) μ * (x p.1 p.2) ^ (-4 : ℤ) * dy x p.1 p.2 = 0

/-- Pointwise characterization of `IsExtendedMKdVSolOn`. -/
@[simp]
theorem isExtendedMKdVSolOn_iff {ν lam μ a : ℝ} {x : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsExtendedMKdVSolOn ν lam μ a x Ω ↔
      ∀ p ∈ Ω,
        x p.1 p.2 ≠ 0 ∧
        ContDiffAt ℝ 3 (fun η ↦ x η p.2) p.1 ∧
        DifferentiableAt ℝ (fun τ ↦ x p.1 τ) p.2 ∧
        dt x p.1 p.2 + dyyy x p.1 p.2 +
          (ν / 2 : ℝ) * (x p.1 p.2) ^ 2 * dy x p.1 p.2 +
          lam * Real.rpow (p.2 + a) μ * (x p.1 p.2) ^ (-4 : ℤ) * dy x p.1 p.2 = 0 :=
  Iff.rfl

/-- Parameter specialization `ν = -12`, `μ = -2` of the extended mKdV equation `(2.6)`:
`x_t + x_yyy - 6 * x ^ 2 * x_y + λ * (t + a) ^ (-2) * x ^ (-4) * x_y = 0`. -/
@[expose] def IsSpecializedExtendedMKdVSolOn (lam a : ℝ) (x : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    x p.1 p.2 ≠ 0 ∧
    ContDiffAt ℝ 3 (fun η ↦ x η p.2) p.1 ∧
    DifferentiableAt ℝ (fun τ ↦ x p.1 τ) p.2 ∧
    dt x p.1 p.2 + dyyy x p.1 p.2 -
      6 * (x p.1 p.2) ^ 2 * dy x p.1 p.2 +
      lam * (p.2 + a) ^ (-2 : ℤ) * (x p.1 p.2) ^ (-4 : ℤ) * dy x p.1 p.2 = 0

/-- Pointwise characterization of `IsSpecializedExtendedMKdVSolOn`. -/
@[simp]
theorem isSpecializedExtendedMKdVSolOn_iff {lam a : ℝ} {x : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsSpecializedExtendedMKdVSolOn lam a x Ω ↔
      ∀ p ∈ Ω,
        x p.1 p.2 ≠ 0 ∧
        ContDiffAt ℝ 3 (fun η ↦ x η p.2) p.1 ∧
        DifferentiableAt ℝ (fun τ ↦ x p.1 τ) p.2 ∧
        dt x p.1 p.2 + dyyy x p.1 p.2 -
          6 * (x p.1 p.2) ^ 2 * dy x p.1 p.2 +
          lam * (p.2 + a) ^ (-2 : ℤ) * (x p.1 p.2) ^ (-4 : ℤ) * dy x p.1 p.2 = 0 :=
  Iff.rfl

/-- Equivalence between `IsSpecializedExtendedMKdVSolOn` and
`IsExtendedMKdVSolOn (-12) lam (-2) a`. -/
theorem isSpecializedExtendedMKdVSolOn_iff_isExtendedMKdVSolOn {lam a : ℝ} {x : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} :
    IsSpecializedExtendedMKdVSolOn lam a x Ω ↔ IsExtendedMKdVSolOn (-12) lam (-2) a x Ω := by
  simp only [isSpecializedExtendedMKdVSolOn_iff, isExtendedMKdVSolOn_iff]
  refine forall₂_congr fun p _ ↦ ?_
  have hr : Real.rpow (p.2 + a) (-2 : ℝ) = (p.2 + a) ^ (-2 : ℤ) := by simp
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [hr]
  constructor <;> intro h <;> linarith

/-! ### 4. Ermakov–Painlevé II Ordinary Differential Equations (Equations (2.9) and (2.10)) -/

/-- A real profile `Ψ : ℝ → ℝ` solves the integrated Ermakov–Painlevé II reduction ODE `(2.9)`:
`Ψ''(ξ) - 2 * Ψ(ξ) ^ 3 - (1 / 3) * ξ * Ψ(ξ) - (λ / 3) * Ψ(ξ) ^ (-3) = ζ`
on `I ⊆ ℝ` if at each `ξ ∈ I`, `Ψ ξ ≠ 0`, `Ψ` and `deriv Ψ` are differentiable at `ξ`, and the
ODE holds at `ξ`. -/
@[expose] def IsErmakovPainleveIIProfileOn (lam zeta : ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ξ ∈ I,
    Ψ ξ ≠ 0 ∧
    DifferentiableAt ℝ Ψ ξ ∧
    DifferentiableAt ℝ (deriv Ψ) ξ ∧
    deriv (deriv Ψ) ξ - 2 * (Ψ ξ) ^ 3 - (1 / 3 : ℝ) * ξ * Ψ ξ -
      (lam / 3 : ℝ) * (Ψ ξ) ^ (-3 : ℤ) = zeta

/-- Pointwise characterization of `IsErmakovPainleveIIProfileOn`. -/
@[simp]
theorem isErmakovPainleveIIProfileOn_iff {lam zeta : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} :
    IsErmakovPainleveIIProfileOn lam zeta Ψ I ↔
      ∀ ξ ∈ I,
        Ψ ξ ≠ 0 ∧
        DifferentiableAt ℝ Ψ ξ ∧
        DifferentiableAt ℝ (deriv Ψ) ξ ∧
        deriv (deriv Ψ) ξ - 2 * (Ψ ξ) ^ 3 - (1 / 3 : ℝ) * ξ * Ψ ξ -
          (lam / 3 : ℝ) * (Ψ ξ) ^ (-3 : ℤ) = zeta :=
  Iff.rfl

/-- Bridge to `ODE.IsErmakovSolOn`: for `ζ = 0`, `Ψ` solves the Ermakov–Painlevé II equation `(2.9)`
on `I` if and only if `Ψ` solves the classical Ermakov–Pinney equation with nonlinearly shifted
potential `q(ξ) = -2 * Ψ(ξ) ^ 2 - (1 / 3) * ξ` and coupling `k = λ / 3`. -/
theorem isErmakovPainleveIIProfileOn_zero_iff_isErmakovSolOn
    {lam : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ} :
    IsErmakovPainleveIIProfileOn lam 0 Ψ I ↔
      ODE.IsErmakovSolOn (fun ξ ↦ -2 * (Ψ ξ) ^ 2 - (1 / 3 : ℝ) * ξ) (lam / 3) Ψ I := by
  simp only [isErmakovPainleveIIProfileOn_iff, ODE.isErmakovSolOn_def]
  refine forall₂_congr fun ξ _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmul : (-2 * (Ψ ξ) ^ 2 - (1 / 3 : ℝ) * ξ) * Ψ ξ =
      -2 * (Ψ ξ) ^ 3 - (1 / 3 : ℝ) * ξ * Ψ ξ := by ring
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- A real profile `w : ℝ → ℝ` solves the canonical wave Ermakov–Painlevé II equation `(2.10)`:
`w''(z) = 2 * w(z) ^ 3 + z * w(z) + δ * w(z) ^ (-3)`
on `J ⊆ ℝ` if at each `z ∈ J`, `w z ≠ 0`, `w` and `deriv w` are differentiable at `z`, and the
ODE holds at `z`. -/
@[expose] def IsCanonicalWaveErmakovPainleveIIOn (delta : ℝ) (w : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ z ∈ J,
    w z ≠ 0 ∧
    DifferentiableAt ℝ w z ∧
    DifferentiableAt ℝ (deriv w) z ∧
    deriv (deriv w) z = 2 * (w z) ^ 3 + z * w z + delta * (w z) ^ (-3 : ℤ)

/-- Pointwise characterization of `IsCanonicalWaveErmakovPainleveIIOn`. -/
@[simp]
theorem isCanonicalWaveErmakovPainleveIIOn_iff {delta : ℝ} {w : ℝ → ℝ} {J : Set ℝ} :
    IsCanonicalWaveErmakovPainleveIIOn delta w J ↔
      ∀ z ∈ J,
        w z ≠ 0 ∧
        DifferentiableAt ℝ w z ∧
        DifferentiableAt ℝ (deriv w) z ∧
        deriv (deriv w) z = 2 * (w z) ^ 3 + z * w z + delta * (w z) ^ (-3 : ℤ) :=
  Iff.rfl

/-- Bridge to `ODE.IsErmakovSolOn`: `w` solves the canonical wave Ermakov–Painlevé II equation
`(2.10)` on `J` if and only if `w` solves `ODE.IsErmakovSolOn (fun z ↦ -2 * w z ^ 2 - z) δ w J`. -/
theorem isCanonicalWaveErmakovPainleveIIOn_iff_isErmakovSolOn
    {delta : ℝ} {w : ℝ → ℝ} {J : Set ℝ} :
    IsCanonicalWaveErmakovPainleveIIOn delta w J ↔
      ODE.IsErmakovSolOn (fun z ↦ -2 * (w z) ^ 2 - z) delta w J := by
  simp only [isCanonicalWaveErmakovPainleveIIOn_iff, ODE.isErmakovSolOn_def]
  refine forall₂_congr fun z _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmul : (-2 * (w z) ^ 2 - z) * w z = -2 * (w z) ^ 3 - z * w z := by ring
  rw [hmul]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2608_00681
