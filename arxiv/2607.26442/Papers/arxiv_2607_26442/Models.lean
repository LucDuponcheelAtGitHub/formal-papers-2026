module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velimir Todorovski, Kwang Hak Kim,
   Alessandro Astolfi, Miroslav Krstic, "Global Exponential Stabilization of the Kinematic
   Bicycle Model of a Car in Polar Coordinates", arXiv:2607.26442 (v2),
   https://arxiv.org/abs/2607.26442. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Kinematic Bicycle Models in Cartesian and Polar Coordinates

Formalizes Section 2 of *Global Exponential Stabilization of the Kinematic Bicycle Model of a Car
in Polar Coordinates* (`arXiv:2607.26442v2`): the Cartesian kinematic bicycle ODE, the polar
coordinate transformation and its inverse, the polar kinematic bicycle ODE on
$\mathcal{S} = \{\rho > 0\} \times \mathbb{R}^3$, the norm $|(\rho, \xi)|_{\mathcal{S}}$, and the
ODE equivalence between the Cartesian and polar representations.

## Main declarations

- `Papers.arxiv_2607_26442.cartesianBicycleWheelField`,
  `Papers.arxiv_2607_26442.cartesianBicycleField`: Cartesian kinematic bicycle vector fields
  with physical steering angle $\phi$ and auxiliary input $\varphi = \tan \phi$.
- `Papers.arxiv_2607_26442.polarBicycleField`: polar kinematic bicycle vector field.
- `Papers.arxiv_2607_26442.polarStateSpace`, `Papers.arxiv_2607_26442.polarStateNorm`:
  open polar state space $\mathcal{S}$ and its norm $|{\cdot}|_{\mathcal{S}}$.
- `Papers.arxiv_2607_26442.cartesianToPolar`, `Papers.arxiv_2607_26442.polarToCartesian`:
  polar coordinate transformation and its inverse.
- `Papers.arxiv_2607_26442.IsForwardODESolFrom`: forward ODE solution predicate on `[t₀, ∞)`.
- `Papers.arxiv_2607_26442.isForwardODESolFrom_cartesian_of_polar`,
  `Papers.arxiv_2607_26442.isForwardODESolFrom_polar_of_cartesian_slitPlane`:
  ODE equivalence between Cartesian and polar bicycle trajectories.

## Source correspondence

- Source: `CDC_Bicycle_Version2.tex` (`arXiv:2607.26442v2`),
  Section 2:
  - : `cartesianBicycleWheelField`, `cartesianBicycleField`.
  - : `cartesianToPolar`, `polarToCartesian`.
  - : `polarBicycleField`.
  - , : `polarStateSpace`, `polarStateNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26442

open Filter Set Topology

/-! ### Cartesian and Polar Bicycle Vector Fields -/

section VectorFields

/-- Cartesian kinematic bicycle vector field with physical steering angle `ϕ ∈ (-π/2, π/2)`,
wheelbase `L`, and longitudinal acceleration `a`. -/
noncomputable def cartesianBicycleWheelField (L a ϕ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (p.2.2.2 * Real.cos p.2.2.1, p.2.2.2 * Real.sin p.2.2.1,
    (p.2.2.2 / L) * Real.tan ϕ, a)

/-- Definitional unfolding of `cartesianBicycleWheelField`. -/
theorem cartesianBicycleWheelField_def (L a ϕ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    cartesianBicycleWheelField L a ϕ p =
      (p.2.2.2 * Real.cos p.2.2.1, p.2.2.2 * Real.sin p.2.2.1,
        (p.2.2.2 / L) * Real.tan ϕ, a) := rfl

/-- Evaluation of `cartesianBicycleWheelField` on explicit coordinates. -/
@[simp]
theorem cartesianBicycleWheelField_apply (L a ϕ x y θ v : ℝ) :
    cartesianBicycleWheelField L a ϕ (x, y, θ, v) =
      (v * Real.cos θ, v * Real.sin θ, (v / L) * Real.tan ϕ, a) := rfl

/-- Cartesian kinematic bicycle vector field under the input transformation `ϕ = Real.arctan φ`. -/
noncomputable def cartesianBicycleField (L a φ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.2.2.2 * Real.cos p.2.2.1, p.2.2.2 * Real.sin p.2.2.1, (p.2.2.2 / L) * φ, a)

/-- Definitional unfolding of `cartesianBicycleField`. -/
theorem cartesianBicycleField_def (L a φ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    cartesianBicycleField L a φ p =
      (p.2.2.2 * Real.cos p.2.2.1, p.2.2.2 * Real.sin p.2.2.1, (p.2.2.2 / L) * φ, a) := rfl

/-- Evaluation of `cartesianBicycleField` on explicit coordinates. -/
@[simp]
theorem cartesianBicycleField_apply (L a φ x y θ v : ℝ) :
    cartesianBicycleField L a φ (x, y, θ, v) =
      (v * Real.cos θ, v * Real.sin θ, (v / L) * φ, a) := rfl

/-- Under `ϕ = Real.arctan φ`, the wheel-angle Cartesian field agrees with `cartesianBicycleField`
and `ϕ` lies in `(-π / 2, π / 2)`. -/
theorem cartesianBicycleWheelField_arctan (L a φ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    cartesianBicycleWheelField L a (Real.arctan φ) p = cartesianBicycleField L a φ p ∧
      Real.arctan φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by simp [cartesianBicycleWheelField_def, cartesianBicycleField_def, Real.tan_arctan],
    ⟨Real.neg_pi_div_two_lt_arctan φ, Real.arctan_lt_pi_div_two φ⟩⟩

/-- Polar kinematic bicycle vector field on `ℝ × ℝ × ℝ × ℝ` with wheelbase `L`, longitudinal
acceleration `a`, and transformed steering input `φ`. -/
noncomputable def polarBicycleField (L a φ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-q.2.2.2 * Real.cos q.2.2.1, (q.2.2.2 / q.1) * Real.sin q.2.2.1,
    (q.2.2.2 / q.1) * Real.sin q.2.2.1 - (q.2.2.2 / L) * φ, a)

/-- Definitional unfolding of `polarBicycleField`. -/
theorem polarBicycleField_def (L a φ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    polarBicycleField L a φ q =
      (-q.2.2.2 * Real.cos q.2.2.1, (q.2.2.2 / q.1) * Real.sin q.2.2.1,
        (q.2.2.2 / q.1) * Real.sin q.2.2.1 - (q.2.2.2 / L) * φ, a) := rfl

/-- Evaluation of `polarBicycleField` on explicit coordinates. -/
@[simp]
theorem polarBicycleField_apply (L a φ ρ δ γ v : ℝ) :
    polarBicycleField L a φ (ρ, δ, γ, v) =
      (-v * Real.cos γ, (v / ρ) * Real.sin γ,
        (v / ρ) * Real.sin γ - (v / L) * φ, a) := rfl

end VectorFields

/-! ### State Space $\mathcal{S}$ and State Norm -/

section StateSpace

/-- Open polar state space $\mathcal{S} = \{\rho > 0\} \times \mathbb{R}^3$. -/
def polarStateSpace : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 < q.1}

/-- Definitional unfolding of `polarStateSpace`. -/
theorem polarStateSpace_def : polarStateSpace = {q : ℝ × ℝ × ℝ × ℝ | 0 < q.1} := rfl

/-- Membership characterization for `polarStateSpace`. -/
@[simp]
theorem mem_polarStateSpace_iff {q : ℝ × ℝ × ℝ × ℝ} : q ∈ polarStateSpace ↔ 0 < q.1 := Iff.rfl

/-- State norm $|(\rho, \xi_1, \xi_2, \xi_3)|_{\mathcal{S}} = \rho + |\xi_1| + |\xi_2| + |\xi_3|$.
-/
def polarStateNorm (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  q.1 + |q.2.1| + |q.2.2.1| + |q.2.2.2|

/-- Definitional unfolding of `polarStateNorm`. -/
theorem polarStateNorm_def (q : ℝ × ℝ × ℝ × ℝ) :
    polarStateNorm q = q.1 + |q.2.1| + |q.2.2.1| + |q.2.2.2| := rfl

/-- Evaluation of `polarStateNorm` on explicit coordinates. -/
@[simp]
theorem polarStateNorm_apply (ρ ξ₁ ξ₂ ξ₃ : ℝ) :
    polarStateNorm (ρ, ξ₁, ξ₂, ξ₃) = ρ + |ξ₁| + |ξ₂| + |ξ₃| := rfl

/-- When `0 ≤ q.1`, `polarStateNorm q` is nonnegative. -/
theorem polarStateNorm_nonneg {q : ℝ × ℝ × ℝ × ℝ} (hq : 0 ≤ q.1) : 0 ≤ polarStateNorm q := by
  rw [polarStateNorm_def]
  positivity

/-- For `q ∈ polarStateSpace`, `polarStateNorm q` is strictly positive. -/
theorem polarStateNorm_pos_of_mem {q : ℝ × ℝ × ℝ × ℝ} (hq : q ∈ polarStateSpace) :
    0 < polarStateNorm q := by
  rw [polarStateNorm_def]
  have h1 : 0 < q.1 := hq
  positivity

/-- When `0 ≤ q.1`, `polarStateNorm q` agrees with the $\ell^1$-norm on `ℝ^4`. -/
theorem polarStateNorm_eq_l1 {q : ℝ × ℝ × ℝ × ℝ} (hq : 0 ≤ q.1) :
    polarStateNorm q = |q.1| + |q.2.1| + |q.2.2.1| + |q.2.2.2| := by
  rw [polarStateNorm_def, abs_of_nonneg hq]

/-- Each coordinate of `q` (with `0 ≤ q.1`) is bounded by `polarStateNorm q`. -/
theorem coords_le_polarStateNorm {q : ℝ × ℝ × ℝ × ℝ} (hq : 0 ≤ q.1) :
    q.1 ≤ polarStateNorm q ∧ |q.2.1| ≤ polarStateNorm q ∧
      |q.2.2.1| ≤ polarStateNorm q ∧ |q.2.2.2| ≤ polarStateNorm q := by
  rw [polarStateNorm_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg q.2.1, abs_nonneg q.2.2.1, abs_nonneg q.2.2.2]

end StateSpace

/-! ### Polar and Cartesian Coordinate Transformations -/

section CoordinateTransform

/-- Polar coordinate map `(x, y, θ, v) ↦ (ρ, δ, γ, v)` with `ρ = √(x^2 + y^2)`,
`δ = atan2(y, x) + π`, and `γ = δ - θ`. -/
noncomputable def cartesianToPolar (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let ρ := Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)
  let δ := Complex.arg ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I) + Real.pi
  (ρ, δ, δ - p.2.2.1, p.2.2.2)

/-- Definitional unfolding of `cartesianToPolar`. -/
theorem cartesianToPolar_def (p : ℝ × ℝ × ℝ × ℝ) :
    cartesianToPolar p =
      (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2),
        Complex.arg ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I) + Real.pi,
        Complex.arg ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I) + Real.pi - p.2.2.1,
        p.2.2.2) := rfl

/-- Evaluation of `cartesianToPolar` on explicit coordinates. -/
@[simp]
theorem cartesianToPolar_apply (x y θ v : ℝ) :
    cartesianToPolar (x, y, θ, v) =
      (Real.sqrt (x ^ 2 + y ^ 2),
        Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) + Real.pi,
        Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I) + Real.pi - θ, v) := rfl

/-- Inverse map `(ρ, δ, γ, v) ↦ (-ρ cos δ, -ρ sin δ, δ - γ, v)`. -/
noncomputable def polarToCartesian (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-q.1 * Real.cos q.2.1, -q.1 * Real.sin q.2.1, q.2.1 - q.2.2.1, q.2.2.2)

/-- Definitional unfolding of `polarToCartesian`. -/
theorem polarToCartesian_def (q : ℝ × ℝ × ℝ × ℝ) :
    polarToCartesian q =
      (-q.1 * Real.cos q.2.1, -q.1 * Real.sin q.2.1, q.2.1 - q.2.2.1, q.2.2.2) := rfl

/-- Evaluation of `polarToCartesian` on explicit coordinates. -/
@[simp]
theorem polarToCartesian_apply (ρ δ γ v : ℝ) :
    polarToCartesian (ρ, δ, γ, v) = (-ρ * Real.cos δ, -ρ * Real.sin δ, δ - γ, v) := rfl

private lemma complex_norm_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  have hz : (x : ℂ) + (y : ℂ) * Complex.I = ⟨x, y⟩ := by
    apply Complex.ext <;> simp
  rw [hz, Complex.norm_def, Complex.normSq_apply, sq, sq]

private lemma complex_add_mul_I_ne_zero {x y : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hnorm := complex_norm_add_mul_I x y
  rw [h, norm_zero] at hnorm
  exact (Real.sqrt_pos.mpr hxy).ne hnorm

/-- For `x^2 + y^2 > 0`, `cartesianToPolar (x, y, θ, v)` lies in `polarStateSpace` and satisfies
`δ ∈ (0, 2π]`. -/
theorem cartesianToPolar_mem_polarStateSpace {p : ℝ × ℝ × ℝ × ℝ}
    (hp : 0 < p.1 ^ 2 + p.2.1 ^ 2) :
    cartesianToPolar p ∈ polarStateSpace ∧
      (cartesianToPolar p).2.1 ∈ Set.Ioc 0 (2 * Real.pi) := by
  have harg := Complex.arg_mem_Ioc ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_polarStateSpace_iff, cartesianToPolar_def]
    exact Real.sqrt_pos.mpr hp
  · rw [cartesianToPolar_def]
    linarith [harg.1]
  · rw [cartesianToPolar_def]
    linarith [harg.2]

/-- `polarToCartesian` is a left inverse to `cartesianToPolar` whenever `x^2 + y^2 > 0`. -/
theorem polarToCartesian_cartesianToPolar {p : ℝ × ℝ × ℝ × ℝ} (hp : 0 < p.1 ^ 2 + p.2.1 ^ 2) :
    polarToCartesian (cartesianToPolar p) = p := by
  rcases p with ⟨x, y, θ, v⟩
  have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := complex_add_mul_I_ne_zero hp
  have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) :=
    complex_norm_add_mul_I x y
  have hcos : Real.cos (Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)) =
      x / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.cos_arg hne, hnorm]
    simp
  have hsin : Real.sin (Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)) =
      y / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.sin_arg, hnorm]
    simp
  have hρ_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  simp only [cartesianToPolar_apply, polarToCartesian_apply, Real.cos_add_pi, Real.sin_add_pi,
    hcos, hsin]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · field_simp [hρ_ne]
  · field_simp [hρ_ne]
  · ring

/-- On `polarStateSpace` with `δ ∈ (0, 2π]`, `cartesianToPolar` is a left inverse to
`polarToCartesian`. -/
theorem cartesianToPolar_polarToCartesian {q : ℝ × ℝ × ℝ × ℝ}
    (hρ : 0 < q.1) (hδ : q.2.1 ∈ Set.Ioc 0 (2 * Real.pi)) :
    cartesianToPolar (polarToCartesian q) = q := by
  rcases q with ⟨ρ, δ, γ, v⟩
  dsimp only at hρ hδ
  have hsq : (-ρ * Real.cos δ) ^ 2 + (-ρ * Real.sin δ) ^ 2 = ρ ^ 2 := by
    calc (-ρ * Real.cos δ) ^ 2 + (-ρ * Real.sin δ) ^ 2
        = ρ ^ 2 * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hsqrt : Real.sqrt ((-ρ * Real.cos δ) ^ 2 + (-ρ * Real.sin δ) ^ 2) = ρ := by
    rw [hsq, Real.sqrt_sq hρ.le]
  have hz : ((-ρ * Real.cos δ : ℝ) : ℂ) + ((-ρ * Real.sin δ : ℝ) : ℂ) * Complex.I =
      (ρ : ℂ) * (Complex.cos ((δ - Real.pi : ℝ) : ℂ) +
        Complex.sin ((δ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi, Real.sin_sub_pi]
    push_cast
    ring
  have harg : Complex.arg (((-ρ * Real.cos δ : ℝ) : ℂ) +
      ((-ρ * Real.sin δ : ℝ) : ℂ) * Complex.I) = δ - Real.pi := by
    rw [hz]
    exact Complex.arg_mul_cos_add_sin_mul_I hρ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  simp only [polarToCartesian_apply, cartesianToPolar_apply, hsqrt, harg]
  refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext (by ring) rfl))

end CoordinateTransform

/-! ### Forward ODE Solutions from `t₀` and Cartesian–Polar Equivalence -/

section ODEEquivalence

/-- A trajectory `x : ℝ → E` is a **forward ODE solution from `t₀`** of `x' = v t (x t)`
inside `Ω` starting at `x₀` if `x t₀ = x₀`, `x t ∈ Ω` for all `t ≥ t₀`, and
`HasDerivWithinAt x (v t (x t)) (Set.Ici t₀) t` for all `t ≥ t₀`. -/
def IsForwardODESolFrom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (Ω : Set E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ (∀ t ∈ Set.Ici t₀, x t ∈ Ω) ∧
    ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t (x t)) (Set.Ici t₀) t

/-- Definitional unfolding of `IsForwardODESolFrom`. -/
theorem isForwardODESolFrom_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (Ω : Set E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsForwardODESolFrom v Ω t₀ x₀ x =
      (x t₀ = x₀ ∧ (∀ t ∈ Set.Ici t₀, x t ∈ Ω) ∧
        ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t (x t)) (Set.Ici t₀) t) := rfl

/-- Characterization of `IsForwardODESolFrom`. -/
@[simp]
theorem isForwardODESolFrom_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {Ω : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsForwardODESolFrom v Ω t₀ x₀ x ↔
      x t₀ = x₀ ∧ (∀ t ∈ Set.Ici t₀, x t ∈ Ω) ∧
        ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (v t (x t)) (Set.Ici t₀) t := Iff.rfl

/-- Bridge from `IsForwardODESolFrom` for an autonomous vector field starting at `t₀` to
`ODE.IsGlobalForwardODESol` on `[0, ∞)` via time shift `s ↦ x (t₀ + s)`. -/
theorem isForwardODESolFrom_const_iff_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsForwardODESolFrom (fun _ ↦ v) Ω t₀ x₀ x ↔
      ODE.IsGlobalForwardODESol v Ω x₀ (fun s ↦ x (t₀ + s)) := by
  rw [isForwardODESolFrom_iff, ODE.isGlobalForwardODESol_iff]
  constructor
  · rintro ⟨hx₀, hmem, hderiv⟩
    refine ⟨by simpa using hx₀,
      fun s hs ↦ hmem (t₀ + s) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hs])),
      fun s hs ↦ ?_⟩
    have hmaps : Set.MapsTo (fun u : ℝ ↦ t₀ + u) (Set.Ici 0) (Set.Ici t₀) :=
      fun u hu ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hu])
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Set.Ici 0) s :=
      ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
    simpa only [Function.comp_def, one_smul] using
      (hderiv (t₀ + s) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hs]))).scomp s hlin hmaps
  · rintro ⟨hx₀, hmem, hderiv⟩
    refine ⟨by simpa using hx₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 := hmem (t - t₀) (sub_nonneg.mpr (Set.mem_Ici.mp ht))
      simpa [add_sub_cancel] using h1
    · have hmaps : Set.MapsTo (fun u : ℝ ↦ u - t₀) (Set.Ici t₀) (Set.Ici 0) :=
        fun u hu ↦ sub_nonneg.mpr (Set.mem_Ici.mp hu)
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ u - t₀) 1 (Set.Ici t₀) t :=
        ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
      have hc := (hderiv (t - t₀) (sub_nonneg.mpr (Set.mem_Ici.mp ht))).scomp t hlin hmaps
      simpa only [Function.comp_def, add_sub_cancel, one_smul] using hc

/-- At `t₀ = 0`, `IsForwardODESolFrom` for an autonomous vector field agrees with
`ODE.IsGlobalForwardODESol`. -/
theorem isForwardODESolFrom_const_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E} :
    IsForwardODESolFrom (fun _ ↦ v) Ω 0 x₀ x ↔ ODE.IsGlobalForwardODESol v Ω x₀ x := by
  simpa only [zero_add] using
    (isForwardODESolFrom_const_iff_shift (v := v) (Ω := Ω) (t₀ := 0) (x₀ := x₀) (x := x))

private lemma hasDerivWithinAt_prod_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {a : E} {b : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f (a, b) s t) :
    HasDerivWithinAt (fun u ↦ (f u).1) a s t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_prod_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {a : E} {b : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f (a, b) s t) :
    HasDerivWithinAt (fun u ↦ (f u).2) b s t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_quad {f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b c d : ℝ} {s : Set ℝ} {t : ℝ}
    (h₁ : HasDerivWithinAt f₁ a s t) (h₂ : HasDerivWithinAt f₂ b s t)
    (h₃ : HasDerivWithinAt f₃ c s t) (h₄ : HasDerivWithinAt f₄ d s t) :
    HasDerivWithinAt (fun u ↦ (f₁ u, f₂ u, f₃ u, f₄ u)) (a, b, c, d) s t :=
  HasDerivWithinAt.prodMk h₁ (HasDerivWithinAt.prodMk h₂ (HasDerivWithinAt.prodMk h₃ h₄))

/-- Every polar bicycle trajectory in `polarStateSpace` projects via `polarToCartesian` to a
Cartesian bicycle trajectory solving `(1)` (with `ϕ = arctan φ`). -/
theorem isForwardODESolFrom_cartesian_of_polar {L : ℝ} {a φ : ℝ → ℝ}
    {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom (fun t ↦ polarBicycleField L (a t) (φ t))
      polarStateSpace t₀ q₀ q) :
    IsForwardODESolFrom (fun t ↦ cartesianBicycleField L (a t) (φ t)) Set.univ
      t₀ (polarToCartesian q₀) (fun t ↦ polarToCartesian (q t)) := by
  refine ⟨hq.1 ▸ rfl, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  have hqt := hq.2.2 t ht
  change HasDerivWithinAt q (polarBicycleField L (a t) (φ t) (q t)) (Set.Ici t₀) t at hqt
  rw [polarBicycleField_def] at hqt
  have hρ := hasDerivWithinAt_prod_fst hqt
  have h2 := hasDerivWithinAt_prod_snd hqt
  have hδ := hasDerivWithinAt_prod_fst h2
  have h3 := hasDerivWithinAt_prod_snd h2
  have hγ := hasDerivWithinAt_prod_fst h3
  have hv := hasDerivWithinAt_prod_snd h3
  have hcos : HasDerivWithinAt (fun u ↦ Real.cos (q u).2.1)
      (-Real.sin (q t).2.1 * ((q t).2.2.2 / (q t).1 * Real.sin (q t).2.2.1)) (Set.Ici t₀) t :=
    hδ.cos
  have hsin : HasDerivWithinAt (fun u ↦ Real.sin (q u).2.1)
      (Real.cos (q t).2.1 * ((q t).2.2.2 / (q t).1 * Real.sin (q t).2.2.1)) (Set.Ici t₀) t :=
    hδ.sin
  have hx : HasDerivWithinAt (fun u ↦ -(q u).1 * Real.cos (q u).2.1)
      ((q t).2.2.2 * Real.cos ((q t).2.1 - (q t).2.2.1)) (Set.Ici t₀) t := by
    have hmul : HasDerivWithinAt (fun u ↦ -(q u).1 * Real.cos (q u).2.1)
        (-(-(q t).2.2.2 * Real.cos (q t).2.2.1) * Real.cos (q t).2.1 +
          -(q t).1 * (-Real.sin (q t).2.1 * ((q t).2.2.2 / (q t).1 * Real.sin (q t).2.2.1)))
        (Set.Ici t₀) t :=
      hρ.neg.mul hcos
    have hρne : (q t).1 ≠ 0 := (hq.2.1 t ht).ne'
    refine hmul.congr_deriv ?_
    rw [Real.cos_sub]
    field_simp [hρne]
  have hy : HasDerivWithinAt (fun u ↦ -(q u).1 * Real.sin (q u).2.1)
      ((q t).2.2.2 * Real.sin ((q t).2.1 - (q t).2.2.1)) (Set.Ici t₀) t := by
    have hmul : HasDerivWithinAt (fun u ↦ -(q u).1 * Real.sin (q u).2.1)
        (-(-(q t).2.2.2 * Real.cos (q t).2.2.1) * Real.sin (q t).2.1 +
          -(q t).1 * (Real.cos (q t).2.1 * ((q t).2.2.2 / (q t).1 * Real.sin (q t).2.2.1)))
        (Set.Ici t₀) t :=
      hρ.neg.mul hsin
    have hρne : (q t).1 ≠ 0 := (hq.2.1 t ht).ne'
    refine hmul.congr_deriv ?_
    rw [Real.sin_sub]
    field_simp [hρne]
    ring
  have hθ : HasDerivWithinAt (fun u ↦ (q u).2.1 - (q u).2.2.1)
      ((q t).2.2.2 / L * φ t) (Set.Ici t₀) t :=
    (hδ.sub hγ).congr_deriv (by ring)
  simpa only [polarToCartesian_def, cartesianBicycleField_def] using
    hasDerivWithinAt_quad hx hy hθ hv

/-- On the slit plane `ℂ \ (-∞, 0]`, every Cartesian bicycle trajectory solving `(1)` lifts via
`cartesianToPolar` to a polar bicycle trajectory solving `(2)` on `polarStateSpace`. -/
theorem isForwardODESolFrom_polar_of_cartesian_slitPlane {L : ℝ} {a φ : ℝ → ℝ}
    {t₀ : ℝ} {p₀ : ℝ × ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hp : IsForwardODESolFrom (fun t ↦ cartesianBicycleField L (a t) (φ t)) Set.univ t₀ p₀ p)
    (hslit : ∀ t ∈ Set.Ici t₀, ((p t).1 : ℂ) + ((p t).2.1 : ℂ) * Complex.I ∈ Complex.slitPlane) :
    IsForwardODESolFrom (fun t ↦ polarBicycleField L (a t) (φ t))
      polarStateSpace t₀ (cartesianToPolar p₀) (fun t ↦ cartesianToPolar (p t)) := by
  have hmem : ∀ t ∈ Set.Ici t₀, cartesianToPolar (p t) ∈ polarStateSpace := fun t ht ↦ by
    have hne : ((p t).1 : ℂ) + ((p t).2.1 : ℂ) * Complex.I ≠ 0 :=
      Complex.slitPlane_ne_zero (hslit t ht)
    have hpos : 0 < (p t).1 ^ 2 + (p t).2.1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : (p t).1 = 0 := by nlinarith [sq_nonneg (p t).1, sq_nonneg (p t).2.1]
      have hy0 : (p t).2.1 = 0 := by nlinarith [sq_nonneg (p t).1, sq_nonneg (p t).2.1]
      exact hne (by simp [hx0, hy0])
    exact (cartesianToPolar_mem_polarStateSpace hpos).1
  refine ⟨hp.1 ▸ rfl, hmem, fun t ht ↦ ?_⟩
  have hpt := hp.2.2 t ht
  change HasDerivWithinAt p (cartesianBicycleField L (a t) (φ t) (p t)) (Set.Ici t₀) t at hpt
  rw [cartesianBicycleField_def] at hpt
  have hx := hasDerivWithinAt_prod_fst hpt
  have h2 := hasDerivWithinAt_prod_snd hpt
  have hy := hasDerivWithinAt_prod_fst h2
  have h3 := hasDerivWithinAt_prod_snd h2
  have hθ := hasDerivWithinAt_prod_fst h3
  have hv := hasDerivWithinAt_prod_snd h3
  set r : ℝ := Real.sqrt ((p t).1 ^ 2 + (p t).2.1 ^ 2)
  have hρpos : 0 < r := hmem t ht
  have hsq_pos : 0 < (p t).1 ^ 2 + (p t).2.1 ^ 2 := Real.sqrt_pos.mp hρpos
  let z : ℝ → ℂ := fun u ↦ ((p u).1 : ℂ) + ((p u).2.1 : ℂ) * Complex.I
  let z' : ℂ := (((p t).2.2.2 * Real.cos (p t).2.2.1 : ℝ) : ℂ) +
    (((p t).2.2.2 * Real.sin (p t).2.2.1 : ℝ) : ℂ) * Complex.I
  have hz : HasDerivWithinAt z z' (Set.Ici t₀) t := by
    have h1 : HasDerivWithinAt (fun u ↦ ((p u).1 : ℂ))
        (((p t).2.2.2 * Real.cos (p t).2.2.1 : ℝ) : ℂ) (Set.Ici t₀) t :=
      hx.ofReal_comp
    have h2' : HasDerivWithinAt (fun u ↦ ((p u).2.1 : ℂ))
        (((p t).2.2.2 * Real.sin (p t).2.2.1 : ℝ) : ℂ) (Set.Ici t₀) t :=
      hy.ofReal_comp
    exact h1.add (h2'.mul_const Complex.I)
  have hlog : HasDerivWithinAt (fun u ↦ Complex.log (z u)) (z' / z t) (Set.Ici t₀) t :=
    hz.clog_real (hslit t ht)
  have harg_deriv : HasDerivWithinAt (fun u ↦ Complex.arg (z u)) (z' / z t).im (Set.Ici t₀) t := by
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hlog
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using him
  have hne : z t ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
  have hnorm : ‖z t‖ = r := complex_norm_add_mul_I (p t).1 (p t).2.1
  have hcos_arg : Real.cos (Complex.arg (z t)) = (p t).1 / r := by
    rw [Complex.cos_arg hne, hnorm]
    simp [z]
  have hsin_arg : Real.sin (Complex.arg (z t)) = (p t).2.1 / r := by
    rw [Complex.sin_arg, hnorm]
    simp [z]
  have hcos_δ : Real.cos (Complex.arg (z t) + Real.pi) = -((p t).1 / r) := by
    rw [Real.cos_add_pi, hcos_arg]
  have hsin_δ : Real.sin (Complex.arg (z t) + Real.pi) = -((p t).2.1 / r) := by
    rw [Real.sin_add_pi, hsin_arg]
  have hp1 : (p t).1 = -r * Real.cos (Complex.arg (z t) + Real.pi) := by
    rw [hcos_δ]
    field_simp [hρpos.ne']
  have hp2 : (p t).2.1 = -r * Real.sin (Complex.arg (z t) + Real.pi) := by
    rw [hsin_δ]
    field_simp [hρpos.ne']
  have hρ_deriv : HasDerivWithinAt (fun u ↦ Real.sqrt ((p u).1 ^ 2 + (p u).2.1 ^ 2))
      (-(p t).2.2.2 * Real.cos (Complex.arg (z t) + Real.pi - (p t).2.2.1)) (Set.Ici t₀) t := by
    have hsqd : HasDerivWithinAt (fun u ↦ (p u).1 ^ 2 + (p u).2.1 ^ 2)
        (2 * (p t).1 ^ (2 - 1) * ((p t).2.2.2 * Real.cos (p t).2.2.1) +
          2 * (p t).2.1 ^ (2 - 1) * ((p t).2.2.2 * Real.sin (p t).2.2.1)) (Set.Ici t₀) t :=
      (hx.pow 2).add (hy.pow 2)
    have hrt := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasDerivWithinAt t hsqd
    refine hrt.congr_deriv ?_
    change 1 / (2 * r) * (2 * (p t).1 ^ (2 - 1) * ((p t).2.2.2 * Real.cos (p t).2.2.1) +
        2 * (p t).2.1 ^ (2 - 1) * ((p t).2.2.2 * Real.sin (p t).2.2.1)) = _
    rw [hp1, hp2, Real.cos_sub]
    field_simp [hρpos.ne']
    ring
  have harg_im : (z' / z t).im = (p t).2.2.2 / r *
      Real.sin (Complex.arg (z t) + Real.pi - (p t).2.2.1) := by
    rw [Complex.div_im, Complex.normSq_apply]
    have hre_z : (z t).re = (p t).1 := by simp [z]
    have him_z : (z t).im = (p t).2.1 := by simp [z]
    have hre_z' : z'.re = (p t).2.2.2 * Real.cos (p t).2.2.1 := by
      simp only [z', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have him_z' : z'.im = (p t).2.2.2 * Real.sin (p t).2.2.1 := by
      simp only [z', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
    rw [hre_z, him_z, hre_z', him_z']
    have hns : (p t).1 * (p t).1 + (p t).2.1 * (p t).2.1 = r ^ 2 := by
      rw [Real.sq_sqrt hsq_pos.le, sq, sq]
    rw [hns, hp1, hp2, Real.sin_sub]
    field_simp [hρpos.ne']
    ring
  have hδ_deriv : HasDerivWithinAt (fun u ↦ Complex.arg (z u) + Real.pi)
      ((p t).2.2.2 / r * Real.sin (Complex.arg (z t) + Real.pi - (p t).2.2.1)) (Set.Ici t₀) t :=
    (harg_deriv.add_const Real.pi).congr_deriv harg_im
  have hγ_deriv : HasDerivWithinAt (fun u ↦ Complex.arg (z u) + Real.pi - (p u).2.2.1)
      ((p t).2.2.2 / r * Real.sin (Complex.arg (z t) + Real.pi - (p t).2.2.1) -
        (p t).2.2.2 / L * φ t) (Set.Ici t₀) t :=
    hδ_deriv.sub hθ
  simpa only [cartesianToPolar_def, polarBicycleField_def, z, r] using
    hasDerivWithinAt_quad hρ_deriv hδ_deriv hγ_deriv hv

end ODEEquivalence

end Papers.arxiv_2607_26442
