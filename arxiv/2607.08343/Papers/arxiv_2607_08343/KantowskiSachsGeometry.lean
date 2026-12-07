module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Alexandre Landry,
  "Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel F(T) Gravity",
  arXiv:2607.08343 (v2), https://arxiv.org/abs/2607.08343v2.
Original paper copyright (c) 2026 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_08343.TeleparallelGravity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kantowski--Sachs Coframe, Flat Spin Connection, and Torsion Scalar

This module formalizes Subsection 2.2 (Eqs. (1) and (10)–(14)) of `arXiv:2607.08343v2`,
constructing the anisotropic Kantowski--Sachs (KS) volume scale factor, diagonal coframe and
inverse coframe, compatible inertial spin connection (`δ = ±1`), explicit proof of spin-connection
flatness `R^a_{bμν}(ω) = 0`, directional Hubble rates, and the first-principles derivation of the
KS torsion scalar `T = 2 H₃ (H₃ + 2 H₂) - 2 / A₃²` from the tensorial contraction of
`ksSuperpotential` and `ksTorsion`.

## Main declarations

* `Papers.arxiv_2607_08343.ksVolume`: Kantowski--Sachs volume factor `V(t) = A₂(t) A₃(t)²`.
* `Papers.arxiv_2607_08343.ksCoframe`, `Papers.arxiv_2607_08343.ksInvCoframe`:
  Orthonormal KS coframe `diag(1, A₂(t), A₃(t), A₃(t) sin θ)` and its inverse coframe.
* `Papers.arxiv_2607_08343.ksSpinConn234`, `Papers.arxiv_2607_08343.ksSpinConn243`,
  `Papers.arxiv_2607_08343.ksSpinConn344`, `Papers.arxiv_2607_08343.ksSpinConn`,
  `Papers.arxiv_2607_08343.spinConnCurvature_ksSpinConn`: Compatible KS inertial spin
  connection and explicit proof of curvature flatness for `δ² = 1`.
* `Papers.arxiv_2607_08343.hubbleRate`: Directional Hubble expansion rate `H(t) = A'(t) / A(t)`.
* `Papers.arxiv_2607_08343.ksTorsion`, `Papers.arxiv_2607_08343.ksSuperpotential`,
  `Papers.arxiv_2607_08343.ksTorsionScalar`,
  `Papers.arxiv_2607_08343.torsionScalarContraction_ksCoframe`: KS torsion, superpotential,
  torsion scalar `T = 2 H₃ (H₃ + 2 H₂) - 2 / A₃²`, and derivation from `torsionScalarContraction`.

## Source correspondence

* Section 1 (Eq. (1)) & Section 2 (Subsection 2.2, Eqs. (10)--(14)):
  - Eq. (1) & Eq. (23): `ksVolume`, `hasDerivAt_ksVolume`, `hubbleRate_ksVolume`,
    `hasDerivAt_log_ksVolume`.
  - Eqs. (10)--(11) (`chaplygin_polytropic_KS_FTvarxiv.tex:357-364`): `ksCoframe`, `ksInvCoframe`,
    `det_ksCoframe`, `teleparallelActionIntegrand_ksCoframe`, `spacetimeMetric_ksCoframe`.
  - Eq. (12) (`chaplygin_polytropic_KS_FTvarxiv.tex:374-378`): `ksSpinConn234`, `ksSpinConn243`,
    `ksSpinConn344`, `ksSpinConn`, `ksSpinConnDeriv`, `spinConnCurvature_ksSpinConn`.
  - Eq. (13): `hubbleRate`.
  - Eq. (14) (`chaplygin_polytropic_KS_FTvarxiv.tex:392-395`): `ksTorsion`, `ksSuperpotential`,
    `ksTorsionScalar`, `ksTorsionScalar_eq_deriv`, `torsionScalarContraction_ksCoframe`.

## Formalization Notes

* **Contraction factor `-(1/2)` (Eq. (5) vs. Eq. (14))**: Because `teleparallelCoordSuperpotential`
  uses the unhalved Krššák--Saridakis normalization (`2 S_AP`) and Eq. (14) uses the positive
  torsion scalar convention `T = -T_cov` under `η_{ab} = diag(1, -1, -1, -1)`,
  `torsionScalarContraction_ksCoframe` establishes `-(1 / 2) * torsionScalarContraction =
  ksTorsionScalar`.
* **Spin-connection coordinate indexing (Eq. (12))**: `ksSpinConn` converts the 1-based spatial
  components `(2,3,4)` of Eq. (12) into 0-based `Fin 4` coordinate one-form components
  `(0=t, 1=r, 2=θ, 3=φ)` (`ksSpinConn_eq_components`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_08343

open Matrix

/-! ### Kantowski--Sachs Volume, Coframe, Inverse Coframe, and Metric -/

/-- The anisotropic Kantowski--Sachs volume scale factor `V(t) = A₂(t) A₃(t)²` formed from the
radial scale factor `A₂` and angular scale factor `A₃`. -/
def ksVolume (A₂ A₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  A₂ t * (A₃ t) ^ 2

/-- Definitional expansion of `ksVolume`. -/
theorem ksVolume_def (A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksVolume A₂ A₃ t = A₂ t * (A₃ t) ^ 2 := by rfl

/-- Evaluation of `ksVolume`. -/
@[simp, grind =]
theorem ksVolume_apply (A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksVolume A₂ A₃ t = A₂ t * (A₃ t) ^ 2 := by rfl

/-- The Kantowski--Sachs volume scale factor `V(t) = A₂(t) A₃(t)²` is strictly positive whenever
`A₂(t) > 0` and `A₃(t) ≠ 0`. -/
theorem ksVolume_pos {A₂ A₃ : ℝ → ℝ} {t : ℝ} (h₂ : 0 < A₂ t) (h₃ : A₃ t ≠ 0) :
    0 < ksVolume A₂ A₃ t := by
  rw [ksVolume_def]
  positivity

/-- The Kantowski--Sachs volume scale factor `V(t) = A₂(t) A₃(t)²` is nonzero whenever both
scale factors `A₂(t)` and `A₃(t)` are nonzero. -/
theorem ksVolume_ne_zero {A₂ A₃ : ℝ → ℝ} {t : ℝ} (h₂ : A₂ t ≠ 0) (h₃ : A₃ t ≠ 0) :
    ksVolume A₂ A₃ t ≠ 0 := by
  rw [ksVolume_def]
  positivity

/-- The orthonormal Kantowski--Sachs coframe matrix
`h^a_μ = diag(1, A₂(t), A₃(t), A₃(t) sin θ)` in cosmic-time coordinates `(t, r, θ, φ)`. -/
noncomputable def ksCoframe (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, A₂ t, A₃ t, A₃ t * Real.sin θ]

/-- Definitional expansion of `ksCoframe`. -/
theorem ksCoframe_def (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) :
    ksCoframe A₂ A₃ t θ = Matrix.diagonal ![1, A₂ t, A₃ t, A₃ t * Real.sin θ] := by rfl

/-- Inverse orthonormal Kantowski--Sachs coframe
`h_a^μ = diag(1, A₂(t)⁻¹, A₃(t)⁻¹, (A₃(t) sin θ)⁻¹)` in cosmic-time coordinates `(t, r, θ, φ)`. -/
noncomputable def ksInvCoframe (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, (A₂ t)⁻¹, (A₃ t)⁻¹, (A₃ t * Real.sin θ)⁻¹]

/-- Definitional expansion of `ksInvCoframe`. -/
theorem ksInvCoframe_def (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) :
    ksInvCoframe A₂ A₃ t θ = Matrix.diagonal ![1, (A₂ t)⁻¹, (A₃ t)⁻¹, (A₃ t * Real.sin θ)⁻¹] := by
  rfl

/-- The determinant of the Kantowski--Sachs coframe matrix is
`V(t) sin θ = A₂(t) A₃(t)² sin θ`. -/
theorem det_ksCoframe (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) :
    Matrix.det (ksCoframe A₂ A₃ t θ) = ksVolume A₂ A₃ t * Real.sin θ := by
  rw [ksCoframe_def, Matrix.det_diagonal, Fin.prod_univ_four, ksVolume_def]
  change 1 * A₂ t * A₃ t * (A₃ t * Real.sin θ) = A₂ t * A₃ t ^ 2 * Real.sin θ
  ring

/-- The teleparallel action integrand evaluated on the Kantowski--Sachs coframe determinant
`h = det(ksCoframe) = V(t) sin θ`. -/
theorem teleparallelActionIntegrand_ksCoframe (κ : ℝ) (F : ℝ → ℝ) (A₂ A₃ : ℝ → ℝ)
    (t θ T Lm : ℝ) :
    teleparallelActionIntegrand κ F (Matrix.det (ksCoframe A₂ A₃ t θ)) T Lm =
      ksVolume A₂ A₃ t * Real.sin θ * (F T / (2 * κ) + Lm) := by
  rw [teleparallelActionIntegrand_def, det_ksCoframe]

/-- The spacetime metric generated by the Kantowski--Sachs coframe is the diagonal metric
`diag(1, -A₂(t)², -A₃(t)², -A₃(t)² sin² θ)` corresponding to the line element
`ds² = dt² - A₂(t)² dr² - A₃(t)² (dθ² + sin² θ dφ²)`. -/
theorem spacetimeMetric_ksCoframe (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) :
    spacetimeMetric (ksCoframe A₂ A₃ t θ) =
      Matrix.diagonal ![1, -(A₂ t) ^ 2, -(A₃ t) ^ 2, -(A₃ t) ^ 2 * (Real.sin θ) ^ 2] := by
  rw [ksCoframe_def, spacetimeMetric_diagonal]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

/-- Inverse spacetime metric `g^{μν}` induced by the inverse Kantowski--Sachs coframe
`ksInvCoframe A₂ A₃ t θ`. -/
theorem inverseSpacetimeMetric_ksInvCoframe (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) :
    inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) =
      Matrix.diagonal ![1, -((A₂ t)⁻¹) ^ 2, -((A₃ t)⁻¹) ^ 2, -((A₃ t * Real.sin θ)⁻¹) ^ 2] := by
  rw [ksInvCoframe_def, inverseSpacetimeMetric_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Left-right inverse identity `ksCoframe * ksInvCoframe = 1` away from coordinate singularities
(`A₂ t ≠ 0`, `A₃ t ≠ 0`, `sin θ ≠ 0`). -/
theorem ksCoframe_mul_ksInvCoframe {A₂ A₃ : ℝ → ℝ} {t θ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) :
    ksCoframe A₂ A₃ t θ * ksInvCoframe A₂ A₃ t θ = 1 := by
  rw [ksCoframe_def, ksInvCoframe_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i
  · simp
  · simp [hA₂]
  · simp [hA₃]
  · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact mul_inv_cancel₀ (mul_ne_zero hA₃ hsin)

/-- Right-left inverse identity `ksInvCoframe * ksCoframe = 1` away from coordinate
singularities. -/
theorem ksInvCoframe_mul_ksCoframe {A₂ A₃ : ℝ → ℝ} {t θ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) :
    ksInvCoframe A₂ A₃ t θ * ksCoframe A₂ A₃ t θ = 1 := by
  rw [ksInvCoframe_def, ksCoframe_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i
  · simp
  · simp [hA₂]
  · simp [hA₃]
  · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact inv_mul_cancel₀ (mul_ne_zero hA₃ hsin)

/-! ### Coframe Partial Derivatives and Flat Kantowski--Sachs Spin Connection -/

/-- Partial derivatives `∂_μ h^a_ν` of the Kantowski--Sachs coframe `ksCoframe A₂ A₃ t θ`. -/
noncomputable def ksCoframeDeriv (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) (a μ ν : Fin 4) : ℝ :=
  match a, μ, ν with
  | 1, 0, 1 => deriv A₂ t
  | 2, 0, 2 => deriv A₃ t
  | 3, 0, 3 => deriv A₃ t * Real.sin θ
  | 3, 2, 3 => A₃ t * Real.cos θ
  | _, _, _ => 0

/-- Definitional expansion of `ksCoframeDeriv`. -/
theorem ksCoframeDeriv_def (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) (a μ ν : Fin 4) :
    ksCoframeDeriv A₂ A₃ t θ a μ ν =
      match a, μ, ν with
      | 1, 0, 1 => deriv A₂ t
      | 2, 0, 2 => deriv A₃ t
      | 3, 0, 3 => deriv A₃ t * Real.sin θ
      | 3, 2, 3 => A₃ t * Real.cos θ
      | _, _, _ => 0 := by rfl

/-- The `μ = 0` slice of `ksCoframeDeriv` equals the pointwise time derivative of `ksCoframe`. -/
theorem ksCoframeDeriv_time_eq_deriv (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) (a ν : Fin 4) :
    ksCoframeDeriv A₂ A₃ t θ a 0 ν = deriv (fun s ↦ ksCoframe A₂ A₃ s θ a ν) t := by
  fin_cases a <;> fin_cases ν <;> simp [ksCoframeDeriv_def, ksCoframe_def]

/-- The `μ = 2` slice of `ksCoframeDeriv` equals the pointwise polar-angle derivative of
`ksCoframe`. -/
theorem ksCoframeDeriv_theta_eq_deriv (A₂ A₃ : ℝ → ℝ) (t θ : ℝ) (a ν : Fin 4) :
    ksCoframeDeriv A₂ A₃ t θ a 2 ν = deriv (fun φ ↦ ksCoframe A₂ A₃ t φ a ν) θ := by
  fin_cases a <;> fin_cases ν <;> simp [ksCoframeDeriv_def, ksCoframe_def]

/-- The angular spin connection component `ω^2_{34} = δ` of the compatible Kantowski--Sachs
inertial spin connection in orthonormal components, where `δ = ±1`. -/
def ksSpinConn234 (δ : ℝ) : ℝ := δ

/-- Definitional expansion of `ksSpinConn234`. -/
theorem ksSpinConn234_def (δ : ℝ) : ksSpinConn234 δ = δ := by rfl

/-- The angular spin connection component `ω^2_{43} = -δ` of the compatible Kantowski--Sachs
inertial spin connection in orthonormal components. -/
def ksSpinConn243 (δ : ℝ) : ℝ := -δ

/-- Definitional expansion of `ksSpinConn243`. -/
theorem ksSpinConn243_def (δ : ℝ) : ksSpinConn243 δ = -δ := by rfl

/-- The spherical spin connection component `ω^3_{44} = -cos θ / (A₃(t) sin θ)` of the compatible
Kantowski--Sachs inertial spin connection in orthonormal components. -/
noncomputable def ksSpinConn344 (A₃ : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  -Real.cos θ / (A₃ t * Real.sin θ)

/-- Definitional expansion of `ksSpinConn344`. -/
theorem ksSpinConn344_def (A₃ : ℝ → ℝ) (t θ : ℝ) :
    ksSpinConn344 A₃ t θ = -Real.cos θ / (A₃ t * Real.sin θ) := by rfl

/-- The angular spin connection components `ω^2_{34}` and `ω^2_{43}` are opposite in sign and sum
to zero. -/
@[simp]
theorem ksSpinConn234_add_ksSpinConn243 (δ : ℝ) :
    ksSpinConn234 δ + ksSpinConn243 δ = 0 := by
  simp [ksSpinConn234_def, ksSpinConn243_def]

/-- Full coordinate-one-form compatible Kantowski--Sachs inertial spin connection `ω^a_{b μ}`
in `(0=t, 1=r, 2=θ, 3=φ)`, constructed from Eq. (12) via `ω^a_{b μ} = ∑_c h^c_μ ω^a_{b c}`:
`ω^1_{2 3} = δ sin θ`, `ω^1_{3 2} = -δ`, `ω^2_{3 3} = -cos θ`, with spatial antisymmetry
`ω^b_{a μ} = -ω^a_{b μ}`. -/
noncomputable def ksSpinConn (δ θ : ℝ) (a b μ : Fin 4) : ℝ :=
  match a, b, μ with
  | 1, 2, 3 => δ * Real.sin θ
  | 2, 1, 3 => -δ * Real.sin θ
  | 1, 3, 2 => -δ
  | 3, 1, 2 => δ
  | 2, 3, 3 => -Real.cos θ
  | 3, 2, 3 => Real.cos θ
  | _, _, _ => 0

/-- Definitional expansion of `ksSpinConn`. -/
theorem ksSpinConn_def (δ θ : ℝ) (a b μ : Fin 4) :
    ksSpinConn δ θ a b μ =
      match a, b, μ with
      | 1, 2, 3 => δ * Real.sin θ
      | 2, 1, 3 => -δ * Real.sin θ
      | 1, 3, 2 => -δ
      | 3, 1, 2 => δ
      | 2, 3, 3 => -Real.cos θ
      | 3, 2, 3 => Real.cos θ
      | _, _, _ => 0 := by rfl

/-- Metric compatibility of the Kantowski--Sachs inertial spin connection:
`η_{aa} ω^a_{b μ} + η_{bb} ω^b_{a μ} = 0` for all indices `a, b, μ : Fin 4`. -/
theorem ksSpinConn_metric_compatible (δ θ : ℝ) (a b μ : Fin 4) :
    etaMatrix a a * ksSpinConn δ θ a b μ + etaMatrix b b * ksSpinConn δ θ b a μ = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases μ <;>
    simp [ksSpinConn_def, etaMatrix_def]

/-- Compatibility between the full one-form spin connection `ksSpinConn` and the orthonormal
components `ksSpinConn234`, `ksSpinConn243`, and `ksSpinConn344` of Eq. (12). -/
theorem ksSpinConn_eq_components (A₃ : ℝ → ℝ) (t θ δ : ℝ) (hsin : Real.sin θ ≠ 0) :
    ksSpinConn δ θ 1 2 3 / Real.sin θ = ksSpinConn234 δ ∧
      ksSpinConn δ θ 1 3 2 = ksSpinConn243 δ ∧
      ksSpinConn δ θ 2 3 3 / (A₃ t * Real.sin θ) = ksSpinConn344 A₃ t θ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ksSpinConn_def, ksSpinConn234_def, hsin]
  · simp [ksSpinConn_def, ksSpinConn243_def]
  · simp [ksSpinConn_def, ksSpinConn344_def]

/-- Partial derivatives `∂_μ ω^a_{b ν}` of the compatible Kantowski--Sachs spin connection
`ksSpinConn δ θ`. -/
noncomputable def ksSpinConnDeriv (δ θ : ℝ) (a b μ ν : Fin 4) : ℝ :=
  match a, b, μ, ν with
  | 1, 2, 2, 3 => δ * Real.cos θ
  | 2, 1, 2, 3 => -δ * Real.cos θ
  | 2, 3, 2, 3 => Real.sin θ
  | 3, 2, 2, 3 => -Real.sin θ
  | _, _, _, _ => 0

/-- Definitional expansion of `ksSpinConnDeriv`. -/
theorem ksSpinConnDeriv_def (δ θ : ℝ) (a b μ ν : Fin 4) :
    ksSpinConnDeriv δ θ a b μ ν =
      match a, b, μ, ν with
      | 1, 2, 2, 3 => δ * Real.cos θ
      | 2, 1, 2, 3 => -δ * Real.cos θ
      | 2, 3, 2, 3 => Real.sin θ
      | 3, 2, 2, 3 => -Real.sin θ
      | _, _, _, _ => 0 := by rfl

/-- The `μ = 2` slice of `ksSpinConnDeriv` equals the pointwise `θ`-derivative of `ksSpinConn`. -/
theorem ksSpinConnDeriv_theta_eq_deriv (δ θ : ℝ) (a b ν : Fin 4) :
    ksSpinConnDeriv δ θ a b 2 ν = deriv (fun φ ↦ ksSpinConn δ φ a b ν) θ := by
  fin_cases a <;> fin_cases b <;> fin_cases ν <;> simp [ksSpinConnDeriv_def, ksSpinConn_def]

/-- Helper lemma proving flatness of `ksSpinConn` on the nontrivial `(μ, ν) = (2, 3)` slice. -/
private theorem spinConnCurvature_ksSpinConn_23 {δ : ℝ} (hδ : δ ^ 2 = 1) (θ : ℝ) (a b : Fin 4) :
    spinConnCurvature (ksSpinConnDeriv δ θ) (ksSpinConn δ θ) a b 2 3 = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp only [spinConnCurvature_def, ksSpinConnDeriv_def, ksSpinConn_def, Fin.sum_univ_four,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mul_zero, zero_mul, sub_self,
      add_zero, zero_add, neg_mul, mul_neg, sub_zero, neg_zero]
  all_goals first
    | (ring; done)
    | (ring_nf; rw [hδ]; ring)

/-- Helper lemma proving `ksSpinConn` curvature vanishes on `(0, ν)`. -/
private theorem spinConnCurvature_ksSpinConn_0 (δ θ : ℝ) (a b ν : Fin 4) :
    spinConnCurvature (ksSpinConnDeriv δ θ) (ksSpinConn δ θ) a b 0 ν = 0 := by
  have h1 : ∀ c, ksSpinConn δ θ a c 0 = 0 ∧ ksSpinConn δ θ c b 0 = 0 := by
    fin_cases a <;> fin_cases b <;> intro c <;> fin_cases c <;> simp [ksSpinConn_def]
  have hd1 : ksSpinConnDeriv δ θ a b 0 ν = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases ν <;> simp [ksSpinConnDeriv_def]
  have hd2 : ksSpinConnDeriv δ θ a b ν 0 = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases ν <;> simp [ksSpinConnDeriv_def]
  rw [spinConnCurvature_def, hd1, hd2, sub_self, zero_add]
  exact Finset.sum_eq_zero fun c _ ↦ by
    rw [(h1 c).1, (h1 c).2, zero_mul, mul_zero, sub_self]

/-- Helper lemma proving `ksSpinConn` curvature vanishes on `(1, ν)`. -/
private theorem spinConnCurvature_ksSpinConn_1 (δ θ : ℝ) (a b ν : Fin 4) :
    spinConnCurvature (ksSpinConnDeriv δ θ) (ksSpinConn δ θ) a b 1 ν = 0 := by
  have h1 : ∀ c, ksSpinConn δ θ a c 1 = 0 ∧ ksSpinConn δ θ c b 1 = 0 := by
    fin_cases a <;> fin_cases b <;> intro c <;> fin_cases c <;> simp [ksSpinConn_def]
  have hd1 : ksSpinConnDeriv δ θ a b 1 ν = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases ν <;> simp [ksSpinConnDeriv_def]
  have hd2 : ksSpinConnDeriv δ θ a b ν 1 = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases ν <;> simp [ksSpinConnDeriv_def]
  rw [spinConnCurvature_def, hd1, hd2, sub_self, zero_add]
  exact Finset.sum_eq_zero fun c _ ↦ by
    rw [(h1 c).1, (h1 c).2, zero_mul, mul_zero, sub_self]

/-- Curvature flatness of the compatible Kantowski--Sachs inertial spin connection: whenever
`δ² = 1` (`δ = ±1`), `spinConnCurvature (ksSpinConnDeriv δ θ) (ksSpinConn δ θ) a b μ ν = 0` for
all indices `a, b, μ, ν : Fin 4`. -/
theorem spinConnCurvature_ksSpinConn {δ : ℝ} (hδ : δ ^ 2 = 1) (θ : ℝ) (a b μ ν : Fin 4) :
    spinConnCurvature (ksSpinConnDeriv δ θ) (ksSpinConn δ θ) a b μ ν = 0 := by
  fin_cases μ <;> fin_cases ν <;> dsimp
  · exact spinConnCurvature_ksSpinConn_0 δ θ a b 0
  · exact spinConnCurvature_ksSpinConn_0 δ θ a b 1
  · exact spinConnCurvature_ksSpinConn_0 δ θ a b 2
  · exact spinConnCurvature_ksSpinConn_0 δ θ a b 3
  · exact spinConnCurvature_ksSpinConn_1 δ θ a b 0
  · exact spinConnCurvature_ksSpinConn_1 δ θ a b 1
  · exact spinConnCurvature_ksSpinConn_1 δ θ a b 2
  · exact spinConnCurvature_ksSpinConn_1 δ θ a b 3
  · rw [spinConnCurvature_swap, spinConnCurvature_ksSpinConn_0 δ θ a b 2, neg_zero]
  · rw [spinConnCurvature_swap, spinConnCurvature_ksSpinConn_1 δ θ a b 2, neg_zero]
  · exact spinConnCurvature_self _ _ a b 2
  · exact spinConnCurvature_ksSpinConn_23 hδ θ a b
  · rw [spinConnCurvature_swap, spinConnCurvature_ksSpinConn_0 δ θ a b 3, neg_zero]
  · rw [spinConnCurvature_swap, spinConnCurvature_ksSpinConn_1 δ θ a b 3, neg_zero]
  · rw [spinConnCurvature_swap, spinConnCurvature_ksSpinConn_23 hδ θ a b, neg_zero]
  · exact spinConnCurvature_self _ _ a b 3

/-! ### Directional Hubble Rates, Torsion Tensor, Superpotential, and Torsion Scalar -/

/-- The directional Hubble expansion rate `H(t) = A'(t) / A(t)` associated with a scale factor
`A : ℝ → ℝ`. -/
noncomputable def hubbleRate (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv A t / A t

/-- Definitional expansion of `hubbleRate`. -/
theorem hubbleRate_def (A : ℝ → ℝ) (t : ℝ) :
    hubbleRate A t = deriv A t / A t := by rfl

/-- Evaluation of `hubbleRate`. -/
@[simp, grind =]
theorem hubbleRate_apply (A : ℝ → ℝ) (t : ℝ) :
    hubbleRate A t = deriv A t / A t := by rfl

/-- The time derivative of the Kantowski--Sachs volume factor `V(t) = A₂(t) A₃(t)²` is
`V'(t) = A₂'(t) A₃(t)² + 2 A₂(t) A₃(t) A₃'(t)`. -/
theorem hasDerivAt_ksVolume {A₂ A₃ : ℝ → ℝ} {t : ℝ}
    (h₂ : DifferentiableAt ℝ A₂ t) (h₃ : DifferentiableAt ℝ A₃ t) :
    HasDerivAt (ksVolume A₂ A₃)
      (deriv A₂ t * (A₃ t) ^ 2 + 2 * A₂ t * A₃ t * deriv A₃ t) t := by
  have hV : ksVolume A₂ A₃ = fun s ↦ A₂ s * (A₃ s) ^ 2 := rfl
  rw [hV]
  convert h₂.hasDerivAt.mul (h₃.hasDerivAt.pow 2) using 1
  simp only [Pi.pow_apply]
  ring

/-- Formula for `deriv (ksVolume A₂ A₃) t` when `A₂` and `A₃` are differentiable at `t`. -/
theorem deriv_ksVolume {A₂ A₃ : ℝ → ℝ} {t : ℝ}
    (h₂ : DifferentiableAt ℝ A₂ t) (h₃ : DifferentiableAt ℝ A₃ t) :
    deriv (ksVolume A₂ A₃) t =
      deriv A₂ t * (A₃ t) ^ 2 + 2 * A₂ t * A₃ t * deriv A₃ t :=
  (hasDerivAt_ksVolume h₂ h₃).deriv

/-- The logarithmic expansion rate `V'(t) / V(t)` of the Kantowski--Sachs volume factor decomposes
as `H₂(t) + 2 H₃(t)`. -/
theorem hubbleRate_ksVolume {A₂ A₃ : ℝ → ℝ} {t : ℝ}
    (h₂ : DifferentiableAt ℝ A₂ t) (h₃ : DifferentiableAt ℝ A₃ t)
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) :
    hubbleRate (ksVolume A₂ A₃) t = hubbleRate A₂ t + 2 * hubbleRate A₃ t := by
  rw [hubbleRate_def, hubbleRate_def, hubbleRate_def, deriv_ksVolume h₂ h₃, ksVolume_def]
  field_simp

/-- The derivative of `ln V(t)` with respect to cosmic time `t` is `H₂(t) + 2 H₃(t)`. -/
theorem hasDerivAt_log_ksVolume {A₂ A₃ : ℝ → ℝ} {t : ℝ}
    (h₂ : DifferentiableAt ℝ A₂ t) (h₃ : DifferentiableAt ℝ A₃ t)
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (ksVolume A₂ A₃ s))
      (hubbleRate A₂ t + 2 * hubbleRate A₃ t) t := by
  have hlog := (hasDerivAt_ksVolume h₂ h₃).log (ksVolume_ne_zero hA₂ hA₃)
  convert hlog using 1
  rw [← hubbleRate_ksVolume h₂ h₃ hA₂ hA₃, hubbleRate_def, deriv_ksVolume h₂ h₃]

/-- Explicit torsion tensor `T^a_{μν}` computed from the Kantowski--Sachs coframe `ksCoframe`, its
partial derivatives `ksCoframeDeriv`, and the flat inertial spin connection `ksSpinConn`. -/
noncomputable def ksTorsion (A₂ A₃ : ℝ → ℝ) (δ t θ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  torsionTensor (ksCoframeDeriv A₂ A₃ t θ) (ksSpinConn δ θ) (ksCoframe A₂ A₃ t θ)

/-- Explicit teleparallel superpotential `S_a^{μν}` computed from the Kantowski--Sachs coframe
`ksCoframe`, inverse coframe `ksInvCoframe`, and torsion tensor `ksTorsion`. -/
noncomputable def ksSuperpotential (A₂ A₃ : ℝ → ℝ) (δ t θ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  teleparallelSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
    (ksTorsion A₂ A₃ δ t θ)

/-- Component evaluation of `ksTorsion` on all `(a, μ, ν) : Fin 4`. -/
theorem ksTorsion_formula (A₂ A₃ : ℝ → ℝ) (δ t θ : ℝ) (a μ ν : Fin 4) :
    ksTorsion A₂ A₃ δ t θ a μ ν =
      match a, μ, ν with
      | 1, 0, 1 => deriv A₂ t
      | 1, 1, 0 => -deriv A₂ t
      | 2, 0, 2 => deriv A₃ t
      | 2, 2, 0 => -deriv A₃ t
      | 3, 0, 3 => deriv A₃ t * Real.sin θ
      | 3, 3, 0 => -(deriv A₃ t * Real.sin θ)
      | 1, 2, 3 => -2 * δ * A₃ t * Real.sin θ
      | 1, 3, 2 => 2 * δ * A₃ t * Real.sin θ
      | 2, 1, 3 => δ * A₂ t * Real.sin θ
      | 2, 3, 1 => -(δ * A₂ t * Real.sin θ)
      | 3, 1, 2 => -(δ * A₂ t)
      | 3, 2, 1 => δ * A₂ t
      | _, _, _ => 0 := by
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [ksTorsion, torsionTensor_def, ksCoframeDeriv_def, ksSpinConn_def, ksCoframe_def,
      Fin.sum_univ_four] <;>
    ring

/-- Helper formula for `torsionCoord` on `ksTorsion`. -/
private theorem ksTorsionCoord_eq (A₂ A₃ : ℝ → ℝ) (t θ δ : ℝ) (ρ μ ν : Fin 4) :
    torsionCoord (ksInvCoframe A₂ A₃ t θ) (ksTorsion A₂ A₃ δ t θ) ρ μ ν =
      ksInvCoframe A₂ A₃ t θ ρ ρ * ksTorsion A₂ A₃ δ t θ ρ μ ν := by
  rw [torsionCoord_def, Fin.sum_univ_four, ksInvCoframe_def]
  fin_cases ρ <;>
    simp [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]

/-- The coordinate torsion trace vector `T_μ = ∑_α T^α_{μα}` on the Kantowski--Sachs CSC branch
equals `![H₂ + 2 H₃, 0, 0, 0]` away from coordinate singularities (`A₂, A₃, sin θ ≠ 0`). -/
theorem torsionTraceVec_ksCoframe {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (μ : Fin 4) :
    torsionTraceVec (ksInvCoframe A₂ A₃ t θ) (ksTorsion A₂ A₃ δ t θ) μ =
      if μ = 0 then hubbleRate A₂ t + 2 * hubbleRate A₃ t else 0 := by
  simp_rw [torsionTraceVec_def, ksTorsionCoord_eq, Fin.sum_univ_four, ksInvCoframe_def,
    ksTorsion_formula, hubbleRate_def]
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, ↓reduceIte]
    field_simp [hA₂, hA₃, hsin, h4]
    ring
  · simp
  · simp
  · simp

/-- Helper formula for `torsionLower` on `ksCoframe` and `ksTorsion`. -/
private theorem ksTorsionLower_eq {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (ρ μ ν : Fin 4) :
    torsionLower (spacetimeMetric (ksCoframe A₂ A₃ t θ)) (ksInvCoframe A₂ A₃ t θ)
        (ksTorsion A₂ A₃ δ t θ) ρ μ ν =
      etaMatrix ρ ρ * ksCoframe A₂ A₃ t θ ρ ρ * ksTorsion A₂ A₃ δ t θ ρ μ ν := by
  rw [torsionLower_def, spacetimeMetric_ksCoframe]
  simp_rw [ksTorsionCoord_eq]
  rw [Finset.sum_eq_single ρ (fun σ _ hσ ↦ by
    rw [Matrix.diagonal_apply_ne _ hσ.symm, zero_mul]) (by simp)]
  have hρ :
      Matrix.diagonal ![1, -(A₂ t) ^ 2, -(A₃ t) ^ 2, -(A₃ t) ^ 2 * Real.sin θ ^ 2] ρ ρ *
          ksInvCoframe A₂ A₃ t θ ρ ρ =
        etaMatrix ρ ρ * ksCoframe A₂ A₃ t θ ρ ρ := by
    fin_cases ρ
    · simp [ksCoframe_def, ksInvCoframe_def, etaMatrix_def]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, ksInvCoframe_def, etaMatrix_def, ksCoframe_def]
      field_simp [hA₂]
    · simp only [Fin.reduceFinMk, Matrix.diagonal_apply_eq, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ksInvCoframe_def, etaMatrix_def, ksCoframe_def]
      field_simp [hA₃]
    · have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
      simp only [Fin.reduceFinMk, Matrix.diagonal_apply_eq, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, ksInvCoframe_def, etaMatrix_def, ksCoframe_def]
      field_simp [hA₃, hsin, h4]
  rw [← mul_assoc, hρ]

/-- Case-splitting principle for `Fin 4` producing literal `0, 1, 2, 3` numerals so pattern matches
reduce definitionally. -/
private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Helper expansion for `teleparallelCoordSuperpotential` on the Kantowski--Sachs CSC branch. -/
private theorem ksCoordSuperpotential_expanded {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (ρ μ ν : Fin 4) :
    teleparallelCoordSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
        (ksTorsion A₂ A₃ δ t θ) ρ μ ν =
      (1 / 2 : ℝ) *
        ((match μ with
            | 0 => 1
            | 1 => -((A₂ t) ^ 2)⁻¹
            | 2 => -((A₃ t) ^ 2)⁻¹
            | 3 => -((A₃ t * Real.sin θ) ^ 2)⁻¹) *
          (match ν with
            | 0 => 1
            | 1 => -((A₂ t) ^ 2)⁻¹
            | 2 => -((A₃ t) ^ 2)⁻¹
            | 3 => -((A₃ t * Real.sin θ) ^ 2)⁻¹) *
          ((match ν with | 0 => 1 | _ => -1) *
            (match ν with
              | 0 => 1 | 1 => A₂ t | 2 => A₃ t | 3 => A₃ t * Real.sin θ) *
            (match ν, μ, ρ with
              | 1, 0, 1 => deriv A₂ t | 1, 1, 0 => -deriv A₂ t
              | 2, 0, 2 => deriv A₃ t | 2, 2, 0 => -deriv A₃ t
              | 3, 0, 3 => deriv A₃ t * Real.sin θ
              | 3, 3, 0 => -(deriv A₃ t * Real.sin θ)
              | 1, 2, 3 => -2 * δ * A₃ t * Real.sin θ
              | 1, 3, 2 => 2 * δ * A₃ t * Real.sin θ
              | 2, 1, 3 => δ * A₂ t * Real.sin θ
              | 2, 3, 1 => -(δ * A₂ t * Real.sin θ)
              | 3, 1, 2 => -(δ * A₂ t) | 3, 2, 1 => δ * A₂ t | _, _, _ => 0) -
            (match μ with | 0 => 1 | _ => -1) *
            (match μ with
              | 0 => 1 | 1 => A₂ t | 2 => A₃ t | 3 => A₃ t * Real.sin θ) *
            (match μ, ν, ρ with
              | 1, 0, 1 => deriv A₂ t | 1, 1, 0 => -deriv A₂ t
              | 2, 0, 2 => deriv A₃ t | 2, 2, 0 => -deriv A₃ t
              | 3, 0, 3 => deriv A₃ t * Real.sin θ
              | 3, 3, 0 => -(deriv A₃ t * Real.sin θ)
              | 1, 2, 3 => -2 * δ * A₃ t * Real.sin θ
              | 1, 3, 2 => 2 * δ * A₃ t * Real.sin θ
              | 2, 1, 3 => δ * A₂ t * Real.sin θ
              | 2, 3, 1 => -(δ * A₂ t * Real.sin θ)
              | 3, 1, 2 => -(δ * A₂ t) | 3, 2, 1 => δ * A₂ t | _, _, _ => 0) +
            (match ρ with | 0 => 1 | _ => -1) *
            (match ρ with
              | 0 => 1 | 1 => A₂ t | 2 => A₃ t | 3 => A₃ t * Real.sin θ) *
            (match ρ, μ, ν with
              | 1, 0, 1 => deriv A₂ t | 1, 1, 0 => -deriv A₂ t
              | 2, 0, 2 => deriv A₃ t | 2, 2, 0 => -deriv A₃ t
              | 3, 0, 3 => deriv A₃ t * Real.sin θ
              | 3, 3, 0 => -(deriv A₃ t * Real.sin θ)
              | 1, 2, 3 => -2 * δ * A₃ t * Real.sin θ
              | 1, 3, 2 => 2 * δ * A₃ t * Real.sin θ
              | 2, 1, 3 => δ * A₂ t * Real.sin θ
              | 2, 3, 1 => -(δ * A₂ t * Real.sin θ)
              | 3, 1, 2 => -(δ * A₂ t) | 3, 2, 1 => δ * A₂ t | _, _, _ => 0))) +
        (match μ, ρ with
          | 0, 0 => match ν with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | 1, 1 => match ν with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | 2, 2 => match ν with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | 3, 3 => match ν with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | _, _ => 0) -
        (match ν, ρ with
          | 0, 0 => match μ with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | 1, 1 => match μ with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | 2, 2 => match μ with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | 3, 3 => match μ with | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t | _ => 0
          | _, _ => 0) := by
  rw [teleparallelCoordSuperpotential_def, teleparallelContortion_def]
  have hcont : ∀ (μ ν ρ : Fin 4),
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) μ α *
          inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) ν β *
          (torsionLower (spacetimeMetric (ksCoframe A₂ A₃ t θ)) (ksInvCoframe A₂ A₃ t θ)
              (ksTorsion A₂ A₃ δ t θ) β α ρ -
            torsionLower (spacetimeMetric (ksCoframe A₂ A₃ t θ)) (ksInvCoframe A₂ A₃ t θ)
              (ksTorsion A₂ A₃ δ t θ) α β ρ +
            torsionLower (spacetimeMetric (ksCoframe A₂ A₃ t θ)) (ksInvCoframe A₂ A₃ t θ)
              (ksTorsion A₂ A₃ δ t θ) ρ α β) =
      (1 / 2 : ℝ) *
        (inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) μ μ *
          inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) ν ν *
          (etaMatrix ν ν * ksCoframe A₂ A₃ t θ ν ν * ksTorsion A₂ A₃ δ t θ ν μ ρ -
            etaMatrix μ μ * ksCoframe A₂ A₃ t θ μ μ * ksTorsion A₂ A₃ δ t θ μ ν ρ +
            etaMatrix ρ ρ * ksCoframe A₂ A₃ t θ ρ ρ * ksTorsion A₂ A₃ δ t θ ρ μ ν)) := by
    intro μ₀ ν₀ ρ₀
    have hdiag : ∀ i j : Fin 4, i ≠ j →
        inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) i j = 0 := by
      intro i j hij
      rw [inverseSpacetimeMetric_ksInvCoframe]
      exact Matrix.diagonal_apply_ne _ hij
    rw [Finset.sum_eq_single μ₀ (fun α _ hα ↦ by
        simp_rw [hdiag μ₀ α hα.symm, zero_mul, Finset.sum_const_zero]) (by simp)]
    rw [Finset.sum_eq_single ν₀ (fun β _ hβ ↦ by
        rw [hdiag ν₀ β hβ.symm, mul_zero, zero_mul]) (by simp)]
    rw [ksTorsionLower_eq hA₂ hA₃ hsin, ksTorsionLower_eq hA₂ hA₃ hsin,
      ksTorsionLower_eq hA₂ hA₃ hsin]
  have htr : ∀ (σ : Fin 4),
      (∑ α : Fin 4,
        inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) σ α *
          torsionTraceVec (ksInvCoframe A₂ A₃ t θ) (ksTorsion A₂ A₃ δ t θ) α) =
      match σ with
      | 0 => hubbleRate A₂ t + 2 * hubbleRate A₃ t
      | _ => 0 := by
    intro σ
    rw [Fin.sum_univ_four]
    fin_cases σ <;>
      simp [inverseSpacetimeMetric_ksInvCoframe, torsionTraceVec_ksCoframe hA₂ hA₃ hsin]
  have heta : ∀ i : Fin 4, etaMatrix i i = match i with | 0 => 1 | _ => -1 := by
    intro i; fin_cases i <;> simp [etaMatrix_def]
  have hco : ∀ i : Fin 4, ksCoframe A₂ A₃ t θ i i = match i with
      | 0 => 1 | 1 => A₂ t | 2 => A₃ t | 3 => A₃ t * Real.sin θ := by
    intro i; fin_cases i <;> simp [ksCoframe_def]
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  have hgInv : ∀ i : Fin 4, inverseSpacetimeMetric (ksInvCoframe A₂ A₃ t θ) i i = match i with
      | 0 => 1 | 1 => -((A₂ t) ^ 2)⁻¹ | 2 => -((A₃ t) ^ 2)⁻¹
      | 3 => -((A₃ t * Real.sin θ) ^ 2)⁻¹ := by
    intro i
    fin_cases i
    · simp [inverseSpacetimeMetric_ksInvCoframe]
    · simp [inverseSpacetimeMetric_ksInvCoframe]
    · simp [inverseSpacetimeMetric_ksInvCoframe]
    · simp only [inverseSpacetimeMetric_ksInvCoframe, Matrix.diagonal_apply_eq, Fin.reduceFinMk,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hA₃, hsin, h4]
  have hite : ∀ (i j : Fin 4) (x : ℝ), (if i = j then x else 0) =
      match i, j with
      | 0, 0 => x | 1, 1 => x | 2, 2 => x | 3, 3 => x | _, _ => 0 := by
    intro i j x; fin_cases i <;> fin_cases j <;> simp
  rw [hcont μ ν ρ, htr ν, htr μ, hite μ ρ, hite ν ρ, hgInv μ, hgInv ν,
    heta μ, heta ν, heta ρ, hco μ, hco ν, hco ρ,
    ksTorsion_formula, ksTorsion_formula, ksTorsion_formula]

/-- Slice `ρ = 0` for `ksCoordSuperpotential_eq` (pure zero/cancellation). -/
private theorem ksCoordSuperpotential_eq_0 {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (μ ν : Fin 4) :
    teleparallelCoordSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
        (ksTorsion A₂ A₃ δ t θ) 0 μ ν = 0 := by
  rw [ksCoordSuperpotential_expanded hA₂ hA₃ hsin]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    (dsimp only; simp only [mul_zero, zero_add, add_zero, sub_self])

/-- Slice `ρ = 1` for `ksCoordSuperpotential_eq`. -/
private theorem ksCoordSuperpotential_eq_1 {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (μ ν : Fin 4) :
    teleparallelCoordSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
        (ksTorsion A₂ A₃ δ t θ) 1 μ ν =
      match μ, ν with
      | 0, 1 => -2 * hubbleRate A₃ t
      | 1, 0 => 2 * hubbleRate A₃ t
      | _, _ => 0 := by
  rw [ksCoordSuperpotential_expanded hA₂ hA₃ hsin, hubbleRate_def]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    (dsimp only; first
      | (simp only [mul_zero, add_zero, sub_self]; done)
      | (simp only [inv_eq_one_div]; field_simp; ring))

/-- Slices `ρ = 2` and `ρ = 3` for `ksCoordSuperpotential_eq`. -/
private theorem ksCoordSuperpotential_eq_23 {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0)
    (ρ μ ν : Fin 4) (hρ : ρ = 2 ∨ ρ = 3) :
    teleparallelCoordSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
        (ksTorsion A₂ A₃ δ t θ) ρ μ ν =
      match ρ, μ, ν with
      | 1, 0, 1 => -2 * hubbleRate A₃ t
      | 1, 1, 0 => 2 * hubbleRate A₃ t
      | 2, 0, 2 => -(hubbleRate A₃ t + hubbleRate A₂ t)
      | 2, 2, 0 => hubbleRate A₃ t + hubbleRate A₂ t
      | 3, 0, 3 => -(hubbleRate A₃ t + hubbleRate A₂ t)
      | 3, 3, 0 => hubbleRate A₃ t + hubbleRate A₂ t
      | 2, 1, 3 => δ / (A₂ t * A₃ t * Real.sin θ)
      | 2, 3, 1 => -(δ / (A₂ t * A₃ t * Real.sin θ))
      | 3, 1, 2 => -(δ * Real.sin θ / (A₂ t * A₃ t))
      | 3, 2, 1 => δ * Real.sin θ / (A₂ t * A₃ t)
      | _, _, _ => 0 := by
  rw [ksCoordSuperpotential_expanded hA₂ hA₃ hsin]
  simp_rw [hubbleRate_def]
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  rcases hρ with rfl | rfl <;> revert μ ν <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    (dsimp only; first
      | (simp only [mul_zero, sub_zero, add_zero, sub_self]; done)
      | (simp only [inv_eq_one_div]; field_simp; ring))

/-- Component formula for `teleparallelCoordSuperpotential` on the Kantowski--Sachs CSC branch
(`A₂, A₃, sin θ ≠ 0`). -/
private theorem ksCoordSuperpotential_eq {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (ρ μ ν : Fin 4) :
    teleparallelCoordSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
        (ksTorsion A₂ A₃ δ t θ) ρ μ ν =
      match ρ, μ, ν with
      | 1, 0, 1 => -2 * hubbleRate A₃ t
      | 1, 1, 0 => 2 * hubbleRate A₃ t
      | 2, 0, 2 => -(hubbleRate A₃ t + hubbleRate A₂ t)
      | 2, 2, 0 => hubbleRate A₃ t + hubbleRate A₂ t
      | 3, 0, 3 => -(hubbleRate A₃ t + hubbleRate A₂ t)
      | 3, 3, 0 => hubbleRate A₃ t + hubbleRate A₂ t
      | 2, 1, 3 => δ / (A₂ t * A₃ t * Real.sin θ)
      | 2, 3, 1 => -(δ / (A₂ t * A₃ t * Real.sin θ))
      | 3, 1, 2 => -(δ * Real.sin θ / (A₂ t * A₃ t))
      | 3, 2, 1 => δ * Real.sin θ / (A₂ t * A₃ t)
      | _, _, _ => 0 := by
  revert ρ μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_
  · exact ksCoordSuperpotential_eq_0 hA₂ hA₃ hsin
  · intro μ ν
    rw [ksCoordSuperpotential_eq_1 hA₂ hA₃ hsin]
    revert μ ν
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
  · intro μ ν
    rw [ksCoordSuperpotential_eq_23 hA₂ hA₃ hsin 2 μ ν (Or.inl rfl)]
    revert μ ν
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
  · intro μ ν
    rw [ksCoordSuperpotential_eq_23 hA₂ hA₃ hsin 3 μ ν (Or.inr rfl)]
    revert μ ν
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- Component formula for `ksSuperpotential` on the Kantowski--Sachs CSC branch
(`A₂, A₃, sin θ ≠ 0`). -/
theorem ksSuperpotential_formula {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (a μ ν : Fin 4) :
    ksSuperpotential A₂ A₃ δ t θ a μ ν =
      match a, μ, ν with
      | 1, 0, 1 => -2 * hubbleRate A₃ t / A₂ t
      | 1, 1, 0 => 2 * hubbleRate A₃ t / A₂ t
      | 2, 0, 2 => -(hubbleRate A₃ t + hubbleRate A₂ t) / A₃ t
      | 2, 2, 0 => (hubbleRate A₃ t + hubbleRate A₂ t) / A₃ t
      | 3, 0, 3 => -(hubbleRate A₃ t + hubbleRate A₂ t) / (A₃ t * Real.sin θ)
      | 3, 3, 0 => (hubbleRate A₃ t + hubbleRate A₂ t) / (A₃ t * Real.sin θ)
      | 2, 1, 3 => δ / (A₂ t * A₃ t ^ 2 * Real.sin θ)
      | 2, 3, 1 => -(δ / (A₂ t * A₃ t ^ 2 * Real.sin θ))
      | 3, 1, 2 => -(δ / (A₂ t * A₃ t ^ 2))
      | 3, 2, 1 => δ / (A₂ t * A₃ t ^ 2)
      | _, _, _ => 0 := by
  have hS : ksSuperpotential A₂ A₃ δ t θ a μ ν =
      ksInvCoframe A₂ A₃ t θ a a *
        teleparallelCoordSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
          (ksTorsion A₂ A₃ δ t θ) a μ ν := by
    rw [ksSuperpotential, teleparallelSuperpotential_def, ksInvCoframe_def]
    exact Finset.sum_eq_single a (fun ρ _ hρ ↦ by simp [Matrix.diagonal_apply_ne _ hρ]) (by simp)
  have hinv : ∀ i : Fin 4, ksInvCoframe A₂ A₃ t θ i i = match i with
      | 0 => 1 | 1 => (A₂ t)⁻¹ | 2 => (A₃ t)⁻¹ | 3 => (A₃ t * Real.sin θ)⁻¹ := by
    intro i; fin_cases i <;> simp [ksInvCoframe_def]
  rw [hS, ksCoordSuperpotential_eq hA₂ hA₃ hsin, hinv a]
  simp_rw [hubbleRate_def]
  clear hS
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  revert a μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      first | (simp; done) | (simp only [inv_eq_one_div]; field_simp)
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      first | (simp; done) | (simp only [inv_eq_one_div]; field_simp)
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      first | (simp; done) | (simp only [inv_eq_one_div]; field_simp)

/-- The Kantowski--Sachs teleparallel torsion scalar
`T(t) = 2 H₃(t) (H₃(t) + 2 H₂(t)) - 2 / A₃(t)²`
in terms of the directional Hubble rates `H₂`, `H₃` and the angular scale factor `A₃`. -/
noncomputable def ksTorsionScalar (A₂ A₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * hubbleRate A₃ t * (hubbleRate A₃ t + 2 * hubbleRate A₂ t) - 2 / (A₃ t) ^ 2

/-- Definitional expansion of `ksTorsionScalar`. -/
theorem ksTorsionScalar_def (A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksTorsionScalar A₂ A₃ t =
      2 * hubbleRate A₃ t * (hubbleRate A₃ t + 2 * hubbleRate A₂ t) - 2 / (A₃ t) ^ 2 := by rfl

/-- Expansion of the Kantowski--Sachs torsion scalar directly in terms of scale factor derivatives
`A₂'/A₂` and `A₃'/A₃`. -/
theorem ksTorsionScalar_eq_deriv (A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksTorsionScalar A₂ A₃ t =
      2 * (deriv A₃ t / A₃ t) * (deriv A₃ t / A₃ t + 2 * (deriv A₂ t / A₂ t)) -
        2 / (A₃ t) ^ 2 := by rfl

/-- First-principles derivation of Eq. (14): away from coordinate
singularities (`A₂ t ≠ 0`, `A₃ t ≠ 0`, `sin θ ≠ 0`), for either orientation `δ = ±1` (`δ² = 1`),
the tensorial torsion scalar contraction of `ksSuperpotential` and `ksTorsion` equals
`-2 * ksTorsionScalar A₂ A₃ t`, i.e., `-(1 / 2) * S_a^{μν} T^a_{μν} = 2 H₃(H₃ + 2 H₂) - 2/A₃²`,
reconciling the unhalved superpotential of `teleparallelCoordSuperpotential` and the positive-`T`
sign of Eq. (14) (`T = -T_cov`) with Eq. (5). -/
theorem torsionScalarContraction_ksCoframe {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (hδ : δ ^ 2 = 1) :
    -(1 / 2 : ℝ) *
        torsionScalarContraction (ksSuperpotential A₂ A₃ δ t θ) (ksTorsion A₂ A₃ δ t θ) =
      ksTorsionScalar A₂ A₃ t := by
  rw [torsionScalarContraction_def]
  simp_rw [ksSuperpotential_formula hA₂ hA₃ hsin, ksTorsion_formula]
  simp only [Fin.sum_univ_four]
  rw [ksTorsionScalar_def, hubbleRate_def, hubbleRate_def]
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  field_simp [hA₂, hA₃, hsin, h4]
  ring_nf
  simp [hδ]
  ring

end Papers.arxiv_2607_08343
