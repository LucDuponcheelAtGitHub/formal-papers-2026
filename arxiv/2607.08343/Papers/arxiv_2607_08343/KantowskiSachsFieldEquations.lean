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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2607_08343.FluidConservation
public import Papers.arxiv_2607_08343.KantowskiSachsGeometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kantowski--Sachs Teleparallel `F(T)` Field Equations and Sign Analysis

This module formalizes Subsection 2.3 (Eqs. (15)–(20))
and bridges Subsection 2.1 (Eqs. (6)–(8)) to the Kantowski--Sachs
coframe and compatible flat spin connection of `arXiv:2607.08343v2`.

## Main declarations

* `Papers.arxiv_2607_08343.ksFluidStressTensor`,
  `Papers.arxiv_2607_08343.ksLoweredStressTensor`,
  `Papers.arxiv_2607_08343.ksEinsteinTensor`: Orthonormal fluid energy--momentum tensor
  `Θ^a_b = diag(ρ, -p_r, -p_t, -p_t)`, tangent-lowered tensor `Θ_{ab} = diag(ρ, p_r, p_t, p_t)`,
  and Kantowski--Sachs Levi-Civita Einstein tensor `G̊_{ab}`.
* `Papers.arxiv_2607_08343.ksDivHS`, `Papers.arxiv_2607_08343.ksDivHS_eq_coord_div`:
  Exact coordinate divergence `∂_ν(h S_a^{μν}) = ∂_t(h S_a^{μ0}) + ∂_θ(h S_a^{μ2})`.
* `Papers.arxiv_2607_08343.ksDensityFieldRHS`,
  `Papers.arxiv_2607_08343.ksRadialPressureFieldRHS`,
  `Papers.arxiv_2607_08343.ksAngularPressureFieldRHS`,
  `Papers.arxiv_2607_08343.ksDensityFieldRHS_simplified`: The three nontrivial KS `F(T)` field
  equation right-hand sides (Eqs. (16)–(18)).
* `Papers.arxiv_2607_08343.antisymFieldLHS_ksCoframe`,
  `Papers.arxiv_2607_08343.antisymFieldLHS_ksWeitzenbock_ne_zero`,
  `Papers.arxiv_2607_08343.symFieldRHS_ksCoframe`,
  `Papers.arxiv_2607_08343.covariantFieldRHS_ksCoframe`: Proof that `ksSpinConn` identically
  solves the antisymmetric field equation Eq. (8) (unlike pure Weitzenböck `ω = 0`), and
  evaluations of both `symFieldRHS` and `covariantFieldRHS` on `ksCoframe`.
* `Papers.arxiv_2607_08343.ksFieldRHS_bianchi_identity`,
  `Papers.arxiv_2607_08343.isKSFluidConservedOn_of_ksFieldEquations`: Exact contracted Bianchi
  identity showing that isotropic solutions of Eqs. (16)–(18) obey `IsKSFluidConservedOn`.
* `Papers.arxiv_2607_08343.ks_reduced_reconstruction_relation`,
  `Papers.arxiv_2607_08343.ks_reduced_reconstruction_repaired`,
  `Papers.arxiv_2607_08343.erratum_preq_reduced_sign_counterexample`,
  `Papers.arxiv_2607_08343.erratum_preq_pteq_conservation_counterexample`: Sign analysis,
  repaired Eq. (20), and counterexamples for Eqs. (17)–(18).

## Source correspondence

* Section 2 (Subsection 2.1 Eqs. (6)--(9) & Subsection 2.3 Eqs. (15)--(20)):
  - Eq. (8) (`chaplygin_polytropic_KS_FTvarxiv.tex:332-334`): `loweredSuperpotential_ksCoframe`,
    `antisymFieldLHS_ksCoframe`, `antisymFieldLHS_ksWeitzenbock_02`,
    `antisymFieldLHS_ksWeitzenbock_ne_zero`.
  - Eq. (7) (`chaplygin_polytropic_KS_FTvarxiv.tex:328-331`) & Eq. (6)
    (`chaplygin_polytropic_KS_FTvarxiv.tex:318-326`): `ksEinsteinTensor`, `ksDivHS`,
    `ksDivHS_eq_coord_div`, `symFieldRHS_ksCoframe`, `covariantFieldRHS_ksCoframe`.
  - Eq. (15): `ksFluidStressTensor`, `ksLoweredStressTensor`, `trace_ksFluidStressTensor`,
    `trace_ksFluidStressTensor_isotropic`.
  - Eq. (16) (`chaplygin_polytropic_KS_FTvarxiv.tex:412-414`): `ksDensityFieldRHS`,
    `ksDensityFieldRHS_simplified`.
  - Eq. (17) (`chaplygin_polytropic_KS_FTvarxiv.tex:415-418`): `ksRadialPressureFieldRHS`.
  - Eq. (18) (`chaplygin_polytropic_KS_FTvarxiv.tex:419-423`): `ksAngularPressureFieldRHS`,
    `ksFieldRHS_bianchi_identity`, `isKSFluidConservedOn_of_ksFieldEquations`.
  - Eq. (20) (`chaplygin_polytropic_KS_FTvarxiv.tex:438-441`): `ksGeomDiff`,
    `ksDensityFieldRHS_add_ksRadialPressureFieldRHS`, `ks_reduced_reconstruction_relation`,
    `ks_reduced_reconstruction_repaired`, `ks_reduced_reconstruction_repaired_maxwell`,
    `erratum_preq_reduced_sign_counterexample`, `erratum_preq_pteq_conservation_counterexample`.

## Formalization Notes

* **Covariant and symmetric field equation sign bridge (Eqs. (6)--(7))**: `covariantFieldRHS`
  and `symFieldRHS` in `TeleparallelGravity.lean` follow the Krššák--Saridakis conventions and
  positive-`T` sign bridge (`F_cov(x) = -F(-x)`, `T_cov = -T`) so that
  `covariantFieldRHS_ksCoframe` and `symFieldRHS_ksCoframe` match Eqs. (16)--(18).
* In Eqs. (17)–(18) (`chaplygin_polytropic_KS_FTvarxiv.tex:415-423`), the left-hand sides are
  printed as `-\kappa p_r` and `-\kappa p_t`. Both `symFieldRHS_ksCoframe` and
  `covariantFieldRHS_ksCoframe` (as well as `ksFieldRHS_bianchi_identity` and
  `IsKSFluidConservedOn`) require `+\kappa p_r` and `+\kappa p_t`, and the reduced relation
  Eq. (20) (`chaplygin_polytropic_KS_FTvarxiv.tex:438-441`) carries `-\kappa (\rho + p_r) / F_T`
  rather than `+\kappa (\rho + p_r)` without `F_T` in the denominator. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_08343

open Matrix

/-! ### Orthonormal Stress Tensor, Einstein Tensor, and Coordinate Divergence -/

/-- The mixed orthonormal energy-momentum tensor `Θ^a_b = diag(ρ, -p_r, -p_t, -p_t)` of an
anisotropic fluid with energy density `ρ`, radial pressure `p_r`, and angular pressure `p_t`. -/
def ksFluidStressTensor (ρ p_r p_t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![ρ, -p_r, -p_t, -p_t]

/-- Definitional expansion of `ksFluidStressTensor`. -/
theorem ksFluidStressTensor_def (ρ p_r p_t : ℝ) :
    ksFluidStressTensor ρ p_r p_t = Matrix.diagonal ![ρ, -p_r, -p_t, -p_t] := by rfl

/-- The trace `Θ^a_a` of the orthonormal fluid energy-momentum tensor is `ρ - p_r - 2 p_t`. -/
theorem trace_ksFluidStressTensor (ρ p_r p_t : ℝ) :
    Matrix.trace (ksFluidStressTensor ρ p_r p_t) = ρ - p_r - 2 * p_t := by
  rw [ksFluidStressTensor_def, Matrix.trace_diagonal, Fin.sum_univ_four]
  change ρ + -p_r + -p_t + -p_t = ρ - p_r - 2 * p_t
  ring

/-- In the isotropic fluid limit `p_r = p_t = p`, the trace of the orthonormal energy-momentum
tensor is `ρ - 3 p`. -/
theorem trace_ksFluidStressTensor_isotropic (ρ p : ℝ) :
    Matrix.trace (ksFluidStressTensor ρ p p) = ρ - 3 * p := by
  rw [trace_ksFluidStressTensor]
  ring

/-- The tangent-lowered energy-momentum tensor `Θ_{ab} = ∑_c η_{ac} Θ^c_b` matching the lowered
indices of `symFieldRHS`. -/
def ksLoweredStressTensor (ρ p_r p_t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  etaMatrix * ksFluidStressTensor ρ p_r p_t

/-- Explicit diagonal form `diag(ρ, p_r, p_t, p_t)` of the tangent-lowered stress tensor
`η_{ac} Θ^c_b`. -/
theorem ksLoweredStressTensor_eq (ρ p_r p_t : ℝ) :
    ksLoweredStressTensor ρ p_r p_t = Matrix.diagonal ![ρ, p_r, p_t, p_t] := by
  rw [ksLoweredStressTensor, etaMatrix_def, ksFluidStressTensor_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Tangent-lowered Levi-Civita Einstein tensor `G̊_{ab}` of the Kantowski--Sachs metric
`diag(1, -A₂(t)², -A₃(t)², -A₃(t)² sin² θ)` in orthonormal frame indices. -/
noncomputable def ksEinsteinTensor (A₂ A₃ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![1 / (A₃ t) ^ 2 + 2 * hubbleRate A₂ t * hubbleRate A₃ t + (hubbleRate A₃ t) ^ 2,
      -(1 / (A₃ t) ^ 2 + 2 * (deriv (deriv A₃) t / A₃ t) + (hubbleRate A₃ t) ^ 2),
      -(deriv (deriv A₂) t / A₂ t + deriv (deriv A₃) t / A₃ t +
        hubbleRate A₂ t * hubbleRate A₃ t),
      -(deriv (deriv A₂) t / A₂ t + deriv (deriv A₃) t / A₃ t +
        hubbleRate A₂ t * hubbleRate A₃ t)]

/-- Definitional expansion of `ksEinsteinTensor`. -/
theorem ksEinsteinTensor_def (A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksEinsteinTensor A₂ A₃ t =
      Matrix.diagonal
        ![1 / (A₃ t) ^ 2 + 2 * hubbleRate A₂ t * hubbleRate A₃ t + (hubbleRate A₃ t) ^ 2,
          -(1 / (A₃ t) ^ 2 + 2 * (deriv (deriv A₃) t / A₃ t) + (hubbleRate A₃ t) ^ 2),
          -(deriv (deriv A₂) t / A₂ t + deriv (deriv A₃) t / A₃ t +
            hubbleRate A₂ t * hubbleRate A₃ t),
          -(deriv (deriv A₂) t / A₂ t + deriv (deriv A₃) t / A₃ t +
            hubbleRate A₂ t * hubbleRate A₃ t)] := by rfl

/-- Exact coordinate divergence `∂_ν(h S_a^{μν}) = ∂_t(h S_a^{μ0}) + ∂_θ(h S_a^{μ2})` on the
Kantowski--Sachs CSC branch (`h = V(t) sin θ`). -/
noncomputable def ksDivHS (A₂ A₃ : ℝ → ℝ) (δ t θ : ℝ) (a μ : Fin 4) : ℝ :=
  match a, μ with
  | 1, 1 => 2 * (deriv A₃ t ^ 2 + A₃ t * deriv (deriv A₃) t) * Real.sin θ
  | 2, 0 => -(A₂ t * deriv A₃ t + deriv A₂ t * A₃ t) * Real.cos θ
  | 2, 2 =>
      (A₂ t * deriv (deriv A₃) t + 2 * deriv A₂ t * deriv A₃ t + deriv (deriv A₂) t * A₃ t) *
        Real.sin θ
  | 3, 1 => -δ * Real.cos θ
  | 3, 3 =>
      A₂ t * deriv (deriv A₃) t + 2 * deriv A₂ t * deriv A₃ t + deriv (deriv A₂) t * A₃ t
  | _, _ => 0

/-- Definitional expansion of `ksDivHS`. -/
theorem ksDivHS_def (A₂ A₃ : ℝ → ℝ) (δ t θ : ℝ) (a μ : Fin 4) :
    ksDivHS A₂ A₃ δ t θ a μ =
      match a, μ with
      | 1, 1 => 2 * (deriv A₃ t ^ 2 + A₃ t * deriv (deriv A₃) t) * Real.sin θ
      | 2, 0 => -(A₂ t * deriv A₃ t + deriv A₂ t * A₃ t) * Real.cos θ
      | 2, 2 =>
          (A₂ t * deriv (deriv A₃) t + 2 * deriv A₂ t * deriv A₃ t +
            deriv (deriv A₂) t * A₃ t) * Real.sin θ
      | 3, 1 => -δ * Real.cos θ
      | 3, 3 =>
          A₂ t * deriv (deriv A₃) t + 2 * deriv A₂ t * deriv A₃ t + deriv (deriv A₂) t * A₃ t
      | _, _ => 0 := by rfl

/-- Helper extracting pointwise first and second differentiability from `ContDiff ℝ 2 f`. -/
private lemma diff_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Differentiable ℝ f ∧ DifferentiableAt ℝ (deriv f) x := by
  have h := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hf
  exact ⟨h.1, h.2.2.differentiable (by decide) x⟩

/-- Verification that `ksDivHS` equals `∂_t(h S_a^{μ0}) + ∂_θ(h S_a^{μ2})` computed directly by
differentiating `Matrix.det (ksCoframe) * ksSuperpotential` in time and polar angle. -/
theorem ksDivHS_eq_coord_div {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂_c : ContDiff ℝ 2 A₂) (hA₃_c : ContDiff ℝ 2 A₃)
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (a μ : Fin 4) :
    ksDivHS A₂ A₃ δ t θ a μ =
      deriv (fun s ↦ Matrix.det (ksCoframe A₂ A₃ s θ) *
          ksSuperpotential A₂ A₃ δ s θ a μ 0) t +
        deriv (fun φ ↦ Matrix.det (ksCoframe A₂ A₃ t φ) *
          ksSuperpotential A₂ A₃ δ t φ a μ 2) θ := by
  obtain ⟨hA₂_diff, hA₂_dd⟩ := diff_of_contDiff_two hA₂_c t
  obtain ⟨hA₃_diff, hA₃_dd⟩ := diff_of_contDiff_two hA₃_c t
  have hA₂_ev : ∀ᶠ s in nhds t, A₂ s ≠ 0 :=
    hA₂_diff.continuous.continuousAt.eventually_ne hA₂
  have hA₃_ev : ∀ᶠ s in nhds t, A₃ s ≠ 0 :=
    hA₃_diff.continuous.continuousAt.eventually_ne hA₃
  have hsin_ev : ∀ᶠ φ in nhds θ, Real.sin φ ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hsin
  have hA₂_d := hA₂_diff t
  have hA₃_d := hA₃_diff t
  have hS0 : ∀ a' μ',
      (fun s ↦ Matrix.det (ksCoframe A₂ A₃ s θ) * ksSuperpotential A₂ A₃ δ s θ a' μ' 0) =ᶠ[nhds t]
        fun s ↦ match a', μ' with
          | 1, 1 => 2 * A₃ s * deriv A₃ s * Real.sin θ
          | 2, 2 => (A₂ s * deriv A₃ s + deriv A₂ s * A₃ s) * Real.sin θ
          | 3, 3 => A₂ s * deriv A₃ s + deriv A₂ s * A₃ s
          | _, _ => 0 := by
    intro a' μ'
    filter_upwards [hA₂_ev, hA₃_ev] with s hs₂ hs₃
    rw [det_ksCoframe, ksVolume_def, ksSuperpotential_formula hs₂ hs₃ hsin, hubbleRate_def,
      hubbleRate_def]
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a' with
        rfl | rfl | rfl | rfl
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl <;> simp
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl
      · simp
      · calc
          _ = A₂ s * A₃ s ^ 2 * Real.sin θ * (2 * (deriv A₃ s / A₃ s) / A₂ s) := by rfl
          _ = 2 * A₃ s * deriv A₃ s * Real.sin θ := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            calc A₂ s * A₃ s ^ 2 * Real.sin θ * (2 * (deriv A₃ s * (A₃ s)⁻¹) * (A₂ s)⁻¹)
                = (A₂ s * (A₂ s)⁻¹) * (A₃ s * (A₃ s)⁻¹) *
                    (2 * A₃ s * deriv A₃ s * Real.sin θ) := by ring
              _ = 2 * A₃ s * deriv A₃ s * Real.sin θ := by
                rw [mul_inv_cancel₀ hs₂, mul_inv_cancel₀ hs₃]; ring
          _ = _ := by rfl
      · simp
      · simp
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl
      · simp
      · simp
      · calc
          _ = A₂ s * A₃ s ^ 2 * Real.sin θ *
                ((deriv A₃ s / A₃ s + deriv A₂ s / A₂ s) / A₃ s) := by rfl
          _ = (A₂ s * deriv A₃ s + deriv A₂ s * A₃ s) * Real.sin θ := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
            calc A₂ s * A₃ s ^ 2 * Real.sin θ *
                    ((deriv A₃ s * (A₃ s)⁻¹ + deriv A₂ s * (A₂ s)⁻¹) * (A₃ s)⁻¹)
                = (A₃ s * (A₃ s)⁻¹) ^ 2 * (A₂ s * deriv A₃ s * Real.sin θ) +
                    (A₂ s * (A₂ s)⁻¹) * (A₃ s * (A₃ s)⁻¹) *
                      (deriv A₂ s * A₃ s * Real.sin θ) := by ring
              _ = (A₂ s * deriv A₃ s + deriv A₂ s * A₃ s) * Real.sin θ := by
                rw [mul_inv_cancel₀ hs₂, mul_inv_cancel₀ hs₃]; ring
          _ = _ := by rfl
      · simp
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · calc
          _ = A₂ s * A₃ s ^ 2 * Real.sin θ *
                ((deriv A₃ s / A₃ s + deriv A₂ s / A₂ s) / (A₃ s * Real.sin θ)) := by rfl
          _ = A₂ s * deriv A₃ s + deriv A₂ s * A₃ s := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            calc A₂ s * A₃ s ^ 2 * Real.sin θ *
                    ((deriv A₃ s * (A₃ s)⁻¹ + deriv A₂ s * (A₂ s)⁻¹) *
                      ((A₃ s)⁻¹ * (Real.sin θ)⁻¹))
                = (Real.sin θ * (Real.sin θ)⁻¹) *
                    ((A₃ s * (A₃ s)⁻¹) ^ 2 * (A₂ s * deriv A₃ s) +
                      (A₂ s * (A₂ s)⁻¹) * (A₃ s * (A₃ s)⁻¹) * (deriv A₂ s * A₃ s)) := by ring
              _ = A₂ s * deriv A₃ s + deriv A₂ s * A₃ s := by
                rw [mul_inv_cancel₀ hs₂, mul_inv_cancel₀ hs₃, mul_inv_cancel₀ hsin]; ring
          _ = _ := by rfl
  have hS2 : ∀ a' μ',
      (fun φ ↦ Matrix.det (ksCoframe A₂ A₃ t φ) * ksSuperpotential A₂ A₃ δ t φ a' μ' 2) =ᶠ[nhds θ]
        fun φ ↦ match a', μ' with
          | 2, 0 => -(A₂ t * deriv A₃ t + deriv A₂ t * A₃ t) * Real.sin φ
          | 3, 1 => -δ * Real.sin φ
          | _, _ => 0 := by
    intro a' μ'
    filter_upwards [hsin_ev] with φ hφ
    rw [det_ksCoframe, ksVolume_def, ksSuperpotential_formula hA₂ hA₃ hφ, hubbleRate_def,
      hubbleRate_def]
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a' with
        rfl | rfl | rfl | rfl
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl <;> simp
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl <;> simp
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl
      · calc
          _ = A₂ t * A₃ t ^ 2 * Real.sin φ *
                (-(deriv A₃ t / A₃ t + deriv A₂ t / A₂ t) / A₃ t) := by rfl
          _ = -(A₂ t * deriv A₃ t + deriv A₂ t * A₃ t) * Real.sin φ := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
            calc A₂ t * A₃ t ^ 2 * Real.sin φ *
                    (-(deriv A₃ t * (A₃ t)⁻¹ + deriv A₂ t * (A₂ t)⁻¹) * (A₃ t)⁻¹)
                = -((A₃ t * (A₃ t)⁻¹) ^ 2 * (A₂ t * Real.sin φ * deriv A₃ t) +
                    (A₂ t * (A₂ t)⁻¹) * (A₃ t * (A₃ t)⁻¹) *
                      (deriv A₂ t * A₃ t * Real.sin φ)) := by ring
              _ = -(A₂ t * deriv A₃ t + deriv A₂ t * A₃ t) * Real.sin φ := by
                rw [mul_inv_cancel₀ hA₂, mul_inv_cancel₀ hA₃]; ring
          _ = _ := by rfl
      · simp
      · simp
      · simp
    · rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ' with
          rfl | rfl | rfl | rfl
      · simp
      · calc
          _ = A₂ t * A₃ t ^ 2 * Real.sin φ * (-(δ / (A₂ t * A₃ t ^ 2))) := by rfl
          _ = -δ * Real.sin φ := by
            rw [div_eq_mul_inv, mul_inv]
            calc A₂ t * A₃ t ^ 2 * Real.sin φ * (-(δ * ((A₂ t)⁻¹ * (A₃ t ^ 2)⁻¹)))
                = -(A₂ t * (A₂ t)⁻¹) * (A₃ t ^ 2 * (A₃ t ^ 2)⁻¹) * (δ * Real.sin φ) := by ring
              _ = -δ * Real.sin φ := by
                rw [mul_inv_cancel₀ hA₂, mul_inv_cancel₀ (pow_ne_zero 2 hA₃)]; ring
          _ = _ := by rfl
      · simp
      · simp
  rw [(hS0 a μ).deriv_eq, (hS2 a μ).deriv_eq, ksDivHS_def]
  have hd11 : HasDerivAt (fun s ↦ 2 * A₃ s * deriv A₃ s * Real.sin θ)
      (2 * (deriv A₃ t ^ 2 + A₃ t * deriv (deriv A₃) t) * Real.sin θ) t := by
    have h := ((hA₃_d.hasDerivAt.const_mul 2).mul hA₃_dd.hasDerivAt).mul_const (Real.sin θ)
    refine h.congr_deriv ?_
    ring
  have hd22 : HasDerivAt (fun s ↦ (A₂ s * deriv A₃ s + deriv A₂ s * A₃ s) * Real.sin θ)
      ((A₂ t * deriv (deriv A₃) t + 2 * deriv A₂ t * deriv A₃ t + deriv (deriv A₂) t * A₃ t) *
        Real.sin θ) t := by
    have h := ((hA₂_d.hasDerivAt.mul hA₃_dd.hasDerivAt).add
      (hA₂_dd.hasDerivAt.mul hA₃_d.hasDerivAt)).mul_const (Real.sin θ)
    refine h.congr_deriv ?_
    ring
  have hd33 : HasDerivAt (fun s ↦ A₂ s * deriv A₃ s + deriv A₂ s * A₃ s)
      (A₂ t * deriv (deriv A₃) t + 2 * deriv A₂ t * deriv A₃ t + deriv (deriv A₂) t * A₃ t) t := by
    have h := (hA₂_d.hasDerivAt.mul hA₃_dd.hasDerivAt).add
      (hA₂_dd.hasDerivAt.mul hA₃_d.hasDerivAt)
    refine h.congr_deriv ?_
    ring
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
      rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ with
      rfl | rfl | rfl | rfl <;>
    simp [hd11.deriv, hd22.deriv, hd33.deriv]

/-! ### Reduced Kantowski--Sachs `F(T)` Field Equations and Covariant / Symmetric Verification -/

/-- The right-hand side `-(1/2)(F - T F_T) + F_T (1 / A₃² + 2 H₂ H₃ + H₃²)` of the
Kantowski--Sachs energy density field equation `κ ρ = ...` (Eq. (16)). -/
noncomputable def ksDensityFieldRHS (F A₂ A₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2) * (F (ksTorsionScalar A₂ A₃ t) -
      ksTorsionScalar A₂ A₃ t * deriv F (ksTorsionScalar A₂ A₃ t)) +
    deriv F (ksTorsionScalar A₂ A₃ t) *
      (1 / (A₃ t) ^ 2 + 2 * hubbleRate A₂ t * hubbleRate A₃ t + (hubbleRate A₃ t) ^ 2)

/-- Definitional expansion of `ksDensityFieldRHS`. -/
theorem ksDensityFieldRHS_def (F A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksDensityFieldRHS F A₂ A₃ t =
      -(1 / 2) * (F (ksTorsionScalar A₂ A₃ t) -
          ksTorsionScalar A₂ A₃ t * deriv F (ksTorsionScalar A₂ A₃ t)) +
        deriv F (ksTorsionScalar A₂ A₃ t) *
          (1 / (A₃ t) ^ 2 + 2 * hubbleRate A₂ t * hubbleRate A₃ t +
            (hubbleRate A₃ t) ^ 2) := by rfl

/-- The right-hand side `(1/2)(F - T F_T) - 2 F_{TT} T' H₃ - F_T (1 / A₃² + 2 A₃'' / A₃ + H₃²)`
of the Kantowski--Sachs radial pressure field equation (Eq. (17)). -/
noncomputable def ksRadialPressureFieldRHS (F A₂ A₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (F (ksTorsionScalar A₂ A₃ t) -
      ksTorsionScalar A₂ A₃ t * deriv F (ksTorsionScalar A₂ A₃ t)) -
    2 * deriv (deriv F) (ksTorsionScalar A₂ A₃ t) *
      deriv (ksTorsionScalar A₂ A₃) t * hubbleRate A₃ t -
    deriv F (ksTorsionScalar A₂ A₃ t) *
      (1 / (A₃ t) ^ 2 + 2 * (deriv (deriv A₃) t / A₃ t) + (hubbleRate A₃ t) ^ 2)

/-- Definitional expansion of `ksRadialPressureFieldRHS`. -/
theorem ksRadialPressureFieldRHS_def (F A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksRadialPressureFieldRHS F A₂ A₃ t =
      (1 / 2) * (F (ksTorsionScalar A₂ A₃ t) -
          ksTorsionScalar A₂ A₃ t * deriv F (ksTorsionScalar A₂ A₃ t)) -
        2 * deriv (deriv F) (ksTorsionScalar A₂ A₃ t) *
          deriv (ksTorsionScalar A₂ A₃) t * hubbleRate A₃ t -
        deriv F (ksTorsionScalar A₂ A₃ t) *
          (1 / (A₃ t) ^ 2 + 2 * (deriv (deriv A₃) t / A₃ t) +
            (hubbleRate A₃ t) ^ 2) := by rfl

/-- The right-hand side
`(1/2)(F - T F_T) - F_{TT} T' (H₃ + H₂) - F_T (A₂'' / A₂ + A₃'' / A₃ + H₂ H₃)`
of the Kantowski--Sachs angular pressure field equation (Eq. (18)). -/
noncomputable def ksAngularPressureFieldRHS (F A₂ A₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (F (ksTorsionScalar A₂ A₃ t) -
      ksTorsionScalar A₂ A₃ t * deriv F (ksTorsionScalar A₂ A₃ t)) -
    deriv (deriv F) (ksTorsionScalar A₂ A₃ t) *
      deriv (ksTorsionScalar A₂ A₃) t * (hubbleRate A₃ t + hubbleRate A₂ t) -
    deriv F (ksTorsionScalar A₂ A₃ t) *
      (deriv (deriv A₂) t / A₂ t + deriv (deriv A₃) t / A₃ t +
        hubbleRate A₂ t * hubbleRate A₃ t)

/-- Definitional expansion of `ksAngularPressureFieldRHS`. -/
theorem ksAngularPressureFieldRHS_def (F A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksAngularPressureFieldRHS F A₂ A₃ t =
      (1 / 2) * (F (ksTorsionScalar A₂ A₃ t) -
          ksTorsionScalar A₂ A₃ t * deriv F (ksTorsionScalar A₂ A₃ t)) -
        deriv (deriv F) (ksTorsionScalar A₂ A₃ t) *
          deriv (ksTorsionScalar A₂ A₃) t * (hubbleRate A₃ t + hubbleRate A₂ t) -
        deriv F (ksTorsionScalar A₂ A₃ t) *
          (deriv (deriv A₂) t / A₂ t + deriv (deriv A₃) t / A₃ t +
            hubbleRate A₂ t * hubbleRate A₃ t) := by rfl

/-- Substituting the Kantowski--Sachs torsion scalar `T = 2 H₃ (H₃ + 2 H₂) - 2 / A₃²` into the
energy density field equation right-hand side cancels the curvature term `1 / A₃²` and simplifies
it to `-(1/2) F(T) + 2 F_T(T) H₃ (H₃ + 2 H₂)`. -/
theorem ksDensityFieldRHS_simplified (F A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksDensityFieldRHS F A₂ A₃ t =
      -(1 / 2) * F (ksTorsionScalar A₂ A₃ t) +
        2 * deriv F (ksTorsionScalar A₂ A₃ t) * hubbleRate A₃ t *
          (hubbleRate A₃ t + 2 * hubbleRate A₂ t) := by
  rw [ksDensityFieldRHS_def]
  generalize F (ksTorsionScalar A₂ A₃ t) = FT
  generalize deriv F (ksTorsionScalar A₂ A₃ t) = dFT
  rw [ksTorsionScalar_def]
  ring

/-- Evaluation of the tangent-lowered superpotential `S^0_{ab}` on the Kantowski--Sachs coframe and
compatible flat spin connection `ksSpinConn`: it is diagonal `diag(0, -2 H₃, -(H₃ + H₂),
-(H₃ + H₂))`. -/
theorem loweredSuperpotential_ksCoframe {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (a b : Fin 4) :
    loweredSuperpotential (ksCoframe A₂ A₃ t θ) (ksSuperpotential A₂ A₃ δ t θ) 0 a b =
      Matrix.diagonal ![0, -2 * hubbleRate A₃ t, -(hubbleRate A₃ t + hubbleRate A₂ t),
        -(hubbleRate A₃ t + hubbleRate A₂ t)] a b := by
  have hS := ksSuperpotential_formula (δ := δ) hA₂ hA₃ hsin
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
      rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) b with
      rfl | rfl | rfl | rfl <;>
    simp only [loweredSuperpotential_def, etaMatrix_def, ksCoframe_def, hS, Fin.sum_univ_four,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add, one_mul,
      neg_one_mul, neg_zero, hubbleRate_def]
  all_goals first | (ring; done) | field_simp [hA₂, hA₃]

/-- Vanishing of the antisymmetric `F(T)` field equation Eq. (8) on the
Kantowski--Sachs coframe equipped with the compatible flat inertial spin connection `ksSpinConn`:
`F_{TT} S^μ_{[ab]} ∂_μ T = 0` for all `F, δ, a, b`. -/
theorem antisymFieldLHS_ksCoframe {A₂ A₃ : ℝ → ℝ} {t θ δ dT₀ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0)
    (F : ℝ → ℝ) (T : ℝ) (a b : Fin 4) :
    antisymFieldLHS (ksCoframe A₂ A₃ t θ) (ksSuperpotential A₂ A₃ δ t θ)
      ![dT₀, 0, 0, 0] F T a b = 0 := by
  rw [antisymFieldLHS_def, Fin.sum_univ_four]
  have hsum :
      antisymSuperpotential (ksCoframe A₂ A₃ t θ) (ksSuperpotential A₂ A₃ δ t θ) 0 a b *
          (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 0 +
        antisymSuperpotential (ksCoframe A₂ A₃ t θ) (ksSuperpotential A₂ A₃ δ t θ) 1 a b * 0 +
        antisymSuperpotential (ksCoframe A₂ A₃ t θ) (ksSuperpotential A₂ A₃ δ t θ) 2 a b * 0 +
        antisymSuperpotential (ksCoframe A₂ A₃ t θ) (ksSuperpotential A₂ A₃ δ t θ) 3 a b * 0 =
      0 := by
    rw [antisymSuperpotential_def, loweredSuperpotential_ksCoframe hA₂ hA₃ hsin a b,
      loweredSuperpotential_ksCoframe hA₂ hA₃ hsin b a]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  have h123 :
      (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 ∧
        (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 ∧
        (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := by
    refine ⟨rfl, rfl, rfl⟩
  rw [h123.1, h123.2.1, h123.2.2, hsum, mul_zero]

/-- Explicit `(0, 2)` component of the antisymmetric `F(T)` field equation in the pure
Weitzenböck gauge `ω = 0` on the diagonal Kantowski--Sachs coframe: it evaluates to
`-F_{TT} dT₀ cos θ / (2 A₃ sin θ)`. -/
theorem antisymFieldLHS_ksWeitzenbock_02 {A₂ A₃ : ℝ → ℝ} {t θ dT₀ : ℝ}
    (_hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0)
    (F : ℝ → ℝ) (T : ℝ) :
    antisymFieldLHS (ksCoframe A₂ A₃ t θ)
        (teleparallelSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
          (torsionTensor (ksCoframeDeriv A₂ A₃ t θ) 0 (ksCoframe A₂ A₃ t θ)))
        ![dT₀, 0, 0, 0] F T 0 2 =
      -(deriv (deriv F) T * dT₀ * Real.cos θ / (2 * A₃ t * Real.sin θ)) := by
  set h := ksCoframe A₂ A₃ t θ
  set hInv := ksInvCoframe A₂ A₃ t θ
  set tw := torsionTensor (ksCoframeDeriv A₂ A₃ t θ) 0 h
  set sw := teleparallelSuperpotential h hInv tw
  have htw : ∀ a μ ν : Fin 4, tw a μ ν =
      match a, μ, ν with
      | 1, 0, 1 => deriv A₂ t
      | 1, 1, 0 => -deriv A₂ t
      | 2, 0, 2 => deriv A₃ t
      | 2, 2, 0 => -deriv A₃ t
      | 3, 0, 3 => deriv A₃ t * Real.sin θ
      | 3, 3, 0 => -(deriv A₃ t * Real.sin θ)
      | 3, 2, 3 => A₃ t * Real.cos θ
      | 3, 3, 2 => -(A₃ t * Real.cos θ)
      | _, _, _ => 0 := by
    intro a μ ν
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
        rfl | rfl | rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ with
        rfl | rfl | rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) ν with
        rfl | rfl | rfl | rfl <;>
      simp [tw, torsionTensor_def, ksCoframeDeriv_def]
  have htr2 : torsionTraceVec hInv tw 2 = Real.cos θ / Real.sin θ := by
    rw [torsionTraceVec_def, Fin.sum_univ_four]
    simp only [torsionCoord_def, Fin.sum_univ_four, hInv, ksInvCoframe_def, htw,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      Fin.reduceEq, mul_zero, add_zero, zero_add, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
    simp only [inv_eq_one_div]
    field_simp
    ring
  have hlow02 : loweredSuperpotential h sw 0 0 2 = -Real.cos θ / (A₃ t * Real.sin θ) := by
    have h020 : teleparallelCoordSuperpotential h hInv tw 0 2 0 =
        Real.cos θ / (A₃ t ^ 2 * Real.sin θ) := by
      have hK0 : teleparallelContortion h hInv tw 2 0 0 = 0 := by
        rw [teleparallelContortion_def]
        dsimp only [h, hInv]
        simp only [torsionLower_def, torsionCoord_def, Fin.sum_univ_four, htw,
          spacetimeMetric_ksCoframe, inverseSpacetimeMetric_ksInvCoframe]
        simp only [ksInvCoframe_def, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
          Fin.reduceEq, zero_ne_one, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
          mul_neg]
        ring
      rw [teleparallelCoordSuperpotential_def, hK0, zero_add]
      have hsum : (∑ α : Fin 4, inverseSpacetimeMetric hInv 2 α * torsionTraceVec hInv tw α) =
          -((A₃ t) ^ 2)⁻¹ * (Real.cos θ / Real.sin θ) := by
        rw [Fin.sum_univ_four]
        simp only [hInv, inverseSpacetimeMetric_ksInvCoframe, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          zero_mul, add_zero, zero_add, htr2, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        simp only [inv_eq_one_div]
        ring
      simp only [Fin.reduceEq, ↓reduceIte, zero_sub, hsum]
      simp only [inv_eq_one_div]
      field_simp
    have hsw : sw 0 2 0 = Real.cos θ / (A₃ t ^ 2 * Real.sin θ) := by
      change teleparallelSuperpotential h hInv tw 0 2 0 = _
      rw [teleparallelSuperpotential_def, Finset.sum_eq_single 0]
      · rw [show hInv 0 0 = 1 by simp [hInv, ksInvCoframe_def], one_mul, h020]
      · intro ρ _ hρ
        rw [show hInv ρ 0 = 0 by simp [hInv, ksInvCoframe_def, Matrix.diagonal_apply_ne _ hρ],
          zero_mul]
      · simp
    rw [loweredSuperpotential_def, Finset.sum_eq_single 2]
    · rw [Finset.sum_eq_single 2]
      · rw [show etaMatrix 2 2 = -1 by simp [etaMatrix_def],
          show h 2 2 = A₃ t by simp [h, ksCoframe_def], hsw]
        field_simp [hA₃, hsin]
      · intro c _ hc
        rw [show etaMatrix 2 c = 0 by rw [etaMatrix_def, Matrix.diagonal_apply_ne _ hc.symm],
          zero_mul, zero_mul]
      · simp
    · intro ν _ hν
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c = 2
      · subst hc
        rw [show h 2 ν = 0 by
            dsimp only [h]; rw [ksCoframe_def, Matrix.diagonal_apply_ne _ hν.symm],
          mul_zero, zero_mul]
      · rw [show etaMatrix 2 c = 0 by
            rw [etaMatrix_def, Matrix.diagonal_apply_ne _ (Ne.symm hc)],
          zero_mul, zero_mul]
    · simp
  have hlow20 : loweredSuperpotential h sw 0 2 0 = 0 := by
    have h200 : teleparallelCoordSuperpotential h hInv tw 2 0 0 = 0 := by
      have hK2 : teleparallelContortion h hInv tw 0 0 2 = 0 := by
        rw [teleparallelContortion_def]
        dsimp only [h, hInv]
        simp only [torsionLower_def, torsionCoord_def, Fin.sum_univ_four, htw,
          spacetimeMetric_ksCoframe, inverseSpacetimeMetric_ksInvCoframe]
        simp only [ksInvCoframe_def, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
          Fin.reduceEq, zero_ne_one, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
          mul_neg]
        ring
      rw [teleparallelCoordSuperpotential_def, hK2]
      simp
    have hsw : sw 2 0 0 = 0 := by
      change teleparallelSuperpotential h hInv tw 2 0 0 = _
      rw [teleparallelSuperpotential_def, Finset.sum_eq_single 2]
      · rw [h200, mul_zero]
      · intro ρ _ hρ
        rw [show hInv ρ 2 = 0 by simp [hInv, ksInvCoframe_def, Matrix.diagonal_apply_ne _ hρ],
          zero_mul]
      · simp
    rw [loweredSuperpotential_def, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [hsw, mul_zero]
      · intro c _ hc
        rw [show etaMatrix 0 c = 0 by rw [etaMatrix_def, Matrix.diagonal_apply_ne _ hc.symm],
          zero_mul, zero_mul]
      · simp
    · intro ν _ hν
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c = 0
      · subst hc
        rw [show h 0 ν = 0 by
            dsimp only [h]; rw [ksCoframe_def, Matrix.diagonal_apply_ne _ hν.symm],
          mul_zero, zero_mul]
      · rw [show etaMatrix 0 c = 0 by
            rw [etaMatrix_def, Matrix.diagonal_apply_ne _ (Ne.symm hc)],
          zero_mul, zero_mul]
    · simp
  rw [antisymFieldLHS_def, Fin.sum_univ_four]
  have h123 :
      (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 ∧
        (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 ∧
        (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := by
    refine ⟨rfl, rfl, rfl⟩
  have h0 : (![dT₀, 0, 0, 0] : Fin 4 → ℝ) 0 = dT₀ := rfl
  rw [h123.1, h123.2.1, h123.2.2, h0, antisymSuperpotential_def, hlow02, hlow20]
  field_simp
  ring

/-- Failure of the antisymmetric field equation Eq. (8) in the naive Weitzenböck gauge
`ω = 0` for nonlinear `F(T)` (`F_{TT} ≠ 0`, `T' ≠ 0`, `θ = π/4`): `antisymFieldLHS` is nonzero at
`(0, 2)` on the diagonal KS coframe `A₂(t) = t`, `A₃(t) = t` at `t = 1`. -/
theorem antisymFieldLHS_ksWeitzenbock_ne_zero :
    ∃ (F A₂ A₃ : ℝ → ℝ) (t θ : ℝ),
      0 < A₂ t ∧ 0 < A₃ t ∧ Real.sin θ ≠ 0 ∧
      antisymFieldLHS (ksCoframe A₂ A₃ t θ)
        (teleparallelSuperpotential (ksCoframe A₂ A₃ t θ) (ksInvCoframe A₂ A₃ t θ)
          (torsionTensor (ksCoframeDeriv A₂ A₃ t θ) 0 (ksCoframe A₂ A₃ t θ)))
        ![deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0]
        F (ksTorsionScalar A₂ A₃ t) 0 2 ≠ 0 := by
  refine ⟨fun T ↦ T ^ 2, fun s ↦ s, fun s ↦ s, 1, Real.pi / 4,
    by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.sin_pi_div_four]
    positivity
  · have hsin : Real.sin (Real.pi / 4) ≠ 0 := by
      rw [Real.sin_pi_div_four]
      positivity
    rw [antisymFieldLHS_ksWeitzenbock_02 one_ne_zero one_ne_zero hsin]
    have hF2 : deriv (deriv (fun T : ℝ ↦ T ^ 2)) (ksTorsionScalar (fun s ↦ s) (fun s ↦ s) 1) =
        2 := by
      have h1 : deriv (fun T : ℝ ↦ T ^ 2) = fun T : ℝ ↦ 2 * T := by
        ext T
        exact (hasDerivAt_pow 2 T).congr_deriv (by ring) |>.deriv
      rw [h1]
      exact (hasDerivAt_id _).const_mul 2 |>.congr_deriv (by ring) |>.deriv
    have hT : ksTorsionScalar (fun s ↦ s) (fun s ↦ s) =ᶠ[nhds (1 : ℝ)] fun s ↦ 4 / s ^ 2 := by
      filter_upwards [lt_mem_nhds one_pos] with s hs
      rw [ksTorsionScalar_def, hubbleRate_def, deriv_id'', one_div]
      field_simp [hs.ne']
      ring
    have hdT : deriv (ksTorsionScalar (fun s ↦ s) (fun s ↦ s)) 1 = -8 := by
      rw [hT.deriv_eq]
      have hpow : HasDerivAt (fun s : ℝ ↦ 4 * s⁻¹ ^ 2) (-8) 1 := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * 1) 1 :=
          (hasDerivAt_pow 2 (1 : ℝ)).congr_deriv (by ring)
        have hi : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * 1) / ((1 : ℝ) ^ 2) ^ 2) 1 :=
          hp.inv (by norm_num)
        have heq : (fun s : ℝ ↦ 4 * s⁻¹ ^ 2) = fun s ↦ 4 * (s ^ 2)⁻¹ := by
          ext s
          rw [inv_pow]
        rw [heq]
        refine (hi.const_mul 4).congr_deriv ?_
        norm_num
      have hdiv : (fun s : ℝ ↦ (4 : ℝ) / s ^ 2) = fun s ↦ 4 * s⁻¹ ^ 2 := by
        ext s
        rw [div_eq_mul_inv, inv_pow]
      rw [hdiv, hpow.deriv]
    rw [hF2, hdT, Real.cos_pi_div_four, Real.sin_pi_div_four]
    norm_num

/-- Evaluation of the symmetric covariant `F(T)` field equation right-hand side
`symFieldRHS` (Eq. (7)) on `ksEinsteinTensor`, `ksCoframe`, and
`ksSuperpotential`: it equals `diag(RHS₁₆, RHS₁₇, RHS₁₈, RHS₁₈)`. -/
theorem symFieldRHS_ksCoframe {F A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (a b : Fin 4) :
    symFieldRHS (ksEinsteinTensor A₂ A₃ t) (ksCoframe A₂ A₃ t θ)
        (ksSuperpotential A₂ A₃ δ t θ) ![deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0]
        F (ksTorsionScalar A₂ A₃ t) a b =
      Matrix.diagonal ![ksDensityFieldRHS F A₂ A₃ t, ksRadialPressureFieldRHS F A₂ A₃ t,
        ksAngularPressureFieldRHS F A₂ A₃ t, ksAngularPressureFieldRHS F A₂ A₃ t] a b := by
  have h123 :
      (![deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 ∧
        (![deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 ∧
        (![deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := by
    refine ⟨rfl, rfl, rfl⟩
  have h0 : (![deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 0 =
      deriv (ksTorsionScalar A₂ A₃) t := rfl
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
      rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) b with
      rfl | rfl | rfl | rfl <;>
    simp only [symFieldRHS_def, symSuperpotential_def, ksEinsteinTensor_def, etaMatrix_def,
      Fin.sum_univ_four, loweredSuperpotential_ksCoframe hA₂ hA₃ hsin, h123.1, h123.2.1, h123.2.2,
      h0, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero,
      zero_add, ksDensityFieldRHS_def, ksRadialPressureFieldRHS_def,
      ksAngularPressureFieldRHS_def] <;>
    ring

/-- Helper evaluating the quadratic torsion–superpotential contraction in `covariantFieldRHS`. -/
private theorem ksCovariantTorsionContract {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (hδ : δ ^ 2 = 1) (μ a : Fin 4) :
    ∑ b : Fin 4, ∑ ν : Fin 4,
        (∑ α : Fin 4, ksInvCoframe A₂ A₃ t θ α a * ksTorsion A₂ A₃ δ t θ b ν α) *
          ksSuperpotential A₂ A₃ δ t θ b ν μ =
      match μ, a with
      | 0, 0 => -2 * hubbleRate A₃ t * (hubbleRate A₃ t + 2 * hubbleRate A₂ t)
      | 1, 1 => (-2 * hubbleRate A₂ t * hubbleRate A₃ t + 2 / A₃ t ^ 2) / A₂ t
      | 2, 2 => (-hubbleRate A₃ t * (hubbleRate A₃ t + hubbleRate A₂ t) + 1 / A₃ t ^ 2) / A₃ t
      | 3, 3 =>
          (-hubbleRate A₃ t * (hubbleRate A₃ t + hubbleRate A₂ t) + 1 / A₃ t ^ 2) /
            (A₃ t * Real.sin θ)
      | _, _ => 0 := by
  have hcol : ∀ b ν, (∑ α : Fin 4, ksInvCoframe A₂ A₃ t θ α a * ksTorsion A₂ A₃ δ t θ b ν α) =
      ksInvCoframe A₂ A₃ t θ a a * ksTorsion A₂ A₃ δ t θ b ν a := by
    intro b ν
    rw [ksInvCoframe_def]
    exact Finset.sum_eq_single a (fun α _ hα ↦ by rw [Matrix.diagonal_apply_ne _ hα, zero_mul])
      (by simp)
  simp_rw [hcol]
  have hS := ksSuperpotential_formula (δ := δ) hA₂ hA₃ hsin
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ with
      rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
      rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, ksInvCoframe_def, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ksTorsion_formula, hS, hubbleRate_def, mul_zero,
      zero_mul, add_zero, zero_add]
  all_goals
    try simp only [inv_eq_one_div]
    field_simp
    try rw [hδ]
    ring

/-- Helper evaluating the spin-connection–superpotential contraction in `covariantFieldRHS`. -/
private theorem ksCovariantSpinContract {A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0) (hδ : δ ^ 2 = 1) (μ a : Fin 4) :
    ∑ b : Fin 4, ∑ ν : Fin 4, ksSpinConn δ θ b a ν * ksSuperpotential A₂ A₃ δ t θ b ν μ =
      match μ, a with
      | 0, 2 => (hubbleRate A₃ t + hubbleRate A₂ t) * Real.cos θ / (A₃ t * Real.sin θ)
      | 1, 1 => 2 / (A₂ t * A₃ t ^ 2)
      | 1, 3 => δ * Real.cos θ / (A₂ t * A₃ t ^ 2 * Real.sin θ)
      | _, _ => 0 := by
  have hS := ksSuperpotential_formula (δ := δ) hA₂ hA₃ hsin
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ with
      rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
      rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, ksSpinConn_def, hS, hubbleRate_def, mul_zero, zero_mul,
      add_zero, zero_add]
  all_goals first
    | (field_simp; done)
    | (field_simp; rw [hδ]; ring)

/-- First-principles evaluation of the full tensorial covariant `F(T)` field equation right-hand
side `covariantFieldRHS` (Eq. (6)) on `ksCoframe`, `ksInvCoframe`,
`ksDivHS`, `ksSuperpotential`, `ksTorsion`, and `ksSpinConn`: using the sign correspondence
`F_cov(T_cov) = -F(-T_cov)` (`T_cov = -T`), `h^μ_μ covariantFieldRHS = diag(RHS₁₆, -RHS₁₇,
-RHS₁₈, -RHS₁₈)`. -/
theorem covariantFieldRHS_ksCoframe {F A₂ A₃ : ℝ → ℝ} {t θ δ : ℝ}
    (hF : ContDiff ℝ 2 F) (hA₂ : A₂ t ≠ 0) (hA₃ : A₃ t ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hδ : δ ^ 2 = 1) (μ a : Fin 4) :
    ksCoframe A₂ A₃ t θ μ μ *
        covariantFieldRHS (fun x ↦ -F (-x)) (-ksTorsionScalar A₂ A₃ t)
          ![-deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0]
          (Matrix.det (ksCoframe A₂ A₃ t θ))
          (ksInvCoframe A₂ A₃ t θ)
          (ksDivHS A₂ A₃ δ t θ)
          (ksSuperpotential A₂ A₃ δ t θ)
          (ksTorsion A₂ A₃ δ t θ)
          (ksSpinConn δ θ) μ a =
      Matrix.diagonal ![ksDensityFieldRHS F A₂ A₃ t, -ksRadialPressureFieldRHS F A₂ A₃ t,
        -ksAngularPressureFieldRHS F A₂ A₃ t, -ksAngularPressureFieldRHS F A₂ A₃ t] μ a := by
  obtain ⟨hF_diff, hF_dd⟩ := diff_of_contDiff_two hF (ksTorsionScalar A₂ A₃ t)
  set T := ksTorsionScalar A₂ A₃ t
  have hdFc : deriv (fun x ↦ -F (-x)) (-T) = deriv F T := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) (-T) := (hasDerivAt_id (-T)).neg
    have h2 : HasDerivAt F (deriv F T) (-(-T)) := by
      simpa [neg_neg] using (hF_diff (ksTorsionScalar A₂ A₃ t)).hasDerivAt
    have h3 : HasDerivAt (fun x ↦ -F (-x)) (-(deriv F T * (-1))) (-T) := (h2.comp (-T) h1).neg
    simpa using h3.deriv
  have hdFc_ev : deriv (fun x ↦ -F (-x)) =ᶠ[nhds (-T)] fun x ↦ deriv F (-x) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt F (deriv F (-x)) (-x) := (hF_diff (-x)).hasDerivAt
    have h3 : HasDerivAt (fun y ↦ -F (-y)) (-(deriv F (-x) * (-1))) x := (h2.comp x h1).neg
    simpa using h3.deriv
  have hddFc : deriv (deriv (fun x ↦ -F (-x))) (-T) = -deriv (deriv F) T := by
    rw [hdFc_ev.deriv_eq]
    have h1 : HasDerivAt (fun x ↦ -x) (-1) (-T) := (hasDerivAt_id (-T)).neg
    have h2 : HasDerivAt (deriv F) (deriv (deriv F) T) (-(-T)) := by
      simpa [neg_neg] using hF_dd.hasDerivAt
    have h3 := h2.comp (-T) h1
    change HasDerivAt (fun x ↦ deriv F (-x)) (deriv (deriv F) T * (-1)) (-T) at h3
    simpa using h3.deriv
  have hS := ksSuperpotential_formula (δ := δ) hA₂ hA₃ hsin
  have hTc := ksCovariantTorsionContract hA₂ hA₃ hsin hδ μ a
  have hSc := ksCovariantSpinContract hA₂ hA₃ hsin hδ μ a
  have h123 :
      (![-deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 ∧
        (![-deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 ∧
        (![-deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := by
    refine ⟨rfl, rfl, rfl⟩
  have h0 : (![-deriv (ksTorsionScalar A₂ A₃) t, 0, 0, 0] : Fin 4 → ℝ) 0 =
      -deriv (ksTorsionScalar A₂ A₃) t := rfl
  have h4 : A₃ t * Real.sin θ ≠ 0 := mul_ne_zero hA₃ hsin
  rw [covariantFieldRHS_def, hdFc, hddFc, hTc, hSc, det_ksCoframe, ksVolume_def, Fin.sum_univ_four,
    h123.1, h123.2.1, h123.2.2, h0]
  simp only [neg_neg]
  rw [ksDensityFieldRHS_simplified, ksRadialPressureFieldRHS_def, ksAngularPressureFieldRHS_def]
  generalize F (ksTorsionScalar A₂ A₃ t) = FT
  generalize deriv F (ksTorsionScalar A₂ A₃ t) = dFT
  generalize deriv (deriv F) (ksTorsionScalar A₂ A₃ t) = ddFT
  rw [ksTorsionScalar_def]
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) μ with
      rfl | rfl | rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) a with
      rfl | rfl | rfl | rfl <;>
    simp only [ksCoframe_def, ksInvCoframe_def, ksDivHS_def, hS, hubbleRate_def,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add]
  all_goals first
    | (simp; done)
    | ((try simp only [inv_eq_one_div]); field_simp; ring)

/-! ### Contracted Bianchi Identity, Fluid Conservation Bridge, and Reduced Sign Analysis -/

/-- Exact contracted Bianchi identity for the Kantowski--Sachs `F(T)` field equation right-hand
sides:
`d/dt (ksDensityFieldRHS F A₂ A₃) t + H₂ (RHS₁₆ + RHS₁₇) + 2 H₃ (RHS₁₆ + RHS₁₈) = 0`. -/
theorem ksFieldRHS_bianchi_identity {F A₂ A₃ : ℝ → ℝ} {t : ℝ}
    (hF : ContDiff ℝ 2 F) (hA₂ : ContDiff ℝ 2 A₂) (hA₃ : ContDiff ℝ 2 A₃)
    (hA₂0 : A₂ t ≠ 0) (hA₃0 : A₃ t ≠ 0) :
    deriv (ksDensityFieldRHS F A₂ A₃) t +
        hubbleRate A₂ t * (ksDensityFieldRHS F A₂ A₃ t + ksRadialPressureFieldRHS F A₂ A₃ t) +
        2 * hubbleRate A₃ t * (ksDensityFieldRHS F A₂ A₃ t + ksAngularPressureFieldRHS F A₂ A₃ t) =
      0 := by
  obtain ⟨hF_diff, hF_dd⟩ := diff_of_contDiff_two hF (ksTorsionScalar A₂ A₃ t)
  obtain ⟨hA₂_diff, hA₂_dd⟩ := diff_of_contDiff_two hA₂ t
  obtain ⟨hA₃_diff, hA₃_dd⟩ := diff_of_contDiff_two hA₃ t
  have hdH₂ : HasDerivAt (hubbleRate A₂)
      (deriv (deriv A₂) t / A₂ t - (hubbleRate A₂ t) ^ 2) t := by
    have hfun : hubbleRate A₂ = fun s ↦ deriv A₂ s / A₂ s := funext fun _ ↦ hubbleRate_def _ _
    have hd := hA₂_dd.hasDerivAt.div (hA₂_diff t).hasDerivAt hA₂0
    change HasDerivAt (fun s ↦ deriv A₂ s / A₂ s) _ t at hd
    rw [← hfun] at hd
    refine hd.congr_deriv ?_
    rw [hubbleRate_def]
    field_simp [hA₂0]
  have hdH₃ : HasDerivAt (hubbleRate A₃)
      (deriv (deriv A₃) t / A₃ t - (hubbleRate A₃ t) ^ 2) t := by
    have hfun : hubbleRate A₃ = fun s ↦ deriv A₃ s / A₃ s := funext fun _ ↦ hubbleRate_def _ _
    have hd := hA₃_dd.hasDerivAt.div (hA₃_diff t).hasDerivAt hA₃0
    change HasDerivAt (fun s ↦ deriv A₃ s / A₃ s) _ t at hd
    rw [← hfun] at hd
    refine hd.congr_deriv ?_
    rw [hubbleRate_def]
    field_simp [hA₃0]
  have hdinvA₃2 : HasDerivAt (fun s ↦ 2 / (A₃ s) ^ 2)
      (-4 * hubbleRate A₃ t / (A₃ t) ^ 2) t := by
    have hpow : HasDerivAt (fun s ↦ (A₃ s) ^ 2) (2 * A₃ t * deriv A₃ t) t := by
      have hp : HasDerivAt (fun s ↦ (A₃ s) ^ 2) (2 * A₃ t ^ (2 - 1) * deriv A₃ t) t :=
        (hA₃_diff t).hasDerivAt.pow 2
      refine hp.congr_deriv ?_
      ring
    have hinv := hpow.inv (pow_ne_zero 2 hA₃0)
    have hdiv : (fun s ↦ (2 : ℝ) / (A₃ s) ^ 2) = fun s ↦ 2 * ((A₃ s) ^ 2)⁻¹ :=
      funext fun s ↦ div_eq_mul_inv _ _
    rw [hdiv]
    refine (hinv.const_mul 2).congr_deriv ?_
    rw [hubbleRate_def]
    field_simp [hA₃0]
    ring
  set H₂' := deriv (deriv A₂) t / A₂ t - (hubbleRate A₂ t) ^ 2
  set H₃' := deriv (deriv A₃) t / A₃ t - (hubbleRate A₃ t) ^ 2
  have hdT : HasDerivAt (ksTorsionScalar A₂ A₃)
      (4 * hubbleRate A₃ t * H₃' + 4 * H₂' * hubbleRate A₃ t + 4 * hubbleRate A₂ t * H₃' +
        4 * hubbleRate A₃ t / (A₃ t) ^ 2) t := by
    have hfun : ksTorsionScalar A₂ A₃ = fun s ↦
        2 * hubbleRate A₃ s * (hubbleRate A₃ s + 2 * hubbleRate A₂ s) - 2 / (A₃ s) ^ 2 :=
      funext fun _ ↦ ksTorsionScalar_def _ _ _
    rw [hfun]
    have hsum : HasDerivAt (fun s ↦ hubbleRate A₃ s + 2 * hubbleRate A₂ s) (H₃' + 2 * H₂') t :=
      hdH₃.add (hdH₂.const_mul 2)
    have hprod := (hdH₃.const_mul 2).mul hsum
    have h1 := hprod.sub hdinvA₃2
    refine h1.congr_deriv ?_
    ring
  have hT' : deriv (ksTorsionScalar A₂ A₃) t =
      4 * hubbleRate A₃ t * H₃' + 4 * H₂' * hubbleRate A₃ t + 4 * hubbleRate A₂ t * H₃' +
        4 * hubbleRate A₃ t / (A₃ t) ^ 2 := hdT.deriv
  have hdFT : HasDerivAt (fun s ↦ F (ksTorsionScalar A₂ A₃ s))
      (deriv F (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t) t := by
    rw [hT']
    exact (hF_diff (ksTorsionScalar A₂ A₃ t)).hasDerivAt.comp t hdT
  have hddFT : HasDerivAt (fun s ↦ deriv F (ksTorsionScalar A₂ A₃ s))
      (deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t) t := by
    rw [hT']
    exact hF_dd.hasDerivAt.comp t hdT
  have hdRHS : HasDerivAt (ksDensityFieldRHS F A₂ A₃)
      (-(1 / 2) * (deriv F (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t) +
        2 * (((deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t *
            hubbleRate A₃ t + deriv F (ksTorsionScalar A₂ A₃ t) * H₃') *
          (hubbleRate A₃ t + 2 * hubbleRate A₂ t)) +
          deriv F (ksTorsionScalar A₂ A₃ t) * hubbleRate A₃ t * (H₃' + 2 * H₂'))) t := by
    have hfun : ksDensityFieldRHS F A₂ A₃ = fun s ↦
        -(1 / 2) * F (ksTorsionScalar A₂ A₃ s) +
          2 * (deriv F (ksTorsionScalar A₂ A₃ s) * hubbleRate A₃ s *
            (hubbleRate A₃ s + 2 * hubbleRate A₂ s)) := by
      ext s
      rw [ksDensityFieldRHS_simplified]
      ring
    rw [hfun]
    have hsum : HasDerivAt (fun s ↦ hubbleRate A₃ s + 2 * hubbleRate A₂ s) (H₃' + 2 * H₂') t :=
      hdH₃.add (hdH₂.const_mul 2)
    have h1 : HasDerivAt (fun s ↦ deriv F (ksTorsionScalar A₂ A₃ s) * hubbleRate A₃ s)
        (deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t *
          hubbleRate A₃ t + deriv F (ksTorsionScalar A₂ A₃ t) * H₃') t :=
      hddFT.mul hdH₃
    have h2 : HasDerivAt
        (fun s ↦ deriv F (ksTorsionScalar A₂ A₃ s) * hubbleRate A₃ s *
          (hubbleRate A₃ s + 2 * hubbleRate A₂ s))
        ((deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t *
            hubbleRate A₃ t + deriv F (ksTorsionScalar A₂ A₃ t) * H₃') *
          (hubbleRate A₃ t + 2 * hubbleRate A₂ t) +
          deriv F (ksTorsionScalar A₂ A₃ t) * hubbleRate A₃ t * (H₃' + 2 * H₂')) t :=
      h1.mul hsum
    exact (hdFT.const_mul (-(1 / 2))).add (h2.const_mul 2)
  rw [hdRHS.deriv, ksDensityFieldRHS_def, ksRadialPressureFieldRHS_def,
    ksAngularPressureFieldRHS_def, hT']
  dsimp [H₂', H₃']
  ring

/-- Any isotropic fluid `(ρ, p ∘ ρ)` satisfying the repaired Kantowski--Sachs `F(T)` field
equations (`κ ρ = RHS₁₆`, `κ p(ρ) = RHS₁₇ = RHS₁₈`) on an open time interval `I` (with
`ContDiff ℝ 2`, `κ ≠ 0`, `A₂ ≠ 0`, `A₃ ≠ 0`) obeys `IsKSFluidConservedOn A₂ A₃ ρ p I`. -/
theorem isKSFluidConservedOn_of_ksFieldEquations {F A₂ A₃ ρ p : ℝ → ℝ} {I : Set ℝ} {κ : ℝ}
    (hI : IsOpen I) (hκ : κ ≠ 0)
    (hF : ContDiff ℝ 2 F) (hA₂ : ContDiff ℝ 2 A₂) (hA₃ : ContDiff ℝ 2 A₃)
    (hA₂0 : ∀ t ∈ I, A₂ t ≠ 0) (hA₃0 : ∀ t ∈ I, A₃ t ≠ 0)
    (hρ : ∀ t ∈ I, κ * ρ t = ksDensityFieldRHS F A₂ A₃ t)
    (hpr : ∀ t ∈ I, κ * p (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t)
    (hpt : ∀ t ∈ I, κ * p (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t) :
    IsKSFluidConservedOn A₂ A₃ ρ p I := by
  rw [isKSFluidConservedOn_iff]
  intro t ht
  have hcongr : (fun s ↦ κ * ρ s) =ᶠ[nhds t] ksDensityFieldRHS F A₂ A₃ := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hρ s hs
  have hderiv : κ * deriv ρ t = deriv (ksDensityFieldRHS F A₂ A₃) t := by
    rw [← hcongr.deriv_eq, deriv_const_mul_field]
  have hbi := ksFieldRHS_bianchi_identity hF hA₂ hA₃ (hA₂0 t ht) (hA₃0 t ht)
  rw [← hderiv, ← hρ t ht, ← hpr t ht, ← hpt t ht, hubbleRate_def, hubbleRate_def] at hbi
  have hfac :
      κ * (deriv ρ t + (deriv A₂ t / A₂ t + 2 * (deriv A₃ t / A₃ t)) * (ρ t + p (ρ t))) = 0 := by
    linear_combination hbi
  exact (mul_eq_zero.mp hfac).resolve_left hκ

/-- The purely geometric difference `G_{rp}(t) = 2 (A₂'/A₂)(A₃'/A₃) - 2 (A₃''/A₃)` between the
energy density and radial pressure geometric brackets after cancelling `1 / A₃²` and `H₃²`. -/
noncomputable def ksGeomDiff (A₂ A₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv A₂ t / A₂ t) * (deriv A₃ t / A₃ t) - 2 * (deriv (deriv A₃) t / A₃ t)

/-- Definitional expansion of `ksGeomDiff`. -/
theorem ksGeomDiff_def (A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksGeomDiff A₂ A₃ t =
      2 * (deriv A₂ t / A₂ t) * (deriv A₃ t / A₃ t) - 2 * (deriv (deriv A₃) t / A₃ t) := by rfl

/-- Adding the Kantowski--Sachs energy density and radial pressure field equation right-hand sides
cancels `(1/2)(F - T F_T)`, `1 / A₃²`, and `H₃²`, leaving `-2 F_{TT} T' H₃ + F_T G_{rp}`. -/
theorem ksDensityFieldRHS_add_ksRadialPressureFieldRHS (F A₂ A₃ : ℝ → ℝ) (t : ℝ) :
    ksDensityFieldRHS F A₂ A₃ t + ksRadialPressureFieldRHS F A₂ A₃ t =
      -2 * deriv (deriv F) (ksTorsionScalar A₂ A₃ t) *
          deriv (ksTorsionScalar A₂ A₃) t * hubbleRate A₃ t +
        deriv F (ksTorsionScalar A₂ A₃ t) * ksGeomDiff A₂ A₃ t := by
  rw [ksDensityFieldRHS_def, ksRadialPressureFieldRHS_def, ksGeomDiff_def,
    hubbleRate_def, hubbleRate_def]
  ring

/-- Under the literal printed equations `κ ρ = ksDensityFieldRHS F A₂ A₃ t` and
`-κ p_r = ksRadialPressureFieldRHS F A₂ A₃ t` with `H₃(t) ≠ 0`, isolating `F_{TT} T'` yields
`(-(κ (ρ - p_r)) + F_T G_{rp}) / (2 H₃)`. -/
theorem ks_reduced_reconstruction_relation {F A₂ A₃ : ℝ → ℝ} {κ ρ p_r t : ℝ}
    (hρ : κ * ρ = ksDensityFieldRHS F A₂ A₃ t)
    (hp : -κ * p_r = ksRadialPressureFieldRHS F A₂ A₃ t)
    (hH₃ : hubbleRate A₃ t ≠ 0) :
    deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t =
      (-(κ * (ρ - p_r)) + deriv F (ksTorsionScalar A₂ A₃ t) * ksGeomDiff A₂ A₃ t) /
        (2 * hubbleRate A₃ t) := by
  have hsum := ksDensityFieldRHS_add_ksRadialPressureFieldRHS F A₂ A₃ t
  rw [← hρ, ← hp] at hsum
  rw [eq_div_iff (mul_ne_zero two_ne_zero hH₃)]
  linarith

/-- Under the repaired radial-pressure sign convention `κ p_r = ksRadialPressureFieldRHS F A₂ A₃ t`
(so that the matter combination is `κ (ρ + p_r)` and vanishes in the Maxwell-compatible limit
`p_r = -ρ`), the logarithmic time derivative `(F_{TT} T') / F_T = ∂_t ln F_T` satisfies
`(-(κ (ρ + p_r)) + F_T G_{rp}) / (2 F_T H₃)`. -/
theorem ks_reduced_reconstruction_repaired {F A₂ A₃ : ℝ → ℝ} {κ ρ p_r t : ℝ}
    (hρ : κ * ρ = ksDensityFieldRHS F A₂ A₃ t)
    (hp : κ * p_r = ksRadialPressureFieldRHS F A₂ A₃ t)
    (hH₃ : hubbleRate A₃ t ≠ 0)
    (hFT : deriv F (ksTorsionScalar A₂ A₃ t) ≠ 0) :
    (deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t) /
        deriv F (ksTorsionScalar A₂ A₃ t) =
      (-(κ * (ρ + p_r)) + deriv F (ksTorsionScalar A₂ A₃ t) * ksGeomDiff A₂ A₃ t) /
        (2 * deriv F (ksTorsionScalar A₂ A₃ t) * hubbleRate A₃ t) := by
  have hsum := ksDensityFieldRHS_add_ksRadialPressureFieldRHS F A₂ A₃ t
  rw [← hρ, ← hp] at hsum
  have hnum :
      deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t *
        (2 * hubbleRate A₃ t) =
      -(κ * (ρ + p_r)) + deriv F (ksTorsionScalar A₂ A₃ t) * ksGeomDiff A₂ A₃ t := by
    linarith
  rw [div_eq_div_iff hFT (mul_ne_zero (mul_ne_zero two_ne_zero hFT) hH₃)]
  linear_combination deriv F (ksTorsionScalar A₂ A₃ t) * hnum

/-- In the Maxwell-compatible limit `p_r = -ρ`, the matter contribution `κ (ρ + p_r)` vanishes in
the repaired reduced reconstruction equation, leaving `(F_{TT} T') / F_T = G_{rp} / (2 H₃)`. -/
theorem ks_reduced_reconstruction_repaired_maxwell {F A₂ A₃ : ℝ → ℝ} {κ ρ t : ℝ}
    (hρ : κ * ρ = ksDensityFieldRHS F A₂ A₃ t)
    (hp : κ * (-ρ) = ksRadialPressureFieldRHS F A₂ A₃ t)
    (hH₃ : hubbleRate A₃ t ≠ 0)
    (hFT : deriv F (ksTorsionScalar A₂ A₃ t) ≠ 0) :
    (deriv (deriv F) (ksTorsionScalar A₂ A₃ t) * deriv (ksTorsionScalar A₂ A₃) t) /
        deriv F (ksTorsionScalar A₂ A₃ t) =
      ksGeomDiff A₂ A₃ t / (2 * hubbleRate A₃ t) := by
  have h := ks_reduced_reconstruction_repaired hρ hp hH₃ hFT
  rw [add_neg_cancel, mul_zero, neg_zero, zero_add] at h
  rw [h]
  field_simp [hFT, hH₃]

/-- Explicit smooth counterexample (`ContDiff ℝ 2` with `F_T > 0`, `F_{TT} > 0`, `A₂(t) = t²`,
`A₃(t) = t`, `F(T) = -2 + T²/128` at `t = 1`) showing that the literal sign
`-κ p_r = ksRadialPressureFieldRHS` in Eq. (17) is incompatible with the `∂_t ln F_T` reduced
reconstruction relation Eq. (20), both with and without dividing
`-(κ (ρ + p_r))` by `deriv F T`. -/
theorem erratum_preq_reduced_sign_counterexample :
    ∃ (F A₂ A₃ : ℝ → ℝ) (κ ρ p_r t : ℝ),
      ContDiff ℝ 2 F ∧ ContDiff ℝ 2 A₂ ∧ ContDiff ℝ 2 A₃ ∧
      0 < κ ∧ 0 < A₂ t ∧ 0 < A₃ t ∧ hubbleRate A₃ t ≠ 0 ∧
      0 < deriv F (ksTorsionScalar A₂ A₃ t) ∧
      κ * ρ = ksDensityFieldRHS F A₂ A₃ t ∧
      -κ * p_r = ksRadialPressureFieldRHS F A₂ A₃ t ∧
      deriv (fun s ↦ Real.log (deriv F (ksTorsionScalar A₂ A₃ s))) t ≠
        (κ * (ρ + p_r) + deriv F (ksTorsionScalar A₂ A₃ t) * ksGeomDiff A₂ A₃ t) /
          (2 * hubbleRate A₃ t) ∧
      deriv (fun s ↦ Real.log (deriv F (ksTorsionScalar A₂ A₃ s))) t ≠
        (-(κ * (ρ + p_r)) / deriv F (ksTorsionScalar A₂ A₃ t) + ksGeomDiff A₂ A₃ t) /
          (2 * hubbleRate A₃ t) := by
  let F : ℝ → ℝ := fun T ↦ -2 + T ^ 2 / 128
  let A₂ : ℝ → ℝ := fun s ↦ s ^ 2
  let A₃ : ℝ → ℝ := fun s ↦ s
  have hdF : deriv F = fun T ↦ T / 64 := by
    ext T
    have h := ((hasDerivAt_pow 2 T).div_const 128).const_add (-2 : ℝ)
    simpa [F] using h.congr_deriv (by ring) |>.deriv
  have hddF : deriv (deriv F) (ksTorsionScalar A₂ A₃ 1) = 1 / 64 := by
    rw [hdF]
    exact (hasDerivAt_id (ksTorsionScalar A₂ A₃ 1)).div_const 64 |>.deriv
  have hT_ev : ksTorsionScalar A₂ A₃ =ᶠ[nhds (1 : ℝ)] fun s ↦ 8 / s ^ 2 := by
    filter_upwards [lt_mem_nhds one_pos] with s hs
    have hd2 : deriv A₂ s = 2 * s := by simp [A₂]
    have hd3 : deriv A₃ s = 1 := by simp [A₃]
    rw [ksTorsionScalar_def, hubbleRate_def, hubbleRate_def, hd2, hd3]
    simp [A₂, A₃]
    field_simp [hs.ne']
    ring
  have hdT : deriv (ksTorsionScalar A₂ A₃) 1 = -16 := by
    rw [hT_ev.deriv_eq]
    have hp : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * 1) / ((1 : ℝ) ^ 2) ^ 2) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).congr_deriv (by ring)).inv (by norm_num)
    have heq : (fun s : ℝ ↦ (8 : ℝ) / s ^ 2) = fun s ↦ 8 * (s ^ 2)⁻¹ := by
      ext s
      rw [div_eq_mul_inv]
    rw [heq]
    exact ((hp.const_mul 8).congr_deriv (by norm_num)).deriv
  have hdd3 : deriv (deriv A₃) 1 = 0 := by
    rw [show deriv A₃ = fun _ ↦ (1 : ℝ) by ext s; simp [A₃]]
    exact deriv_const 1 1
  have hlog_ev : (fun s ↦ Real.log (deriv F (ksTorsionScalar A₂ A₃ s))) =ᶠ[nhds (1 : ℝ)]
      fun s ↦ Real.log (1 / (8 * s ^ 2)) := by
    filter_upwards [hT_ev] with s hs
    rw [hdF, hs]
    congr 1
    ring
  have hdlog : deriv (fun s ↦ Real.log (deriv F (ksTorsionScalar A₂ A₃ s))) 1 = -2 := by
    rw [hlog_ev.deriv_eq]
    have hinv : HasDerivAt (fun s : ℝ ↦ (8 * s ^ 2)⁻¹)
        (-(8 * (2 * 1)) / (8 * (1 : ℝ) ^ 2) ^ 2) 1 := by
      have hp : HasDerivAt (fun s : ℝ ↦ 8 * s ^ 2) (8 * (2 * 1)) 1 :=
        ((hasDerivAt_pow 2 (1 : ℝ)).congr_deriv (by ring)).const_mul 8
      exact hp.inv (by norm_num)
    have heq : (fun s : ℝ ↦ Real.log (1 / (8 * s ^ 2))) =
        fun s ↦ Real.log ((8 * s ^ 2)⁻¹) := by
      ext s
      rw [one_div]
    rw [heq]
    exact ((hinv.log (by norm_num)).congr_deriv (by norm_num)).deriv
  refine ⟨F, A₂, A₃, 1, 2, 1, 1,
    by unfold F; fun_prop, by unfold A₂; fun_prop, by unfold A₃; fun_prop,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A₃]
  · rw [hdF, hT_ev.eq_of_nhds]
    norm_num
  · rw [ksDensityFieldRHS_simplified, hdF, hT_ev.eq_of_nhds]
    simp [A₂, A₃, F]
    norm_num
  · rw [ksRadialPressureFieldRHS_def, hdT, hddF, hdF, hdd3, hT_ev.eq_of_nhds]
    simp [A₃, F]
    norm_num
  · rw [hdlog, hdF, ksGeomDiff_def, hdd3, hT_ev.eq_of_nhds]
    simp [A₂, A₃]
    norm_num
  · rw [hdlog, hdF, ksGeomDiff_def, hdd3, hT_ev.eq_of_nhds]
    simp [A₂, A₃]
    norm_num

/-- Explicit counterexample showing that for the exact Chaplygin-gas Kantowski--Sachs solution
`A₂(t) = t²`, `A₃(t) = t`, `F(T) = -2 + T²/128`, `κ = 1`, `A = 1`, `B = 1`, `α = 0` on `t > 0`,
the repaired field equations `κ ρ = RHS₁₆` and `κ (-1) = RHS₁₇ = RHS₁₈` hold identically and
satisfy `IsKSFluidConservedOn`, whereas the literal printed `-κ p = RHS₁₇, RHS₁₈` (`p = +1`)
violates fluid conservation `IsKSFluidConservedOn` at `t = 1`. -/
theorem erratum_preq_pteq_conservation_counterexample :
    ∃ (F A₂ A₃ ρ p_lit : ℝ → ℝ) (κ : ℝ),
      ContDiff ℝ 2 F ∧ ContDiff ℝ 2 A₂ ∧ ContDiff ℝ 2 A₃ ∧ 0 < κ ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < A₂ t ∧ 0 < A₃ t) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ),
        κ * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
        κ * chaplyginPressure 1 0 (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
        κ * chaplyginPressure 1 0 (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t) ∧
      IsKSFluidConservedOn A₂ A₃ ρ (chaplyginPressure 1 0) (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ),
        -κ * p_lit (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
        -κ * p_lit (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t) ∧
      ¬ IsKSFluidConservedOn A₂ A₃ ρ p_lit (Set.Ioi 0) := by
  let F : ℝ → ℝ := fun T ↦ -2 + T ^ 2 / 128
  let A₂ : ℝ → ℝ := fun s ↦ s ^ 2
  let A₃ : ℝ → ℝ := fun s ↦ s
  let ρ : ℝ → ℝ := fun s ↦ chaplyginDensityV 1 1 0 (ksVolume A₂ A₃ s)
  let p_lit : ℝ → ℝ := fun _ ↦ 1
  have hsol : ∀ t ∈ Set.Ioi (0 : ℝ),
      1 * ρ t = ksDensityFieldRHS F A₂ A₃ t ∧
      1 * chaplyginPressure 1 0 (ρ t) = ksRadialPressureFieldRHS F A₂ A₃ t ∧
      1 * chaplyginPressure 1 0 (ρ t) = ksAngularPressureFieldRHS F A₂ A₃ t := by
    have hdF : deriv F = fun T ↦ T / 64 := by
      ext T
      have h := ((hasDerivAt_pow 2 T).div_const 128).const_add (-2 : ℝ)
      simpa [F] using h.congr_deriv (by ring) |>.deriv
    have hddF : ∀ T, deriv (deriv F) T = 1 / 64 := by
      intro T
      rw [hdF]
      exact (hasDerivAt_id T).div_const 64 |>.deriv
    have hdd2 : ∀ s, deriv (deriv A₂) s = 2 := by
      intro s
      rw [show deriv A₂ = fun u ↦ 2 * u by
        ext u; exact ((hasDerivAt_pow 2 u).congr_deriv (by ring)).deriv]
      exact (hasDerivAt_id s).const_mul 2 |>.congr_deriv (by ring) |>.deriv
    have hdd3 : ∀ s, deriv (deriv A₃) s = 0 := by
      intro s
      rw [show deriv A₃ = fun _ ↦ (1 : ℝ) by ext u; exact (hasDerivAt_id u).deriv]
      exact deriv_const s 1
    have hT_all : ∀ s ∈ Set.Ioi (0 : ℝ), ksTorsionScalar A₂ A₃ s = 8 / s ^ 2 := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have hd2 : deriv A₂ s = 2 * s := ((hasDerivAt_pow 2 s).congr_deriv (by ring)).deriv
      have hd3 : deriv A₃ s = 1 := (hasDerivAt_id s).deriv
      rw [ksTorsionScalar_def, hubbleRate_def, hubbleRate_def, hd2, hd3]
      simp [A₂, A₃]
      field_simp [hs0.ne']
      ring
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hT_ev : ksTorsionScalar A₂ A₃ =ᶠ[nhds t] fun s ↦ 8 / s ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hT_all s hs
    have hdT : deriv (ksTorsionScalar A₂ A₃) t = -16 / t ^ 3 := by
      rw [hT_ev.deriv_eq]
      have hp : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
        ((hasDerivAt_pow 2 t).congr_deriv (by ring)).inv (pow_ne_zero 2 ht0.ne')
      have heq : (fun s : ℝ ↦ (8 : ℝ) / s ^ 2) = fun s ↦ 8 * (s ^ 2)⁻¹ := by
        ext s
        rw [div_eq_mul_inv]
      rw [heq]
      refine (hp.const_mul 8).congr_deriv ?_ |>.deriv
      field_simp [ht0.ne']
      ring
    have hρV : ρ t = 1 + 1 / t ^ 4 := by
      simp only [ρ, chaplyginDensityV_def, ksVolume_def, A₂, A₃, add_zero, div_one, one_mul,
        Real.rpow_one, Real.rpow_neg (by positivity : (0 : ℝ) ≤ t ^ 2 * t ^ 2)]
      rw [inv_eq_one_div]
      ring_nf
    have hpCh : chaplyginPressure 1 0 (ρ t) = -1 := by simp
    have hd2 : deriv A₂ t = 2 * t := ((hasDerivAt_pow 2 t).congr_deriv (by ring)).deriv
    have hd3 : deriv A₃ t = 1 := (hasDerivAt_id t).deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [one_mul, hρV, ksDensityFieldRHS_simplified, hT_all t ht, hdF, hubbleRate_def,
        hubbleRate_def, hd2, hd3]
      simp only [A₂, A₃, F]
      field_simp [ht0.ne']
      ring
    · rw [one_mul, hpCh, ksRadialPressureFieldRHS_def, hdT, hddF, hdF, hdd3, hT_all t ht,
        hubbleRate_def, hd3]
      simp only [A₃, F]
      field_simp [ht0.ne']
      ring
    · rw [one_mul, hpCh, ksAngularPressureFieldRHS_def, hdT, hddF, hdF, hdd2, hdd3,
        hT_all t ht, hubbleRate_def, hubbleRate_def, hd2, hd3]
      simp only [A₂, A₃, F]
      field_simp [ht0.ne']
      ring
  refine ⟨F, A₂, A₃, ρ, p_lit, 1,
    by unfold F; fun_prop, by unfold A₂; fun_prop, by unfold A₃; fun_prop,
    by norm_num, ?_, hsol, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : (0 : ℝ) < t := ht
    exact ⟨sq_pos_of_pos ht0, ht0⟩
  · exact isKSFluidConservedOn_of_ksFieldEquations isOpen_Ioi one_ne_zero
      (by unfold F; fun_prop) (by unfold A₂; fun_prop) (by unfold A₃; fun_prop)
      (fun t ht ↦ (sq_pos_of_pos ht).ne') (fun t ht ↦ (ht : 0 < t).ne')
      (fun t ht ↦ (hsol t ht).1) (fun t ht ↦ (hsol t ht).2.1) (fun t ht ↦ (hsol t ht).2.2)
  · intro t ht
    have h := hsol t ht
    have hpCh : chaplyginPressure 1 0 (ρ t) = -1 := by simp
    refine ⟨?_, ?_⟩
    · rw [← h.2.1, hpCh]
      simp [p_lit]
    · rw [← h.2.2, hpCh]
      simp [p_lit]
  · intro hcon
    rw [isKSFluidConservedOn_iff] at hcon
    have h1 := hcon 1 one_pos
    have hρ_ev : ρ =ᶠ[nhds (1 : ℝ)] fun s ↦ 1 + (s ^ 4)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s hs
      have hs0 : (0 : ℝ) < s := hs
      simp only [ρ, chaplyginDensityV_def, ksVolume_def, A₂, A₃, add_zero, div_one, one_mul,
        Real.rpow_one, Real.rpow_neg (by positivity : (0 : ℝ) ≤ s ^ 2 * s ^ 2)]
      congr 1
      ring
    have hdρ : deriv ρ 1 = -4 := by
      rw [hρ_ev.deriv_eq]
      have hp : HasDerivAt (fun s : ℝ ↦ (s ^ 4)⁻¹) (-(4 * 1 ^ 3) / ((1 : ℝ) ^ 4) ^ 2) 1 :=
        (hasDerivAt_pow 4 1).inv (by norm_num)
      exact ((hp.const_add 1).congr_deriv (by norm_num)).deriv
    have hρ1 : ρ 1 = 2 := by
      simp [ρ, A₂, A₃]
      norm_num
    have hd2 : deriv A₂ 1 = 2 := by simp [A₂]
    have hd3 : deriv A₃ 1 = 1 := by simp [A₃]
    rw [hdρ, hd2, hd3, hρ1] at h1
    simp [A₂, A₃, p_lit] at h1
    norm_num at h1

end Papers.arxiv_2607_08343
