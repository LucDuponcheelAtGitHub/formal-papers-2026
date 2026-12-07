module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Governing Thermoelastic Wave System and Constitutive Laws

This module formalizes the nonlinear coupled heat–elastic wave PDE system studied in
Manjit Singh and Radhika (`arXiv:2607.02534`), in both its divergence form and its expanded form,
together with their pointwise equivalence and the standard constitutive families.

## Main declarations

* `Papers.arxiv_2607_02534.SolvesThermoelasticDiv`,
  `Papers.arxiv_2607_02534.solvesThermoelasticDiv_iff`: divergence form of the coupled
  thermoelastic PDEs.
* `Papers.arxiv_2607_02534.SolvesThermoelastic`,
  `Papers.arxiv_2607_02534.solvesThermoelastic_iff`: expanded PDE form used for symmetry
  reductions and prolongation.
* `Papers.arxiv_2607_02534.solvesThermoelasticDiv_iff_solvesThermoelastic`,
  `Papers.arxiv_2607_02534.solvesThermoelasticDiv_iff_solvesThermoelastic_nu_zero`: exact
  equivalence between divergence and expanded forms.
* `Papers.arxiv_2607_02534.expConstitutive`,
  `Papers.arxiv_2607_02534.powerConstitutive`,
  `Papers.arxiv_2607_02534.shiftedPowerConstitutive`: exponential, power-law, and shifted
  power-law constitutive functions.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`):
  - Eq. (1): `SolvesThermoelasticDiv`, `solvesThermoelasticDiv_iff`.
  - Eq. (2): `SolvesThermoelastic`, `solvesThermoelastic_iff`,
    `solvesThermoelasticDiv_iff_solvesThermoelastic`.
  - Eq. (37), Eq. (47),
    Eq. (62): `expConstitutive`, `powerConstitutive`,
    `shiftedPowerConstitutive`.

## Formalization Notes

None in Section 1; see `SymmetryClassification.lean`, `OptimalSystems.lean`,
`InvariantExpScaling.lean`, `InvariantPowerScaling.lean`, and
`InvariantPowerTravellingWave.lean` for discrepancies in later sections.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Governing PDE Forms -/
section GoverningPDE

/-- Divergence form of the nonlinear coupled thermoelastic system at `(z, t)`:
`C(u) u_t = z ^ (-ν) * (K(u) z ^ ν u_z)_z + γ w_t` and `ρ w_tt = (E(u) w_z)_z + β u_z`. -/
def SolvesThermoelasticDiv (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (u w : ℝ → ℝ → ℝ) (z t : ℝ) :
    Prop :=
  C (u z t) * deriv (fun t' ↦ u z t') t =
    (z ^ ν)⁻¹ * deriv (fun z' ↦ K (u z' t) * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') z +
      γ * deriv (fun t' ↦ w z t') t ∧
  ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
    deriv (fun z' ↦ E (u z' t) * deriv (fun z'' ↦ w z'' t) z') z +
      β * deriv (fun z' ↦ u z' t) z

theorem solvesThermoelasticDiv_def (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (u w : ℝ → ℝ → ℝ)
    (z t : ℝ) :
    SolvesThermoelasticDiv C K E ν γ ρ β u w z t ↔
      (C (u z t) * deriv (fun t' ↦ u z t') t =
        (z ^ ν)⁻¹ * deriv (fun z' ↦ K (u z' t) * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') z +
          γ * deriv (fun t' ↦ w z t') t ∧
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
        deriv (fun z' ↦ E (u z' t) * deriv (fun z'' ↦ w z'' t) z') z +
          β * deriv (fun z' ↦ u z' t) z) := Iff.rfl

theorem solvesThermoelasticDiv_iff (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (u w : ℝ → ℝ → ℝ)
    (z t : ℝ) :
    SolvesThermoelasticDiv C K E ν γ ρ β u w z t ↔
      (C (u z t) * deriv (fun t' ↦ u z t') t =
        (z ^ ν)⁻¹ * deriv (fun z' ↦ K (u z' t) * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') z +
          γ * deriv (fun t' ↦ w z t') t ∧
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
        deriv (fun z' ↦ E (u z' t) * deriv (fun z'' ↦ w z'' t) z') z +
          β * deriv (fun z' ↦ u z' t) z) := Iff.rfl

/-- Expanded form of the nonlinear coupled thermoelastic system at `(z, t)`:
`C(u) u_t = K(u) u_zz + K'(u) u_z ^ 2 + (ν / z) K(u) u_z + γ w_t` and
`ρ w_tt = E(u) w_zz + E'(u) u_z w_z + β u_z`. -/
def SolvesThermoelastic (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (u w : ℝ → ℝ → ℝ) (z t : ℝ) : Prop :=
  C (u z t) * deriv (fun t' ↦ u z t') t =
    K (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z +
      deriv K (u z t) * (deriv (fun z' ↦ u z' t) z) ^ 2 +
      (ν / z) * K (u z t) * deriv (fun z' ↦ u z' t) z +
      γ * deriv (fun t' ↦ w z t') t ∧
  ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
    E (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z +
      deriv E (u z t) * deriv (fun z' ↦ u z' t) z * deriv (fun z' ↦ w z' t) z +
      β * deriv (fun z' ↦ u z' t) z

theorem solvesThermoelastic_def (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (u w : ℝ → ℝ → ℝ) (z t : ℝ) :
    SolvesThermoelastic C K E ν γ ρ β u w z t ↔
      (C (u z t) * deriv (fun t' ↦ u z t') t =
        K (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z +
          deriv K (u z t) * (deriv (fun z' ↦ u z' t) z) ^ 2 +
          (ν / z) * K (u z t) * deriv (fun z' ↦ u z' t) z +
          γ * deriv (fun t' ↦ w z t') t ∧
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
        E (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z +
          deriv E (u z t) * deriv (fun z' ↦ u z' t) z * deriv (fun z' ↦ w z' t) z +
          β * deriv (fun z' ↦ u z' t) z) := Iff.rfl

theorem solvesThermoelastic_iff (C K E : ℝ → ℝ) (ν γ ρ β : ℝ) (u w : ℝ → ℝ → ℝ) (z t : ℝ) :
    SolvesThermoelastic C K E ν γ ρ β u w z t ↔
      (C (u z t) * deriv (fun t' ↦ u z t') t =
        K (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z +
          deriv K (u z t) * (deriv (fun z' ↦ u z' t) z) ^ 2 +
          (ν / z) * K (u z t) * deriv (fun z' ↦ u z' t) z +
          γ * deriv (fun t' ↦ w z t') t ∧
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
        E (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z +
          deriv E (u z t) * deriv (fun z' ↦ u z' t) z * deriv (fun z' ↦ w z' t) z +
          β * deriv (fun z' ↦ u z' t) z) := Iff.rfl

private lemma deriv_radial_flux {K : ℝ → ℝ} {ν z t : ℝ} {u : ℝ → ℝ → ℝ}
    (hz : 0 < z)
    (hK : DifferentiableAt ℝ K (u z t))
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z)
    (hu_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z) :
    (z ^ ν)⁻¹ * deriv (fun z' ↦ K (u z' t) * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') z =
      K (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z +
        deriv K (u z t) * (deriv (fun z' ↦ u z' t) z) ^ 2 +
        (ν / z) * K (u z t) * deriv (fun z' ↦ u z' t) z := by
  have hKu : HasDerivAt (fun z' ↦ K (u z' t)) (deriv K (u z t) * deriv (fun z' ↦ u z' t) z) z :=
    hK.hasDerivAt.comp z hu_z.hasDerivAt
  have hzpow : HasDerivAt (fun z' : ℝ ↦ z' ^ ν) (ν * z ^ (ν - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hprod1 : HasDerivAt (fun z' ↦ K (u z' t) * z' ^ ν)
      ((deriv K (u z t) * deriv (fun z' ↦ u z' t) z) * z ^ ν +
        K (u z t) * (ν * z ^ (ν - 1))) z :=
    hKu.fun_mul hzpow
  have hprod2 : HasDerivAt (fun z' ↦ K (u z' t) * z' ^ ν * deriv (fun z'' ↦ u z'' t) z')
      (((deriv K (u z t) * deriv (fun z' ↦ u z' t) z) * z ^ ν +
          K (u z t) * (ν * z ^ (ν - 1))) * deriv (fun z'' ↦ u z'' t) z +
        (K (u z t) * z ^ ν) * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z) z :=
    hprod1.fun_mul hu_zz.hasDerivAt
  rw [hprod2.deriv]
  have hzpow_ne : z ^ ν ≠ 0 := (Real.rpow_pos_of_pos hz ν).ne'
  have hzpow_sub : z ^ (ν - 1) = z ^ ν / z := by
    rw [Real.rpow_sub hz, Real.rpow_one]
  rw [hzpow_sub]
  field_simp [hz.ne', hzpow_ne]
  ring

private lemma deriv_elastic_flux {E : ℝ → ℝ} {z t : ℝ} {u w : ℝ → ℝ → ℝ}
    (hE : DifferentiableAt ℝ E (u z t))
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z)
    (hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z) :
    deriv (fun z' ↦ E (u z' t) * deriv (fun z'' ↦ w z'' t) z') z =
      E (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z +
        deriv E (u z t) * deriv (fun z' ↦ u z' t) z * deriv (fun z' ↦ w z' t) z := by
  have hEu : HasDerivAt (fun z' ↦ E (u z' t)) (deriv E (u z t) * deriv (fun z' ↦ u z' t) z) z :=
    hE.hasDerivAt.comp z hu_z.hasDerivAt
  rw [(hEu.fun_mul hw_zz.hasDerivAt).deriv]
  ring

/-- Equivalence between the divergence form and expanded form on the radial domain `0 < z`
under differentiability of `K, E`, spatial `C²` regularity of `u`, and `w_z` differentiability. -/
theorem solvesThermoelasticDiv_iff_solvesThermoelastic {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {u w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hz : 0 < z)
    (hK : DifferentiableAt ℝ K (u z t))
    (hE : DifferentiableAt ℝ E (u z t))
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z)
    (hu_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z)
    (hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z) :
    SolvesThermoelasticDiv C K E ν γ ρ β u w z t ↔
      SolvesThermoelastic C K E ν γ ρ β u w z t := by
  rw [solvesThermoelasticDiv_iff, solvesThermoelastic_iff,
    deriv_radial_flux hz hK hu_z hu_zz, deriv_elastic_flux hE hu_z hw_zz]

/-- Planar (`ν = 0`) equivalence between the divergence and expanded forms for arbitrary `z : ℝ`.
-/
theorem solvesThermoelasticDiv_iff_solvesThermoelastic_nu_zero {C K E : ℝ → ℝ} {γ ρ β : ℝ}
    {u w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hK : DifferentiableAt ℝ K (u z t))
    (hE : DifferentiableAt ℝ E (u z t))
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z)
    (hu_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z)
    (hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z) :
    SolvesThermoelasticDiv C K E 0 γ ρ β u w z t ↔
      SolvesThermoelastic C K E 0 γ ρ β u w z t := by
  have hKu : HasDerivAt (fun z' ↦ K (u z' t)) (deriv K (u z t) * deriv (fun z' ↦ u z' t) z) z :=
    hK.hasDerivAt.comp z hu_z.hasDerivAt
  have hflux :
      deriv (fun z' ↦ K (u z' t) * z' ^ (0 : ℝ) * deriv (fun z'' ↦ u z'' t) z') z =
        K (u z t) * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z +
          deriv K (u z t) * (deriv (fun z' ↦ u z' t) z) ^ 2 := by
    have heq : (fun z' : ℝ ↦ K (u z' t) * z' ^ (0 : ℝ) * deriv (fun z'' ↦ u z'' t) z') =
        fun z' ↦ K (u z' t) * deriv (fun z'' ↦ u z'' t) z' := by
      ext z'; simp
    rw [heq, (hKu.fun_mul hu_zz.hasDerivAt).deriv]
    ring
  rw [solvesThermoelasticDiv_iff, solvesThermoelastic_iff, hflux, deriv_elastic_flux hE hu_z hw_zz]
  simp only [Real.rpow_zero, inv_one, one_mul, zero_div, zero_mul, add_zero]

end GoverningPDE

/-! ### 2. Constitutive Function Families -/
section ConstitutiveLaws

/-- Exponential constitutive law `A * exp (a * u)`. -/
@[expose] def expConstitutive (A a u : ℝ) : ℝ := A * Real.exp (a * u)

@[simp] theorem expConstitutive_apply (A a u : ℝ) :
    expConstitutive A a u = A * Real.exp (a * u) := rfl

theorem hasDerivAt_expConstitutive (A a u : ℝ) :
    HasDerivAt (expConstitutive A a) (A * a * Real.exp (a * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a u := by
    simpa using (hasDerivAt_id u).const_mul a
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (Real.exp (a * u) * a) u :=
    (Real.hasDerivAt_exp (a * u)).comp u hlin
  refine (hexp.const_mul A).congr_deriv ?_
  ring

@[simp] theorem deriv_expConstitutive (A a u : ℝ) :
    deriv (expConstitutive A a) u = A * a * Real.exp (a * u) :=
  (hasDerivAt_expConstitutive A a u).deriv

theorem differentiable_expConstitutive (A a : ℝ) :
    Differentiable ℝ (expConstitutive A a) :=
  fun u ↦ (hasDerivAt_expConstitutive A a u).differentiableAt

/-- Power-law constitutive law `A * u ^ a`. -/
@[expose] def powerConstitutive (A a u : ℝ) : ℝ := A * u ^ a

@[simp] theorem powerConstitutive_apply (A a u : ℝ) :
    powerConstitutive A a u = A * u ^ a := rfl

theorem hasDerivAt_powerConstitutive (A a : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (powerConstitutive A a) (A * a * u ^ (a - 1)) u := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * u ^ (a - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu)
  refine (hp.const_mul A).congr_deriv ?_
  ring

theorem deriv_powerConstitutive (A a : ℝ) {u : ℝ} (hu : u ≠ 0) :
    deriv (powerConstitutive A a) u = A * a * u ^ (a - 1) :=
  (hasDerivAt_powerConstitutive A a hu).deriv

theorem differentiableAt_powerConstitutive (A a : ℝ) {u : ℝ} (hu : u ≠ 0) :
    DifferentiableAt ℝ (powerConstitutive A a) u :=
  (hasDerivAt_powerConstitutive A a hu).differentiableAt

/-- Shifted power-law constitutive law `A * (q * u + n) ^ (p / q)`. -/
@[expose] def shiftedPowerConstitutive (A p q n u : ℝ) : ℝ := A * (q * u + n) ^ (p / q)

@[simp] theorem shiftedPowerConstitutive_apply (A p q n u : ℝ) :
    shiftedPowerConstitutive A p q n u = A * (q * u + n) ^ (p / q) := rfl

theorem hasDerivAt_shiftedPowerConstitutive (A p : ℝ) {q : ℝ} (hq : q ≠ 0) (n : ℝ)
    {u : ℝ} (hqun : q * u + n ≠ 0) :
    HasDerivAt (shiftedPowerConstitutive A p q n) (A * p * (q * u + n) ^ (p / q - 1)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ q * x + n) q u := by
    have h1 := ((hasDerivAt_id u).const_mul q).fun_add (hasDerivAt_const u n)
    refine h1.congr_deriv ?_
    ring
  have hp : HasDerivAt (fun x : ℝ ↦ (q * x + n) ^ (p / q))
      ((p / q) * (q * u + n) ^ (p / q - 1) * q) u :=
    HasDerivAt.comp u (Real.hasDerivAt_rpow_const (p := p / q) (Or.inl hqun)) hlin
  refine (hp.const_mul A).congr_deriv ?_
  field_simp [hq]

theorem deriv_shiftedPowerConstitutive (A p : ℝ) {q : ℝ} (hq : q ≠ 0) (n : ℝ)
    {u : ℝ} (hqun : q * u + n ≠ 0) :
    deriv (shiftedPowerConstitutive A p q n) u = A * p * (q * u + n) ^ (p / q - 1) :=
  (hasDerivAt_shiftedPowerConstitutive A p hq n hqun).deriv

end ConstitutiveLaws

/-! ### 3. Sanity Checks on Constant Equilibrium States -/
section SanityCheck

/-- Any constant thermal and displacement state `(u₀, w₀)` solves both the divergence and expanded
thermoelastic PDEs everywhere for arbitrary constitutive functions and parameters. -/
theorem const_solvesThermoelastic (C K E : ℝ → ℝ) (ν γ ρ β u₀ w₀ z t : ℝ) :
    SolvesThermoelasticDiv C K E ν γ ρ β (fun _ _ ↦ u₀) (fun _ _ ↦ w₀) z t ∧
    SolvesThermoelastic C K E ν γ ρ β (fun _ _ ↦ u₀) (fun _ _ ↦ w₀) z t := by
  rw [solvesThermoelasticDiv_iff, solvesThermoelastic_iff]
  simp

end SanityCheck

/-! ### 4. Point-Symmetry Vector Fields on `(z, t, u, w) ∈ ℝ⁴` -/
section VectorFields

/-- Time-translation generator `∂_t` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecT : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun _ ↦ ![0, 1, 0, 0]

/-- Space-translation generator `∂_z` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecZ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun _ ↦ ![1, 0, 0, 0]

/-- Displacement-translation generator `∂_w` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecW : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun _ ↦ ![0, 0, 0, 1]

/-- Linear-displacement generator `z ∂_w` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecZW : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x ↦ ![0, 0, 0, x 0]

/-- Exponential-class scaling/shift generator `X^(1)` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecX1 (p q : ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun x ↦ ![(2 * q - p) / 3 * x 0, (p + q) / 3 * x 1, 1, p * x 3]

/-- Power-law scaling generator `X^(2)` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecX2 (p : ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun x ↦ ![p * x 0, p * x 1, x 2, (p + 1) * x 3]

/-- Unified shifted-power scaling generator `X^(3)` on `(z, t, u, w) : Fin 4 → ℝ`. -/
@[expose] def vecX3 (p q n : ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun x ↦ ![p * x 0, p * x 1, q * x 2 + n, (p + q) * x 3]

@[simp] theorem vecT_apply (x : Fin 4 → ℝ) : vecT x = ![0, 1, 0, 0] := rfl
@[simp] theorem vecZ_apply (x : Fin 4 → ℝ) : vecZ x = ![1, 0, 0, 0] := rfl
@[simp] theorem vecW_apply (x : Fin 4 → ℝ) : vecW x = ![0, 0, 0, 1] := rfl
@[simp] theorem vecZW_apply (x : Fin 4 → ℝ) : vecZW x = ![0, 0, 0, x 0] := rfl
@[simp] theorem vecX1_apply (p q : ℝ) (x : Fin 4 → ℝ) :
    vecX1 p q x = ![(2 * q - p) / 3 * x 0, (p + q) / 3 * x 1, 1, p * x 3] := rfl
@[simp] theorem vecX2_apply (p : ℝ) (x : Fin 4 → ℝ) :
    vecX2 p x = ![p * x 0, p * x 1, x 2, (p + 1) * x 3] := rfl
@[simp] theorem vecX3_apply (p q n : ℝ) (x : Fin 4 → ℝ) :
    vecX3 p q n x = ![p * x 0, p * x 1, q * x 2 + n, (p + q) * x 3] := rfl

end VectorFields

end Papers.arxiv_2607_02534
