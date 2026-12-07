module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Diagonal
import Mathlib.GroupTheory.Perm.Sign

/-!
# Kruglov--Higgs Abelian Vortex Model and Cylindrical Field Configurations

This module formalizes the four-dimensional cylindrical spacetime metric and Christoffel symbols,
the static cylindrically symmetric Nielsen--Olesen ansatz, the gauge covariant derivative and
electromagnetic field strength, the Maxwell and dual invariants, the Kruglov--Higgs action density
and its effective radial reduction, and the covariant purely electric radial configuration.

## Main declarations

* `cylMetric`, `cylMetricInv`, `cylMetric_mul_inv`, `cylMetric_det`, `sqrtNegDetCyl_eq`:
  cylindrical spacetime metric `diag(1, -1, -r^2, -1)`, its inverse, determinant, and volume
  density `√(-det g) = r`.
* `partialReal`, `partialComplex`, `cylMetricAt`, `cylMetricDeriv`, `cylChristoffel`,
  `cylChristoffel_eq`: coordinate partial derivatives and Christoffel symbols of the cylindrical
  metric, showing that the only nonvanishing entries are `Γ^1_{22} = -r` and
  `Γ^2_{12} = Γ^2_{21} = 1/r`.
* `nielsenOlesenPhi`, `norm_nielsenOlesenPhi`, `nielsenOlesenA`, `gaugeCovDeriv`, `fieldStrength`,
  `gaugeCovDeriv_ansatz`, `fieldStrength_ansatz`, `higgsKineticTerm`, `higgsKineticTerm_ansatz`,
  `maxwellInvariantF`, `magneticField`, `maxwellInvariantF_ansatz`, `leviCivita4`,
  `dualFieldStrength`, `dualInvariantG`, `dualInvariantG_ansatz`: covariant Higgs derivative,
  electromagnetic field strength, Maxwell and dual invariants, and axial magnetic field on the
  Nielsen--Olesen ansatz.
* `higgsLagrangian`, `kruglovLagrangian`, `auxY`, `kruglovFluxK`, `effectiveLagrangian`,
  `fourDimLagrangian_ansatz_eq`: 4D Kruglov--Higgs Lagrangian density and reduction
  `√(-g) (L_Higgs + L_Kruglov) = r L_eff`.
* `pureElectricA`, `fieldStrength_pureElectric`, `maxwellInvariantF_pureElectric`,
  `dualInvariantG_pureElectric`: covariant purely electric radial configuration `A_t = φ_E(r)`,
  giving `ℱ = -E^2 / 2` and `𝒢 = 0`.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 2 (`\label{sec2}`): Kruglov--Higgs action, ansatz, auxiliary quantities `Y`, `K`,
    effective radial Lagrangian (`\label{eq:Seff}`), and purely electric field configuration.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

/-! ### Cylindrical Metric and Christoffel Symbols -/

/-- Cylindrical 4D spacetime metric `diag(1, -1, -r^2, -1)` in coordinates `(t, r, θ, z)`
(`0 = t`, `1 = r`, `2 = θ`, `3 = z`) with signature `(+, -, -, -)`. -/
def cylMetric (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -r ^ 2, -1]

theorem cylMetric_def (r : ℝ) :
    cylMetric r = Matrix.diagonal ![1, -1, -r ^ 2, -1] := by rfl

@[simp]
theorem cylMetric_apply (r : ℝ) (μ ν : Fin 4) :
    cylMetric r μ ν = if μ = ν then (![1, -1, -r ^ 2, -1] : Fin 4 → ℝ) μ else 0 := by
  simp [cylMetric_def, Matrix.diagonal_apply]

/-- Inverse cylindrical metric `diag(1, -1, -(r^2)⁻¹, -1)`. -/
def cylMetricInv (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -(r ^ 2)⁻¹, -1]

theorem cylMetricInv_def (r : ℝ) :
    cylMetricInv r = Matrix.diagonal ![1, -1, -(r ^ 2)⁻¹, -1] := by rfl

@[simp]
theorem cylMetricInv_apply (r : ℝ) (μ ν : Fin 4) :
    cylMetricInv r μ ν = if μ = ν then (![1, -1, -(r ^ 2)⁻¹, -1] : Fin 4 → ℝ) μ else 0 := by
  simp [cylMetricInv_def, Matrix.diagonal_apply]

/-- For `r ≠ 0`, `cylMetricInv r` is the matrix inverse of `cylMetric r`. -/
theorem cylMetric_mul_inv {r : ℝ} (hr : r ≠ 0) : cylMetric r * cylMetricInv r = 1 := by
  rw [cylMetric_def, cylMetricInv_def, Matrix.diagonal_mul_diagonal]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [hr]

/-- Determinant of `cylMetric r` equals `-r^2`. -/
theorem cylMetric_det (r : ℝ) : (cylMetric r).det = -r ^ 2 := by
  rw [cylMetric_def, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- Volume density factor `√(-det g)`. -/
def sqrtNegDetCyl (r : ℝ) : ℝ :=
  Real.sqrt (-(cylMetric r).det)

theorem sqrtNegDetCyl_def (r : ℝ) :
    sqrtNegDetCyl r = Real.sqrt (-(cylMetric r).det) := by rfl

/-- For `r ≥ 0`, `√(-det g) = r`. -/
theorem sqrtNegDetCyl_eq {r : ℝ} (hr : 0 ≤ r) : sqrtNegDetCyl r = r := by
  rw [sqrtNegDetCyl_def, cylMetric_det, neg_neg, Real.sqrt_sq hr]

/-- Coordinate partial derivative of a real-valued function on `Fin 4 → ℝ`. -/
def partialReal (φ : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ φ (Function.update x μ s)) (x μ)

theorem partialReal_def (φ : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialReal φ μ x = deriv (fun s : ℝ ↦ φ (Function.update x μ s)) (x μ) := by rfl

/-- Coordinate partial derivative of a complex-valued function on `Fin 4 → ℝ`. -/
def partialComplex (φ : (Fin 4 → ℝ) → ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ φ (Function.update x μ s)) (x μ)

theorem partialComplex_def (φ : (Fin 4 → ℝ) → ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialComplex φ μ x = deriv (fun s : ℝ ↦ φ (Function.update x μ s)) (x μ) := by rfl

/-- Metric evaluated at spacetime point `x : Fin 4 → ℝ` (depending on radial coordinate `x 1`). -/
def cylMetricAt (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  cylMetric (x 1)

theorem cylMetricAt_def (x : Fin 4 → ℝ) : cylMetricAt x = cylMetric (x 1) := by rfl

/-- Partial derivative `∂_λ g_{μν}` of the cylindrical metric. -/
def cylMetricDeriv (x : Fin 4 → ℝ) (lam μ ν : Fin 4) : ℝ :=
  partialReal (fun y ↦ cylMetricAt y μ ν) lam x

theorem cylMetricDeriv_def (x : Fin 4 → ℝ) (lam μ ν : Fin 4) :
    cylMetricDeriv x lam μ ν = partialReal (fun y ↦ cylMetricAt y μ ν) lam x := by rfl

/-- Explicit formula for all partial derivatives `∂_λ g_{μν}` of the cylindrical metric. -/
theorem cylMetricDeriv_eq (x : Fin 4 → ℝ) (lam μ ν : Fin 4) :
    cylMetricDeriv x lam μ ν = if lam = 1 ∧ μ = 2 ∧ ν = 2 then -2 * x 1 else 0 := by
  rw [cylMetricDeriv_def, partialReal_def]
  have hfn : (fun s : ℝ ↦ cylMetricAt (Function.update x lam s) μ ν) =
      if lam = 1 ∧ μ = 2 ∧ ν = 2 then (fun s : ℝ ↦ -s ^ 2)
      else (fun _ : ℝ ↦ cylMetric (x 1) μ ν) := by
    ext s
    by_cases h1 : lam = 1
    · subst h1
      fin_cases μ <;> fin_cases ν <;> simp [cylMetricAt_def]
    · simp only [h1, false_and, ↓reduceIte, cylMetricAt_def, cylMetric_apply,
        Function.update_of_ne (Ne.symm h1)]
  rw [hfn]
  split_ifs with h
  · have hd : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * x lam) (x lam) := by
      simpa [two_mul, neg_mul] using (hasDerivAt_pow 2 (x lam)).fun_neg
    rcases h with ⟨rfl, _, _⟩
    simp [hd.deriv]
  · simp

/-- Christoffel symbols `Γ^κ_{μν}` of the cylindrical metric `cylMetric`. -/
def cylChristoffel (x : Fin 4 → ℝ) (κ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ lam : Fin 4, cylMetricInv (x 1) κ lam *
    (cylMetricDeriv x μ ν lam + cylMetricDeriv x ν μ lam - cylMetricDeriv x lam μ ν)

theorem cylChristoffel_def (x : Fin 4 → ℝ) (κ μ ν : Fin 4) :
    cylChristoffel x κ μ ν =
      (1 / 2 : ℝ) * ∑ lam : Fin 4, cylMetricInv (x 1) κ lam *
        (cylMetricDeriv x μ ν lam + cylMetricDeriv x ν μ lam - cylMetricDeriv x lam μ ν) := by
  rfl

/-- Explicit values of all Christoffel symbols `Γ^κ_{μν}`: only `Γ^1_{22} = -r` and
`Γ^2_{12} = Γ^2_{21} = 1/r` are nonzero for `r = x 1 ≠ 0`. -/
theorem cylChristoffel_eq {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (κ μ ν : Fin 4) :
    cylChristoffel x κ μ ν =
      if κ = 1 ∧ μ = 2 ∧ ν = 2 then -x 1
      else if κ = 2 ∧ ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) then (x 1)⁻¹
      else 0 := by
  rw [cylChristoffel_def, Fin.sum_univ_four]
  simp only [cylMetricDeriv_eq]
  fin_cases κ <;> fin_cases μ <;> fin_cases ν <;> simp <;> field_simp [hx]

/-! ### Nielsen--Olesen Ansatz, Covariant Derivative, and Field Strength -/

/-- Static cylindrically symmetric Higgs scalar field `φ(t, r, θ, z) = f(r) * exp(i n θ)`. -/
def nielsenOlesenPhi (n : ℤ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  (f (x 1) : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)

theorem nielsenOlesenPhi_def (n : ℤ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    nielsenOlesenPhi n f x =
      (f (x 1) : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I) := by rfl

private lemma exp_phase_conj_mul_self (n : ℤ) (θ : ℝ) :
    star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
  have harg : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnorm : Complex.normSq (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) = 1 := by
    rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [← Complex.ofReal_one, ← hnorm, Complex.normSq_eq_conj_mul_self]
  rfl

/-- Norm of `nielsenOlesenPhi` when `f (x 1) ≥ 0`. -/
theorem norm_nielsenOlesenPhi {n : ℤ} {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hf : 0 ≤ f (x 1)) :
    ‖nielsenOlesenPhi n f x‖ = f (x 1) := by
  rw [nielsenOlesenPhi_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf]
  have harg : ((n : ℂ) * (x 2 : ℂ) * Complex.I) = (((n : ℝ) * x 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Static cylindrically symmetric gauge potential `A_θ = (n - a(r))/e`,
`A_t = A_r = A_z = 0`. -/
def nielsenOlesenA (n : ℤ) (e : ℝ) (a : ℝ → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  if μ = 2 then ((n : ℝ) - a (x 1)) / e else 0

theorem nielsenOlesenA_def (n : ℤ) (e : ℝ) (a : ℝ → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    nielsenOlesenA n e a x μ = if μ = 2 then ((n : ℝ) - a (x 1)) / e else 0 := by rfl

/-- Gauge covariant derivative `D_μ φ = ∂_μ φ - i e A_μ φ`. -/
def gaugeCovDeriv (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : ℂ :=
  partialComplex φ μ x - Complex.I * (e : ℂ) * (A x μ : ℂ) * φ x

theorem gaugeCovDeriv_def (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    gaugeCovDeriv e A φ μ x =
      partialComplex φ μ x - Complex.I * (e : ℂ) * (A x μ : ℂ) * φ x := by rfl

/-- Electromagnetic field strength tensor `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`. -/
def fieldStrength (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  partialReal (fun y ↦ A y ν) μ x - partialReal (fun y ↦ A y μ) ν x

theorem fieldStrength_def (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    fieldStrength A μ ν x =
      partialReal (fun y ↦ A y ν) μ x - partialReal (fun y ↦ A y μ) ν x := by rfl

/-- Explicit values of `D_μ φ` on the Nielsen--Olesen ansatz. -/
theorem gaugeCovDeriv_ansatz {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1)) (μ : Fin 4) :
    gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ x =
      if μ = 1 then (f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)
      else if μ = 2 then
        Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
          Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)
      else 0 := by
  rw [gaugeCovDeriv_def, partialComplex_def]
  by_cases h1 : μ = 1
  · subst h1
    have hfn : (fun s : ℝ ↦ nielsenOlesenPhi n f (Function.update x 1 s)) =
        fun s : ℝ ↦ (f s : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I) := by
      ext s; simp [nielsenOlesenPhi_def]
    have hc : HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) (x 1) := hf.ofReal_comp
    have hmul := hc.mul_const (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I))
    rw [hfn, hmul.deriv]
    simp [nielsenOlesenA_def]
  · by_cases h2 : μ = 2
    · subst h2
      have hfn : (fun s : ℝ ↦ nielsenOlesenPhi n f (Function.update x 2 s)) =
          fun s : ℝ ↦ (f (x 1) : ℂ) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) := by
        ext s
        simp only [nielsenOlesenPhi_def, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_self]
        ring_nf
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)))
          (Complex.exp (((n : ℂ) * Complex.I) * (x 2 : ℂ)) * ((n : ℂ) * Complex.I)) (x 2) := by
        have hid : HasDerivAt (fun s : ℝ ↦ ((n : ℂ) * Complex.I) * (s : ℂ))
            (((n : ℂ) * Complex.I) * 1) (x 2) :=
          ((hasDerivAt_id (x 2)).ofReal_comp).const_mul ((n : ℂ) * Complex.I)
        simpa using hid.cexp
      have hmul := hexp.const_mul (f (x 1) : ℂ)
      rw [hfn, hmul.deriv]
      have hec : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
      simp only [Fin.reduceEq, ↓reduceIte, nielsenOlesenA_def, nielsenOlesenPhi_def]
      push_cast
      field_simp [hec]
      ring
    · have hfn : (fun s : ℝ ↦ nielsenOlesenPhi n f (Function.update x μ s)) =
          fun _ ↦ nielsenOlesenPhi n f x := by
        ext s
        simp [nielsenOlesenPhi_def, Function.update_of_ne (Ne.symm h1),
          Function.update_of_ne (Ne.symm h2)]
      rw [hfn]
      simp [nielsenOlesenA_def, h1, h2]

/-- Explicit values of `F_{μν}` on the Nielsen--Olesen ansatz. -/
theorem fieldStrength_ansatz {n : ℤ} {e : ℝ} (he : e ≠ 0) {a : ℝ → ℝ} {a' : ℝ}
    {x : Fin 4 → ℝ} (ha : HasDerivAt a a' (x 1)) (μ ν : Fin 4) :
    fieldStrength (nielsenOlesenA n e a) μ ν x =
      if μ = 1 ∧ ν = 2 then -a' / e
      else if μ = 2 ∧ ν = 1 then a' / e
      else 0 := by
  rw [fieldStrength_def]
  have hp : ∀ lam κ : Fin 4,
      partialReal (fun y ↦ nielsenOlesenA n e a y κ) lam x =
        if lam = 1 ∧ κ = 2 then -a' / e else 0 := by
    intro lam κ
    rw [partialReal_def]
    by_cases hκ : κ = 2
    · subst hκ
      by_cases hlam : lam = 1
      · subst hlam
        have hfn : (fun s : ℝ ↦ nielsenOlesenA n e a (Function.update x 1 s) 2) =
            fun s : ℝ ↦ ((n : ℝ) - a s) / e := by
          ext s; simp [nielsenOlesenA_def]
        have hd : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - a s) / e) (-a' / e) (x 1) := by
          have hd' := (ha.const_sub (n : ℝ)).mul_const e⁻¹
          have hfn' : (fun s : ℝ ↦ ((n : ℝ) - a s) * e⁻¹) =
              fun s : ℝ ↦ ((n : ℝ) - a s) / e := by
            ext s; exact (div_eq_mul_inv _ _).symm
          rw [hfn'] at hd'
          refine hd'.congr_deriv ?_
          field_simp [he]
        rw [hfn, hd.deriv]
        simp
      · have hfn : (fun s : ℝ ↦ nielsenOlesenA n e a (Function.update x lam s) 2) =
            fun _ ↦ ((n : ℝ) - a (x 1)) / e := by
          ext s; simp [nielsenOlesenA_def, Function.update_of_ne (Ne.symm hlam)]
        rw [hfn, deriv_const']
        simp [hlam]
    · have hfn : (fun s : ℝ ↦ nielsenOlesenA n e a (Function.update x lam s) κ) = fun _ ↦ 0 := by
        ext s; simp [nielsenOlesenA_def, hκ]
      rw [hfn, deriv_const']
      simp [hκ]
  rw [hp μ ν, hp ν μ]
  fin_cases μ <;> fin_cases ν <;> simp; ring

/-- Higgs kinetic scalar `|D_μ φ|^2 = g^{μν} (D_μ φ)^* (D_ν φ)`. -/
def higgsKineticTerm (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    gInv x μ ν * (star (gaugeCovDeriv e A φ μ x) * gaugeCovDeriv e A φ ν x).re

theorem higgsKineticTerm_def (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    higgsKineticTerm gInv e A φ x =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        gInv x μ ν * (star (gaugeCovDeriv e A φ μ x) * gaugeCovDeriv e A φ ν x).re := by rfl

private lemma norm_sq_gaugeCovDeriv_1 {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1)) :
    (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x) *
      gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x).re = f' ^ 2 := by
  rw [gaugeCovDeriv_ansatz he hf 1]
  simp only [↓reduceIte]
  have hs : star ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
      ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) =
      (f' : ℂ) ^ 2 * (star (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, sq]; ring
  rw [hs, exp_phase_conj_mul_self, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_sq_gaugeCovDeriv_2 {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1)) :
    (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x) *
      gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x).re =
      a (x 1) ^ 2 * f (x 1) ^ 2 := by
  rw [gaugeCovDeriv_ansatz he hf 2]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hI : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hs : star (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
        Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
      (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
        Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) =
      ((a (x 1) : ℂ) ^ 2 * (f (x 1) : ℂ) ^ 2) *
        (star (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc
      (starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          ((f (x 1) : ℂ) * ((a (x 1) : ℂ) * -Complex.I)) *
          (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
            Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I))
        = (-Complex.I * Complex.I) * ((a (x 1) : ℂ) ^ 2 * (f (x 1) : ℂ) ^ 2) *
            ((starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by ring
      _ = ((a (x 1) : ℂ) ^ 2 * (f (x 1) : ℂ) ^ 2) *
            (star (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by
            rw [hI, one_mul]; rfl
  rw [hs, exp_phase_conj_mul_self, mul_one]
  norm_cast

/-- On the Nielsen--Olesen ansatz, `|D_μ φ|^2 = -(f')^2 - a^2 f^2 / r^2`. -/
theorem higgsKineticTerm_ansatz {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (hf : HasDerivAt f f' (x 1)) :
    higgsKineticTerm (fun y ↦ cylMetricInv (y 1)) e
        (nielsenOlesenA n e a) (nielsenOlesenPhi n f) x =
      -(f' ^ 2) - a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 := by
  rw [higgsKineticTerm_def]
  have hD := fun μ ↦ gaugeCovDeriv_ansatz (n := n) he (a := a) hf μ
  have h1 := norm_sq_gaugeCovDeriv_1 (n := n) he (a := a) hf
  have h2 := norm_sq_gaugeCovDeriv_2 (n := n) he (a := a) hf
  have h0 : gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 x = 0 := by
    simp [hD 0]
  have h3 : gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 3 x = 0 := by
    simp [hD 3]
  have hterm : ∀ μ : Fin 4, (∑ ν : Fin 4, cylMetricInv (x 1) μ ν *
      (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ x) *
        gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) ν x).re) =
      cylMetricInv (x 1) μ μ *
        (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ x).re := by
    intro μ
    refine Finset.sum_eq_single μ (fun ν _ hν ↦ ?_) (fun h ↦ absurd (Finset.mem_univ μ) h)
    rw [cylMetricInv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hν.symm, zero_mul]
  simp_rw [hterm]
  rw [Fin.sum_univ_four, h0, h3, h1, h2]
  have h11 : cylMetricInv (x 1) 1 1 = -1 := by simp [cylMetricInv_apply]
  have h22 : cylMetricInv (x 1) 2 2 = -(x 1 ^ 2)⁻¹ := by simp [cylMetricInv_apply]
  rw [h11, h22]
  simp only [star_zero, Complex.zero_re, mul_zero, add_zero, zero_add]
  field_simp [hx]
  ring

/-- Maxwell electromagnetic invariant `ℱ = (1/4) F_{μν} F^{μν}`. -/
def maxwellInvariantF (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ beta : Fin 4,
    gInv x μ α * gInv x ν beta * fieldStrength A μ ν x * fieldStrength A α beta x

theorem maxwellInvariantF_def (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    maxwellInvariantF gInv A x =
      (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ beta : Fin 4,
        gInv x μ α * gInv x ν beta * fieldStrength A μ ν x * fieldStrength A α beta x := by rfl

/-- Axial magnetic field `B = F_{rθ} / r = -a' / (e r)`. -/
def magneticField (e : ℝ) (a' r : ℝ) : ℝ :=
  -a' / (e * r)

theorem magneticField_def (e : ℝ) (a' r : ℝ) : magneticField e a' r = -a' / (e * r) := by rfl

/-- On the Nielsen--Olesen ansatz, `F_{12} / r = B` and `ℱ = B^2 / 2 = (1/2) (a' / (e r))^2`. -/
theorem maxwellInvariantF_ansatz {n : ℤ} {e : ℝ} (he : e ≠ 0) {a : ℝ → ℝ} {a' : ℝ}
    {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (ha : HasDerivAt a a' (x 1)) :
    fieldStrength (nielsenOlesenA n e a) 1 2 x / x 1 = magneticField e a' (x 1) ∧
      maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x =
        (1 / 2 : ℝ) * magneticField e a' (x 1) ^ 2 ∧
      maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x =
        (1 / 2 : ℝ) * (a' / (e * x 1)) ^ 2 := by
  have hF := fun μ ν ↦ fieldStrength_ansatz (n := n) he ha μ ν
  have hF12 : fieldStrength (nielsenOlesenA n e a) 1 2 x / x 1 = magneticField e a' (x 1) := by
    rw [hF 1 2, magneticField_def]
    simp only [Fin.isValue, true_and, ↓reduceIte]
    field_simp [he, hx]
  have hinv : maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x =
      (1 / 2 : ℝ) * (a' / (e * x 1)) ^ 2 := by
    rw [maxwellInvariantF_def]
    simp only [hF, Fin.sum_univ_four, cylMetricInv_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, and_self, false_and, and_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨hF12, ?_, hinv⟩
  rw [hinv, magneticField_def]
  ring

/-- Four-dimensional Levi-Civita symbol `ε^{μνκρ}` (equal to `±1` on permutations of `Fin 4`
and `0` on repeated indices). -/
def leviCivita4 (μ ν κ ρ : Fin 4) : ℝ :=
  let f : Fin 4 → Fin 4 := ![μ, ν, κ, ρ]
  if h : Function.Bijective f then ((Equiv.Perm.sign (Equiv.ofBijective f h) : ℤ) : ℝ) else 0

/-- Hodge dual field strength `F̃^{μν} = ε^{μνκρ} / (2 √(-g)) F_{κρ}`. -/
def dualFieldStrength (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (-(g x).det))) *
    ∑ κ : Fin 4, ∑ ρ : Fin 4, leviCivita4 μ ν κ ρ * fieldStrength A κ ρ x

/-- Dual invariant `𝒢 = (1/4) F_{μν} F̃^{μν}`. -/
def dualInvariantG (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    fieldStrength A μ ν x * dualFieldStrength g A μ ν x

theorem dualInvariantG_def (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    dualInvariantG g A x =
      (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        fieldStrength A μ ν x * dualFieldStrength g A μ ν x := by rfl

private lemma leviCivita4_self_12 (κ ρ : Fin 4)
    (h : (κ = 1 ∧ ρ = 2) ∨ (κ = 2 ∧ ρ = 1)) :
    leviCivita4 1 2 κ ρ = 0 := by
  have hnb : ¬ Function.Bijective (![1, 2, κ, ρ] : Fin 4 → Fin 4) := by
    intro hb
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h02 : (![1, 2, 1, 2] : Fin 4 → Fin 4) 0 = (![1, 2, 1, 2] : Fin 4 → Fin 4) 2 := rfl
      exact absurd (hb.1 h02) (by decide)
    · have h03 : (![1, 2, 2, 1] : Fin 4 → Fin 4) 0 = (![1, 2, 2, 1] : Fin 4 → Fin 4) 3 := rfl
      exact absurd (hb.1 h03) (by decide)
  rw [leviCivita4]
  exact dite_eq_right (fun h ↦ absurd h hnb)

private lemma leviCivita4_self_21 (κ ρ : Fin 4)
    (h : (κ = 1 ∧ ρ = 2) ∨ (κ = 2 ∧ ρ = 1)) :
    leviCivita4 2 1 κ ρ = 0 := by
  have hnb : ¬ Function.Bijective (![2, 1, κ, ρ] : Fin 4 → Fin 4) := by
    intro hb
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h03 : (![2, 1, 1, 2] : Fin 4 → Fin 4) 0 = (![2, 1, 1, 2] : Fin 4 → Fin 4) 3 := rfl
      exact absurd (hb.1 h03) (by decide)
    · have h02 : (![2, 1, 2, 1] : Fin 4 → Fin 4) 0 = (![2, 1, 2, 1] : Fin 4 → Fin 4) 2 := rfl
      exact absurd (hb.1 h02) (by decide)
  rw [leviCivita4]
  exact dite_eq_right (fun h ↦ absurd h hnb)

/-- On the purely magnetic Nielsen--Olesen ansatz, the dual invariant `𝒢` vanishes identically. -/
theorem dualInvariantG_ansatz {n : ℤ} {e : ℝ} (he : e ≠ 0) {a : ℝ → ℝ} {a' : ℝ}
    {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (ha : HasDerivAt a a' (x 1)) :
    dualInvariantG cylMetricAt (nielsenOlesenA n e a) x = 0 := by
  rw [dualInvariantG_def]
  have hF := fun μ ν ↦ fieldStrength_ansatz (n := n) he ha μ ν
  have hden : 2 * Real.sqrt (-(cylMetricAt x).det) ≠ 0 := by
    rw [cylMetricAt_def, cylMetric_det, neg_neg, Real.sqrt_sq_eq_abs]
    exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx)
  have hdual12 : dualFieldStrength cylMetricAt (nielsenOlesenA n e a) 1 2 x = 0 := by
    rw [dualFieldStrength, one_div_mul_eq_div, div_eq_iff hden, zero_mul]
    simp [hF, Fin.sum_univ_four,
      leviCivita4_self_12 1 2 (Or.inl ⟨rfl, rfl⟩),
      leviCivita4_self_12 2 1 (Or.inr ⟨rfl, rfl⟩)]
  have hdual21 : dualFieldStrength cylMetricAt (nielsenOlesenA n e a) 2 1 x = 0 := by
    rw [dualFieldStrength, one_div_mul_eq_div, div_eq_iff hden, zero_mul]
    simp [hF, Fin.sum_univ_four,
      leviCivita4_self_21 1 2 (Or.inl ⟨rfl, rfl⟩),
      leviCivita4_self_21 2 1 (Or.inr ⟨rfl, rfl⟩)]
  have hs : ∑ μ : Fin 4, ∑ ν : Fin 4,
      fieldStrength (nielsenOlesenA n e a) μ ν x *
        dualFieldStrength cylMetricAt (nielsenOlesenA n e a) μ ν x = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hF, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero,
      zero_add, true_and, false_and]
    rw [hdual12, hdual21]
    ring
  rw [hs, mul_zero]

/-! ### Kruglov--Higgs Lagrangian and Effective Radial Reduction -/

/-- Higgs Lagrangian density `L_Higgs = |D_μ φ|^2 - V(|φ|)`. -/
def higgsLagrangian (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (V : ℝ → ℝ) (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : ℝ :=
  higgsKineticTerm gInv e A φ x - V ‖φ x‖

theorem higgsLagrangian_def (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (V : ℝ → ℝ) (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) :
    higgsLagrangian gInv V e A φ x = higgsKineticTerm gInv e A φ x - V ‖φ x‖ := by rfl

/-- Kruglov nonlinear electrodynamics Lagrangian density
`L_Kruglov = (1/β) [1 - (1 + β ℱ / σ - β γ 𝒢^2 / (2σ))^σ]`. -/
def kruglovLagrangian (β γ σ Fcal Gcal : ℝ) : ℝ :=
  (1 / β) * (1 - (1 + β * Fcal / σ - β * γ * Gcal ^ 2 / (2 * σ)) ^ σ)

theorem kruglovLagrangian_def (β γ σ Fcal Gcal : ℝ) :
    kruglovLagrangian β γ σ Fcal Gcal =
      (1 / β) * (1 - (1 + β * Fcal / σ - β * γ * Gcal ^ 2 / (2 * σ)) ^ σ) := by rfl

/-- Auxiliary variable `Y = 1 + (β / σ) * (a'^2 / (2 (e r)^2))`. -/
def auxY (β σ e a' r : ℝ) : ℝ :=
  1 + (β / σ) * (a' ^ 2 / (2 * (e * r) ^ 2))

theorem auxY_def (β σ e a' r : ℝ) :
    auxY β σ e a' r = 1 + (β / σ) * (a' ^ 2 / (2 * (e * r) ^ 2)) := by rfl

/-- Kinetic gauge factor `K = (a'^2 / (e r)^2) * Y^{σ - 1}`. -/
def kruglovFluxK (β σ e a' r : ℝ) : ℝ :=
  (a' ^ 2 / (e * r) ^ 2) * (auxY β σ e a' r) ^ (σ - 1)

theorem kruglovFluxK_def (β σ e a' r : ℝ) :
    kruglovFluxK β σ e a' r = (a' ^ 2 / (e * r) ^ 2) * (auxY β σ e a' r) ^ (σ - 1) := by rfl

/-- Effective 1D radial Lagrangian density `L_eff`. -/
def effectiveLagrangian (β σ e : ℝ) (V : ℝ → ℝ) (fVal f' aVal a' r : ℝ) : ℝ :=
  -(f' ^ 2) - aVal ^ 2 * fVal ^ 2 / r ^ 2 - V fVal +
    (1 / β) * (1 - (auxY β σ e a' r) ^ σ)

theorem effectiveLagrangian_def (β σ e : ℝ) (V : ℝ → ℝ) (fVal f' aVal a' r : ℝ) :
    effectiveLagrangian β σ e V fVal f' aVal a' r =
      -(f' ^ 2) - aVal ^ 2 * fVal ^ 2 / r ^ 2 - V fVal +
        (1 / β) * (1 - (auxY β σ e a' r) ^ σ) := by rfl

/-- On the Nielsen--Olesen ansatz with `f(r) ≥ 0`, `r > 0`, `β ≠ 0`, `σ ≠ 0`, `e ≠ 0`, the 4D
Lagrangian density equals `L_eff` and `√(-g) * (L_Higgs + L_Kruglov) = r * L_eff`. -/
theorem fourDimLagrangian_ansatz_eq {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : 0 < x 1)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1)) :
    let L4 := higgsLagrangian (fun y ↦ cylMetricInv (y 1)) V e
      (nielsenOlesenA n e a) (nielsenOlesenPhi n f) x +
      kruglovLagrangian β γ σ
        (maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x)
        (dualInvariantG cylMetricAt (nielsenOlesenA n e a) x)
    L4 = effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) ∧
      sqrtNegDetCyl (x 1) * L4 =
        x 1 * effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) := by
  have hkin := higgsKineticTerm_ansatz (n := n) he (a := a) hx.ne' hf
  have hnorm := norm_nielsenOlesenPhi (n := n) hf_nonneg
  have hF := (maxwellInvariantF_ansatz (n := n) he hx.ne' ha).2.2
  have hG := dualInvariantG_ansatz (n := n) he hx.ne' ha
  have hsqrt := sqrtNegDetCyl_eq hx.le
  have hL : higgsLagrangian (fun y ↦ cylMetricInv (y 1)) V e
        (nielsenOlesenA n e a) (nielsenOlesenPhi n f) x +
        kruglovLagrangian β γ σ
          (maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x)
          (dualInvariantG cylMetricAt (nielsenOlesenA n e a) x) =
      effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) := by
    rw [higgsLagrangian_def, kruglovLagrangian_def, effectiveLagrangian_def, hkin, hnorm, hF, hG,
      auxY_def]
    congr 1
    field_simp [hβ, hσ]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, sub_zero]
  exact ⟨hL, by rw [hL, hsqrt]⟩

/-! ### Covariant Purely Electric Radial Configuration -/

/-- Purely electric radial gauge potential `A_t = φ_E(r)`, `A_r = A_θ = A_z = 0`. -/
def pureElectricA (φE : ℝ → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  if μ = 0 then φE (x 1) else 0

theorem pureElectricA_def (φE : ℝ → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    pureElectricA φE x μ = if μ = 0 then φE (x 1) else 0 := by rfl

/-- Explicit values of `F_{μν}` on the purely electric radial configuration `A_t = φ_E(r)`
with `φ_E'(r) = -E`: `F_{01} = E`, `F_{10} = -E`, and all other components vanish. -/
theorem fieldStrength_pureElectric {φE : ℝ → ℝ} {E : ℝ} {x : Fin 4 → ℝ}
    (hφ : HasDerivAt φE (-E) (x 1)) (μ ν : Fin 4) :
    fieldStrength (pureElectricA φE) μ ν x =
      if μ = 0 ∧ ν = 1 then E else if μ = 1 ∧ ν = 0 then -E else 0 := by
  rw [fieldStrength_def]
  have hp : ∀ lam κ : Fin 4,
      partialReal (fun y ↦ pureElectricA φE y κ) lam x =
        if lam = 1 ∧ κ = 0 then -E else 0 := by
    intro lam κ
    rw [partialReal_def]
    by_cases hκ : κ = 0
    · subst hκ
      by_cases hlam : lam = 1
      · subst hlam
        have hfn : (fun s : ℝ ↦ pureElectricA φE (Function.update x 1 s) 0) = φE := by
          ext s; simp [pureElectricA_def]
        rw [hfn, hφ.deriv]
        simp
      · have hfn : (fun s : ℝ ↦ pureElectricA φE (Function.update x lam s) 0) =
            fun _ ↦ φE (x 1) := by
          ext s; simp [pureElectricA_def, Function.update_of_ne (Ne.symm hlam)]
        rw [hfn, deriv_const']
        simp [hlam]
    · have hfn : (fun s : ℝ ↦ pureElectricA φE (Function.update x lam s) κ) = fun _ ↦ 0 := by
        ext s; simp [pureElectricA_def, hκ]
      rw [hfn, deriv_const']
      simp [hκ]
  rw [hp μ ν, hp ν μ]
  fin_cases μ <;> fin_cases ν <;> simp

/-- On the purely electric radial configuration with `φ_E'(r) = -E`, the Maxwell invariant
equals `ℱ = -E^2 / 2`. -/
theorem maxwellInvariantF_pureElectric {φE : ℝ → ℝ} {E : ℝ} {x : Fin 4 → ℝ}
    (hφ : HasDerivAt φE (-E) (x 1)) :
    maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (pureElectricA φE) x = -(E ^ 2 / 2) := by
  have hF := fun μ ν ↦ fieldStrength_pureElectric hφ μ ν
  rw [maxwellInvariantF_def]
  simp only [hF, Fin.sum_univ_four, cylMetricInv_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add, and_self, false_and, and_false,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma leviCivita4_self_01 (κ ρ : Fin 4)
    (h : (κ = 0 ∧ ρ = 1) ∨ (κ = 1 ∧ ρ = 0)) :
    leviCivita4 0 1 κ ρ = 0 := by
  have hnb : ¬ Function.Bijective (![0, 1, κ, ρ] : Fin 4 → Fin 4) := by
    intro hb
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h02 : (![0, 1, 0, 1] : Fin 4 → Fin 4) 0 = (![0, 1, 0, 1] : Fin 4 → Fin 4) 2 := rfl
      exact absurd (hb.1 h02) (by decide)
    · have h03 : (![0, 1, 1, 0] : Fin 4 → Fin 4) 0 = (![0, 1, 1, 0] : Fin 4 → Fin 4) 3 := rfl
      exact absurd (hb.1 h03) (by decide)
  rw [leviCivita4]
  exact dite_eq_right (fun h ↦ absurd h hnb)

private lemma leviCivita4_self_10 (κ ρ : Fin 4)
    (h : (κ = 0 ∧ ρ = 1) ∨ (κ = 1 ∧ ρ = 0)) :
    leviCivita4 1 0 κ ρ = 0 := by
  have hnb : ¬ Function.Bijective (![1, 0, κ, ρ] : Fin 4 → Fin 4) := by
    intro hb
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h03 : (![1, 0, 0, 1] : Fin 4 → Fin 4) 0 = (![1, 0, 0, 1] : Fin 4 → Fin 4) 3 := rfl
      exact absurd (hb.1 h03) (by decide)
    · have h02 : (![1, 0, 1, 0] : Fin 4 → Fin 4) 0 = (![1, 0, 1, 0] : Fin 4 → Fin 4) 2 := rfl
      exact absurd (hb.1 h02) (by decide)
  rw [leviCivita4]
  exact dite_eq_right (fun h ↦ absurd h hnb)

/-- On the purely electric radial configuration (`x 1 ≠ 0`), the dual invariant `𝒢` vanishes
identically. -/
theorem dualInvariantG_pureElectric {φE : ℝ → ℝ} {E : ℝ} {x : Fin 4 → ℝ}
    (hx : x 1 ≠ 0) (hφ : HasDerivAt φE (-E) (x 1)) :
    dualInvariantG cylMetricAt (pureElectricA φE) x = 0 := by
  rw [dualInvariantG_def]
  have hF := fun μ ν ↦ fieldStrength_pureElectric hφ μ ν
  have hden : 2 * Real.sqrt (-(cylMetricAt x).det) ≠ 0 := by
    rw [cylMetricAt_def, cylMetric_det, neg_neg, Real.sqrt_sq_eq_abs]
    exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx)
  have hdual01 : dualFieldStrength cylMetricAt (pureElectricA φE) 0 1 x = 0 := by
    rw [dualFieldStrength, one_div_mul_eq_div, div_eq_iff hden, zero_mul]
    simp [hF, Fin.sum_univ_four,
      leviCivita4_self_01 0 1 (Or.inl ⟨rfl, rfl⟩),
      leviCivita4_self_01 1 0 (Or.inr ⟨rfl, rfl⟩)]
  have hdual10 : dualFieldStrength cylMetricAt (pureElectricA φE) 1 0 x = 0 := by
    rw [dualFieldStrength, one_div_mul_eq_div, div_eq_iff hden, zero_mul]
    simp [hF, Fin.sum_univ_four,
      leviCivita4_self_10 0 1 (Or.inl ⟨rfl, rfl⟩),
      leviCivita4_self_10 1 0 (Or.inr ⟨rfl, rfl⟩)]
  have hs : ∑ μ : Fin 4, ∑ ν : Fin 4,
      fieldStrength (pureElectricA φE) μ ν x *
        dualFieldStrength cylMetricAt (pureElectricA φE) μ ν x = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hF, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero,
      zero_add, true_and, false_and]
    rw [hdual01, hdual10]
    ring
  rw [hs, mul_zero]

end Papers.arxiv_2609_08111
end
