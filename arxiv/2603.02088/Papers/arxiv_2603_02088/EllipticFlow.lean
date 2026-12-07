module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clayton Shonkwiler, "Looping Animations
   Using the Modular Flow and Elliptic Functions", arXiv:2603.02088 (v2),
   https://arxiv.org/abs/2603.02088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02088.ModularFlow
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.Real.GoldenRatio
public import PaperLib.Analysis.SpecialFunctions.WeierstrassEllipticField
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Complex

import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta

/-!
# Elliptic Functions and Quasi-Periodic Functions Along the Modular Flow

This module formalizes Section "Elliptic Functions" of Clayton Shonkwiler's paper
*"Looping Animations Using the Modular Flow and Elliptic Functions"* (`arXiv:2603.02088v2`).

## Main declarations

* `Papers.arxiv_2603_02088.vecToComplex`, `Papers.arxiv_2603_02088.modularFlowComplex`,
  `Papers.arxiv_2603_02088.modularFlowPeriodPair`,
  `Papers.arxiv_2603_02088.periodPairOfMatrix`:
  identification of `ℝ²` (`Fin 2 → ℝ`) with `ℂ`, the additive `ℝ`-action of the modular flow on
  complex period pairs, and periodicity of
  `(modularFlowPeriodPair t₀ (periodPairOfMatrix hU)).lattice` from solutions to
  `U B = diag(e^{t₀}, e^{-t₀}) U`.
* `Papers.arxiv_2603_02088.isElliptic_iff_double_periodic`,
  `Papers.arxiv_2603_02088.modularFlowWeierstrassP`,
  `Papers.arxiv_2603_02088.modularFlowDerivWeierstrassP`,
  `Papers.arxiv_2603_02088.ellipticRatFuncPair`,
  `Papers.arxiv_2603_02088.modularFlowElliptic`:
  the Weierstrass `℘`-function and its derivative along the modular flow, unique rational-function
  representation `f = R₁(℘_L) + ℘'_L R₂(℘_L)` of any `L`-elliptic function `f`, the induced
  `ℝ`-action `t ↦ R₁(℘_{t · Λ}) + ℘'_{t · Λ} R₂(℘_{t · Λ})`, and its `t₀`-periodicity whenever
  `(t₀ · Λ) = Λ`.
* `Papers.arxiv_2603_02088.jacobiCn_add_two_mul_legendreK`,
  `Papers.arxiv_2603_02088.jacobiCn_add_four_mul_legendreK`,
  `Papers.arxiv_2603_02088.jacobiCn_add_two_mul_I_mul_legendreK'`,
  `Papers.arxiv_2603_02088.jacobiCn_add_four_mul_I_mul_legendreK'`,
  `Papers.arxiv_2603_02088.jacobiCn_add_two_mul_legendreK_add_two_mul_I_mul_legendreK'`:
  double periodicity and half-period sign flips of the Jacobi elliptic cosine `cn(z, k)`.
* `Papers.arxiv_2603_02088.modularFlowWeierstrassSigma`,
  `Papers.arxiv_2603_02088.weierstrassSigma_quasiPeriodic`,
  `Papers.arxiv_2603_02088.deriv_logDeriv_weierstrassSigma`,
  `Papers.arxiv_2603_02088.deriv_deriv_of_cexp_eq_weierstrassSigma`,
  `Papers.arxiv_2603_02088.modularFlowWeierstrassSigma_periodic`,
  `Papers.arxiv_2603_02088.goldenRatioPeriodPair_ellipticFlow_periodic`:
  the Weierstrass `σ`-function, its quasi-periodicity and implicit ODE `(ln σ_Λ)'' = -℘_Λ`,
  periodicity of `σ_{t · Λ}` along periodic modular-flow orbits, and joint instantiation on the
  golden-ratio hyperbolic orbit.

## Source correspondence

* Section "Elliptic Functions", including Equation (2), Figure 3 (Figures 3(a), 3(b), and 3(c)),
  and Figure 4.
-/

public section

noncomputable section

open Complex Filter Matrix Module Polynomial Set Submodule Topology
open scoped MatrixGroups PeriodPair

namespace Papers.arxiv_2603_02088

/-! ### Identification of `ℝ²` with `ℂ` and Modular Flow on `PeriodPair` -/

private def vecToComplexLinearEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  invFun z := ![z.re, z.im]
  map_add' v w := by
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp

/-- Continuous `ℝ`-linear isomorphism identifying `ℝ²` (`Fin 2 → ℝ`) with `ℂ` via
`(x, y) ↦ x + y i`. -/
def vecToComplex : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  vecToComplexLinearEquiv.toContinuousLinearEquiv

/-- Definitional unfolding of `vecToComplex`. -/
theorem vecToComplex_def :
    (vecToComplex : (Fin 2 → ℝ) → ℂ) = fun v ↦ (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  (rfl)

@[simp]
theorem vecToComplex_apply (v : Fin 2 → ℝ) :
    vecToComplex v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  (rfl)

theorem vecToComplex_re (v : Fin 2 → ℝ) : (vecToComplex v).re = v 0 := by
  simp

theorem vecToComplex_im (v : Fin 2 → ℝ) : (vecToComplex v).im = v 1 := by
  simp

@[simp]
theorem vecToComplex_symm_apply (z : ℂ) : vecToComplex.symm z = ![z.re, z.im] :=
  (rfl)

@[simp]
theorem vecToComplex_symm_zero_apply (z : ℂ) : vecToComplex.symm z 0 = z.re :=
  (rfl)

@[simp]
theorem vecToComplex_symm_one_apply (z : ℂ) : vecToComplex.symm z 1 = z.im :=
  (rfl)

/-- Action of the modular flow at time `t : ℝ` on `z : ℂ`, corresponding to
`(x, y) ↦ (e^t x, e^{-t} y)` under `vecToComplex`. -/
def modularFlowComplex (t : ℝ) (z : ℂ) : ℂ :=
  ((Real.exp t * z.re : ℝ) : ℂ) + ((Real.exp (-t) * z.im : ℝ) : ℂ) * Complex.I

/-- Definitional unfolding of `modularFlowComplex`. -/
theorem modularFlowComplex_def (t : ℝ) (z : ℂ) :
    modularFlowComplex t z =
      ((Real.exp t * z.re : ℝ) : ℂ) + ((Real.exp (-t) * z.im : ℝ) : ℂ) * Complex.I :=
  (rfl)

@[simp]
theorem modularFlowComplex_re (t : ℝ) (z : ℂ) :
    (modularFlowComplex t z).re = Real.exp t * z.re := by
  simp [-Complex.ofReal_exp, modularFlowComplex]

@[simp]
theorem modularFlowComplex_im (t : ℝ) (z : ℂ) :
    (modularFlowComplex t z).im = Real.exp (-t) * z.im := by
  simp [-Complex.ofReal_exp, modularFlowComplex]

/-- Intertwining of `modularFlowComplex` and `modularFlowVec` under `vecToComplex`. -/
theorem modularFlowComplex_eq_vecToComplex (t : ℝ) (v : Fin 2 → ℝ) :
    modularFlowComplex t (vecToComplex v) = vecToComplex (modularFlowVec t v) := by
  apply Complex.ext <;> simp [-Complex.ofReal_exp, modularFlowVec_eq]

@[simp]
theorem modularFlowComplex_zero (z : ℂ) : modularFlowComplex 0 z = z := by
  apply Complex.ext <;> simp

theorem modularFlowComplex_add (t₁ t₂ : ℝ) (z : ℂ) :
    modularFlowComplex (t₁ + t₂) z = modularFlowComplex t₁ (modularFlowComplex t₂ z) := by
  apply Complex.ext
  · simp [Real.exp_add, mul_assoc]
  · simp only [modularFlowComplex_im]
    rw [show -(t₁ + t₂) = -t₁ + -t₂ by ring, Real.exp_add, mul_assoc]

private def modularFlowComplexLinearEquiv (t : ℝ) : ℂ ≃ₗ[ℝ] ℂ :=
  vecToComplex.symm.toLinearEquiv.trans
    ((modularFlowLinearEquiv t).trans vecToComplex.toLinearEquiv)

private lemma modularFlowComplexLinearEquiv_apply (t : ℝ) (z : ℂ) :
    modularFlowComplexLinearEquiv t z = modularFlowComplex t z := by
  apply Complex.ext <;>
    simp [-Complex.ofReal_exp, modularFlowComplexLinearEquiv, modularFlowVec_eq]

/-- The modular flow on `ℂ` preserves `ℝ`-linear independence of period pairs. -/
theorem modularFlowComplex_linearIndependent (t : ℝ) {ω₁ ω₂ : ℂ}
    (h : LinearIndependent ℝ ![ω₁, ω₂]) :
    LinearIndependent ℝ ![modularFlowComplex t ω₁, modularFlowComplex t ω₂] := by
  have hcomp :
      (modularFlowComplexLinearEquiv t ∘ ![ω₁, ω₂]) =
        ![modularFlowComplex t ω₁, modularFlowComplex t ω₂] := by
    ext i
    fin_cases i <;> simp [modularFlowComplexLinearEquiv_apply]
  rw [← hcomp]
  exact ((modularFlowComplexLinearEquiv t).toLinearMap.linearIndependent_iff
    (LinearEquiv.ker _)).mpr h

/-- Action of the modular flow at time `t : ℝ` on a complex `PeriodPair`. -/
def modularFlowPeriodPair (t : ℝ) (L : PeriodPair) : PeriodPair where
  ω₁ := modularFlowComplex t L.ω₁
  ω₂ := modularFlowComplex t L.ω₂
  indep := modularFlowComplex_linearIndependent t L.indep

@[simp]
theorem modularFlowPeriodPair_ω₁ (t : ℝ) (L : PeriodPair) :
    (modularFlowPeriodPair t L).ω₁ = modularFlowComplex t L.ω₁ :=
  (rfl)

@[simp]
theorem modularFlowPeriodPair_ω₂ (t : ℝ) (L : PeriodPair) :
    (modularFlowPeriodPair t L).ω₂ = modularFlowComplex t L.ω₂ :=
  (rfl)

@[simp]
theorem modularFlowPeriodPair_zero (L : PeriodPair) :
    modularFlowPeriodPair 0 L = L :=
  PeriodPair.ext (by simp) (by simp)

theorem modularFlowPeriodPair_add (t₁ t₂ : ℝ) (L : PeriodPair) :
    modularFlowPeriodPair (t₁ + t₂) L =
      modularFlowPeriodPair t₁ (modularFlowPeriodPair t₂ L) :=
  PeriodPair.ext (modularFlowComplex_add t₁ t₂ L.ω₁) (modularFlowComplex_add t₁ t₂ L.ω₂)

private lemma modularFlowPeriodPair_lattice_eq_map (t : ℝ) (L : PeriodPair) :
    (modularFlowPeriodPair t L).lattice =
      L.lattice.map ((modularFlowComplexLinearEquiv t).toLinearMap.restrictScalars ℤ) := by
  rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
  simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    modularFlowComplexLinearEquiv_apply]
  rfl

/-- If two period pairs generate the same lattice in `ℂ`, so do their modular-flow images at
any time `t : ℝ`. -/
theorem modularFlowPeriodPair_lattice_congr (t : ℝ) {L₁ L₂ : PeriodPair}
    (h : L₁.lattice = L₂.lattice) :
    (modularFlowPeriodPair t L₁).lattice = (modularFlowPeriodPair t L₂).lattice := by
  rw [modularFlowPeriodPair_lattice_eq_map, modularFlowPeriodPair_lattice_eq_map, h]

/-- If `(modularFlowPeriodPair t₀ L).lattice = L.lattice`, then the lattice of
`modularFlowPeriodPair t L` is `t₀`-periodic in `t`. -/
theorem modularFlowPeriodPair_lattice_add_of_lattice_eq {t₀ : ℝ} {L : PeriodPair}
    (h₀ : (modularFlowPeriodPair t₀ L).lattice = L.lattice) (t : ℝ) :
    (modularFlowPeriodPair (t + t₀) L).lattice = (modularFlowPeriodPair t L).lattice := by
  rw [modularFlowPeriodPair_add]
  exact modularFlowPeriodPair_lattice_congr t h₀

private lemma linearIndependent_cols_complex {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    LinearIndependent ℝ
      ![vecToComplex (fun i ↦ U i 0), vecToComplex (fun i ↦ U i 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, vecToComplex_re, vecToComplex_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hU
  have ha_mul : (U 0 0 * U 1 1 - U 0 1 * U 1 0) * a = 0 := by
    linear_combination U 1 1 * hre - U 0 1 * him
  have hb_mul : (U 0 0 * U 1 1 - U 0 1 * U 1 0) * b = 0 := by
    linear_combination -U 1 0 * hre + U 0 0 * him
  exact ⟨(mul_eq_zero.mp ha_mul).resolve_left hdet, (mul_eq_zero.mp hb_mul).resolve_left hdet⟩

/-- The complex `PeriodPair` formed by the two columns of an invertible `2 × 2` real matrix `U`
under `vecToComplex`. -/
def periodPairOfMatrix {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) : PeriodPair where
  ω₁ := vecToComplex (fun i ↦ U i 0)
  ω₂ := vecToComplex (fun i ↦ U i 1)
  indep := linearIndependent_cols_complex hU

@[simp]
theorem periodPairOfMatrix_ω₁ {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    (periodPairOfMatrix hU).ω₁ = vecToComplex (fun i ↦ U i 0) :=
  (rfl)

@[simp]
theorem periodPairOfMatrix_ω₂ {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    (periodPairOfMatrix hU).ω₂ = vecToComplex (fun i ↦ U i 1) :=
  (rfl)

/-- The complex period lattice of `periodPairOfMatrix hU` is the image of `colLattice U` under
`vecToComplex`. -/
theorem periodPairOfMatrix_lattice {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    (periodPairOfMatrix hU).lattice =
      (colLattice U).map (vecToComplex.toLinearMap.restrictScalars ℤ) := by
  rw [PeriodPair.lattice, colLattice_def, Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_range,
    Fin.exists_fin_two, LinearMap.coe_restrictScalars, periodPairOfMatrix_ω₁,
    periodPairOfMatrix_ω₂]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Compatibility of `modularFlowPeriodPair` with `modularFlowLattice` on `colLattice U`. -/
theorem modularFlowPeriodPair_periodPairOfMatrix_lattice {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U.det ≠ 0) (t : ℝ) :
    (modularFlowPeriodPair t (periodPairOfMatrix hU)).lattice =
      (modularFlowLattice t (colLattice U)).map (vecToComplex.toLinearMap.restrictScalars ℤ) := by
  rw [modularFlowPeriodPair_lattice_eq_map, periodPairOfMatrix_lattice, modularFlowLattice_def]
  ext z
  simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    modularFlowComplexLinearEquiv_apply, modularFlowLinearEquiv_apply]
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨modularFlowVec t v, ⟨v, hv, rfl⟩, (modularFlowComplex_eq_vecToComplex t v).symm⟩
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨vecToComplex v, ⟨v, hv, rfl⟩, modularFlowComplex_eq_vecToComplex t v⟩

/-- Every solution `U B = diag(e^{t₀}, e^{-t₀}) U` with `B ∈ SL(2, ℤ)` and `det U ≠ 0` yields a
`t₀`-periodic complex lattice `(modularFlowPeriodPair t₀ (periodPairOfMatrix hU)).lattice`. -/
theorem modularFlowPeriodPair_lattice_eq_of_matrixEq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U.det ≠ 0) {B : SL(2, ℤ)} {t₀ : ℝ} (h : modularOrbitMatrixEq U B t₀) :
    (modularFlowPeriodPair t₀ (periodPairOfMatrix hU)).lattice =
      (periodPairOfMatrix hU).lattice := by
  rw [modularFlowPeriodPair_periodPairOfMatrix_lattice, periodPairOfMatrix_lattice,
    modularFlowLattice_eq_self_of_matrixEq h]

/-! ### Elliptic Functions, Weierstrass `℘_L`, and Induced Periodic `ℝ`-Action -/

/-- A function `f : ℂ → ℂ` is `L`-elliptic iff it is meromorphic on `ℂ` and satisfies
`f (z + L.ω₁) = f z = f (z + L.ω₂)` for all `z : ℂ`. -/
theorem isElliptic_iff_double_periodic {L : PeriodPair} {f : ℂ → ℂ} :
    L.IsElliptic f ↔ Meromorphic f ∧ ∀ z : ℂ, f (z + L.ω₁) = f z ∧ f z = f (z + L.ω₂) := by
  rw [PeriodPair.isElliptic_iff_periods]
  refine ⟨fun ⟨hm, h₁, h₂⟩ ↦ ⟨hm, fun z ↦ ⟨h₁ z, (h₂ z).symm⟩⟩,
    fun ⟨hm, h⟩ ↦ ⟨hm, fun z ↦ (h z).1, fun z ↦ (h z).2.symm⟩⟩

/-- The Weierstrass `℘`-function along the modular flow: `t • ℘_L := ℘_{t • L}`. -/
def modularFlowWeierstrassP (t : ℝ) (L : PeriodPair) : ℂ → ℂ :=
  ℘[modularFlowPeriodPair t L]

/-- Definitional unfolding of `modularFlowWeierstrassP`. -/
theorem modularFlowWeierstrassP_def (t : ℝ) (L : PeriodPair) :
    modularFlowWeierstrassP t L = ℘[modularFlowPeriodPair t L] :=
  (rfl)

@[simp]
theorem modularFlowWeierstrassP_apply (t : ℝ) (L : PeriodPair) (z : ℂ) :
    modularFlowWeierstrassP t L z = ℘[modularFlowPeriodPair t L] z :=
  (rfl)

@[simp]
theorem modularFlowWeierstrassP_zero (L : PeriodPair) :
    modularFlowWeierstrassP 0 L = ℘[L] := by
  simp [modularFlowWeierstrassP]

/-- The derivative `℘'` of the Weierstrass `℘`-function along the modular flow:
`t • ℘'_L := ℘'_{t • L}`. -/
def modularFlowDerivWeierstrassP (t : ℝ) (L : PeriodPair) : ℂ → ℂ :=
  ℘'[modularFlowPeriodPair t L]

/-- Definitional unfolding of `modularFlowDerivWeierstrassP`. -/
theorem modularFlowDerivWeierstrassP_def (t : ℝ) (L : PeriodPair) :
    modularFlowDerivWeierstrassP t L = ℘'[modularFlowPeriodPair t L] :=
  (rfl)

@[simp]
theorem modularFlowDerivWeierstrassP_apply (t : ℝ) (L : PeriodPair) (z : ℂ) :
    modularFlowDerivWeierstrassP t L z = ℘'[modularFlowPeriodPair t L] z :=
  (rfl)

@[simp]
theorem modularFlowDerivWeierstrassP_zero (L : PeriodPair) :
    modularFlowDerivWeierstrassP 0 L = ℘'[L] := by
  simp [modularFlowDerivWeierstrassP]

/-- Whenever `(t₀ • L).lattice = L.lattice`, the family `t ↦ ℘_{t • L}` is `t₀`-periodic. -/
theorem modularFlowWeierstrassP_periodic {t₀ : ℝ} {L : PeriodPair}
    (h₀ : (modularFlowPeriodPair t₀ L).lattice = L.lattice) (t : ℝ) :
    modularFlowWeierstrassP (t + t₀) L = modularFlowWeierstrassP t L := by
  rw [modularFlowWeierstrassP_def, modularFlowWeierstrassP_def]
  exact PeriodPair.weierstrassP_eq_of_lattice_eq
    (modularFlowPeriodPair_lattice_add_of_lattice_eq h₀ t)

/-- Whenever `(t₀ • L).lattice = L.lattice`, the family `t ↦ ℘'_{t • L}` is `t₀`-periodic. -/
theorem modularFlowDerivWeierstrassP_periodic {t₀ : ℝ} {L : PeriodPair}
    (h₀ : (modularFlowPeriodPair t₀ L).lattice = L.lattice) (t : ℝ) :
    modularFlowDerivWeierstrassP (t + t₀) L = modularFlowDerivWeierstrassP t L := by
  rw [modularFlowDerivWeierstrassP_def, modularFlowDerivWeierstrassP_def]
  exact PeriodPair.derivWeierstrassP_eq_of_lattice_eq
    (modularFlowPeriodPair_lattice_add_of_lattice_eq h₀ t)

/-- The unique pair of rational functions `(R₁, R₂)` representing an `L`-elliptic function `f` as
`f(z) = R₁(℘_L(z)) + ℘'_L(z) R₂(℘_L(z))`. -/
def ellipticRatFuncPair {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) :
    RatFunc ℂ × RatFunc ℂ :=
  Classical.choose (L.existsUnique_ratFunc_weierstrassP_add_deriv hf)

/-- Codiscrete representation of `f` in terms of `ellipticRatFuncPair hf`. -/
theorem ellipticRatFuncPair_spec {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) :
    f =ᶠ[codiscreteWithin Set.univ]
      fun z ↦ PeriodPair.evalRatFunc (ellipticRatFuncPair hf).1 (℘[L] z) +
        ℘'[L] z * PeriodPair.evalRatFunc (ellipticRatFuncPair hf).2 (℘[L] z) :=
  (Classical.choose_spec (L.existsUnique_ratFunc_weierstrassP_add_deriv hf)).1

/-- Uniqueness of the rational-function representation pair `ellipticRatFuncPair hf`. -/
theorem ellipticRatFuncPair_unique {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f)
    {R₁ R₂ : RatFunc ℂ}
    (h : f =ᶠ[codiscreteWithin Set.univ]
      fun z ↦ PeriodPair.evalRatFunc R₁ (℘[L] z) + ℘'[L] z * PeriodPair.evalRatFunc R₂ (℘[L] z)) :
    ellipticRatFuncPair hf = (R₁, R₂) :=
  ((Classical.choose_spec (L.existsUnique_ratFunc_weierstrassP_add_deriv hf)).2 (R₁, R₂) h).symm

/-- Deformed elliptic function `z ↦ R₁(℘_{t • L}(z)) + ℘'_{t • L}(z) R₂(℘_{t • L}(z))`
associated to a rational-function pair `(R₁, R₂)`. -/
def modularFlowEllipticOfRatFunc (R₁ R₂ : RatFunc ℂ) (t : ℝ) (L : PeriodPair) (z : ℂ) : ℂ :=
  PeriodPair.evalRatFunc R₁ (℘[modularFlowPeriodPair t L] z) +
    ℘'[modularFlowPeriodPair t L] z * PeriodPair.evalRatFunc R₂ (℘[modularFlowPeriodPair t L] z)

/-- Definitional unfolding of `modularFlowEllipticOfRatFunc`. -/
theorem modularFlowEllipticOfRatFunc_def (R₁ R₂ : RatFunc ℂ) (t : ℝ) (L : PeriodPair) :
    modularFlowEllipticOfRatFunc R₁ R₂ t L =
      fun z ↦ PeriodPair.evalRatFunc R₁ (℘[modularFlowPeriodPair t L] z) +
        ℘'[modularFlowPeriodPair t L] z *
          PeriodPair.evalRatFunc R₂ (℘[modularFlowPeriodPair t L] z) :=
  (rfl)

@[simp]
theorem modularFlowEllipticOfRatFunc_apply (R₁ R₂ : RatFunc ℂ) (t : ℝ) (L : PeriodPair) (z : ℂ) :
    modularFlowEllipticOfRatFunc R₁ R₂ t L z =
      PeriodPair.evalRatFunc R₁ (℘[modularFlowPeriodPair t L] z) +
        ℘'[modularFlowPeriodPair t L] z *
          PeriodPair.evalRatFunc R₂ (℘[modularFlowPeriodPair t L] z) :=
  (rfl)

private lemma isElliptic_eval_poly_weierstrassP (L : PeriodPair) (P : ℂ[X]) :
    L.IsElliptic (fun z ↦ P.eval (℘[L] z)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      ((PeriodPair.isElliptic_weierstrassP L).pow n).const_mul a

private lemma isElliptic_evalRatFunc_weierstrassP (L : PeriodPair) (R : RatFunc ℂ) :
    L.IsElliptic (fun z ↦ PeriodPair.evalRatFunc R (℘[L] z)) := by
  simpa only [PeriodPair.evalRatFunc_def] using
    (isElliptic_eval_poly_weierstrassP L R.num).div (isElliptic_eval_poly_weierstrassP L R.denom)

/-- For every `R₁, R₂ : RatFunc ℂ` and `t : ℝ`, `modularFlowEllipticOfRatFunc R₁ R₂ t L` is
elliptic with respect to `modularFlowPeriodPair t L`. -/
theorem modularFlowEllipticOfRatFunc_isElliptic (R₁ R₂ : RatFunc ℂ) (t : ℝ) (L : PeriodPair) :
    (modularFlowPeriodPair t L).IsElliptic (modularFlowEllipticOfRatFunc R₁ R₂ t L) := by
  let Lt := modularFlowPeriodPair t L
  exact (isElliptic_evalRatFunc_weierstrassP Lt R₁).add
    ((PeriodPair.isElliptic_derivWeierstrassP Lt).mul (isElliptic_evalRatFunc_weierstrassP Lt R₂))

/-- Induced `ℝ`-action on an `L`-elliptic function `f` along the modular flow, obtained by
replacing `℘_L, ℘'_L` with `℘_{t • L}, ℘'_{t • L}` in `f = R₁(℘_L) + ℘'_L R₂(℘_L)`. -/
def modularFlowElliptic {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) (t : ℝ) : ℂ → ℂ :=
  modularFlowEllipticOfRatFunc (ellipticRatFuncPair hf).1 (ellipticRatFuncPair hf).2 t L

/-- Definitional unfolding of `modularFlowElliptic`. -/
theorem modularFlowElliptic_def {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) (t : ℝ) :
    modularFlowElliptic hf t =
      modularFlowEllipticOfRatFunc (ellipticRatFuncPair hf).1 (ellipticRatFuncPair hf).2 t L :=
  (rfl)

@[simp]
theorem modularFlowElliptic_apply {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f)
    (t : ℝ) (z : ℂ) :
    modularFlowElliptic hf t z =
      PeriodPair.evalRatFunc (ellipticRatFuncPair hf).1 (℘[modularFlowPeriodPair t L] z) +
        ℘'[modularFlowPeriodPair t L] z *
          PeriodPair.evalRatFunc (ellipticRatFuncPair hf).2 (℘[modularFlowPeriodPair t L] z) :=
  (rfl)

/-- At `t = 0`, `modularFlowElliptic hf 0` agrees codiscretely with `f`. -/
theorem modularFlowElliptic_zero_codiscrete {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f) :
    f =ᶠ[codiscreteWithin Set.univ] modularFlowElliptic hf 0 := by
  have h0 : modularFlowElliptic hf 0 =
      fun z ↦ PeriodPair.evalRatFunc (ellipticRatFuncPair hf).1 (℘[L] z) +
        ℘'[L] z * PeriodPair.evalRatFunc (ellipticRatFuncPair hf).2 (℘[L] z) := by
    ext z
    simp [modularFlowElliptic_apply]
  rw [h0]
  exact ellipticRatFuncPair_spec hf

/-- At every time `t : ℝ`, `modularFlowElliptic hf t` is elliptic with respect to
`modularFlowPeriodPair t L`. -/
theorem modularFlowElliptic_isElliptic {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f)
    (t : ℝ) :
    (modularFlowPeriodPair t L).IsElliptic (modularFlowElliptic hf t) :=
  modularFlowEllipticOfRatFunc_isElliptic _ _ t L

/-- Whenever `(t₀ • L).lattice = L.lattice`, the induced elliptic family
`t ↦ modularFlowElliptic hf t` is `t₀`-periodic. -/
theorem modularFlowElliptic_periodic {L : PeriodPair} {f : ℂ → ℂ} (hf : L.IsElliptic f)
    {t₀ : ℝ} (h₀ : (modularFlowPeriodPair t₀ L).lattice = L.lattice) (t : ℝ) :
    modularFlowElliptic hf (t + t₀) = modularFlowElliptic hf t := by
  ext z
  have hp := congrFun (modularFlowWeierstrassP_periodic h₀ t) z
  have hdp := congrFun (modularFlowDerivWeierstrassP_periodic h₀ t) z
  simp only [modularFlowElliptic_apply, ← modularFlowWeierstrassP_apply,
    ← modularFlowDerivWeierstrassP_apply, hp, hdp]

/-! ### Double Periodicity of the Jacobi Elliptic Cosine `cn(z, k)` -/

private lemma jacobiThetaAux2_add_one (w τ : ℂ) :
    Complex.jacobiThetaAux2 (w + 1) τ = -Complex.jacobiThetaAux2 w τ := by
  rw [Complex.jacobiThetaAux2_def, Complex.jacobiThetaAux2_def]
  have hshift : w + 1 + τ / 2 = (w + τ / 2) + 1 := by ring
  rw [hshift, jacobiTheta₂_add_left]
  have hexp :
      (Real.pi : ℂ) * Complex.I * (τ / 4 + (w + 1)) =
        (Real.pi : ℂ) * Complex.I * (τ / 4 + w) + (Real.pi : ℂ) * Complex.I := by
    ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma jacobiThetaAux4_add_one (w τ : ℂ) :
    Complex.jacobiThetaAux4 (w + 1) τ = Complex.jacobiThetaAux4 w τ := by
  rw [Complex.jacobiThetaAux4_def, Complex.jacobiThetaAux4_def]
  have hshift : w + 1 + 1 / 2 = (w + 1 / 2) + 1 := by ring
  rw [hshift, jacobiTheta₂_add_left]

private lemma jacobiThetaAux2_add_tau (w τ : ℂ) :
    Complex.jacobiThetaAux2 (w + τ) τ =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (τ + 2 * w)) * Complex.jacobiThetaAux2 w τ := by
  rw [Complex.jacobiThetaAux2_def, Complex.jacobiThetaAux2_def]
  have hshift : w + τ + τ / 2 = (w + τ / 2) + τ := by ring
  rw [hshift, jacobiTheta₂_add_left', ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  ring

private lemma jacobiThetaAux4_add_tau (w τ : ℂ) :
    Complex.jacobiThetaAux4 (w + τ) τ =
      -Complex.exp (-(Real.pi : ℂ) * Complex.I * (τ + 2 * w)) * Complex.jacobiThetaAux4 w τ := by
  rw [Complex.jacobiThetaAux4_def, Complex.jacobiThetaAux4_def]
  have hshift : w + τ + 1 / 2 = (w + 1 / 2) + τ := by ring
  rw [hshift, jacobiTheta₂_add_left']
  have hexp :
      -(Real.pi : ℂ) * Complex.I * (τ + 2 * (w + 1 / 2)) =
        -(Real.pi : ℂ) * Complex.I * (τ + 2 * w) + -((Real.pi : ℂ) * Complex.I) := by
    ring
  rw [hexp, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- Real half-period anti-periodicity of the Jacobi elliptic cosine:
`cn(z + 2 K(k), k) = -cn(z, k)` for `k ^ 2 < 1`. -/
theorem jacobiCn_add_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (z : ℂ) :
    Complex.jacobiCn k (z + 2 * (TauCeti.Real.legendreK k : ℂ)) = -Complex.jacobiCn k z := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Complex.jacobiCn_zero_modulus, TauCeti.Real.legendreK_zero, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    have hpi : z + 2 * ((Real.pi : ℂ) / 2) = z + (Real.pi : ℂ) := by ring
    rw [hpi, Complex.cos_add_pi]
  · have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk
    have hK_ne : (TauCeti.Real.legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos.ne'
    have hdiv :
        (z + 2 * (TauCeti.Real.legendreK k : ℂ)) / (2 * (TauCeti.Real.legendreK k : ℂ)) =
          z / (2 * (TauCeti.Real.legendreK k : ℂ)) + 1 := by
      field_simp [hK_ne]
    simp only [Complex.jacobiCn_def, hk0, ↓reduceIte, hk, hdiv, jacobiThetaAux2_add_one,
      jacobiThetaAux4_add_one]
    ring

/-- Real full periodicity of the Jacobi elliptic cosine:
`cn(z + 4 K(k), k) = cn(z, k)` for `k ^ 2 < 1`. -/
theorem jacobiCn_add_four_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (z : ℂ) :
    Complex.jacobiCn k (z + 4 * (TauCeti.Real.legendreK k : ℂ)) = Complex.jacobiCn k z := by
  have hsplit :
      z + 4 * (TauCeti.Real.legendreK k : ℂ) =
        (z + 2 * (TauCeti.Real.legendreK k : ℂ)) + 2 * (TauCeti.Real.legendreK k : ℂ) := by
    ring
  rw [hsplit, jacobiCn_add_two_mul_legendreK hk, jacobiCn_add_two_mul_legendreK hk, neg_neg]

/-- Imaginary half-period anti-periodicity of the Jacobi elliptic cosine:
`cn(z + 2 i K'(k), k) = -cn(z, k)` for `0 < k ^ 2 < 1`, where `K'(k) = K(√(1 - k²))`. -/
theorem jacobiCn_add_two_mul_I_mul_legendreK' {k : ℝ} (hk0 : 0 < k ^ 2) (hk : k ^ 2 < 1)
    (z : ℂ) :
    Complex.jacobiCn k
        (z + 2 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ)) =
      -Complex.jacobiCn k z := by
  have hkne : k ≠ 0 := by
    intro h
    simp [h] at hk0
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk
  have hK_ne : (TauCeti.Real.legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos.ne'
  have hdiv :
      (z + 2 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ)) /
          (2 * (TauCeti.Real.legendreK k : ℂ)) =
        z / (2 * (TauCeti.Real.legendreK k : ℂ)) + Complex.jacobiPeriodRatio k := by
    rw [Complex.jacobiPeriodRatio_def]
    field_simp [hK_ne]
  simp only [Complex.jacobiCn_def, hkne, ↓reduceIte, hk, hdiv, jacobiThetaAux2_add_tau,
    jacobiThetaAux4_add_tau]
  have hexp_ne :
      Complex.exp
          (-(Real.pi : ℂ) * Complex.I *
            (Complex.jacobiPeriodRatio k + 2 * (z / (2 * (TauCeti.Real.legendreK k : ℂ))))) ≠
        0 :=
    Complex.exp_ne_zero _
  field_simp [hexp_ne]

/-- Imaginary full periodicity of the Jacobi elliptic cosine:
`cn(z + 4 i K'(k), k) = cn(z, k)` for `0 < k ^ 2 < 1`. -/
theorem jacobiCn_add_four_mul_I_mul_legendreK' {k : ℝ} (hk0 : 0 < k ^ 2) (hk : k ^ 2 < 1)
    (z : ℂ) :
    Complex.jacobiCn k
        (z + 4 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ)) =
      Complex.jacobiCn k z := by
  have hsplit :
      z + 4 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ) =
        (z + 2 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ)) +
          2 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ) := by
    ring
  rw [hsplit, jacobiCn_add_two_mul_I_mul_legendreK' hk0 hk,
    jacobiCn_add_two_mul_I_mul_legendreK' hk0 hk, neg_neg]

/-- Primitive diagonal period of the Jacobi elliptic cosine:
`cn(z + 2 K(k) + 2 i K'(k), k) = cn(z, k)` for `0 < k ^ 2 < 1`. -/
theorem jacobiCn_add_two_mul_legendreK_add_two_mul_I_mul_legendreK' {k : ℝ}
    (hk0 : 0 < k ^ 2) (hk : k ^ 2 < 1) (z : ℂ) :
    Complex.jacobiCn k
        (z + 2 * (TauCeti.Real.legendreK k : ℂ) +
          2 * Complex.I * (TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) : ℂ)) =
      Complex.jacobiCn k z := by
  rw [jacobiCn_add_two_mul_I_mul_legendreK' hk0 hk, jacobiCn_add_two_mul_legendreK hk, neg_neg]

/-! ### Weierstrass `σ_L` Function, Implicit ODE, and Periodic Family `σ_{t · Λ}` -/

/-- The Weierstrass `σ`-function along the modular flow: `t • σ_L := σ_{t • L}`. -/
def modularFlowWeierstrassSigma (t : ℝ) (L : PeriodPair) : ℂ → ℂ :=
  (modularFlowPeriodPair t L).weierstrassSigma

/-- Definitional unfolding of `modularFlowWeierstrassSigma`. -/
theorem modularFlowWeierstrassSigma_def (t : ℝ) (L : PeriodPair) :
    modularFlowWeierstrassSigma t L = (modularFlowPeriodPair t L).weierstrassSigma :=
  (rfl)

@[simp]
theorem modularFlowWeierstrassSigma_apply (t : ℝ) (L : PeriodPair) (z : ℂ) :
    modularFlowWeierstrassSigma t L z = (modularFlowPeriodPair t L).weierstrassSigma z :=
  (rfl)

@[simp]
theorem modularFlowWeierstrassSigma_zero (L : PeriodPair) :
    modularFlowWeierstrassSigma 0 L = L.weierstrassSigma := by
  simp [modularFlowWeierstrassSigma]

/-- Quasi-periodicity of the Weierstrass `σ`-function under any lattice translation
`l ∈ L.lattice`. -/
theorem weierstrassSigma_quasiPeriodic (L : PeriodPair) (l : L.lattice) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : ℂ, L.weierstrassSigma (z + l) =
        ε * Complex.exp (L.quasiPeriod l * (z + (l : ℂ) / 2)) * L.weierstrassSigma z :=
  L.weierstrassSigma_add_coe l

/-- Logarithmic derivative ODE for the Weierstrass `σ`-function away from `L.lattice`:
`(σ'_L / σ_L)'(z) = -℘_L(z)`. -/
theorem deriv_logDeriv_weierstrassSigma {L : PeriodPair} {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (fun w ↦ deriv L.weierstrassSigma w / L.weierstrassSigma w) z = -℘[L] z := by
  have hev :
      (fun w ↦ deriv L.weierstrassSigma w / L.weierstrassSigma w) =ᶠ[𝓝 z]
        L.weierstrassZeta := by
    have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact L.hasDerivAt_weierstrassSigma_div hw
  rw [hev.deriv_eq, (L.hasDerivAt_weierstrassZeta hz).deriv]

/-- Implicit differential equation `(ln σ_L)'' = -℘_L`: if `g` is a local holomorphic logarithm of
`L.weierstrassSigma` near `z ∉ L.lattice` (`exp (g w) = σ_L(w)`), then `g''(z) = -℘_L(z)`. -/
theorem deriv_deriv_of_cexp_eq_weierstrassSigma {L : PeriodPair} {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hz : z ∉ L.lattice)
    (hexp : ∀ᶠ w in 𝓝 z, Complex.exp (g w) = L.weierstrassSigma w) :
    deriv (deriv g) z = -℘[L] z := by
  have hev : deriv g =ᶠ[𝓝 z] fun w ↦ deriv L.weierstrassSigma w / L.weierstrassSigma w := by
    filter_upwards [hg.eventually_analyticAt, eventually_eventually_nhds.mpr hexp]
      with w hw_ana hw_exp
    have hsigma_eq : L.weierstrassSigma =ᶠ[𝓝 w] fun u ↦ Complex.exp (g u) :=
      Filter.EventuallyEq.symm hw_exp
    have hderiv_sigma :
        deriv L.weierstrassSigma w = Complex.exp (g w) * deriv g w := by
      rw [hsigma_eq.deriv_eq, deriv_cexp hw_ana.differentiableAt]
    have hexp_ne : Complex.exp (g w) ≠ 0 := Complex.exp_ne_zero _
    have hsigma_val : L.weierstrassSigma w = Complex.exp (g w) :=
      (Filter.EventuallyEq.symm hw_exp).self_of_nhds
    rw [hderiv_sigma, hsigma_val, mul_div_cancel_left₀ _ hexp_ne]
  rw [hev.deriv_eq, deriv_logDeriv_weierstrassSigma hz]

/-- Whenever `(t₀ • L).lattice = L.lattice`, the Weierstrass `σ`-family `t ↦ σ_{t • L}` is
`t₀`-periodic. -/
theorem modularFlowWeierstrassSigma_periodic {t₀ : ℝ} {L : PeriodPair}
    (h₀ : (modularFlowPeriodPair t₀ L).lattice = L.lattice) (t : ℝ) :
    modularFlowWeierstrassSigma (t + t₀) L = modularFlowWeierstrassSigma t L := by
  rw [modularFlowWeierstrassSigma_def, modularFlowWeierstrassSigma_def]
  exact PeriodPair.weierstrassSigma_eq_of_lattice_eq
    (modularFlowPeriodPair_lattice_add_of_lattice_eq h₀ t)

/-! ### Concrete Golden-Ratio Hyperbolic Instantiation -/

private def goldenRatioMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.goldenRatio, 1; 1, -Real.goldenRatio]

private lemma goldenRatioMatrix_det_ne_zero : goldenRatioMatrix.det ≠ 0 := by
  have hdet : goldenRatioMatrix.det = -(Real.goldenRatio + 2) := by
    simp only [goldenRatioMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -Real.goldenRatio_sq
  rw [hdet]
  linarith [Real.goldenRatio_pos]

private def goldenRatioSL2 : SL(2, ℤ) :=
  ⟨!![2, 1; 1, 1], by decide⟩

private lemma goldenRatio_modularOrbitMatrixEq :
    modularOrbitMatrixEq goldenRatioMatrix goldenRatioSL2 (Real.log (1 + Real.goldenRatio)) := by
  have hpos : 0 < 1 + Real.goldenRatio := by linarith [Real.goldenRatio_pos]
  have hinv : (1 + Real.goldenRatio)⁻¹ = 2 - Real.goldenRatio := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination -Real.goldenRatio_sq
  let r₀ : Fin 2 → ℝ := ![Real.goldenRatio, 1]
  let r₁ : Fin 2 → ℝ := ![1, -Real.goldenRatio]
  have hr₀ :
      ((goldenRatioSL2 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₀ =
        (1 + Real.goldenRatio) • r₀ := by
    ext i
    fin_cases i <;>
      simp only [goldenRatioSL2, r₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Int.cast_ofNat, Int.cast_one]
    · linear_combination -Real.goldenRatio_sq
    · ring
  have hr₁ :
      ((goldenRatioSL2 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₁ =
        (1 + Real.goldenRatio)⁻¹ • r₁ := by
    rw [hinv]
    ext i
    fin_cases i <;>
      simp only [goldenRatioSL2, r₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Int.cast_ofNat, Int.cast_one]
    · ring
    · linear_combination -Real.goldenRatio_sq
  have hmat : Matrix.of ![r₀, r₁] = goldenRatioMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [hmat] using modularOrbitMatrixEq_of_eigenvectors hpos hr₀ hr₁

/-- **Concrete joint instantiation**: the period pair `L₀` generated by `(φ, 1)` and `(1, -φ)`
(`φ = Real.goldenRatio`) has a periodic orbit under the modular flow of positive period
`t₀ = ln(1 + φ)`, so `℘_{t • L₀}`, `℘'_{t • L₀}`, every induced elliptic family
`modularFlowElliptic hf t`, and `σ_{t • L₀}` are all `t₀`-periodic in `t`. -/
theorem goldenRatioPeriodPair_ellipticFlow_periodic :
    ∃ hU : (!![Real.goldenRatio, 1; 1, -Real.goldenRatio] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0,
      let L₀ := periodPairOfMatrix hU
      let t₀ := Real.log (1 + Real.goldenRatio)
      0 < t₀ ∧
        (modularFlowPeriodPair t₀ L₀).lattice = L₀.lattice ∧
        (∀ t : ℝ, modularFlowWeierstrassP (t + t₀) L₀ = modularFlowWeierstrassP t L₀) ∧
        (∀ t : ℝ,
          modularFlowDerivWeierstrassP (t + t₀) L₀ = modularFlowDerivWeierstrassP t L₀) ∧
        (∀ (f : ℂ → ℂ) (hf : L₀.IsElliptic f) (t : ℝ),
          modularFlowElliptic hf (t + t₀) = modularFlowElliptic hf t) ∧
        (∀ t : ℝ,
          modularFlowWeierstrassSigma (t + t₀) L₀ = modularFlowWeierstrassSigma t L₀) := by
  refine ⟨goldenRatioMatrix_det_ne_zero, ?_⟩
  dsimp only
  have hlat :
      (modularFlowPeriodPair (Real.log (1 + Real.goldenRatio))
        (periodPairOfMatrix goldenRatioMatrix_det_ne_zero)).lattice =
      (periodPairOfMatrix goldenRatioMatrix_det_ne_zero).lattice :=
    modularFlowPeriodPair_lattice_eq_of_matrixEq goldenRatioMatrix_det_ne_zero
      goldenRatio_modularOrbitMatrixEq
  have ht0 : 0 < Real.log (1 + Real.goldenRatio) :=
    Real.log_pos (by linarith [Real.goldenRatio_pos])
  exact ⟨ht0, hlat,
    modularFlowWeierstrassP_periodic hlat,
    modularFlowDerivWeierstrassP_periodic hlat,
    fun f hf ↦ modularFlowElliptic_periodic hf hlat,
    modularFlowWeierstrassSigma_periodic hlat⟩

end Papers.arxiv_2603_02088
