module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Roohi and Christopher J. McDevitt,
   "Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
   lid-driven cavity", arXiv:2610.38814 (v2), https://arxiv.org/abs/2610.38814. Original paper
   copyright (c) 2026 Ehsan Roohi, Christopher J. McDevitt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cavity Geometry, Governing Equations, and Analytical Identities

This module formalizes the physical problem, coordinate conventions, nondimensionalization,
Gaussian-regularized lid velocity profile, steady incompressible Navier--Stokes momentum residuals,
pressure Poisson equation, and vorticity transport identity from Section 2 of Roohi and McDevitt,
*Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
lid-driven cavity* (`arXiv:2610.38814v2`).

## Main declarations

* **Cavity domain & coordinate conventions**: `Papers.arxiv_2610_38814.CavityDomain`,
  `Papers.arxiv_2610_38814.IsPhysicalCavity`, `Papers.arxiv_2610_38814.standardCavityDomain`,
  `instIsPhysicalCavityStandardCavityDomain`, `cavitySet`,
  `Papers.arxiv_2610_38814.cavityInterior`, `Papers.arxiv_2610_38814.isOpen_cavityInterior`,
  `heightFromFloor`, `yFromHeight`, `heightEquiv`,
  `Papers.arxiv_2610_38814.curriedPartialY_comp_yFromHeight`.
* **Nondimensionalization & Reynolds number**: `Papers.arxiv_2610_38814.reynoldsNumber`,
  `nondimCoord`, `nondimVel`, `nondimPressure`,
  `Papers.arxiv_2610_38814.nondimPressure_add_const`.
* **Steady incompressible Navier--Stokes residuals & `TauCeti.PDE` bridge**:
  `steadyMomentumResidualX`, `steadyMomentumResidualY`,
  `Papers.arxiv_2610_38814.IsSteadyNavierStokesSolution`,
  `Papers.arxiv_2610_38814.steadyMomentumResidualX_pressure_add_const`,
  `Papers.arxiv_2610_38814.steadyMomentumResidualY_pressure_add_const`,
  `Papers.arxiv_2610_38814.toTauCetiVelocity`, `Papers.arxiv_2610_38814.toTauCetiPressure`,
  `Papers.arxiv_2610_38814.isClassicalNavierStokesOn_of_isSteadyNavierStokesSolution`.
* **Gaussian-regularized lid velocity profile**: `Papers.arxiv_2610_38814.lidSpeed`,
  `Papers.arxiv_2610_38814.contDiff_lidSpeed`, `Papers.arxiv_2610_38814.lidSpeed_zero_left`,
  `lidSpeed_zero_right`, `hasDerivAt_lidSpeed_zero_left`,
  `Papers.arxiv_2610_38814.hasDerivAt_lidSpeed_zero_right`, `Papers.arxiv_2610_38814.lidSpeed_symm`,
  `Papers.arxiv_2610_38814.lidSpeed_nonneg`, `Papers.arxiv_2610_38814.lidSpeed_lt_one`.
* **Pressure Poisson & vorticity transport identities**:
  `Papers.arxiv_2610_38814.pressurePoisson_of_steadyMomentum`,
  `pressurePoisson_of_isSteadyNavierStokes`, `streamVorticity`,
  `Papers.arxiv_2610_38814.streamVorticity_eq_neg_laplacian2D`,
  `Papers.arxiv_2610_38814.vorticityTransport_of_steadyMomentum`,
  `Papers.arxiv_2610_38814.vorticityTransport_of_isSteadyNavierStokes`.

## Source correspondence

* `main.tex`, Section 2 (Eqs. (2)--(8) and Fig. 2).
-/

public section

namespace Papers.arxiv_2610_38814

open Laplacian
open scoped ContDiff Gradient

/-! ### Rectangular Cavity Geometry and Floor-Height Coordinate -/

/-- Geometric and physical parameters of a two-dimensional rectangular lid-driven cavity
`[0, W] × [1 - D, 1]` with Reynolds number `Re` and lid/lifting regularization scales `dx, dy`. -/
@[ext]
structure CavityDomain where
  /-- Cavity width `W`. -/
  W : ℝ
  /-- Cavity depth `D`. -/
  D : ℝ
  /-- Width-based Reynolds number `Re = U W / ν`. -/
  Re : ℝ
  /-- Horizontal Gaussian lid smoothing length `δ_x`. -/
  dx : ℝ
  /-- Vertical lifting decay length `δ_y`. -/
  dy : ℝ

/-- Admissibility predicate asserting strict positivity of all physical lengths and Reynolds
number of a `CavityDomain`. -/
class IsPhysicalCavity (G : CavityDomain) : Prop where
  /-- Strictly positive cavity width `W > 0`. -/
  W_pos : 0 < G.W
  /-- Strictly positive cavity depth `D > 0`. -/
  D_pos : 0 < G.D
  /-- Strictly positive Reynolds number `Re > 0`. -/
  Re_pos : 0 < G.Re
  /-- Strictly positive horizontal smoothing length `δ_x > 0`. -/
  dx_pos : 0 < G.dx
  /-- Strictly positive vertical lifting length `δ_y > 0`. -/
  dy_pos : 0 < G.dy

/-- Benchmark deep-cavity configuration `W = 1`, `D = 5` (`D/W = 5`), `δ_x = √0.001 W`,
`δ_y = 0.1 W` at Reynolds number `Re`. -/
@[expose] noncomputable def standardCavityDomain (Re : ℝ) : CavityDomain where
  W := 1
  D := 5
  Re := Re
  dx := Real.sqrt 0.001
  dy := 0.1

@[simp]
lemma standardCavityDomain_W (Re : ℝ) : (standardCavityDomain Re).W = 1 := rfl

@[simp]
lemma standardCavityDomain_D (Re : ℝ) : (standardCavityDomain Re).D = 5 := rfl

@[simp]
lemma standardCavityDomain_Re (Re : ℝ) : (standardCavityDomain Re).Re = Re := rfl

@[simp]
lemma standardCavityDomain_dx (Re : ℝ) :
    (standardCavityDomain Re).dx = Real.sqrt 0.001 := rfl

@[simp]
lemma standardCavityDomain_dy (Re : ℝ) : (standardCavityDomain Re).dy = 0.1 := rfl

lemma standardCavityDomain_aspect (Re : ℝ) :
    (standardCavityDomain Re).D / (standardCavityDomain Re).W = 5 := by
  norm_num

lemma standardCavityDomain_dx_sq (Re : ℝ) :
    (standardCavityDomain Re).dx ^ 2 = 0.001 * (standardCavityDomain Re).W ^ 2 := by
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.001)]

/-- Every `standardCavityDomain Re` with `0 < Re` is a physical cavity domain. -/
instance instIsPhysicalCavityStandardCavityDomain (Re : ℝ) [Fact (0 < Re)] :
    IsPhysicalCavity (standardCavityDomain Re) where
  W_pos := by norm_num
  D_pos := by norm_num
  Re_pos := (Fact.out : 0 < Re)
  dx_pos := Real.sqrt_pos.mpr (by norm_num)
  dy_pos := by norm_num

lemma isPhysicalCavity_standardCavityDomain {Re : ℝ} (hRe : 0 < Re) :
    IsPhysicalCavity (standardCavityDomain Re) :=
  { W_pos := by norm_num
    D_pos := by norm_num
    Re_pos := hRe
    dx_pos := Real.sqrt_pos.mpr (by norm_num)
    dy_pos := by norm_num }

/-- Closed rectangular cavity domain `[0, W] × [1 - D, 1]` in implementation coordinates. -/
def cavitySet (G : CavityDomain) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ G.W ∧ 1 - G.D ≤ p.2 ∧ p.2 ≤ 1}

@[simp, grind =]
lemma mem_cavitySet_iff (G : CavityDomain) (x y : ℝ) :
    (x, y) ∈ cavitySet G ↔ 0 ≤ x ∧ x ≤ G.W ∧ 1 - G.D ≤ y ∧ y ≤ 1 := by rfl

/-- Open rectangular cavity interior `(0, W) × (1 - D, 1)` in implementation coordinates. -/
def cavityInterior (G : CavityDomain) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < G.W ∧ 1 - G.D < p.2 ∧ p.2 < 1}

@[simp, grind =]
lemma mem_cavityInterior_iff (G : CavityDomain) (x y : ℝ) :
    (x, y) ∈ cavityInterior G ↔ 0 < x ∧ x < G.W ∧ 1 - G.D < y ∧ y < 1 := by rfl

/-- The cavity interior `(0, W) × (1 - D, 1)` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_cavityInterior (G : CavityDomain) : IsOpen (cavityInterior G) := by
  have heq : cavityInterior G = Set.Ioo 0 G.W ×ˢ Set.Ioo (1 - G.D) 1 := by
    ext ⟨x, y⟩
    simp [cavityInterior, Set.mem_prod, Set.mem_Ioo, and_assoc]
  rw [heq]
  exact isOpen_Ioo.prod isOpen_Ioo

/-- Height `h = y + D - 1` measured upward from the cavity floor (`h ∈ [0, D]`). -/
@[expose] def heightFromFloor (G : CavityDomain) (y : ℝ) : ℝ := y + G.D - 1

lemma heightFromFloor_def (G : CavityDomain) (y : ℝ) :
    heightFromFloor G y = y + G.D - 1 := rfl

/-- Implementation vertical coordinate `y = h + 1 - D` recovered from floor height `h`. -/
@[expose] def yFromHeight (G : CavityDomain) (h : ℝ) : ℝ := h + 1 - G.D

lemma yFromHeight_def (G : CavityDomain) (h : ℝ) :
    yFromHeight G h = h + 1 - G.D := rfl

/-- Equivalence between implementation vertical coordinate `y ∈ [1 - D, 1]` and floor height
`h ∈ [0, D]`. -/
@[expose] def heightEquiv (G : CavityDomain) : ℝ ≃ ℝ where
  toFun := heightFromFloor G
  invFun := yFromHeight G
  left_inv y := by simp [heightFromFloor, yFromHeight]
  right_inv h := by simp [heightFromFloor, yFromHeight]

lemma heightEquiv_apply (G : CavityDomain) (y : ℝ) :
    heightEquiv G y = heightFromFloor G y := rfl

lemma heightEquiv_symm_apply (G : CavityDomain) (h : ℝ) :
    (heightEquiv G).symm h = yFromHeight G h := rfl

@[simp]
lemma heightFromFloor_floor (G : CavityDomain) : heightFromFloor G (1 - G.D) = 0 := by
  calc
    heightFromFloor G (1 - G.D) = (1 - G.D) + G.D - 1 := rfl
    _ = 0 := by ring

@[simp]
lemma heightFromFloor_lid (G : CavityDomain) : heightFromFloor G 1 = G.D := by
  calc
    heightFromFloor G 1 = 1 + G.D - 1 := rfl
    _ = G.D := by ring

lemma heightFromFloor_mem_Icc_iff (G : CavityDomain) (y : ℝ) :
    heightFromFloor G y ∈ Set.Icc 0 G.D ↔ y ∈ Set.Icc (1 - G.D) 1 := by
  simp only [Set.mem_Icc, heightFromFloor]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Translation invariance of vertical partial derivatives under `h = y + D - 1`. -/
theorem curriedPartialY_comp_yFromHeight (G : CavityDomain) (f : ℝ → ℝ → ℝ) (x h : ℝ) :
    curriedPartialY (fun x' h' ↦ f x' (yFromHeight G h')) x h =
      curriedPartialY f x (yFromHeight G h) := by
  rw [curriedPartialY_apply, curriedPartialY_apply]
  have hfn : (fun h' ↦ f x (yFromHeight G h')) = fun h' ↦ f x (h' + (1 - G.D)) := by
    ext h'; simp [yFromHeight, add_sub_assoc]
  rw [hfn, deriv_comp_add_const (fun y' ↦ f x y') (1 - G.D) h, yFromHeight, add_sub_assoc]

/-! ### Nondimensionalization Scaling -/

/-- Width-based Reynolds number `Re = U W / ν`. -/
@[expose] noncomputable def reynoldsNumber (U W nu : ℝ) : ℝ := U * W / nu

lemma reynoldsNumber_def (U W nu : ℝ) : reynoldsNumber U W nu = U * W / nu := rfl

/-- Nondimensional spatial coordinate `x / W`. -/
@[expose] noncomputable def nondimCoord (W xStar : ℝ) : ℝ := xStar / W

lemma nondimCoord_def (W xStar : ℝ) : nondimCoord W xStar = xStar / W := rfl

/-- Nondimensional velocity component `u / U`. -/
@[expose] noncomputable def nondimVel (U uStar : ℝ) : ℝ := uStar / U

lemma nondimVel_def (U uStar : ℝ) : nondimVel U uStar = uStar / U := rfl

/-- Nondimensional pressure `(p* - p₀) / (ρ U²)`. -/
@[expose] noncomputable def nondimPressure (rho U p0 pStar : ℝ) : ℝ := (pStar - p0) / (rho * U ^ 2)

lemma nondimPressure_def (rho U p0 pStar : ℝ) :
    nondimPressure rho U p0 pStar = (pStar - p0) / (rho * U ^ 2) := rfl

/-- Shifting the dimensional reference pressure `p₀ ↦ p₀ + c` shifts `nondimPressure` by
a spatially constant offset `-c / (ρ U²)`. -/
theorem nondimPressure_add_const (rho U p0 c pStar : ℝ) :
    nondimPressure rho U (p0 + c) pStar =
      nondimPressure rho U p0 pStar - c / (rho * U ^ 2) := by
  simp only [nondimPressure]
  ring

/-! ### Steady Incompressible Navier--Stokes Equations and `TauCeti.PDE` Bridge -/

/-- Steady horizontal momentum residual
`R_x = u ∂_x u + v ∂_y u + ∂_x p - Re⁻¹ (∂_{xx} u + ∂_{yy} u)`. -/
@[expose] noncomputable def steadyMomentumResidualX (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedConvectiveDeriv2D u v u x y + curriedPartialX p x y -
    Re⁻¹ * curriedLaplacian2D u x y

lemma steadyMomentumResidualX_def (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) :
    steadyMomentumResidualX Re u v p x y =
      curriedConvectiveDeriv2D u v u x y + curriedPartialX p x y -
        Re⁻¹ * curriedLaplacian2D u x y := rfl

@[simp, grind =]
lemma steadyMomentumResidualX_apply (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) :
    steadyMomentumResidualX Re u v p x y =
      u x y * curriedPartialX u x y + v x y * curriedPartialY u x y +
        curriedPartialX p x y - Re⁻¹ * (curriedPartialXX u x y + curriedPartialYY u x y) := rfl

/-- Steady vertical momentum residual
`R_y = u ∂_x v + v ∂_y v + ∂_y p - Re⁻¹ (∂_{xx} v + ∂_{yy} v)`. -/
@[expose] noncomputable def steadyMomentumResidualY (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedConvectiveDeriv2D u v v x y + curriedPartialY p x y -
    Re⁻¹ * curriedLaplacian2D v x y

lemma steadyMomentumResidualY_def (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) :
    steadyMomentumResidualY Re u v p x y =
      curriedConvectiveDeriv2D u v v x y + curriedPartialY p x y -
        Re⁻¹ * curriedLaplacian2D v x y := rfl

@[simp, grind =]
lemma steadyMomentumResidualY_apply (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) :
    steadyMomentumResidualY Re u v p x y =
      u x y * curriedPartialX v x y + v x y * curriedPartialY v x y +
        curriedPartialY p x y - Re⁻¹ * (curriedPartialXX v x y + curriedPartialYY v x y) := rfl

/-- Gauge invariance of `R_x`: adding any spatially constant mode `c` to `p` leaves
`steadyMomentumResidualX` unchanged everywhere. -/
theorem steadyMomentumResidualX_pressure_add_const (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (c x y : ℝ) :
    steadyMomentumResidualX Re u v (fun x' y' ↦ p x' y' + c) x y =
      steadyMomentumResidualX Re u v p x y := by
  simp only [steadyMomentumResidualX_def, curriedPartialX_apply]
  rw [deriv_add_const]

/-- Gauge invariance of `R_y`: adding any spatially constant mode `c` to `p` leaves
`steadyMomentumResidualY` unchanged everywhere. -/
theorem steadyMomentumResidualY_pressure_add_const (Re : ℝ) (u v p : ℝ → ℝ → ℝ) (c x y : ℝ) :
    steadyMomentumResidualY Re u v (fun x' y' ↦ p x' y' + c) x y =
      steadyMomentumResidualY Re u v p x y := by
  simp only [steadyMomentumResidualY_def, curriedPartialY_apply]
  rw [deriv_add_const]

/-- Classical steady incompressible Navier--Stokes solution predicate on `cavityInterior G`:
`C²` velocity `(u, v)` and `C¹` pressure `p` on `(0, W) × (1 - D, 1)` with vanishing planar
divergence `∂_x u + ∂_y v = 0` and vanishing momentum residuals `R_x = 0`, `R_y = 0`. -/
@[expose] def IsSteadyNavierStokesSolution (G : CavityDomain) (u v p : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (cavityInterior G) ∧
  ContDiffOn ℝ 2 (Function.uncurry v) (cavityInterior G) ∧
  ContDiffOn ℝ 1 (Function.uncurry p) (cavityInterior G) ∧
  ∀ x y, (x, y) ∈ cavityInterior G →
    curriedDiv2D u v x y = 0 ∧
    steadyMomentumResidualX G.Re u v p x y = 0 ∧
    steadyMomentumResidualY G.Re u v p x y = 0

lemma isSteadyNavierStokesSolution_def (G : CavityDomain) (u v p : ℝ → ℝ → ℝ) :
    IsSteadyNavierStokesSolution G u v p ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (cavityInterior G) ∧
      ContDiffOn ℝ 2 (Function.uncurry v) (cavityInterior G) ∧
      ContDiffOn ℝ 1 (Function.uncurry p) (cavityInterior G) ∧
      ∀ x y, (x, y) ∈ cavityInterior G →
        curriedDiv2D u v x y = 0 ∧
        steadyMomentumResidualX G.Re u v p x y = 0 ∧
        steadyMomentumResidualY G.Re u v p x y = 0 := by rfl

/-- Lift a planar velocity pair `(u, v)` to
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def toTauCetiVelocity (u v : ℝ → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun q ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u (q 0) (q 1), v (q 0) (q 1)]

/-- Lift a planar scalar pressure `p` to `EuclideanSpace ℝ (Fin 2) → ℝ`. -/
@[expose] noncomputable def toTauCetiPressure (p : ℝ → ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun q ↦ p (q 0) (q 1)

@[simp]
lemma toTauCetiVelocity_apply_zero (u v : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toTauCetiVelocity u v q 0 = u (q 0) (q 1) := rfl

@[simp]
lemma toTauCetiVelocity_apply_one (u v : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toTauCetiVelocity u v q 1 = v (q 0) (q 1) := rfl

@[simp]
lemma toTauCetiPressure_apply (p : ℝ → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    toTauCetiPressure p q = p (q 0) (q 1) := rfl

private lemma hasDerivAt_uncurry_fst {F : ℝ × ℝ → ℝ} {d : ℝ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y))
    (hd : fderiv ℝ F (x, y) (1, 0) = d) :
    HasDerivAt (fun x' ↦ F (x', y)) d x := by
  have h1 : HasFDerivAt (fun x' : ℝ ↦ (x', y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hcomp := (hF.hasFDerivAt.comp x h1).hasDerivAt
  rw [← hd]
  exact hcomp

private lemma hasDerivAt_uncurry_snd {F : ℝ × ℝ → ℝ} {d : ℝ} {x y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y))
    (hd : fderiv ℝ F (x, y) (0, 1) = d) :
    HasDerivAt (fun y' ↦ F (x, y')) d y := by
  have h1 : HasFDerivAt (fun y' : ℝ ↦ (x, y'))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hcomp := (hF.hasFDerivAt.comp y h1).hasDerivAt
  rw [← hd]
  exact hcomp

private lemma eventually_fst_mem_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) : ∀ᶠ x' in nhds x, (x', y) ∈ Ω :=
  (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hxy)

private lemma eventually_snd_mem_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) : ∀ᶠ y' in nhds y, (x, y') ∈ Ω :=
  (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hΩ.mem_nhds hxy)

private lemma contDiffOn_curriedPartialX {m : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) Ω) :
    ContDiffOn ℝ m (Function.uncurry (curriedPartialX f)) Ω := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) Ω :=
    hf.of_le (by exact_mod_cast Nat.succ_pos m)
  refine ((hf.fderiv_of_isOpen hΩ (by exact_mod_cast le_rfl)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr fun ⟨a, b⟩ hab ↦ ?_
  exact (hasDerivAt_uncurry_fst
    ((hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hab)) rfl).deriv

private lemma contDiffOn_curriedPartialY {m : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) Ω) :
    ContDiffOn ℝ m (Function.uncurry (curriedPartialY f)) Ω := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) Ω :=
    hf.of_le (by exact_mod_cast Nat.succ_pos m)
  refine ((hf.fderiv_of_isOpen hΩ (by exact_mod_cast le_rfl)).clm_apply
    (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr fun ⟨a, b⟩ hab ↦ ?_
  exact (hasDerivAt_uncurry_snd
    ((hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hab)) rfl).deriv

/-- Directional `HasDerivAt` identities for `curriedPartialX f` at any point `(x, y)` of an open
set `Ω` on which `f` is `C²`. -/
theorem hasDerivAt_curriedPartialX_of_contDiffOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    HasDerivAt (fun x' ↦ curriedPartialX f x' y)
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0)) (1, 0)) x ∧
    HasDerivAt (fun y' ↦ curriedPartialX f x y')
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1)) (1, 0)) y := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hf1 : ContDiffOn ℝ 1 F Ω := hf.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have hF1_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hF1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hxy)
  have hF1_eval : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ fderiv ℝ F z (1, 0)) Ω :=
    hF1.clm_apply contDiffOn_const
  have hd_eval : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ F z (1, 0)) (x, y) :=
    (hF1_eval.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hxy)
  have hfderiv_eval : ∀ v : ℝ × ℝ,
      fderiv ℝ (fun z' ↦ fderiv ℝ F z' (1, 0)) (x, y) v =
        (fderiv ℝ (fderiv ℝ F) (x, y) v) (1, 0) := fun v ↦ by
    have hclm := hF1_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (x, y))
    simpa using DFunLike.congr_fun hclm.fderiv v
  have hpx : ∀ x' y', (x', y') ∈ Ω → curriedPartialX f x' y' = fderiv ℝ F (x', y') (1, 0) :=
    fun x' y' hmem ↦ (hasDerivAt_uncurry_fst
      ((hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hmem)) rfl).deriv
  have hx0 := hasDerivAt_uncurry_fst hd_eval (hfderiv_eval (1, 0))
  have hy0 := hasDerivAt_uncurry_snd hd_eval (hfderiv_eval (0, 1))
  exact ⟨hx0.congr_of_eventuallyEq
      ((eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ hpx x' y hx'),
    hy0.congr_of_eventuallyEq
      ((eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ hpx x y' hy')⟩

/-- Directional `HasDerivAt` identities for `curriedPartialY f` at any point `(x, y)` of an open
set `Ω` on which `f` is `C²`. -/
theorem hasDerivAt_curriedPartialY_of_contDiffOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    HasDerivAt (fun x' ↦ curriedPartialY f x' y)
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0)) (0, 1)) x ∧
    HasDerivAt (fun y' ↦ curriedPartialY f x y')
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1)) (0, 1)) y := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hf1 : ContDiffOn ℝ 1 F Ω := hf.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have hF1_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hF1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hxy)
  have hF1_eval : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ fderiv ℝ F z (0, 1)) Ω :=
    hF1.clm_apply contDiffOn_const
  have hd_eval : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ F z (0, 1)) (x, y) :=
    (hF1_eval.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hxy)
  have hfderiv_eval : ∀ v : ℝ × ℝ,
      fderiv ℝ (fun z' ↦ fderiv ℝ F z' (0, 1)) (x, y) v =
        (fderiv ℝ (fderiv ℝ F) (x, y) v) (0, 1) := fun v ↦ by
    have hclm := hF1_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (x, y))
    simpa using DFunLike.congr_fun hclm.fderiv v
  have hpy : ∀ x' y', (x', y') ∈ Ω → curriedPartialY f x' y' = fderiv ℝ F (x', y') (0, 1) :=
    fun x' y' hmem ↦ (hasDerivAt_uncurry_snd
      ((hf1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hmem)) rfl).deriv
  have hx0 := hasDerivAt_uncurry_fst hd_eval (hfderiv_eval (1, 0))
  have hy0 := hasDerivAt_uncurry_snd hd_eval (hfderiv_eval (0, 1))
  exact ⟨hx0.congr_of_eventuallyEq
      ((eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ hpy x' y hx'),
    hy0.congr_of_eventuallyEq
      ((eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ hpy x y' hy')⟩

/-- Symmetry of mixed second partial derivatives `∂_{xy} f = ∂_{yx} f` at any point `(x, y)` of
an open set `Ω` on which `f` is `C²`. -/
theorem curriedPartialXY_eq_curriedPartialYX_of_contDiffOn {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    curriedPartialXY f x y = curriedPartialYX f x y := by
  have hx := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hf hxy).1
  have hy := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hf hxy).2
  rw [curriedPartialXY_apply, hx.deriv, curriedPartialYX_apply, hy.deriv]
  exact (((hf.contDiffAt (hΩ.mem_nhds hxy)).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)).symm

/-- Symmetry of mixed second partial derivatives `∂_{xy} f = ∂_{yx} f` for global `C²` planar
fields. -/
theorem curriedPartialXY_eq_curriedPartialYX {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    curriedPartialXY f x y = curriedPartialYX f x y :=
  curriedPartialXY_eq_curriedPartialYX_of_contDiffOn isOpen_univ hf.contDiffOn (Set.mem_univ _)

/-- For a `C³` planar field `f` on an open set `Ω`, `x' ↦ Δ f x' y` is differentiable at `x` and
`y' ↦ Δ f x y'` is differentiable at `y` at every `(x, y) ∈ Ω`. -/
theorem curriedLaplacian2D_differentiableAt_of_contDiffOn {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 3 (Function.uncurry f) Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    DifferentiableAt ℝ (fun x' ↦ curriedLaplacian2D f x' y) x ∧
      DifferentiableAt ℝ (fun y' ↦ curriedLaplacian2D f x y') y := by
  have hxx := hasDerivAt_curriedPartialX_of_contDiffOn hΩ
    (contDiffOn_curriedPartialX (m := 2) hΩ hf) hxy
  have hyy := hasDerivAt_curriedPartialY_of_contDiffOn hΩ
    (contDiffOn_curriedPartialY (m := 2) hΩ hf) hxy
  exact ⟨hxx.1.differentiableAt.add hyy.1.differentiableAt,
    hxx.2.differentiableAt.add hyy.2.differentiableAt⟩

/-- Commutativity of the 2D Laplacian and divergence operators
`∇² (∇ · u) = ∂_x (∇² u) + ∂_y (∇² v)` on an open set `Ω` for `C³` planar velocity fields. -/
theorem curriedLaplacian2D_curriedDiv2D_of_contDiffOn {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) Ω)
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    curriedLaplacian2D (curriedDiv2D u v) x y =
      curriedPartialX (curriedLaplacian2D u) x y +
        curriedPartialY (curriedLaplacian2D v) x y := by
  have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) Ω := hu.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (Function.uncurry v) Ω := hv.of_le (by norm_num)
  have hux_c2 := contDiffOn_curriedPartialX (m := 2) hΩ hu
  have huy_c2 := contDiffOn_curriedPartialY (m := 2) hΩ hu
  have hvx_c2 := contDiffOn_curriedPartialX (m := 2) hΩ hv
  have hvy_c2 := contDiffOn_curriedPartialY (m := 2) hΩ hv
  have hdiv_x_fn : (fun x' ↦ curriedPartialX (curriedDiv2D u v) x' y) =ᶠ[nhds x]
      fun x' ↦ curriedPartialXX u x' y + curriedPartialXY v x' y :=
    (eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ by
      have h1 := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu2 hx').1.differentiableAt
      have h2 := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv2 hx').1.differentiableAt
      simp only [curriedPartialX_apply, curriedDiv2D_apply]
      exact deriv_add h1 h2
  have hdiv_y_fn : (fun y' ↦ curriedPartialY (curriedDiv2D u v) x y') =ᶠ[nhds y]
      fun y' ↦ curriedPartialYX u x y' + curriedPartialYY v x y' :=
    (eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ by
      have h1 := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu2 hy').2.differentiableAt
      have h2 := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv2 hy').2.differentiableAt
      simp only [curriedPartialY_apply, curriedDiv2D_apply]
      exact deriv_add h1 h2
  have hdxx : curriedPartialXX (curriedDiv2D u v) x y =
      curriedPartialX (curriedPartialXX u) x y + curriedPartialX (curriedPartialXY v) x y := by
    have h1 := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hux_c2 hxy).1.differentiableAt
    have h2 := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hvy_c2 hxy).1.differentiableAt
    rw [curriedPartialXX_apply, hdiv_x_fn.deriv_eq]
    exact deriv_add h1 h2
  have hdyy : curriedPartialYY (curriedDiv2D u v) x y =
      curriedPartialY (curriedPartialYX u) x y + curriedPartialY (curriedPartialYY v) x y := by
    have h1 := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hux_c2 hxy).2.differentiableAt
    have h2 := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hvy_c2 hxy).2.differentiableAt
    rw [curriedPartialYY_apply, hdiv_y_fn.deriv_eq]
    exact deriv_add h1 h2
  have hlap_u_x : curriedPartialX (curriedLaplacian2D u) x y =
      curriedPartialX (curriedPartialXX u) x y + curriedPartialX (curriedPartialYY u) x y := by
    have h1 := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hux_c2 hxy).1.differentiableAt
    have h2 := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ huy_c2 hxy).1.differentiableAt
    simp only [curriedPartialX_apply, curriedLaplacian2D_apply]
    exact deriv_add h1 h2
  have hlap_v_y : curriedPartialY (curriedLaplacian2D v) x y =
      curriedPartialY (curriedPartialXX v) x y + curriedPartialY (curriedPartialYY v) x y := by
    have h1 := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hvx_c2 hxy).2.differentiableAt
    have h2 := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hvy_c2 hxy).2.differentiableAt
    simp only [curriedPartialY_apply, curriedLaplacian2D_apply]
    exact deriv_add h1 h2
  have hcomm_uyy : curriedPartialX (curriedPartialYY u) x y =
      curriedPartialY (curriedPartialYX u) x y := by
    have hlhs : curriedPartialX (curriedPartialYY u) x y =
        curriedPartialXY (curriedPartialY u) x y := rfl
    rw [hlhs, curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ huy_c2 hxy,
      curriedPartialYX_apply, curriedPartialY_apply]
    exact Filter.EventuallyEq.deriv_eq
      ((eventually_snd_mem_of_isOpen hΩ hxy).mono fun b hb ↦
        curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hu2 hb)
  have hcomm_vxx : curriedPartialY (curriedPartialXX v) x y =
      curriedPartialX (curriedPartialXY v) x y := by
    have hlhs : curriedPartialY (curriedPartialXX v) x y =
        curriedPartialYX (curriedPartialX v) x y := rfl
    rw [hlhs, ← curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hvx_c2 hxy,
      curriedPartialXY_apply, curriedPartialX_apply]
    exact Filter.EventuallyEq.deriv_eq
      ((eventually_fst_mem_of_isOpen hΩ hxy).mono fun a ha ↦
        (curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hv2 ha).symm)
  rw [curriedLaplacian2D_apply, hdxx, hdyy, hlap_u_x, hlap_v_y, hcomm_uyy, hcomm_vxx]
  ring

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ ![f t, g t]) ![f', g'] x := by
  have hpi : HasFDerivAt (fun t ↦ ![f t, g t])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
        | 0 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f'
        | 1 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf.hasFDerivAt
    · exact hg.hasFDerivAt
  convert hpi.hasDerivAt using 1
  ext i
  fin_cases i <;> simp

/-- Bridge between classical steady cavity solutions in curried coordinates and
`TauCeti.PDE.IsClassicalNavierStokesOn` on the lifted Euclidean domain. -/
theorem isClassicalNavierStokesOn_of_isSteadyNavierStokesSolution
    (G : CavityDomain) {u v p : ℝ → ℝ → ℝ}
    (hsol : IsSteadyNavierStokesSolution G u v p) :
    TauCeti.PDE.IsClassicalNavierStokesOn G.Re⁻¹ 0 Set.univ
      {q : EuclideanSpace ℝ (Fin 2) | (q 0, q 1) ∈ cavityInterior G}
      (fun tx ↦ toTauCetiVelocity u v tx.2)
      (fun tx ↦ toTauCetiPressure p tx.2) := by
  obtain ⟨hu, hv, hp, hres⟩ := hsol
  let Ω : Set (ℝ × ℝ) := cavityInterior G
  have hΩ : IsOpen Ω := isOpen_cavityInterior G
  let ΩE : Set (EuclideanSpace ℝ (Fin 2)) := {q | (q 0, q 1) ∈ Ω}
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hΩE : IsOpen ΩE := hΩ.preimage e.continuous
  have he_fderiv : ∀ q : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) e q := fun q ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hU_cd : ContDiffOn ℝ 2 (toTauCetiVelocity u v) ΩE := by
    have hfn : toTauCetiVelocity u v =
        ⇑(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv ∘
          fun q : EuclideanSpace ℝ (Fin 2) ↦ ![u (q 0) (q 1), v (q 0) (q 1)] := rfl
    rw [hfn]
    refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.contDiff.of_le le_top).comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hu.comp e.contDiff.contDiffOn fun _ hq ↦ hq
    · exact hv.comp e.contDiff.contDiffOn fun _ hq ↦ hq
  have hP_cd : ContDiffOn ℝ 1 (toTauCetiPressure p) ΩE :=
    hp.comp e.contDiff.contDiffOn fun _ hq ↦ hq
  have hU_diff : DifferentiableOn ℝ (toTauCetiVelocity u v) ΩE :=
    hU_cd.differentiableOn (by norm_num)
  have hP_diff : DifferentiableOn ℝ (toTauCetiPressure p) ΩE :=
    hP_cd.differentiableOn one_ne_zero
  have hfderiv_U : ∀ q ∈ ΩE, ∀ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (toTauCetiVelocity u v) q w =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![curriedPartialX u (q 0) (q 1) * w 0 + curriedPartialY u (q 0) (q 1) * w 1,
            curriedPartialX v (q 0) (q 1) * w 0 + curriedPartialY v (q 0) (q 1) * w 1] := by
    intro q hq w
    have hu_at : DifferentiableAt ℝ (Function.uncurry u) (q 0, q 1) :=
      (hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hq)
    have hv_at : DifferentiableAt ℝ (Function.uncurry v) (q 0, q 1) :=
      (hv.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hq)
    have hcompU : HasFDerivAt
        (Function.uncurry u ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))
        ((fderiv ℝ (Function.uncurry u) (q 0, q 1)).comp e) q :=
      HasFDerivAt.comp q hu_at.hasFDerivAt (he_fderiv q)
    have hcompV : HasFDerivAt
        (Function.uncurry v ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1))
        ((fderiv ℝ (Function.uncurry v) (q 0, q 1)).comp e) q :=
      HasFDerivAt.comp q hv_at.hasFDerivAt (he_fderiv q)
    have hux : curriedPartialX u (q 0) (q 1) = fderiv ℝ (Function.uncurry u) (q 0, q 1) (1, 0) :=
      (hasDerivAt_uncurry_fst hu_at rfl).deriv
    have huy : curriedPartialY u (q 0) (q 1) = fderiv ℝ (Function.uncurry u) (q 0, q 1) (0, 1) :=
      (hasDerivAt_uncurry_snd hu_at rfl).deriv
    have hvx : curriedPartialX v (q 0) (q 1) = fderiv ℝ (Function.uncurry v) (q 0, q 1) (1, 0) :=
      (hasDerivAt_uncurry_fst hv_at rfl).deriv
    have hvy : curriedPartialY v (q 0) (q 1) = fderiv ℝ (Function.uncurry v) (q 0, q 1) (0, 1) :=
      (hasDerivAt_uncurry_snd hv_at rfl).deriv
    have hew : e w = w 0 • (1, 0) + w 1 • (0, 1) := by
      ext <;> simp [e]
    have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ![u (z 0) (z 1), v (z 0) (z 1)])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
          | 0 => (fderiv ℝ (Function.uncurry u) (q 0, q 1)).comp e
          | 1 => (fderiv ℝ (Function.uncurry v) (q 0, q 1)).comp e) q := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hcompU
      · exact hcompV
    have htot : HasFDerivAt (toTauCetiVelocity u v)
        (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv :
            (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
            | 0 => (fderiv ℝ (Function.uncurry u) (q 0, q 1)).comp e
            | 1 => (fderiv ℝ (Function.uncurry v) (q 0, q 1)).comp e)) q :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.hasFDerivAt.comp q hpi
    rw [htot.fderiv]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi',
        WithLp.equiv_symm_apply, Matrix.cons_val_zero]
      change (fderiv ℝ (Function.uncurry u) (q 0, q 1)) (e w) = _
      rw [hew, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hux, huy]
      ring
    · simp only [Fin.mk_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi',
        WithLp.equiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change (fderiv ℝ (Function.uncurry v) (q 0, q 1)) (e w) = _
      rw [hew, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvx, hvy]
      ring
  intro t _
  refine ⟨hU_cd, ⟨hU_diff, fun q hq ↦ ?_⟩, hP_diff,
    fun q hq ↦ ⟨differentiableAt_const (toTauCetiVelocity u v q), ?_⟩⟩
  · have hdiv := (hres (q 0) (q 1) hq).1
    let hob : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ hob.toBasis]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, hob,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    change (fderiv ℝ (toTauCetiVelocity u v) q (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ (toTauCetiVelocity u v) q (EuclideanSpace.single 1 1)) 1 = 0
    rw [hfderiv_U q hq (EuclideanSpace.single (0 : Fin 2) 1),
      hfderiv_U q hq (EuclideanSpace.single (1 : Fin 2) 1)]
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.single_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [curriedDiv2D_apply] at hdiv
    simpa using hdiv
  · obtain ⟨_, hrx, hry⟩ := hres (q 0) (q 1) hq
    have hp_at : DifferentiableAt ℝ (Function.uncurry p) (q 0, q 1) :=
      (hp.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hq)
    have hdt : deriv (fun _ : ℝ ↦ toTauCetiVelocity u v q) t = 0 := deriv_const t _
    have hconv0 : TauCeti.PDE.directionalConvection (toTauCetiVelocity u v)
        (toTauCetiVelocity u v) q 0 = curriedConvectiveDeriv2D u v u (q 0) (q 1) := by
      rw [TauCeti.PDE.directionalConvection_apply, hfderiv_U q hq]
      simp only [toTauCetiVelocity_apply_zero, toTauCetiVelocity_apply_one,
        WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        curriedConvectiveDeriv2D_apply]
      ring
    have hconv1 : TauCeti.PDE.directionalConvection (toTauCetiVelocity u v)
        (toTauCetiVelocity u v) q 1 = curriedConvectiveDeriv2D u v v (q 0) (q 1) := by
      rw [TauCeti.PDE.directionalConvection_apply, hfderiv_U q hq]
      simp only [toTauCetiVelocity_apply_zero, toTauCetiVelocity_apply_one,
        WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        curriedConvectiveDeriv2D_apply]
      ring
    have hPfn : (Function.uncurry p ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) =
        toTauCetiPressure p := rfl
    have hcompP : HasFDerivAt (toTauCetiPressure p)
        ((fderiv ℝ (Function.uncurry p) (q 0, q 1)).comp e) q := by
      rw [← hPfn]
      exact HasFDerivAt.comp q hp_at.hasFDerivAt (he_fderiv q)
    have hgp0 : (∇ (toTauCetiPressure p) q) 0 = curriedPartialX p (q 0) (q 1) := by
      have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply
        (∇ (toTauCetiPressure p) q) 0
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
        inner_gradient_right, conj_trivial] at hrepr
      rw [hrepr, hcompP.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      have he0 : e (EuclideanSpace.single (0 : Fin 2) 1) = (1, 0) := by ext <;> simp [e]
      rw [he0]
      exact (hasDerivAt_uncurry_fst hp_at rfl).deriv.symm
    have hgp1 : (∇ (toTauCetiPressure p) q) 1 = curriedPartialY p (q 0) (q 1) := by
      have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply
        (∇ (toTauCetiPressure p) q) 1
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
        inner_gradient_right, conj_trivial] at hrepr
      rw [hrepr, hcompP.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      have he1 : e (EuclideanSpace.single (1 : Fin 2) 1) = (0, 1) := by ext <;> simp [e]
      rw [he1]
      exact (hasDerivAt_uncurry_snd hp_at rfl).deriv.symm
    have hlap : Δ (toTauCetiVelocity u v) q =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![curriedLaplacian2D u (q 0) (q 1), curriedLaplacian2D v (q 0) (q 1)] := by
      let hob : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        EuclideanSpace.basisFun (Fin 2) ℝ
      have hF1_diff : DifferentiableAt ℝ (fderiv ℝ (toTauCetiVelocity u v)) q :=
        ((hU_cd.fderiv_of_isOpen hΩE (by norm_num)).differentiableOn one_ne_zero).differentiableAt
          (hΩE.mem_nhds hq)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply hob hF1_diff]
      have hsec0 : fderiv ℝ (fun y ↦ fderiv ℝ (toTauCetiVelocity u v) y (hob 0)) q (hob 0) =
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![curriedPartialXX u (q 0) (q 1), curriedPartialXX v (q 0) (q 1)] := by
        have hs0_mem : ∀ᶠ s : ℝ in nhds 0,
            q + s • EuclideanSpace.single (0 : Fin 2) 1 ∈ ΩE := by
          have hc : ContinuousAt
              (fun s : ℝ ↦ q + s • EuclideanSpace.single (0 : Fin 2) 1) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          exact hc.preimage_mem_nhds (by simpa using hΩE.mem_nhds hq)
        have hline : (fun s : ℝ ↦ fderiv ℝ (toTauCetiVelocity u v)
            (q + s • EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single (0 : Fin 2) 1)) =ᶠ[nhds 0]
            fun s : ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![curriedPartialX u (q 0 + s) (q 1), curriedPartialX v (q 0 + s) (q 1)] :=
          hs0_mem.mono fun s hs ↦ by
            dsimp only
            rw [hfderiv_U _ hs]
            ext i
            fin_cases i <;> simp
        have hF2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (toTauCetiVelocity u v) z (EuclideanSpace.single (0 : Fin 2) 1))
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
              fderiv ℝ (toTauCetiVelocity u v) z (EuclideanSpace.single (0 : Fin 2) 1))
              (q + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1))
            (q + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) := by
          simpa using
            (hF1_diff.hasFDerivAt.clm_apply (hasFDerivAt_const _ q)).differentiableAt.hasFDerivAt
        have hcurve : HasDerivAt (fun s : ℝ ↦ q + s • EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single (0 : Fin 2) 1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) |>.const_add q
        have hd1 := (hF2.comp_hasDerivAt 0 hcurve).congr_of_eventuallyEq hline.symm
        simp only [zero_smul, add_zero] at hd1
        have hux : HasDerivAt (fun x' ↦ curriedPartialX u x' (q 1))
            (((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q 0, q 1)) (1, 0)) (1, 0))
            (q 0 + 0) := by
          simpa using (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu hq).1
        have hvx : HasDerivAt (fun x' ↦ curriedPartialX v x' (q 1))
            (((fderiv ℝ (fderiv ℝ (Function.uncurry v)) (q 0, q 1)) (1, 0)) (1, 0))
            (q 0 + 0) := by
          simpa using (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hv hq).1
        have hux0 : HasDerivAt (fun s : ℝ ↦ curriedPartialX u (q 0 + s) (q 1))
            (curriedPartialXX u (q 0) (q 1)) 0 := by
          have h := hux.comp_const_add (q 0)
          have hd : (((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q 0, q 1)) (1, 0)) (1, 0)) =
              curriedPartialXX u (q 0) (q 1) := by
            simpa [curriedPartialXX_apply] using hux.deriv.symm
          exact hd ▸ h
        have hvx0 : HasDerivAt (fun s : ℝ ↦ curriedPartialX v (q 0 + s) (q 1))
            (curriedPartialXX v (q 0) (q 1)) 0 := by
          have h := hvx.comp_const_add (q 0)
          have hd : (((fderiv ℝ (fderiv ℝ (Function.uncurry v)) (q 0, q 1)) (1, 0)) (1, 0)) =
              curriedPartialXX v (q 0) (q 1) := by
            simpa [curriedPartialXX_apply] using hvx.deriv.symm
          exact hd ▸ h
        have hd2 : HasDerivAt (fun s : ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![curriedPartialX u (q 0 + s) (q 1), curriedPartialX v (q 0 + s) (q 1)])
            ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![curriedPartialXX u (q 0) (q 1), curriedPartialXX v (q 0) (q 1)]) 0 :=
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
            |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_vec2 hux0 hvx0)
        simpa [hob, EuclideanSpace.basisFun_apply] using hd1.unique hd2
      have hsec1 : fderiv ℝ (fun y ↦ fderiv ℝ (toTauCetiVelocity u v) y (hob 1)) q (hob 1) =
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![curriedPartialYY u (q 0) (q 1), curriedPartialYY v (q 0) (q 1)] := by
        have hs1_mem : ∀ᶠ s : ℝ in nhds 0,
            q + s • EuclideanSpace.single (1 : Fin 2) 1 ∈ ΩE := by
          have hc : ContinuousAt
              (fun s : ℝ ↦ q + s • EuclideanSpace.single (1 : Fin 2) 1) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          exact hc.preimage_mem_nhds (by simpa using hΩE.mem_nhds hq)
        have hline : (fun s : ℝ ↦ fderiv ℝ (toTauCetiVelocity u v)
            (q + s • EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single (1 : Fin 2) 1)) =ᶠ[nhds 0]
            fun s : ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![curriedPartialY u (q 0) (q 1 + s), curriedPartialY v (q 0) (q 1 + s)] :=
          hs1_mem.mono fun s hs ↦ by
            dsimp only
            rw [hfderiv_U _ hs]
            ext i
            fin_cases i <;> simp
        have hF2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (toTauCetiVelocity u v) z (EuclideanSpace.single (1 : Fin 2) 1))
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
              fderiv ℝ (toTauCetiVelocity u v) z (EuclideanSpace.single (1 : Fin 2) 1))
              (q + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1))
            (q + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) := by
          simpa using
            (hF1_diff.hasFDerivAt.clm_apply (hasFDerivAt_const _ q)).differentiableAt.hasFDerivAt
        have hcurve : HasDerivAt (fun s : ℝ ↦ q + s • EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single (1 : Fin 2) 1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) |>.const_add q
        have hd1 := (hF2.comp_hasDerivAt 0 hcurve).congr_of_eventuallyEq hline.symm
        simp only [zero_smul, add_zero] at hd1
        have huy : HasDerivAt (fun y' ↦ curriedPartialY u (q 0) y')
            (((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q 0, q 1)) (0, 1)) (0, 1))
            (q 1 + 0) := by
          simpa using (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hu hq).2
        have hvy : HasDerivAt (fun y' ↦ curriedPartialY v (q 0) y')
            (((fderiv ℝ (fderiv ℝ (Function.uncurry v)) (q 0, q 1)) (0, 1)) (0, 1))
            (q 1 + 0) := by
          simpa using (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv hq).2
        have huy0 : HasDerivAt (fun s : ℝ ↦ curriedPartialY u (q 0) (q 1 + s))
            (curriedPartialYY u (q 0) (q 1)) 0 := by
          have h := huy.comp_const_add (q 1)
          have hd : (((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q 0, q 1)) (0, 1)) (0, 1)) =
              curriedPartialYY u (q 0) (q 1) := by
            simpa [curriedPartialYY_apply] using huy.deriv.symm
          exact hd ▸ h
        have hvy0 : HasDerivAt (fun s : ℝ ↦ curriedPartialY v (q 0) (q 1 + s))
            (curriedPartialYY v (q 0) (q 1)) 0 := by
          have h := hvy.comp_const_add (q 1)
          have hd : (((fderiv ℝ (fderiv ℝ (Function.uncurry v)) (q 0, q 1)) (0, 1)) (0, 1)) =
              curriedPartialYY v (q 0) (q 1) := by
            simpa [curriedPartialYY_apply] using hvy.deriv.symm
          exact hd ▸ h
        have hd2 : HasDerivAt (fun s : ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![curriedPartialY u (q 0) (q 1 + s), curriedPartialY v (q 0) (q 1 + s)])
            ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![curriedPartialYY u (q 0) (q 1), curriedPartialYY v (q 0) (q 1)]) 0 :=
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
            |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_vec2 huy0 hvy0)
        simpa [hob, EuclideanSpace.basisFun_apply] using hd1.unique hd2
      simp only [Fin.sum_univ_two]
      rw [hsec0, hsec1]
      ext i
      fin_cases i <;> simp [curriedLaplacian2D_apply]
    ext i
    fin_cases i
    · change deriv (fun _ : ℝ ↦ toTauCetiVelocity u v q) t 0 +
          TauCeti.PDE.directionalConvection (toTauCetiVelocity u v)
            (toTauCetiVelocity u v) q 0 -
          G.Re⁻¹ * (Δ (toTauCetiVelocity u v) q) 0 +
          (∇ (toTauCetiPressure p) q) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0
      rw [hdt, hconv0, hlap, hgp0]
      simp only [PiLp.zero_apply, zero_add, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_zero]
      rw [steadyMomentumResidualX_def] at hrx
      linarith
    · change deriv (fun _ : ℝ ↦ toTauCetiVelocity u v q) t 1 +
          TauCeti.PDE.directionalConvection (toTauCetiVelocity u v)
            (toTauCetiVelocity u v) q 1 -
          G.Re⁻¹ * (Δ (toTauCetiVelocity u v) q) 1 +
          (∇ (toTauCetiPressure p) q) 1 =
        (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [hdt, hconv1, hlap, hgp1]
      simp only [PiLp.zero_apply, zero_add, WithLp.equiv_symm_apply, PiLp.toLp_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [steadyMomentumResidualY_def] at hry
      linarith

/-! ### Gaussian-Regularized Lid Velocity Profile -/

/-- Gaussian-regularized horizontal lid velocity profile
`U_lid(x) = [1 - exp(-x² / δ_x²)] [1 - exp(-(x - W)² / δ_x²)]`. -/
@[expose] noncomputable def lidSpeed (W dx x : ℝ) : ℝ :=
  (1 - Real.exp (-x ^ 2 / dx ^ 2)) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2))

lemma lidSpeed_def (W dx x : ℝ) :
    lidSpeed W dx x =
      (1 - Real.exp (-x ^ 2 / dx ^ 2)) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) := rfl

/-- The Gaussian-regularized lid velocity profile `lidSpeed W dx` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_lidSpeed (W dx : ℝ) : ContDiff ℝ ⊤ (lidSpeed W dx) := by
  change ContDiff ℝ ⊤ fun x : ℝ ↦
    (1 - Real.exp (-x ^ 2 / dx ^ 2)) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2))
  fun_prop

/-- Corner vanishing of the regularized lid speed at the left junction `x = 0`. -/
@[simp, grind =]
theorem lidSpeed_zero_left (W dx : ℝ) : lidSpeed W dx 0 = 0 := by
  simp [lidSpeed]

/-- Corner vanishing of the regularized lid speed at the right junction `x = W`. -/
@[simp, grind =]
theorem lidSpeed_zero_right (W dx : ℝ) : lidSpeed W dx W = 0 := by
  simp [lidSpeed]

/-- Vanishing horizontal derivative `U_lid'(0) = 0` at the left lid junction. -/
theorem hasDerivAt_lidSpeed_zero_left (W dx : ℝ) :
    HasDerivAt (lidSpeed W dx) 0 0 := by
  have hf : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x ^ 2 / dx ^ 2)) 0 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / dx ^ 2) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).neg).div_const (dx ^ 2)).congr_deriv (by norm_num)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  have hg : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(x - W) ^ 2 / dx ^ 2))
      (-(Real.exp (-(0 - W) ^ 2 / dx ^ 2) * (-(2 * (0 - W) ^ 1 * 1) / dx ^ 2))) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x - W) ^ 2 / dx ^ 2)
        (-(2 * (0 - W) ^ 1 * 1) / dx ^ 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).sub_const W).pow 2).neg.div_const (dx ^ 2)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  exact (hf.mul hg).congr_deriv (by simp)

/-- Vanishing horizontal derivative `U_lid'(W) = 0` at the right lid junction. -/
theorem hasDerivAt_lidSpeed_zero_right (W dx : ℝ) :
    HasDerivAt (lidSpeed W dx) 0 W := by
  have hf : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x ^ 2 / dx ^ 2))
      (-(Real.exp (-W ^ 2 / dx ^ 2) * (-(2 * W ^ 1) / dx ^ 2))) W := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / dx ^ 2) (-(2 * W ^ 1) / dx ^ 2) W :=
      ((hasDerivAt_pow 2 W).neg).div_const (dx ^ 2)
    exact ((hasDerivAt_const (W : ℝ) (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  have hg : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) 0 W := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x - W) ^ 2 / dx ^ 2) 0 W :=
      ((((hasDerivAt_id W).sub_const W).pow 2).neg.div_const (dx ^ 2)).congr_deriv (by simp)
    exact ((hasDerivAt_const (W : ℝ) (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  exact (hf.mul hg).congr_deriv (by simp)

/-- Reflection symmetry `U_lid(W - x) = U_lid(x)` of the regularized lid speed about `x = W / 2`. -/
@[simp]
theorem lidSpeed_symm (W dx x : ℝ) : lidSpeed W dx (W - x) = lidSpeed W dx x := by
  simp only [lidSpeed]
  have h1 : -((W - x) - W) ^ 2 / dx ^ 2 = -x ^ 2 / dx ^ 2 := by ring
  have h2 : -(W - x) ^ 2 / dx ^ 2 = -(x - W) ^ 2 / dx ^ 2 := by ring
  rw [h1, h2, mul_comm]

/-- Nonnegativity `0 ≤ U_lid(x)` for all `x ∈ ℝ`. -/
theorem lidSpeed_nonneg (W dx x : ℝ) : 0 ≤ lidSpeed W dx x := by
  have h1 : Real.exp (-x ^ 2 / dx ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (sq_nonneg dx))
  have h2 : Real.exp (-(x - W) ^ 2 / dx ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg (x - W))) (sq_nonneg dx))
  exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

/-- Strict upper bound `U_lid(x) < 1` for all `W, δ_x, x ∈ ℝ`. -/
theorem lidSpeed_lt_one (W dx x : ℝ) :
    lidSpeed W dx x < 1 := by
  have h2_le : 1 - Real.exp (-(x - W) ^ 2 / dx ^ 2) ≤ 1 := by
    linarith [Real.exp_pos (-(x - W) ^ 2 / dx ^ 2)]
  have h1_nn : 0 ≤ 1 - Real.exp (-x ^ 2 / dx ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sq_nonneg dx)))
  have hmul : (1 - Real.exp (-x ^ 2 / dx ^ 2)) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) ≤
      1 - Real.exp (-x ^ 2 / dx ^ 2) := by
    simpa using mul_le_mul_of_nonneg_left h2_le h1_nn
  calc
    lidSpeed W dx x
      = (1 - Real.exp (-x ^ 2 / dx ^ 2)) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) := rfl
    _ ≤ 1 - Real.exp (-x ^ 2 / dx ^ 2) := hmul
    _ < 1 := sub_lt_self 1 (Real.exp_pos _)

/-! ### Pressure Poisson and Vorticity Transport Identities -/

/-- **Pressure Poisson identity**: on any open set `Ω ⊆ ℝ²`, for any `C³` velocity `(u, v)` and
`C²` pressure `p` solving the steady incompressible Navier--Stokes equations
(`curriedDiv2D u v = 0`, `R_x = 0`, `R_y = 0`) on `Ω`,
`∇² p = -(u_x² + 2 u_y v_x + v_y²)` at every `(x, y) ∈ Ω`. -/
theorem pressurePoisson_of_steadyMomentum (Re : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u v p : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) Ω)
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) Ω)
    (hp : ContDiffOn ℝ 2 (Function.uncurry p) Ω)
    (hdiv : ∀ x' y', (x', y') ∈ Ω → curriedDiv2D u v x' y' = 0)
    (hrx : ∀ x' y', (x', y') ∈ Ω → steadyMomentumResidualX Re u v p x' y' = 0)
    (hry : ∀ x' y', (x', y') ∈ Ω → steadyMomentumResidualY Re u v p x' y' = 0)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    curriedLaplacian2D p x y =
      -(curriedPartialX u x y ^ 2 + 2 * curriedPartialY u x y * curriedPartialX v x y +
        curriedPartialY v x y ^ 2) := by
  have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) Ω := hu.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (Function.uncurry v) Ω := hv.of_le (by norm_num)
  have hux_diff : DifferentiableAt ℝ (fun x' ↦ curriedPartialX u x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu2 hxy).1.differentiableAt
  have huy_diff : DifferentiableAt ℝ (fun x' ↦ curriedPartialY u x' y) x :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hu2 hxy).1.differentiableAt
  have hvx_diff : DifferentiableAt ℝ (fun y' ↦ curriedPartialX v x y') y :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hv2 hxy).2.differentiableAt
  have hvy_diff : DifferentiableAt ℝ (fun y' ↦ curriedPartialY v x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv2 hxy).2.differentiableAt
  have hu_at : DifferentiableAt ℝ (Function.uncurry u) (x, y) :=
    (hu2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hxy)
  have hv_at : DifferentiableAt ℝ (Function.uncurry v) (x, y) :=
    (hv2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hxy)
  have hu_x_diff : DifferentiableAt ℝ (fun x' ↦ u x' y) x :=
    (hasDerivAt_uncurry_fst hu_at rfl).differentiableAt
  have hv_x_diff : DifferentiableAt ℝ (fun x' ↦ v x' y) x :=
    (hasDerivAt_uncurry_fst hv_at rfl).differentiableAt
  have hu_y_diff : DifferentiableAt ℝ (fun y' ↦ u x y') y :=
    (hasDerivAt_uncurry_snd hu_at rfl).differentiableAt
  have hv_y_diff : DifferentiableAt ℝ (fun y' ↦ v x y') y :=
    (hasDerivAt_uncurry_snd hv_at rfl).differentiableAt
  have hpx_diff : DifferentiableAt ℝ (fun x' ↦ curriedPartialX p x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hp hxy).1.differentiableAt
  have hpy_diff : DifferentiableAt ℝ (fun y' ↦ curriedPartialY p x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hp hxy).2.differentiableAt
  have hux_c2 := contDiffOn_curriedPartialX (m := 2) hΩ hu
  have huy_c2 := contDiffOn_curriedPartialY (m := 2) hΩ hu
  have hvx_c2 := contDiffOn_curriedPartialX (m := 2) hΩ hv
  have hvy_c2 := contDiffOn_curriedPartialY (m := 2) hΩ hv
  have huxx_diff : DifferentiableAt ℝ (fun x' ↦ curriedPartialXX u x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hux_c2 hxy).1.differentiableAt
  have huyy_diff : DifferentiableAt ℝ (fun x' ↦ curriedPartialYY u x' y) x :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ huy_c2 hxy).1.differentiableAt
  have hvxx_diff : DifferentiableAt ℝ (fun y' ↦ curriedPartialXX v x y') y :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hvx_c2 hxy).2.differentiableAt
  have hvyy_diff : DifferentiableAt ℝ (fun y' ↦ curriedPartialYY v x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hvy_c2 hxy).2.differentiableAt
  have hdrx : deriv (fun x' ↦ steadyMomentumResidualX Re u v p x' y) x = 0 :=
    (Filter.EventuallyEq.deriv_eq
      ((eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ hrx x' y hx')).trans
      (deriv_const x 0)
  have hdry : deriv (fun y' ↦ steadyMomentumResidualY Re u v p x y') y = 0 :=
    (Filter.EventuallyEq.deriv_eq
      ((eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ hry x y' hy')).trans
      (deriv_const y 0)
  have hlap_u_x : curriedPartialX (curriedLaplacian2D u) x y =
      curriedPartialX (curriedPartialXX u) x y + curriedPartialX (curriedPartialYY u) x y := by
    rw [curriedPartialX_apply]
    simp only [curriedLaplacian2D_apply]
    exact (huxx_diff.hasDerivAt.add huyy_diff.hasDerivAt).deriv
  have hlap_v_y : curriedPartialY (curriedLaplacian2D v) x y =
      curriedPartialY (curriedPartialXX v) x y + curriedPartialY (curriedPartialYY v) x y := by
    rw [curriedPartialY_apply]
    simp only [curriedLaplacian2D_apply]
    exact (hvxx_diff.hasDerivAt.add hvyy_diff.hasDerivAt).deriv
  have hcomm_uyy : curriedPartialX (curriedPartialYY u) x y =
      curriedPartialY (curriedPartialXY u) x y :=
    curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ huy_c2 hxy
  have hcomm_vxx : curriedPartialY (curriedPartialXX v) x y =
      curriedPartialX (curriedPartialYX v) x y :=
    (curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hvx_c2 hxy).symm
  have hdiv_y_all : ∀ a b, (a, b) ∈ Ω →
      curriedPartialXY u a b + curriedPartialYY v a b = 0 := by
    intro a b hab
    rw [curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hu2 hab]
    have h0 : (fun y' ↦ curriedDiv2D u v a y') =ᶠ[nhds b] fun _ ↦ 0 :=
      (eventually_snd_mem_of_isOpen hΩ hab).mono fun y' hy' ↦ hdiv a y' hy'
    have hux_d : DifferentiableAt ℝ (fun y' ↦ curriedPartialX u a y') b :=
      (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu2 hab).2.differentiableAt
    have hvy_d : DifferentiableAt ℝ (fun y' ↦ curriedPartialY v a y') b :=
      (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv2 hab).2.differentiableAt
    have h0d := (hux_d.hasDerivAt.add hvy_d.hasDerivAt).deriv
    change deriv (fun y' ↦ curriedPartialX u a y' + curriedPartialY v a y') b = _ at h0d
    simp only [← curriedDiv2D_apply, h0.deriv_eq, deriv_const] at h0d
    exact h0d.symm
  have hdiv_x_all : ∀ a b, (a, b) ∈ Ω →
      curriedPartialXX u a b + curriedPartialYX v a b = 0 := by
    intro a b hab
    rw [← curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hv2 hab]
    have h0 : (fun x' ↦ curriedDiv2D u v x' b) =ᶠ[nhds a] fun _ ↦ 0 :=
      (eventually_fst_mem_of_isOpen hΩ hab).mono fun x' hx' ↦ hdiv x' b hx'
    have hux_d : DifferentiableAt ℝ (fun x' ↦ curriedPartialX u x' b) a :=
      (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu2 hab).1.differentiableAt
    have hvy_d : DifferentiableAt ℝ (fun x' ↦ curriedPartialY v x' b) a :=
      (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv2 hab).1.differentiableAt
    have h0d := (hux_d.hasDerivAt.add hvy_d.hasDerivAt).deriv
    change deriv (fun x' ↦ curriedPartialX u x' b + curriedPartialY v x' b) a = _ at h0d
    simp only [← curriedDiv2D_apply, h0.deriv_eq, deriv_const] at h0d
    exact h0d.symm
  have hlap_zero : curriedPartialX (curriedLaplacian2D u) x y +
      curriedPartialY (curriedLaplacian2D v) x y = 0 := by
    have hsum1 : curriedPartialX (curriedPartialXX u) x y +
        curriedPartialX (curriedPartialYX v) x y = 0 := by
      have hfn : (fun x' ↦ curriedPartialXX u x' y + curriedPartialYX v x' y) =ᶠ[nhds x]
          fun _ ↦ 0 :=
        (eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ hdiv_x_all x' y hx'
      have h1_diff : DifferentiableAt ℝ (fun x' ↦ curriedPartialYX v x' y) x :=
        (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hvx_c2 hxy).1.differentiableAt
      have hd := (huxx_diff.hasDerivAt.add h1_diff.hasDerivAt).deriv
      change deriv (fun x' ↦ curriedPartialXX u x' y + curriedPartialYX v x' y) x = _ at hd
      rw [hfn.deriv_eq, deriv_const] at hd
      exact hd.symm
    have hsum2 : curriedPartialY (curriedPartialXY u) x y +
        curriedPartialY (curriedPartialYY v) x y = 0 := by
      have hfn : (fun y' ↦ curriedPartialXY u x y' + curriedPartialYY v x y') =ᶠ[nhds y]
          fun _ ↦ 0 :=
        (eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ hdiv_y_all x y' hy'
      have h1_diff : DifferentiableAt ℝ (fun y' ↦ curriedPartialXY u x y') y :=
        (hasDerivAt_curriedPartialX_of_contDiffOn hΩ huy_c2 hxy).2.differentiableAt
      have hd := (h1_diff.hasDerivAt.add hvyy_diff.hasDerivAt).deriv
      change deriv (fun y' ↦ curriedPartialXY u x y' + curriedPartialYY v x y') y = _ at hd
      rw [hfn.deriv_eq, deriv_const] at hd
      exact hd.symm
    rw [hlap_u_x, hlap_v_y, hcomm_uyy, hcomm_vxx]
    linarith
  have hdrx_eval : deriv (fun x' ↦ steadyMomentumResidualX Re u v p x' y) x =
      curriedPartialX u x y ^ 2 + u x y * curriedPartialXX u x y +
        curriedPartialX v x y * curriedPartialY u x y + v x y * curriedPartialXY u x y +
        curriedPartialXX p x y - Re⁻¹ * curriedPartialX (curriedLaplacian2D u) x y := by
    have h1 : HasDerivAt (fun x' ↦ u x' y * curriedPartialX u x' y)
        (curriedPartialX u x y * curriedPartialX u x y + u x y * curriedPartialXX u x y) x :=
      hu_x_diff.hasDerivAt.mul hux_diff.hasDerivAt
    have h2 : HasDerivAt (fun x' ↦ v x' y * curriedPartialY u x' y)
        (curriedPartialX v x y * curriedPartialY u x y + v x y * curriedPartialXY u x y) x :=
      hv_x_diff.hasDerivAt.mul huy_diff.hasDerivAt
    have h3 : HasDerivAt (fun x' ↦ curriedPartialX p x' y) (curriedPartialXX p x y) x :=
      hpx_diff.hasDerivAt
    have hlap_u_diff : DifferentiableAt ℝ (fun x' ↦ curriedLaplacian2D u x' y) x := by
      have hfun : (fun x' ↦ curriedLaplacian2D u x' y) =
          fun x' ↦ curriedPartialXX u x' y + curriedPartialYY u x' y := rfl
      rw [hfun]
      exact huxx_diff.add huyy_diff
    have h4 : HasDerivAt (fun x' ↦ Re⁻¹ * curriedLaplacian2D u x' y)
        (Re⁻¹ * curriedPartialX (curriedLaplacian2D u) x y) x :=
      hlap_u_diff.hasDerivAt.const_mul Re⁻¹
    have htot := ((h1.add h2).add h3).sub h4
    have hfn : (fun x' ↦ steadyMomentumResidualX Re u v p x' y) =
        (((fun x' ↦ u x' y * curriedPartialX u x' y) +
          (fun x' ↦ v x' y * curriedPartialY u x' y)) +
          (fun x' ↦ curriedPartialX p x' y)) -
          (fun x' ↦ Re⁻¹ * curriedLaplacian2D u x' y) := by
      ext x'
      simp [steadyMomentumResidualX_apply, curriedLaplacian2D_apply]
    rw [hfn, htot.deriv]
    ring
  have hdry_eval : deriv (fun y' ↦ steadyMomentumResidualY Re u v p x y') y =
      curriedPartialY u x y * curriedPartialX v x y + u x y * curriedPartialYX v x y +
        curriedPartialY v x y ^ 2 + v x y * curriedPartialYY v x y +
        curriedPartialYY p x y - Re⁻¹ * curriedPartialY (curriedLaplacian2D v) x y := by
    have h1 : HasDerivAt (fun y' ↦ u x y' * curriedPartialX v x y')
        (curriedPartialY u x y * curriedPartialX v x y + u x y * curriedPartialYX v x y) y :=
      hu_y_diff.hasDerivAt.mul hvx_diff.hasDerivAt
    have h2 : HasDerivAt (fun y' ↦ v x y' * curriedPartialY v x y')
        (curriedPartialY v x y * curriedPartialY v x y + v x y * curriedPartialYY v x y) y :=
      hv_y_diff.hasDerivAt.mul hvy_diff.hasDerivAt
    have h3 : HasDerivAt (fun y' ↦ curriedPartialY p x y') (curriedPartialYY p x y) y :=
      hpy_diff.hasDerivAt
    have hlap_v_diff : DifferentiableAt ℝ (fun y' ↦ curriedLaplacian2D v x y') y := by
      have hfun : (fun y' ↦ curriedLaplacian2D v x y') =
          fun y' ↦ curriedPartialXX v x y' + curriedPartialYY v x y' := rfl
      rw [hfun]
      exact hvxx_diff.add hvyy_diff
    have h4 : HasDerivAt (fun y' ↦ Re⁻¹ * curriedLaplacian2D v x y')
        (Re⁻¹ * curriedPartialY (curriedLaplacian2D v) x y) y :=
      hlap_v_diff.hasDerivAt.const_mul Re⁻¹
    have htot := ((h1.add h2).add h3).sub h4
    have hfn : (fun y' ↦ steadyMomentumResidualY Re u v p x y') =
        (((fun y' ↦ u x y' * curriedPartialX v x y') +
          (fun y' ↦ v x y' * curriedPartialY v x y')) +
          (fun y' ↦ curriedPartialY p x y')) -
          (fun y' ↦ Re⁻¹ * curriedLaplacian2D v x y') := by
      ext y'
      simp [steadyMomentumResidualY_apply, curriedLaplacian2D_apply]
    rw [hfn, htot.deriv]
    ring
  rw [curriedLaplacian2D_apply]
  have huxx_vyx : curriedPartialXX u x y + curriedPartialYX v x y = 0 := hdiv_x_all x y hxy
  have huxy_vyy : curriedPartialXY u x y + curriedPartialYY v x y = 0 := hdiv_y_all x y hxy
  linear_combination hdrx - hdrx_eval + hdry - hdry_eval -
    u x y * huxx_vyx - v x y * huxy_vyy + Re⁻¹ * hlap_zero

/-- Pressure Poisson identity on `cavityInterior G` for any `C³`/`C²` steady cavity solution. -/
theorem pressurePoisson_of_isSteadyNavierStokes (G : CavityDomain) {u v p : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (cavityInterior G))
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) (cavityInterior G))
    (hp : ContDiffOn ℝ 2 (Function.uncurry p) (cavityInterior G))
    (hsol : IsSteadyNavierStokesSolution G u v p)
    {x y : ℝ} (hxy : (x, y) ∈ cavityInterior G) :
    curriedLaplacian2D p x y =
      -(curriedPartialX u x y ^ 2 + 2 * curriedPartialY u x y * curriedPartialX v x y +
        curriedPartialY v x y ^ 2) :=
  pressurePoisson_of_steadyMomentum G.Re (isOpen_cavityInterior G) hu hv hp
    (fun x' y' hmem ↦ (hsol.2.2.2 x' y' hmem).1)
    (fun x' y' hmem ↦ (hsol.2.2.2 x' y' hmem).2.1)
    (fun x' y' hmem ↦ (hsol.2.2.2 x' y' hmem).2.2) hxy

/-- Out-of-plane scalar vorticity `ω = ∂_x v - ∂_y u` of a planar velocity field `(u, v)`. -/
@[expose] noncomputable def scalarVorticity (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedScalarCurl2D u v x y

lemma scalarVorticity_def (u v : ℝ → ℝ → ℝ) :
    scalarVorticity u v = curriedScalarCurl2D u v := rfl

@[simp, grind =]
lemma scalarVorticity_apply (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    scalarVorticity u v x y = curriedPartialX v x y - curriedPartialY u x y := rfl

/-- Streamfunction vorticity `ω = -∇² ψ` for velocity `(u, v) = (∂_y ψ, -∂_x ψ)`. -/
@[expose] noncomputable def streamVorticity (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  scalarVorticity (streamVelU ψ) (streamVelV ψ) x y

lemma streamVorticity_def (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVorticity ψ x y = scalarVorticity (streamVelU ψ) (streamVelV ψ) x y := rfl

/-- Equivalence between streamfunction vorticity `∂_x (-∂_x ψ) - ∂_y (∂_y ψ)` and `-∇² ψ`. -/
@[simp, grind =]
theorem streamVorticity_eq_neg_laplacian2D (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVorticity ψ x y = -curriedLaplacian2D ψ x y :=
  scalarCurl2D_streamVel_eq_neg_laplacian2D ψ x y

/-- **Steady vorticity transport equation** (`u ω_x + v ω_y = Re⁻¹ (ω_xx + ω_yy)`): on any open
set `Ω ⊆ ℝ²`, taking the 2D curl `∂_x R_y - ∂_y R_x = 0` of the steady Navier--Stokes momentum
equations eliminates the pressure gradient identically at every `(x, y) ∈ Ω`. -/
theorem vorticityTransport_of_steadyMomentum (Re : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u v p : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) Ω)
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) Ω)
    (hp : ContDiffOn ℝ 2 (Function.uncurry p) Ω)
    (hdiv : ∀ x' y', (x', y') ∈ Ω → curriedDiv2D u v x' y' = 0)
    (hrx : ∀ x' y', (x', y') ∈ Ω → steadyMomentumResidualX Re u v p x' y' = 0)
    (hry : ∀ x' y', (x', y') ∈ Ω → steadyMomentumResidualY Re u v p x' y' = 0)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    curriedConvectiveDeriv2D u v (scalarVorticity u v) x y =
      Re⁻¹ * curriedLaplacian2D (scalarVorticity u v) x y := by
  have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) Ω := hu.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (Function.uncurry v) Ω := hv.of_le (by norm_num)
  have hux_c2 := contDiffOn_curriedPartialX (m := 2) hΩ hu
  have huy_c2 := contDiffOn_curriedPartialY (m := 2) hΩ hu
  have hvx_c2 := contDiffOn_curriedPartialX (m := 2) hΩ hv
  have hvy_c2 := contDiffOn_curriedPartialY (m := 2) hΩ hv
  have huxx_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialXX u x y') y :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hux_c2 hxy).2.differentiableAt
  have huyy_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialYY u x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ huy_c2 hxy).2.differentiableAt
  have hvxx_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialXX v x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hvx_c2 hxy).1.differentiableAt
  have hvyy_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialYY v x' y) x :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hvy_c2 hxy).1.differentiableAt
  have hvx_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialX v x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hv2 hxy).1.differentiableAt
  have huy_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialY u x' y) x :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hu2 hxy).1.differentiableAt
  have hvx_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialX v x y') y :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hv2 hxy).2.differentiableAt
  have huy_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialY u x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hu2 hxy).2.differentiableAt
  have hω_x : curriedPartialX (scalarVorticity u v) x y =
      curriedPartialXX v x y - curriedPartialXY u x y := by
    rw [curriedPartialX_apply]
    simp only [scalarVorticity_apply]
    exact (hvx_diff_x.hasDerivAt.sub huy_diff_x.hasDerivAt).deriv
  have hω_y : curriedPartialY (scalarVorticity u v) x y =
      curriedPartialYX v x y - curriedPartialYY u x y := by
    rw [curriedPartialY_apply]
    simp only [scalarVorticity_apply]
    exact (hvx_diff_y.hasDerivAt.sub huy_diff_y.hasDerivAt).deriv
  have hω_x_fn : (fun x' ↦ curriedPartialX (scalarVorticity u v) x' y) =ᶠ[nhds x]
      fun x' ↦ curriedPartialXX v x' y - curriedPartialXY u x' y :=
    (eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ by
      dsimp only
      rw [curriedPartialX_apply]
      simp only [scalarVorticity_apply]
      have hvxx := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hv2 hx').1.differentiableAt
      have huxy := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hu2 hx').1.differentiableAt
      exact (hvxx.hasDerivAt.sub huxy.hasDerivAt).deriv
  have hω_y_fn : (fun y' ↦ curriedPartialY (scalarVorticity u v) x y') =ᶠ[nhds y]
      fun y' ↦ curriedPartialYX v x y' - curriedPartialYY u x y' :=
    (eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ by
      dsimp only
      rw [curriedPartialY_apply]
      simp only [scalarVorticity_apply]
      have hvyx := (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hv2 hy').2.differentiableAt
      have huyy := (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hu2 hy').2.differentiableAt
      exact (hvyx.hasDerivAt.sub huyy.hasDerivAt).deriv
  have huxy_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialXY u x' y) x :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ huy_c2 hxy).1.differentiableAt
  have hvyx_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialYX v x y') y :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hvx_c2 hxy).2.differentiableAt
  have hω_xx : curriedPartialXX (scalarVorticity u v) x y =
      curriedPartialX (curriedPartialXX v) x y - curriedPartialX (curriedPartialXY u) x y := by
    rw [curriedPartialXX_apply, hω_x_fn.deriv_eq]
    exact (hvxx_diff_x.hasDerivAt.sub huxy_diff_x.hasDerivAt).deriv
  have hω_yy : curriedPartialYY (scalarVorticity u v) x y =
      curriedPartialY (curriedPartialYX v) x y - curriedPartialY (curriedPartialYY u) x y := by
    rw [curriedPartialYY_apply, hω_y_fn.deriv_eq]
    exact (hvyx_diff_y.hasDerivAt.sub huyy_diff_y.hasDerivAt).deriv
  have hdrx_y : deriv (fun y' ↦ steadyMomentumResidualX Re u v p x y') y = 0 :=
    (Filter.EventuallyEq.deriv_eq
      ((eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦ hrx x y' hy')).trans
      (deriv_const y 0)
  have hdry_x : deriv (fun x' ↦ steadyMomentumResidualY Re u v p x' y) x = 0 :=
    (Filter.EventuallyEq.deriv_eq
      ((eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦ hry x' y hx')).trans
      (deriv_const x 0)
  have hu_at : DifferentiableAt ℝ (Function.uncurry u) (x, y) :=
    (hu2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hxy)
  have hv_at : DifferentiableAt ℝ (Function.uncurry v) (x, y) :=
    (hv2.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hxy)
  have hu_y_diff : DifferentiableAt ℝ (fun y' ↦ u x y') y :=
    (hasDerivAt_uncurry_snd hu_at rfl).differentiableAt
  have hv_y_diff : DifferentiableAt ℝ (fun y' ↦ v x y') y :=
    (hasDerivAt_uncurry_snd hv_at rfl).differentiableAt
  have hu_x_diff : DifferentiableAt ℝ (fun x' ↦ u x' y) x :=
    (hasDerivAt_uncurry_fst hu_at rfl).differentiableAt
  have hv_x_diff : DifferentiableAt ℝ (fun x' ↦ v x' y) x :=
    (hasDerivAt_uncurry_fst hv_at rfl).differentiableAt
  have hux_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialX u x y') y :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hu2 hxy).2.differentiableAt
  have hvy_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialY v x' y) x :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hv2 hxy).1.differentiableAt
  have hpx_diff_y : DifferentiableAt ℝ (fun y' ↦ curriedPartialX p x y') y :=
    (hasDerivAt_curriedPartialX_of_contDiffOn hΩ hp hxy).2.differentiableAt
  have hpy_diff_x : DifferentiableAt ℝ (fun x' ↦ curriedPartialY p x' y) x :=
    (hasDerivAt_curriedPartialY_of_contDiffOn hΩ hp hxy).1.differentiableAt
  have hdrx_y_eval : deriv (fun y' ↦ steadyMomentumResidualX Re u v p x y') y =
      curriedPartialY u x y * curriedPartialX u x y + u x y * curriedPartialYX u x y +
        curriedPartialY v x y * curriedPartialY u x y + v x y * curriedPartialYY u x y +
        curriedPartialYX p x y -
        Re⁻¹ * (curriedPartialY (curriedPartialXX u) x y +
          curriedPartialY (curriedPartialYY u) x y) := by
    have h1 : HasDerivAt (fun y' ↦ u x y' * curriedPartialX u x y')
        (curriedPartialY u x y * curriedPartialX u x y + u x y * curriedPartialYX u x y) y :=
      hu_y_diff.hasDerivAt.mul hux_diff_y.hasDerivAt
    have h2 : HasDerivAt (fun y' ↦ v x y' * curriedPartialY u x y')
        (curriedPartialY v x y * curriedPartialY u x y + v x y * curriedPartialYY u x y) y :=
      hv_y_diff.hasDerivAt.mul huy_diff_y.hasDerivAt
    have h3 : HasDerivAt (fun y' ↦ curriedPartialX p x y') (curriedPartialYX p x y) y :=
      hpx_diff_y.hasDerivAt
    have h4 : HasDerivAt (fun y' ↦ Re⁻¹ * (curriedPartialXX u x y' + curriedPartialYY u x y'))
        (Re⁻¹ * (curriedPartialY (curriedPartialXX u) x y +
          curriedPartialY (curriedPartialYY u) x y)) y :=
      (huxx_diff_y.hasDerivAt.add huyy_diff_y.hasDerivAt).const_mul Re⁻¹
    have htot := ((h1.add h2).add h3).sub h4
    have hfn : (fun y' ↦ steadyMomentumResidualX Re u v p x y') =
        (((fun y' ↦ u x y' * curriedPartialX u x y') +
          (fun y' ↦ v x y' * curriedPartialY u x y')) +
          (fun y' ↦ curriedPartialX p x y')) -
          (fun y' ↦ Re⁻¹ * (curriedPartialXX u x y' + curriedPartialYY u x y')) := by
      ext y'
      simp [steadyMomentumResidualX_apply]
    rw [hfn, htot.deriv]
    ring
  have hdry_x_eval : deriv (fun x' ↦ steadyMomentumResidualY Re u v p x' y) x =
      curriedPartialX u x y * curriedPartialX v x y + u x y * curriedPartialXX v x y +
        curriedPartialX v x y * curriedPartialY v x y + v x y * curriedPartialXY v x y +
        curriedPartialXY p x y -
        Re⁻¹ * (curriedPartialX (curriedPartialXX v) x y +
          curriedPartialX (curriedPartialYY v) x y) := by
    have h1 : HasDerivAt (fun x' ↦ u x' y * curriedPartialX v x' y)
        (curriedPartialX u x y * curriedPartialX v x y + u x y * curriedPartialXX v x y) x :=
      hu_x_diff.hasDerivAt.mul hvx_diff_x.hasDerivAt
    have h2 : HasDerivAt (fun x' ↦ v x' y * curriedPartialY v x' y)
        (curriedPartialX v x y * curriedPartialY v x y + v x y * curriedPartialXY v x y) x :=
      hv_x_diff.hasDerivAt.mul hvy_diff_x.hasDerivAt
    have h3 : HasDerivAt (fun x' ↦ curriedPartialY p x' y) (curriedPartialXY p x y) x :=
      hpy_diff_x.hasDerivAt
    have h4 : HasDerivAt (fun x' ↦ Re⁻¹ * (curriedPartialXX v x' y + curriedPartialYY v x' y))
        (Re⁻¹ * (curriedPartialX (curriedPartialXX v) x y +
          curriedPartialX (curriedPartialYY v) x y)) x :=
      (hvxx_diff_x.hasDerivAt.add hvyy_diff_x.hasDerivAt).const_mul Re⁻¹
    have htot := ((h1.add h2).add h3).sub h4
    have hfn : (fun x' ↦ steadyMomentumResidualY Re u v p x' y) =
        (((fun x' ↦ u x' y * curriedPartialX v x' y) +
          (fun x' ↦ v x' y * curriedPartialY v x' y)) +
          (fun x' ↦ curriedPartialY p x' y)) -
          (fun x' ↦ Re⁻¹ * (curriedPartialXX v x' y + curriedPartialYY v x' y)) := by
      ext x'
      simp [steadyMomentumResidualY_apply]
    rw [hfn, htot.deriv]
    ring
  have hcomm_p : curriedPartialXY p x y = curriedPartialYX p x y :=
    curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hp hxy
  have hcomm_u : curriedPartialXY u x y = curriedPartialYX u x y :=
    curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hu2 hxy
  have hcomm_v : curriedPartialXY v x y = curriedPartialYX v x y :=
    curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hv2 hxy
  have hcomm_uxx : curriedPartialY (curriedPartialXX u) x y =
      curriedPartialX (curriedPartialXY u) x y := by
    have hlhs : curriedPartialY (curriedPartialXX u) x y =
        curriedPartialYX (curriedPartialX u) x y := rfl
    have h1 : (fun x' ↦ curriedPartialYX u x' y) =ᶠ[nhds x]
        fun x' ↦ curriedPartialXY u x' y :=
      (eventually_fst_mem_of_isOpen hΩ hxy).mono fun x' hx' ↦
        (curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hu2 hx').symm
    rw [hlhs, ← curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hux_c2 hxy,
      curriedPartialXY_apply, curriedPartialX_apply]
    exact Filter.EventuallyEq.deriv_eq h1
  have hcomm_vyy : curriedPartialX (curriedPartialYY v) x y =
      curriedPartialY (curriedPartialYX v) x y := by
    have hlhs : curriedPartialX (curriedPartialYY v) x y =
        curriedPartialXY (curriedPartialY v) x y := rfl
    have h1 : (fun y' ↦ curriedPartialXY v x y') =ᶠ[nhds y]
        fun y' ↦ curriedPartialYX v x y' :=
      (eventually_snd_mem_of_isOpen hΩ hxy).mono fun y' hy' ↦
        curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hv2 hy'
    rw [hlhs, curriedPartialXY_eq_curriedPartialYX_of_contDiffOn hΩ hvy_c2 hxy,
      curriedPartialYX_apply, curriedPartialY_apply]
    exact Filter.EventuallyEq.deriv_eq h1
  have hdiv_xy : curriedPartialX u x y + curriedPartialY v x y = 0 := by
    simpa [curriedDiv2D_apply] using hdiv x y hxy
  rw [curriedConvectiveDeriv2D_apply, curriedLaplacian2D_apply, hω_x, hω_y, hω_xx, hω_yy]
  rw [← hcomm_u, hcomm_uxx] at hdrx_y_eval
  rw [hcomm_p, hcomm_v, hcomm_vyy] at hdry_x_eval
  linear_combination (hdry_x - hdry_x_eval) - (hdrx_y - hdrx_y_eval) -
    (curriedPartialX v x y - curriedPartialY u x y) * hdiv_xy

/-- Steady vorticity transport equation on `cavityInterior G` for any `C³`/`C²` steady cavity
solution. -/
theorem vorticityTransport_of_isSteadyNavierStokes (G : CavityDomain) {u v p : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (cavityInterior G))
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) (cavityInterior G))
    (hp : ContDiffOn ℝ 2 (Function.uncurry p) (cavityInterior G))
    (hsol : IsSteadyNavierStokesSolution G u v p)
    {x y : ℝ} (hxy : (x, y) ∈ cavityInterior G) :
    curriedConvectiveDeriv2D u v (scalarVorticity u v) x y =
      G.Re⁻¹ * curriedLaplacian2D (scalarVorticity u v) x y :=
  vorticityTransport_of_steadyMomentum G.Re (isOpen_cavityInterior G) hu hv hp
    (fun x' y' hmem ↦ (hsol.2.2.2 x' y' hmem).1)
    (fun x' y' hmem ↦ (hsol.2.2.2 x' y' hmem).2.1)
    (fun x' y' hmem ↦ (hsol.2.2.2 x' y' hmem).2.2) hxy

attribute [nolint defsWithUnderscore]
  CavityDomain.W CavityDomain.D CavityDomain.Re CavityDomain.dx CavityDomain.dy
  standardCavityDomain cavitySet cavityInterior heightFromFloor yFromHeight heightEquiv
  reynoldsNumber nondimCoord nondimVel nondimPressure
  steadyMomentumResidualX steadyMomentumResidualY IsSteadyNavierStokesSolution
  toTauCetiVelocity toTauCetiPressure lidSpeed scalarVorticity streamVorticity

end Papers.arxiv_2610_38814
