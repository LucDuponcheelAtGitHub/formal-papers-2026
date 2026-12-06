module
/- Source paper attribution (adapted work):
   Adapted from S. Clain et al. (https://arxiv.org/abs/2609.28121); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spatial-Radial Averaging and Exact Conservation Laws for the P2D Battery Model

Cell geometry, physical battery parameters, spatial and radial averaging operators, second-order
quadrature and composition/product approximation bounds, and exact macroscopic conservation and
interface-potential identities for the pseudo-two-dimensional (P2D) Doyle–Fuller–Newman lithium-ion
cell model of S. Clain, M. C. Lucas, M. T. Malheiro, and C. M. Costa,
*An efficient 0D-space conservative and positivity preserving battery model* (`arXiv:2609.28121`).

## Main declarations

- **Cell geometry and physical parameters**: `DoyleFullerNewman.CellParams` (with `xEn`, `xEp`,
  `xCp`, `xMidSep`, `lenTotal`, `omegaNeg`, `omegaSep`, `omegaPos`, `omegaCell`, `porosityVolume`,
  `initialElectrolyteMass`), `DoyleFullerNewman.CellParams.IsPhysical`,
  `DoyleFullerNewman.sampleCellParams`, `DoyleFullerNewman.instIsPhysicalSampleCellParams`.
- **Averaging operators and second-order bounds**: `DoyleFullerNewman.intervalAvg`,
  `DoyleFullerNewman.trapezoidalAvg`, `DoyleFullerNewman.radialBallAvg`,
  `DoyleFullerNewman.radialBallAvg_eq_sphere_volume_avg`,
  `DoyleFullerNewman.intervalAvg_comp_affine`,
  `DoyleFullerNewman.abs_intervalAvg_sub_midpoint_le`,
  `DoyleFullerNewman.abs_intervalAvg_sub_trapezoidalAvg_le`,
  `DoyleFullerNewman.abs_intervalAvg_comp_sub_le`,
  `DoyleFullerNewman.abs_intervalAvg_mul_sub_midpoint_le`,
  `DoyleFullerNewman.abs_intervalAvg_mul_sub_mul_intervalAvg_le`.
- **Solid-phase and electrolyte conservation laws**:
  `DoyleFullerNewman.radial_ball_flux_integral_eq`,
  `DoyleFullerNewman.solid_radial_avg_conservation`, `DoyleFullerNewman.hasDerivAt_intervalAvg`,
  `DoyleFullerNewman.solid_spatial_avg_conservation`,
  `DoyleFullerNewman.electrolyte_anode_balance`, `DoyleFullerNewman.electrolyte_cathode_balance`,
  `DoyleFullerNewman.electrolyte_separator_balance`,
  `DoyleFullerNewman.electrolyte_anode_deriv_balance`,
  `DoyleFullerNewman.electrolyte_cathode_deriv_balance`,
  `DoyleFullerNewman.electrolyte_separator_deriv_balance`,
  `DoyleFullerNewman.electrolyte_global_rate_eq_zero`,
  `DoyleFullerNewman.electrolyte_global_mass_conservation`,
  `DoyleFullerNewman.CellParams.electrolyte_mass_eq_initialElectrolyteMass`.
- **Currents, step kernels, collector potentials, and Butler–Volmer exchange**:
  `DoyleFullerNewman.electronic_current_neg_eq_integral`,
  `DoyleFullerNewman.electronic_current_pos_eq_neg_integral`,
  `DoyleFullerNewman.collector_current_eq_neg_avg`,
  `DoyleFullerNewman.collector_current_eq_pos_avg`,
  `DoyleFullerNewman.global_bv_charge_conservation`, `DoyleFullerNewman.upperStepKernel`,
  `DoyleFullerNewman.lowerStepKernel`, `DoyleFullerNewman.integral_upperStepKernel`,
  `DoyleFullerNewman.integral_lowerStepKernel`, `DoyleFullerNewman.collector_potential_neg_eq`,
  `DoyleFullerNewman.collector_potential_pos_eq`, `DoyleFullerNewman.ionicCurrentDensity`,
  `DoyleFullerNewman.ionic_potential_grad_eq_zero`,
  `DoyleFullerNewman.area_mul_ionic_current_neg_interface_eq`,
  `DoyleFullerNewman.area_mul_ionic_current_pos_interface_eq`,
  `DoyleFullerNewman.ionic_current_sep_interface_eq`, `DoyleFullerNewman.overpotential`,
  `DoyleFullerNewman.exchangeCurrentVol`, `DoyleFullerNewman.exchangeCurrentVol_eq_ref_mul`.

## Source correspondence

- `sec2_P2Dmodel.tex` and `sec7_simulations.tex`:
  `\label{table::P2D_notations}`,
  `\label{defn_overpotential}`.
- `sec3_averageModel.tex`:
  `\label{eq::anode_species_conc}`,
  `\label{eq::elec_potential_catode}`.
- `sec4_0Dmodel.tex` (§4.1, lines 5–17):
  affine commutation and second-order midpoint, trapezoidal, composition, and product bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace DoyleFullerNewman

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Cell Geometry and Physical Battery Parameters -/

/-- Geometric, transport, thermodynamic, and electrochemical reaction parameters of a three-region
lithium-ion cell (negative electrode, separator, positive electrode). -/
@[ext]
structure CellParams where
  /-- Left current-collector coordinate $x_{cn}$ of the negative electrode $[m]$. -/
  xCn : ℝ
  /-- Thickness $L_n$ of the negative electrode $[m]$. -/
  lenNeg : ℝ
  /-- Thickness $L_s$ of the separator $[m]$. -/
  lenSep : ℝ
  /-- Thickness $L_p$ of the positive electrode $[m]$. -/
  lenPos : ℝ
  /-- Characteristic spherical active-particle radius $R_n$ in the negative electrode $[m]$. -/
  radiusNeg : ℝ
  /-- Characteristic spherical active-particle radius $R_p$ in the positive electrode $[m]$. -/
  radiusPos : ℝ
  /-- Orthogonal cross-sectional cut-plane area $A$ of the cell $[m^2]$. -/
  area : ℝ
  /-- Electrolyte porosity $\varepsilon_n$ in the negative electrode $[-]$. -/
  porosityNeg : ℝ
  /-- Electrolyte porosity $\varepsilon_s$ in the separator $[-]$. -/
  porositySep : ℝ
  /-- Electrolyte porosity $\varepsilon_p$ in the positive electrode $[-]$. -/
  porosityPos : ℝ
  /-- Faraday constant $F$ $[C\,\mathrm{mol}^{-1}]$. -/
  faraday : ℝ
  /-- Inverse thermal potential $f = F / (R T)$ $[V^{-1}]$. -/
  invThermalPotential : ℝ
  /-- Cation transference number $t^+$ $[-]$. -/
  transference : ℝ
  /-- Solid-phase lithium diffusivity $D_n$ in the negative electrode $[m^2\,s^{-1}]$. -/
  diffSolidNeg : ℝ
  /-- Solid-phase lithium diffusivity $D_p$ in the positive electrode $[m^2\,s^{-1}]$. -/
  diffSolidPos : ℝ
  /-- Effective electrolyte diffusivity $D_{en}$ in the negative electrode $[m^2\,s^{-1}]$. -/
  diffElecNeg : ℝ
  /-- Effective electrolyte diffusivity $D_{es}$ in the separator $[m^2\,s^{-1}]$. -/
  diffElecSep : ℝ
  /-- Effective electrolyte diffusivity $D_{ep}$ in the positive electrode $[m^2\,s^{-1}]$. -/
  diffElecPos : ℝ
  /-- Effective electronic conductivity $\sigma_n$ in the negative electrode $[S\,m^{-1}]$. -/
  condSolidNeg : ℝ
  /-- Effective electronic conductivity $\sigma_p$ in the positive electrode $[S\,m^{-1}]$. -/
  condSolidPos : ℝ
  /-- Effective ionic conductivity $\sigma_{en}$ in the negative electrode $[S\,m^{-1}]$. -/
  condElecNeg : ℝ
  /-- Effective ionic conductivity $\sigma_{es}$ in the separator $[S\,m^{-1}]$. -/
  condElecSep : ℝ
  /-- Effective ionic conductivity $\sigma_{ep}$ in the positive electrode $[S\,m^{-1}]$. -/
  condElecPos : ℝ
  /-- Anodic charge-transfer coefficient $\alpha_n$ $[-]$. -/
  alphaNeg : ℝ
  /-- Cathodic charge-transfer coefficient $\alpha_p$ $[-]$. -/
  alphaPos : ℝ
  /-- Specific interfacial active surface area $a_n$ of the negative electrode $[m^{-1}]$. -/
  activeAreaNeg : ℝ
  /-- Specific interfacial active surface area $a_p$ of the positive electrode $[m^{-1}]$. -/
  activeAreaPos : ℝ
  /-- Electrochemical reaction rate constant $r_n$ in the negative electrode. -/
  rateNeg : ℝ
  /-- Electrochemical reaction rate constant $r_p$ in the positive electrode. -/
  ratePos : ℝ
  /-- Maximum solid-phase molar concentration $c_n^{\max}$ in the negative electrode. -/
  maxConcNeg : ℝ
  /-- Maximum solid-phase molar concentration $c_p^{\max}$ in the positive electrode. -/
  maxConcPos : ℝ
  /-- Reference solid-phase molar concentration $c_n^\star$ in the negative electrode. -/
  refConcNeg : ℝ
  /-- Reference solid-phase molar concentration $c_p^\star$ in the positive electrode. -/
  refConcPos : ℝ
  /-- Reference electrolyte molar concentration $c_{en}^\star$ in the negative electrode. -/
  refConcElecNeg : ℝ
  /-- Reference electrolyte molar concentration $c_{ep}^\star$ in the positive electrode. -/
  refConcElecPos : ℝ
  /-- Initial uniform electrolyte molar concentration $c_e^0$ $[\mathrm{mol}\,m^{-3}]$. -/
  initConcElec : ℝ
  /-- Open-circuit potential $U_{en}$ of the negative electrode $[V]$. -/
  ocpNeg : ℝ
  /-- Open-circuit potential $U_{ep}$ of the positive electrode $[V]$. -/
  ocpPos : ℝ

namespace CellParams

/-- Anode-separator interface coordinate $x_{en} = x_{cn} + L_n$. -/
def xEn (P : CellParams) : ℝ := P.xCn + P.lenNeg

/-- Separator-cathode interface coordinate $x_{ep} = x_{en} + L_s$. -/
def xEp (P : CellParams) : ℝ := P.xEn + P.lenSep

/-- Right current-collector coordinate $x_{cp} = x_{ep} + L_p$ of the positive electrode. -/
def xCp (P : CellParams) : ℝ := P.xEp + P.lenPos

/-- Midpoint coordinate $x_m = (x_{en} + x_{ep}) / 2$ of the separator. -/
noncomputable def xMidSep (P : CellParams) : ℝ := (P.xEn + P.xEp) / 2

/-- Total cell thickness $L = L_n + L_s + L_p$. -/
def lenTotal (P : CellParams) : ℝ := P.lenNeg + P.lenSep + P.lenPos

/-- Spatial interval $\Omega_n = [x_{cn}, x_{en}]$ of the negative electrode. -/
def omegaNeg (P : CellParams) : Set ℝ := Set.Icc P.xCn P.xEn

/-- Spatial interval $\Omega_s = [x_{en}, x_{ep}]$ of the separator. -/
def omegaSep (P : CellParams) : Set ℝ := Set.Icc P.xEn P.xEp

/-- Spatial interval $\Omega_p = [x_{ep}, x_{cp}]$ of the positive electrode. -/
def omegaPos (P : CellParams) : Set ℝ := Set.Icc P.xEp P.xCp

/-- Spatial interval $\Omega = [x_{cn}, x_{cp}]$ of the whole cell. -/
def omegaCell (P : CellParams) : Set ℝ := Set.Icc P.xCn P.xCp

/-- Effective electrolyte pore length $\varepsilon_n L_n + \varepsilon_s L_s + \varepsilon_p L_p$
per unit cross-sectional area. -/
def porosityVolume (P : CellParams) : ℝ :=
  P.porosityNeg * P.lenNeg + P.porositySep * P.lenSep + P.porosityPos * P.lenPos

/-- Initial conserved electrolyte cation mass $M^0 = (\varepsilon_n L_n + \varepsilon_s L_s +
\varepsilon_p L_p) c_e^0$ per unit cross-sectional area. -/
def initialElectrolyteMass (P : CellParams) : ℝ := P.porosityVolume * P.initConcElec

theorem xEn_def (P : CellParams) : P.xEn = P.xCn + P.lenNeg := rfl
theorem xEp_def (P : CellParams) : P.xEp = P.xEn + P.lenSep := rfl
theorem xCp_def (P : CellParams) : P.xCp = P.xEp + P.lenPos := rfl
theorem xMidSep_def (P : CellParams) : P.xMidSep = (P.xEn + P.xEp) / 2 := rfl
theorem lenTotal_def (P : CellParams) : P.lenTotal = P.lenNeg + P.lenSep + P.lenPos := rfl
theorem omegaNeg_def (P : CellParams) : P.omegaNeg = Set.Icc P.xCn P.xEn := rfl
theorem omegaSep_def (P : CellParams) : P.omegaSep = Set.Icc P.xEn P.xEp := rfl
theorem omegaPos_def (P : CellParams) : P.omegaPos = Set.Icc P.xEp P.xCp := rfl
theorem omegaCell_def (P : CellParams) : P.omegaCell = Set.Icc P.xCn P.xCp := rfl

theorem porosityVolume_def (P : CellParams) :
    P.porosityVolume =
      P.porosityNeg * P.lenNeg + P.porositySep * P.lenSep + P.porosityPos * P.lenPos := rfl

theorem initialElectrolyteMass_def (P : CellParams) :
    P.initialElectrolyteMass = P.porosityVolume * P.initConcElec := rfl

@[simp, grind =] theorem xEn_sub_xCn (P : CellParams) : P.xEn - P.xCn = P.lenNeg := by
  rw [xEn_def]; ring
@[simp, grind =] theorem xEp_sub_xEn (P : CellParams) : P.xEp - P.xEn = P.lenSep := by
  rw [xEp_def]; ring
@[simp, grind =] theorem xCp_sub_xEp (P : CellParams) : P.xCp - P.xEp = P.lenPos := by
  rw [xCp_def]; ring
@[simp, grind =] theorem xCp_sub_xCn (P : CellParams) : P.xCp - P.xCn = P.lenTotal := by
  rw [xCp_def, xEp_def, xEn_def, lenTotal_def]; ring
@[simp, grind =] theorem xMidSep_sub_xEn (P : CellParams) : P.xMidSep - P.xEn = P.lenSep / 2 := by
  rw [xMidSep_def, xEp_def]; ring
@[simp, grind =] theorem xEp_sub_xMidSep (P : CellParams) : P.xEp - P.xMidSep = P.lenSep / 2 := by
  rw [xMidSep_def, xEp_def]; ring
@[simp, grind =] theorem mem_omegaNeg {P : CellParams} {x : ℝ} :
    x ∈ P.omegaNeg ↔ P.xCn ≤ x ∧ x ≤ P.xEn := Iff.rfl
@[simp, grind =] theorem mem_omegaSep {P : CellParams} {x : ℝ} :
    x ∈ P.omegaSep ↔ P.xEn ≤ x ∧ x ≤ P.xEp := Iff.rfl
@[simp, grind =] theorem mem_omegaPos {P : CellParams} {x : ℝ} :
    x ∈ P.omegaPos ↔ P.xEp ≤ x ∧ x ≤ P.xCp := Iff.rfl
@[simp, grind =] theorem mem_omegaCell {P : CellParams} {x : ℝ} :
    x ∈ P.omegaCell ↔ P.xCn ≤ x ∧ x ≤ P.xCp := Iff.rfl

/-- Physical admissibility predicate for a lithium-ion cell parameter tuple: strict positivity of
geometric dimensions, porosities, thermodynamic constants, transport coefficients, reaction rates,
and reference/initial concentrations, with transfer numbers and reference concentrations strictly
interior to their physical intervals. -/
class IsPhysical (P : CellParams) : Prop where
  /-- Strictly positive negative-electrode thickness $L_n > 0$. -/
  lenNeg_pos : 0 < P.lenNeg
  /-- Strictly positive separator thickness $L_s > 0$. -/
  lenSep_pos : 0 < P.lenSep
  /-- Strictly positive positive-electrode thickness $L_p > 0$. -/
  lenPos_pos : 0 < P.lenPos
  /-- Strictly positive negative-electrode particle radius $R_n > 0$. -/
  radiusNeg_pos : 0 < P.radiusNeg
  /-- Strictly positive positive-electrode particle radius $R_p > 0$. -/
  radiusPos_pos : 0 < P.radiusPos
  /-- Strictly positive cell cross-sectional area $A > 0$. -/
  area_pos : 0 < P.area
  /-- Strictly positive negative-electrode porosity $\varepsilon_n > 0$. -/
  porosityNeg_pos : 0 < P.porosityNeg
  /-- Strictly positive separator porosity $\varepsilon_s > 0$. -/
  porositySep_pos : 0 < P.porositySep
  /-- Strictly positive positive-electrode porosity $\varepsilon_p > 0$. -/
  porosityPos_pos : 0 < P.porosityPos
  /-- Strictly positive Faraday constant $F > 0$. -/
  faraday_pos : 0 < P.faraday
  /-- Strictly positive inverse thermal potential $f > 0$. -/
  invThermalPotential_pos : 0 < P.invThermalPotential
  /-- Strictly positive cation transference number $t^+ > 0$. -/
  transference_pos : 0 < P.transference
  /-- Cation transference number strictly below unity $t^+ < 1$. -/
  transference_lt_one : P.transference < 1
  /-- Strictly positive solid diffusivity $D_n > 0$ in the negative electrode. -/
  diffSolidNeg_pos : 0 < P.diffSolidNeg
  /-- Strictly positive solid diffusivity $D_p > 0$ in the positive electrode. -/
  diffSolidPos_pos : 0 < P.diffSolidPos
  /-- Strictly positive electrolyte diffusivity $D_{en} > 0$ in the negative electrode. -/
  diffElecNeg_pos : 0 < P.diffElecNeg
  /-- Strictly positive electrolyte diffusivity $D_{es} > 0$ in the separator. -/
  diffElecSep_pos : 0 < P.diffElecSep
  /-- Strictly positive electrolyte diffusivity $D_{ep} > 0$ in the positive electrode. -/
  diffElecPos_pos : 0 < P.diffElecPos
  /-- Strictly positive electronic conductivity $\sigma_n > 0$ in the negative electrode. -/
  condSolidNeg_pos : 0 < P.condSolidNeg
  /-- Strictly positive electronic conductivity $\sigma_p > 0$ in the positive electrode. -/
  condSolidPos_pos : 0 < P.condSolidPos
  /-- Strictly positive ionic conductivity $\sigma_{en} > 0$ in the negative electrode. -/
  condElecNeg_pos : 0 < P.condElecNeg
  /-- Strictly positive ionic conductivity $\sigma_{es} > 0$ in the separator. -/
  condElecSep_pos : 0 < P.condElecSep
  /-- Strictly positive ionic conductivity $\sigma_{ep} > 0$ in the positive electrode. -/
  condElecPos_pos : 0 < P.condElecPos
  /-- Strictly positive anodic transfer coefficient $\alpha_n > 0$. -/
  alphaNeg_pos : 0 < P.alphaNeg
  /-- Anodic transfer coefficient strictly below unity $\alpha_n < 1$. -/
  alphaNeg_lt_one : P.alphaNeg < 1
  /-- Strictly positive cathodic transfer coefficient $\alpha_p > 0$. -/
  alphaPos_pos : 0 < P.alphaPos
  /-- Cathodic transfer coefficient strictly below unity $\alpha_p < 1$. -/
  alphaPos_lt_one : P.alphaPos < 1
  /-- Strictly positive active surface area $a_n > 0$ in the negative electrode. -/
  activeAreaNeg_pos : 0 < P.activeAreaNeg
  /-- Strictly positive active surface area $a_p > 0$ in the positive electrode. -/
  activeAreaPos_pos : 0 < P.activeAreaPos
  /-- Strictly positive reaction rate constant $r_n > 0$ in the negative electrode. -/
  rateNeg_pos : 0 < P.rateNeg
  /-- Strictly positive reaction rate constant $r_p > 0$ in the positive electrode. -/
  ratePos_pos : 0 < P.ratePos
  /-- Strictly positive maximum solid concentration $c_n^{\max} > 0$ in the negative electrode. -/
  maxConcNeg_pos : 0 < P.maxConcNeg
  /-- Strictly positive maximum solid concentration $c_p^{\max} > 0$ in the positive electrode. -/
  maxConcPos_pos : 0 < P.maxConcPos
  /-- Strictly positive reference solid concentration $c_n^\star > 0$ in the negative electrode. -/
  refConcNeg_pos : 0 < P.refConcNeg
  /-- Strictly positive reference solid concentration $c_p^\star > 0$ in the positive electrode. -/
  refConcPos_pos : 0 < P.refConcPos
  /-- Reference negative-electrode solid concentration strictly below saturation. -/
  refConcNeg_lt_maxConcNeg : P.refConcNeg < P.maxConcNeg
  /-- Reference positive-electrode solid concentration strictly below saturation. -/
  refConcPos_lt_maxConcPos : P.refConcPos < P.maxConcPos
  /-- Strictly positive reference electrolyte concentration $c_{en}^\star > 0$ in the anode. -/
  refConcElecNeg_pos : 0 < P.refConcElecNeg
  /-- Strictly positive reference electrolyte concentration $c_{ep}^\star > 0$ in the cathode. -/
  refConcElecPos_pos : 0 < P.refConcElecPos
  /-- Strictly positive initial electrolyte concentration $c_e^0 > 0$. -/
  initConcElec_pos : 0 < P.initConcElec

/-- Strict ordering $x_{cn} < x_{en}$ across the negative electrode. -/
theorem xCn_lt_xEn (P : CellParams) [P.IsPhysical] : P.xCn < P.xEn := by
  rw [xEn_def]; linarith [IsPhysical.lenNeg_pos (P := P)]

/-- Strict ordering $x_{en} < x_{ep}$ across the separator. -/
theorem xEn_lt_xEp (P : CellParams) [P.IsPhysical] : P.xEn < P.xEp := by
  rw [xEp_def]; linarith [IsPhysical.lenSep_pos (P := P)]

/-- Strict ordering $x_{ep} < x_{cp}$ across the positive electrode. -/
theorem xEp_lt_xCp (P : CellParams) [P.IsPhysical] : P.xEp < P.xCp := by
  rw [xCp_def]; linarith [IsPhysical.lenPos_pos (P := P)]

/-- Strict ordering $x_{cn} < x_{cp}$ across the entire cell. -/
theorem xCn_lt_xCp (P : CellParams) [P.IsPhysical] : P.xCn < P.xCp :=
  (P.xCn_lt_xEn.trans P.xEn_lt_xEp).trans P.xEp_lt_xCp

/-- The separator midpoint lies strictly to the right of $x_{en}$. -/
theorem xEn_lt_xMidSep (P : CellParams) [P.IsPhysical] : P.xEn < P.xMidSep := by
  rw [xMidSep_def]; linarith [P.xEn_lt_xEp]

/-- The separator midpoint lies strictly to the left of $x_{ep}$. -/
theorem xMidSep_lt_xEp (P : CellParams) [P.IsPhysical] : P.xMidSep < P.xEp := by
  rw [xMidSep_def]; linarith [P.xEn_lt_xEp]

/-- Strict positivity of the total cell thickness $L = L_n + L_s + L_p > 0$. -/
theorem lenTotal_pos (P : CellParams) [P.IsPhysical] : 0 < P.lenTotal := by
  rw [lenTotal_def]
  linarith [IsPhysical.lenNeg_pos (P := P), IsPhysical.lenSep_pos (P := P),
    IsPhysical.lenPos_pos (P := P)]

/-- Strict positivity of $\varepsilon_n L_n + \varepsilon_s L_s + \varepsilon_p L_p > 0$. -/
theorem porosityVolume_pos (P : CellParams) [P.IsPhysical] : 0 < P.porosityVolume := by
  rw [porosityVolume_def]
  linarith [mul_pos (IsPhysical.porosityNeg_pos (P := P)) (IsPhysical.lenNeg_pos (P := P)),
    mul_pos (IsPhysical.porositySep_pos (P := P)) (IsPhysical.lenSep_pos (P := P)),
    mul_pos (IsPhysical.porosityPos_pos (P := P)) (IsPhysical.lenPos_pos (P := P))]

/-- Strict positivity of the initial electrolyte cation mass $M^0 > 0$. -/
theorem initialElectrolyteMass_pos (P : CellParams) [P.IsPhysical] :
    0 < P.initialElectrolyteMass := by
  rw [initialElectrolyteMass_def]
  exact mul_pos P.porosityVolume_pos IsPhysical.initConcElec_pos

/-- Strict positivity of $1 - t^+ > 0$. -/
theorem one_sub_transference_pos (P : CellParams) [P.IsPhysical] : 0 < 1 - P.transference :=
  sub_pos.mpr IsPhysical.transference_lt_one

/-- Strict positivity of $1 - \alpha_n > 0$. -/
theorem one_sub_alphaNeg_pos (P : CellParams) [P.IsPhysical] : 0 < 1 - P.alphaNeg :=
  sub_pos.mpr IsPhysical.alphaNeg_lt_one

/-- Strict positivity of $1 - \alpha_p > 0$. -/
theorem one_sub_alphaPos_pos (P : CellParams) [P.IsPhysical] : 0 < 1 - P.alphaPos :=
  sub_pos.mpr IsPhysical.alphaPos_lt_one

/-- The three subdomain intervals cover the full cell interval $[x_{cn}, x_{cp}]$. -/
theorem omegaCell_eq_union (P : CellParams) [P.IsPhysical] :
    P.omegaNeg ∪ P.omegaSep ∪ P.omegaPos = P.omegaCell := by
  rw [omegaNeg_def, omegaSep_def, omegaPos_def, omegaCell_def,
    Icc_union_Icc_eq_Icc P.xCn_lt_xEn.le P.xEn_lt_xEp.le,
    Icc_union_Icc_eq_Icc (P.xCn_lt_xEn.trans P.xEn_lt_xEp).le P.xEp_lt_xCp.le]

end CellParams

/-- Benchmark physical lithium-ion cell parameter set matching the simulation parameters of the
paper ($A = 10^{-4}\,\mathrm{m}^2$, $L_n = 80\,\mu\mathrm{m}$, $L_s = 25\,\mu\mathrm{m}$,
$L_p = 100\,\mu\mathrm{m}$). -/
noncomputable def sampleCellParams : CellParams :=
  { xCn := 0, lenNeg := 80 / 1000000, lenSep := 25 / 1000000, lenPos := 100 / 1000000
    radiusNeg := 108 / 88500000, radiusPos := 108 / 72300000, area := 1 / 10000
    porosityNeg := 36 / 100, porositySep := 30 / 100, porosityPos := 36 / 100
    faraday := 96487, invThermalPotential := 3868 / 100, transference := 364 / 1000
    diffSolidNeg := 1 / 10 ^ 14, diffSolidPos := 1 / 10 ^ 14
    diffElecNeg := 165 / 10 ^ 13, diffElecSep := 2 / 10 ^ 10, diffElecPos := 415 / 10 ^ 13
    condSolidNeg := 100, condSolidPos := 1 / 2
    condElecNeg := 1 / 10, condElecSep := 1 / 10, condElecPos := 1 / 10
    alphaNeg := 1 / 2, alphaPos := 1 / 2, activeAreaNeg := 885000, activeAreaPos := 723000
    rateNeg := 27 / 10 ^ 12, ratePos := 18 / 10 ^ 13
    maxConcNeg := 50000, maxConcPos := 30000, refConcNeg := 25000, refConcPos := 15000
    refConcElecNeg := 1000, refConcElecPos := 1000, initConcElec := 1000
    ocpNeg := 0, ocpPos := 38 / 10 }

/-- The benchmark lithium-ion cell parameter tuple satisfies all physical admissibility bounds. -/
instance instIsPhysicalSampleCellParams : sampleCellParams.IsPhysical := by
  constructor <;> norm_num [sampleCellParams]

/-! ### 2. Spatial and Radial Averaging Operators and Second-Order Approximation Bounds -/

/-- Spatial interval average $\overline{u} = (b - a)^{-1} \int_a^b u(x)\,dx$ over $[a, b]$. -/
noncomputable def intervalAvg (u : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, u x

/-- Two-point trapezoidal endpoint average $(u(a) + u(b)) / 2$ over $[a, b]$. -/
noncomputable def trapezoidalAvg (u : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (u a + u b) / 2

/-- Spherical radial volume average $(3 / R^3) \int_0^R c(r)\,r^2\,dr$ over a ball of radius $R$. -/
noncomputable def radialBallAvg (c : ℝ → ℝ) (R : ℝ) : ℝ :=
  (3 / R ^ 3) * ∫ r in (0 : ℝ)..R, c r * r ^ 2

theorem intervalAvg_def (u : ℝ → ℝ) (a b : ℝ) :
    intervalAvg u a b = (b - a)⁻¹ * ∫ x in a..b, u x := rfl
theorem trapezoidalAvg_def (u : ℝ → ℝ) (a b : ℝ) : trapezoidalAvg u a b = (u a + u b) / 2 := rfl
theorem radialBallAvg_def (c : ℝ → ℝ) (R : ℝ) :
    radialBallAvg c R = (3 / R ^ 3) * ∫ r in (0 : ℝ)..R, c r * r ^ 2 := rfl

@[simp, grind =] theorem intervalAvg_self (u : ℝ → ℝ) (a : ℝ) : intervalAvg u a a = 0 := by
  simp [intervalAvg_def]
@[simp] theorem intervalAvg_zero (a b : ℝ) : intervalAvg (fun _ ↦ 0) a b = 0 := by
  simp [intervalAvg_def]

@[simp] theorem intervalAvg_const {a b : ℝ} (hab : a ≠ b) (k : ℝ) :
    intervalAvg (fun _ ↦ k) a b = k := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [intervalAvg_def, intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel_left₀ hba]

/-- Multiplying `intervalAvg u a b` by `b - a` recovers the integral when `a ≠ b`. -/
theorem mul_intervalAvg_eq_integral {a b : ℝ} (hab : a ≠ b) (u : ℝ → ℝ) :
    (b - a) * intervalAvg u a b = ∫ x in a..b, u x := by
  rw [intervalAvg_def, mul_inv_cancel_left₀ (sub_ne_zero.mpr hab.symm)]

/-- Congruence of `intervalAvg` for functions agreeing on `Set.Icc a b` (`a ≤ b`). -/
theorem intervalAvg_congr {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (huv : ∀ x ∈ Set.Icc a b, u x = v x) : intervalAvg u a b = intervalAvg v a b := by
  rw [intervalAvg_def, intervalAvg_def]
  exact congrArg _ (intervalIntegral.integral_congr fun x hx ↦
    huv x (by rwa [uIcc_of_le hab] at hx))

/-- Homogeneity of `intervalAvg` under scalar multiplication. -/
theorem intervalAvg_smul (α : ℝ) (u : ℝ → ℝ) (a b : ℝ) :
    intervalAvg (fun x ↦ α * u x) a b = α * intervalAvg u a b := by
  rw [intervalAvg_def, intervalAvg_def, intervalIntegral.integral_const_mul]; ring

@[simp] theorem intervalAvg_neg (u : ℝ → ℝ) (a b : ℝ) :
    intervalAvg (fun x ↦ -u x) a b = -intervalAvg u a b := by
  rw [intervalAvg_def, intervalAvg_def, intervalIntegral.integral_neg, mul_neg]

/-- Additivity of `intervalAvg` on interval-integrable functions. -/
theorem intervalAvg_add {u v : ℝ → ℝ} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) (hv : IntervalIntegrable v volume a b) :
    intervalAvg (fun x ↦ u x + v x) a b = intervalAvg u a b + intervalAvg v a b := by
  rw [intervalAvg_def, intervalAvg_def, intervalAvg_def, intervalIntegral.integral_add hu hv,
    mul_add]

/-- Subtraction law for `intervalAvg` on interval-integrable functions. -/
theorem intervalAvg_sub {u v : ℝ → ℝ} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) (hv : IntervalIntegrable v volume a b) :
    intervalAvg (fun x ↦ u x - v x) a b = intervalAvg u a b - intervalAvg v a b := by
  rw [intervalAvg_def, intervalAvg_def, intervalAvg_def, intervalIntegral.integral_sub hu hv,
    mul_sub]

/-- If `u` maps `[a, b]` (`a < b`) into `[y₁, y₂]`, then its interval average lies in `[y₁, y₂]`. -/
theorem intervalAvg_mem_Icc {u : ℝ → ℝ} {a b y₁ y₂ : ℝ} (hab : a < b)
    (hu_int : IntervalIntegrable u volume a b)
    (hu_mem : ∀ x ∈ Set.Icc a b, u x ∈ Set.Icc y₁ y₂) : intervalAvg u a b ∈ Set.Icc y₁ y₂ := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hlo := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hu_int
    fun x hx ↦ (hu_mem x hx).1
  have hhi := intervalIntegral.integral_mono_on hab.le hu_int intervalIntegrable_const
    fun x hx ↦ (hu_mem x hx).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  rw [intervalAvg_def]
  exact ⟨by simpa [inv_mul_cancel_left₀ hlen.ne'] using
      mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hlen).le,
    by simpa [inv_mul_cancel_left₀ hlen.ne'] using
      mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hlen).le⟩

@[simp] theorem trapezoidalAvg_const (k a b : ℝ) : trapezoidalAvg (fun _ ↦ k) a b = k := by
  rw [trapezoidalAvg_def]; ring

@[simp, grind =] theorem trapezoidalAvg_self (u : ℝ → ℝ) (a : ℝ) : trapezoidalAvg u a a = u a := by
  rw [trapezoidalAvg_def]; ring

/-- Endpoint symmetry of `trapezoidalAvg`. -/
theorem trapezoidalAvg_symm (u : ℝ → ℝ) (a b : ℝ) :
    trapezoidalAvg u a b = trapezoidalAvg u b a := by
  rw [trapezoidalAvg_def, trapezoidalAvg_def]; ring

@[simp, grind =] theorem radialBallAvg_zero_radius (c : ℝ → ℝ) : radialBallAvg c 0 = 0 := by
  simp [radialBallAvg_def]

@[simp] theorem radialBallAvg_zero (R : ℝ) : radialBallAvg (fun _ ↦ 0) R = 0 := by
  simp [radialBallAvg_def]

@[simp] theorem radialBallAvg_const {R : ℝ} (hR : R ≠ 0) (k : ℝ) :
    radialBallAvg (fun _ ↦ k) R = k := by
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR
  rw [radialBallAvg_def, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; field_simp [hR3]

/-- Equivalence between $(3 / R^3) \int_0^R c(r)\,r^2\,dr$ and the spherical-shell volume average
$(\frac{4}{3}\pi R^3)^{-1} \int_0^R 4\pi r^2 c(r)\,dr$ for $R > 0$. -/
theorem radialBallAvg_eq_sphere_volume_avg (c : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    (3 / R ^ 3) * ∫ r in (0 : ℝ)..R, c r * r ^ 2 =
      (4 / 3 * Real.pi * R ^ 3)⁻¹ * ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * c r := by
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hint : (∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * c r) =
      4 * Real.pi * ∫ r in (0 : ℝ)..R, c r * r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hint]; field_simp [hR3, hpi]

/-- Exact commutation of `intervalAvg` with affine functions $y \mapsto \alpha y + \beta$ on any
nondegenerate interval $[a, b]$ ($a < b$). -/
theorem intervalAvg_comp_affine {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a b) (α β : ℝ) :
    intervalAvg (fun x ↦ α * u x + β) a b = α * intervalAvg u a b + β := by
  rw [intervalAvg_add (hu.const_mul α) intervalIntegrable_const, intervalAvg_smul,
    intervalAvg_const hab.ne]

/-- Second-order midpoint approximation for the spatial average on $[x_1, x_2]$ ($x_1 < x_2$):
if $|u''(x)| \le M_2$ on $[x_1, x_2]$, then
$|\overline{u} - u((x_1 + x_2)/2)| \le \frac{M_2}{24}(x_2 - x_1)^2$. -/
theorem abs_intervalAvg_sub_midpoint_le {u u' u'' : ℝ → ℝ} {x₁ x₂ M₂ : ℝ} (hx : x₁ < x₂)
    (hu : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u' (u'' x) x)
    (hM₂ : ∀ x ∈ Set.Icc x₁ x₂, |u'' x| ≤ M₂) :
    |intervalAvg u x₁ x₂ - u ((x₁ + x₂) / 2)| ≤ M₂ / 24 * (x₂ - x₁) ^ 2 := by
  have hlen : 0 < x₂ - x₁ := sub_pos.mpr hx
  have hquad := PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_hasDerivAt_second hx.le
    (fun x hmem ↦ (hu x hmem).continuousAt.continuousWithinAt)
    (fun x hmem ↦ hu x (Ioo_subset_Icc_self hmem))
    (fun x hmem ↦ hu' x (Ioo_subset_Icc_self hmem))
    (fun x hmem ↦ hM₂ x (Ioo_subset_Icc_self hmem))
  have hrew : intervalAvg u x₁ x₂ - u ((x₁ + x₂) / 2) =
      (x₂ - x₁)⁻¹ * ((∫ x in x₁..x₂, u x) - (x₂ - x₁) * u ((x₁ + x₂) / 2)) := by
    rw [intervalAvg_def]; field_simp [hlen.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hlen)]
  exact (mul_le_mul_of_nonneg_left hquad (inv_pos.mpr hlen).le).trans_eq (by field_simp [hlen.ne'])

/-- Second-order trapezoidal approximation for the spatial average on $[x_1, x_2]$ ($x_1 < x_2$):
if $|u''(x)| \le M_2$ on $[x_1, x_2]$ with interval-integrable $u''$, then
$|\overline{u} - (u(x_1) + u(x_2))/2| \le \frac{M_2}{12}(x_2 - x_1)^2$. -/
theorem abs_intervalAvg_sub_trapezoidalAvg_le {u u' u'' : ℝ → ℝ} {x₁ x₂ M₂ : ℝ} (hx : x₁ < x₂)
    (hu : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u' (u'' x) x)
    (hu'' : IntervalIntegrable u'' volume x₁ x₂)
    (hM₂ : ∀ x ∈ Set.Icc x₁ x₂, |u'' x| ≤ M₂) :
    |intervalAvg u x₁ x₂ - trapezoidalAvg u x₁ x₂| ≤ M₂ / 12 * (x₂ - x₁) ^ 2 := by
  have hlen : 0 < x₂ - x₁ := sub_pos.mpr hx
  have htrap := intervalIntegral.abs_integral_sub_trapezoidalRule_le hx.le hu hu' hu'' hM₂
  have hrew : intervalAvg u x₁ x₂ - trapezoidalAvg u x₁ x₂ =
      (x₂ - x₁)⁻¹ * ((∫ x in x₁..x₂, u x) - intervalIntegral.trapezoidalRule u x₁ x₂) := by
    rw [intervalAvg_def, trapezoidalAvg_def, intervalIntegral.trapezoidalRule_def]
    field_simp [hlen.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hlen)]
  exact (mul_le_mul_of_nonneg_left htrap (inv_pos.mpr hlen).le).trans_eq (by field_simp [hlen.ne'])

private lemma lip_on_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {y₁ y₂ N₁ : ℝ}
    (hf : ∀ y ∈ Set.Icc y₁ y₂, HasDerivAt f (f' y) y)
    (hN₁ : ∀ y ∈ Set.Icc y₁ y₂, |f' y| ≤ N₁)
    {a b : ℝ} (ha : a ∈ Set.Icc y₁ y₂) (hb : b ∈ Set.Icc y₁ y₂) : |f a - f b| ≤ N₁ * |a - b| := by
  have hcont : ContinuousOn f (Set.Icc y₁ y₂) :=
    fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Set.Icc a b ⊆ Set.Icc y₁ y₂ := Icc_subset_Icc ha.1 hb.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab (hcont.mono hsub)
      fun y hy ↦ hf y (hsub (Ioo_subset_Icc_self hy))
    rw [abs_sub_comm, show f b - f a = f' c * (b - a) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')], abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hN₁ c (hsub (Ioo_subset_Icc_self hc))) (abs_nonneg _)
  · simp
  · have hsub : Set.Icc b a ⊆ Set.Icc y₁ y₂ := Icc_subset_Icc hb.1 ha.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hba (hcont.mono hsub)
      fun y hy ↦ hf y (hsub (Ioo_subset_Icc_self hy))
    rw [show f a - f b = f' c * (a - b) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hba.ne')], abs_mul]
    exact mul_le_mul_of_nonneg_right (hN₁ c (hsub (Ioo_subset_Icc_self hc))) (abs_nonneg _)

/-- Second-order composition approximation $\overline{f \circ u} = f(\overline{u}) + O((x_2-x_1)^2)$
on $[x_1, x_2]$ ($x_1 < x_2$): if $u([x_1, x_2]) \subseteq [y_1, y_2]$ with $|f'| \le N_1$,
$|f''| \le N_2$ on $[y_1, y_2]$ and $|u'| \le M_1$, $|u''| \le M_2$ on $[x_1, x_2]$, then
$|\overline{f \circ u} - f(\overline{u})| \le \frac{N_2 M_1^2 + 2 N_1 M_2}{24}(x_2 - x_1)^2$. -/
theorem abs_intervalAvg_comp_sub_le {f f' f'' u u' u'' : ℝ → ℝ}
    {x₁ x₂ y₁ y₂ N₁ N₂ M₁ M₂ : ℝ} (hx : x₁ < x₂)
    (hu_mem : ∀ x ∈ Set.Icc x₁ x₂, u x ∈ Set.Icc y₁ y₂)
    (hf : ∀ y ∈ Set.Icc y₁ y₂, HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc y₁ y₂, HasDerivAt f' (f'' y) y)
    (hN₁ : ∀ y ∈ Set.Icc y₁ y₂, |f' y| ≤ N₁) (hN₂ : ∀ y ∈ Set.Icc y₁ y₂, |f'' y| ≤ N₂)
    (hu : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u' (u'' x) x)
    (hM₁ : ∀ x ∈ Set.Icc x₁ x₂, |u' x| ≤ M₁) (hM₂ : ∀ x ∈ Set.Icc x₁ x₂, |u'' x| ≤ M₂) :
    |intervalAvg (f ∘ u) x₁ x₂ - f (intervalAvg u x₁ x₂)| ≤
      (N₂ * M₁ ^ 2 + 2 * N₁ * M₂) / 24 * (x₂ - x₁) ^ 2 := by
  set m : ℝ := (x₁ + x₂) / 2 with hm_def
  have hm_mem : m ∈ Set.Icc x₁ x₂ := ⟨by linarith [hm_def], by linarith [hm_def]⟩
  have hN₁_nn : 0 ≤ N₁ := (abs_nonneg _).trans (hN₁ (u m) (hu_mem m hm_mem))
  have hN₂_nn : 0 ≤ N₂ := (abs_nonneg _).trans (hN₂ (u m) (hu_mem m hm_mem))
  have hu_int : IntervalIntegrable u volume x₁ x₂ :=
    (show ContinuousOn u (uIcc x₁ x₂) by
      rw [uIcc_of_le hx.le]
      exact fun x hmem ↦ (hu x hmem).continuousAt.continuousWithinAt).intervalIntegrable
  have havg_mem : intervalAvg u x₁ x₂ ∈ Set.Icc y₁ y₂ := intervalAvg_mem_Icc hx hu_int hu_mem
  have hg1 : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt (f ∘ u) (f' (u x) * u' x) x :=
    fun x hmem ↦ (hf (u x) (hu_mem x hmem)).comp x (hu x hmem)
  have hg2 : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt (fun s ↦ f' (u s) * u' s)
      (f'' (u x) * u' x ^ 2 + f' (u x) * u'' x) x := fun x hmem ↦ by
    have hd1 : HasDerivAt (fun s ↦ f' (u s)) (f'' (u x) * u' x) x :=
      (hf' (u x) (hu_mem x hmem)).comp x (hu x hmem)
    convert hd1.mul (hu' x hmem) using 1; ring
  have hg_bound : ∀ x ∈ Set.Icc x₁ x₂,
      |f'' (u x) * u' x ^ 2 + f' (u x) * u'' x| ≤ N₂ * M₁ ^ 2 + N₁ * M₂ := fun x hmem ↦ by
    have ht1 : |f'' (u x) * u' x ^ 2| ≤ N₂ * M₁ ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hN₂ (u x) (hu_mem x hmem))
        (pow_le_pow_left₀ (abs_nonneg _) (hM₁ x hmem) 2) (by positivity) hN₂_nn
    have ht2 : |f' (u x) * u'' x| ≤ N₁ * M₂ := by
      rw [abs_mul]
      exact mul_le_mul (hN₁ (u x) (hu_mem x hmem)) (hM₂ x hmem) (abs_nonneg _) hN₁_nn
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hmid_g := abs_intervalAvg_sub_midpoint_le hx hg1 hg2 hg_bound
  have hmid_u := abs_intervalAvg_sub_midpoint_le hx hu hu' hM₂
  have hlip_f := lip_on_Icc_of_hasDerivAt hf hN₁ (hu_mem m hm_mem) havg_mem
  rw [abs_sub_comm (u m)] at hlip_f
  have hstep2 := hlip_f.trans (mul_le_mul_of_nonneg_left hmid_u hN₁_nn)
  have htri : |intervalAvg (f ∘ u) x₁ x₂ - f (intervalAvg u x₁ x₂)| ≤
      |intervalAvg (f ∘ u) x₁ x₂ - (f ∘ u) m| + |f (u m) - f (intervalAvg u x₁ x₂)| := by
    simpa [Function.comp] using abs_sub_le (intervalAvg (f ∘ u) x₁ x₂) (f (u m))
      (f (intervalAvg u x₁ x₂))
  linarith

/-- Second-order midpoint approximation for the spatial average of a product on $[x_1, x_2]$
($x_1 < x_2$):
$|\overline{uv} - u(m)v(m)| \le \frac{M_{u,2} M_{v,0} + 2 M_{u,1} M_{v,1} + M_{u,0} M_{v,2}}{24}
(x_2 - x_1)^2$. -/
theorem abs_intervalAvg_mul_sub_midpoint_le {u u' u'' v v' v'' : ℝ → ℝ}
    {x₁ x₂ M_u0 M_u1 M_u2 M_v0 M_v1 M_v2 : ℝ} (hx : x₁ < x₂)
    (hu : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt u' (u'' x) x)
    (hMu0 : ∀ x ∈ Set.Icc x₁ x₂, |u x| ≤ M_u0)
    (hMu1 : ∀ x ∈ Set.Icc x₁ x₂, |u' x| ≤ M_u1) (hMu2 : ∀ x ∈ Set.Icc x₁ x₂, |u'' x| ≤ M_u2)
    (hv : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt v' (v'' x) x)
    (hMv0 : ∀ x ∈ Set.Icc x₁ x₂, |v x| ≤ M_v0)
    (hMv1 : ∀ x ∈ Set.Icc x₁ x₂, |v' x| ≤ M_v1) (hMv2 : ∀ x ∈ Set.Icc x₁ x₂, |v'' x| ≤ M_v2) :
    |intervalAvg (fun x ↦ u x * v x) x₁ x₂ - u ((x₁ + x₂) / 2) * v ((x₁ + x₂) / 2)| ≤
      (M_u2 * M_v0 + 2 * M_u1 * M_v1 + M_u0 * M_v2) / 24 * (x₂ - x₁) ^ 2 := by
  have hx1_mem : x₁ ∈ Set.Icc x₁ x₂ := left_mem_Icc.mpr hx.le
  have hMu0_nn : 0 ≤ M_u0 := (abs_nonneg _).trans (hMu0 x₁ hx1_mem)
  have hMu1_nn : 0 ≤ M_u1 := (abs_nonneg _).trans (hMu1 x₁ hx1_mem)
  have hMu2_nn : 0 ≤ M_u2 := (abs_nonneg _).trans (hMu2 x₁ hx1_mem)
  have hw1 : ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun s ↦ u s * v s) (u' x * v x + u x * v' x) x :=
    fun x hmem ↦ (hu x hmem).mul (hv x hmem)
  have hw2 : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt (fun s ↦ u' s * v s + u s * v' s)
      (u'' x * v x + 2 * (u' x * v' x) + u x * v'' x) x := fun x hmem ↦ by
    convert ((hu' x hmem).mul (hv x hmem)).add ((hu x hmem).mul (hv' x hmem)) using 1; ring
  have hw_bound : ∀ x ∈ Set.Icc x₁ x₂,
      |u'' x * v x + 2 * (u' x * v' x) + u x * v'' x| ≤
        M_u2 * M_v0 + 2 * M_u1 * M_v1 + M_u0 * M_v2 := fun x hmem ↦ by
    have b1 : |u'' x * v x| ≤ M_u2 * M_v0 := by
      rw [abs_mul]; exact mul_le_mul (hMu2 x hmem) (hMv0 x hmem) (abs_nonneg _) hMu2_nn
    have b2 : |2 * (u' x * v' x)| ≤ 2 * (M_u1 * M_v1) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMu1 x hmem) (hMv1 x hmem) (abs_nonneg _) hMu1_nn) (by norm_num)
    have b3 : |u x * v'' x| ≤ M_u0 * M_v2 := by
      rw [abs_mul]; exact mul_le_mul (hMu0 x hmem) (hMv2 x hmem) (abs_nonneg _) hMu0_nn
    linarith [abs_add_le (u'' x * v x + 2 * (u' x * v' x)) (u x * v'' x),
      abs_add_le (u'' x * v x) (2 * (u' x * v' x))]
  exact abs_intervalAvg_sub_midpoint_le hx hw1 hw2 hw_bound

private lemma continuousOn_of_lip_on_Icc {u : ℝ → ℝ} {x₁ x₂ L : ℝ} (hx : x₁ < x₂)
    (hlip : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc x₁ x₂, |u x - u y| ≤ L * |x - y|) :
    ContinuousOn u (Set.Icc x₁ x₂) := by
  have hL : 0 ≤ L := by
    have h0 := hlip x₁ (left_mem_Icc.mpr hx.le) x₂ (right_mem_Icc.mpr hx.le)
    rw [abs_sub_comm x₁ x₂, abs_of_pos (sub_pos.mpr hx)] at h0
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) (sub_pos.mpr hx)
  rw [Metric.continuousOn_iff]
  intro x hmem ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc
    |u y - u x| ≤ L * |y - x| := hlip y hy x hmem
    _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma abs_sub_intervalAvg_le_of_lip {u : ℝ → ℝ} {x₁ x₂ L : ℝ} (hx : x₁ < x₂)
    (hcont : ContinuousOn u (Set.Icc x₁ x₂))
    (hlip : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc x₁ x₂, |u x - u y| ≤ L * |x - y|)
    {x : ℝ} (hx_mem : x ∈ Set.Icc x₁ x₂) : |u x - intervalAvg u x₁ x₂| ≤ L * (x₂ - x₁) := by
  have hlen : 0 < x₂ - x₁ := sub_pos.mpr hx
  have hu_int : IntervalIntegrable u volume x₁ x₂ := by
    rw [← uIcc_of_le hx.le] at hcont; exact hcont.intervalIntegrable
  have hL : 0 ≤ L := by
    have h0 := hlip x₁ (left_mem_Icc.mpr hx.le) x₂ (right_mem_Icc.mpr hx.le)
    rw [abs_sub_comm x₁ x₂, abs_of_pos hlen] at h0
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) hlen
  have hrew : u x - intervalAvg u x₁ x₂ = (x₂ - x₁)⁻¹ * ∫ y in x₁..x₂, (u x - u y) := by
    rw [intervalAvg_def, intervalIntegral.integral_sub intervalIntegrable_const hu_int,
      intervalIntegral.integral_const, smul_eq_mul]; field_simp [hlen.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hlen)]
  have hint_le : |∫ y in x₁..x₂, (u x - u y)| ≤ ∫ _ in x₁..x₂, L * (x₂ - x₁) :=
    (intervalIntegral.abs_integral_le_integral_abs hx.le).trans <|
      intervalIntegral.integral_mono_on hx.le (intervalIntegrable_const.sub hu_int).abs
        intervalIntegrable_const fun y hy ↦ (hlip x hx_mem y hy).trans <|
          mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [hx_mem.2, hy.1],
            by linarith [hx_mem.1, hy.2]⟩) hL
  refine (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hlen).le).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel_left₀ hlen.ne']

/-- Second-order product factorization bound $\overline{uv} = \overline{u}\,\overline{v} +
O((x_2 - x_1)^2)$ on $[x_1, x_2]$ ($x_1 < x_2$): if $u$ and $v$ are Lipschitz on $[x_1, x_2]$ with
constants $L_u$ and $L_v$, then
$|\overline{uv} - \overline{u}\,\overline{v}| \le L_u L_v (x_2 - x_1)^2$. -/
theorem abs_intervalAvg_mul_sub_mul_intervalAvg_le {u v : ℝ → ℝ} {x₁ x₂ L_u L_v : ℝ}
    (hx : x₁ < x₂)
    (hu : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc x₁ x₂, |u x - u y| ≤ L_u * |x - y|)
    (hv : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc x₁ x₂, |v x - v y| ≤ L_v * |x - y|) :
    |intervalAvg (fun x ↦ u x * v x) x₁ x₂ - intervalAvg u x₁ x₂ * intervalAvg v x₁ x₂| ≤
      L_u * L_v * (x₂ - x₁) ^ 2 := by
  have hlen : 0 < x₂ - x₁ := sub_pos.mpr hx
  have hcont_u : ContinuousOn u (Set.Icc x₁ x₂) := continuousOn_of_lip_on_Icc hx hu
  have hcont_v : ContinuousOn v (Set.Icc x₁ x₂) := continuousOn_of_lip_on_Icc hx hv
  have hLu_len : 0 ≤ L_u * (x₂ - x₁) :=
    (abs_nonneg _).trans (abs_sub_intervalAvg_le_of_lip hx hcont_u hu (left_mem_Icc.mpr hx.le))
  set uBar := intervalAvg u x₁ x₂
  set vBar := intervalAvg v x₁ x₂
  have hu_int : IntervalIntegrable u volume x₁ x₂ :=
    (uIcc_of_le hx.le ▸ hcont_u).intervalIntegrable
  have hv_int : IntervalIntegrable v volume x₁ x₂ :=
    (uIcc_of_le hx.le ▸ hcont_v).intervalIntegrable
  have huv_int : IntervalIntegrable (fun x ↦ u x * v x) volume x₁ x₂ :=
    (uIcc_of_le hx.le ▸ hcont_u.mul hcont_v).intervalIntegrable
  have hprod_int : IntervalIntegrable (fun x ↦ (u x - uBar) * (v x - vBar)) volume x₁ x₂ :=
    (uIcc_of_le hx.le ▸
      (hcont_u.sub continuousOn_const).mul (hcont_v.sub continuousOn_const)).intervalIntegrable
  have hcov : intervalAvg (fun x ↦ (u x - uBar) * (v x - vBar)) x₁ x₂ =
      intervalAvg (fun x ↦ u x * v x) x₁ x₂ - uBar * vBar := by
    have hexp : (fun x ↦ (u x - uBar) * (v x - vBar)) =
        fun x ↦ (u x * v x - uBar * v x) - (vBar * u x - uBar * vBar) := by ext x; ring
    rw [hexp, intervalAvg_sub (huv_int.sub (hv_int.const_mul uBar))
      ((hu_int.const_mul vBar).sub intervalIntegrable_const),
      intervalAvg_sub huv_int (hv_int.const_mul uBar),
      intervalAvg_sub (hu_int.const_mul vBar) intervalIntegrable_const,
      intervalAvg_smul, intervalAvg_smul, intervalAvg_const hx.ne]
    change (intervalAvg (fun x ↦ u x * v x) x₁ x₂ - uBar * vBar) - (vBar * uBar - uBar * vBar) = _
    ring
  rw [← hcov, intervalAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hlen)]
  have hint_le : |∫ x in x₁..x₂, (u x - uBar) * (v x - vBar)| ≤
      ∫ _ in x₁..x₂, (L_u * (x₂ - x₁)) * (L_v * (x₂ - x₁)) :=
    (intervalIntegral.abs_integral_le_integral_abs hx.le).trans <|
      intervalIntegral.integral_mono_on hx.le hprod_int.abs intervalIntegrable_const fun x hx_m ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_sub_intervalAvg_le_of_lip hx hcont_u hu hx_m)
          (abs_sub_intervalAvg_le_of_lip hx hcont_v hv hx_m) (abs_nonneg _) hLu_len
  refine (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hlen).le).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, inv_mul_cancel_left₀ hlen.ne']; ring

/-! ### 3. Solid-Phase and Electrolyte Conservation Laws -/

/-- Radial spherical diffusion integral identity over $[0, R]$: if the radial flux $q(r)$ satisfies
$q'(r) = (\partial_t c)(r)\,r^2$ on $[0, R]$ with $q(0) = 0$ and
$q(R) = -(j^{\mathrm{BV}} / (a F)) R^2$, then
$\int_0^R (\partial_t c)(r)\,r^2\,dr = -(j^{\mathrm{BV}} / (a F)) R^2$. -/
theorem radial_ball_flux_integral_eq {dt_c q : ℝ → ℝ} {R jBV a F : ℝ} (hR : 0 < R)
    (hdt : ContinuousOn dt_c (Set.Icc 0 R))
    (hq : ∀ r ∈ Set.Icc 0 R, HasDerivAt q (dt_c r * r ^ 2) r)
    (hq0 : q 0 = 0) (hqR : q R = -(jBV / (a * F)) * R ^ 2) :
    ∫ r in (0 : ℝ)..R, dt_c r * r ^ 2 = -(jBV / (a * F)) * R ^ 2 := by
  have hint : IntervalIntegrable (fun r ↦ dt_c r * r ^ 2) volume 0 R :=
    (uIcc_of_le hR.le ▸ hdt.mul (continuous_pow 2).continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hq r (by rwa [uIcc_of_le hR.le] at hr)) hint, hqR, hq0, sub_zero]

/-- Exact radial-average species conservation inside an electrode particle: under the active-surface
scaling $a R = 3 \varepsilon$ with $R > 0$, $\varepsilon > 0$, and $F \ne 0$,
$\varepsilon \frac{3}{R^3} \int_0^R (\partial_t c)(r)\,r^2\,dr = -j^{\mathrm{BV}} / F$. -/
theorem solid_radial_avg_conservation {dt_c q : ℝ → ℝ} {R ε a F jBV : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (haR : a * R = 3 * ε) (hF : F ≠ 0)
    (hdt : ContinuousOn dt_c (Set.Icc 0 R))
    (hq : ∀ r ∈ Set.Icc 0 R, HasDerivAt q (dt_c r * r ^ 2) r)
    (hq0 : q 0 = 0) (hqR : q R = -(jBV / (a * F)) * R ^ 2) :
    ε * ((3 / R ^ 3) * ∫ r in (0 : ℝ)..R, dt_c r * r ^ 2) = -jBV / F := by
  rw [radial_ball_flux_integral_eq hR hdt hq hq0 hqR]
  have haR_pos : 0 < a * R := by linarith
  have ha : a ≠ 0 := fun h ↦ by simp [h] at haR_pos
  have hden : R ^ 3 * (a * F) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hR.ne') (mul_ne_zero ha hF)
  rw [show ε * (3 / R ^ 3 * (-(jBV / (a * F)) * R ^ 2)) =
      -(3 * ε * jBV * R ^ 2) / (R ^ 3 * (a * F)) by ring,
    show -jBV / F = (-jBV) / F from rfl, div_eq_div_iff hden hF]
  linear_combination jBV * F * R ^ 2 * haR

/-- Leibniz differentiation under the spatial interval average: if $c$ and $\partial_t c$ are
jointly continuous on $[x_1, x_2] \times (t_1, t_2)$ ($x_1 < x_2$) and
$\partial_s c(x, s) = \partial_t c(x, s)$ thereon, then at every $t \in (t_1, t_2)$,
$\frac{d}{ds} \overline{c(\cdot, s)}\big|_{s=t} = \overline{\partial_t c(\cdot, t)}$. -/
theorem hasDerivAt_intervalAvg {c dt_c : ℝ → ℝ → ℝ} {x₁ x₂ t₁ t₂ t : ℝ}
    (hx : x₁ < x₂) (ht : t ∈ Set.Ioo t₁ t₂)
    (hc_cont : ContinuousOn (Function.uncurry c) (Set.Icc x₁ x₂ ×ˢ Set.Ioo t₁ t₂))
    (hdt_cont : ContinuousOn (Function.uncurry dt_c) (Set.Icc x₁ x₂ ×ˢ Set.Ioo t₁ t₂))
    (hc_deriv : ∀ x ∈ Set.Icc x₁ x₂, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (c x) (dt_c x s) s) :
    HasDerivAt (fun s ↦ intervalAvg (fun x ↦ c x s) x₁ x₂)
      (intervalAvg (fun x ↦ dt_c x t) x₁ x₂) t := by
  set a_t : ℝ := (t₁ + t) / 2
  set b_t : ℝ := (t + t₂) / 2
  have hat : a_t < t := by dsimp [a_t]; linarith [ht.1]
  have htb : t < b_t := by dsimp [b_t]; linarith [ht.2]
  have hsub_t : Set.Icc a_t b_t ⊆ Set.Ioo t₁ t₂ := fun s hs ↦
    ⟨by dsimp [a_t] at hs; linarith [ht.1, hs.1], by dsimp [b_t] at hs; linarith [ht.2, hs.2]⟩
  have hs_nhds : Set.Icc a_t b_t ∈ 𝓝 t := Icc_mem_nhds hat htb
  have hK_ne : (Set.Icc x₁ x₂ ×ˢ Set.Icc a_t b_t).Nonempty :=
    ⟨(x₁, t), left_mem_Icc.mpr hx.le, hat.le, htb.le⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    (hdt_cont.mono (prod_mono_right hsub_t)).abs
  let B : ℝ := |dt_c p₀.1 p₀.2|
  have hslice_c : ∀ {s}, s ∈ Set.Ioo t₁ t₂ → ContinuousOn (fun x ↦ c x s) (uIcc x₁ x₂) :=
    fun hs ↦ uIcc_of_le hx.le ▸ hc_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hmem ↦ ⟨hmem, hs⟩
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ c x s) (volume.restrict (Ι x₁ x₂)) :=
    Filter.mem_of_superset hs_nhds fun s hs ↦
      ((hslice_c (hsub_t hs)).aestronglyMeasurable measurableSet_uIcc).mono_measure
        (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  have hF'_meas : AEStronglyMeasurable (fun x ↦ dt_c x t) (volume.restrict (Ι x₁ x₂)) := by
    have hdt_t : ContinuousOn (fun x ↦ dt_c x t) (uIcc x₁ x₂) :=
      uIcc_of_le hx.le ▸ hdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hmem ↦ ⟨hmem, ht⟩
    exact (hdt_t.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι x₁ x₂ → ∀ s ∈ Set.Icc a_t b_t, ‖dt_c x s‖ ≤ B :=
    Filter.Eventually.of_forall fun x hx_oc s hs ↦ by
      rw [uIoc_of_le hx.le] at hx_oc
      have hle : |dt_c x s| ≤ B := hp₀ (a := (x, s)) ⟨Ioc_subset_Icc_self hx_oc, hs⟩
      rwa [Real.norm_eq_abs]
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι x₁ x₂ → ∀ s ∈ Set.Icc a_t b_t,
      HasDerivAt (fun r ↦ c x r) (dt_c x s) s :=
    Filter.Eventually.of_forall fun x hx_oc s hs ↦ by
      rw [uIoc_of_le hx.le] at hx_oc
      exact hc_deriv x (Ioc_subset_Icc_self hx_oc) s (hsub_t hs)
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas (hslice_c ht).intervalIntegrable hF'_meas h_bound intervalIntegrable_const h_diff).2
  simpa only [intervalAvg_def] using hint_deriv.const_mul (x₂ - x₁)⁻¹

/-- Macroscopic spatial averaging of solid-phase species conservation in an electrode $[x_1, x_2]$:
if $\varepsilon\,\partial_t c(x, t) = -j^{\mathrm{BV}}(x, t) / F$ on $[x_1, x_2]$, then the
spatial average $c_{\mathrm{avg}}(s) = \overline{c(\cdot, s)}$ satisfies
$\varepsilon\,c_{\mathrm{avg}}'(t) = -\overline{j^{\mathrm{BV}}(\cdot, t)} / F$. -/
theorem solid_spatial_avg_conservation {c dt_c jBV : ℝ → ℝ → ℝ} {cAvg : ℝ → ℝ}
    {x₁ x₂ t₁ t₂ t ε F : ℝ} (hx : x₁ < x₂) (ht : t ∈ Set.Ioo t₁ t₂)
    (hc_cont : ContinuousOn (Function.uncurry c) (Set.Icc x₁ x₂ ×ˢ Set.Ioo t₁ t₂))
    (hdt_cont : ContinuousOn (Function.uncurry dt_c) (Set.Icc x₁ x₂ ×ˢ Set.Ioo t₁ t₂))
    (hc_deriv : ∀ x ∈ Set.Icc x₁ x₂, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (c x) (dt_c x s) s)
    (hcAvg : ∀ s ∈ Set.Ioo t₁ t₂, cAvg s = intervalAvg (fun x ↦ c x s) x₁ x₂)
    (hpde : ∀ x ∈ Set.Icc x₁ x₂, ε * dt_c x t = -jBV x t / F) :
    ε * deriv cAvg t = -intervalAvg (fun x ↦ jBV x t) x₁ x₂ / F := by
  have hd : HasDerivAt cAvg (intervalAvg (fun x ↦ dt_c x t) x₁ x₂) t :=
    (hasDerivAt_intervalAvg hx ht hc_cont hdt_cont hc_deriv).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hcAvg)
  rw [hd.deriv, ← intervalAvg_smul, intervalAvg_congr hx.le hpde]
  simp only [intervalAvg_def, neg_div]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_div]; ring

/-- Subdomain spatial integral balance for electrolyte $\mathrm{Li}^+$ concentration in the
negative electrode $[x_{cn}, x_{en}]$ with zero-flux collector boundary condition
$\partial_x c_{en}(x_{cn}) = 0$. -/
theorem electrolyte_anode_balance {dt_c dx_c dxx_c jBV_n : ℝ → ℝ}
    {xCn xEn ε_n D_en tPlus F : ℝ} (hx : xCn < xEn)
    (hdx : ∀ x ∈ Set.Icc xCn xEn, HasDerivAt dx_c (dxx_c x) x)
    (hdxx_int : IntervalIntegrable dxx_c volume xCn xEn)
    (hj_int : IntervalIntegrable jBV_n volume xCn xEn)
    (hpde : ∀ x ∈ Set.Icc xCn xEn, ε_n * dt_c x = D_en * dxx_c x + (1 - tPlus) / F * jBV_n x)
    (hbc : dx_c xCn = 0) :
    (xEn - xCn) * ε_n * intervalAvg dt_c xCn xEn =
      D_en * dx_c xEn + (1 - tPlus) / F * ((xEn - xCn) * intervalAvg jBV_n xCn xEn) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hmem ↦ hdx x (by rwa [uIcc_of_le hx.le] at hmem)) hdxx_int
  rw [show (xEn - xCn) * ε_n * intervalAvg dt_c xCn xEn =
      (xEn - xCn) * intervalAvg (fun x ↦ ε_n * dt_c x) xCn xEn by rw [intervalAvg_smul]; ring,
    intervalAvg_congr hx.le hpde, mul_intervalAvg_eq_integral hx.ne,
    intervalIntegral.integral_add (hdxx_int.const_mul D_en) (hj_int.const_mul ((1 - tPlus) / F)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc, hbc, sub_zero,
    ← mul_intervalAvg_eq_integral hx.ne]

/-- Subdomain spatial integral balance for electrolyte $\mathrm{Li}^+$ concentration in the
positive electrode $[x_{ep}, x_{cp}]$ with zero-flux collector boundary condition
$\partial_x c_{ep}(x_{cp}) = 0$. -/
theorem electrolyte_cathode_balance {dt_c dx_c dxx_c jBV_p : ℝ → ℝ}
    {xEp xCp ε_p D_ep tPlus F : ℝ} (hx : xEp < xCp)
    (hdx : ∀ x ∈ Set.Icc xEp xCp, HasDerivAt dx_c (dxx_c x) x)
    (hdxx_int : IntervalIntegrable dxx_c volume xEp xCp)
    (hj_int : IntervalIntegrable jBV_p volume xEp xCp)
    (hpde : ∀ x ∈ Set.Icc xEp xCp, ε_p * dt_c x = D_ep * dxx_c x + (1 - tPlus) / F * jBV_p x)
    (hbc : dx_c xCp = 0) :
    (xCp - xEp) * ε_p * intervalAvg dt_c xEp xCp =
      -D_ep * dx_c xEp + (1 - tPlus) / F * ((xCp - xEp) * intervalAvg jBV_p xEp xCp) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hmem ↦ hdx x (by rwa [uIcc_of_le hx.le] at hmem)) hdxx_int
  rw [show (xCp - xEp) * ε_p * intervalAvg dt_c xEp xCp =
      (xCp - xEp) * intervalAvg (fun x ↦ ε_p * dt_c x) xEp xCp by rw [intervalAvg_smul]; ring,
    intervalAvg_congr hx.le hpde, mul_intervalAvg_eq_integral hx.ne,
    intervalIntegral.integral_add (hdxx_int.const_mul D_ep) (hj_int.const_mul ((1 - tPlus) / F)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc, hbc, zero_sub,
    mul_neg, neg_mul, ← mul_intervalAvg_eq_integral hx.ne]

/-- Subdomain spatial integral balance for electrolyte $\mathrm{Li}^+$ concentration in the
separator $[x_{en}, x_{ep}]$ (source-free diffusion). -/
theorem electrolyte_separator_balance {dt_c dx_c dxx_c : ℝ → ℝ}
    {xEn xEp ε_s D_es : ℝ} (hx : xEn < xEp)
    (hdx : ∀ x ∈ Set.Icc xEn xEp, HasDerivAt dx_c (dxx_c x) x)
    (hdxx_int : IntervalIntegrable dxx_c volume xEn xEp)
    (hpde : ∀ x ∈ Set.Icc xEn xEp, ε_s * dt_c x = D_es * dxx_c x) :
    (xEp - xEn) * ε_s * intervalAvg dt_c xEn xEp = D_es * dx_c xEp - D_es * dx_c xEn := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hmem ↦ hdx x (by rwa [uIcc_of_le hx.le] at hmem)) hdxx_int
  rw [show (xEp - xEn) * ε_s * intervalAvg dt_c xEn xEp =
      (xEp - xEn) * intervalAvg (fun x ↦ ε_s * dt_c x) xEn xEp by rw [intervalAvg_smul]; ring,
    intervalAvg_congr hx.le hpde, mul_intervalAvg_eq_integral hx.ne,
    intervalIntegral.integral_const_mul, hftc, mul_sub]

/-- Time-derivative evolution of the spatially averaged anode electrolyte concentration
$\overline{c}_{en}(t)$ on $[x_{cn}, x_{en}]$. -/
theorem electrolyte_anode_deriv_balance {c_en dt_c : ℝ → ℝ → ℝ} {dx_c dxx_c jBV_n : ℝ → ℝ}
    {xCn xEn t₁ t₂ t ε_n D_en tPlus F : ℝ} (hx : xCn < xEn) (ht : t ∈ Set.Ioo t₁ t₂)
    (hc_cont : ContinuousOn (Function.uncurry c_en) (Set.Icc xCn xEn ×ˢ Set.Ioo t₁ t₂))
    (hdt_cont : ContinuousOn (Function.uncurry dt_c) (Set.Icc xCn xEn ×ˢ Set.Ioo t₁ t₂))
    (hc_deriv : ∀ x ∈ Set.Icc xCn xEn, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (c_en x) (dt_c x s) s)
    (hdx : ∀ x ∈ Set.Icc xCn xEn, HasDerivAt dx_c (dxx_c x) x)
    (hdxx_int : IntervalIntegrable dxx_c volume xCn xEn)
    (hj_int : IntervalIntegrable jBV_n volume xCn xEn)
    (hpde : ∀ x ∈ Set.Icc xCn xEn, ε_n * dt_c x t = D_en * dxx_c x + (1 - tPlus) / F * jBV_n x)
    (hbc : dx_c xCn = 0) :
    (xEn - xCn) * ε_n * deriv (fun s ↦ intervalAvg (fun x ↦ c_en x s) xCn xEn) t =
      D_en * dx_c xEn + (1 - tPlus) / F * ((xEn - xCn) * intervalAvg jBV_n xCn xEn) := by
  rw [(hasDerivAt_intervalAvg hx ht hc_cont hdt_cont hc_deriv).deriv]
  exact electrolyte_anode_balance hx hdx hdxx_int hj_int hpde hbc

/-- Time-derivative evolution of the spatially averaged cathode electrolyte concentration
$\overline{c}_{ep}(t)$ on $[x_{ep}, x_{cp}]$. -/
theorem electrolyte_cathode_deriv_balance {c_ep dt_c : ℝ → ℝ → ℝ} {dx_c dxx_c jBV_p : ℝ → ℝ}
    {xEp xCp t₁ t₂ t ε_p D_ep tPlus F : ℝ} (hx : xEp < xCp) (ht : t ∈ Set.Ioo t₁ t₂)
    (hc_cont : ContinuousOn (Function.uncurry c_ep) (Set.Icc xEp xCp ×ˢ Set.Ioo t₁ t₂))
    (hdt_cont : ContinuousOn (Function.uncurry dt_c) (Set.Icc xEp xCp ×ˢ Set.Ioo t₁ t₂))
    (hc_deriv : ∀ x ∈ Set.Icc xEp xCp, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (c_ep x) (dt_c x s) s)
    (hdx : ∀ x ∈ Set.Icc xEp xCp, HasDerivAt dx_c (dxx_c x) x)
    (hdxx_int : IntervalIntegrable dxx_c volume xEp xCp)
    (hj_int : IntervalIntegrable jBV_p volume xEp xCp)
    (hpde : ∀ x ∈ Set.Icc xEp xCp, ε_p * dt_c x t = D_ep * dxx_c x + (1 - tPlus) / F * jBV_p x)
    (hbc : dx_c xCp = 0) :
    (xCp - xEp) * ε_p * deriv (fun s ↦ intervalAvg (fun x ↦ c_ep x s) xEp xCp) t =
      -D_ep * dx_c xEp + (1 - tPlus) / F * ((xCp - xEp) * intervalAvg jBV_p xEp xCp) := by
  rw [(hasDerivAt_intervalAvg hx ht hc_cont hdt_cont hc_deriv).deriv]
  exact electrolyte_cathode_balance hx hdx hdxx_int hj_int hpde hbc

/-- Time-derivative evolution of the spatially averaged separator electrolyte concentration
$\overline{c}_{es}(t)$ on $[x_{en}, x_{ep}]$. -/
theorem electrolyte_separator_deriv_balance {c_es dt_c : ℝ → ℝ → ℝ} {dx_c dxx_c : ℝ → ℝ}
    {xEn xEp t₁ t₂ t ε_s D_es : ℝ} (hx : xEn < xEp) (ht : t ∈ Set.Ioo t₁ t₂)
    (hc_cont : ContinuousOn (Function.uncurry c_es) (Set.Icc xEn xEp ×ˢ Set.Ioo t₁ t₂))
    (hdt_cont : ContinuousOn (Function.uncurry dt_c) (Set.Icc xEn xEp ×ˢ Set.Ioo t₁ t₂))
    (hc_deriv : ∀ x ∈ Set.Icc xEn xEp, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (c_es x) (dt_c x s) s)
    (hdx : ∀ x ∈ Set.Icc xEn xEp, HasDerivAt dx_c (dxx_c x) x)
    (hdxx_int : IntervalIntegrable dxx_c volume xEn xEp)
    (hpde : ∀ x ∈ Set.Icc xEn xEp, ε_s * dt_c x t = D_es * dxx_c x) :
    (xEp - xEn) * ε_s * deriv (fun s ↦ intervalAvg (fun x ↦ c_es x s) xEn xEp) t =
      D_es * dx_c xEp - D_es * dx_c xEn := by
  rw [(hasDerivAt_intervalAvg hx ht hc_cont hdt_cont hc_deriv).deriv]
  exact electrolyte_separator_balance hx hdx hdxx_int hpde

/-- Global electrolyte $\mathrm{Li}^+$ rate cancellation: under interface diffusive-flux continuity
at $x_{en}$ and $x_{ep}$ and global Butler–Volmer charge balance
$L_n \overline{j}^{\mathrm{BV}}_{en} + L_p \overline{j}^{\mathrm{BV}}_{ep} = 0$, the sum of the
three subdomain electrolyte mass rates vanishes. -/
theorem electrolyte_global_rate_eq_zero {Ln Ls Lp εn εs εp D_en D_es D_ep tPlus F : ℝ}
    {dcAvg_en dcAvg_es dcAvg_ep : ℝ} {dc_en dc_es dc_ep : ℝ → ℝ}
    {xEn xEp avg_jBV_n avg_jBV_p : ℝ}
    (hanode : Ln * εn * dcAvg_en = D_en * dc_en xEn + (1 - tPlus) / F * (Ln * avg_jBV_n))
    (hsep : Ls * εs * dcAvg_es = D_es * dc_es xEp - D_es * dc_es xEn)
    (hcathode : Lp * εp * dcAvg_ep = -D_ep * dc_ep xEp + (1 - tPlus) / F * (Lp * avg_jBV_p))
    (hflux_en : D_es * dc_es xEn = D_en * dc_en xEn)
    (hflux_ep : D_es * dc_es xEp = D_ep * dc_ep xEp)
    (hbv : Ln * avg_jBV_n + Lp * avg_jBV_p = 0) :
    Ln * εn * dcAvg_en + Ls * εs * dcAvg_es + Lp * εp * dcAvg_ep = 0 := by
  linear_combination hanode + hsep + hcathode - hflux_en + hflux_ep + ((1 - tPlus) / F) * hbv

/-- Global conservation of electrolyte $\mathrm{Li}^+$ mass across the cell over $[0, T]$: if the
subdomain averages satisfy their evolution equations together with interface diffusive-flux
continuity and global Butler–Volmer balance on $(0, T)$, then
$L_n \varepsilon_n \overline{c}_{en}(t) + L_s \varepsilon_s \overline{c}_{es}(t) +
L_p \varepsilon_p \overline{c}_{ep}(t)$ equals its initial value $M^0$ at $t = 0$ for every
$t \in [0, T]$. -/
theorem electrolyte_global_mass_conservation
    {Ln Ls Lp εn εs εp D_en D_es D_ep tPlus F xEn xEp T : ℝ}
    {cAvg_en cAvg_es cAvg_ep dcAvg_en dcAvg_es dcAvg_ep avg_jBV_n avg_jBV_p : ℝ → ℝ}
    {dc_en dc_es dc_ep : ℝ → ℝ → ℝ}
    (hcont_n : ContinuousOn cAvg_en (Set.Icc 0 T)) (hcont_s : ContinuousOn cAvg_es (Set.Icc 0 T))
    (hcont_p : ContinuousOn cAvg_ep (Set.Icc 0 T))
    (hderiv_n : ∀ s ∈ Set.Ioo 0 T, HasDerivAt cAvg_en (dcAvg_en s) s)
    (hderiv_s : ∀ s ∈ Set.Ioo 0 T, HasDerivAt cAvg_es (dcAvg_es s) s)
    (hderiv_p : ∀ s ∈ Set.Ioo 0 T, HasDerivAt cAvg_ep (dcAvg_ep s) s)
    (hanode : ∀ s ∈ Set.Ioo 0 T,
      Ln * εn * dcAvg_en s = D_en * dc_en xEn s + (1 - tPlus) / F * (Ln * avg_jBV_n s))
    (hsep : ∀ s ∈ Set.Ioo 0 T, Ls * εs * dcAvg_es s = D_es * dc_es xEp s - D_es * dc_es xEn s)
    (hcathode : ∀ s ∈ Set.Ioo 0 T,
      Lp * εp * dcAvg_ep s = -D_ep * dc_ep xEp s + (1 - tPlus) / F * (Lp * avg_jBV_p s))
    (hflux_en : ∀ s ∈ Set.Ioo 0 T, D_es * dc_es xEn s = D_en * dc_en xEn s)
    (hflux_ep : ∀ s ∈ Set.Ioo 0 T, D_es * dc_es xEp s = D_ep * dc_ep xEp s)
    (hbv : ∀ s ∈ Set.Ioo 0 T, Ln * avg_jBV_n s + Lp * avg_jBV_p s = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Ln * εn * cAvg_en t + Ls * εs * cAvg_es t + Lp * εp * cAvg_ep t =
      Ln * εn * cAvg_en 0 + Ls * εs * cAvg_es 0 + Lp * εp * cAvg_ep 0 := by
  let M : ℝ → ℝ := fun s ↦ Ln * εn * cAvg_en s + Ls * εs * cAvg_es s + Lp * εp * cAvg_ep s
  have hM_cont : ContinuousOn M (Set.Icc 0 T) :=
    ((hcont_n.const_mul (Ln * εn)).add (hcont_s.const_mul (Ls * εs))).add
      (hcont_p.const_mul (Lp * εp))
  have hM_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt M 0 s := fun s hs ↦ by
    have hd := (((hderiv_n s hs).const_mul (Ln * εn)).add
      ((hderiv_s s hs).const_mul (Ls * εs))).add ((hderiv_p s hs).const_mul (Lp * εp))
    have hzero := electrolyte_global_rate_eq_zero (dc_en := fun x ↦ dc_en x s)
      (dc_es := fun x ↦ dc_es x s) (dc_ep := fun x ↦ dc_ep x s)
      (hanode s hs) (hsep s hs) (hcathode s hs) (hflux_en s hs) (hflux_ep s hs) (hbv s hs)
    rwa [hzero] at hd
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ ↦ (0 : ℝ)) ht_pos
      (hM_cont.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦ hM_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩
    have h := div_eq_iff (sub_ne_zero.mpr ht_pos.ne') |>.mp hslope.symm
    exact sub_eq_zero.mp (by linarith)

/-- Specialization of global $\mathrm{Li}^+$ mass conservation to a `CellParams` cell starting from
uniform initial electrolyte concentration `P.initConcElec`: total electrolyte mass equals
`P.initialElectrolyteMass` ($M^0$) for all $t \in [0, T]$. -/
theorem CellParams.electrolyte_mass_eq_initialElectrolyteMass (P : CellParams) {T : ℝ}
    {cAvg_en cAvg_es cAvg_ep dcAvg_en dcAvg_es dcAvg_ep avg_jBV_n avg_jBV_p : ℝ → ℝ}
    {dc_en dc_es dc_ep : ℝ → ℝ → ℝ}
    (hcont_n : ContinuousOn cAvg_en (Set.Icc 0 T)) (hcont_s : ContinuousOn cAvg_es (Set.Icc 0 T))
    (hcont_p : ContinuousOn cAvg_ep (Set.Icc 0 T))
    (hderiv_n : ∀ s ∈ Set.Ioo 0 T, HasDerivAt cAvg_en (dcAvg_en s) s)
    (hderiv_s : ∀ s ∈ Set.Ioo 0 T, HasDerivAt cAvg_es (dcAvg_es s) s)
    (hderiv_p : ∀ s ∈ Set.Ioo 0 T, HasDerivAt cAvg_ep (dcAvg_ep s) s)
    (hanode : ∀ s ∈ Set.Ioo 0 T, P.lenNeg * P.porosityNeg * dcAvg_en s =
      P.diffElecNeg * dc_en P.xEn s +
        (1 - P.transference) / P.faraday * (P.lenNeg * avg_jBV_n s))
    (hsep : ∀ s ∈ Set.Ioo 0 T, P.lenSep * P.porositySep * dcAvg_es s =
      P.diffElecSep * dc_es P.xEp s - P.diffElecSep * dc_es P.xEn s)
    (hcathode : ∀ s ∈ Set.Ioo 0 T, P.lenPos * P.porosityPos * dcAvg_ep s =
      -P.diffElecPos * dc_ep P.xEp s +
        (1 - P.transference) / P.faraday * (P.lenPos * avg_jBV_p s))
    (hflux_en : ∀ s ∈ Set.Ioo 0 T, P.diffElecSep * dc_es P.xEn s = P.diffElecNeg * dc_en P.xEn s)
    (hflux_ep : ∀ s ∈ Set.Ioo 0 T, P.diffElecSep * dc_es P.xEp s = P.diffElecPos * dc_ep P.xEp s)
    (hbv : ∀ s ∈ Set.Ioo 0 T, P.lenNeg * avg_jBV_n s + P.lenPos * avg_jBV_p s = 0)
    (hinit_n : cAvg_en 0 = P.initConcElec) (hinit_s : cAvg_es 0 = P.initConcElec)
    (hinit_p : cAvg_ep 0 = P.initConcElec) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    P.lenNeg * P.porosityNeg * cAvg_en t + P.lenSep * P.porositySep * cAvg_es t +
        P.lenPos * P.porosityPos * cAvg_ep t = P.initialElectrolyteMass := by
  rw [electrolyte_global_mass_conservation hcont_n hcont_s hcont_p hderiv_n hderiv_s hderiv_p
    hanode hsep hcathode hflux_en hflux_ep hbv ht, hinit_n, hinit_s, hinit_p,
    initialElectrolyteMass_def, porosityVolume_def]; ring

/-! ### 4. Electronic Current, Step Kernels, and Collector Potentials -/

/-- Integral representation of the electronic current density in the negative electrode: for
$x \in [x_{cn}, x_{en}]$, if $i_n' = -j^{\mathrm{BV}}_{en}$ and $i_n(x_{en}) = 0$, then
$i_n(x) = \int_x^{x_{en}} j^{\mathrm{BV}}_{en}(s)\,ds$. -/
theorem electronic_current_neg_eq_integral {i_n jBV_n : ℝ → ℝ} {xCn xEn x : ℝ}
    (hx : x ∈ Set.Icc xCn xEn) (hi : ∀ s ∈ Set.Icc xCn xEn, HasDerivAt i_n (-jBV_n s) s)
    (hj : ContinuousOn jBV_n (Set.Icc xCn xEn)) (hi_en : i_n xEn = 0) :
    i_n x = ∫ s in x..xEn, jBV_n s := by
  have hsub : Set.Icc x xEn ⊆ Set.Icc xCn xEn := Icc_subset_Icc_left hx.1
  have hint : IntervalIntegrable (fun s ↦ -jBV_n s) volume x xEn :=
    (uIcc_of_le hx.2 ▸ (hj.mono hsub).neg).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hi s (hsub (by rwa [uIcc_of_le hx.2] at hs))) hint
  rw [intervalIntegral.integral_neg, hi_en, zero_sub] at hftc; linarith

/-- Collector electronic current density at $x_{cn}$ in the negative electrode:
$i_n(x_{cn}) = \int_{x_{cn}}^{x_{en}} j^{\mathrm{BV}}_{en}(s)\,ds$. -/
theorem electronic_current_neg_collector_eq_integral {i_n jBV_n : ℝ → ℝ} {xCn xEn : ℝ}
    (hx : xCn ≤ xEn) (hi : ∀ s ∈ Set.Icc xCn xEn, HasDerivAt i_n (-jBV_n s) s)
    (hj : ContinuousOn jBV_n (Set.Icc xCn xEn)) (hi_en : i_n xEn = 0) :
    i_n xCn = ∫ s in xCn..xEn, jBV_n s :=
  electronic_current_neg_eq_integral (left_mem_Icc.mpr hx) hi hj hi_en

/-- Integral representation of the electronic current density in the positive electrode: for
$x \in [x_{ep}, x_{cp}]$, if $i_p' = -j^{\mathrm{BV}}_{ep}$ and $i_p(x_{ep}) = 0$, then
$i_p(x) = -\int_{x_{ep}}^x j^{\mathrm{BV}}_{ep}(s)\,ds$. -/
theorem electronic_current_pos_eq_neg_integral {i_p jBV_p : ℝ → ℝ} {xEp xCp x : ℝ}
    (hx : x ∈ Set.Icc xEp xCp) (hi : ∀ s ∈ Set.Icc xEp xCp, HasDerivAt i_p (-jBV_p s) s)
    (hj : ContinuousOn jBV_p (Set.Icc xEp xCp)) (hi_ep : i_p xEp = 0) :
    i_p x = -∫ s in xEp..x, jBV_p s := by
  have hsub : Set.Icc xEp x ⊆ Set.Icc xEp xCp := Icc_subset_Icc_right hx.2
  have hint : IntervalIntegrable (fun s ↦ -jBV_p s) volume xEp x :=
    (uIcc_of_le hx.1 ▸ (hj.mono hsub).neg).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hi s (hsub (by rwa [uIcc_of_le hx.1] at hs))) hint
  rw [intervalIntegral.integral_neg, hi_ep, sub_zero] at hftc; exact hftc.symm

/-- Collector electronic current density at $x_{cp}$ in the positive electrode:
$i_p(x_{cp}) = -\int_{x_{ep}}^{x_{cp}} j^{\mathrm{BV}}_{ep}(s)\,ds$. -/
theorem electronic_current_pos_collector_eq_neg_integral {i_p jBV_p : ℝ → ℝ} {xEp xCp : ℝ}
    (hx : xEp ≤ xCp) (hi : ∀ s ∈ Set.Icc xEp xCp, HasDerivAt i_p (-jBV_p s) s)
    (hj : ContinuousOn jBV_p (Set.Icc xEp xCp)) (hi_ep : i_p xEp = 0) :
    i_p xCp = -∫ s in xEp..xCp, jBV_p s :=
  electronic_current_pos_eq_neg_integral (right_mem_Icc.mpr hx) hi hj hi_ep

/-- Total cell current expressed via the negative-electrode average Butler–Volmer source:
$I = A (x_{en} - x_{cn}) \overline{j}^{\mathrm{BV}}_{en}$. -/
theorem collector_current_eq_neg_avg {i_n jBV_n : ℝ → ℝ} {xCn xEn A I : ℝ} (hx : xCn < xEn)
    (hi : ∀ s ∈ Set.Icc xCn xEn, HasDerivAt i_n (-jBV_n s) s)
    (hj : ContinuousOn jBV_n (Set.Icc xCn xEn)) (hi_en : i_n xEn = 0) (hI : I = A * i_n xCn) :
    I = A * (xEn - xCn) * intervalAvg jBV_n xCn xEn := by
  rw [hI, electronic_current_neg_collector_eq_integral hx.le hi hj hi_en,
    ← mul_intervalAvg_eq_integral hx.ne, mul_assoc]

/-- Total cell current expressed via the positive-electrode average Butler–Volmer source:
$I = -A (x_{cp} - x_{ep}) \overline{j}^{\mathrm{BV}}_{ep}$. -/
theorem collector_current_eq_pos_avg {i_p jBV_p : ℝ → ℝ} {xEp xCp A I : ℝ} (hx : xEp < xCp)
    (hi : ∀ s ∈ Set.Icc xEp xCp, HasDerivAt i_p (-jBV_p s) s)
    (hj : ContinuousOn jBV_p (Set.Icc xEp xCp)) (hi_ep : i_p xEp = 0) (hI : I = A * i_p xCp) :
    I = -A * (xCp - xEp) * intervalAvg jBV_p xEp xCp := by
  rw [hI, electronic_current_pos_collector_eq_neg_integral hx.le hi hj hi_ep,
    ← mul_intervalAvg_eq_integral hx.ne]; ring

/-- Global Butler–Volmer charge-transfer balance across the two electrodes:
$(x_{en} - x_{cn}) \overline{j}^{\mathrm{BV}}_{en} +
(x_{cp} - x_{ep}) \overline{j}^{\mathrm{BV}}_{ep} = 0$. -/
theorem global_bv_charge_conservation {jBV_n jBV_p : ℝ → ℝ} {xCn xEn xEp xCp A I : ℝ}
    (hA : A ≠ 0) (hIn : I = A * (xEn - xCn) * intervalAvg jBV_n xCn xEn)
    (hIp : I = -A * (xCp - xEp) * intervalAvg jBV_p xEp xCp) :
    (xEn - xCn) * intervalAvg jBV_n xCn xEn + (xCp - xEp) * intervalAvg jBV_p xEp xCp = 0 := by
  have hmul : A * ((xEn - xCn) * intervalAvg jBV_n xCn xEn +
      (xCp - xEp) * intervalAvg jBV_p xEp xCp) = 0 := by linear_combination -hIn + hIp
  exact (mul_eq_zero.mp hmul).resolve_left hA

/-- Upper step kernel $\lambda^u(s, x) = 1$ if $s > x$ and $0$ otherwise. -/
noncomputable def upperStepKernel (s x : ℝ) : ℝ := if x < s then 1 else 0

/-- Lower step kernel $\lambda^\ell(s, x) = 1$ if $s < x$ and $0$ otherwise. -/
noncomputable def lowerStepKernel (s x : ℝ) : ℝ := if s < x then 1 else 0

theorem upperStepKernel_def (s x : ℝ) : upperStepKernel s x = if x < s then 1 else 0 := rfl
theorem lowerStepKernel_def (s x : ℝ) : lowerStepKernel s x = if s < x then 1 else 0 := rfl

@[simp] theorem upperStepKernel_of_lt {s x : ℝ} (h : x < s) : upperStepKernel s x = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
@[simp] theorem upperStepKernel_of_le {s x : ℝ} (h : s ≤ x) : upperStepKernel s x = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)
@[simp] theorem lowerStepKernel_of_lt {s x : ℝ} (h : s < x) : lowerStepKernel s x = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
@[simp] theorem lowerStepKernel_of_le {s x : ℝ} (h : x ≤ s) : lowerStepKernel s x = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

private lemma ae_ne_singleton (c : ℝ) : ∀ᵐ x ∂volume, x ≠ c :=
  show ({c}ᶜ : Set ℝ) ∈ ae volume from compl_mem_ae_iff.mpr (measure_singleton c)

/-- Exact spatial integral of the upper step kernel: for $s \in [x_{cn}, x_{en}]$,
$\int_{x_{cn}}^{x_{en}} \lambda^u(s, x)\,dx = s - x_{cn}$. -/
theorem integral_upperStepKernel {xCn xEn s : ℝ} (hs : s ∈ Set.Icc xCn xEn) :
    ∫ x in xCn..xEn, upperStepKernel s x = s - xCn := by
  have hae_left : ∀ᵐ x ∂volume, x ∈ Ι xCn s → upperStepKernel s x = 1 := by
    filter_upwards [ae_ne_singleton s] with x hx_ne hx_mem
    rw [uIoc_of_le hs.1] at hx_mem
    exact upperStepKernel_of_lt (lt_of_le_of_ne hx_mem.2 hx_ne)
  have hleft_int : IntervalIntegrable (upperStepKernel s) volume xCn s :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_left.mono fun _ h hx ↦ (h hx).symm))
  have hright_eq : ∀ x ∈ uIcc s xEn, upperStepKernel s x = 0 := fun x hx ↦
    upperStepKernel_of_le ((uIcc_of_le hs.2 ▸ hx).1)
  have hright_int : IntervalIntegrable (upperStepKernel s) volume s xEn :=
    (continuousOn_const.congr hright_eq).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int,
    intervalIntegral.integral_congr_ae hae_left, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, intervalIntegral.integral_congr hright_eq, intervalIntegral.integral_zero, add_zero]

/-- Exact spatial integral of the lower step kernel: for $s \in [x_{ep}, x_{cp}]$,
$\int_{x_{ep}}^{x_{cp}} \lambda^\ell(s, x)\,dx = x_{cp} - s$. -/
theorem integral_lowerStepKernel {xEp xCp s : ℝ} (hs : s ∈ Set.Icc xEp xCp) :
    ∫ x in xEp..xCp, lowerStepKernel s x = xCp - s := by
  have hleft_eq : ∀ x ∈ uIcc xEp s, lowerStepKernel s x = 0 := fun x hx ↦
    lowerStepKernel_of_le ((uIcc_of_le hs.1 ▸ hx).2)
  have hleft_int : IntervalIntegrable (lowerStepKernel s) volume xEp s :=
    (continuousOn_const.congr hleft_eq).intervalIntegrable
  have hae_right : ∀ᵐ x ∂volume, x ∈ Ι s xCp → lowerStepKernel s x = 1 :=
    Filter.Eventually.of_forall fun x hx_mem ↦ lowerStepKernel_of_lt ((uIoc_of_le hs.2 ▸ hx_mem).1)
  have hright_int : IntervalIntegrable (lowerStepKernel s) volume s xCp :=
    intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_right.mono fun _ h hx ↦ (h hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int,
    intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae hae_right, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]

/-- Step-kernel representation of the truncated negative-electrode integral: for
$x \in [x_{cn}, x_{en}]$,
$\int_x^{x_{en}} j^{\mathrm{BV}}_{en}(s)\,ds =
\int_{x_{cn}}^{x_{en}} \lambda^u(s, x)\,j^{\mathrm{BV}}_{en}(s)\,ds$. -/
theorem integral_upperStepKernel_mul_eq {jBV_n : ℝ → ℝ} {xCn xEn x : ℝ}
    (hx : x ∈ Set.Icc xCn xEn) (hj : ContinuousOn jBV_n (Set.Icc xCn xEn)) :
    ∫ s in x..xEn, jBV_n s = ∫ s in xCn..xEn, upperStepKernel s x * jBV_n s := by
  have hleft_zero : ∀ s ∈ uIcc xCn x, upperStepKernel s x * jBV_n s = 0 := fun s hs ↦ by
    rw [upperStepKernel_of_le ((uIcc_of_le hx.1 ▸ hs).2), zero_mul]
  have hleft_int : IntervalIntegrable (fun s ↦ upperStepKernel s x * jBV_n s) volume xCn x :=
    (continuousOn_const.congr hleft_zero).intervalIntegrable
  have hae_right : ∀ᵐ s ∂volume, s ∈ Ι x xEn → upperStepKernel s x * jBV_n s = jBV_n s :=
    Filter.Eventually.of_forall fun s hs ↦ by
      rw [upperStepKernel_of_lt ((uIoc_of_le hx.2 ▸ hs).1), one_mul]
  have hj_right_int : IntervalIntegrable jBV_n volume x xEn :=
    (uIcc_of_le hx.2 ▸ hj.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable
  have hright_int : IntervalIntegrable (fun s ↦ upperStepKernel s x * jBV_n s) volume x xEn :=
    hj_right_int.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_right.mono fun _ h hs ↦ (h hs).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int,
    intervalIntegral.integral_congr hleft_zero, intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae hae_right]

/-- Step-kernel representation of the truncated positive-electrode integral: for
$x \in [x_{ep}, x_{cp}]$,
$\int_{x_{ep}}^x j^{\mathrm{BV}}_{ep}(s)\,ds =
\int_{x_{ep}}^{x_{cp}} \lambda^\ell(s, x)\,j^{\mathrm{BV}}_{ep}(s)\,ds$. -/
theorem integral_lowerStepKernel_mul_eq {jBV_p : ℝ → ℝ} {xEp xCp x : ℝ}
    (hx : x ∈ Set.Icc xEp xCp) (hj : ContinuousOn jBV_p (Set.Icc xEp xCp)) :
    ∫ s in xEp..x, jBV_p s = ∫ s in xEp..xCp, lowerStepKernel s x * jBV_p s := by
  have hae_left : ∀ᵐ s ∂volume, s ∈ Ι xEp x → lowerStepKernel s x * jBV_p s = jBV_p s := by
    filter_upwards [ae_ne_singleton x] with s hs_ne hs_mem
    rw [lowerStepKernel_of_lt (lt_of_le_of_ne ((uIoc_of_le hx.1 ▸ hs_mem).2) hs_ne), one_mul]
  have hj_left_int : IntervalIntegrable jBV_p volume xEp x :=
    (uIcc_of_le hx.1 ▸ hj.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hleft_int : IntervalIntegrable (fun s ↦ lowerStepKernel s x * jBV_p s) volume xEp x :=
    hj_left_int.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_left.mono fun _ h hs ↦ (h hs).symm))
  have hright_zero : ∀ s ∈ uIcc x xCp, lowerStepKernel s x * jBV_p s = 0 := fun s hs ↦ by
    rw [lowerStepKernel_of_le ((uIcc_of_le hx.2 ▸ hs).1), zero_mul]
  have hright_int : IntervalIntegrable (fun s ↦ lowerStepKernel s x * jBV_p s) volume x xCp :=
    (continuousOn_const.congr hright_zero).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int,
    intervalIntegral.integral_congr hright_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_congr_ae hae_left]

/-- Exact collector electronic potential identity at the negative electrode $x_{cn}$:
$\phi_n(x_{cn}) = \phi_n(x_{en}) + \sigma_n^{-1} \int_{x_{cn}}^{x_{en}} (s - x_{cn})\,
j^{\mathrm{BV}}_{en}(s)\,ds$. -/
theorem collector_potential_neg_eq {φ_n dφ_n i_n jBV_n : ℝ → ℝ} {xCn xEn σ_n : ℝ}
    (hx : xCn ≤ xEn) (hσ : σ_n ≠ 0) (hφ : ∀ x ∈ Set.Icc xCn xEn, HasDerivAt φ_n (dφ_n x) x)
    (hohm : ∀ x ∈ Set.Icc xCn xEn, i_n x = -σ_n * dφ_n x)
    (hi : ∀ x ∈ Set.Icc xCn xEn, HasDerivAt i_n (-jBV_n x) x)
    (hj : ContinuousOn jBV_n (Set.Icc xCn xEn)) (hi_en : i_n xEn = 0) :
    φ_n xCn = φ_n xEn + σ_n⁻¹ * ∫ s in xCn..xEn, (s - xCn) * jBV_n s := by
  let F : ℝ → ℝ := fun s ↦ (s - xCn) * i_n s + σ_n * φ_n s
  have hF_deriv : ∀ s ∈ uIcc xCn xEn, HasDerivAt F (-((s - xCn) * jBV_n s)) s := fun s hs ↦ by
    rw [uIcc_of_le hx] at hs
    have hd1 : HasDerivAt (fun r ↦ (r - xCn) * i_n r) (1 * i_n s + (s - xCn) * (-jBV_n s)) s :=
      ((hasDerivAt_id' s).sub_const xCn).mul (hi s hs)
    have hd2 : HasDerivAt (fun r ↦ σ_n * φ_n r) (σ_n * dφ_n s) s := (hφ s hs).const_mul σ_n
    convert hd1.add hd2 using 1
    linarith [hohm s hs]
  have hint : IntervalIntegrable (fun s ↦ -((s - xCn) * jBV_n s)) volume xCn xEn :=
    (uIcc_of_le hx ▸ ((continuous_id.sub continuous_const).continuousOn.mul hj).neg
      ).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [F] at hftc
  rw [hi_en, sub_self, mul_zero, zero_mul, zero_add, zero_add] at hftc
  have hmul : σ_n * (φ_n xCn - (φ_n xEn + σ_n⁻¹ * ∫ s in xCn..xEn, (s - xCn) * jBV_n s)) = 0 := by
    rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hσ)

/-- Exact collector electronic potential identity at the positive electrode $x_{cp}$:
$\phi_p(x_{cp}) = \phi_p(x_{ep}) + \sigma_p^{-1} \int_{x_{ep}}^{x_{cp}} (x_{cp} - s)\,
j^{\mathrm{BV}}_{ep}(s)\,ds$. -/
theorem collector_potential_pos_eq {φ_p dφ_p i_p jBV_p : ℝ → ℝ} {xEp xCp σ_p : ℝ}
    (hx : xEp ≤ xCp) (hσ : σ_p ≠ 0) (hφ : ∀ x ∈ Set.Icc xEp xCp, HasDerivAt φ_p (dφ_p x) x)
    (hohm : ∀ x ∈ Set.Icc xEp xCp, i_p x = -σ_p * dφ_p x)
    (hi : ∀ x ∈ Set.Icc xEp xCp, HasDerivAt i_p (-jBV_p x) x)
    (hj : ContinuousOn jBV_p (Set.Icc xEp xCp)) (hi_ep : i_p xEp = 0) :
    φ_p xCp = φ_p xEp + σ_p⁻¹ * ∫ s in xEp..xCp, (xCp - s) * jBV_p s := by
  let G : ℝ → ℝ := fun s ↦ (xCp - s) * i_p s - σ_p * φ_p s
  have hG_deriv : ∀ s ∈ uIcc xEp xCp, HasDerivAt G (-((xCp - s) * jBV_p s)) s := fun s hs ↦ by
    rw [uIcc_of_le hx] at hs
    have hd1 : HasDerivAt (fun r ↦ (xCp - r) * i_p r) ((-1) * i_p s + (xCp - s) * (-jBV_p s)) s :=
      ((hasDerivAt_id' s).const_sub xCp).mul (hi s hs)
    have hd2 : HasDerivAt (fun r ↦ σ_p * φ_p r) (σ_p * dφ_p s) s := (hφ s hs).const_mul σ_p
    convert hd1.sub hd2 using 1
    linarith [hohm s hs]
  have hint : IntervalIntegrable (fun s ↦ -((xCp - s) * jBV_p s)) volume xEp xCp :=
    (uIcc_of_le hx ▸ ((continuous_const.sub continuous_id).continuousOn.mul hj).neg
      ).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [G] at hftc
  rw [sub_self, zero_mul, hi_ep, mul_zero, zero_sub, zero_sub] at hftc
  have hmul : σ_p * (φ_p xCp - (φ_p xEp + σ_p⁻¹ * ∫ s in xEp..xCp, (xCp - s) * jBV_p s)) = 0 := by
    rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hσ)

/-! ### 5. Ionic Current/Potential Boundary Identities and Butler–Volmer Exchange Law -/

/-- Cationic surface current density in an electrolyte subdomain:
$i_e = -\sigma_e \bigl(\partial_x \phi_e + \frac{2 t^+ - 1}{f} \frac{\partial_x c_e}{c_e}\bigr)$. -/
noncomputable def ionicCurrentDensity (σ_e tPlus f dφ c dc : ℝ) : ℝ :=
  -σ_e * (dφ + (2 * tPlus - 1) / f * (dc / c))

theorem ionicCurrentDensity_def (σ_e tPlus f dφ c dc : ℝ) :
    ionicCurrentDensity σ_e tPlus f dφ c dc =
      -σ_e * (dφ + (2 * tPlus - 1) / f * (dc / c)) := rfl

@[simp] theorem ionicCurrentDensity_zero_conc_grad (σ_e tPlus f dφ c : ℝ) :
    ionicCurrentDensity σ_e tPlus f dφ c 0 = -σ_e * dφ := by
  simp [ionicCurrentDensity_def]

/-- Equivalence between the logarithmic-gradient form
$-\sigma_e (\partial_x \phi_e + \frac{2 t^+ - 1}{f} \partial_x [\ln c_e])$ and
`ionicCurrentDensity` whenever $c(x) > 0$. -/
theorem ionicCurrentDensity_eq_log_deriv {c : ℝ → ℝ} {x dc : ℝ} (hc_pos : 0 < c x)
    (hc_deriv : HasDerivAt c dc x) (σ_e tPlus f dφ : ℝ) :
    -σ_e * (dφ + (2 * tPlus - 1) / f * deriv (fun s ↦ Real.log (c s)) x) =
      ionicCurrentDensity σ_e tPlus f dφ (c x) dc := by
  rw [(hc_deriv.log hc_pos.ne').deriv, ionicCurrentDensity_def]

/-- Collector homogeneous Neumann potential boundary identity: when ionic conductivity is nonzero
($\sigma_e \ne 0$) and both the ionic current density and concentration gradient vanish at a
collector interface, the electrolyte potential gradient $\partial_x \phi_e$ also vanishes. -/
theorem ionic_potential_grad_eq_zero {σ_e tPlus f dφ c dc : ℝ}
    (hσ : σ_e ≠ 0) (hi : ionicCurrentDensity σ_e tPlus f dφ c dc = 0) (hdc : dc = 0) : dφ = 0 := by
  rw [hdc, ionicCurrentDensity_zero_conc_grad, neg_mul, neg_eq_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left hσ

/-- Anode-separator interface ionic current identity: if $\partial_x i_{en} = j^{\mathrm{BV}}_{en}$
on $[x_{cn}, x_{en}]$ with $i_{en}(x_{cn}) = 0$ and
$I = A (x_{en} - x_{cn}) \overline{j}^{\mathrm{BV}}_{en}$, then $A\,i_{en}(x_{en}) = I$. -/
theorem area_mul_ionic_current_neg_interface_eq {i_en jBV_n : ℝ → ℝ} {xCn xEn A I : ℝ}
    (hx : xCn < xEn) (hi_en : ∀ x ∈ Set.Icc xCn xEn, HasDerivAt i_en (jBV_n x) x)
    (hj : ContinuousOn jBV_n (Set.Icc xCn xEn)) (hi_cn : i_en xCn = 0)
    (hI : I = A * (xEn - xCn) * intervalAvg jBV_n xCn xEn) : A * i_en xEn = I := by
  have hint : IntervalIntegrable jBV_n volume xCn xEn := (uIcc_of_le hx.le ▸ hj).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hmem ↦ hi_en x (by rwa [uIcc_of_le hx.le] at hmem)) hint
  rw [hi_cn, sub_zero] at hftc
  rw [hI, mul_assoc, mul_intervalAvg_eq_integral hx.ne, hftc]

/-- Cathode-separator interface ionic current identity: if
$\partial_x i_{ep} = j^{\mathrm{BV}}_{ep}$ on $[x_{ep}, x_{cp}]$ with $i_{ep}(x_{cp}) = 0$ and
$I = -A (x_{cp} - x_{ep}) \overline{j}^{\mathrm{BV}}_{ep}$, then $A\,i_{ep}(x_{ep}) = I$. -/
theorem area_mul_ionic_current_pos_interface_eq {i_ep jBV_p : ℝ → ℝ} {xEp xCp A I : ℝ}
    (hx : xEp < xCp) (hi_ep : ∀ x ∈ Set.Icc xEp xCp, HasDerivAt i_ep (jBV_p x) x)
    (hj : ContinuousOn jBV_p (Set.Icc xEp xCp)) (hi_cp : i_ep xCp = 0)
    (hI : I = -A * (xCp - xEp) * intervalAvg jBV_p xEp xCp) : A * i_ep xEp = I := by
  have hint : IntervalIntegrable jBV_p volume xEp xCp := (uIcc_of_le hx.le ▸ hj).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hmem ↦ hi_ep x (by rwa [uIcc_of_le hx.le] at hmem)) hint
  rw [hi_cp, zero_sub] at hftc
  rw [hI, show -A * (xCp - xEp) * intervalAvg jBV_p xEp xCp =
      -(A * ((xCp - xEp) * intervalAvg jBV_p xEp xCp)) by ring,
    mul_intervalAvg_eq_integral hx.ne, hftc, mul_neg, neg_neg]

/-- Separator ionic flux conservation: if $\partial_x i_{es} = 0$ across $[x_{en}, x_{ep}]$, then
$i_{es}(x_{en}) = i_{es}(x_{ep})$. -/
theorem ionic_current_sep_interface_eq {i_es : ℝ → ℝ} {xEn xEp : ℝ}
    (hx : xEn ≤ xEp) (hi_es : ∀ x ∈ Set.Icc xEn xEp, HasDerivAt i_es 0 x) :
    i_es xEn = i_es xEp := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hmem ↦ hi_es x (by rwa [uIcc_of_le hx] at hmem)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc; linarith

/-- Electrode-electrolyte overpotential $\eta_{ek} = \phi_k - \phi_{ek} - U_{ek}$. -/
def overpotential (φ φ_e U : ℝ) : ℝ := φ - φ_e - U

theorem overpotential_def (φ φ_e U : ℝ) : overpotential φ φ_e U = φ - φ_e - U := rfl

@[simp] theorem overpotential_zero_ocp (φ φ_e : ℝ) : overpotential φ φ_e 0 = φ - φ_e := by
  simp [overpotential_def]

/-- Exact commutation of `overpotential` with `intervalAvg` for constant open-circuit potential
$U$ on a nondegenerate interval $[x_1, x_2]$ ($x_1 < x_2$). -/
theorem intervalAvg_overpotential {φ φ_e : ℝ → ℝ} {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hφ : IntervalIntegrable φ volume x₁ x₂) (hφ_e : IntervalIntegrable φ_e volume x₁ x₂)
    (U : ℝ) :
    intervalAvg (fun x ↦ overpotential (φ x) (φ_e x) U) x₁ x₂ =
      overpotential (intervalAvg φ x₁ x₂) (intervalAvg φ_e x₁ x₂) U := by
  simp only [overpotential_def]
  rw [intervalAvg_sub (hφ.sub hφ_e) intervalIntegrable_const, intervalAvg_sub hφ hφ_e,
    intervalAvg_const hx.ne]

/-- Exact commutation of `overpotential` with `trapezoidalAvg`. -/
@[simp] theorem trapezoidalAvg_overpotential (φ φ_e : ℝ → ℝ) (U a b : ℝ) :
    trapezoidalAvg (fun x ↦ overpotential (φ x) (φ_e x) U) a b =
      overpotential (trapezoidalAvg φ a b) (trapezoidalAvg φ_e a b) U := by
  simp only [trapezoidalAvg_def, overpotential_def]; ring

/-- Volumetric Butler–Volmer exchange current density
$j^0_{ek} = a_k F r_k c_k^{\alpha_k} c_{ek}^{1 - \alpha_k} (c_k^{\max} - c_k)^{1 - \alpha_k}$. -/
noncomputable def exchangeCurrentVol (a F r α cMax c c_e : ℝ) : ℝ :=
  a * F * r * c ^ α * c_e ^ (1 - α) * (cMax - c) ^ (1 - α)

theorem exchangeCurrentVol_def (a F r α cMax c c_e : ℝ) :
    exchangeCurrentVol a F r α cMax c c_e =
      a * F * r * c ^ α * c_e ^ (1 - α) * (cMax - c) ^ (1 - α) := rfl

/-- Strict positivity of `exchangeCurrentVol` at strictly interior concentrations
$0 < c < c^{\max}$ and $c_e > 0$. -/
theorem exchangeCurrentVol_pos {a F r α cMax c c_e : ℝ}
    (ha : 0 < a) (hF : 0 < F) (hr : 0 < r)
    (hc : 0 < c) (hcMax : c < cMax) (hc_e : 0 < c_e) :
    0 < exchangeCurrentVol a F r α cMax c c_e := by
  rw [exchangeCurrentVol_def]
  have h1 : 0 < c ^ α := Real.rpow_pos_of_pos hc α
  have h2 : 0 < c_e ^ (1 - α) := Real.rpow_pos_of_pos hc_e (1 - α)
  have h3 : 0 < (cMax - c) ^ (1 - α) := Real.rpow_pos_of_pos (sub_pos.mpr hcMax) (1 - α)
  positivity

/-- Exact reference-state representation of the volumetric Butler–Volmer exchange current density:
for $0 \le c \le c^{\max}$, $0 \le c_e$, and strictly interior reference concentrations
$0 < c^\star < c^{\max}$, $0 < c_e^\star$,
$$j^0_{ek} = j^{0\star}_{ek} \left(\frac{c}{c^\star}\right)^\alpha
\left(\frac{c^{\max} - c}{c^{\max} - c^\star}\right)^{1 - \alpha}
\left(\frac{c_e}{c_e^\star}\right)^{1 - \alpha}.$$ -/
theorem exchangeCurrentVol_eq_ref_mul (a F r α : ℝ) {cMax c c_e cRef c_eRef : ℝ}
    (hc : 0 ≤ c) (hcMax : c ≤ cMax) (hc_e : 0 ≤ c_e)
    (hcRef : 0 < cRef) (hcRefMax : cRef < cMax) (hc_eRef : 0 < c_eRef) :
    exchangeCurrentVol a F r α cMax c c_e =
      exchangeCurrentVol a F r α cMax cRef c_eRef * (c / cRef) ^ α *
        ((cMax - c) / (cMax - cRef)) ^ (1 - α) * (c_e / c_eRef) ^ (1 - α) := by
  have h1 : cRef ^ α ≠ 0 := (Real.rpow_pos_of_pos hcRef α).ne'
  have h2 : (cMax - cRef) ^ (1 - α) ≠ 0 :=
    (Real.rpow_pos_of_pos (sub_pos.mpr hcRefMax) (1 - α)).ne'
  have h3 : c_eRef ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hc_eRef (1 - α)).ne'
  rw [exchangeCurrentVol_def, exchangeCurrentVol_def, Real.div_rpow hc hcRef.le α,
    Real.div_rpow (sub_nonneg.mpr hcMax) (sub_pos.mpr hcRefMax).le (1 - α),
    Real.div_rpow hc_e hc_eRef.le (1 - α)]
  field_simp [h1, h2, h3]

/-- Reference-state exchange current identity for the negative electrode of a physical cell. -/
theorem CellParams.exchangeCurrentVolNeg_eq_ref_mul (P : CellParams) [P.IsPhysical]
    {c c_e : ℝ} (hc : 0 ≤ c) (hcMax : c ≤ P.maxConcNeg) (hc_e : 0 ≤ c_e) :
    exchangeCurrentVol P.activeAreaNeg P.faraday P.rateNeg P.alphaNeg P.maxConcNeg c c_e =
      exchangeCurrentVol P.activeAreaNeg P.faraday P.rateNeg P.alphaNeg P.maxConcNeg
          P.refConcNeg P.refConcElecNeg *
        (c / P.refConcNeg) ^ P.alphaNeg *
        ((P.maxConcNeg - c) / (P.maxConcNeg - P.refConcNeg)) ^ (1 - P.alphaNeg) *
        (c_e / P.refConcElecNeg) ^ (1 - P.alphaNeg) :=
  exchangeCurrentVol_eq_ref_mul _ _ _ _ hc hcMax hc_e
    IsPhysical.refConcNeg_pos IsPhysical.refConcNeg_lt_maxConcNeg IsPhysical.refConcElecNeg_pos

/-- Reference-state exchange current identity for the positive electrode of a physical cell. -/
theorem CellParams.exchangeCurrentVolPos_eq_ref_mul (P : CellParams) [P.IsPhysical]
    {c c_e : ℝ} (hc : 0 ≤ c) (hcMax : c ≤ P.maxConcPos) (hc_e : 0 ≤ c_e) :
    exchangeCurrentVol P.activeAreaPos P.faraday P.ratePos P.alphaPos P.maxConcPos c c_e =
      exchangeCurrentVol P.activeAreaPos P.faraday P.ratePos P.alphaPos P.maxConcPos
          P.refConcPos P.refConcElecPos *
        (c / P.refConcPos) ^ P.alphaPos *
        ((P.maxConcPos - c) / (P.maxConcPos - P.refConcPos)) ^ (1 - P.alphaPos) *
        (c_e / P.refConcElecPos) ^ (1 - P.alphaPos) :=
  exchangeCurrentVol_eq_ref_mul _ _ _ _ hc hcMax hc_e
    IsPhysical.refConcPos_pos IsPhysical.refConcPos_lt_maxConcPos IsPhysical.refConcElecPos_pos

end DoyleFullerNewman
