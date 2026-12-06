module

/- Source paper attribution (adapted work):
   Adapted from S. Clain et al. (https://arxiv.org/abs/2609.28121); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2609_28121.PolynomialReduction
public import Papers.arxiv_2609_28121.PotentialEquilibrium

/-!
# Benchmark Cell Parameters, Diffusivity Scaling Regimes, and Intended-Domain Verification

Quantitative verification of the lithium-ion benchmark cell, uniform electrolyte-diffusivity
scaling across the high-, reference-, and low-diffusion regimes, C-rate positivity eligibility,
steady-state discharge/charge short-circuit equilibria, non-constant smooth P2D field witnesses,
and genuine-carrier demonstrations of statement discrepancies for S. Clain, M. C. Lucas,
M. T. Malheiro, and C. M. Costa, *An efficient 0D-space conservative and positivity preserving
battery model* (`arXiv:2609.28121`).

## Main declarations

- **Electrolyte diffusivity scaling and benchmark scenarios**:
  `DoyleFullerNewman.CellParams.scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.scaleDiffusivity_def`,
  `DoyleFullerNewman.CellParams.isPhysical_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.transportResNeg_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.transportResPos_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.collectorElecNeg_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.collectorElecPos_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.elecConcProfile_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.diffusionLimitNeg_scaleDiffusivity`,
  `DoyleFullerNewman.CellParams.diffusionLimitPos_scaleDiffusivity`,
  `DoyleFullerNewman.table2Params`, `DoyleFullerNewman.table2Params_def`,
  `DoyleFullerNewman.table2Params_eq_sampleCellParams`,
  `DoyleFullerNewman.instIsPhysicalTable2Params`, `DoyleFullerNewman.scenarioOneParams`,
  `DoyleFullerNewman.instIsPhysicalScenarioOneParams`, `DoyleFullerNewman.scenarioHalfParams`,
  `DoyleFullerNewman.instIsPhysicalScenarioHalfParams`, `DoyleFullerNewman.scenarioThreeParams`,
  `DoyleFullerNewman.instIsPhysicalScenarioThreeParams`.
- **Quantitative benchmark properties and C-rate eligibility**:
  `DoyleFullerNewman.table2Params_active_surface_relation`,
  `DoyleFullerNewman.table2Params_internalResistance`,
  `DoyleFullerNewman.table2Params_transference_lt_half`,
  `DoyleFullerNewman.table2Params_diffusionLimitNeg_eq`,
  `DoyleFullerNewman.table2Params_diffusionLimitPos_eq`,
  `DoyleFullerNewman.table2Params_diffusionLimitNeg_bounds`,
  `DoyleFullerNewman.table2Params_diffusionLimitPos_bounds`, `DoyleFullerNewman.rate5C`,
  `DoyleFullerNewman.rate15C`, `DoyleFullerNewman.scenarioThreeParams_rate5C_mem_Ioo`,
  `DoyleFullerNewman.scenarioThreeParams_neg_rate5C_mem_Ioo`,
  `DoyleFullerNewman.scenarioThreeParams_rate15C_mem_Ioo`,
  `DoyleFullerNewman.scenarioThreeParams_neg_rate15C_mem_Ioo`,
  `DoyleFullerNewman.scenarioThreeParams_elecConcProfile_rate15C_pos`,
  `DoyleFullerNewman.scenarioThreeParams_elecConcProfile_neg_rate15C_pos`,
  `DoyleFullerNewman.scenarioOneParams_rate5C_mem_Ioo`,
  `DoyleFullerNewman.scenarioOneParams_neg_rate5C_mem_Ioo`,
  `DoyleFullerNewman.scenarioOneParams_elecConcProfile_rate5C_pos`,
  `DoyleFullerNewman.scenarioOneParams_elecConcProfile_neg_rate5C_pos`,
  `DoyleFullerNewman.scenarioOneParams_diffusionLimitPos_lt_rate15C`,
  `DoyleFullerNewman.scenarioOneParams_collectorElecPos_rate15C_neg`,
  `DoyleFullerNewman.scenarioOneParams_neg_rate15C_lt_diffusionLimitNeg`,
  `DoyleFullerNewman.scenarioOneParams_collectorElecNeg_neg_rate15C_neg`,
  `DoyleFullerNewman.scenarioHalfParams_diffusionLimitPos_bounds`,
  `DoyleFullerNewman.scenarioHalfParams_diffusionLimitNeg_bounds`,
  `DoyleFullerNewman.scenarioHalfParams_diffusionLimitPos_lt_rate5C`,
  `DoyleFullerNewman.scenarioHalfParams_collectorElecPos_rate5C_neg`,
  `DoyleFullerNewman.scenarioHalfParams_neg_rate5C_lt_diffusionLimitNeg`,
  `DoyleFullerNewman.scenarioHalfParams_collectorElecNeg_neg_rate5C_neg`.
- **Steady-state equilibria, smooth P2D non-vacuity, and consolidated errata witnesses**:
  `DoyleFullerNewman.table2Params_iotaNeg_ref_pos`,
  `DoyleFullerNewman.table2Params_iotaPos_ref_pos`, `DoyleFullerNewman.table2MaxDischargeIntensity`,
  `DoyleFullerNewman.table2MaxDischargeIntensity_spec`,
  `DoyleFullerNewman.table2Params_existsUnique_steady_discharge`,
  `DoyleFullerNewman.table2MaxChargeIntensity`, `DoyleFullerNewman.table2MaxChargeIntensity_spec`,
  `DoyleFullerNewman.table2Params_existsUnique_steady_charge`,
  `DoyleFullerNewman.benchmarkReactionVolNeg`, `DoyleFullerNewman.benchmarkReactionVolPos`,
  `DoyleFullerNewman.benchmarkSolidCurrentNeg`, `DoyleFullerNewman.benchmarkSolidCurrentPos`,
  `DoyleFullerNewman.benchmarkSolidPotentialNeg`, `DoyleFullerNewman.benchmarkSolidPotentialPos`,
  `DoyleFullerNewman.benchmarkIonicCurrentNeg`, `DoyleFullerNewman.benchmarkIonicCurrentSep`,
  `DoyleFullerNewman.benchmarkIonicCurrentPos`, `DoyleFullerNewman.benchmarkElecPotentialNeg`,
  `DoyleFullerNewman.benchmarkElecPotentialSep`, `DoyleFullerNewman.benchmarkElecPotentialPos`,
  `DoyleFullerNewman.benchmarkElecConcGradNeg`, `DoyleFullerNewman.benchmarkElecConcGradSep`,
  `DoyleFullerNewman.benchmarkElecConcGradPos`,
  `DoyleFullerNewman.table2Params_smooth_p2d_nonvacuity`,
  `DoyleFullerNewman.erratum1_bsinh_endpoint_nonbijective`,
  `DoyleFullerNewman.table2AsymmetricParams`,
  `DoyleFullerNewman.instIsPhysicalTable2AsymmetricParams`,
  `DoyleFullerNewman.erratum2_table2Asymmetric_overpotential_and_iota_discrepancy`,
  `DoyleFullerNewman.erratum3_table2_collector_monotonicity_and_roots`.

## Source correspondence

- `sec7_simulations.tex`:
  - Table 2 (`\label{table::parameters}`, lines 3–33): `table2Params`.
  - Diffusivity scaling experiments ONE ($\kappa = 1$), HALF ($\kappa = 1/2$), and THREE
    ($\kappa = 3$) (lines 35–41): `CellParams.scaleDiffusivity`, `scenarioOneParams`,
    `scenarioHalfParams`, `scenarioThreeParams`, and homogeneity laws for transport resistances,
    collector concentrations, and diffusion-limited currents.
  - Benchmark $5\mathrm{C}$ ($6\,\mathrm{mA}$) and $15\mathrm{C}$ ($18\,\mathrm{mA}$) cycling
    protocol and concentration positivity constraints across scenarios THREE, ONE, and HALF
    (lines 43–101, Figures 1–5): `rate5C`, `rate15C`, and scenario eligibility/violation theorems.
- `sec6_numerical.tex` (§6.2, lines 87–99): short-circuit discharge
  ($U_{\mathrm{ext}} = 0\,\mathrm{V}$) and charge ($U_{\mathrm{ext}} = 4.3\,\mathrm{V}$)
  steady-state equilibrium roots on `table2Params`.

## Formalization Notes

- **Appendix A endpoint surjectivity** (`secA_annexes.tex`, Theorem A.2, lines 27–37): global
  bijectivity of $x \mapsto \mathrm{bsinh}(x, \beta)$ onto $\mathbb{R}$ fails at both endpoints
  $\beta = 0$ and $\beta = 1$ of $[0, 1]$ (`erratum1_bsinh_endpoint_nonbijective`), holding if and
  only if $\beta \in (0, 1)$ (`Real.bijective_bsinh_iff`).
- **Asymmetric cathode Butler–Volmer inversion and exchange-amplitude exponents**
  (`sec5_steady-state.tex` §5.2, lines 105–111 and 123; `sec6_numerical.tex`, lines 125–126): on the
  physically admissible cell `table2AsymmetricParams` with $(\alpha_n, \alpha_p) = (2/5, 3/5)$,
  both the exact overpotential difference with cathode parameter $1 - \alpha_p$ vs. $\alpha_p$ and
  the exchange amplitude $\iota_n$ vs. $2 A L_n j^0_{en}$ differ strictly at interior reference
  concentrations and $I = 6\,\mathrm{mA}$
  (`erratum2_table2Asymmetric_overpotential_and_iota_discrepancy`).
- **Collector concentration monotonicity and root signs** (`sec6_numerical.tex` §6.1.2, lines
  43–44): on `table2Params`, $\hat{c}_{en,c}(I)$ is strictly increasing (hence never zero on
  $[0, +\infty)$ and vanishing at $I_e^- < 0$), whereas $\hat{c}_{ep,c}(I)$ is strictly decreasing
  and vanishes at $I_e^+ > 0$ (`erratum3_table2_collector_monotonicity_and_roots`). For exact
  Table 2 parameters, $I_e^- = -21230324071 / 3147446737500 \approx -6.745\,\mathrm{mA}$ and
  $I_e^+ = 21230324071 / 2106024297500 \approx 10.081\,\mathrm{mA}$, matching Figures 2 and 5 and
  line 72 of `sec7_simulations.tex` (where half diffusivity gives $I_e^+ \approx 5.04\,\mathrm{mA}$,
  just above $4\mathrm{C} = 4.8\,\mathrm{mA}$).
-/

@[expose] public section

namespace DoyleFullerNewman

open MeasureTheory Set
open scoped Topology Interval ContDiff

/-! ### 1. Electrolyte Diffusivity Scaling and Scenarios ONE, HALF, THREE -/

namespace CellParams

/-- Rescales the three electrolyte cation diffusivities $(D_{en}, D_{es}, D_{ep})$ of a cell
parameter tuple by a uniform factor $\kappa$, preserving all geometric, thermodynamic, conductivity,
and kinetic parameters. -/
def scaleDiffusivity (P : CellParams) (κ : ℝ) : CellParams :=
  { P with
    diffElecNeg := κ * P.diffElecNeg
    diffElecSep := κ * P.diffElecSep
    diffElecPos := κ * P.diffElecPos }

/-- Explicit record formula for `CellParams.scaleDiffusivity`. -/
theorem scaleDiffusivity_def (P : CellParams) (κ : ℝ) :
    P.scaleDiffusivity κ =
      { P with
        diffElecNeg := κ * P.diffElecNeg
        diffElecSep := κ * P.diffElecSep
        diffElecPos := κ * P.diffElecPos } :=
  rfl

section
variable (P : CellParams) (κ : ℝ)

@[simp, grind =] theorem scaleDiffusivity_xCn : (P.scaleDiffusivity κ).xCn = P.xCn := rfl
@[simp, grind =] theorem scaleDiffusivity_lenNeg : (P.scaleDiffusivity κ).lenNeg = P.lenNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_lenSep : (P.scaleDiffusivity κ).lenSep = P.lenSep := rfl
@[simp, grind =] theorem scaleDiffusivity_lenPos : (P.scaleDiffusivity κ).lenPos = P.lenPos := rfl
@[simp, grind =] theorem scaleDiffusivity_radiusNeg :
    (P.scaleDiffusivity κ).radiusNeg = P.radiusNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_radiusPos :
    (P.scaleDiffusivity κ).radiusPos = P.radiusPos := rfl
@[simp, grind =] theorem scaleDiffusivity_area : (P.scaleDiffusivity κ).area = P.area := rfl
@[simp, grind =] theorem scaleDiffusivity_porosityNeg :
    (P.scaleDiffusivity κ).porosityNeg = P.porosityNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_porositySep :
    (P.scaleDiffusivity κ).porositySep = P.porositySep := rfl
@[simp, grind =] theorem scaleDiffusivity_porosityPos :
    (P.scaleDiffusivity κ).porosityPos = P.porosityPos := rfl
@[simp, grind =] theorem scaleDiffusivity_faraday :
    (P.scaleDiffusivity κ).faraday = P.faraday := rfl
@[simp, grind =] theorem scaleDiffusivity_invThermalPotential :
    (P.scaleDiffusivity κ).invThermalPotential = P.invThermalPotential := rfl
@[simp, grind =] theorem scaleDiffusivity_transference :
    (P.scaleDiffusivity κ).transference = P.transference := rfl
@[simp, grind =] theorem scaleDiffusivity_diffSolidNeg :
    (P.scaleDiffusivity κ).diffSolidNeg = P.diffSolidNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_diffSolidPos :
    (P.scaleDiffusivity κ).diffSolidPos = P.diffSolidPos := rfl
@[simp, grind =] theorem scaleDiffusivity_diffElecNeg :
    (P.scaleDiffusivity κ).diffElecNeg = κ * P.diffElecNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_diffElecSep :
    (P.scaleDiffusivity κ).diffElecSep = κ * P.diffElecSep := rfl
@[simp, grind =] theorem scaleDiffusivity_diffElecPos :
    (P.scaleDiffusivity κ).diffElecPos = κ * P.diffElecPos := rfl
@[simp, grind =] theorem scaleDiffusivity_condSolidNeg :
    (P.scaleDiffusivity κ).condSolidNeg = P.condSolidNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_condSolidPos :
    (P.scaleDiffusivity κ).condSolidPos = P.condSolidPos := rfl
@[simp, grind =] theorem scaleDiffusivity_condElecNeg :
    (P.scaleDiffusivity κ).condElecNeg = P.condElecNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_condElecSep :
    (P.scaleDiffusivity κ).condElecSep = P.condElecSep := rfl
@[simp, grind =] theorem scaleDiffusivity_condElecPos :
    (P.scaleDiffusivity κ).condElecPos = P.condElecPos := rfl
@[simp, grind =] theorem scaleDiffusivity_alphaNeg :
    (P.scaleDiffusivity κ).alphaNeg = P.alphaNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_alphaPos :
    (P.scaleDiffusivity κ).alphaPos = P.alphaPos := rfl
@[simp, grind =] theorem scaleDiffusivity_activeAreaNeg :
    (P.scaleDiffusivity κ).activeAreaNeg = P.activeAreaNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_activeAreaPos :
    (P.scaleDiffusivity κ).activeAreaPos = P.activeAreaPos := rfl
@[simp, grind =] theorem scaleDiffusivity_rateNeg :
    (P.scaleDiffusivity κ).rateNeg = P.rateNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_ratePos :
    (P.scaleDiffusivity κ).ratePos = P.ratePos := rfl
@[simp, grind =] theorem scaleDiffusivity_maxConcNeg :
    (P.scaleDiffusivity κ).maxConcNeg = P.maxConcNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_maxConcPos :
    (P.scaleDiffusivity κ).maxConcPos = P.maxConcPos := rfl
@[simp, grind =] theorem scaleDiffusivity_refConcNeg :
    (P.scaleDiffusivity κ).refConcNeg = P.refConcNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_refConcPos :
    (P.scaleDiffusivity κ).refConcPos = P.refConcPos := rfl
@[simp, grind =] theorem scaleDiffusivity_refConcElecNeg :
    (P.scaleDiffusivity κ).refConcElecNeg = P.refConcElecNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_refConcElecPos :
    (P.scaleDiffusivity κ).refConcElecPos = P.refConcElecPos := rfl
@[simp, grind =] theorem scaleDiffusivity_initConcElec :
    (P.scaleDiffusivity κ).initConcElec = P.initConcElec := rfl
@[simp, grind =] theorem scaleDiffusivity_ocpNeg : (P.scaleDiffusivity κ).ocpNeg = P.ocpNeg := rfl
@[simp, grind =] theorem scaleDiffusivity_ocpPos : (P.scaleDiffusivity κ).ocpPos = P.ocpPos := rfl

@[simp, grind =] theorem xEn_scaleDiffusivity : (P.scaleDiffusivity κ).xEn = P.xEn := by
  rw [xEn_def, xEn_def, scaleDiffusivity_xCn, scaleDiffusivity_lenNeg]
@[simp, grind =] theorem xEp_scaleDiffusivity : (P.scaleDiffusivity κ).xEp = P.xEp := by
  rw [xEp_def, xEp_def, xEn_scaleDiffusivity, scaleDiffusivity_lenSep]
@[simp, grind =] theorem xCp_scaleDiffusivity : (P.scaleDiffusivity κ).xCp = P.xCp := by
  rw [xCp_def, xCp_def, xEp_scaleDiffusivity, scaleDiffusivity_lenPos]
@[simp, grind =] theorem xMidSep_scaleDiffusivity : (P.scaleDiffusivity κ).xMidSep = P.xMidSep := by
  rw [xMidSep_def, xMidSep_def, xEn_scaleDiffusivity, xEp_scaleDiffusivity]
@[simp, grind =] theorem lenTotal_scaleDiffusivity :
    (P.scaleDiffusivity κ).lenTotal = P.lenTotal := by
  rw [lenTotal_def, lenTotal_def, scaleDiffusivity_lenNeg, scaleDiffusivity_lenSep,
    scaleDiffusivity_lenPos]
@[simp, grind =] theorem omegaNeg_scaleDiffusivity :
    (P.scaleDiffusivity κ).omegaNeg = P.omegaNeg := by
  rw [omegaNeg_def, omegaNeg_def, scaleDiffusivity_xCn, xEn_scaleDiffusivity]
@[simp, grind =] theorem omegaSep_scaleDiffusivity :
    (P.scaleDiffusivity κ).omegaSep = P.omegaSep := by
  rw [omegaSep_def, omegaSep_def, xEn_scaleDiffusivity, xEp_scaleDiffusivity]
@[simp, grind =] theorem omegaPos_scaleDiffusivity :
    (P.scaleDiffusivity κ).omegaPos = P.omegaPos := by
  rw [omegaPos_def, omegaPos_def, xEp_scaleDiffusivity, xCp_scaleDiffusivity]
@[simp, grind =] theorem omegaCell_scaleDiffusivity :
    (P.scaleDiffusivity κ).omegaCell = P.omegaCell := by
  rw [omegaCell_def, omegaCell_def, scaleDiffusivity_xCn, xCp_scaleDiffusivity]
@[simp, grind =] theorem porosityVolume_scaleDiffusivity :
    (P.scaleDiffusivity κ).porosityVolume = P.porosityVolume := by
  rw [porosityVolume_def, porosityVolume_def, scaleDiffusivity_porosityNeg,
    scaleDiffusivity_lenNeg, scaleDiffusivity_porositySep, scaleDiffusivity_lenSep,
    scaleDiffusivity_porosityPos, scaleDiffusivity_lenPos]
@[simp, grind =] theorem initialElectrolyteMass_scaleDiffusivity :
    (P.scaleDiffusivity κ).initialElectrolyteMass = P.initialElectrolyteMass := by
  rw [initialElectrolyteMass_def, initialElectrolyteMass_def, porosityVolume_scaleDiffusivity,
    scaleDiffusivity_initConcElec]
@[simp, grind =] theorem internalResistance_scaleDiffusivity :
    (P.scaleDiffusivity κ).internalResistance = P.internalResistance := by
  rw [internalResistance_def, internalResistance_def]
  simp only [scaleDiffusivity_lenPos, scaleDiffusivity_area, scaleDiffusivity_condSolidPos,
    scaleDiffusivity_condElecPos, scaleDiffusivity_lenSep, scaleDiffusivity_condElecSep,
    scaleDiffusivity_lenNeg, scaleDiffusivity_condElecNeg, scaleDiffusivity_condSolidNeg]

end

@[simp, grind =] theorem scaleDiffusivity_one (P : CellParams) : P.scaleDiffusivity 1 = P := by
  ext <;> simp

@[simp, grind =] theorem scaleDiffusivity_scaleDiffusivity (P : CellParams) (κ₁ κ₂ : ℝ) :
    (P.scaleDiffusivity κ₁).scaleDiffusivity κ₂ = P.scaleDiffusivity (κ₂ * κ₁) := by
  ext <;> simp [mul_assoc]

@[simp, grind =] theorem molarFluxFactor_scaleDiffusivity (P : CellParams) (κ I : ℝ) :
    (P.scaleDiffusivity κ).molarFluxFactor I = P.molarFluxFactor I := by
  rw [molarFluxFactor_def, molarFluxFactor_def, scaleDiffusivity_transference,
    scaleDiffusivity_area, scaleDiffusivity_faraday]

/-- Scaling all electrolyte diffusivities by any strictly positive factor $\kappa > 0$ preserves
physical admissibility `CellParams.IsPhysical`. -/
theorem isPhysical_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).IsPhysical :=
  ⟨IsPhysical.lenNeg_pos (P := P), IsPhysical.lenSep_pos (P := P), IsPhysical.lenPos_pos (P := P),
    IsPhysical.radiusNeg_pos (P := P), IsPhysical.radiusPos_pos (P := P),
    IsPhysical.area_pos (P := P), IsPhysical.porosityNeg_pos (P := P),
    IsPhysical.porositySep_pos (P := P), IsPhysical.porosityPos_pos (P := P),
    IsPhysical.faraday_pos (P := P), IsPhysical.invThermalPotential_pos (P := P),
    IsPhysical.transference_pos (P := P), IsPhysical.transference_lt_one (P := P),
    IsPhysical.diffSolidNeg_pos (P := P), IsPhysical.diffSolidPos_pos (P := P),
    mul_pos hκ (IsPhysical.diffElecNeg_pos (P := P)),
    mul_pos hκ (IsPhysical.diffElecSep_pos (P := P)),
    mul_pos hκ (IsPhysical.diffElecPos_pos (P := P)),
    IsPhysical.condSolidNeg_pos (P := P), IsPhysical.condSolidPos_pos (P := P),
    IsPhysical.condElecNeg_pos (P := P), IsPhysical.condElecSep_pos (P := P),
    IsPhysical.condElecPos_pos (P := P), IsPhysical.alphaNeg_pos (P := P),
    IsPhysical.alphaNeg_lt_one (P := P), IsPhysical.alphaPos_pos (P := P),
    IsPhysical.alphaPos_lt_one (P := P), IsPhysical.activeAreaNeg_pos (P := P),
    IsPhysical.activeAreaPos_pos (P := P), IsPhysical.rateNeg_pos (P := P),
    IsPhysical.ratePos_pos (P := P), IsPhysical.maxConcNeg_pos (P := P),
    IsPhysical.maxConcPos_pos (P := P), IsPhysical.refConcNeg_pos (P := P),
    IsPhysical.refConcPos_pos (P := P), IsPhysical.refConcNeg_lt_maxConcNeg (P := P),
    IsPhysical.refConcPos_lt_maxConcPos (P := P), IsPhysical.refConcElecNeg_pos (P := P),
    IsPhysical.refConcElecPos_pos (P := P), IsPhysical.initConcElec_pos (P := P)⟩

/-- Inverse-linear scaling of `transportResNeg` under uniform electrolyte diffusivity scaling by
$\kappa > 0$. -/
theorem transportResNeg_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).transportResNeg = κ⁻¹ * P.transportResNeg := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDn : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  have hDs : P.diffElecSep ≠ 0 := IsPhysical.diffElecSep_pos.ne'
  rw [transportResNeg_def, transportResNeg_def, scaleDiffusivity_lenNeg,
    scaleDiffusivity_diffElecNeg, scaleDiffusivity_lenSep, scaleDiffusivity_diffElecSep]
  field_simp [hκ0, hDn, hDs]

/-- Inverse-linear scaling of `transportResPos` under uniform electrolyte diffusivity scaling by
$\kappa > 0$. -/
theorem transportResPos_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).transportResPos = κ⁻¹ * P.transportResPos := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDp : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  have hDs : P.diffElecSep ≠ 0 := IsPhysical.diffElecSep_pos.ne'
  rw [transportResPos_def, transportResPos_def, scaleDiffusivity_lenPos,
    scaleDiffusivity_diffElecPos, scaleDiffusivity_lenSep, scaleDiffusivity_diffElecSep]
  field_simp [hκ0, hDp, hDs]

private lemma molarFluxFactor_mul (P : CellParams) (κ I : ℝ) :
    P.molarFluxFactor (κ * I) = κ * P.molarFluxFactor I := by
  rw [molarFluxFactor_def, molarFluxFactor_def]
  ring

private lemma avgElecSep_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ)
    (I : ℝ) : (P.scaleDiffusivity κ).avgElecSep (κ * I) = P.avgElecSep I := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  rw [avgElecSep_def, avgElecSep_def, initialElectrolyteMass_scaleDiffusivity,
    porosityVolume_scaleDiffusivity, molarFluxFactor_scaleDiffusivity, P.molarFluxFactor_mul,
    scaleDiffusivity_porosityPos, scaleDiffusivity_lenPos, scaleDiffusivity_porosityNeg,
    scaleDiffusivity_lenNeg, P.transportResPos_scaleDiffusivity hκ,
    P.transportResNeg_scaleDiffusivity hκ]
  field_simp [hκ0, hV]

/-- Joint scaling invariance of the negative-collector electrolyte concentration: scaling all
electrolyte diffusivities by $\kappa > 0$ and the current by $\kappa$ leaves
`collectorElecNeg` unchanged. -/
theorem collectorElecNeg_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ)
    (I : ℝ) : (P.scaleDiffusivity κ).collectorElecNeg (κ * I) = P.collectorElecNeg I := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDn : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  rw [collectorElecNeg_def, collectorElecNeg_def, avgElecNeg_def, avgElecNeg_def,
    P.avgElecSep_scaleDiffusivity hκ, P.transportResNeg_scaleDiffusivity hκ,
    molarFluxFactor_scaleDiffusivity, P.molarFluxFactor_mul, scaleDiffusivity_lenNeg,
    scaleDiffusivity_diffElecNeg]
  field_simp [hκ0, hDn]

/-- Joint scaling invariance of the positive-collector electrolyte concentration: scaling all
electrolyte diffusivities by $\kappa > 0$ and the current by $\kappa$ leaves
`collectorElecPos` unchanged. -/
theorem collectorElecPos_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ)
    (I : ℝ) : (P.scaleDiffusivity κ).collectorElecPos (κ * I) = P.collectorElecPos I := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDp : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  rw [collectorElecPos_def, collectorElecPos_def, avgElecPos_def, avgElecPos_def,
    P.avgElecSep_scaleDiffusivity hκ, P.transportResPos_scaleDiffusivity hκ,
    molarFluxFactor_scaleDiffusivity, P.molarFluxFactor_mul, scaleDiffusivity_lenPos,
    scaleDiffusivity_diffElecPos]
  field_simp [hκ0, hDp]

/-- Joint scaling invariance of the piecewise polynomial electrolyte concentration profile across
the cell under $D_{ek} \mapsto \kappa D_{ek}$ and $I \mapsto \kappa I$ ($\kappa > 0$). -/
theorem elecConcProfile_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ)
    (I x : ℝ) : (P.scaleDiffusivity κ).elecConcProfile (κ * I) x = P.elecConcProfile I x := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDn : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  have hDs : P.diffElecSep ≠ 0 := IsPhysical.diffElecSep_pos.ne'
  have hDp : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  have hLn : P.lenNeg ≠ 0 := IsPhysical.lenNeg_pos.ne'
  have hLp : P.lenPos ≠ 0 := IsPhysical.lenPos_pos.ne'
  rw [elecConcProfile_def, elecConcProfile_def, xEn_scaleDiffusivity, xEp_scaleDiffusivity]
  split_ifs
  · rw [elecConcNegProfile_def, elecConcNegProfile_def, P.collectorElecNeg_scaleDiffusivity hκ,
      molarFluxFactor_scaleDiffusivity, P.molarFluxFactor_mul, scaleDiffusivity_xCn,
      scaleDiffusivity_diffElecNeg, scaleDiffusivity_lenNeg]
    field_simp [hκ0, hDn, hLn]
  · rw [elecConcSepProfile_def, elecConcSepProfile_def, P.avgElecSep_scaleDiffusivity hκ,
      molarFluxFactor_scaleDiffusivity, P.molarFluxFactor_mul, xMidSep_scaleDiffusivity,
      scaleDiffusivity_diffElecSep]
    field_simp [hκ0, hDs]
  · rw [elecConcPosProfile_def, elecConcPosProfile_def, P.collectorElecPos_scaleDiffusivity hκ,
      molarFluxFactor_scaleDiffusivity, P.molarFluxFactor_mul, xCp_scaleDiffusivity,
      scaleDiffusivity_lenPos, scaleDiffusivity_diffElecPos]
    field_simp [hκ0, hDp, hLp]

private lemma collectorElecNegSlope_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ}
    (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).collectorElecNegSlope = κ⁻¹ * P.collectorElecNegSlope := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDn : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  rw [collectorElecNegSlope_def, collectorElecNegSlope_def, scaleDiffusivity_transference,
    scaleDiffusivity_area, scaleDiffusivity_faraday, scaleDiffusivity_porosityPos,
    scaleDiffusivity_lenPos, scaleDiffusivity_porositySep, scaleDiffusivity_lenSep,
    porosityVolume_scaleDiffusivity, scaleDiffusivity_lenNeg, scaleDiffusivity_diffElecNeg,
    P.transportResPos_scaleDiffusivity hκ, P.transportResNeg_scaleDiffusivity hκ]
  field_simp [hκ0, hDn, hV]

private lemma collectorElecPosSlopeMag_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ}
    (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).collectorElecPosSlopeMag = κ⁻¹ * P.collectorElecPosSlopeMag := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hDp : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  rw [collectorElecPosSlopeMag_def, collectorElecPosSlopeMag_def, scaleDiffusivity_transference,
    scaleDiffusivity_area, scaleDiffusivity_faraday, scaleDiffusivity_porosityNeg,
    scaleDiffusivity_lenNeg, scaleDiffusivity_porositySep, scaleDiffusivity_lenSep,
    porosityVolume_scaleDiffusivity, scaleDiffusivity_lenPos, scaleDiffusivity_diffElecPos,
    P.transportResNeg_scaleDiffusivity hκ, P.transportResPos_scaleDiffusivity hκ]
  field_simp [hκ0, hDp, hV]

/-- Exact positive homogeneity of the lower diffusion-limited charging current $I_e^-$ under
uniform electrolyte diffusivity scaling by $\kappa > 0$. -/
theorem diffusionLimitNeg_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).diffusionLimitNeg = κ * P.diffusionLimitNeg := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hsl : P.collectorElecNegSlope ≠ 0 := P.collectorElecNegSlope_pos.ne'
  rw [@diffusionLimitNeg_eq_neg_div_slope (P.scaleDiffusivity κ) (P.isPhysical_scaleDiffusivity hκ),
    P.diffusionLimitNeg_eq_neg_div_slope, scaleDiffusivity_initConcElec,
    P.collectorElecNegSlope_scaleDiffusivity hκ]
  field_simp [hκ0, hsl]

/-- Exact positive homogeneity of the upper diffusion-limited discharging current $I_e^+$ under
uniform electrolyte diffusivity scaling by $\kappa > 0$. -/
theorem diffusionLimitPos_scaleDiffusivity (P : CellParams) [P.IsPhysical] {κ : ℝ} (hκ : 0 < κ) :
    (P.scaleDiffusivity κ).diffusionLimitPos = κ * P.diffusionLimitPos := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hsl : P.collectorElecPosSlopeMag ≠ 0 := P.collectorElecPosSlopeMag_pos.ne'
  rw [@diffusionLimitPos_eq_div_slope (P.scaleDiffusivity κ) (P.isPhysical_scaleDiffusivity hκ),
    P.diffusionLimitPos_eq_div_slope, scaleDiffusivity_initConcElec,
    P.collectorElecPosSlopeMag_scaleDiffusivity hκ]
  field_simp [hκ0, hsl]

end CellParams

/-- Explicit lithium-ion cell benchmark parameter set ($A = 10^{-4}\,\mathrm{m}^2$,
$L_n = 80\,\mu\mathrm{m}$, $L_s = 25\,\mu\mathrm{m}$, $L_p = 100\,\mu\mathrm{m}$,
$\varepsilon_n = \varepsilon_p = 0.36$, $\varepsilon_s = 0.30$, $F = 96487\,\mathrm{C\,mol^{-1}}$,
$f = 38.68\,\mathrm{V^{-1}}$, $t^+ = 0.364$, $c_e^0 = 1000\,\mathrm{mol\,m^{-3}}$,
$U_{en} = 0\,\mathrm{V}$, $U_{ep} = 3.8\,\mathrm{V}$). -/
noncomputable def table2Params : CellParams :=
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

/-- Explicit record definition of `table2Params`. -/
theorem table2Params_def :
    table2Params =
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
        ocpNeg := 0, ocpPos := 38 / 10 } :=
  rfl

/-- Definitional equality between `table2Params` and `sampleCellParams`. -/
theorem table2Params_eq_sampleCellParams : table2Params = sampleCellParams := rfl

/-- Physical admissibility of `table2Params`. -/
instance instIsPhysicalTable2Params : table2Params.IsPhysical := by
  constructor <;> norm_num [table2Params_def]

/-- Reference-diffusivity benchmark scenario ($\kappa = 1$). -/
noncomputable def scenarioOneParams : CellParams := table2Params
theorem scenarioOneParams_def : scenarioOneParams = table2Params := rfl

/-- Physical admissibility of `scenarioOneParams`. -/
instance instIsPhysicalScenarioOneParams : scenarioOneParams.IsPhysical :=
  instIsPhysicalTable2Params

/-- Low-diffusivity benchmark scenario ($\kappa = 1/2$, electrolyte diffusivities halved). -/
noncomputable def scenarioHalfParams : CellParams := table2Params.scaleDiffusivity (1 / 2)
theorem scenarioHalfParams_def : scenarioHalfParams = table2Params.scaleDiffusivity (1 / 2) := rfl

/-- Physical admissibility of `scenarioHalfParams`. -/
instance instIsPhysicalScenarioHalfParams : scenarioHalfParams.IsPhysical :=
  table2Params.isPhysical_scaleDiffusivity (by norm_num)

/-- High-diffusivity benchmark scenario ($\kappa = 3$, electrolyte diffusivities tripled). -/
noncomputable def scenarioThreeParams : CellParams := table2Params.scaleDiffusivity 3
theorem scenarioThreeParams_def : scenarioThreeParams = table2Params.scaleDiffusivity 3 := rfl

/-- Physical admissibility of `scenarioThreeParams`. -/
instance instIsPhysicalScenarioThreeParams : scenarioThreeParams.IsPhysical :=
  table2Params.isPhysical_scaleDiffusivity (by norm_num)

/-! ### 2. Quantitative Benchmark Properties and C-Rate Eligibility Regimes -/

/-- Exact spherical active-surface scaling $a_n R_n = 3 \varepsilon_n$ and
$a_p R_p = 3 \varepsilon_p$ on `table2Params`. -/
theorem table2Params_active_surface_relation :
    table2Params.activeAreaNeg * table2Params.radiusNeg = 3 * table2Params.porosityNeg ∧
      table2Params.activeAreaPos * table2Params.radiusPos = 3 * table2Params.porosityPos := by
  rw [table2Params_def]; norm_num

/-- Exact internal ohmic cell resistance $R_{\mathrm{int}} = 3751 / 500\,\Omega$ ($7.502\,\Omega$)
of `table2Params`. -/
theorem table2Params_internalResistance : table2Params.internalResistance = 3751 / 500 := by
  rw [CellParams.internalResistance_def, table2Params_def]; norm_num

/-- Cation transference bound $t^+ = 0.364 < 1/2$ on `table2Params`, ensuring $2 t^+ - 1 < 0$. -/
theorem table2Params_transference_lt_half : table2Params.transference < 1 / 2 := by
  rw [table2Params_def]; norm_num

/-- Exact rational value of the lower diffusion-limited charging current $I_e^-$ on
`table2Params`. -/
theorem table2Params_diffusionLimitNeg_eq :
    table2Params.diffusionLimitNeg = -21230324071 / 3147446737500 := by
  rw [table2Params.diffusionLimitNeg_eq_neg_div_slope, CellParams.collectorElecNegSlope_def,
    CellParams.transportResNeg_def, CellParams.transportResPos_def, CellParams.porosityVolume_def,
    table2Params_def]; norm_num

/-- Exact rational value of the upper diffusion-limited discharging current $I_e^+$ on
`table2Params`. -/
theorem table2Params_diffusionLimitPos_eq :
    table2Params.diffusionLimitPos = 21230324071 / 2106024297500 := by
  rw [table2Params.diffusionLimitPos_eq_div_slope, CellParams.collectorElecPosSlopeMag_def,
    CellParams.transportResNeg_def, CellParams.transportResPos_def, CellParams.porosityVolume_def,
    table2Params_def]; norm_num

/-- Tight rational enclosure $-6.8\,\mathrm{mA} < I_e^- < -6.7\,\mathrm{mA}$ for the charging
diffusion limit of `table2Params`. -/
theorem table2Params_diffusionLimitNeg_bounds :
    -68 / 10000 < table2Params.diffusionLimitNeg ∧
      table2Params.diffusionLimitNeg < -67 / 10000 := by
  rw [table2Params_diffusionLimitNeg_eq]; constructor <;> norm_num

/-- Tight rational enclosure $10.0\,\mathrm{mA} < I_e^+ < 10.1\,\mathrm{mA}$ for the discharging
diffusion limit of `table2Params`. -/
theorem table2Params_diffusionLimitPos_bounds :
    100 / 10000 < table2Params.diffusionLimitPos ∧
      table2Params.diffusionLimitPos < 101 / 10000 := by
  rw [table2Params_diffusionLimitPos_eq]; constructor <;> norm_num

/-- Benchmark $5\mathrm{C}$ protocol current magnitude $I_{5\mathrm{C}} = 6 / 1000\,\mathrm{A}$
($6\,\mathrm{mA}$). -/
noncomputable def rate5C : ℝ := 6 / 1000
theorem rate5C_def : rate5C = 6 / 1000 := rfl

/-- Strict positivity of `rate5C`. -/
theorem rate5C_pos : 0 < rate5C := by norm_num [rate5C_def]

/-- Benchmark $15\mathrm{C}$ protocol current magnitude $I_{15\mathrm{C}} = 18 / 1000\,\mathrm{A}$
($18\,\mathrm{mA}$). -/
noncomputable def rate15C : ℝ := 18 / 1000
theorem rate15C_def : rate15C = 18 / 1000 := rfl

/-- Strict positivity of `rate15C`. -/
theorem rate15C_pos : 0 < rate15C := by norm_num [rate15C_def]

private lemma scenarioThreeParams_diffusionLimit_bounds :
    scenarioThreeParams.diffusionLimitNeg < -202 / 10000 ∧
      302 / 10000 < scenarioThreeParams.diffusionLimitPos := by
  rw [scenarioThreeParams_def,
    table2Params.diffusionLimitNeg_scaleDiffusivity (by norm_num : (0 : ℝ) < 3),
    table2Params.diffusionLimitPos_scaleDiffusivity (by norm_num : (0 : ℝ) < 3),
    table2Params_diffusionLimitNeg_eq, table2Params_diffusionLimitPos_eq]
  constructor <;> norm_num

/-- In the high-diffusivity regime `scenarioThreeParams` ($\kappa = 3$), the $5\mathrm{C}$ discharge
current `rate5C` lies strictly inside $(I_e^-, I_e^+)$. -/
theorem scenarioThreeParams_rate5C_mem_Ioo :
    rate5C ∈ Set.Ioo scenarioThreeParams.diffusionLimitNeg scenarioThreeParams.diffusionLimitPos :=
  ⟨by linarith [scenarioThreeParams_diffusionLimit_bounds.1, rate5C_def],
    by linarith [scenarioThreeParams_diffusionLimit_bounds.2, rate5C_def]⟩

/-- In the high-diffusivity regime `scenarioThreeParams` ($\kappa = 3$), the $5\mathrm{C}$ charge
current `-rate5C` lies strictly inside $(I_e^-, I_e^+)$. -/
theorem scenarioThreeParams_neg_rate5C_mem_Ioo :
    -rate5C ∈ Set.Ioo scenarioThreeParams.diffusionLimitNeg scenarioThreeParams.diffusionLimitPos :=
  ⟨by linarith [scenarioThreeParams_diffusionLimit_bounds.1, rate5C_def],
    by linarith [scenarioThreeParams_diffusionLimit_bounds.2, rate5C_def]⟩

/-- In the high-diffusivity regime `scenarioThreeParams` ($\kappa = 3$), the $15\mathrm{C}$
discharge current `rate15C` lies strictly inside $(I_e^-, I_e^+)$. -/
theorem scenarioThreeParams_rate15C_mem_Ioo :
    rate15C ∈ Set.Ioo scenarioThreeParams.diffusionLimitNeg scenarioThreeParams.diffusionLimitPos :=
  ⟨by linarith [scenarioThreeParams_diffusionLimit_bounds.1, rate15C_def],
    by linarith [scenarioThreeParams_diffusionLimit_bounds.2, rate15C_def]⟩

/-- In the high-diffusivity regime `scenarioThreeParams` ($\kappa = 3$), the $15\mathrm{C}$ charge
current `-rate15C` lies strictly inside $(I_e^-, I_e^+)$. -/
theorem scenarioThreeParams_neg_rate15C_mem_Ioo :
    -rate15C ∈
      Set.Ioo scenarioThreeParams.diffusionLimitNeg scenarioThreeParams.diffusionLimitPos :=
  ⟨by linarith [scenarioThreeParams_diffusionLimit_bounds.1, rate15C_def],
    by linarith [scenarioThreeParams_diffusionLimit_bounds.2, rate15C_def]⟩

/-- Strict positivity of the quasi-steady electrolyte concentration profile across the entire cell
under $15\mathrm{C}$ discharge in `scenarioThreeParams`. -/
theorem scenarioThreeParams_elecConcProfile_rate15C_pos :
    ∀ x ∈ scenarioThreeParams.omegaCell, 0 < scenarioThreeParams.elecConcProfile rate15C x :=
  (scenarioThreeParams.forall_omegaCell_elecConcProfile_pos_iff rate15C).mpr
    scenarioThreeParams_rate15C_mem_Ioo

/-- Strict positivity of the quasi-steady electrolyte concentration profile across the entire cell
under $15\mathrm{C}$ charge in `scenarioThreeParams`. -/
theorem scenarioThreeParams_elecConcProfile_neg_rate15C_pos :
    ∀ x ∈ scenarioThreeParams.omegaCell, 0 < scenarioThreeParams.elecConcProfile (-rate15C) x :=
  (scenarioThreeParams.forall_omegaCell_elecConcProfile_pos_iff (-rate15C)).mpr
    scenarioThreeParams_neg_rate15C_mem_Ioo

/-- In the reference regime `scenarioOneParams` ($\kappa = 1$), the $5\mathrm{C}$ discharge current
`rate5C` lies strictly inside $(I_e^-, I_e^+)$. -/
theorem scenarioOneParams_rate5C_mem_Ioo :
    rate5C ∈ Set.Ioo scenarioOneParams.diffusionLimitNeg scenarioOneParams.diffusionLimitPos := by
  rw [scenarioOneParams_def, table2Params_diffusionLimitNeg_eq, table2Params_diffusionLimitPos_eq,
    rate5C_def]
  constructor <;> norm_num

/-- In the reference regime `scenarioOneParams` ($\kappa = 1$), the $5\mathrm{C}$ charge current
`-rate5C` lies strictly inside $(I_e^-, I_e^+)$. -/
theorem scenarioOneParams_neg_rate5C_mem_Ioo :
    -rate5C ∈ Set.Ioo scenarioOneParams.diffusionLimitNeg scenarioOneParams.diffusionLimitPos := by
  rw [scenarioOneParams_def, table2Params_diffusionLimitNeg_eq, table2Params_diffusionLimitPos_eq,
    rate5C_def]
  constructor <;> norm_num

/-- Strict positivity of the quasi-steady electrolyte concentration across `omegaCell` under
$5\mathrm{C}$ discharge in `scenarioOneParams`. -/
theorem scenarioOneParams_elecConcProfile_rate5C_pos :
    ∀ x ∈ scenarioOneParams.omegaCell, 0 < scenarioOneParams.elecConcProfile rate5C x :=
  (scenarioOneParams.forall_omegaCell_elecConcProfile_pos_iff rate5C).mpr
    scenarioOneParams_rate5C_mem_Ioo

/-- Strict positivity of the quasi-steady electrolyte concentration across `omegaCell` under
$5\mathrm{C}$ charge in `scenarioOneParams`. -/
theorem scenarioOneParams_elecConcProfile_neg_rate5C_pos :
    ∀ x ∈ scenarioOneParams.omegaCell, 0 < scenarioOneParams.elecConcProfile (-rate5C) x :=
  (scenarioOneParams.forall_omegaCell_elecConcProfile_pos_iff (-rate5C)).mpr
    scenarioOneParams_neg_rate5C_mem_Ioo

/-- In `scenarioOneParams` ($\kappa = 1$), the $15\mathrm{C}$ discharge current exceeds the upper
diffusion-limited current $I_e^+$. -/
theorem scenarioOneParams_diffusionLimitPos_lt_rate15C :
    scenarioOneParams.diffusionLimitPos < rate15C := by
  rw [scenarioOneParams_def, table2Params_diffusionLimitPos_eq, rate15C_def]
  norm_num

/-- Unphysical negative cathode-collector electrolyte concentration under $15\mathrm{C}$ discharge
in `scenarioOneParams`. -/
theorem scenarioOneParams_collectorElecPos_rate15C_neg :
    scenarioOneParams.collectorElecPos rate15C < 0 := by
  simpa only [scenarioOneParams.collectorElecPos_diffusionLimitPos] using
    scenarioOneParams.strictAnti_collectorElecPos scenarioOneParams_diffusionLimitPos_lt_rate15C

/-- In `scenarioOneParams` ($\kappa = 1$), the $15\mathrm{C}$ charge current `-rate15C` falls
strictly below the lower diffusion-limited current $I_e^-$. -/
theorem scenarioOneParams_neg_rate15C_lt_diffusionLimitNeg :
    -rate15C < scenarioOneParams.diffusionLimitNeg := by
  rw [scenarioOneParams_def, table2Params_diffusionLimitNeg_eq, rate15C_def]
  norm_num

/-- Unphysical negative anode-collector electrolyte concentration under $15\mathrm{C}$ charge in
`scenarioOneParams`. -/
theorem scenarioOneParams_collectorElecNeg_neg_rate15C_neg :
    scenarioOneParams.collectorElecNeg (-rate15C) < 0 := by
  simpa only [scenarioOneParams.collectorElecNeg_diffusionLimitNeg] using
    scenarioOneParams.strictMono_collectorElecNeg
      scenarioOneParams_neg_rate15C_lt_diffusionLimitNeg

/-- Tight bounds $4.8\,\mathrm{mA} < I_e^+ < 5.1\,\mathrm{mA}$ for the discharging diffusion limit
in the halved-diffusivity regime `scenarioHalfParams` ($\kappa = 1/2$), placing $I_e^+$ just above
$4\mathrm{C} = 4.8\,\mathrm{mA}$ and strictly below $5\mathrm{C} = 6\,\mathrm{mA}$. -/
theorem scenarioHalfParams_diffusionLimitPos_bounds :
    48 / 10000 < scenarioHalfParams.diffusionLimitPos ∧
      scenarioHalfParams.diffusionLimitPos < 51 / 10000 := by
  rw [scenarioHalfParams_def,
    table2Params.diffusionLimitPos_scaleDiffusivity (by norm_num : (0 : ℝ) < 1 / 2),
    table2Params_diffusionLimitPos_eq]
  constructor <;> norm_num

/-- Tight bounds $-3.4\,\mathrm{mA} < I_e^- < -3.3\,\mathrm{mA}$ for the charging diffusion limit
in `scenarioHalfParams` ($\kappa = 1/2$). -/
theorem scenarioHalfParams_diffusionLimitNeg_bounds :
    -34 / 10000 < scenarioHalfParams.diffusionLimitNeg ∧
      scenarioHalfParams.diffusionLimitNeg < -33 / 10000 := by
  rw [scenarioHalfParams_def,
    table2Params.diffusionLimitNeg_scaleDiffusivity (by norm_num : (0 : ℝ) < 1 / 2),
    table2Params_diffusionLimitNeg_eq]
  constructor <;> norm_num

/-- In `scenarioHalfParams` ($\kappa = 1/2$), even the $5\mathrm{C}$ discharge current `rate5C`
exceeds the upper diffusion-limited current $I_e^+$. -/
theorem scenarioHalfParams_diffusionLimitPos_lt_rate5C :
    scenarioHalfParams.diffusionLimitPos < rate5C := by
  linarith [scenarioHalfParams_diffusionLimitPos_bounds.2, rate5C_def]

/-- Unphysical negative cathode-collector electrolyte concentration under $5\mathrm{C}$ discharge
in `scenarioHalfParams`. -/
theorem scenarioHalfParams_collectorElecPos_rate5C_neg :
    scenarioHalfParams.collectorElecPos rate5C < 0 := by
  simpa only [scenarioHalfParams.collectorElecPos_diffusionLimitPos] using
    scenarioHalfParams.strictAnti_collectorElecPos scenarioHalfParams_diffusionLimitPos_lt_rate5C

/-- In `scenarioHalfParams` ($\kappa = 1/2$), the $5\mathrm{C}$ charge current `-rate5C` falls
strictly below the lower diffusion-limited current $I_e^-$. -/
theorem scenarioHalfParams_neg_rate5C_lt_diffusionLimitNeg :
    -rate5C < scenarioHalfParams.diffusionLimitNeg := by
  linarith [scenarioHalfParams_diffusionLimitNeg_bounds.1, rate5C_def]

/-- Unphysical negative anode-collector electrolyte concentration under $5\mathrm{C}$ charge in
`scenarioHalfParams`. -/
theorem scenarioHalfParams_collectorElecNeg_neg_rate5C_neg :
    scenarioHalfParams.collectorElecNeg (-rate5C) < 0 := by
  simpa only [scenarioHalfParams.collectorElecNeg_diffusionLimitNeg] using
    scenarioHalfParams.strictMono_collectorElecNeg
      scenarioHalfParams_neg_rate5C_lt_diffusionLimitNeg

/-! ### 3. Joint Steady-State and Smooth P2D Non-Vacuity on `table2Params` -/

/-- Strict positivity of the anode Butler–Volmer exchange amplitude $\iota_n(25000, 1000) > 0$ on
`table2Params` at reference concentrations. -/
theorem table2Params_iotaNeg_ref_pos : 0 < table2Params.iotaNeg 25000 1000 :=
  table2Params.iotaNeg_pos (by norm_num) (by rw [table2Params_def]; norm_num) (by norm_num)

/-- Strict positivity of the cathode Butler–Volmer exchange amplitude $\iota_p(15000, 1000) > 0$ on
`table2Params` at reference concentrations. -/
theorem table2Params_iotaPos_ref_pos : 0 < table2Params.iotaPos 15000 1000 :=
  table2Params.iotaPos_pos (by norm_num) (by rw [table2Params_def]; norm_num) (by norm_num)

/-- Unique short-circuit ($R_{\mathrm{ext}} = 0$, $U_{\mathrm{ext}} = 0\,\mathrm{V}$) steady-state
discharge current intensity $I_{\mathrm{Max}} > 0$ on `table2Params` at uniform reference
concentrations. -/
noncomputable def table2MaxDischargeIntensity : ℝ :=
  maxIntensity (table2Params.steadyOpenCircuitVoltage 0 0) table2Params.internalResistance
    table2Params.invThermalPotential (table2Params.iotaNeg 25000 1000)
    (table2Params.iotaPos 15000 1000) table2Params.alphaNeg (1 - table2Params.alphaPos)

/-- Explicit definition of `table2MaxDischargeIntensity`. -/
theorem table2MaxDischargeIntensity_def :
    table2MaxDischargeIntensity =
      maxIntensity (table2Params.steadyOpenCircuitVoltage 0 0) table2Params.internalResistance
        table2Params.invThermalPotential (table2Params.iotaNeg 25000 1000)
        (table2Params.iotaPos 15000 1000) table2Params.alphaNeg (1 - table2Params.alphaPos) :=
  rfl

private lemma table2Params_steady_hyps :
    0 < table2Params.invThermalPotential ∧
      0 ≤ table2Params.internalResistance ∧
      0 < table2Params.iotaNeg 25000 1000 ∧
      0 < table2Params.iotaPos 15000 1000 ∧
      table2Params.alphaNeg ∈ Set.Ioo 0 1 ∧
      1 - table2Params.alphaPos ∈ Set.Ioo 0 1 :=
  ⟨CellParams.IsPhysical.invThermalPotential_pos, table2Params.internalResistance_pos.le,
    table2Params_iotaNeg_ref_pos, table2Params_iotaPos_ref_pos,
    ⟨CellParams.IsPhysical.alphaNeg_pos, CellParams.IsPhysical.alphaNeg_lt_one⟩,
    ⟨table2Params.one_sub_alphaPos_pos,
      by linarith [CellParams.IsPhysical.alphaPos_pos (P := table2Params)]⟩⟩

/-- `table2MaxDischargeIntensity` is strictly positive, strictly bounded above by
$600\,\mathrm{mA}$, and uniquely solves the short-circuit discharge residual equation at
$U_{\mathrm{ext}} = 0$. -/
theorem table2MaxDischargeIntensity_spec :
    table2Params.steadyResidualPotential 0 0 (table2Params.iotaNeg 25000 1000)
        (table2Params.iotaPos 15000 1000) table2MaxDischargeIntensity 0 = 0 ∧
      0 < table2MaxDischargeIntensity ∧
      table2MaxDischargeIntensity < 600 / 1000 ∧
      ∀ I : ℝ,
        table2Params.steadyResidualPotential 0 0 (table2Params.iotaNeg 25000 1000)
          (table2Params.iotaPos 15000 1000) I 0 = 0 ↔ I = table2MaxDischargeIntensity := by
  obtain ⟨hf, hR, hιn, hιp, hβn, hβp⟩ := table2Params_steady_hyps
  have hV00 : 0 < table2Params.steadyOpenCircuitVoltage 0 0 := by
    rw [CellParams.steadyOpenCircuitVoltage_def, table2Params_def]; norm_num
  have hroot : table2Params.steadyResidualPotential 0 0 (table2Params.iotaNeg 25000 1000)
      (table2Params.iotaPos 15000 1000) table2MaxDischargeIntensity 0 = 0 := by
    rw [CellParams.steadyResidualPotential_def, table2MaxDischargeIntensity_def]
    exact residualPotential_maxIntensity _ hf hR hιn hιp hβn hβp
  have hpos : 0 < table2MaxDischargeIntensity := by
    rw [table2MaxDischargeIntensity_def, maxIntensity_pos_iff _ hf hR hιn hιp hβn hβp]; exact hV00
  have hres600 : residualPotential (table2Params.steadyOpenCircuitVoltage 0 0)
      table2Params.internalResistance table2Params.invThermalPotential
      (table2Params.iotaNeg 25000 1000) (table2Params.iotaPos 15000 1000)
      table2Params.alphaNeg (1 - table2Params.alphaPos) (600 / 1000) 0 < 0 := by
    have harg_n : 0 < Real.argBsinh ((600 / 1000) / table2Params.iotaNeg 25000 1000)
        table2Params.alphaNeg := (Real.argBsinh_pos_iff hβn _).mpr (div_pos (by norm_num) hιn)
    have harg_p : 0 < Real.argBsinh ((600 / 1000) / table2Params.iotaPos 15000 1000)
        (1 - table2Params.alphaPos) := (Real.argBsinh_pos_iff hβp _).mpr (div_pos (by norm_num) hιp)
    have hbv_pos := mul_pos (div_pos zero_lt_two hf) (add_pos harg_n harg_p)
    have hohm : table2Params.steadyOpenCircuitVoltage 0 0 -
        (0 + table2Params.internalResistance) * (600 / 1000) < 0 := by
      rw [table2Params_internalResistance, CellParams.steadyOpenCircuitVoltage_def,
        table2Params_def]; norm_num
    rw [residualPotential_def, currentVoltageMap_def]; linarith
  have hlt600 : table2MaxDischargeIntensity < 600 / 1000 := by
    rw [table2MaxDischargeIntensity_def]
    exact ((discharge_equilibrium_at_target hV00 hf hR hιn hιp hβn hβp
      (by norm_num : (0 : ℝ) < 600 / 1000)).2 hres600).2.1
  refine ⟨hroot, hpos, hlt600, fun I ↦ ?_⟩
  rw [CellParams.steadyResidualPotential_def, table2MaxDischargeIntensity_def, maxIntensity_def,
    ← eq_equilibriumIntensity_iff hf hR hιn hιp hβn hβp le_rfl]

/-- Existence and uniqueness of a strictly positive short-circuit steady-state discharge current on
`table2Params` at $U_{\mathrm{ext}} = 0\,\mathrm{V}$ and uniform reference concentrations. -/
theorem table2Params_existsUnique_steady_discharge :
    (∃! I : ℝ, table2Params.steadyResidualPotential 0 0 (table2Params.iotaNeg 25000 1000)
        (table2Params.iotaPos 15000 1000) I 0 = 0) ∧
      0 < table2MaxDischargeIntensity :=
  ⟨⟨table2MaxDischargeIntensity, table2MaxDischargeIntensity_spec.1,
      fun I hI ↦ (table2MaxDischargeIntensity_spec.2.2.2 I).mp hI⟩,
    table2MaxDischargeIntensity_spec.2.1⟩

/-- Unique short-circuit ($R_{\mathrm{ext}} = 0$, $U_{\mathrm{ext}} = 4.3\,\mathrm{V}$)
steady-state charging current intensity $I_{\mathrm{Max}} < 0$ on `table2Params` at uniform
reference concentrations. -/
noncomputable def table2MaxChargeIntensity : ℝ :=
  maxIntensity (table2Params.steadyOpenCircuitVoltage (43 / 10) 0) table2Params.internalResistance
    table2Params.invThermalPotential (table2Params.iotaNeg 25000 1000)
    (table2Params.iotaPos 15000 1000) table2Params.alphaNeg (1 - table2Params.alphaPos)
theorem table2MaxChargeIntensity_def :
    table2MaxChargeIntensity =
      maxIntensity (table2Params.steadyOpenCircuitVoltage (43 / 10) 0)
        table2Params.internalResistance table2Params.invThermalPotential
        (table2Params.iotaNeg 25000 1000) (table2Params.iotaPos 15000 1000)
        table2Params.alphaNeg (1 - table2Params.alphaPos) := rfl

/-- `table2MaxChargeIntensity` is strictly negative and uniquely solves the short-circuit charging
residual equation at $U_{\mathrm{ext}} = 4.3\,\mathrm{V}$. -/
theorem table2MaxChargeIntensity_spec :
    table2Params.steadyResidualPotential (43 / 10) 0 (table2Params.iotaNeg 25000 1000)
        (table2Params.iotaPos 15000 1000) table2MaxChargeIntensity 0 = 0 ∧
      table2MaxChargeIntensity < 0 ∧
      ∀ I : ℝ,
        table2Params.steadyResidualPotential (43 / 10) 0 (table2Params.iotaNeg 25000 1000)
          (table2Params.iotaPos 15000 1000) I 0 = 0 ↔ I = table2MaxChargeIntensity := by
  obtain ⟨hf, hR, hιn, hιp, hβn, hβp⟩ := table2Params_steady_hyps
  have hV00 : table2Params.steadyOpenCircuitVoltage (43 / 10) 0 < 0 := by
    rw [CellParams.steadyOpenCircuitVoltage_def, table2Params_def]; norm_num
  refine ⟨?_, ?_, fun I ↦ ?_⟩
  · rw [CellParams.steadyResidualPotential_def, table2MaxChargeIntensity_def]
    exact residualPotential_maxIntensity _ hf hR hιn hιp hβn hβp
  · rw [table2MaxChargeIntensity_def, maxIntensity_neg_iff _ hf hR hιn hιp hβn hβp]; exact hV00
  · rw [CellParams.steadyResidualPotential_def, table2MaxChargeIntensity_def, maxIntensity_def,
      ← eq_equilibriumIntensity_iff hf hR hιn hιp hβn hβp le_rfl]

/-- Existence and uniqueness of a strictly negative short-circuit steady-state charging current on
`table2Params` at $U_{\mathrm{ext}} = 4.3\,\mathrm{V}$ and uniform reference concentrations. -/
theorem table2Params_existsUnique_steady_charge :
    (∃! I : ℝ, table2Params.steadyResidualPotential (43 / 10) 0 (table2Params.iotaNeg 25000 1000)
        (table2Params.iotaPos 15000 1000) I 0 = 0) ∧
      table2MaxChargeIntensity < 0 :=
  ⟨⟨table2MaxChargeIntensity, table2MaxChargeIntensity_spec.1,
      fun I hI ↦ (table2MaxChargeIntensity_spec.2.2 I).mp hI⟩,
    table2MaxChargeIntensity_spec.2.1⟩

/-- Volumetric Butler–Volmer source density $j^{\mathrm{BV}}_n = I_{5\mathrm{C}} / (A L_n)$ in the
anode of `table2Params` at $I = 6\,\mathrm{mA}$. -/
noncomputable def benchmarkReactionVolNeg : ℝ :=
  rate5C / (table2Params.area * table2Params.lenNeg)

/-- Volumetric Butler–Volmer source density $j^{\mathrm{BV}}_p = -I_{5\mathrm{C}} / (A L_p)$ in the
cathode of `table2Params` at $I = 6\,\mathrm{mA}$. -/
noncomputable def benchmarkReactionVolPos : ℝ :=
  -rate5C / (table2Params.area * table2Params.lenPos)

/-- Affine spatially varying electronic current density $i_n(x)$ on `table2Params` at `rate5C`. -/
noncomputable def benchmarkSolidCurrentNeg (x : ℝ) : ℝ :=
  (table2Params.xEn - x) * benchmarkReactionVolNeg

/-- Affine spatially varying electronic current density $i_p(x)$ on `table2Params` at `rate5C`. -/
noncomputable def benchmarkSolidCurrentPos (x : ℝ) : ℝ :=
  (table2Params.xEp - x) * benchmarkReactionVolPos

/-- Quadratic spatially varying solid-phase potential $\phi_n(x)$ on `table2Params` at `rate5C`
with reference $\phi_n(x_{en}) = 0$. -/
noncomputable def benchmarkSolidPotentialNeg (x : ℝ) : ℝ :=
  (table2Params.xEn - x) ^ 2 / (2 * table2Params.condSolidNeg) * benchmarkReactionVolNeg

/-- Quadratic spatially varying solid-phase potential $\phi_p(x)$ on `table2Params` at `rate5C`
with interface value $\phi_p(x_{ep}) = U_{ep}$. -/
noncomputable def benchmarkSolidPotentialPos (x : ℝ) : ℝ :=
  table2Params.ocpPos +
    (x - table2Params.xEp) ^ 2 / (2 * table2Params.condSolidPos) * benchmarkReactionVolPos

/-- Affine spatially varying ionic current density $i_{en}(x)$ in the anode of `table2Params` at
`rate5C`. -/
noncomputable def benchmarkIonicCurrentNeg (x : ℝ) : ℝ :=
  (x - table2Params.xCn) * (rate5C / (table2Params.area * table2Params.lenNeg))

/-- Uniform ionic current density $i_{es}(x) = I_{5\mathrm{C}} / A$ in the separator of
`table2Params` at `rate5C`. -/
noncomputable def benchmarkIonicCurrentSep : ℝ → ℝ :=
  fun _ ↦ rate5C / table2Params.area

/-- Affine spatially varying ionic current density $i_{ep}(x)$ in the cathode of `table2Params` at
`rate5C`. -/
noncomputable def benchmarkIonicCurrentPos (x : ℝ) : ℝ :=
  (table2Params.xCp - x) * (rate5C / (table2Params.area * table2Params.lenPos))

/-- Smooth spatially varying electrolyte potential $\phi_{en}(x)$ on $\Omega_n$ for `table2Params`
at `rate5C` (anchored by $\phi_{en}(x_{cn}) = 0$). -/
noncomputable def benchmarkElecPotentialNeg (x : ℝ) : ℝ :=
  -(x - table2Params.xCn) ^ 2 / (2 * table2Params.lenNeg) *
      (rate5C / (table2Params.area * table2Params.condElecNeg)) -
    (2 * table2Params.transference - 1) / table2Params.invThermalPotential *
      Real.log (table2Params.elecConcNegProfile rate5C x /
        table2Params.elecConcNegProfile rate5C table2Params.xCn)

/-- Smooth spatially varying electrolyte potential $\phi_{es}(x)$ on $\Omega_s$ for `table2Params`
at `rate5C`, continuous with `benchmarkElecPotentialNeg` at $x_{en}$. -/
noncomputable def benchmarkElecPotentialSep (x : ℝ) : ℝ :=
  benchmarkElecPotentialNeg table2Params.xEn -
    (x - table2Params.xEn) * (rate5C / (table2Params.area * table2Params.condElecSep)) -
    (2 * table2Params.transference - 1) / table2Params.invThermalPotential *
      Real.log (table2Params.elecConcSepProfile rate5C x /
        table2Params.elecConcSepProfile rate5C table2Params.xEn)

/-- Smooth spatially varying electrolyte potential $\phi_{ep}(x)$ on $\Omega_p$ for `table2Params`
at `rate5C`, continuous with `benchmarkElecPotentialSep` at $x_{ep}$. -/
noncomputable def benchmarkElecPotentialPos (x : ℝ) : ℝ :=
  (benchmarkElecPotentialSep table2Params.xEp -
      (table2Params.xEp - table2Params.xCp) ^ 2 / (2 * table2Params.lenPos) *
        (rate5C / (table2Params.area * table2Params.condElecPos)) -
      (2 * table2Params.transference - 1) / table2Params.invThermalPotential *
        Real.log (table2Params.elecConcPosProfile rate5C table2Params.xCp /
          table2Params.elecConcPosProfile rate5C table2Params.xEp)) +
    (x - table2Params.xCp) ^ 2 / (2 * table2Params.lenPos) *
      (rate5C / (table2Params.area * table2Params.condElecPos)) +
    (2 * table2Params.transference - 1) / table2Params.invThermalPotential *
      Real.log (table2Params.elecConcPosProfile rate5C table2Params.xCp /
        table2Params.elecConcPosProfile rate5C x)

theorem benchmarkReactionVolNeg_def :
    benchmarkReactionVolNeg = rate5C / (table2Params.area * table2Params.lenNeg) := rfl
theorem benchmarkReactionVolPos_def :
    benchmarkReactionVolPos = -rate5C / (table2Params.area * table2Params.lenPos) := rfl
theorem benchmarkSolidCurrentNeg_def (x : ℝ) :
    benchmarkSolidCurrentNeg x = (table2Params.xEn - x) * benchmarkReactionVolNeg := rfl
theorem benchmarkSolidCurrentPos_def (x : ℝ) :
    benchmarkSolidCurrentPos x = (table2Params.xEp - x) * benchmarkReactionVolPos := rfl
theorem benchmarkSolidPotentialNeg_def (x : ℝ) :
    benchmarkSolidPotentialNeg x =
      (table2Params.xEn - x) ^ 2 / (2 * table2Params.condSolidNeg) * benchmarkReactionVolNeg := rfl
theorem benchmarkSolidPotentialPos_def (x : ℝ) :
    benchmarkSolidPotentialPos x = table2Params.ocpPos +
      (x - table2Params.xEp) ^ 2 / (2 * table2Params.condSolidPos) * benchmarkReactionVolPos := rfl
theorem benchmarkIonicCurrentNeg_def (x : ℝ) :
    benchmarkIonicCurrentNeg x =
      (x - table2Params.xCn) * (rate5C / (table2Params.area * table2Params.lenNeg)) := rfl
theorem benchmarkIonicCurrentSep_def (x : ℝ) :
    benchmarkIonicCurrentSep x = rate5C / table2Params.area := rfl
theorem benchmarkIonicCurrentPos_def (x : ℝ) :
    benchmarkIonicCurrentPos x =
      (table2Params.xCp - x) * (rate5C / (table2Params.area * table2Params.lenPos)) := rfl

private lemma table2Params_elecConc_subdomains_pos :
    (∀ x ∈ table2Params.omegaNeg, 0 < table2Params.elecConcNegProfile rate5C x) ∧
      (∀ x ∈ table2Params.omegaSep, 0 < table2Params.elecConcSepProfile rate5C x) ∧
      (∀ x ∈ table2Params.omegaPos, 0 < table2Params.elecConcPosProfile rate5C x) := by
  have hall_pos : ∀ x ∈ table2Params.omegaCell, 0 < table2Params.elecConcProfile rate5C x := by
    simpa only [scenarioOneParams_def] using scenarioOneParams_elecConcProfile_rate5C_pos
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← table2Params.elecConcProfile_eq_neg_of_mem_omegaNeg rate5C hx]
    exact hall_pos x ⟨(CellParams.mem_omegaNeg.mp hx).1,
      (CellParams.mem_omegaNeg.mp hx).2.trans
        (table2Params.xEn_lt_xEp.trans table2Params.xEp_lt_xCp).le⟩
  · rw [← table2Params.elecConcProfile_eq_sep_of_mem_omegaSep rate5C hx]
    exact hall_pos x ⟨table2Params.xCn_lt_xEn.le.trans (CellParams.mem_omegaSep.mp hx).1,
      (CellParams.mem_omegaSep.mp hx).2.trans table2Params.xEp_lt_xCp.le⟩
  · rw [← table2Params.elecConcProfile_eq_pos_of_mem_omegaPos rate5C hx]
    exact hall_pos x ⟨(table2Params.xCn_lt_xEn.trans table2Params.xEn_lt_xEp).le.trans
        (CellParams.mem_omegaPos.mp hx).1,
      (CellParams.mem_omegaPos.mp hx).2⟩

private lemma benchmark_elecConc_contDiff :
    ContDiff ℝ ∞ (table2Params.elecConcNegProfile rate5C) ∧
      ContDiff ℝ ∞ (table2Params.elecConcSepProfile rate5C) ∧
      ContDiff ℝ ∞ (table2Params.elecConcPosProfile rate5C) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrew : table2Params.elecConcNegProfile rate5C = fun x ↦
        table2Params.collectorElecNeg rate5C - table2Params.molarFluxFactor rate5C *
          ((x - table2Params.xCn) ^ 2 / (2 * table2Params.diffElecNeg * table2Params.lenNeg)) := by
      ext x; exact table2Params.elecConcNegProfile_def rate5C x
    rw [hrew]; fun_prop
  · have hrew : table2Params.elecConcSepProfile rate5C = fun x ↦
        table2Params.avgElecSep rate5C - table2Params.molarFluxFactor rate5C *
          ((x - table2Params.xMidSep) / table2Params.diffElecSep) := by
      ext x; exact table2Params.elecConcSepProfile_def rate5C x
    rw [hrew]; fun_prop
  · have hrew : table2Params.elecConcPosProfile rate5C = fun x ↦
        table2Params.collectorElecPos rate5C + table2Params.molarFluxFactor rate5C *
          ((x - table2Params.xCp) ^ 2 / (2 * table2Params.lenPos * table2Params.diffElecPos)) := by
      ext x; exact table2Params.elecConcPosProfile_def rate5C x
    rw [hrew]; fun_prop

private lemma benchmark_elecPotential_contDiffOn :
    ContDiffOn ℝ ∞ benchmarkElecPotentialNeg table2Params.omegaNeg ∧
      ContDiffOn ℝ ∞ benchmarkElecPotentialSep table2Params.omegaSep ∧
      ContDiffOn ℝ ∞ benchmarkElecPotentialPos table2Params.omegaPos := by
  obtain ⟨hc_en_pos, hc_es_pos, hc_ep_pos⟩ := table2Params_elecConc_subdomains_pos
  obtain ⟨hc_en_sm, hc_es_sm, hc_ep_sm⟩ := benchmark_elecConc_contDiff
  have hc_cn : 0 < table2Params.elecConcNegProfile rate5C table2Params.xCn :=
    hc_en_pos table2Params.xCn ⟨le_rfl, table2Params.xCn_lt_xEn.le⟩
  have hc_es_en : 0 < table2Params.elecConcSepProfile rate5C table2Params.xEn :=
    hc_es_pos table2Params.xEn ⟨le_rfl, table2Params.xEn_lt_xEp.le⟩
  have hc_cp : 0 < table2Params.elecConcPosProfile rate5C table2Params.xCp :=
    hc_ep_pos table2Params.xCp ⟨table2Params.xEp_lt_xCp.le, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold benchmarkElecPotentialNeg
    refine ContDiffOn.sub (by fun_prop) (contDiffOn_const.mul ?_)
    exact (hc_en_sm.contDiffOn.div_const _).log fun x hx ↦ (div_pos (hc_en_pos x hx) hc_cn).ne'
  · unfold benchmarkElecPotentialSep
    refine ContDiffOn.sub (by fun_prop) (contDiffOn_const.mul ?_)
    exact (hc_es_sm.contDiffOn.div_const _).log fun x hx ↦ (div_pos (hc_es_pos x hx) hc_es_en).ne'
  · unfold benchmarkElecPotentialPos
    refine ContDiffOn.add (by fun_prop) (contDiffOn_const.mul ?_)
    exact (contDiffOn_const.div hc_ep_sm.contDiffOn fun x hx ↦ (hc_ep_pos x hx).ne').log
      fun x hx ↦ (div_pos hc_cp (hc_ep_pos x hx)).ne'

/-- Spatial derivative $\partial_x c_{en}(x)$ of the anode quasi-steady concentration profile on
`table2Params` at `rate5C`. -/
noncomputable def benchmarkElecConcGradNeg (x : ℝ) : ℝ :=
  -table2Params.molarFluxFactor rate5C *
    ((x - table2Params.xCn) / (table2Params.diffElecNeg * table2Params.lenNeg))

/-- Spatial derivative $\partial_x c_{es}(x)$ of the separator quasi-steady concentration profile
on `table2Params` at `rate5C`. -/
noncomputable def benchmarkElecConcGradSep : ℝ → ℝ :=
  fun _ ↦ -table2Params.molarFluxFactor rate5C / table2Params.diffElecSep

/-- Spatial derivative $\partial_x c_{ep}(x)$ of the cathode quasi-steady concentration profile on
`table2Params` at `rate5C`. -/
noncomputable def benchmarkElecConcGradPos (x : ℝ) : ℝ :=
  table2Params.molarFluxFactor rate5C *
    ((x - table2Params.xCp) / (table2Params.lenPos * table2Params.diffElecPos))

theorem benchmarkElecConcGradNeg_def (x : ℝ) :
    benchmarkElecConcGradNeg x = -table2Params.molarFluxFactor rate5C *
      ((x - table2Params.xCn) / (table2Params.diffElecNeg * table2Params.lenNeg)) := rfl
theorem benchmarkElecConcGradSep_def (x : ℝ) :
    benchmarkElecConcGradSep x =
      -table2Params.molarFluxFactor rate5C / table2Params.diffElecSep := rfl
theorem benchmarkElecConcGradPos_def (x : ℝ) :
    benchmarkElecConcGradPos x = table2Params.molarFluxFactor rate5C *
      ((x - table2Params.xCp) / (table2Params.lenPos * table2Params.diffElecPos)) := rfl

private lemma benchmark_solid_collector_potentials :
    benchmarkSolidPotentialNeg table2Params.xCn =
        benchmarkSolidPotentialNeg table2Params.xEn +
          table2Params.condSolidNeg⁻¹ *
            ∫ s in table2Params.xCn..table2Params.xEn,
              (s - table2Params.xCn) * benchmarkReactionVolNeg ∧
      benchmarkSolidPotentialPos table2Params.xCp =
        benchmarkSolidPotentialPos table2Params.xEp +
          table2Params.condSolidPos⁻¹ *
            ∫ s in table2Params.xEp..table2Params.xCp,
              (table2Params.xCp - s) * benchmarkReactionVolPos := by
  have hσn : table2Params.condSolidNeg ≠ 0 :=
    (CellParams.IsPhysical.condSolidNeg_pos (P := table2Params)).ne'
  have hσp : table2Params.condSolidPos ≠ 0 :=
    (CellParams.IsPhysical.condSolidPos_pos (P := table2Params)).ne'
  refine ⟨?_, ?_⟩
  · refine collector_potential_neg_eq table2Params.xCn_lt_xEn.le hσn
      (dφ_n := fun x ↦ -((table2Params.xEn - x) * benchmarkReactionVolNeg) /
        table2Params.condSolidNeg)
      (i_n := benchmarkSolidCurrentNeg) (jBV_n := fun _ ↦ benchmarkReactionVolNeg)
      (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x _ ↦ ?_) continuousOn_const ?_
    · unfold benchmarkSolidPotentialNeg
      exact (((((hasDerivAt_id' x).const_sub table2Params.xEn).pow 2).div_const
        (2 * table2Params.condSolidNeg)).mul_const benchmarkReactionVolNeg).congr_deriv
        (by field_simp [hσn]; ring)
    · rw [benchmarkSolidCurrentNeg_def]; field_simp [hσn]
    · unfold benchmarkSolidCurrentNeg
      exact (((hasDerivAt_id' x).const_sub table2Params.xEn).mul_const
        benchmarkReactionVolNeg).congr_deriv (by ring)
    · rw [benchmarkSolidCurrentNeg_def, sub_self, zero_mul]
  · refine collector_potential_pos_eq table2Params.xEp_lt_xCp.le hσp
      (dφ_p := fun x ↦ -((table2Params.xEp - x) * benchmarkReactionVolPos) /
        table2Params.condSolidPos)
      (i_p := benchmarkSolidCurrentPos) (jBV_p := fun _ ↦ benchmarkReactionVolPos)
      (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x _ ↦ ?_) continuousOn_const ?_
    · unfold benchmarkSolidPotentialPos
      have hd := ((((hasDerivAt_id' x).sub_const table2Params.xEp).pow 2).div_const
        (2 * table2Params.condSolidPos)).mul_const benchmarkReactionVolPos
      exact (hd.const_add table2Params.ocpPos).congr_deriv (by field_simp [hσp]; ring)
    · rw [benchmarkSolidCurrentPos_def]; field_simp [hσp]
    · unfold benchmarkSolidCurrentPos
      exact (((hasDerivAt_id' x).const_sub table2Params.xEp).mul_const
        benchmarkReactionVolPos).congr_deriv (by ring)
    · rw [benchmarkSolidCurrentPos_def, sub_self, zero_mul]

private lemma benchmark_collector_potential_diff :
    benchmarkElecPotentialSep table2Params.xEn = benchmarkElecPotentialNeg table2Params.xEn ∧
      benchmarkElecPotentialPos table2Params.xEp = benchmarkElecPotentialSep table2Params.xEp ∧
      benchmarkSolidPotentialPos table2Params.xCp - benchmarkSolidPotentialNeg table2Params.xCn =
        table2Params.ocpPos +
          overpotential (trapezoidalAvg benchmarkSolidPotentialPos
              table2Params.xEp table2Params.xCp)
            (trapezoidalAvg benchmarkElecPotentialPos table2Params.xEp table2Params.xCp)
            table2Params.ocpPos -
          table2Params.ocpNeg -
          overpotential (trapezoidalAvg benchmarkSolidPotentialNeg
              table2Params.xCn table2Params.xEn)
            (trapezoidalAvg benchmarkElecPotentialNeg table2Params.xCn table2Params.xEn)
            table2Params.ocpNeg -
          table2Params.internalResistance * rate5C -
          concPotentialDrop table2Params.transference table2Params.invThermalPotential
            (table2Params.elecConcNegProfile rate5C table2Params.xCn)
            (table2Params.elecConcSepProfile rate5C table2Params.xEn)
            (table2Params.elecConcSepProfile rate5C table2Params.xEp)
            (table2Params.elecConcPosProfile rate5C table2Params.xCp) := by
  obtain ⟨hc_en_pos, hc_es_pos, hc_ep_pos⟩ := table2Params_elecConc_subdomains_pos
  have hc_cn : 0 < table2Params.elecConcNegProfile rate5C table2Params.xCn :=
    hc_en_pos table2Params.xCn ⟨le_rfl, table2Params.xCn_lt_xEn.le⟩
  have hc_es_en : 0 < table2Params.elecConcSepProfile rate5C table2Params.xEn :=
    hc_es_pos table2Params.xEn ⟨le_rfl, table2Params.xEn_lt_xEp.le⟩
  have hc_es_ep : 0 < table2Params.elecConcSepProfile rate5C table2Params.xEp :=
    hc_es_pos table2Params.xEp ⟨table2Params.xEn_lt_xEp.le, le_rfl⟩
  have hc_cp : 0 < table2Params.elecConcPosProfile rate5C table2Params.xCp :=
    hc_ep_pos table2Params.xCp ⟨table2Params.xEp_lt_xCp.le, le_rfl⟩
  have hA : table2Params.area ≠ 0 := (CellParams.IsPhysical.area_pos (P := table2Params)).ne'
  have hLn : table2Params.lenNeg ≠ 0 := (CellParams.IsPhysical.lenNeg_pos (P := table2Params)).ne'
  have hLp : table2Params.lenPos ≠ 0 := (CellParams.IsPhysical.lenPos_pos (P := table2Params)).ne'
  have hσn : table2Params.condSolidNeg ≠ 0 :=
    (CellParams.IsPhysical.condSolidNeg_pos (P := table2Params)).ne'
  have hσp : table2Params.condSolidPos ≠ 0 :=
    (CellParams.IsPhysical.condSolidPos_pos (P := table2Params)).ne'
  have hcont_sep_en : benchmarkElecPotentialSep table2Params.xEn =
      benchmarkElecPotentialNeg table2Params.xEn := by
    unfold benchmarkElecPotentialSep
    rw [sub_self, zero_mul, div_self hc_es_en.ne', Real.log_one, mul_zero, sub_zero, sub_zero]
  have hcont_pos_ep : benchmarkElecPotentialPos table2Params.xEp =
      benchmarkElecPotentialSep table2Params.xEp := by
    unfold benchmarkElecPotentialPos; ring
  have hIn : rate5C = table2Params.area * table2Params.lenNeg * benchmarkReactionVolNeg := by
    rw [benchmarkReactionVolNeg_def]; field_simp [hA, hLn]
  have hIp : rate5C = -table2Params.area * table2Params.lenPos * benchmarkReactionVolPos := by
    rw [benchmarkReactionVolPos_def]; field_simp [hA, hLp]
  have hφ_n_avg : trapezoidalAvg benchmarkSolidPotentialNeg table2Params.xCn table2Params.xEn =
      benchmarkSolidPotentialNeg table2Params.xCn -
        table2Params.lenNeg / (4 * table2Params.area * table2Params.condSolidNeg) * rate5C :=
    average_potential_anode_eq table2Params.xCn_lt_xEn.le table2Params.xEn_sub_xCn hA hσn hIn
      ((electronic_potential_neg_quadratic_iff table2Params.xCn_lt_xEn.le hσn
        (φ_n := benchmarkSolidPotentialNeg) (jBV_n := benchmarkReactionVolNeg)).mpr fun x _ ↦ by
          simp only [benchmarkSolidPotentialNeg_def]; ring)
  have hφ_p_avg : trapezoidalAvg benchmarkSolidPotentialPos table2Params.xEp table2Params.xCp =
      benchmarkSolidPotentialPos table2Params.xCp +
        table2Params.lenPos / (4 * table2Params.area * table2Params.condSolidPos) * rate5C :=
    average_potential_cathode_eq table2Params.xEp_lt_xCp.le table2Params.xCp_sub_xEp hA hσp hIp
      ((electronic_potential_pos_quadratic_iff table2Params.xEp_lt_xCp.le hσp
        (φ_p := benchmarkSolidPotentialPos) (jBV_p := benchmarkReactionVolPos)).mpr fun x _ ↦ by
          simp only [benchmarkSolidPotentialPos_def]; ring)
  have hconc_en : table2Params.elecConcNegProfile rate5C table2Params.xEn =
      table2Params.elecConcSepProfile rate5C table2Params.xEn := by
    rw [table2Params.elecConcNegProfile_xEn, table2Params.elecConcSepProfile_xEn]
  have hconc_ep : table2Params.elecConcPosProfile rate5C table2Params.xEp =
      table2Params.elecConcSepProfile rate5C table2Params.xEp := by
    rw [table2Params.elecConcPosProfile_xEp, table2Params.elecConcSepProfile_xEp]
  have hΔ_en : trapezoidalAvg benchmarkElecPotentialNeg table2Params.xCn table2Params.xEn -
      benchmarkElecPotentialSep table2Params.xEn =
        table2Params.lenNeg / 4 * (rate5C / (table2Params.area * table2Params.condElecNeg)) +
          (2 * table2Params.transference - 1) / (2 * table2Params.invThermalPotential) *
            Real.log (table2Params.elecConcSepProfile rate5C table2Params.xEn /
              table2Params.elecConcNegProfile rate5C table2Params.xCn) := by
    rw [hcont_sep_en, ← hconc_en, trapezoidalAvg_def]
    unfold benchmarkElecPotentialNeg
    have hsq : -(table2Params.xEn - table2Params.xCn) ^ 2 / (2 * table2Params.lenNeg) =
        -(table2Params.lenNeg / 2) := by rw [table2Params.xEn_sub_xCn]; field_simp [hLn]
    rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_mul, div_self hc_cn.ne',
      Real.log_one, mul_zero, sub_zero, zero_add, hsq]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hΔ_es : benchmarkElecPotentialSep table2Params.xEp -
      benchmarkElecPotentialSep table2Params.xEn =
        -(table2Params.lenSep / (table2Params.area * table2Params.condElecSep)) * rate5C -
          (2 * table2Params.transference - 1) / table2Params.invThermalPotential *
            Real.log (table2Params.elecConcSepProfile rate5C table2Params.xEp /
              table2Params.elecConcSepProfile rate5C table2Params.xEn) := by
    rw [hcont_sep_en]; unfold benchmarkElecPotentialSep; rw [table2Params.xEp_sub_xEn]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hΔ_ep : trapezoidalAvg benchmarkElecPotentialPos table2Params.xEp table2Params.xCp -
      benchmarkElecPotentialSep table2Params.xEp =
        -(table2Params.lenPos / 4) * (rate5C / (table2Params.area * table2Params.condElecPos)) -
          (2 * table2Params.transference - 1) / (2 * table2Params.invThermalPotential) *
            Real.log (table2Params.elecConcPosProfile rate5C table2Params.xCp /
              table2Params.elecConcSepProfile rate5C table2Params.xEp) := by
    rw [← hcont_pos_ep, ← hconc_ep, trapezoidalAvg_def]
    have hcp_val : benchmarkElecPotentialPos table2Params.xCp =
        benchmarkElecPotentialPos table2Params.xEp -
          (table2Params.xEp - table2Params.xCp) ^ 2 / (2 * table2Params.lenPos) *
            (rate5C / (table2Params.area * table2Params.condElecPos)) -
          (2 * table2Params.transference - 1) / table2Params.invThermalPotential *
            Real.log (table2Params.elecConcPosProfile rate5C table2Params.xCp /
              table2Params.elecConcPosProfile rate5C table2Params.xEp) := by
      rw [hcont_pos_ep]; unfold benchmarkElecPotentialPos
      rw [sub_self, zero_pow two_ne_zero, zero_div, zero_mul, div_self hc_cp.ne', Real.log_one,
        mul_zero, add_zero, add_zero]
    have hsq : (table2Params.xEp - table2Params.xCp) ^ 2 / (2 * table2Params.lenPos) =
        table2Params.lenPos / 2 := by
      rw [(show table2Params.xEp - table2Params.xCp = -table2Params.lenPos by
        linarith [table2Params.xCp_sub_xEp])]
      field_simp [hLp]
    rw [hcp_val, hsq]; simp only [div_eq_mul_inv, mul_inv]; ring
  exact ⟨hcont_sep_en, hcont_pos_ep,
    table2Params.collector_potential_diff_eq hφ_n_avg hφ_p_avg rfl rfl hΔ_en hΔ_ep hΔ_es
      hc_cn hc_es_en hc_es_ep hc_cp⟩

private lemma benchmark_spatial_nonconst :
    benchmarkSolidCurrentNeg table2Params.xCn ≠ benchmarkSolidCurrentNeg table2Params.xEn ∧
      benchmarkSolidPotentialNeg table2Params.xCn ≠ benchmarkSolidPotentialNeg table2Params.xEn ∧
      benchmarkSolidPotentialPos table2Params.xEp ≠ benchmarkSolidPotentialPos table2Params.xCp ∧
      table2Params.elecConcNegProfile rate5C table2Params.xCn ≠
        table2Params.elecConcNegProfile rate5C table2Params.xEn ∧
      table2Params.elecConcSepProfile rate5C table2Params.xEn ≠
        table2Params.elecConcSepProfile rate5C table2Params.xEp ∧
      table2Params.elecConcPosProfile rate5C table2Params.xEp ≠
        table2Params.elecConcPosProfile rate5C table2Params.xCp := by
  have hC_pos : 0 < table2Params.molarFluxFactor rate5C := by
    rw [CellParams.molarFluxFactor_def]
    exact mul_pos (div_pos table2Params.one_sub_transference_pos
      (mul_pos CellParams.IsPhysical.area_pos CellParams.IsPhysical.faraday_pos)) rate5C_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [benchmarkSolidCurrentNeg_def, benchmarkSolidCurrentNeg_def, benchmarkReactionVolNeg_def,
      CellParams.xEn_def, rate5C_def, table2Params_def]; norm_num
  · rw [benchmarkSolidPotentialNeg_def, benchmarkSolidPotentialNeg_def, benchmarkReactionVolNeg_def,
      CellParams.xEn_def, rate5C_def, table2Params_def]; norm_num
  · rw [benchmarkSolidPotentialPos_def, benchmarkSolidPotentialPos_def, benchmarkReactionVolPos_def,
      CellParams.xCp_def, CellParams.xEp_def, CellParams.xEn_def, rate5C_def, table2Params_def]
    norm_num
  · rw [CellParams.elecConcNegProfile_def, CellParams.elecConcNegProfile_def, sub_self,
      table2Params.xEn_sub_xCn]
    intro heq
    have hpos : 0 < table2Params.molarFluxFactor rate5C *
        (table2Params.lenNeg ^ 2 / (2 * table2Params.diffElecNeg * table2Params.lenNeg)) :=
      mul_pos hC_pos (div_pos (sq_pos_of_pos CellParams.IsPhysical.lenNeg_pos)
        (mul_pos (mul_pos zero_lt_two CellParams.IsPhysical.diffElecNeg_pos)
          CellParams.IsPhysical.lenNeg_pos))
    have hzero : 0 ^ 2 / (2 * table2Params.diffElecNeg * table2Params.lenNeg) = 0 := by norm_num
    rw [hzero, mul_zero, sub_zero] at heq; linarith
  · rw [CellParams.elecConcSepProfile_def, CellParams.elecConcSepProfile_def]
    intro heq
    have hpos : 0 < table2Params.molarFluxFactor rate5C *
        (table2Params.lenSep / table2Params.diffElecSep) :=
      mul_pos hC_pos
        (div_pos CellParams.IsPhysical.lenSep_pos CellParams.IsPhysical.diffElecSep_pos)
    have hsub : (table2Params.xEp - table2Params.xMidSep) / table2Params.diffElecSep -
        (table2Params.xEn - table2Params.xMidSep) / table2Params.diffElecSep =
          table2Params.lenSep / table2Params.diffElecSep := by
      rw [← sub_div]; congr 1; linarith [table2Params.xEp_sub_xEn]
    have hmul0 : table2Params.molarFluxFactor rate5C *
        (table2Params.lenSep / table2Params.diffElecSep) = 0 := by rw [← hsub, mul_sub]; linarith
    exact hpos.ne' hmul0
  · rw [CellParams.elecConcPosProfile_def, CellParams.elecConcPosProfile_def, sub_self,
      (show table2Params.xEp - table2Params.xCp = -table2Params.lenPos by
        linarith [table2Params.xCp_sub_xEp])]
    intro heq
    have hpos : 0 < table2Params.molarFluxFactor rate5C *
        ((-table2Params.lenPos) ^ 2 / (2 * table2Params.lenPos * table2Params.diffElecPos)) :=
      mul_pos hC_pos (div_pos
        (by rw [neg_sq]; exact sq_pos_of_pos CellParams.IsPhysical.lenPos_pos)
        (mul_pos (mul_pos zero_lt_two CellParams.IsPhysical.lenPos_pos)
          CellParams.IsPhysical.diffElecPos_pos))
    have hzero : 0 ^ 2 / (2 * table2Params.lenPos * table2Params.diffElecPos) = 0 := by norm_num
    rw [hzero, mul_zero, add_zero] at heq; linarith

/-- Joint non-vacuity witness on `table2Params` at the physically admissible $5\mathrm{C}$ discharge
current `rate5C`: the concrete spatially varying $C^\infty$ current densities, solid and
electrolyte potentials, and quasi-steady electrolyte concentration profiles are genuinely
non-constant on their subdomains, strictly positive across the cell, and simultaneously satisfy the
current/potential ODEs, the full $3$-subdomain electrolyte diffusion BVP, the collector-potential
integral identities, and `CellParams.collector_potential_diff_eq`. -/
theorem table2Params_smooth_p2d_nonvacuity :
    ContDiff ℝ ∞ benchmarkSolidCurrentNeg ∧
      ContDiff ℝ ∞ benchmarkSolidCurrentPos ∧
      ContDiff ℝ ∞ benchmarkSolidPotentialNeg ∧
      ContDiff ℝ ∞ benchmarkSolidPotentialPos ∧
      ContDiff ℝ ∞ (table2Params.elecConcNegProfile rate5C) ∧
      ContDiff ℝ ∞ (table2Params.elecConcSepProfile rate5C) ∧
      ContDiff ℝ ∞ (table2Params.elecConcPosProfile rate5C) ∧
      ContDiffOn ℝ ∞ benchmarkElecPotentialNeg table2Params.omegaNeg ∧
      ContDiffOn ℝ ∞ benchmarkElecPotentialSep table2Params.omegaSep ∧
      ContDiffOn ℝ ∞ benchmarkElecPotentialPos table2Params.omegaPos ∧
      (benchmarkSolidCurrentNeg table2Params.xCn ≠ benchmarkSolidCurrentNeg table2Params.xEn ∧
        benchmarkSolidPotentialNeg table2Params.xCn ≠
          benchmarkSolidPotentialNeg table2Params.xEn ∧
        benchmarkSolidPotentialPos table2Params.xEp ≠
          benchmarkSolidPotentialPos table2Params.xCp ∧
        table2Params.elecConcNegProfile rate5C table2Params.xCn ≠
          table2Params.elecConcNegProfile rate5C table2Params.xEn ∧
        table2Params.elecConcSepProfile rate5C table2Params.xEn ≠
          table2Params.elecConcSepProfile rate5C table2Params.xEp ∧
        table2Params.elecConcPosProfile rate5C table2Params.xEp ≠
          table2Params.elecConcPosProfile rate5C table2Params.xCp) ∧
      ((∀ x ∈ table2Params.omegaNeg, 0 < table2Params.elecConcNegProfile rate5C x) ∧
        (∀ x ∈ table2Params.omegaSep, 0 < table2Params.elecConcSepProfile rate5C x) ∧
        (∀ x ∈ table2Params.omegaPos, 0 < table2Params.elecConcPosProfile rate5C x)) ∧
      ((∀ x ∈ table2Params.omegaNeg,
          HasDerivWithinAt (table2Params.elecConcNegProfile rate5C)
            (benchmarkElecConcGradNeg x) table2Params.omegaNeg x) ∧
        (∀ x ∈ table2Params.omegaSep,
          HasDerivWithinAt (table2Params.elecConcSepProfile rate5C)
            (benchmarkElecConcGradSep x) table2Params.omegaSep x) ∧
        (∀ x ∈ table2Params.omegaPos,
          HasDerivWithinAt (table2Params.elecConcPosProfile rate5C)
            (benchmarkElecConcGradPos x) table2Params.omegaPos x) ∧
        (∀ x ∈ table2Params.omegaNeg,
          HasDerivWithinAt (fun s ↦ table2Params.diffElecNeg * benchmarkElecConcGradNeg s)
            (-((1 - table2Params.transference) /
              (table2Params.area * table2Params.faraday * table2Params.lenNeg) * rate5C))
            table2Params.omegaNeg x) ∧
        (∀ x ∈ table2Params.omegaPos,
          HasDerivWithinAt (fun s ↦ table2Params.diffElecPos * benchmarkElecConcGradPos s)
            ((1 - table2Params.transference) /
              (table2Params.area * table2Params.faraday * table2Params.lenPos) * rate5C)
            table2Params.omegaPos x) ∧
        (∀ x ∈ table2Params.omegaSep,
          HasDerivWithinAt (fun s ↦ table2Params.diffElecSep * benchmarkElecConcGradSep s)
            0 table2Params.omegaSep x) ∧
        benchmarkElecConcGradNeg table2Params.xCn = 0 ∧
        benchmarkElecConcGradPos table2Params.xCp = 0 ∧
        table2Params.diffElecNeg * benchmarkElecConcGradNeg table2Params.xEn =
          table2Params.diffElecSep * benchmarkElecConcGradSep table2Params.xEn ∧
        table2Params.elecConcNegProfile rate5C table2Params.xEn =
          table2Params.elecConcSepProfile rate5C table2Params.xEn ∧
        table2Params.elecConcPosProfile rate5C table2Params.xEp =
          table2Params.elecConcSepProfile rate5C table2Params.xEp ∧
        table2Params.porosityNeg * table2Params.lenNeg *
            intervalAvg (table2Params.elecConcNegProfile rate5C)
              table2Params.xCn table2Params.xEn +
          table2Params.porositySep * table2Params.lenSep *
            intervalAvg (table2Params.elecConcSepProfile rate5C)
              table2Params.xEn table2Params.xEp +
          table2Params.porosityPos * table2Params.lenPos *
            intervalAvg (table2Params.elecConcPosProfile rate5C)
              table2Params.xEp table2Params.xCp =
          table2Params.initialElectrolyteMass) ∧
      (benchmarkSolidPotentialNeg table2Params.xCn =
          benchmarkSolidPotentialNeg table2Params.xEn +
            table2Params.condSolidNeg⁻¹ *
              ∫ s in table2Params.xCn..table2Params.xEn,
                (s - table2Params.xCn) * benchmarkReactionVolNeg ∧
        benchmarkSolidPotentialPos table2Params.xCp =
          benchmarkSolidPotentialPos table2Params.xEp +
            table2Params.condSolidPos⁻¹ *
              ∫ s in table2Params.xEp..table2Params.xCp,
                (table2Params.xCp - s) * benchmarkReactionVolPos) ∧
      (benchmarkElecPotentialSep table2Params.xEn = benchmarkElecPotentialNeg table2Params.xEn ∧
        benchmarkElecPotentialPos table2Params.xEp = benchmarkElecPotentialSep table2Params.xEp ∧
        benchmarkSolidPotentialPos table2Params.xCp - benchmarkSolidPotentialNeg table2Params.xCn =
          table2Params.ocpPos +
            overpotential (trapezoidalAvg benchmarkSolidPotentialPos
                table2Params.xEp table2Params.xCp)
              (trapezoidalAvg benchmarkElecPotentialPos table2Params.xEp table2Params.xCp)
              table2Params.ocpPos -
            table2Params.ocpNeg -
            overpotential (trapezoidalAvg benchmarkSolidPotentialNeg
                table2Params.xCn table2Params.xEn)
              (trapezoidalAvg benchmarkElecPotentialNeg table2Params.xCn table2Params.xEn)
              table2Params.ocpNeg -
            table2Params.internalResistance * rate5C -
            concPotentialDrop table2Params.transference table2Params.invThermalPotential
              (table2Params.elecConcNegProfile rate5C table2Params.xCn)
              (table2Params.elecConcSepProfile rate5C table2Params.xEn)
              (table2Params.elecConcSepProfile rate5C table2Params.xEp)
              (table2Params.elecConcPosProfile rate5C table2Params.xCp)) := by
  obtain ⟨hc_en_sm, hc_es_sm, hc_ep_sm⟩ := benchmark_elecConc_contDiff
  obtain ⟨hφ_en_sm, hφ_es_sm, hφ_ep_sm⟩ := benchmark_elecPotential_contDiffOn
  exact ⟨by unfold benchmarkSolidCurrentNeg; fun_prop,
    by unfold benchmarkSolidCurrentPos; fun_prop,
    by unfold benchmarkSolidPotentialNeg; fun_prop,
    by unfold benchmarkSolidPotentialPos; fun_prop,
    hc_en_sm, hc_es_sm, hc_ep_sm,
    hφ_en_sm, hφ_es_sm, hφ_ep_sm,
    benchmark_spatial_nonconst,
    table2Params_elecConc_subdomains_pos,
    (table2Params.elecConc_steady_bvp_iff rate5C (dc_en := benchmarkElecConcGradNeg)
      (dc_es := benchmarkElecConcGradSep) (dc_ep := benchmarkElecConcGradPos)).mpr
      ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩,
    benchmark_solid_collector_potentials,
    benchmark_collector_potential_diff⟩

/-! ### 4. Consolidated Source-Discrepancy Witnesses on Genuine Physical Carriers -/

/-- Endpoint non-bijectivity of the asymmetric $b$-hyperbolic sine: both $\beta = 0$ and $\beta = 1$
belong to $[0, 1]$, yet neither $x \mapsto \mathrm{bsinh}(x, 0)$ nor
$x \mapsto \mathrm{bsinh}(x, 1)$ is bijective from $\mathbb{R}$ onto $\mathbb{R}$. -/
theorem erratum1_bsinh_endpoint_nonbijective :
    (0 : ℝ) ∈ Set.Icc 0 1 ∧
      (1 : ℝ) ∈ Set.Icc 0 1 ∧
      ¬ Function.Bijective (fun x : ℝ ↦ Real.bsinh x 0) ∧
      ¬ Function.Bijective (fun x : ℝ ↦ Real.bsinh x 1) :=
  ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
    fun h ↦ Real.not_surjective_bsinh_zero h.2,
    fun h ↦ Real.not_surjective_bsinh_one h.2⟩

/-- Physically admissible cell parameter tuple identical to `table2Params` in every dimension,
diffusivity, conductivity, porosity, Faraday constant, and concentration, with asymmetric charge
transfer coefficients $(\alpha_n, \alpha_p) = (2/5, 3/5) \in (0, 1)^2$. -/
noncomputable def table2AsymmetricParams : CellParams :=
  { table2Params with alphaNeg := 2 / 5, alphaPos := 3 / 5 }

/-- Explicit record definition of `table2AsymmetricParams`. -/
theorem table2AsymmetricParams_def :
    table2AsymmetricParams = { table2Params with alphaNeg := 2 / 5, alphaPos := 3 / 5 } :=
  rfl

/-- Physical admissibility of `table2AsymmetricParams`. -/
instance instIsPhysicalTable2AsymmetricParams : table2AsymmetricParams.IsPhysical := by
  constructor <;> norm_num [table2AsymmetricParams_def, table2Params_def]

/-- Simultaneous genuine-carrier discrepancy witness on `table2AsymmetricParams` at interior
reference concentrations $(c_n = 25000, c_p = 15000, c_e = 1000)$ and nonzero $5\mathrm{C}$
current `rate5C`: (1) the exact Butler–Volmer overpotential difference with cathode parameter
$1 - \alpha_p$ differs strictly from the unflipped $\alpha_p$ expression, and (2) the anode
exchange amplitude `iotaNeg 25000 1000` differs strictly from $2 A L_n j^0_{en}(25000, 1000)$. -/
theorem erratum2_table2Asymmetric_overpotential_and_iota_discrepancy :
    2 / table2AsymmetricParams.invThermalPotential *
        (Real.argBsinh (rate5C / table2AsymmetricParams.iotaNeg 25000 1000)
            table2AsymmetricParams.alphaNeg +
          Real.argBsinh (rate5C / table2AsymmetricParams.iotaPos 15000 1000)
            (1 - table2AsymmetricParams.alphaPos)) ≠
      2 / table2AsymmetricParams.invThermalPotential *
        (Real.argBsinh (rate5C / table2AsymmetricParams.iotaNeg 25000 1000)
            table2AsymmetricParams.alphaNeg +
          Real.argBsinh (rate5C / table2AsymmetricParams.iotaPos 15000 1000)
            table2AsymmetricParams.alphaPos) ∧
      table2AsymmetricParams.iotaNeg 25000 1000 ≠
        2 * table2AsymmetricParams.area * table2AsymmetricParams.lenNeg *
          exchangeCurrentVol table2AsymmetricParams.activeAreaNeg
            table2AsymmetricParams.faraday table2AsymmetricParams.rateNeg
            table2AsymmetricParams.alphaNeg table2AsymmetricParams.maxConcNeg 25000 1000 := by
  have hιp : 0 < table2AsymmetricParams.iotaPos 15000 1000 :=
    table2AsymmetricParams.iotaPos_pos (by norm_num)
      (by rw [table2AsymmetricParams_def, table2Params_def]; norm_num) (by norm_num)
  refine ⟨overpotential_diff_ne_unflipped_argBsinh
      (CellParams.IsPhysical.invThermalPotential_pos (P := table2AsymmetricParams)).ne'
      hιp.ne'
      ⟨CellParams.IsPhysical.alphaPos_pos, CellParams.IsPhysical.alphaPos_lt_one⟩
      (by rw [table2AsymmetricParams_def]; norm_num) rate5C_pos.ne',
    table2AsymmetricParams.iotaNeg_ne_two_mul_exchangeCurrentVol
      (by rw [table2AsymmetricParams_def]; norm_num)
      (by norm_num)
      (by rw [table2AsymmetricParams_def, table2Params_def]; norm_num)
      (by norm_num) (by norm_num)⟩

/-- Genuine-carrier monotonicity and root characterization for collector electrolyte concentrations
on `table2Params`: `collectorElecNeg` is strictly increasing (hence not antitone, nonzero for all
$I \ge 0$, and zero at `diffusionLimitNeg`), while `collectorElecPos` is strictly decreasing (hence
not monotone and zero at `diffusionLimitPos`). -/
theorem erratum3_table2_collector_monotonicity_and_roots :
    StrictMono table2Params.collectorElecNeg ∧
      ¬ Antitone table2Params.collectorElecNeg ∧
      (∀ I ≥ 0, table2Params.collectorElecNeg I ≠ 0) ∧
      table2Params.collectorElecNeg table2Params.diffusionLimitNeg = 0 ∧
      StrictAnti table2Params.collectorElecPos ∧
      ¬ Monotone table2Params.collectorElecPos ∧
      table2Params.collectorElecPos table2Params.diffusionLimitPos = 0 := by
  refine ⟨table2Params.strictMono_collectorElecNeg,
    table2Params.not_antitone_collectorElecNeg,
    fun I hI ↦ ?_,
    table2Params.collectorElecNeg_diffusionLimitNeg,
    table2Params.strictAnti_collectorElecPos,
    table2Params.not_monotone_collectorElecPos,
    table2Params.collectorElecPos_diffusionLimitPos⟩
  have h0 : 0 < table2Params.collectorElecNeg 0 := by
    rw [table2Params.collectorElecNeg_zero]
    exact CellParams.IsPhysical.initConcElec_pos
  exact (h0.trans_le (table2Params.strictMono_collectorElecNeg.monotone hI)).ne'

end DoyleFullerNewman
