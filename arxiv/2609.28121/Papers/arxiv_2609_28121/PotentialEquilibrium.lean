module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Clain, M. C. Lucas, M. T. Malheiro, C.
   M. Costa, "An efficient 0D-space conservative and positivity preserving battery model",
   arXiv:2609.28121, https://arxiv.org/abs/2609.28121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28121.AveragingP2D
public import Papers.arxiv_2609_28121.BHyperbolic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Potential Formulation, Current-Voltage Equilibrium, and Charge-Discharge Regimes

Macroscopic potential decomposition, internal resistance and logarithmic ionic-concentration
potential drop $\Delta_c$, asymmetric Butler–Volmer overpotential inversion via
$\mathrm{arg\,bsinh}$, existence and uniqueness of the steady-state equilibrium current intensity,
singular limits at vanishing exchange amplitudes, and open-circuit charge-discharge target
achievability for the 0D Doyle–Fuller–Newman battery model of S. Clain, M. C. Lucas,
M. T. Malheiro, and C. M. Costa, *An efficient 0D-space conservative and positivity preserving
battery model* (`arXiv:2609.28121`).

## Main declarations

- **Internal resistance, concentration potential drop, and telescopic decomposition**:
  - `DoyleFullerNewman.CellParams.internalResistance`,
    `DoyleFullerNewman.CellParams.internalResistance_pos`.
  - `DoyleFullerNewman.concPotentialDropThreeLog`, `DoyleFullerNewman.concPotentialDrop`,
    `DoyleFullerNewman.concPotentialDrop_same`,
    `DoyleFullerNewman.concPotentialDropThreeLog_eq_concPotentialDrop`.
  - `DoyleFullerNewman.CellParams.collector_potential_diff_eq`.
  - `DoyleFullerNewman.CellParams.iotaNeg`, `DoyleFullerNewman.CellParams.iotaPos`,
    `DoyleFullerNewman.CellParams.iotaNeg_pos`, `DoyleFullerNewman.CellParams.iotaPos_pos`,
    `DoyleFullerNewman.CellParams.iotaNeg_eq_two_mul_exchangeCurrentVol_of_alphaNeg_eq_half`,
    `DoyleFullerNewman.CellParams.iotaPos_eq_two_mul_exchangeCurrentVol_of_alphaPos_eq_half`,
    `DoyleFullerNewman.CellParams.iotaNeg_ne_two_mul_exchangeCurrentVol`,
    `DoyleFullerNewman.CellParams.iotaPos_ne_two_mul_exchangeCurrentVol`,
    `DoyleFullerNewman.asymmetricCellParams`,
    `DoyleFullerNewman.instIsPhysicalAsymmetricCellParams`.
- **Current-voltage map, Butler–Volmer elimination, residual potential, and equilibrium**:
  - `DoyleFullerNewman.currentVoltageMap`, `DoyleFullerNewman.residualPotential`,
    `DoyleFullerNewman.currentVoltageMap_zero_intensity`,
    `DoyleFullerNewman.residualPotential_zero_intensity`,
    `DoyleFullerNewman.currentVoltageMap_inv_two`, `DoyleFullerNewman.currentVoltageMap_half`.
  - `DoyleFullerNewman.overpotential_diff_of_bv_balance`,
    `DoyleFullerNewman.overpotential_diff_ne_unflipped_argBsinh`.
  - `DoyleFullerNewman.CellParams.steadyOpenCircuitVoltage`,
    `DoyleFullerNewman.CellParams.steadyResidualPotential`,
    `DoyleFullerNewman.CellParams.steadyResidualPotential_eq_zero_of_circuit_balance`.
  - `DoyleFullerNewman.residualPotential_eq_zero_Rext_sub`,
    `DoyleFullerNewman.continuous_residualPotential`,
    `DoyleFullerNewman.hasDerivAt_residualPotential`,
    `DoyleFullerNewman.differentiable_residualPotential`,
    `DoyleFullerNewman.deriv_residualPotential_neg`,
    `DoyleFullerNewman.strictAnti_residualPotential`,
    `DoyleFullerNewman.tendsto_residualPotential_atBot_atTop`,
    `DoyleFullerNewman.tendsto_residualPotential_atTop_atBot`.
  - `DoyleFullerNewman.existsUnique_residualPotential_eq_zero`,
    `DoyleFullerNewman.equilibriumIntensity`,
    `DoyleFullerNewman.residualPotential_equilibriumIntensity`,
    `DoyleFullerNewman.eq_equilibriumIntensity_iff`,
    `DoyleFullerNewman.CellParams.existsUnique_steadyResidualPotential_eq_zero`.
- **Critical singular limits and charge-discharge target achievability**:
  - `DoyleFullerNewman.tendsto_currentVoltageMap_iotaNeg_nhdsGT_zero_atTop`,
    `DoyleFullerNewman.tendsto_residualPotential_iotaNeg_nhdsGT_zero_atBot`,
    `DoyleFullerNewman.tendsto_currentVoltageMap_iotaPos_nhdsGT_zero_atTop`,
    `DoyleFullerNewman.tendsto_residualPotential_iotaPos_nhdsGT_zero_atBot`,
    `DoyleFullerNewman.tendsto_equilibriumIntensity_iotaNeg_nhdsGT_zero`,
    `DoyleFullerNewman.tendsto_equilibriumIntensity_iotaPos_nhdsGT_zero`,
    `DoyleFullerNewman.CellParams.tendsto_iotaNeg_nhdsGT_zero`,
    `DoyleFullerNewman.CellParams.tendsto_iotaPos_nhdsGT_zero`.
  - `DoyleFullerNewman.equilibriumIntensity_pos_iff`,
    `DoyleFullerNewman.equilibriumIntensity_neg_iff`,
    `DoyleFullerNewman.equilibriumIntensity_eq_zero_iff`,
    `DoyleFullerNewman.maxIntensity`, `DoyleFullerNewman.residualPotential_maxIntensity`,
    `DoyleFullerNewman.maxIntensity_pos_iff`, `DoyleFullerNewman.maxIntensity_neg_iff`,
    `DoyleFullerNewman.maxIntensity_eq_zero_iff`.
  - `DoyleFullerNewman.discharge_achievable_iff`,
    `DoyleFullerNewman.discharge_equilibrium_at_target`,
    `DoyleFullerNewman.charge_achievable_iff`,
    `DoyleFullerNewman.charge_equilibrium_at_target`.

## Source correspondence

- `sec5_steady-state.tex`:
  - §5.2 (`\eqref{eq::exact_DELTA_c}`, `\eqref{def_iota_n}`, `\eqref{def_iota_p}`,
    `\eqref{eq:residual_potential}`, Remark 5):
    internal resistance $R_{\mathrm{int}}$, concentration potential drop $\Delta_c$, telescopic
    collector voltage identity, exchange amplitudes $\iota_n, \iota_p$, current-voltage map
    $g(I, R_{\mathrm{ext}})$, residual potential $V_{\mathrm{res}}(I, R_{\mathrm{ext}})$, and
    existence/uniqueness of the equilibrium intensity $\overline{I}$.
  - §5.3: divergence of $g(I_0, R_{\mathrm{ext}})$ and vanishing of
    the equilibrium intensity $\overline{I} \to 0$ as $\iota_n \to 0^+$ or $\iota_p \to 0^+$.
  - §5.4 (lines 162–177): open-circuit voltage $V_{00} = V_{\mathrm{res}}(0, 0)$ sign
    classification and target-intensity achievability in charging and discharging configurations.
- `sec6_numerical.tex`:
  - §6.2 (`\label{sec:numerical_potential_problem}`, lines 64–86) and §6.3 (lines 145–149):
    short-circuit extremal intensity $I_{\mathrm{Max}}$ solving $V_{\mathrm{res}}(I_{\mathrm{Max}},
    0) = 0$ and explicit external-resistance selection $R_{\mathrm{ext}} = V_0 / I_0$.

## Formalization Notes

- In `sec5_steady-state.tex` (`arXiv:2609.28121`, §5.2, equations
  `\eqref{def_iota_n}`–`\eqref{def_iota_p}`, lines 110–111; repeated in `sec6_numerical.tex`,
  lines 125–126), the exchange amplitudes
  $\iota_k(\overline{c}_k, \overline{c}_{ek}) = 2 F A L_k a_k r_k\,(\overline{c}_{ek})^{\alpha_k}
  (\overline{c}_k (c_k^{\max} - \overline{c}_k))^{1 - \alpha_k}$ transpose the transfer exponents on
  $\overline{c}_k$ and $\overline{c}_{ek}$ relative to the volumetric exchange current density
  $j^0_{ek} = a_k F r_k c_k^{\alpha_k} c_{ek}^{1 - \alpha_k} (c_k^{\max} - c_k)^{1 - \alpha_k}$ of
  `sec2_P2Dmodel.tex` (line 131) and `sec4_0Dmodel.tex` (lines 256–257). Both expressions coincide
  for symmetric transfer coefficients $\alpha_k = 1/2$
  (`CellParams.iotaNeg_eq_two_mul_exchangeCurrentVol_of_alphaNeg_eq_half`,
  `CellParams.iotaPos_eq_two_mul_exchangeCurrentVol_of_alphaPos_eq_half`), whereas for
  $\alpha_k \ne 1/2$ and $\overline{c}_k \ne \overline{c}_{ek}$ they differ strictly
  (`CellParams.iotaNeg_ne_two_mul_exchangeCurrentVol`,
  `CellParams.iotaPos_ne_two_mul_exchangeCurrentVol`, `asymmetricCellParams_iotaNeg_ne`).
- In `sec5_steady-state.tex` (§5.2, lines 105–106 and 123),
  inverting the cathode Butler–Volmer balance
  $I = -\iota_p\,\mathrm{bsinh}(f \eta_{ep} / 2, \alpha_p)$ gives
  $\eta_{ep} = \frac{2}{f} \mathrm{arg\,bsinh}(-I / \iota_p, \alpha_p) =
  -\frac{2}{f} \mathrm{arg\,bsinh}(I / \iota_p, 1 - \alpha_p)$ rather than
  $-\frac{2}{f} \mathrm{arg\,bsinh}(I / \iota_p, \alpha_p)$, because $\mathrm{bsinh}(\cdot, \beta)$
  is odd only at $\beta = 1/2$ (`Real.bsinh_one_sub`, `Real.argBsinh_neg`). Thus
  $\eta_{en} - \eta_{ep} = \frac{2}{f}\bigl(\mathrm{arg\,bsinh}(I / \iota_n, \alpha_n) +
  \mathrm{arg\,bsinh}(I / \iota_p, 1 - \alpha_p)\bigr)$ (`overpotential_diff_of_bv_balance`), which
  differs from the unflipped parameter $\alpha_p$ whenever $\alpha_p \in (0, 1) \setminus \{1/2\}$
  and $I \ne 0$ (`overpotential_diff_ne_unflipped_argBsinh`,
  `asymmetricCellParams_overpotential_diff_ne`). Parameterizing `currentVoltageMap` and
  `residualPotential` by $(\beta_n, \beta_p) \in (0, 1)^2$ covers both the general two-parameter
  analytic structure and the exact cell specialization
  $(\beta_n, \beta_p) = (\alpha_n, 1 - \alpha_p)$ in `CellParams.steadyResidualPotential`.
-/

@[expose] public section

namespace DoyleFullerNewman

open Filter Function Set
open scoped Topology

/-! ### 1. Internal Resistance, Concentration Drop, and Telescopic Potential Decomposition -/

/-- Total internal ohmic resistance of the cell across solid electrodes, porous electrolyte layers,
and separator:
$$R_{\mathrm{int}} = \frac{L_p}{4 A \sigma_p} + \frac{L_p}{4 A \sigma_{ep}} +
\frac{L_s}{A \sigma_{es}} + \frac{L_n}{4 A \sigma_{en}} + \frac{L_n}{4 A \sigma_n}.$$ -/
noncomputable def CellParams.internalResistance (P : CellParams) : ℝ :=
  P.lenPos / (4 * P.area * P.condSolidPos) +
    P.lenPos / (4 * P.area * P.condElecPos) +
    P.lenSep / (P.area * P.condElecSep) +
    P.lenNeg / (4 * P.area * P.condElecNeg) +
    P.lenNeg / (4 * P.area * P.condSolidNeg)

/-- Explicit formula for `CellParams.internalResistance`. -/
theorem CellParams.internalResistance_def (P : CellParams) :
    P.internalResistance =
      P.lenPos / (4 * P.area * P.condSolidPos) +
        P.lenPos / (4 * P.area * P.condElecPos) +
        P.lenSep / (P.area * P.condElecSep) +
        P.lenNeg / (4 * P.area * P.condElecNeg) +
        P.lenNeg / (4 * P.area * P.condSolidNeg) :=
  rfl

/-- Strict positivity of the internal cell resistance $R_{\mathrm{int}} > 0$ for any physically
admissible cell. -/
theorem CellParams.internalResistance_pos (P : CellParams) [P.IsPhysical] :
    0 < P.internalResistance := by
  rw [internalResistance_def]
  have hLp : 0 < P.lenPos := IsPhysical.lenPos_pos
  have hLs : 0 < P.lenSep := IsPhysical.lenSep_pos
  have hLn : 0 < P.lenNeg := IsPhysical.lenNeg_pos
  have hA : 0 < P.area := IsPhysical.area_pos
  have hσp : 0 < P.condSolidPos := IsPhysical.condSolidPos_pos
  have hσep : 0 < P.condElecPos := IsPhysical.condElecPos_pos
  have hσes : 0 < P.condElecSep := IsPhysical.condElecSep_pos
  have hσen : 0 < P.condElecNeg := IsPhysical.condElecNeg_pos
  have hσn : 0 < P.condSolidNeg := IsPhysical.condSolidNeg_pos
  positivity

/-- Three-subdomain logarithmic potential drop due to electrolyte $\mathrm{Li}^+$ concentration
ratios across cathode, separator, and anode interfaces:
$$\Delta_c = \frac{2 t^+ - 1}{2 f}\left(\ln\frac{c_{ep,cp}}{c_{es,ep}} +
2 \ln\frac{c_{es,ep}}{c_{es,en}} + \ln\frac{c_{es,en}}{c_{en,cn}}\right).$$ -/
noncomputable def concPotentialDropThreeLog
    (tPlus f c_en_cn c_es_en c_es_ep c_ep_cp : ℝ) : ℝ :=
  (2 * tPlus - 1) / (2 * f) *
    (Real.log (c_ep_cp / c_es_ep) + 2 * Real.log (c_es_ep / c_es_en) +
      Real.log (c_es_en / c_en_cn))

/-- Single-logarithm potential drop due to electrolyte $\mathrm{Li}^+$ concentration gradients:
$$\Delta_c = \frac{2 t^+ - 1}{2 f} \ln\frac{c_{ep,cp}\,c_{es,ep}}{c_{es,en}\,c_{en,cn}}.$$ -/
noncomputable def concPotentialDrop
    (tPlus f c_en_cn c_es_en c_es_ep c_ep_cp : ℝ) : ℝ :=
  (2 * tPlus - 1) / (2 * f) * Real.log (c_ep_cp * c_es_ep / (c_es_en * c_en_cn))

/-- Explicit formula for `concPotentialDropThreeLog`. -/
theorem concPotentialDropThreeLog_def (tPlus f c_en_cn c_es_en c_es_ep c_ep_cp : ℝ) :
    concPotentialDropThreeLog tPlus f c_en_cn c_es_en c_es_ep c_ep_cp =
      (2 * tPlus - 1) / (2 * f) *
        (Real.log (c_ep_cp / c_es_ep) + 2 * Real.log (c_es_ep / c_es_en) +
          Real.log (c_es_en / c_en_cn)) :=
  rfl

/-- Explicit formula for `concPotentialDrop`. -/
theorem concPotentialDrop_def (tPlus f c_en_cn c_es_en c_es_ep c_ep_cp : ℝ) :
    concPotentialDrop tPlus f c_en_cn c_es_en c_es_ep c_ep_cp =
      (2 * tPlus - 1) / (2 * f) * Real.log (c_ep_cp * c_es_ep / (c_es_en * c_en_cn)) :=
  rfl

@[simp, grind =]
theorem concPotentialDropThreeLog_same (tPlus f : ℝ) {c : ℝ} (hc : 0 < c) :
    concPotentialDropThreeLog tPlus f c c c c = 0 := by
  rw [concPotentialDropThreeLog_def, div_self hc.ne', Real.log_one]
  ring

@[simp, grind =]
theorem concPotentialDrop_same (tPlus f : ℝ) {c : ℝ} (hc : 0 < c) :
    concPotentialDrop tPlus f c c c c = 0 := by
  have hmul : c * c ≠ 0 := mul_ne_zero hc.ne' hc.ne'
  rw [concPotentialDrop_def, div_self hmul, Real.log_one, mul_zero]

/-- Algebraic equivalence between the three-logarithm interface sum `concPotentialDropThreeLog` and
the single-logarithm ratio `concPotentialDrop` for strictly positive interface concentrations. -/
theorem concPotentialDropThreeLog_eq_concPotentialDrop (tPlus f : ℝ)
    {c_en_cn c_es_en c_es_ep c_ep_cp : ℝ}
    (hc_en_cn : 0 < c_en_cn) (hc_es_en : 0 < c_es_en)
    (hc_es_ep : 0 < c_es_ep) (hc_ep_cp : 0 < c_ep_cp) :
    concPotentialDropThreeLog tPlus f c_en_cn c_es_en c_es_ep c_ep_cp =
      concPotentialDrop tPlus f c_en_cn c_es_en c_es_ep c_ep_cp := by
  rw [concPotentialDropThreeLog_def, concPotentialDrop_def,
    Real.log_div hc_ep_cp.ne' hc_es_ep.ne',
    Real.log_div hc_es_ep.ne' hc_es_en.ne',
    Real.log_div hc_es_en.ne' hc_en_cn.ne',
    Real.log_div (mul_pos hc_ep_cp hc_es_ep).ne' (mul_pos hc_es_en hc_en_cn).ne',
    Real.log_mul hc_ep_cp.ne' hc_es_ep.ne',
    Real.log_mul hc_es_en.ne' hc_en_cn.ne']
  ring

/-- Telescopic decomposition of the terminal collector voltage $\Phi_{cp} - \Phi_{cn}$ across the
cell into open-circuit potentials, average electrode overpotentials, internal ohmic drop
$R_{\mathrm{int}} I$, and ionic-concentration potential drop $\Delta_c$ for positive interface
concentrations. -/
theorem CellParams.collector_potential_diff_eq (P : CellParams)
    {Φ_cn Φ_cp φ_n_bar φ_p_bar φ_en_bar φ_ep_bar Φ_en Φ_ep η_en_bar η_ep_bar I : ℝ}
    {c_en_cn c_es_en c_es_ep c_ep_cp : ℝ}
    (hφ_n : φ_n_bar = Φ_cn - P.lenNeg / (4 * P.area * P.condSolidNeg) * I)
    (hφ_p : φ_p_bar = Φ_cp + P.lenPos / (4 * P.area * P.condSolidPos) * I)
    (hη_n : η_en_bar = overpotential φ_n_bar φ_en_bar P.ocpNeg)
    (hη_p : η_ep_bar = overpotential φ_p_bar φ_ep_bar P.ocpPos)
    (hΔ_en : φ_en_bar - Φ_en =
      P.lenNeg / 4 * (I / (P.area * P.condElecNeg)) +
        (2 * P.transference - 1) / (2 * P.invThermalPotential) *
          Real.log (c_es_en / c_en_cn))
    (hΔ_ep : φ_ep_bar - Φ_ep =
      -(P.lenPos / 4) * (I / (P.area * P.condElecPos)) -
        (2 * P.transference - 1) / (2 * P.invThermalPotential) *
          Real.log (c_ep_cp / c_es_ep))
    (hΔ_es : Φ_ep - Φ_en =
      -(P.lenSep / (P.area * P.condElecSep)) * I -
        (2 * P.transference - 1) / P.invThermalPotential *
          Real.log (c_es_ep / c_es_en))
    (hc_en_cn : 0 < c_en_cn) (hc_es_en : 0 < c_es_en)
    (hc_es_ep : 0 < c_es_ep) (hc_ep_cp : 0 < c_ep_cp) :
    Φ_cp - Φ_cn =
      P.ocpPos + η_ep_bar - P.ocpNeg - η_en_bar - P.internalResistance * I -
        concPotentialDrop P.transference P.invThermalPotential
          c_en_cn c_es_en c_es_ep c_ep_cp := by
  rw [overpotential_def] at hη_n hη_p
  rw [← concPotentialDropThreeLog_eq_concPotentialDrop P.transference P.invThermalPotential
    hc_en_cn hc_es_en hc_es_ep hc_ep_cp, concPotentialDropThreeLog_def, internalResistance_def]
  have hdiv2 : ∀ a b c : ℝ, a / (2 * b) * (2 * c) = a / b * c := fun a b c ↦ by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h4n : P.lenNeg / 4 * (I / (P.area * P.condElecNeg)) =
      P.lenNeg / (4 * P.area * P.condElecNeg) * I := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h4p : -(P.lenPos / 4) * (I / (P.area * P.condElecPos)) =
      -(P.lenPos / (4 * P.area * P.condElecPos) * I) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [h4n] at hΔ_en
  rw [h4p] at hΔ_ep
  have hlog2 := hdiv2 (2 * P.transference - 1) P.invThermalPotential (Real.log (c_es_ep / c_es_en))
  linarith

/-- Anode Butler–Volmer exchange current amplitude
$\iota_n(c_n, c_{en}) = 2 F A L_n a_n r_n\, c_{en}^{\alpha_n}
\bigl(c_n (c_n^{\max} - c_n)\bigr)^{1 - \alpha_n}$. -/
noncomputable def CellParams.iotaNeg (P : CellParams) (c_n c_en : ℝ) : ℝ :=
  2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg * P.rateNeg *
    c_en ^ P.alphaNeg * (c_n * (P.maxConcNeg - c_n)) ^ (1 - P.alphaNeg)

/-- Cathode Butler–Volmer exchange current amplitude
$\iota_p(c_p, c_{ep}) = 2 F A L_p a_p r_p\, c_{ep}^{\alpha_p}
\bigl(c_p (c_p^{\max} - c_p)\bigr)^{1 - \alpha_p}$. -/
noncomputable def CellParams.iotaPos (P : CellParams) (c_p c_ep : ℝ) : ℝ :=
  2 * P.faraday * P.area * P.lenPos * P.activeAreaPos * P.ratePos *
    c_ep ^ P.alphaPos * (c_p * (P.maxConcPos - c_p)) ^ (1 - P.alphaPos)

/-- Explicit formula for `CellParams.iotaNeg`. -/
theorem CellParams.iotaNeg_def (P : CellParams) (c_n c_en : ℝ) :
    P.iotaNeg c_n c_en =
      2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg * P.rateNeg *
        c_en ^ P.alphaNeg * (c_n * (P.maxConcNeg - c_n)) ^ (1 - P.alphaNeg) :=
  rfl

/-- Explicit formula for `CellParams.iotaPos`. -/
theorem CellParams.iotaPos_def (P : CellParams) (c_p c_ep : ℝ) :
    P.iotaPos c_p c_ep =
      2 * P.faraday * P.area * P.lenPos * P.activeAreaPos * P.ratePos *
        c_ep ^ P.alphaPos * (c_p * (P.maxConcPos - c_p)) ^ (1 - P.alphaPos) :=
  rfl

@[simp, grind =]
theorem CellParams.iotaNeg_zero_left (P : CellParams) [P.IsPhysical] (c_en : ℝ) :
    P.iotaNeg 0 c_en = 0 := by
  rw [iotaNeg_def, zero_mul, Real.zero_rpow P.one_sub_alphaNeg_pos.ne', mul_zero]

@[simp, grind =]
theorem CellParams.iotaNeg_maxConcNeg (P : CellParams) [P.IsPhysical] (c_en : ℝ) :
    P.iotaNeg P.maxConcNeg c_en = 0 := by
  rw [iotaNeg_def, sub_self, mul_zero, Real.zero_rpow P.one_sub_alphaNeg_pos.ne', mul_zero]

@[simp, grind =]
theorem CellParams.iotaNeg_zero_right (P : CellParams) [P.IsPhysical] (c_n : ℝ) :
    P.iotaNeg c_n 0 = 0 := by
  rw [iotaNeg_def, Real.zero_rpow (IsPhysical.alphaNeg_pos (P := P)).ne', mul_zero, zero_mul]

@[simp, grind =]
theorem CellParams.iotaPos_zero_left (P : CellParams) [P.IsPhysical] (c_ep : ℝ) :
    P.iotaPos 0 c_ep = 0 := by
  rw [iotaPos_def, zero_mul, Real.zero_rpow P.one_sub_alphaPos_pos.ne', mul_zero]

@[simp, grind =]
theorem CellParams.iotaPos_maxConcPos (P : CellParams) [P.IsPhysical] (c_ep : ℝ) :
    P.iotaPos P.maxConcPos c_ep = 0 := by
  rw [iotaPos_def, sub_self, mul_zero, Real.zero_rpow P.one_sub_alphaPos_pos.ne', mul_zero]

@[simp, grind =]
theorem CellParams.iotaPos_zero_right (P : CellParams) [P.IsPhysical] (c_p : ℝ) :
    P.iotaPos c_p 0 = 0 := by
  rw [iotaPos_def, Real.zero_rpow (IsPhysical.alphaPos_pos (P := P)).ne', mul_zero, zero_mul]

/-- Strict positivity of `CellParams.iotaNeg` for strictly interior solid concentration
$0 < c_n < c_n^{\max}$ and positive electrolyte concentration $c_{en} > 0$. -/
theorem CellParams.iotaNeg_pos (P : CellParams) [P.IsPhysical] {c_n c_en : ℝ}
    (hc_n : 0 < c_n) (hc_n_max : c_n < P.maxConcNeg) (hc_en : 0 < c_en) :
    0 < P.iotaNeg c_n c_en := by
  rw [iotaNeg_def]
  have hF : 0 < P.faraday := IsPhysical.faraday_pos
  have hA : 0 < P.area := IsPhysical.area_pos
  have hLn : 0 < P.lenNeg := IsPhysical.lenNeg_pos
  have han : 0 < P.activeAreaNeg := IsPhysical.activeAreaNeg_pos
  have hrn : 0 < P.rateNeg := IsPhysical.rateNeg_pos
  have h1 : 0 < c_en ^ P.alphaNeg := Real.rpow_pos_of_pos hc_en P.alphaNeg
  have h2 : 0 < (c_n * (P.maxConcNeg - c_n)) ^ (1 - P.alphaNeg) :=
    Real.rpow_pos_of_pos (mul_pos hc_n (sub_pos.mpr hc_n_max)) (1 - P.alphaNeg)
  positivity

/-- Strict positivity of `CellParams.iotaPos` for strictly interior solid concentration
$0 < c_p < c_p^{\max}$ and positive electrolyte concentration $c_{ep} > 0$. -/
theorem CellParams.iotaPos_pos (P : CellParams) [P.IsPhysical] {c_p c_ep : ℝ}
    (hc_p : 0 < c_p) (hc_p_max : c_p < P.maxConcPos) (hc_ep : 0 < c_ep) :
    0 < P.iotaPos c_p c_ep := by
  rw [iotaPos_def]
  have hF : 0 < P.faraday := IsPhysical.faraday_pos
  have hA : 0 < P.area := IsPhysical.area_pos
  have hLp : 0 < P.lenPos := IsPhysical.lenPos_pos
  have hap : 0 < P.activeAreaPos := IsPhysical.activeAreaPos_pos
  have hrp : 0 < P.ratePos := IsPhysical.ratePos_pos
  have h1 : 0 < c_ep ^ P.alphaPos := Real.rpow_pos_of_pos hc_ep P.alphaPos
  have h2 : 0 < (c_p * (P.maxConcPos - c_p)) ^ (1 - P.alphaPos) :=
    Real.rpow_pos_of_pos (mul_pos hc_p (sub_pos.mpr hc_p_max)) (1 - P.alphaPos)
  positivity

/-- At the symmetric anodic transfer coefficient $\alpha_n = 1/2$ and admissible solid
concentration $0 \le c_n \le c_n^{\max}$, `CellParams.iotaNeg` equals
$2 A L_n j^0_{en}(c_n, c_{en})$. -/
theorem CellParams.iotaNeg_eq_two_mul_exchangeCurrentVol_of_alphaNeg_eq_half
    (P : CellParams) (hα : P.alphaNeg = 1 / 2) {c_n c_en : ℝ}
    (hc_n : 0 ≤ c_n) (hc_n_max : c_n ≤ P.maxConcNeg) :
    P.iotaNeg c_n c_en =
      2 * P.area * P.lenNeg *
        exchangeCurrentVol P.activeAreaNeg P.faraday P.rateNeg P.alphaNeg
          P.maxConcNeg c_n c_en := by
  rw [iotaNeg_def, exchangeCurrentVol_def, hα,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.mul_rpow hc_n (sub_nonneg.mpr hc_n_max)]
  ring

/-- At the symmetric cathodic transfer coefficient $\alpha_p = 1/2$ and admissible solid
concentration $0 \le c_p \le c_p^{\max}$, `CellParams.iotaPos` equals
$2 A L_p j^0_{ep}(c_p, c_{ep})$. -/
theorem CellParams.iotaPos_eq_two_mul_exchangeCurrentVol_of_alphaPos_eq_half
    (P : CellParams) (hα : P.alphaPos = 1 / 2) {c_p c_ep : ℝ}
    (hc_p : 0 ≤ c_p) (hc_p_max : c_p ≤ P.maxConcPos) :
    P.iotaPos c_p c_ep =
      2 * P.area * P.lenPos *
        exchangeCurrentVol P.activeAreaPos P.faraday P.ratePos P.alphaPos
          P.maxConcPos c_p c_ep := by
  rw [iotaPos_def, exchangeCurrentVol_def, hα,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.mul_rpow hc_p (sub_nonneg.mpr hc_p_max)]
  ring

private lemma rpow_swap_ne_of_ne_half {α x y : ℝ} (hα : α ≠ 1 / 2)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    y ^ α * x ^ (1 - α) ≠ x ^ α * y ^ (1 - α) := by
  intro heq
  have hlog := congrArg Real.log heq
  rw [Real.log_mul (Real.rpow_pos_of_pos hy α).ne' (Real.rpow_pos_of_pos hx (1 - α)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hx α).ne' (Real.rpow_pos_of_pos hy (1 - α)).ne',
    Real.log_rpow hy, Real.log_rpow hx, Real.log_rpow hx, Real.log_rpow hy] at hlog
  have hprod : (2 * α - 1) * (Real.log y - Real.log x) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hα0 | hlog0
  · exact hα (by linarith)
  · exact hxy (Real.log_injOn_pos hx hy (sub_eq_zero.mp hlog0).symm)

/-- For any physically admissible cell with asymmetric anodic transfer coefficient
$\alpha_n \ne 1/2$ and unequal interior concentrations $c_n \ne c_{en}$
($0 < c_n < c_n^{\max}$, $c_{en} > 0$), `CellParams.iotaNeg` differs strictly from
$2 A L_n j^0_{en}(c_n, c_{en})$. -/
theorem CellParams.iotaNeg_ne_two_mul_exchangeCurrentVol (P : CellParams) [P.IsPhysical]
    (hα : P.alphaNeg ≠ 1 / 2) {c_n c_en : ℝ}
    (hc_n : 0 < c_n) (hc_n_max : c_n < P.maxConcNeg) (hc_en : 0 < c_en)
    (hc_ne : c_n ≠ c_en) :
    P.iotaNeg c_n c_en ≠
      2 * P.area * P.lenNeg *
        exchangeCurrentVol P.activeAreaNeg P.faraday P.rateNeg P.alphaNeg
          P.maxConcNeg c_n c_en := by
  rw [iotaNeg_def, exchangeCurrentVol_def, Real.mul_rpow hc_n.le (sub_pos.mpr hc_n_max).le]
  intro heq
  have hpref : 0 < 2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg * P.rateNeg *
      (P.maxConcNeg - c_n) ^ (1 - P.alphaNeg) := by
    have hF : 0 < P.faraday := IsPhysical.faraday_pos
    have hA : 0 < P.area := IsPhysical.area_pos
    have hLn : 0 < P.lenNeg := IsPhysical.lenNeg_pos
    have han : 0 < P.activeAreaNeg := IsPhysical.activeAreaNeg_pos
    have hrn : 0 < P.rateNeg := IsPhysical.rateNeg_pos
    have hsub : 0 < (P.maxConcNeg - c_n) ^ (1 - P.alphaNeg) :=
      Real.rpow_pos_of_pos (sub_pos.mpr hc_n_max) (1 - P.alphaNeg)
    positivity
  have hmul : (2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg * P.rateNeg *
        (P.maxConcNeg - c_n) ^ (1 - P.alphaNeg)) *
      (c_en ^ P.alphaNeg * c_n ^ (1 - P.alphaNeg)) =
      (2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg * P.rateNeg *
        (P.maxConcNeg - c_n) ^ (1 - P.alphaNeg)) *
      (c_n ^ P.alphaNeg * c_en ^ (1 - P.alphaNeg)) := by
    linarith
  exact rpow_swap_ne_of_ne_half hα hc_n hc_en hc_ne (mul_left_cancel₀ hpref.ne' hmul)

/-- For any physically admissible cell with asymmetric cathodic transfer coefficient
$\alpha_p \ne 1/2$ and unequal interior concentrations $c_p \ne c_{ep}$
($0 < c_p < c_p^{\max}$, $c_{ep} > 0$), `CellParams.iotaPos` differs strictly from
$2 A L_p j^0_{ep}(c_p, c_{ep})$. -/
theorem CellParams.iotaPos_ne_two_mul_exchangeCurrentVol (P : CellParams) [P.IsPhysical]
    (hα : P.alphaPos ≠ 1 / 2) {c_p c_ep : ℝ}
    (hc_p : 0 < c_p) (hc_p_max : c_p < P.maxConcPos) (hc_ep : 0 < c_ep)
    (hc_ne : c_p ≠ c_ep) :
    P.iotaPos c_p c_ep ≠
      2 * P.area * P.lenPos *
        exchangeCurrentVol P.activeAreaPos P.faraday P.ratePos P.alphaPos
          P.maxConcPos c_p c_ep := by
  rw [iotaPos_def, exchangeCurrentVol_def, Real.mul_rpow hc_p.le (sub_pos.mpr hc_p_max).le]
  intro heq
  have hpref : 0 < 2 * P.faraday * P.area * P.lenPos * P.activeAreaPos * P.ratePos *
      (P.maxConcPos - c_p) ^ (1 - P.alphaPos) := by
    have hF : 0 < P.faraday := IsPhysical.faraday_pos
    have hA : 0 < P.area := IsPhysical.area_pos
    have hLp : 0 < P.lenPos := IsPhysical.lenPos_pos
    have hap : 0 < P.activeAreaPos := IsPhysical.activeAreaPos_pos
    have hrp : 0 < P.ratePos := IsPhysical.ratePos_pos
    have hsub : 0 < (P.maxConcPos - c_p) ^ (1 - P.alphaPos) :=
      Real.rpow_pos_of_pos (sub_pos.mpr hc_p_max) (1 - P.alphaPos)
    positivity
  have hmul : (2 * P.faraday * P.area * P.lenPos * P.activeAreaPos * P.ratePos *
        (P.maxConcPos - c_p) ^ (1 - P.alphaPos)) *
      (c_ep ^ P.alphaPos * c_p ^ (1 - P.alphaPos)) =
      (2 * P.faraday * P.area * P.lenPos * P.activeAreaPos * P.ratePos *
        (P.maxConcPos - c_p) ^ (1 - P.alphaPos)) *
      (c_p ^ P.alphaPos * c_ep ^ (1 - P.alphaPos)) := by
    linarith
  exact rpow_swap_ne_of_ne_half hα hc_p hc_ep hc_ne (mul_left_cancel₀ hpref.ne' hmul)

/-- Physically admissible benchmark cell parameter tuple with asymmetric transfer coefficients
$\alpha_n = \alpha_p = 1/3 \in (0, 1)$ ($A = 10^{-4}\,\mathrm{m}^2$,
$L_n = 80\,\mu\mathrm{m}$, $L_s = 25\,\mu\mathrm{m}$, $L_p = 100\,\mu\mathrm{m}$). -/
noncomputable def asymmetricCellParams : CellParams :=
  { xCn := 0, lenNeg := 80 / 1000000, lenSep := 25 / 1000000, lenPos := 100 / 1000000
    radiusNeg := 108 / 88500000, radiusPos := 108 / 72300000, area := 1 / 10000
    porosityNeg := 36 / 100, porositySep := 30 / 100, porosityPos := 36 / 100
    faraday := 96487, invThermalPotential := 3868 / 100, transference := 364 / 1000
    diffSolidNeg := 1 / 10 ^ 14, diffSolidPos := 1 / 10 ^ 14
    diffElecNeg := 165 / 10 ^ 13, diffElecSep := 2 / 10 ^ 10, diffElecPos := 415 / 10 ^ 13
    condSolidNeg := 100, condSolidPos := 1 / 2
    condElecNeg := 1 / 10, condElecSep := 1 / 10, condElecPos := 1 / 10
    alphaNeg := 1 / 3, alphaPos := 1 / 3, activeAreaNeg := 885000, activeAreaPos := 723000
    rateNeg := 27 / 10 ^ 12, ratePos := 18 / 10 ^ 13
    maxConcNeg := 50000, maxConcPos := 30000, refConcNeg := 25000, refConcPos := 15000
    refConcElecNeg := 1000, refConcElecPos := 1000, initConcElec := 1000
    ocpNeg := 0, ocpPos := 38 / 10 }

/-- `asymmetricCellParams` satisfies all physical admissibility bounds of
`CellParams.IsPhysical`. -/
instance instIsPhysicalAsymmetricCellParams : asymmetricCellParams.IsPhysical := by
  constructor <;> norm_num [asymmetricCellParams]

/-- Concrete physical witness that `iotaNeg` and $2 A L_n j^0_{en}$ differ at the reference
concentrations of `asymmetricCellParams`. -/
theorem asymmetricCellParams_iotaNeg_ne :
    asymmetricCellParams.iotaNeg asymmetricCellParams.refConcNeg
        asymmetricCellParams.refConcElecNeg ≠
      2 * asymmetricCellParams.area * asymmetricCellParams.lenNeg *
        exchangeCurrentVol asymmetricCellParams.activeAreaNeg asymmetricCellParams.faraday
          asymmetricCellParams.rateNeg asymmetricCellParams.alphaNeg
          asymmetricCellParams.maxConcNeg asymmetricCellParams.refConcNeg
          asymmetricCellParams.refConcElecNeg :=
  asymmetricCellParams.iotaNeg_ne_two_mul_exchangeCurrentVol
    (by norm_num [asymmetricCellParams])
    CellParams.IsPhysical.refConcNeg_pos CellParams.IsPhysical.refConcNeg_lt_maxConcNeg
    CellParams.IsPhysical.refConcElecNeg_pos
    (by norm_num [asymmetricCellParams])

/-! ### 2. Current-Voltage Map, Butler–Volmer Elimination, and Equilibrium Existence/Uniqueness -/

/-- Nonlinear internal-and-external current-voltage response function
$$g(I, R_{\mathrm{ext}}) = (R_{\mathrm{ext}} + R_{\mathrm{int}}) I +
\frac{2}{f}\left(\mathrm{arg\,bsinh}\left(\frac{I}{\iota_n}, \beta_n\right) +
\mathrm{arg\,bsinh}\left(\frac{I}{\iota_p}, \beta_p\right)\right).$$ -/
noncomputable def currentVoltageMap (Rint f ιn ιp βn βp I Rext : ℝ) : ℝ :=
  (Rext + Rint) * I +
    2 / f * (Real.argBsinh (I / ιn) βn + Real.argBsinh (I / ιp) βp)

/-- Residual cell potential $V_{\mathrm{res}}(I, R_{\mathrm{ext}}) = V_{00} -
g(I, R_{\mathrm{ext}})$ whose roots determine the steady-state circuit current intensity $I$. -/
noncomputable def residualPotential (V00 Rint f ιn ιp βn βp I Rext : ℝ) : ℝ :=
  V00 - currentVoltageMap Rint f ιn ιp βn βp I Rext

/-- Explicit formula for `currentVoltageMap`. -/
theorem currentVoltageMap_def (Rint f ιn ιp βn βp I Rext : ℝ) :
    currentVoltageMap Rint f ιn ιp βn βp I Rext =
      (Rext + Rint) * I +
        2 / f * (Real.argBsinh (I / ιn) βn + Real.argBsinh (I / ιp) βp) :=
  rfl

/-- Explicit formula for `residualPotential`. -/
theorem residualPotential_def (V00 Rint f ιn ιp βn βp I Rext : ℝ) :
    residualPotential V00 Rint f ιn ιp βn βp I Rext =
      V00 - currentVoltageMap Rint f ιn ιp βn βp I Rext :=
  rfl

@[simp, grind =]
theorem currentVoltageMap_zero_intensity (Rint f ιn ιp βn βp Rext : ℝ) :
    currentVoltageMap Rint f ιn ιp βn βp 0 Rext = 0 := by
  simp [currentVoltageMap_def]

@[simp, grind =]
theorem residualPotential_zero_intensity (V00 Rint f ιn ιp βn βp Rext : ℝ) :
    residualPotential V00 Rint f ιn ιp βn βp 0 Rext = V00 := by
  simp [residualPotential_def]

@[simp, grind =]
theorem currentVoltageMap_inv_two (Rint f ιn ιp I Rext : ℝ) :
    currentVoltageMap Rint f ιn ιp 2⁻¹ 2⁻¹ I Rext =
      (Rext + Rint) * I + 2 / f * (Real.arsinh (I / ιn) + Real.arsinh (I / ιp)) := by
  simp [currentVoltageMap_def]

/-- At symmetric transfer parameters $\beta_n = \beta_p = 1/2$, `currentVoltageMap` reduces to the
classical inverse hyperbolic sine law
$(R_{\mathrm{ext}} + R_{\mathrm{int}}) I + \frac{2}{f} (\mathrm{arsinh}(I / \iota_n) +
\mathrm{arsinh}(I / \iota_p))$. -/
theorem currentVoltageMap_half (Rint f ιn ιp I Rext : ℝ) :
    currentVoltageMap Rint f ιn ιp (1 / 2) (1 / 2) I Rext =
      (Rext + Rint) * I + 2 / f * (Real.arsinh (I / ιn) + Real.arsinh (I / ιp)) := by
  simpa only [one_div] using currentVoltageMap_inv_two Rint f ιn ιp I Rext

/-- Exact Butler–Volmer overpotential inversion for $\alpha_n, \alpha_p \in (0, 1)$, $f > 0$, and
$\iota_n, \iota_p > 0$: if $I = \iota_n\,\mathrm{bsinh}(f \eta_{en} / 2, \alpha_n)$ and
$I = -\iota_p\,\mathrm{bsinh}(f \eta_{ep} / 2, \alpha_p)$, then
$\eta_{en} = \frac{2}{f}\mathrm{arg\,bsinh}(I / \iota_n, \alpha_n)$,
$\eta_{ep} = -\frac{2}{f}\mathrm{arg\,bsinh}(I / \iota_p, 1 - \alpha_p)$, and
$\eta_{en} - \eta_{ep} = \frac{2}{f}\bigl(\mathrm{arg\,bsinh}(I / \iota_n, \alpha_n) +
\mathrm{arg\,bsinh}(I / \iota_p, 1 - \alpha_p)\bigr)$. -/
theorem overpotential_diff_of_bv_balance {f ιn ιp αn αp η_en η_ep I : ℝ}
    (hf : 0 < f) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hαn : αn ∈ Set.Ioo 0 1) (hαp : αp ∈ Set.Ioo 0 1)
    (hbv_n : I = ιn * Real.bsinh (f * η_en / 2) αn)
    (hbv_p : I = -ιp * Real.bsinh (f * η_ep / 2) αp) :
    η_en = 2 / f * Real.argBsinh (I / ιn) αn ∧
      η_ep = -(2 / f * Real.argBsinh (I / ιp) (1 - αp)) ∧
      η_en - η_ep =
        2 / f * (Real.argBsinh (I / ιn) αn + Real.argBsinh (I / ιp) (1 - αp)) := by
  have h_bsinh_n : Real.bsinh (f * η_en / 2) αn = I / ιn := by
    rw [eq_div_iff hιn.ne', mul_comm, ← hbv_n]
  have h_arg_n : f * η_en / 2 = Real.argBsinh (I / ιn) αn :=
    (Real.bsinh_eq_iff_eq_argBsinh hαn).mp h_bsinh_n
  have hη_n : η_en = 2 / f * Real.argBsinh (I / ιn) αn := by
    rw [← h_arg_n]
    field_simp [hf.ne']
  have h_bsinh_p : Real.bsinh (f * η_ep / 2) αp = -(I / ιp) := by
    rw [← neg_div, eq_div_iff hιp.ne']
    linarith
  have h_arg_p : f * η_ep / 2 = -Real.argBsinh (I / ιp) (1 - αp) := by
    rw [(Real.bsinh_eq_iff_eq_argBsinh hαp).mp h_bsinh_p, Real.argBsinh_neg hαp]
  have hη_p : η_ep = -(2 / f * Real.argBsinh (I / ιp) (1 - αp)) := by
    have hmul : f * η_ep = -(2 * Real.argBsinh (I / ιp) (1 - αp)) := by linarith
    calc
      η_ep = f * η_ep / f := (mul_div_cancel_left₀ η_ep hf.ne').symm
      _ = -(2 * Real.argBsinh (I / ιp) (1 - αp)) / f := by rw [hmul]
      _ = -(2 / f * Real.argBsinh (I / ιp) (1 - αp)) := by ring
  refine ⟨hη_n, hη_p, ?_⟩
  rw [hη_n, hη_p]
  ring

/-- For any asymmetric cathodic transfer coefficient $\alpha_p \in (0, 1) \setminus \{1/2\}$ and
nonzero current $I \ne 0$ (with $f \ne 0$ and $\iota_p \ne 0$), the exact overpotential difference
with cathode parameter $1 - \alpha_p$ differs strictly from the unflipped expression using
$\alpha_p$. -/
theorem overpotential_diff_ne_unflipped_argBsinh {f ιn ιp αn αp I : ℝ}
    (hf : f ≠ 0) (hιp : ιp ≠ 0) (hαp : αp ∈ Set.Ioo 0 1) (hαp_half : αp ≠ 1 / 2) (hI : I ≠ 0) :
    2 / f * (Real.argBsinh (I / ιn) αn + Real.argBsinh (I / ιp) (1 - αp)) ≠
      2 / f * (Real.argBsinh (I / ιn) αn + Real.argBsinh (I / ιp) αp) := by
  intro heq
  have hsum := mul_left_cancel₀ (div_ne_zero two_ne_zero hf) heq
  exact Real.argBsinh_one_sub_ne_self hαp hαp_half (div_ne_zero hI hιp) (add_left_cancel hsum)

/-- Concrete physical witness on `asymmetricCellParams` at reference concentrations and nonzero
discharge current $I = 50 / 1000\,\mathrm{A}$ that the exact Butler–Volmer overpotential difference
differs from the unflipped $\alpha_p$ expression. -/
theorem asymmetricCellParams_overpotential_diff_ne :
    let P := asymmetricCellParams
    let ιn := P.iotaNeg P.refConcNeg P.refConcElecNeg
    let ιp := P.iotaPos P.refConcPos P.refConcElecPos
    let I : ℝ := 50 / 1000
    2 / P.invThermalPotential *
        (Real.argBsinh (I / ιn) P.alphaNeg + Real.argBsinh (I / ιp) (1 - P.alphaPos)) ≠
      2 / P.invThermalPotential *
        (Real.argBsinh (I / ιn) P.alphaNeg + Real.argBsinh (I / ιp) P.alphaPos) := by
  intro P ιn ιp I
  have hιp : 0 < ιp := P.iotaPos_pos CellParams.IsPhysical.refConcPos_pos
    CellParams.IsPhysical.refConcPos_lt_maxConcPos CellParams.IsPhysical.refConcElecPos_pos
  exact overpotential_diff_ne_unflipped_argBsinh
    (CellParams.IsPhysical.invThermalPotential_pos (P := P)).ne' hιp.ne'
    ⟨CellParams.IsPhysical.alphaPos_pos (P := P),
      CellParams.IsPhysical.alphaPos_lt_one (P := P)⟩
    (by norm_num [P, asymmetricCellParams]) (by norm_num [I])

/-- Effective open-circuit driving potential
$V_{00} = U_{ep} - U_{en} - U_{\mathrm{ext}} - \Delta_c$ of a cell against external voltage
$U_{\mathrm{ext}}$ and concentration drop $\Delta_c$. -/
def CellParams.steadyOpenCircuitVoltage (P : CellParams) (Uext Δc : ℝ) : ℝ :=
  P.ocpPos - P.ocpNeg - Uext - Δc

/-- Cell-specialized steady-state residual potential $V_{\mathrm{res}}(I, R_{\mathrm{ext}})$ with
internal resistance `P.internalResistance`, inverse thermal potential `P.invThermalPotential`,
anode parameter `P.alphaNeg`, and exact inverted cathode parameter `1 - P.alphaPos`. -/
noncomputable def CellParams.steadyResidualPotential
    (P : CellParams) (Uext Δc ιn ιp I Rext : ℝ) : ℝ :=
  residualPotential (P.steadyOpenCircuitVoltage Uext Δc) P.internalResistance
    P.invThermalPotential ιn ιp P.alphaNeg (1 - P.alphaPos) I Rext

/-- Explicit formula for `CellParams.steadyOpenCircuitVoltage`. -/
theorem CellParams.steadyOpenCircuitVoltage_def (P : CellParams) (Uext Δc : ℝ) :
    P.steadyOpenCircuitVoltage Uext Δc = P.ocpPos - P.ocpNeg - Uext - Δc :=
  rfl

/-- Explicit formula for `CellParams.steadyResidualPotential`. -/
theorem CellParams.steadyResidualPotential_def
    (P : CellParams) (Uext Δc ιn ιp I Rext : ℝ) :
    P.steadyResidualPotential Uext Δc ιn ιp I Rext =
      residualPotential (P.steadyOpenCircuitVoltage Uext Δc) P.internalResistance
        P.invThermalPotential ιn ιp P.alphaNeg (1 - P.alphaPos) I Rext :=
  rfl

@[simp, grind =]
theorem CellParams.steadyResidualPotential_zero_intensity
    (P : CellParams) (Uext Δc ιn ιp Rext : ℝ) :
    P.steadyResidualPotential Uext Δc ιn ιp 0 Rext = P.steadyOpenCircuitVoltage Uext Δc := by
  simp [steadyResidualPotential_def]

/-- Coupling the internal collector potential decomposition, the external circuit law
$\Phi_{cp} - \Phi_{cn} = R_{\mathrm{ext}} I + U_{\mathrm{ext}}$, and the anode/cathode
Butler–Volmer relations yields `P.steadyResidualPotential Uext Δc ιn ιp I Rext = 0`. -/
theorem CellParams.steadyResidualPotential_eq_zero_of_circuit_balance
    (P : CellParams) [P.IsPhysical] {Φ_cn Φ_cp η_en η_ep Uext Δc ιn ιp I Rext : ℝ}
    (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hint : Φ_cp - Φ_cn =
      P.ocpPos + η_ep - P.ocpNeg - η_en - P.internalResistance * I - Δc)
    (hext : Φ_cp - Φ_cn = Rext * I + Uext)
    (hbv_n : I = ιn * Real.bsinh (P.invThermalPotential * η_en / 2) P.alphaNeg)
    (hbv_p : I = -ιp * Real.bsinh (P.invThermalPotential * η_ep / 2) P.alphaPos) :
    P.steadyResidualPotential Uext Δc ιn ιp I Rext = 0 := by
  obtain ⟨_, _, hdiff⟩ := overpotential_diff_of_bv_balance
    IsPhysical.invThermalPotential_pos hιn hιp
    ⟨IsPhysical.alphaNeg_pos, IsPhysical.alphaNeg_lt_one⟩
    ⟨IsPhysical.alphaPos_pos, IsPhysical.alphaPos_lt_one⟩ hbv_n hbv_p
  rw [steadyResidualPotential_def, steadyOpenCircuitVoltage_def, residualPotential_def,
    currentVoltageMap_def]
  linarith

/-- Affine dependence of `currentVoltageMap` on the external resistance $R_{\mathrm{ext}}$. -/
theorem currentVoltageMap_eq_zero_Rext_add (Rint f ιn ιp βn βp I Rext : ℝ) :
    currentVoltageMap Rint f ιn ιp βn βp I Rext =
      currentVoltageMap Rint f ιn ιp βn βp I 0 + Rext * I := by
  simp only [currentVoltageMap_def]
  ring

/-- Affine dependence of `residualPotential` on the external resistance:
$V_{\mathrm{res}}(I, R_{\mathrm{ext}}) = V_{\mathrm{res}}(I, 0) - R_{\mathrm{ext}} I$. -/
theorem residualPotential_eq_zero_Rext_sub (V00 Rint f ιn ιp βn βp I Rext : ℝ) :
    residualPotential V00 Rint f ιn ιp βn βp I Rext =
      residualPotential V00 Rint f ιn ιp βn βp I 0 - Rext * I := by
  simp only [residualPotential_def, currentVoltageMap_def]
  ring

/-- Continuity of $I \mapsto g(I, R_{\mathrm{ext}})$ on $\mathbb{R}$ for
$\beta_n, \beta_p \in (0, 1)$. -/
theorem continuous_currentVoltageMap (Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (Rext : ℝ) :
    Continuous (fun I ↦ currentVoltageMap Rint f ιn ιp βn βp I Rext) := by
  have hn : Continuous (fun I ↦ Real.argBsinh (I / ιn) βn) :=
    (Real.continuous_argBsinh hβn).comp (by fun_prop)
  have hp : Continuous (fun I ↦ Real.argBsinh (I / ιp) βp) :=
    (Real.continuous_argBsinh hβp).comp (by fun_prop)
  have hrew : (fun I ↦ currentVoltageMap Rint f ιn ιp βn βp I Rext) =
      fun I ↦ (Rext + Rint) * I +
        2 / f * (Real.argBsinh (I / ιn) βn + Real.argBsinh (I / ιp) βp) := by
    ext I
    exact currentVoltageMap_def Rint f ιn ιp βn βp I Rext
  rw [hrew]
  fun_prop

/-- Continuity of $I \mapsto V_{\mathrm{res}}(I, R_{\mathrm{ext}})$ on $\mathbb{R}$ for
$\beta_n, \beta_p \in (0, 1)$. -/
theorem continuous_residualPotential (V00 Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (Rext : ℝ) :
    Continuous (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext) := by
  have hc := continuous_currentVoltageMap Rint f ιn ιp hβn hβp Rext
  have hrew : (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext) =
      fun I ↦ V00 - currentVoltageMap Rint f ιn ιp βn βp I Rext := by
    ext I
    exact residualPotential_def V00 Rint f ιn ιp βn βp I Rext
  rw [hrew]
  fun_prop

/-- Derivative of $s \mapsto g(s, R_{\mathrm{ext}})$ at $I$ for $\beta_n, \beta_p \in (0, 1)$. -/
theorem hasDerivAt_currentVoltageMap (Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (I Rext : ℝ) :
    HasDerivAt (fun s ↦ currentVoltageMap Rint f ιn ιp βn βp s Rext)
      ((Rext + Rint) + 2 / f *
        (((2 * βn - 1) * (I / ιn) + Real.bcosh (Real.argBsinh (I / ιn) βn) βn)⁻¹ / ιn +
          ((2 * βp - 1) * (I / ιp) + Real.bcosh (Real.argBsinh (I / ιp) βp) βp)⁻¹ / ιp)) I := by
  have hlin : HasDerivAt (fun s ↦ (Rext + Rint) * s) (Rext + Rint) I := by
    simpa only [mul_one] using (hasDerivAt_id' I).const_mul (Rext + Rint)
  have hn : HasDerivAt (fun s ↦ Real.argBsinh (s / ιn) βn)
      (((2 * βn - 1) * (I / ιn) + Real.bcosh (Real.argBsinh (I / ιn) βn) βn)⁻¹ / ιn) I := by
    have hc := (Real.hasDerivAt_argBsinh hβn (I / ιn)).comp I ((hasDerivAt_id' I).div_const ιn)
    exact hc.congr_deriv (by ring)
  have hp : HasDerivAt (fun s ↦ Real.argBsinh (s / ιp) βp)
      (((2 * βp - 1) * (I / ιp) + Real.bcosh (Real.argBsinh (I / ιp) βp) βp)⁻¹ / ιp) I := by
    have hc := (Real.hasDerivAt_argBsinh hβp (I / ιp)).comp I ((hasDerivAt_id' I).div_const ιp)
    exact hc.congr_deriv (by ring)
  simpa only [currentVoltageMap_def] using hlin.fun_add ((hn.fun_add hp).const_mul (2 / f))

/-- Derivative of $s \mapsto V_{\mathrm{res}}(s, R_{\mathrm{ext}})$ at $I$ for
$\beta_n, \beta_p \in (0, 1)$. -/
theorem hasDerivAt_residualPotential (V00 Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (I Rext : ℝ) :
    HasDerivAt (fun s ↦ residualPotential V00 Rint f ιn ιp βn βp s Rext)
      (-((Rext + Rint) + 2 / f *
        (((2 * βn - 1) * (I / ιn) + Real.bcosh (Real.argBsinh (I / ιn) βn) βn)⁻¹ / ιn +
          ((2 * βp - 1) * (I / ιp) + Real.bcosh (Real.argBsinh (I / ιp) βp) βp)⁻¹ / ιp))) I := by
  simpa only [residualPotential_def, zero_sub] using
    (hasDerivAt_const I V00).fun_sub (hasDerivAt_currentVoltageMap Rint f ιn ιp hβn hβp I Rext)

/-- Differentiability of $I \mapsto g(I, R_{\mathrm{ext}})$ on $\mathbb{R}$ for
$\beta_n, \beta_p \in (0, 1)$. -/
theorem differentiable_currentVoltageMap (Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (Rext : ℝ) :
    Differentiable ℝ (fun I ↦ currentVoltageMap Rint f ιn ιp βn βp I Rext) :=
  fun I ↦ (hasDerivAt_currentVoltageMap Rint f ιn ιp hβn hβp I Rext).differentiableAt

/-- Differentiability of $I \mapsto V_{\mathrm{res}}(I, R_{\mathrm{ext}})$ on $\mathbb{R}$ for
$\beta_n, \beta_p \in (0, 1)$. -/
theorem differentiable_residualPotential (V00 Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (Rext : ℝ) :
    Differentiable ℝ (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext) :=
  fun I ↦ (hasDerivAt_residualPotential V00 Rint f ιn ιp hβn hβp I Rext).differentiableAt

/-- Pointwise derivative formula for $s \mapsto V_{\mathrm{res}}(s, R_{\mathrm{ext}})$ at $I$ when
$\beta_n, \beta_p \in (0, 1)$. -/
theorem deriv_residualPotential (V00 Rint f ιn ιp : ℝ) {βn βp : ℝ}
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (I Rext : ℝ) :
    deriv (fun s ↦ residualPotential V00 Rint f ιn ιp βn βp s Rext) I =
      -((Rext + Rint) + 2 / f *
        (((2 * βn - 1) * (I / ιn) + Real.bcosh (Real.argBsinh (I / ιn) βn) βn)⁻¹ / ιn +
          ((2 * βp - 1) * (I / ιp) + Real.bcosh (Real.argBsinh (I / ιp) βp) βp)⁻¹ / ιp)) :=
  (hasDerivAt_residualPotential V00 Rint f ιn ιp hβn hβp I Rext).deriv

/-- Strict negativity of $\partial_I V_{\mathrm{res}}(I, R_{\mathrm{ext}}) < 0$ for $f > 0$,
$R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$, and
$R_{\mathrm{ext}} \ge 0$. -/
theorem deriv_residualPotential_neg (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) (I : ℝ) :
    deriv (fun s ↦ residualPotential V00 Rint f ιn ιp βn βp s Rext) I < 0 := by
  rw [deriv_residualPotential V00 Rint f ιn ιp hβn hβp I Rext, neg_lt_zero]
  have hdn : 0 < ((2 * βn - 1) * (I / ιn) + Real.bcosh (Real.argBsinh (I / ιn) βn) βn)⁻¹ := by
    rw [← Real.deriv_argBsinh hβn]
    exact Real.deriv_argBsinh_pos hβn (I / ιn)
  have hdp : 0 < ((2 * βp - 1) * (I / ιp) + Real.bcosh (Real.argBsinh (I / ιp) βp) βp)⁻¹ := by
    rw [← Real.deriv_argBsinh hβp]
    exact Real.deriv_argBsinh_pos hβp (I / ιp)
  have hpos : 0 < 2 / f *
      (((2 * βn - 1) * (I / ιn) + Real.bcosh (Real.argBsinh (I / ιn) βn) βn)⁻¹ / ιn +
        ((2 * βp - 1) * (I / ιp) + Real.bcosh (Real.argBsinh (I / ιp) βp) βp)⁻¹ / ιp) :=
    mul_pos (div_pos zero_lt_two hf) (add_pos (div_pos hdn hιn) (div_pos hdp hιp))
  linarith

/-- Strict decrease of $I \mapsto V_{\mathrm{res}}(I, R_{\mathrm{ext}})$ on $\mathbb{R}$ for
$f > 0$, $R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$,
and $R_{\mathrm{ext}} \ge 0$. -/
theorem strictAnti_residualPotential (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    StrictAnti (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext) :=
  strictAnti_of_deriv_neg (deriv_residualPotential_neg V00 hf hRint hιn hιp hβn hβp hRext)

/-- Infinite positive limit $\lim_{I \to +\infty} g(I, R_{\mathrm{ext}}) = +\infty$ for $f > 0$,
$R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$, and
$R_{\mathrm{ext}} \ge 0$. -/
theorem tendsto_currentVoltageMap_atTop {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Filter.Tendsto (fun I ↦ currentVoltageMap Rint f ιn ιp βn βp I Rext)
      Filter.atTop Filter.atTop := by
  have hn : Tendsto (fun I ↦ Real.argBsinh (I / ιn) βn) atTop atTop :=
    (Real.tendsto_argBsinh_atTop hβn).comp (tendsto_id.atTop_div_const hιn)
  have hp : Tendsto (fun I ↦ Real.argBsinh (I / ιp) βp) atTop atTop :=
    (Real.tendsto_argBsinh_atTop hβp).comp (tendsto_id.atTop_div_const hιp)
  have hbv : Tendsto (fun I ↦ 2 / f * (Real.argBsinh (I / ιn) βn + Real.argBsinh (I / ιp) βp))
      atTop atTop :=
    (hn.atTop_add_atTop hp).const_mul_atTop (div_pos zero_lt_two hf)
  refine tendsto_atTop_mono' atTop ?_ hbv
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with I hI
  rw [currentVoltageMap_def]
  have hlin : 0 ≤ (Rext + Rint) * I := mul_nonneg (add_nonneg hRext hRint) hI
  linarith

/-- Infinite negative limit $\lim_{I \to -\infty} g(I, R_{\mathrm{ext}}) = -\infty$ for $f > 0$,
$R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$, and
$R_{\mathrm{ext}} \ge 0$. -/
theorem tendsto_currentVoltageMap_atBot {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Filter.Tendsto (fun I ↦ currentVoltageMap Rint f ιn ιp βn βp I Rext)
      Filter.atBot Filter.atBot := by
  have hn : Tendsto (fun I ↦ Real.argBsinh (I / ιn) βn) atBot atBot :=
    (Real.tendsto_argBsinh_atBot hβn).comp (tendsto_id.atBot_div_const hιn)
  have hp : Tendsto (fun I ↦ Real.argBsinh (I / ιp) βp) atBot atBot :=
    (Real.tendsto_argBsinh_atBot hβp).comp (tendsto_id.atBot_div_const hιp)
  have hbv : Tendsto (fun I ↦ 2 / f * (Real.argBsinh (I / ιn) βn + Real.argBsinh (I / ιp) βp))
      atBot atBot :=
    (hn.atBot_add_atBot hp).const_mul_atBot (div_pos zero_lt_two hf)
  refine tendsto_atBot_mono' atBot ?_ hbv
  filter_upwards [eventually_le_atBot (0 : ℝ)] with I hI
  rw [currentVoltageMap_def]
  have hlin : (Rext + Rint) * I ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hRext hRint) hI
  linarith

/-- Infinite positive limit $\lim_{I \to -\infty} V_{\mathrm{res}}(I, R_{\mathrm{ext}}) = +\infty$
for $f > 0$, $R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$,
and $R_{\mathrm{ext}} \ge 0$. -/
theorem tendsto_residualPotential_atBot_atTop (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Filter.Tendsto (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext)
      Filter.atBot Filter.atTop := by
  have hneg : Tendsto (fun I ↦ -currentVoltageMap Rint f ιn ιp βn βp I Rext) atBot atTop :=
    tendsto_neg_atBot_atTop.comp
      (tendsto_currentVoltageMap_atBot hf hRint hιn hιp hβn hβp hRext)
  simpa only [residualPotential_def, sub_eq_add_neg] using tendsto_const_nhds.add_atTop hneg

/-- Infinite negative limit $\lim_{I \to +\infty} V_{\mathrm{res}}(I, R_{\mathrm{ext}}) = -\infty$
for $f > 0$, $R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$,
and $R_{\mathrm{ext}} \ge 0$. -/
theorem tendsto_residualPotential_atTop_atBot (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Filter.Tendsto (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext)
      Filter.atTop Filter.atBot := by
  have hneg : Tendsto (fun I ↦ -currentVoltageMap Rint f ιn ιp βn βp I Rext) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_currentVoltageMap_atTop hf hRint hιn hιp hβn hβp hRext)
  simpa only [residualPotential_def, sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg

/-- Global bijectivity of $I \mapsto V_{\mathrm{res}}(I, R_{\mathrm{ext}})$ from $\mathbb{R}$ onto
$\mathbb{R}$ for $f > 0$, $R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$,
$\beta_n, \beta_p \in (0, 1)$, and $R_{\mathrm{ext}} \ge 0$. -/
theorem bijective_residualPotential (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Function.Bijective (fun I ↦ residualPotential V00 Rint f ιn ιp βn βp I Rext) := by
  refine ⟨(strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp hRext).injective, ?_⟩
  have hcont_neg : Continuous (fun I ↦ -residualPotential V00 Rint f ιn ιp βn βp I Rext) := by
    have hc := continuous_residualPotential V00 Rint f ιn ιp hβn hβp Rext
    fun_prop
  have htop : Tendsto (fun I ↦ -residualPotential V00 Rint f ιn ιp βn βp I Rext) atTop atTop :=
    tendsto_neg_atBot_atTop.comp
      (tendsto_residualPotential_atTop_atBot V00 hf hRint hιn hιp hβn hβp hRext)
  have hbot : Tendsto (fun I ↦ -residualPotential V00 Rint f ιn ιp βn βp I Rext) atBot atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_residualPotential_atBot_atTop V00 hf hRint hιn hιp hβn hβp hRext)
  intro y
  obtain ⟨I, hI⟩ := hcont_neg.surjective htop hbot (-y)
  exact ⟨I, neg_injective hI⟩

/-- Existence and uniqueness of the equilibrium current intensity $\overline{I} \in \mathbb{R}$
solving $V_{\mathrm{res}}(\overline{I}, R_{\mathrm{ext}}) = 0$ for any $R_{\mathrm{ext}} \ge 0$
(with $f > 0$, $R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, and
$\beta_n, \beta_p \in (0, 1)$). -/
theorem existsUnique_residualPotential_eq_zero (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    ∃! I : ℝ, residualPotential V00 Rint f ιn ιp βn βp I Rext = 0 :=
  (bijective_residualPotential V00 hf hRint hιn hιp hβn hβp hRext).existsUnique 0

/-- Unique equilibrium current intensity $\overline{I}$ solving
$V_{\mathrm{res}}(\overline{I}, R_{\mathrm{ext}}) = 0$ under the physical parameter bounds
($f > 0$, $R_{\mathrm{int}} \ge 0$, $\iota_n > 0$, $\iota_p > 0$, $\beta_n, \beta_p \in (0, 1)$,
$R_{\mathrm{ext}} \ge 0$), defaulting to $0$ outside that domain. -/
noncomputable def equilibriumIntensity (V00 Rint f ιn ιp βn βp Rext : ℝ) : ℝ :=
  if h : 0 < f ∧ 0 ≤ Rint ∧ 0 < ιn ∧ 0 < ιp ∧
      βn ∈ Set.Ioo 0 1 ∧ βp ∈ Set.Ioo 0 1 ∧ 0 ≤ Rext then
    (existsUnique_residualPotential_eq_zero V00 h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose
  else 0

/-- Explicit definition of `equilibriumIntensity`. -/
theorem equilibriumIntensity_def (V00 Rint f ιn ιp βn βp Rext : ℝ) :
    equilibriumIntensity V00 Rint f ιn ιp βn βp Rext =
      if h : 0 < f ∧ 0 ≤ Rint ∧ 0 < ιn ∧ 0 < ιp ∧
          βn ∈ Set.Ioo 0 1 ∧ βp ∈ Set.Ioo 0 1 ∧ 0 ≤ Rext then
        (existsUnique_residualPotential_eq_zero V00 h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose
      else 0 :=
  rfl

/-- `equilibriumIntensity` satisfies $V_{\mathrm{res}}(\overline{I}, R_{\mathrm{ext}}) = 0$. -/
@[simp, grind =]
theorem residualPotential_equilibriumIntensity (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    residualPotential V00 Rint f ιn ιp βn βp
      (equilibriumIntensity V00 Rint f ιn ιp βn βp Rext) Rext = 0 := by
  have h : 0 < f ∧ 0 ≤ Rint ∧ 0 < ιn ∧ 0 < ιp ∧
      βn ∈ Set.Ioo 0 1 ∧ βp ∈ Set.Ioo 0 1 ∧ 0 ≤ Rext :=
    ⟨hf, hRint, hιn, hιp, hβn, hβp, hRext⟩
  rw [equilibriumIntensity_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_residualPotential_eq_zero V00 hf hRint hιn hιp hβn hβp hRext).choose_spec.1

/-- Characterization of the unique root: $I = \overline{I}$ if and only if
$V_{\mathrm{res}}(I, R_{\mathrm{ext}}) = 0$. -/
theorem eq_equilibriumIntensity_iff {V00 Rint f ιn ιp βn βp Rext I : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    I = equilibriumIntensity V00 Rint f ιn ιp βn βp Rext ↔
      residualPotential V00 Rint f ιn ιp βn βp I Rext = 0 := by
  refine ⟨fun hI ↦ by
      rw [hI]
      exact residualPotential_equilibriumIntensity V00 hf hRint hιn hιp hβn hβp hRext,
    fun hzero ↦ ?_⟩
  apply (strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp hRext).injective
  dsimp only
  rw [hzero, residualPotential_equilibriumIntensity V00 hf hRint hιn hιp hβn hβp hRext]

/-- Cell-specialized existence and uniqueness of the steady-state equilibrium intensity solving
`P.steadyResidualPotential Uext Δc ιn ιp I Rext = 0` for any physically admissible cell with
$\iota_n > 0$, $\iota_p > 0$, and $R_{\mathrm{ext}} \ge 0$. -/
theorem CellParams.existsUnique_steadyResidualPotential_eq_zero (P : CellParams) [P.IsPhysical]
    (Uext Δc : ℝ) {ιn ιp Rext : ℝ} (hιn : 0 < ιn) (hιp : 0 < ιp) (hRext : 0 ≤ Rext) :
    ∃! I : ℝ, P.steadyResidualPotential Uext Δc ιn ιp I Rext = 0 :=
  existsUnique_residualPotential_eq_zero (P.steadyOpenCircuitVoltage Uext Δc)
    IsPhysical.invThermalPotential_pos P.internalResistance_pos.le hιn hιp
    ⟨IsPhysical.alphaNeg_pos, IsPhysical.alphaNeg_lt_one⟩
    ⟨P.one_sub_alphaPos_pos, by linarith [IsPhysical.alphaPos_pos (P := P)]⟩ hRext

/-! ### 3. Critical Singular Limits and Open-Circuit Charge-Discharge Achievability -/

/-- Divergence $g(I_0, R_{\mathrm{ext}}) \to +\infty$ as the anode exchange amplitude
$\iota_n \to 0^+$ at any fixed positive target intensity $I_0 > 0$ ($f > 0$,
$\beta_n \in (0, 1)$). -/
theorem tendsto_currentVoltageMap_iotaNeg_nhdsGT_zero_atTop (Rint : ℝ) {f : ℝ} (hf : 0 < f)
    (ιp : ℝ) {βn : ℝ} (hβn : βn ∈ Set.Ioo 0 1) (βp : ℝ) {I0 : ℝ} (hI0 : 0 < I0) (Rext : ℝ) :
    Filter.Tendsto (fun ιn ↦ currentVoltageMap Rint f ιn ιp βn βp I0 Rext)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hquot : Tendsto (fun ιn : ℝ ↦ I0 / ιn) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hI0
  have harg : Tendsto (fun ιn : ℝ ↦ Real.argBsinh (I0 / ιn) βn) (𝓝[>] 0) atTop :=
    (Real.tendsto_argBsinh_atTop hβn).comp hquot
  have hsum : Tendsto
      (fun ιn : ℝ ↦ 2 / f * (Real.argBsinh (I0 / ιn) βn + Real.argBsinh (I0 / ιp) βp))
      (𝓝[>] 0) atTop :=
    (harg.atTop_add tendsto_const_nhds).const_mul_atTop (div_pos zero_lt_two hf)
  simpa only [currentVoltageMap_def] using tendsto_const_nhds.add_atTop hsum

/-- Divergence $V_{\mathrm{res}}(I_0, R_{\mathrm{ext}}) \to -\infty$ as $\iota_n \to 0^+$ at any
fixed positive target intensity $I_0 > 0$ ($f > 0$, $\beta_n \in (0, 1)$). -/
theorem tendsto_residualPotential_iotaNeg_nhdsGT_zero_atBot (V00 Rint : ℝ) {f : ℝ} (hf : 0 < f)
    (ιp : ℝ) {βn : ℝ} (hβn : βn ∈ Set.Ioo 0 1) (βp : ℝ) {I0 : ℝ} (hI0 : 0 < I0) (Rext : ℝ) :
    Filter.Tendsto (fun ιn ↦ residualPotential V00 Rint f ιn ιp βn βp I0 Rext)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hneg : Tendsto (fun ιn ↦ -currentVoltageMap Rint f ιn ιp βn βp I0 Rext) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_currentVoltageMap_iotaNeg_nhdsGT_zero_atTop Rint hf ιp hβn βp hI0 Rext)
  simpa only [residualPotential_def, sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg

/-- Divergence $g(I_0, R_{\mathrm{ext}}) \to +\infty$ as the cathode exchange amplitude
$\iota_p \to 0^+$ at any fixed positive target intensity $I_0 > 0$ ($f > 0$,
$\beta_p \in (0, 1)$). -/
theorem tendsto_currentVoltageMap_iotaPos_nhdsGT_zero_atTop (Rint : ℝ) {f : ℝ} (hf : 0 < f)
    (ιn βn : ℝ) {βp : ℝ} (hβp : βp ∈ Set.Ioo 0 1) {I0 : ℝ} (hI0 : 0 < I0) (Rext : ℝ) :
    Filter.Tendsto (fun ιp ↦ currentVoltageMap Rint f ιn ιp βn βp I0 Rext)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hcomm : (fun ιp ↦ currentVoltageMap Rint f ιn ιp βn βp I0 Rext) =
      fun ιp ↦ currentVoltageMap Rint f ιp ιn βp βn I0 Rext := by
    ext ιp
    simp only [currentVoltageMap_def]
    ring
  rw [hcomm]
  exact tendsto_currentVoltageMap_iotaNeg_nhdsGT_zero_atTop Rint hf ιn hβp βn hI0 Rext

/-- Divergence $V_{\mathrm{res}}(I_0, R_{\mathrm{ext}}) \to -\infty$ as $\iota_p \to 0^+$ at any
fixed positive target intensity $I_0 > 0$ ($f > 0$, $\beta_p \in (0, 1)$). -/
theorem tendsto_residualPotential_iotaPos_nhdsGT_zero_atBot (V00 Rint : ℝ) {f : ℝ} (hf : 0 < f)
    (ιn βn : ℝ) {βp : ℝ} (hβp : βp ∈ Set.Ioo 0 1) {I0 : ℝ} (hI0 : 0 < I0) (Rext : ℝ) :
    Filter.Tendsto (fun ιp ↦ residualPotential V00 Rint f ιn ιp βn βp I0 Rext)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hneg : Tendsto (fun ιp ↦ -currentVoltageMap Rint f ιn ιp βn βp I0 Rext) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_currentVoltageMap_iotaPos_nhdsGT_zero_atTop Rint hf ιn βn hβp hI0 Rext)
  simpa only [residualPotential_def, sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg

private lemma tendsto_residualPotential_iotaNeg_nhdsGT_zero_atTop_of_neg
    (V00 Rint : ℝ) {f : ℝ} (hf : 0 < f) (ιp : ℝ) {βn : ℝ} (hβn : βn ∈ Set.Ioo 0 1) (βp : ℝ)
    {I0 : ℝ} (hI0 : I0 < 0) (Rext : ℝ) :
    Filter.Tendsto (fun ιn ↦ residualPotential V00 Rint f ιn ιp βn βp I0 Rext)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hquot : Tendsto (fun ιn : ℝ ↦ I0 / ιn) (𝓝[>] 0) atBot := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hI0
  have harg : Tendsto (fun ιn : ℝ ↦ Real.argBsinh (I0 / ιn) βn) (𝓝[>] 0) atBot :=
    (Real.tendsto_argBsinh_atBot hβn).comp hquot
  have hsum : Tendsto
      (fun ιn : ℝ ↦ -(2 / f * (Real.argBsinh (I0 / ιn) βn + Real.argBsinh (I0 / ιp) βp)))
      (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp
      ((tendsto_atBot_add_const_right _ (Real.argBsinh (I0 / ιp) βp) harg).const_mul_atBot
        (div_pos zero_lt_two hf))
  have hrew : (fun ιn ↦ residualPotential V00 Rint f ιn ιp βn βp I0 Rext) =
      fun ιn ↦ (V00 - (Rext + Rint) * I0) +
        -(2 / f * (Real.argBsinh (I0 / ιn) βn + Real.argBsinh (I0 / ιp) βp)) := by
    ext ιn
    simp only [residualPotential_def, currentVoltageMap_def]
    ring
  rw [hrew]
  exact tendsto_const_nhds.add_atTop hsum

/-- Collapse of the unique equilibrium current intensity $\overline{I} \to 0$ in the critical
singular limit $\iota_n \to 0^+$ (for fixed $\iota_p > 0$, $f > 0$, $R_{\mathrm{int}} \ge 0$,
$\beta_n, \beta_p \in (0, 1)$, and $R_{\mathrm{ext}} \ge 0$). -/
theorem tendsto_equilibriumIntensity_iotaNeg_nhdsGT_zero (V00 : ℝ) {Rint f ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Filter.Tendsto (fun ιn ↦ equilibriumIntensity V00 Rint f ιn ιp βn βp Rext)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhi := (tendsto_residualPotential_iotaNeg_nhdsGT_zero_atBot V00 Rint hf ιp hβn βp hε
    Rext).eventually (eventually_lt_atBot 0)
  have hlo := (tendsto_residualPotential_iotaNeg_nhdsGT_zero_atTop_of_neg V00 Rint hf ιp hβn βp
    (neg_lt_zero.mpr hε) Rext).eventually (eventually_gt_atTop 0)
  filter_upwards [self_mem_nhdsWithin, hhi, hlo] with ιn hιn hres_pos_ε hres_neg_ε
  have hιn_pos : 0 < ιn := hιn
  have hanti := strictAnti_residualPotential V00 hf hRint hιn_pos hιp hβn hβp hRext
  have hroot := residualPotential_equilibriumIntensity V00 hf hRint hιn_pos hιp hβn hβp hRext
  have hlt_ε : equilibriumIntensity V00 Rint f ιn ιp βn βp Rext < ε := by
    by_contra! hge
    linarith [hanti.antitone hge]
  have hgt_neg_ε : -ε < equilibriumIntensity V00 Rint f ιn ιp βn βp Rext := by
    by_contra! hle
    linarith [hanti.antitone hle]
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨hgt_neg_ε, hlt_ε⟩

/-- Collapse of the unique equilibrium current intensity $\overline{I} \to 0$ in the critical
singular limit $\iota_p \to 0^+$ (for fixed $\iota_n > 0$, $f > 0$, $R_{\mathrm{int}} \ge 0$,
$\beta_n, \beta_p \in (0, 1)$, and $R_{\mathrm{ext}} \ge 0$). -/
theorem tendsto_equilibriumIntensity_iotaPos_nhdsGT_zero (V00 : ℝ) {Rint f ιn βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    Filter.Tendsto (fun ιp ↦ equilibriumIntensity V00 Rint f ιn ιp βn βp Rext)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hsymm : ∀ᶠ ιp in 𝓝[>] (0 : ℝ),
      equilibriumIntensity V00 Rint f ιn ιp βn βp Rext =
        equilibriumIntensity V00 Rint f ιp ιn βp βn Rext := by
    filter_upwards [self_mem_nhdsWithin] with ιp hιp
    have hιp_pos : 0 < ιp := hιp
    rw [eq_equilibriumIntensity_iff hf hRint hιp_pos hιn hβp hβn hRext]
    have hcomm : residualPotential V00 Rint f ιp ιn βp βn
        (equilibriumIntensity V00 Rint f ιn ιp βn βp Rext) Rext =
        residualPotential V00 Rint f ιn ιp βn βp
          (equilibriumIntensity V00 Rint f ιn ιp βn βp Rext) Rext := by
      simp only [residualPotential_def, currentVoltageMap_def]
      ring
    rw [hcomm]
    exact residualPotential_equilibriumIntensity V00 hf hRint hιn hιp_pos hβn hβp hRext
  exact (tendsto_equilibriumIntensity_iotaNeg_nhdsGT_zero V00 hf hRint hιn hβp hβn hRext).congr'
    (EventuallyEq.symm hsymm)

/-- Depletion limit of the anode exchange amplitude: for a physically admissible cell and
$c_{en} > 0$, as $c_n \to 0^+$, `P.iotaNeg c_n c_en` converges to $0$ through strictly positive
values (`nhdsWithin 0 (Set.Ioi 0)`). -/
theorem CellParams.tendsto_iotaNeg_nhdsGT_zero (P : CellParams) [P.IsPhysical] {c_en : ℝ}
    (hc_en : 0 < c_en) :
    Filter.Tendsto (fun c_n ↦ P.iotaNeg c_n c_en)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hcont : Continuous (fun c_n ↦ P.iotaNeg c_n c_en) := by
    have h1 : 0 ≤ 1 - P.alphaNeg := P.one_sub_alphaNeg_pos.le
    have hrew : (fun c_n ↦ P.iotaNeg c_n c_en) = fun c_n ↦
        2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg * P.rateNeg *
          c_en ^ P.alphaNeg * (c_n * (P.maxConcNeg - c_n)) ^ (1 - P.alphaNeg) := by
      ext c_n
      exact P.iotaNeg_def c_n c_en
    rw [hrew]
    fun_prop
  have hnhds : Tendsto (fun c_n ↦ P.iotaNeg c_n c_en) (𝓝[>] 0) (𝓝 0) := by
    simpa only [P.iotaNeg_zero_left c_en] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnhds ?_
  have hlt : Set.Iio P.maxConcNeg ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds IsPhysical.maxConcNeg_pos)
  filter_upwards [self_mem_nhdsWithin, hlt] with c_n hc_pos hc_max
  exact P.iotaNeg_pos hc_pos hc_max hc_en

/-- Depletion limit of the cathode exchange amplitude: for a physically admissible cell and
$c_{ep} > 0$, as $c_p \to 0^+$, `P.iotaPos c_p c_ep` converges to $0$ through strictly positive
values (`nhdsWithin 0 (Set.Ioi 0)`). -/
theorem CellParams.tendsto_iotaPos_nhdsGT_zero (P : CellParams) [P.IsPhysical] {c_ep : ℝ}
    (hc_ep : 0 < c_ep) :
    Filter.Tendsto (fun c_p ↦ P.iotaPos c_p c_ep)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hcont : Continuous (fun c_p ↦ P.iotaPos c_p c_ep) := by
    have h1 : 0 ≤ 1 - P.alphaPos := P.one_sub_alphaPos_pos.le
    have hrew : (fun c_p ↦ P.iotaPos c_p c_ep) = fun c_p ↦
        2 * P.faraday * P.area * P.lenPos * P.activeAreaPos * P.ratePos *
          c_ep ^ P.alphaPos * (c_p * (P.maxConcPos - c_p)) ^ (1 - P.alphaPos) := by
      ext c_p
      exact P.iotaPos_def c_p c_ep
    rw [hrew]
    fun_prop
  have hnhds : Tendsto (fun c_p ↦ P.iotaPos c_p c_ep) (𝓝[>] 0) (𝓝 0) := by
    simpa only [P.iotaPos_zero_left c_ep] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnhds ?_
  have hlt : Set.Iio P.maxConcPos ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds IsPhysical.maxConcPos_pos)
  filter_upwards [self_mem_nhdsWithin, hlt] with c_p hc_pos hc_max
  exact P.iotaPos_pos hc_pos hc_max hc_ep

/-- Open-circuit sign classification for discharge: $\overline{I} > 0$ if and only if
$V_{00} > 0$. -/
theorem equilibriumIntensity_pos_iff (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    0 < equilibriumIntensity V00 Rint f ιn ιp βn βp Rext ↔ 0 < V00 := by
  have hanti := strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp hRext
  rw [← hanti.lt_iff_gt, residualPotential_equilibriumIntensity V00 hf hRint hιn hιp hβn hβp hRext,
    residualPotential_zero_intensity]

/-- Open-circuit sign classification for charge: $\overline{I} < 0$ if and only if
$V_{00} < 0$. -/
theorem equilibriumIntensity_neg_iff (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    equilibriumIntensity V00 Rint f ιn ιp βn βp Rext < 0 ↔ V00 < 0 := by
  have hanti := strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp hRext
  rw [← hanti.lt_iff_gt, residualPotential_equilibriumIntensity V00 hf hRint hιn hιp hβn hβp hRext,
    residualPotential_zero_intensity]

/-- Open-circuit equilibrium characterization: $\overline{I} = 0$ if and only if $V_{00} = 0$. -/
theorem equilibriumIntensity_eq_zero_iff (V00 : ℝ) {Rint f ιn ιp βn βp Rext : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hRext : 0 ≤ Rext) :
    equilibriumIntensity V00 Rint f ιn ιp βn βp Rext = 0 ↔ V00 = 0 := by
  rw [eq_comm, eq_equilibriumIntensity_iff hf hRint hιn hιp hβn hβp hRext,
    residualPotential_zero_intensity]

/-- Short-circuit ($R_{\mathrm{ext}} = 0$) extremal equilibrium intensity
$I_{\mathrm{Max}} = \overline{I}(0)$ solving $V_{\mathrm{res}}(I_{\mathrm{Max}}, 0) = 0$. -/
noncomputable def maxIntensity (V00 Rint f ιn ιp βn βp : ℝ) : ℝ :=
  equilibriumIntensity V00 Rint f ιn ιp βn βp 0

/-- Explicit definition of `maxIntensity`. -/
theorem maxIntensity_def (V00 Rint f ιn ιp βn βp : ℝ) :
    maxIntensity V00 Rint f ιn ιp βn βp = equilibriumIntensity V00 Rint f ιn ιp βn βp 0 :=
  rfl

/-- `maxIntensity` solves the short-circuit residual equation
$V_{\mathrm{res}}(I_{\mathrm{Max}}, 0) = 0$. -/
@[simp, grind =]
theorem residualPotential_maxIntensity (V00 : ℝ) {Rint f ιn ιp βn βp : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) :
    residualPotential V00 Rint f ιn ιp βn βp (maxIntensity V00 Rint f ιn ιp βn βp) 0 = 0 :=
  residualPotential_equilibriumIntensity V00 hf hRint hιn hιp hβn hβp le_rfl

/-- Positivity characterization of `maxIntensity`: $I_{\mathrm{Max}} > 0 \iff V_{00} > 0$. -/
theorem maxIntensity_pos_iff (V00 : ℝ) {Rint f ιn ιp βn βp : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) :
    0 < maxIntensity V00 Rint f ιn ιp βn βp ↔ 0 < V00 :=
  equilibriumIntensity_pos_iff V00 hf hRint hιn hιp hβn hβp le_rfl

/-- Negativity characterization of `maxIntensity`: $I_{\mathrm{Max}} < 0 \iff V_{00} < 0$. -/
theorem maxIntensity_neg_iff (V00 : ℝ) {Rint f ιn ιp βn βp : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) :
    maxIntensity V00 Rint f ιn ιp βn βp < 0 ↔ V00 < 0 :=
  equilibriumIntensity_neg_iff V00 hf hRint hιn hιp hβn hβp le_rfl

/-- Vanishing characterization of `maxIntensity`: $I_{\mathrm{Max}} = 0 \iff V_{00} = 0$. -/
theorem maxIntensity_eq_zero_iff (V00 : ℝ) {Rint f ιn ιp βn βp : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) :
    maxIntensity V00 Rint f ιn ιp βn βp = 0 ↔ V00 = 0 :=
  equilibriumIntensity_eq_zero_iff V00 hf hRint hιn hιp hβn hβp le_rfl

/-- Target-intensity achievability in the discharging regime ($I_0 > 0$): a nonnegative external
resistance $R_{\mathrm{ext}} \ge 0$ realizes $V_{\mathrm{res}}(I_0, R_{\mathrm{ext}}) = 0$ if and
only if $V_{\mathrm{res}}(I_0, 0) \ge 0$, which in turn holds if and only if
$I_0 \le I_{\mathrm{Max}}$. -/
theorem discharge_achievable_iff (V00 : ℝ) {Rint f ιn ιp βn βp I0 : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hI0 : 0 < I0) :
    ((∃ Rext ≥ 0, residualPotential V00 Rint f ιn ιp βn βp I0 Rext = 0) ↔
        0 ≤ residualPotential V00 Rint f ιn ιp βn βp I0 0) ∧
      (0 ≤ residualPotential V00 Rint f ιn ιp βn βp I0 0 ↔
        I0 ≤ maxIntensity V00 Rint f ιn ιp βn βp) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨Rext, hRext, hzero⟩
    rw [residualPotential_eq_zero_Rext_sub] at hzero
    linarith [mul_nonneg hRext hI0.le]
  · intro hV0
    refine ⟨residualPotential V00 Rint f ιn ιp βn βp I0 0 / I0, div_nonneg hV0 hI0.le, ?_⟩
    rw [residualPotential_eq_zero_Rext_sub, div_mul_cancel₀ _ hI0.ne', sub_self]
  · have hanti := strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp le_rfl
    have hle : residualPotential V00 Rint f ιn ιp βn βp
          (maxIntensity V00 Rint f ιn ιp βn βp) 0 ≤
        residualPotential V00 Rint f ιn ιp βn βp I0 0 ↔
        I0 ≤ maxIntensity V00 Rint f ιn ιp βn βp :=
      hanti.le_iff_ge
    rwa [residualPotential_maxIntensity V00 hf hRint hιn hιp hβn hβp] at hle

/-- Explicit discharge equilibrium dichotomy for $V_{00} > 0$ and $I_0 > 0$: when
$V_0 = V_{\mathrm{res}}(I_0, 0) \ge 0$, the external resistance $R_{\mathrm{ext}} = V_0 / I_0 \ge 0$
achieves $V_{\mathrm{res}}(I_0, V_0 / I_0) = 0$; when $V_0 < 0$, the short-circuit equilibrium
satisfies $0 < I_{\mathrm{Max}} < I_0$ and $V_{\mathrm{res}}(I_{\mathrm{Max}}, 0) = 0$. -/
theorem discharge_equilibrium_at_target {V00 Rint f ιn ιp βn βp I0 : ℝ}
    (hV00 : 0 < V00) (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hI0 : 0 < I0) :
    (0 ≤ residualPotential V00 Rint f ιn ιp βn βp I0 0 →
        0 ≤ residualPotential V00 Rint f ιn ιp βn βp I0 0 / I0 ∧
          residualPotential V00 Rint f ιn ιp βn βp I0
            (residualPotential V00 Rint f ιn ιp βn βp I0 0 / I0) = 0) ∧
      (residualPotential V00 Rint f ιn ιp βn βp I0 0 < 0 →
        0 < maxIntensity V00 Rint f ιn ιp βn βp ∧
          maxIntensity V00 Rint f ιn ιp βn βp < I0 ∧
          residualPotential V00 Rint f ιn ιp βn βp
            (maxIntensity V00 Rint f ιn ιp βn βp) 0 = 0) := by
  refine ⟨fun hV0 ↦ ⟨div_nonneg hV0 hI0.le, ?_⟩, fun hV0 ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [residualPotential_eq_zero_Rext_sub, div_mul_cancel₀ _ hI0.ne', sub_self]
  · exact (maxIntensity_pos_iff V00 hf hRint hιn hιp hβn hβp).mpr hV00
  · have hanti := strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp le_rfl
    exact hanti.lt_iff_gt.mp
      (by rwa [residualPotential_maxIntensity V00 hf hRint hιn hιp hβn hβp])
  · exact residualPotential_maxIntensity V00 hf hRint hιn hιp hβn hβp

/-- Target-intensity achievability in the charging regime ($I_0 < 0$): a nonnegative external
resistance $R_{\mathrm{ext}} \ge 0$ realizes $V_{\mathrm{res}}(I_0, R_{\mathrm{ext}}) = 0$ if and
only if $V_{\mathrm{res}}(I_0, 0) \le 0$, which in turn holds if and only if
$I_{\mathrm{Max}} \le I_0$. -/
theorem charge_achievable_iff (V00 : ℝ) {Rint f ιn ιp βn βp I0 : ℝ}
    (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hI0 : I0 < 0) :
    ((∃ Rext ≥ 0, residualPotential V00 Rint f ιn ιp βn βp I0 Rext = 0) ↔
        residualPotential V00 Rint f ιn ιp βn βp I0 0 ≤ 0) ∧
      (residualPotential V00 Rint f ιn ιp βn βp I0 0 ≤ 0 ↔
        maxIntensity V00 Rint f ιn ιp βn βp ≤ I0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨Rext, hRext, hzero⟩
    rw [residualPotential_eq_zero_Rext_sub] at hzero
    linarith [mul_nonpos_of_nonneg_of_nonpos hRext hI0.le]
  · intro hV0
    refine ⟨residualPotential V00 Rint f ιn ιp βn βp I0 0 / I0,
      div_nonneg_of_nonpos hV0 hI0.le, ?_⟩
    rw [residualPotential_eq_zero_Rext_sub, div_mul_cancel₀ _ hI0.ne, sub_self]
  · have hanti := strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp le_rfl
    have hle : residualPotential V00 Rint f ιn ιp βn βp I0 0 ≤
          residualPotential V00 Rint f ιn ιp βn βp (maxIntensity V00 Rint f ιn ιp βn βp) 0 ↔
        maxIntensity V00 Rint f ιn ιp βn βp ≤ I0 :=
      hanti.le_iff_ge
    rwa [residualPotential_maxIntensity V00 hf hRint hιn hιp hβn hβp] at hle

/-- Explicit charge equilibrium dichotomy for $V_{00} < 0$ and $I_0 < 0$: when
$V_0 = V_{\mathrm{res}}(I_0, 0) \le 0$, the external resistance $R_{\mathrm{ext}} = V_0 / I_0 \ge 0$
achieves $V_{\mathrm{res}}(I_0, V_0 / I_0) = 0$; when $V_0 > 0$, the short-circuit equilibrium
satisfies $I_0 < I_{\mathrm{Max}} < 0$ and $V_{\mathrm{res}}(I_{\mathrm{Max}}, 0) = 0$. -/
theorem charge_equilibrium_at_target {V00 Rint f ιn ιp βn βp I0 : ℝ}
    (hV00 : V00 < 0) (hf : 0 < f) (hRint : 0 ≤ Rint) (hιn : 0 < ιn) (hιp : 0 < ιp)
    (hβn : βn ∈ Set.Ioo 0 1) (hβp : βp ∈ Set.Ioo 0 1) (hI0 : I0 < 0) :
    (residualPotential V00 Rint f ιn ιp βn βp I0 0 ≤ 0 →
        0 ≤ residualPotential V00 Rint f ιn ιp βn βp I0 0 / I0 ∧
          residualPotential V00 Rint f ιn ιp βn βp I0
            (residualPotential V00 Rint f ιn ιp βn βp I0 0 / I0) = 0) ∧
      (0 < residualPotential V00 Rint f ιn ιp βn βp I0 0 →
        I0 < maxIntensity V00 Rint f ιn ιp βn βp ∧
          maxIntensity V00 Rint f ιn ιp βn βp < 0 ∧
          residualPotential V00 Rint f ιn ιp βn βp
            (maxIntensity V00 Rint f ιn ιp βn βp) 0 = 0) := by
  refine ⟨fun hV0 ↦ ⟨div_nonneg_of_nonpos hV0 hI0.le, ?_⟩, fun hV0 ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [residualPotential_eq_zero_Rext_sub, div_mul_cancel₀ _ hI0.ne, sub_self]
  · have hanti := strictAnti_residualPotential V00 hf hRint hιn hιp hβn hβp le_rfl
    exact hanti.lt_iff_gt.mp
      (by rwa [residualPotential_maxIntensity V00 hf hRint hιn hιp hβn hβp])
  · exact (maxIntensity_neg_iff V00 hf hRint hιn hιp hβn hβp).mpr hV00
  · exact residualPotential_maxIntensity V00 hf hRint hιn hιp hβn hβp

end DoyleFullerNewman
