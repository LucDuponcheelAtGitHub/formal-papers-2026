module

/- Source paper attribution (adapted work):
   Adapted from S. Clain et al. (https://arxiv.org/abs/2609.28121); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Papers.arxiv_2609_28121.AveragingP2D
public import Papers.arxiv_2609_28121.BHyperbolic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Polynomial Spatial Reduction, Quasi-Steady Electrolyte Profiles, and Diffusion-Limited Bounds

Spatial polynomial reduction of the pseudo-two-dimensional (P2D) Doyle–Fuller–Newman battery
equations to a conservative, positivity-preserving 0D-in-space system for S. Clain, M. C. Lucas,
M. T. Malheiro, and C. M. Costa, *An efficient 0D-space conservative and positivity preserving
battery model* (`arXiv:2609.28121`).

Under a spatially constant Butler–Volmer source on each porous electrode, all current densities,
solid-phase potentials, and quasi-steady electrolyte $\mathrm{Li}^+$ concentrations have uniquely
forced polynomial spatial degrees, and global spatial nonnegativity and strict positivity across
the cell hold if and only if $I \in [I_e^-, I_e^+]$ and $I \in (I_e^-, I_e^+)$, respectively.

## Main declarations

- **Polynomial ODE characterizations for currents and solid potentials**:
  `DoyleFullerNewman.electronic_current_neg_linear_iff`,
  `DoyleFullerNewman.electronic_current_pos_linear_iff`,
  `DoyleFullerNewman.electronic_potential_neg_quadratic_iff`,
  `DoyleFullerNewman.electronic_potential_neg_collector_eq`,
  `DoyleFullerNewman.average_potential_anode_eq`,
  `DoyleFullerNewman.electronic_potential_pos_quadratic_iff`,
  `DoyleFullerNewman.electronic_potential_pos_collector_eq`,
  `DoyleFullerNewman.average_potential_cathode_eq`,
  `DoyleFullerNewman.ionic_current_neg_linear_iff`,
  `DoyleFullerNewman.ionic_current_pos_linear_iff`,
  `DoyleFullerNewman.ionic_current_sep_const_iff`.
- **Electrolyte potential profiles and subdomain potential drops**:
  `DoyleFullerNewman.potentialDropElecNeg`, `DoyleFullerNewman.potentialDropElecPos`,
  `DoyleFullerNewman.potentialDropElecSep`, `DoyleFullerNewman.electrolyte_potential_neg_profile`,
  `DoyleFullerNewman.electrolyte_potential_drop_anode_eq`,
  `DoyleFullerNewman.electrolyte_potential_pos_profile`,
  `DoyleFullerNewman.electrolyte_potential_drop_cathode_eq`,
  `DoyleFullerNewman.electrolyte_potential_sep_profile`,
  `DoyleFullerNewman.electrolyte_potential_drop_sep_eq`.
- **Quasi-steady $\mathrm{Li}^+$ concentrations, $3 \times 3$ linear system, and BVP uniqueness**:
  `DoyleFullerNewman.CellParams.molarFluxFactor`, `DoyleFullerNewman.CellParams.transportResNeg`,
  `DoyleFullerNewman.CellParams.transportResPos`, `DoyleFullerNewman.CellParams.avgElecSep`,
  `DoyleFullerNewman.CellParams.avgElecNeg`, `DoyleFullerNewman.CellParams.avgElecPos`,
  `DoyleFullerNewman.CellParams.collectorElecNeg`, `DoyleFullerNewman.CellParams.interfaceElecNeg`,
  `DoyleFullerNewman.CellParams.interfaceElecPos`, `DoyleFullerNewman.CellParams.collectorElecPos`,
  `DoyleFullerNewman.CellParams.elecConcNegProfile`,
  `DoyleFullerNewman.CellParams.elecConcSepProfile`,
  `DoyleFullerNewman.CellParams.elecConcPosProfile`, `DoyleFullerNewman.CellParams.elecConcProfile`,
  `DoyleFullerNewman.CellParams.continuous_elecConcProfile`,
  `DoyleFullerNewman.CellParams.intervalAvg_elecConcNegProfile`,
  `DoyleFullerNewman.CellParams.intervalAvg_elecConcSepProfile`,
  `DoyleFullerNewman.CellParams.intervalAvg_elecConcPosProfile`,
  `DoyleFullerNewman.CellParams.avgElec_mass_conservation`,
  `DoyleFullerNewman.CellParams.avgElec_system_iff`,
  `DoyleFullerNewman.CellParams.existsUnique_avgElec_system`,
  `DoyleFullerNewman.CellParams.elecConc_steady_bvp_iff`.
- **Diffusion-limited current bounds and global spatial positivity**:
  `DoyleFullerNewman.CellParams.collectorElecNegSlope`,
  `DoyleFullerNewman.CellParams.collectorElecPosSlopeMag`,
  `DoyleFullerNewman.CellParams.collectorElecNeg_eq_affine`,
  `DoyleFullerNewman.CellParams.collectorElecPos_eq_affine`,
  `DoyleFullerNewman.CellParams.strictMono_collectorElecNeg`,
  `DoyleFullerNewman.CellParams.strictAnti_collectorElecPos`,
  `DoyleFullerNewman.CellParams.not_antitone_collectorElecNeg`,
  `DoyleFullerNewman.CellParams.not_monotone_collectorElecPos`,
  `DoyleFullerNewman.CellParams.diffusionLimitNeg`,
  `DoyleFullerNewman.CellParams.diffusionLimitPos`,
  `DoyleFullerNewman.CellParams.diffusionLimitNeg_neg`,
  `DoyleFullerNewman.CellParams.diffusionLimitPos_pos`,
  `DoyleFullerNewman.CellParams.antitoneOn_elecConcProfile_of_nonneg`,
  `DoyleFullerNewman.CellParams.monotoneOn_elecConcProfile_of_nonpos`,
  `DoyleFullerNewman.CellParams.forall_omegaCell_elecConcProfile_nonneg_iff`,
  `DoyleFullerNewman.CellParams.forall_omegaCell_elecConcProfile_pos_iff`.
- **Solid species concentration rates, average Butler–Volmer law, and external circuit**:
  `DoyleFullerNewman.CellParams.solid_conc_neg_rate_eq`,
  `DoyleFullerNewman.CellParams.solid_conc_pos_rate_eq`,
  `DoyleFullerNewman.CellParams.solid_conc_global_rate_balance`,
  `DoyleFullerNewman.avgButlerVolmerCurrent`, `DoyleFullerNewman.externalCircuitPotential`.

## Source correspondence

- `sec1_introduction.tex` (lines 31–32): forced polynomial spatial
  degrees under spatially constant Butler–Volmer reaction rates.
- `sec4_0Dmodel.tex` (§4.2–4.8): `\label{sec:approx:BV}`, `\label{eq::ext_circuit}`.
- `sec5_steady-state.tex` (§5.1): `\label{subsec::time_conce_form}`,
  `\label{eq::electrolyte_bound}`.
- `sec6_numerical.tex` (§6.1.2, lines 38–61): diffusion-limited
  current bounds $I_e^-$ and $I_e^+$ and global electrolyte positivity.

## Formalization Notes

- In `sec6_numerical.tex` (`arXiv:2609.28121`, §6.1.2, lines 43–44),
  the bullet items swap collector subscripts $n$ and $p$: line 43 states $\hat{c}_{en,c}(I)$ is
  decreasing in $I$ with $\hat{c}_{en,c}(I_e^+) = 0$ at the cathode collector, and line 44 states
  $\hat{c}_{ep,c}(I)$ is increasing in $I$ with $\hat{c}_{en,c}(I_e^-) = 0$. Under `[P.IsPhysical]`,
  $\hat{c}_{en,c}(I)$ has positive slope and vanishes at $I_e^- < 0$, while $\hat{c}_{ep,c}(I)$ has
  negative slope and vanishes at $I_e^+ > 0$, matching line 51
  (`CellParams.collectorElecNeg_eq_affine`, `CellParams.collectorElecPos_eq_affine`,
  `CellParams.strictMono_collectorElecNeg`, `CellParams.strictAnti_collectorElecPos`,
  `CellParams.not_antitone_collectorElecNeg`, `CellParams.not_monotone_collectorElecPos`,
  `not_antitone_sampleCellParams_collectorElecNeg`,
  `not_monotone_sampleCellParams_collectorElecPos`).
- In `sec4_0Dmodel.tex` (`arXiv:2609.28121`, §4.6.1, line 137), the
  displayed positive-electrode electrolyte potential writes $\sigma_{en}$ instead of $\sigma_{ep}$;
  line 143 (`\eqref{eq::potential_drop_cathode}`) uses $\sigma_{ep}$, formalized in
  `electrolyte_potential_pos_profile`.
-/

@[expose] public section

namespace DoyleFullerNewman

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Polynomial ODE Uniqueness for Currents and Solid Potentials -/

private lemma eq_on_Icc_of_hasDerivWithinAt_eq {u v f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : c ∈ Set.Icc a b)
    (hu : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (f x) (Set.Icc a b) x)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt v (f x) (Set.Icc a b) x)
    (huv : u c = v c) : ∀ x ∈ Set.Icc a b, u x = v x := by
  let d : ℝ → ℝ := fun x ↦ u x - v x
  have hd_within : ∀ x ∈ Set.Icc a b, HasDerivWithinAt d 0 (Set.Icc a b) x := fun x hx ↦
    ((hu x hx).sub (hv x hx)).congr_deriv (sub_self _)
  have hcont : ContinuousOn d (Set.Icc a b) := fun x hx ↦ (hd_within x hx).continuousWithinAt
  have hd_at : ∀ y ∈ Set.Ioo a b, HasDerivAt d 0 y := fun y hy ↦
    (hd_within y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hdc : d c = 0 := sub_eq_zero.mpr huv
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · obtain ⟨y, _, hslope⟩ := exists_hasDerivAt_eq_slope d (fun _ ↦ (0 : ℝ)) hxc
      (hcont.mono (Icc_subset_Icc hx.1 hc.2)) (fun y hy ↦ hd_at y (Ioo_subset_Ioo hx.1 hc.2 hy))
    have hsub := (div_eq_iff (sub_ne_zero.mpr hxc.ne')).mp hslope.symm
    dsimp [d] at hsub hdc; linarith
  · exact huv
  · have hab' : a < b := hab.lt_of_ne (by linarith [hc.1, hx.2])
    obtain ⟨y, _, hslope⟩ := exists_hasDerivAt_eq_slope d (fun _ ↦ (0 : ℝ)) hcx
      (hcont.mono (Icc_subset_Icc hc.1 hx.2))
      (fun y hy ↦ hd_at y ⟨lt_of_le_of_lt hc.1 hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
    have hsub := (div_eq_iff (sub_ne_zero.mpr hcx.ne')).mp hslope.symm
    dsimp [d] at hsub hdc; linarith [hab']

private lemma hasDerivWithinAt_iff_eq_on_Icc {u v f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : c ∈ Set.Icc a b)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt v (f x) (Set.Icc a b) x) :
    (∀ x ∈ Set.Icc a b, HasDerivWithinAt u (f x) (Set.Icc a b) x) ∧ u c = v c ↔
      ∀ x ∈ Set.Icc a b, u x = v x :=
  ⟨fun ⟨hu, huc⟩ ↦ eq_on_Icc_of_hasDerivWithinAt_eq hab hc hu hv huc,
    fun h ↦ ⟨fun x hx ↦ (hv x hx).congr (fun y hy ↦ h y hy) (h x hx), h c hc⟩⟩

/-- Constant Butler–Volmer source term and zero interface electronic flux uniquely force a linear
electronic current density $i_n(x) = (x_{en} - x)\,j^{\mathrm{BV}}_n$ on $[x_{cn}, x_{en}]$. -/
theorem electronic_current_neg_linear_iff {i_n : ℝ → ℝ} {xCn xEn jBV_n : ℝ} (hx : xCn ≤ xEn) :
    (∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt i_n (-jBV_n) (Set.Icc xCn xEn) x) ∧
      i_n xEn = 0 ↔ ∀ x ∈ Set.Icc xCn xEn, i_n x = (xEn - x) * jBV_n := by
  have hv : ∀ x ∈ Set.Icc xCn xEn,
      HasDerivWithinAt (fun y ↦ (xEn - y) * jBV_n) (-jBV_n) (Set.Icc xCn xEn) x := fun x _ ↦
    (((hasDerivAt_id' x).const_sub xEn).mul_const jBV_n |>.congr_deriv (by ring)).hasDerivWithinAt
  simpa [sub_self, zero_mul] using hasDerivWithinAt_iff_eq_on_Icc hx (right_mem_Icc.mpr hx) hv

/-- Constant Butler–Volmer source term and zero interface electronic flux uniquely force a linear
electronic current density $i_p(x) = (x_{ep} - x)\,j^{\mathrm{BV}}_p$ on $[x_{ep}, x_{cp}]$. -/
theorem electronic_current_pos_linear_iff {i_p : ℝ → ℝ} {xEp xCp jBV_p : ℝ} (hx : xEp ≤ xCp) :
    (∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt i_p (-jBV_p) (Set.Icc xEp xCp) x) ∧
      i_p xEp = 0 ↔ ∀ x ∈ Set.Icc xEp xCp, i_p x = (xEp - x) * jBV_p := by
  have hv : ∀ x ∈ Set.Icc xEp xCp,
      HasDerivWithinAt (fun y ↦ (xEp - y) * jBV_p) (-jBV_p) (Set.Icc xEp xCp) x := fun x _ ↦
    (((hasDerivAt_id' x).const_sub xEp).mul_const jBV_p |>.congr_deriv (by ring)).hasDerivWithinAt
  simpa [sub_self, zero_mul] using hasDerivWithinAt_iff_eq_on_Icc hx (left_mem_Icc.mpr hx) hv

/-- Ohm's law with linear electronic current density uniquely forces a quadratic solid-phase
potential profile on the negative electrode $[x_{cn}, x_{en}]$. -/
theorem electronic_potential_neg_quadratic_iff {φ_n : ℝ → ℝ} {xCn xEn σ_n jBV_n : ℝ}
    (hx : xCn ≤ xEn) (hσ : σ_n ≠ 0) :
    (∀ x ∈ Set.Icc xCn xEn,
      HasDerivWithinAt φ_n (-((xEn - x) * jBV_n) / σ_n) (Set.Icc xCn xEn) x) ↔
      ∀ x ∈ Set.Icc xCn xEn, φ_n x = φ_n xEn + (xEn - x) ^ 2 / (2 * σ_n) * jBV_n := by
  let v : ℝ → ℝ := fun y ↦ φ_n xEn + (xEn - y) ^ 2 / (2 * σ_n) * jBV_n
  have hv : ∀ x ∈ Set.Icc xCn xEn,
      HasDerivWithinAt v (-((xEn - x) * jBV_n) / σ_n) (Set.Icc xCn xEn) x := fun x _ ↦ by
    have hd := ((((hasDerivAt_id' x).const_sub xEn).pow 2).div_const (2 * σ_n)).mul_const jBV_n
    exact ((hd.const_add (φ_n xEn)).congr_deriv (by field_simp [hσ]; ring)).hasDerivWithinAt
  have hv_en : v xEn = φ_n xEn := by dsimp [v]; ring
  simpa [hv_en] using hasDerivWithinAt_iff_eq_on_Icc (u := φ_n) hx (right_mem_Icc.mpr hx) hv

/-- Negative collector potential $\phi_n(x_{cn}) = \phi_n(x_{en}) + (x_{en} - x_{cn})^2 /
(2 \sigma_n)\,j^{\mathrm{BV}}_n$. -/
theorem electronic_potential_neg_collector_eq {φ_n : ℝ → ℝ} {xCn xEn σ_n jBV_n : ℝ}
    (hx : xCn ≤ xEn) (hσ : σ_n ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xCn xEn,
      HasDerivWithinAt φ_n (-((xEn - x) * jBV_n) / σ_n) (Set.Icc xCn xEn) x) :
    φ_n xCn = φ_n xEn + (xEn - xCn) ^ 2 / (2 * σ_n) * jBV_n :=
  (electronic_potential_neg_quadratic_iff hx hσ).mp hφ xCn (left_mem_Icc.mpr hx)

/-- Trapezoidal average solid-phase potential identity on the negative electrode:
$\overline{\phi}_n = \phi_n(x_{cn}) - \frac{L_n}{4 A \sigma_n} I$. -/
theorem average_potential_anode_eq {φ_n : ℝ → ℝ} {xCn xEn L_n A σ_n jBV_n I : ℝ}
    (hx : xCn ≤ xEn) (hL : xEn - xCn = L_n) (hA : A ≠ 0) (hσ : σ_n ≠ 0) (hI : I = A * L_n * jBV_n)
    (hφ : ∀ x ∈ Set.Icc xCn xEn,
      HasDerivWithinAt φ_n (-((xEn - x) * jBV_n) / σ_n) (Set.Icc xCn xEn) x) :
    trapezoidalAvg φ_n xCn xEn = φ_n xCn - L_n / (4 * A * σ_n) * I := by
  have hcol := electronic_potential_neg_collector_eq hx hσ hφ
  rw [hL] at hcol
  rw [trapezoidalAvg_def, show φ_n xEn = φ_n xCn - L_n ^ 2 / (2 * σ_n) * jBV_n by linarith, hI]
  field_simp [hA, hσ]; ring

/-- Ohm's law with linear electronic current density uniquely forces a quadratic solid-phase
potential profile on the positive electrode $[x_{ep}, x_{cp}]$. -/
theorem electronic_potential_pos_quadratic_iff {φ_p : ℝ → ℝ} {xEp xCp σ_p jBV_p : ℝ}
    (hx : xEp ≤ xCp) (hσ : σ_p ≠ 0) :
    (∀ x ∈ Set.Icc xEp xCp,
      HasDerivWithinAt φ_p (-((xEp - x) * jBV_p) / σ_p) (Set.Icc xEp xCp) x) ↔
      ∀ x ∈ Set.Icc xEp xCp, φ_p x = φ_p xEp + (x - xEp) ^ 2 / (2 * σ_p) * jBV_p := by
  let v : ℝ → ℝ := fun y ↦ φ_p xEp + (y - xEp) ^ 2 / (2 * σ_p) * jBV_p
  have hv : ∀ x ∈ Set.Icc xEp xCp,
      HasDerivWithinAt v (-((xEp - x) * jBV_p) / σ_p) (Set.Icc xEp xCp) x := fun x _ ↦ by
    have hd := ((((hasDerivAt_id' x).sub_const xEp).pow 2).div_const (2 * σ_p)).mul_const jBV_p
    exact ((hd.const_add (φ_p xEp)).congr_deriv (by field_simp [hσ]; ring)).hasDerivWithinAt
  have hv_ep : v xEp = φ_p xEp := by dsimp [v]; ring
  simpa [hv_ep] using hasDerivWithinAt_iff_eq_on_Icc (u := φ_p) hx (left_mem_Icc.mpr hx) hv

/-- Positive collector potential $\phi_p(x_{cp}) = \phi_p(x_{ep}) + (x_{cp} - x_{ep})^2 /
(2 \sigma_p)\,j^{\mathrm{BV}}_p$. -/
theorem electronic_potential_pos_collector_eq {φ_p : ℝ → ℝ} {xEp xCp σ_p jBV_p : ℝ}
    (hx : xEp ≤ xCp) (hσ : σ_p ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xEp xCp,
      HasDerivWithinAt φ_p (-((xEp - x) * jBV_p) / σ_p) (Set.Icc xEp xCp) x) :
    φ_p xCp = φ_p xEp + (xCp - xEp) ^ 2 / (2 * σ_p) * jBV_p :=
  (electronic_potential_pos_quadratic_iff hx hσ).mp hφ xCp (right_mem_Icc.mpr hx)

/-- Trapezoidal average solid-phase potential identity on the positive electrode:
$\overline{\phi}_p = \phi_p(x_{cp}) + \frac{L_p}{4 A \sigma_p} I$. -/
theorem average_potential_cathode_eq {φ_p : ℝ → ℝ} {xEp xCp L_p A σ_p jBV_p I : ℝ}
    (hx : xEp ≤ xCp) (hL : xCp - xEp = L_p) (hA : A ≠ 0) (hσ : σ_p ≠ 0)
    (hI : I = -A * L_p * jBV_p)
    (hφ : ∀ x ∈ Set.Icc xEp xCp,
      HasDerivWithinAt φ_p (-((xEp - x) * jBV_p) / σ_p) (Set.Icc xEp xCp) x) :
    trapezoidalAvg φ_p xEp xCp = φ_p xCp + L_p / (4 * A * σ_p) * I := by
  have hcol := electronic_potential_pos_collector_eq hx hσ hφ
  rw [hL] at hcol
  rw [trapezoidalAvg_def, show φ_p xEp = φ_p xCp - L_p ^ 2 / (2 * σ_p) * jBV_p by linarith, hI]
  field_simp [hA, hσ]; ring

/-- Constant ionic charge source $I / (A L_n)$ and zero ion flux at $x_{cn}$ uniquely force the
linear ionic current density $i_{en}(x) = (x - x_{cn}) \frac{I}{A L_n}$ on $[x_{cn}, x_{en}]$. -/
theorem ionic_current_neg_linear_iff {i_en : ℝ → ℝ} {xCn xEn I A L_n : ℝ} (hx : xCn ≤ xEn) :
    (∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt i_en (I / (A * L_n)) (Set.Icc xCn xEn) x) ∧
      i_en xCn = 0 ↔ ∀ x ∈ Set.Icc xCn xEn, i_en x = (x - xCn) * (I / (A * L_n)) := by
  have hv : ∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt (fun y ↦ (y - xCn) * (I / (A * L_n)))
      (I / (A * L_n)) (Set.Icc xCn xEn) x := fun x _ ↦
    (((hasDerivAt_id' x).sub_const xCn).mul_const (I / (A * L_n)) |>.congr_deriv
      (by ring)).hasDerivWithinAt
  simpa [sub_self, zero_mul] using hasDerivWithinAt_iff_eq_on_Icc hx (left_mem_Icc.mpr hx) hv

/-- Constant ionic charge sink $-I / (A L_p)$ and zero ion flux at $x_{cp}$ uniquely force the
linear ionic current density $i_{ep}(x) = (x_{cp} - x) \frac{I}{A L_p}$ on $[x_{ep}, x_{cp}]$. -/
theorem ionic_current_pos_linear_iff {i_ep : ℝ → ℝ} {xEp xCp I A L_p : ℝ} (hx : xEp ≤ xCp) :
    (∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt i_ep (-I / (A * L_p)) (Set.Icc xEp xCp) x) ∧
      i_ep xCp = 0 ↔ ∀ x ∈ Set.Icc xEp xCp, i_ep x = (xCp - x) * (I / (A * L_p)) := by
  have hv : ∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt (fun y ↦ (xCp - y) * (I / (A * L_p)))
      (-I / (A * L_p)) (Set.Icc xEp xCp) x := fun x _ ↦
    (((hasDerivAt_id' x).const_sub xCp).mul_const (I / (A * L_p)) |>.congr_deriv
      (by ring)).hasDerivWithinAt
  simpa [sub_self, zero_mul] using hasDerivWithinAt_iff_eq_on_Icc hx (right_mem_Icc.mpr hx) hv

/-- Zero ionic charge source in the separator and interface continuity $i_{es}(x_{en}) = I / A$
uniquely force the constant ionic current density $i_{es}(x) = I / A$ on $[x_{en}, x_{ep}]$. -/
theorem ionic_current_sep_const_iff {i_es : ℝ → ℝ} {xEn xEp I A : ℝ} (hx : xEn ≤ xEp) :
    (∀ x ∈ Set.Icc xEn xEp, HasDerivWithinAt i_es 0 (Set.Icc xEn xEp) x) ∧
      i_es xEn = I / A ↔ ∀ x ∈ Set.Icc xEn xEp, i_es x = I / A :=
  hasDerivWithinAt_iff_eq_on_Icc hx (left_mem_Icc.mpr hx) fun x _ ↦
    (hasDerivAt_const x (I / A)).hasDerivWithinAt

/-! ### 2. Electrolyte Potential Profiles and Subdomain Potential Drops -/

/-- Electrolyte potential drop $\Delta_{en} = \overline{\phi}_{en} - \Phi_{en}$ across the negative
electrode. -/
noncomputable def potentialDropElecNeg (L_n A σ_en tPlus f I c_en_cn c_en_en : ℝ) : ℝ :=
  L_n / 4 * (I / (A * σ_en)) + (2 * tPlus - 1) / (2 * f) * Real.log (c_en_en / c_en_cn)

/-- Electrolyte potential drop $\Delta_{ep} = \overline{\phi}_{ep} - \Phi_{ep}$ across the positive
electrode. -/
noncomputable def potentialDropElecPos (L_p A σ_ep tPlus f I c_ep_ep c_ep_cp : ℝ) : ℝ :=
  -(L_p / 4) * (I / (A * σ_ep)) - (2 * tPlus - 1) / (2 * f) * Real.log (c_ep_cp / c_ep_ep)

/-- Electrolyte potential drop $\Delta_{es} = \Phi_{ep} - \Phi_{en}$ across the separator. -/
noncomputable def potentialDropElecSep (L_s A σ_es tPlus f I c_es_en c_es_ep : ℝ) : ℝ :=
  -(L_s / (A * σ_es)) * I - (2 * tPlus - 1) / f * Real.log (c_es_ep / c_es_en)

theorem potentialDropElecNeg_def (L_n A σ_en tPlus f I c_en_cn c_en_en : ℝ) :
    potentialDropElecNeg L_n A σ_en tPlus f I c_en_cn c_en_en =
      L_n / 4 * (I / (A * σ_en)) + (2 * tPlus - 1) / (2 * f) * Real.log (c_en_en / c_en_cn) := rfl
theorem potentialDropElecPos_def (L_p A σ_ep tPlus f I c_ep_ep c_ep_cp : ℝ) :
    potentialDropElecPos L_p A σ_ep tPlus f I c_ep_ep c_ep_cp = -(L_p / 4) * (I / (A * σ_ep)) -
      (2 * tPlus - 1) / (2 * f) * Real.log (c_ep_cp / c_ep_ep) := rfl
theorem potentialDropElecSep_def (L_s A σ_es tPlus f I c_es_en c_es_ep : ℝ) :
    potentialDropElecSep L_s A σ_es tPlus f I c_es_en c_es_ep =
      -(L_s / (A * σ_es)) * I - (2 * tPlus - 1) / f * Real.log (c_es_ep / c_es_en) := rfl

@[simp, grind =] theorem potentialDropElecNeg_zero_self (L_n A σ_en tPlus f c : ℝ) :
    potentialDropElecNeg L_n A σ_en tPlus f 0 c c = 0 := by
  rw [potentialDropElecNeg_def]; by_cases hc : c = 0 <;> simp [hc]
@[simp, grind =] theorem potentialDropElecPos_zero_self (L_p A σ_ep tPlus f c : ℝ) :
    potentialDropElecPos L_p A σ_ep tPlus f 0 c c = 0 := by
  rw [potentialDropElecPos_def]; by_cases hc : c = 0 <;> simp [hc]
@[simp, grind =] theorem potentialDropElecSep_zero_self (L_s A σ_es tPlus f c : ℝ) :
    potentialDropElecSep L_s A σ_es tPlus f 0 c c = 0 := by
  rw [potentialDropElecSep_def]; by_cases hc : c = 0 <;> simp [hc]

private lemma deriv_from_ionicCurrentDensity {σ_e tPlus f dφ c dc i_e : ℝ}
    (hσ : σ_e ≠ 0) (h : ionicCurrentDensity σ_e tPlus f dφ c dc = i_e) :
    dφ = -i_e / σ_e - (2 * tPlus - 1) / f * (dc / c) := by
  rw [ionicCurrentDensity_def] at h
  have hmul : σ_e * (dφ - (-i_e / σ_e - (2 * tPlus - 1) / f * (dc / c))) = 0 := by
    rw [mul_sub, mul_sub, mul_div_cancel₀ (-i_e) hσ]; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hσ)

/-- Spatial electrolyte potential profile in the negative electrode $[x_{cn}, x_{en}]$ obtained by
integrating the linear ionic current density against a strictly positive concentration profile
$c_{en}$. -/
theorem electrolyte_potential_neg_profile {φ_en dφ_en c_en dc_en : ℝ → ℝ}
    {xCn xEn L_n A σ_en tPlus f I : ℝ} (hx : xCn ≤ xEn) (hσ : σ_en ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt φ_en (dφ_en x) (Set.Icc xCn xEn) x)
    (hc : ∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt c_en (dc_en x) (Set.Icc xCn xEn) x)
    (hc_pos : ∀ x ∈ Set.Icc xCn xEn, 0 < c_en x)
    (hohm : ∀ x ∈ Set.Icc xCn xEn,
      ionicCurrentDensity σ_en tPlus f (dφ_en x) (c_en x) (dc_en x) =
        (x - xCn) * (I / (A * L_n))) :
    ∀ x ∈ Set.Icc xCn xEn,
      φ_en x = φ_en xCn - (x - xCn) ^ 2 / (2 * L_n) * (I / (A * σ_en)) -
        (2 * tPlus - 1) / f * Real.log (c_en x / c_en xCn) := by
  have hc_cn : 0 < c_en xCn := hc_pos xCn (left_mem_Icc.mpr hx)
  let v : ℝ → ℝ := fun y ↦ φ_en xCn - (y - xCn) ^ 2 / (2 * L_n) * (I / (A * σ_en)) -
    (2 * tPlus - 1) / f * Real.log (c_en y / c_en xCn)
  have hv : ∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt v (dφ_en x) (Set.Icc xCn xEn) x := by
    intro x hx_mem
    have hq : HasDerivAt (fun y ↦ (y - xCn) ^ 2 / (2 * L_n) * (I / (A * σ_en)))
        (2 * (x - xCn) / (2 * L_n) * (I / (A * σ_en))) x :=
      (((((hasDerivAt_id' x).sub_const xCn).pow 2).div_const (2 * L_n)).mul_const
        (I / (A * σ_en))).congr_deriv (by ring)
    have hlog : HasDerivWithinAt (fun y ↦ Real.log (c_en y / c_en xCn))
        (dc_en x / c_en x) (Set.Icc xCn xEn) x :=
      (((hc x hx_mem).div_const (c_en xCn)).log (div_pos (hc_pos x hx_mem) hc_cn).ne').congr_deriv
        (div_div_div_cancel_right₀ hc_cn.ne' (dc_en x) (c_en x))
    have hstep := (((hasDerivWithinAt_const x (Set.Icc xCn xEn) (φ_en xCn)).sub
      hq.hasDerivWithinAt).sub (hlog.const_mul ((2 * tPlus - 1) / f)))
    have hv_eq : ∀ y, v y = φ_en xCn - (y - xCn) ^ 2 / (2 * L_n) * (I / (A * σ_en)) -
        (2 * tPlus - 1) / f * Real.log (c_en y / c_en xCn) := fun _ ↦ rfl
    refine (hstep.congr (fun y _ ↦ hv_eq y) (hv_eq x)).congr_deriv ?_
    rw [deriv_from_ionicCurrentDensity hσ (hohm x hx_mem), mul_div_mul_left _ _ two_ne_zero]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hv0 : φ_en xCn = v xCn := by dsimp [v]; rw [div_self hc_cn.ne', Real.log_one]; ring
  exact eq_on_Icc_of_hasDerivWithinAt_eq hx (left_mem_Icc.mpr hx) hφ hv hv0

/-- Trapezoidal potential drop across the negative electrode:
$\overline{\phi}_{en} - \phi_{en}(x_{en}) = \Delta_{en}$. -/
theorem electrolyte_potential_drop_anode_eq {φ_en dφ_en c_en dc_en : ℝ → ℝ}
    {xCn xEn L_n A σ_en tPlus f I : ℝ} (hx : xCn ≤ xEn) (hL : xEn - xCn = L_n) (hσ : σ_en ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt φ_en (dφ_en x) (Set.Icc xCn xEn) x)
    (hc : ∀ x ∈ Set.Icc xCn xEn, HasDerivWithinAt c_en (dc_en x) (Set.Icc xCn xEn) x)
    (hc_pos : ∀ x ∈ Set.Icc xCn xEn, 0 < c_en x)
    (hohm : ∀ x ∈ Set.Icc xCn xEn,
      ionicCurrentDensity σ_en tPlus f (dφ_en x) (c_en x) (dc_en x) =
        (x - xCn) * (I / (A * L_n))) :
    trapezoidalAvg φ_en xCn xEn - φ_en xEn =
      potentialDropElecNeg L_n A σ_en tPlus f I (c_en xCn) (c_en xEn) := by
  have hprof := electrolyte_potential_neg_profile hx hσ hφ hc hc_pos hohm xEn
    (right_mem_Icc.mpr hx)
  have hsq : L_n ^ 2 / (2 * L_n) = L_n / 2 := by
    by_cases hL0 : L_n = 0
    · simp [hL0]
    · field_simp [hL0]
  rw [hL, hsq] at hprof
  rw [trapezoidalAvg_def, potentialDropElecNeg_def, hprof]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Spatial electrolyte potential profile in the positive electrode $[x_{ep}, x_{cp}]$ obtained by
integrating the linear ionic current density against a strictly positive concentration profile
$c_{ep}$. -/
theorem electrolyte_potential_pos_profile {φ_ep dφ_ep c_ep dc_ep : ℝ → ℝ}
    {xEp xCp L_p A σ_ep tPlus f I : ℝ} (hx : xEp ≤ xCp) (hσ : σ_ep ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt φ_ep (dφ_ep x) (Set.Icc xEp xCp) x)
    (hc : ∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt c_ep (dc_ep x) (Set.Icc xEp xCp) x)
    (hc_pos : ∀ x ∈ Set.Icc xEp xCp, 0 < c_ep x)
    (hohm : ∀ x ∈ Set.Icc xEp xCp,
      ionicCurrentDensity σ_ep tPlus f (dφ_ep x) (c_ep x) (dc_ep x) =
        (xCp - x) * (I / (A * L_p))) :
    ∀ x ∈ Set.Icc xEp xCp,
      φ_ep x = φ_ep xCp + (x - xCp) ^ 2 / (2 * L_p) * (I / (A * σ_ep)) +
        (2 * tPlus - 1) / f * Real.log (c_ep xCp / c_ep x) := by
  have hc_cp : 0 < c_ep xCp := hc_pos xCp (right_mem_Icc.mpr hx)
  let v : ℝ → ℝ := fun y ↦ φ_ep xCp + (y - xCp) ^ 2 / (2 * L_p) * (I / (A * σ_ep)) +
    (2 * tPlus - 1) / f * Real.log (c_ep xCp / c_ep y)
  have hv : ∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt v (dφ_ep x) (Set.Icc xEp xCp) x := by
    intro x hx_mem
    have hq : HasDerivAt (fun y ↦ (y - xCp) ^ 2 / (2 * L_p) * (I / (A * σ_ep)))
        (2 * (x - xCp) / (2 * L_p) * (I / (A * σ_ep))) x :=
      (((((hasDerivAt_id' x).sub_const xCp).pow 2).div_const (2 * L_p)).mul_const
        (I / (A * σ_ep))).congr_deriv (by ring)
    have hlog_eq : ∀ y ∈ Set.Icc xEp xCp,
        Real.log (c_ep xCp / c_ep y) = Real.log (c_ep xCp) - Real.log (c_ep y) := fun y hy ↦
      Real.log_div hc_cp.ne' (hc_pos y hy).ne'
    have hlog : HasDerivWithinAt (fun y ↦ Real.log (c_ep xCp / c_ep y))
        (-(dc_ep x / c_ep x)) (Set.Icc xEp xCp) x :=
      (((hasDerivWithinAt_const x (Set.Icc xEp xCp) (Real.log (c_ep xCp))).sub
        ((hc x hx_mem).log (hc_pos x hx_mem).ne')).congr_deriv (zero_sub _)).congr
        (fun y hy ↦ hlog_eq y hy) (hlog_eq x hx_mem)
    have hstep := (((hasDerivWithinAt_const x (Set.Icc xEp xCp) (φ_ep xCp)).add
      hq.hasDerivWithinAt).add (hlog.const_mul ((2 * tPlus - 1) / f)))
    have hv_eq : ∀ y, v y = φ_ep xCp + (y - xCp) ^ 2 / (2 * L_p) * (I / (A * σ_ep)) +
        (2 * tPlus - 1) / f * Real.log (c_ep xCp / c_ep y) := fun _ ↦ rfl
    refine (hstep.congr (fun y _ ↦ hv_eq y) (hv_eq x)).congr_deriv ?_
    rw [deriv_from_ionicCurrentDensity hσ (hohm x hx_mem), mul_div_mul_left _ _ two_ne_zero]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hv0 : φ_ep xCp = v xCp := by dsimp [v]; rw [div_self hc_cp.ne', Real.log_one]; ring
  exact eq_on_Icc_of_hasDerivWithinAt_eq hx (right_mem_Icc.mpr hx) hφ hv hv0

/-- Trapezoidal potential drop across the positive electrode:
$\overline{\phi}_{ep} - \phi_{ep}(x_{ep}) = \Delta_{ep}$. -/
theorem electrolyte_potential_drop_cathode_eq {φ_ep dφ_ep c_ep dc_ep : ℝ → ℝ}
    {xEp xCp L_p A σ_ep tPlus f I : ℝ} (hx : xEp ≤ xCp) (hL : xCp - xEp = L_p) (hσ : σ_ep ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt φ_ep (dφ_ep x) (Set.Icc xEp xCp) x)
    (hc : ∀ x ∈ Set.Icc xEp xCp, HasDerivWithinAt c_ep (dc_ep x) (Set.Icc xEp xCp) x)
    (hc_pos : ∀ x ∈ Set.Icc xEp xCp, 0 < c_ep x)
    (hohm : ∀ x ∈ Set.Icc xEp xCp,
      ionicCurrentDensity σ_ep tPlus f (dφ_ep x) (c_ep x) (dc_ep x) =
        (xCp - x) * (I / (A * L_p))) :
    trapezoidalAvg φ_ep xEp xCp - φ_ep xEp =
      potentialDropElecPos L_p A σ_ep tPlus f I (c_ep xEp) (c_ep xCp) := by
  have hprof := electrolyte_potential_pos_profile hx hσ hφ hc hc_pos hohm xEp
    (left_mem_Icc.mpr hx)
  have hsub : xEp - xCp = -L_p := by linarith
  have hsq : (-L_p) ^ 2 / (2 * L_p) = L_p / 2 := by
    by_cases hL0 : L_p = 0
    · simp [hL0]
    · field_simp [hL0]
  rw [hsub, hsq] at hprof
  rw [trapezoidalAvg_def, potentialDropElecPos_def, hprof]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Spatial electrolyte potential profile in the separator $[x_{en}, x_{ep}]$ obtained by
integrating the constant ionic current density $I / A$ against a strictly positive concentration
profile $c_{es}$. -/
theorem electrolyte_potential_sep_profile {φ_es dφ_es c_es dc_es : ℝ → ℝ}
    {xEn xEp A σ_es tPlus f I : ℝ} (hx : xEn ≤ xEp) (hσ : σ_es ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xEn xEp, HasDerivWithinAt φ_es (dφ_es x) (Set.Icc xEn xEp) x)
    (hc : ∀ x ∈ Set.Icc xEn xEp, HasDerivWithinAt c_es (dc_es x) (Set.Icc xEn xEp) x)
    (hc_pos : ∀ x ∈ Set.Icc xEn xEp, 0 < c_es x)
    (hohm : ∀ x ∈ Set.Icc xEn xEp,
      ionicCurrentDensity σ_es tPlus f (dφ_es x) (c_es x) (dc_es x) = I / A) :
    ∀ x ∈ Set.Icc xEn xEp,
      φ_es x = φ_es xEn - (x - xEn) * (I / (A * σ_es)) -
        (2 * tPlus - 1) / f * Real.log (c_es x / c_es xEn) := by
  have hc_en : 0 < c_es xEn := hc_pos xEn (left_mem_Icc.mpr hx)
  let v : ℝ → ℝ := fun y ↦ φ_es xEn - (y - xEn) * (I / (A * σ_es)) -
    (2 * tPlus - 1) / f * Real.log (c_es y / c_es xEn)
  have hv : ∀ x ∈ Set.Icc xEn xEp, HasDerivWithinAt v (dφ_es x) (Set.Icc xEn xEp) x := by
    intro x hx_mem
    have hlin : HasDerivAt (fun y ↦ (y - xEn) * (I / (A * σ_es))) (I / (A * σ_es)) x :=
      (((hasDerivAt_id' x).sub_const xEn).mul_const (I / (A * σ_es))).congr_deriv (by ring)
    have hlog : HasDerivWithinAt (fun y ↦ Real.log (c_es y / c_es xEn))
        (dc_es x / c_es x) (Set.Icc xEn xEp) x :=
      (((hc x hx_mem).div_const (c_es xEn)).log (div_pos (hc_pos x hx_mem) hc_en).ne').congr_deriv
        (div_div_div_cancel_right₀ hc_en.ne' (dc_es x) (c_es x))
    have hstep := (((hasDerivWithinAt_const x (Set.Icc xEn xEp) (φ_es xEn)).sub
      hlin.hasDerivWithinAt).sub (hlog.const_mul ((2 * tPlus - 1) / f)))
    have hv_eq : ∀ y, v y = φ_es xEn - (y - xEn) * (I / (A * σ_es)) -
        (2 * tPlus - 1) / f * Real.log (c_es y / c_es xEn) := fun _ ↦ rfl
    refine (hstep.congr (fun y _ ↦ hv_eq y) (hv_eq x)).congr_deriv ?_
    rw [deriv_from_ionicCurrentDensity hσ (hohm x hx_mem)]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hv0 : φ_es xEn = v xEn := by dsimp [v]; rw [div_self hc_en.ne', Real.log_one]; ring
  exact eq_on_Icc_of_hasDerivWithinAt_eq hx (left_mem_Icc.mpr hx) hφ hv hv0

/-- Potential drop across the separator:
$\phi_{es}(x_{ep}) - \phi_{es}(x_{en}) = \Delta_{es}$. -/
theorem electrolyte_potential_drop_sep_eq {φ_es dφ_es c_es dc_es : ℝ → ℝ}
    {xEn xEp L_s A σ_es tPlus f I : ℝ} (hx : xEn ≤ xEp) (hL : xEp - xEn = L_s) (hσ : σ_es ≠ 0)
    (hφ : ∀ x ∈ Set.Icc xEn xEp, HasDerivWithinAt φ_es (dφ_es x) (Set.Icc xEn xEp) x)
    (hc : ∀ x ∈ Set.Icc xEn xEp, HasDerivWithinAt c_es (dc_es x) (Set.Icc xEn xEp) x)
    (hc_pos : ∀ x ∈ Set.Icc xEn xEp, 0 < c_es x)
    (hohm : ∀ x ∈ Set.Icc xEn xEp,
      ionicCurrentDensity σ_es tPlus f (dφ_es x) (c_es x) (dc_es x) = I / A) :
    φ_es xEp - φ_es xEn = potentialDropElecSep L_s A σ_es tPlus f I (c_es xEn) (c_es xEp) := by
  have hprof := electrolyte_potential_sep_profile hx hσ hφ hc hc_pos hohm xEp
    (right_mem_Icc.mpr hx)
  rw [hL] at hprof
  rw [potentialDropElecSep_def, hprof]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### 3. Quasi-Steady Electrolyte Concentration Profiles and $3 \times 3$ Linear System -/

namespace CellParams

/-- Molar cation flux factor $C(I) = \frac{1 - t^+}{A F} I$ induced by cell current $I$. -/
noncomputable def molarFluxFactor (P : CellParams) (I : ℝ) : ℝ :=
  (1 - P.transference) / (P.area * P.faraday) * I

/-- Effective diffusive transport resistance $L_n / (3 D_{en}) + L_s / (2 D_{es})$. -/
noncomputable def transportResNeg (P : CellParams) : ℝ :=
  P.lenNeg / (3 * P.diffElecNeg) + P.lenSep / (2 * P.diffElecSep)

/-- Effective diffusive transport resistance $L_p / (3 D_{ep}) + L_s / (2 D_{es})$. -/
noncomputable def transportResPos (P : CellParams) : ℝ :=
  P.lenPos / (3 * P.diffElecPos) + P.lenSep / (2 * P.diffElecSep)

/-- Quasi-steady spatially averaged separator electrolyte concentration $\hat{c}_{es}(I)$. -/
noncomputable def avgElecSep (P : CellParams) (I : ℝ) : ℝ :=
  (P.initialElectrolyteMass + P.molarFluxFactor I *
      (P.porosityPos * P.lenPos * P.transportResPos -
        P.porosityNeg * P.lenNeg * P.transportResNeg)) / P.porosityVolume

/-- Quasi-steady average negative-electrode electrolyte concentration $\hat{c}_{en}(I)$. -/
noncomputable def avgElecNeg (P : CellParams) (I : ℝ) : ℝ :=
  P.avgElecSep I + P.molarFluxFactor I * P.transportResNeg
/-- Quasi-steady average positive-electrode electrolyte concentration $\hat{c}_{ep}(I)$. -/
noncomputable def avgElecPos (P : CellParams) (I : ℝ) : ℝ :=
  P.avgElecSep I - P.molarFluxFactor I * P.transportResPos
/-- Quasi-steady electrolyte concentration $\hat{c}_{en,c}(I)$ at $x_{cn}$. -/
noncomputable def collectorElecNeg (P : CellParams) (I : ℝ) : ℝ :=
  P.avgElecNeg I + P.molarFluxFactor I * (P.lenNeg / (6 * P.diffElecNeg))
/-- Quasi-steady electrolyte concentration at the anode-separator interface $x_{en}$. -/
noncomputable def interfaceElecNeg (P : CellParams) (I : ℝ) : ℝ :=
  P.avgElecSep I + P.molarFluxFactor I * (P.lenSep / (2 * P.diffElecSep))
/-- Quasi-steady electrolyte concentration at the separator-cathode interface $x_{ep}$. -/
noncomputable def interfaceElecPos (P : CellParams) (I : ℝ) : ℝ :=
  P.avgElecSep I - P.molarFluxFactor I * (P.lenSep / (2 * P.diffElecSep))
/-- Quasi-steady electrolyte concentration $\hat{c}_{ep,c}(I)$ at $x_{cp}$. -/
noncomputable def collectorElecPos (P : CellParams) (I : ℝ) : ℝ :=
  P.avgElecPos I - P.molarFluxFactor I * (P.lenPos / (6 * P.diffElecPos))
/-- Quadratic quasi-steady electrolyte concentration profile on $\Omega_n = [x_{cn}, x_{en}]$. -/
noncomputable def elecConcNegProfile (P : CellParams) (I x : ℝ) : ℝ :=
  P.collectorElecNeg I - P.molarFluxFactor I * ((x - P.xCn) ^ 2 / (2 * P.diffElecNeg * P.lenNeg))
/-- Linear quasi-steady electrolyte concentration profile on $\Omega_s = [x_{en}, x_{ep}]$. -/
noncomputable def elecConcSepProfile (P : CellParams) (I x : ℝ) : ℝ :=
  P.avgElecSep I - P.molarFluxFactor I * ((x - P.xMidSep) / P.diffElecSep)
/-- Quadratic quasi-steady electrolyte concentration profile on $\Omega_p = [x_{ep}, x_{cp}]$. -/
noncomputable def elecConcPosProfile (P : CellParams) (I x : ℝ) : ℝ :=
  P.collectorElecPos I + P.molarFluxFactor I * ((x - P.xCp) ^ 2 / (2 * P.lenPos * P.diffElecPos))
/-- Piecewise quadratic-linear-quadratic quasi-steady electrolyte concentration profile across
$\Omega = [x_{cn}, x_{cp}]$. -/
noncomputable def elecConcProfile (P : CellParams) (I x : ℝ) : ℝ :=
  if x ≤ P.xEn then P.elecConcNegProfile I x
  else if x ≤ P.xEp then P.elecConcSepProfile I x else P.elecConcPosProfile I x

theorem molarFluxFactor_def (P : CellParams) (I : ℝ) :
    P.molarFluxFactor I = (1 - P.transference) / (P.area * P.faraday) * I := rfl
theorem transportResNeg_def (P : CellParams) :
    P.transportResNeg = P.lenNeg / (3 * P.diffElecNeg) + P.lenSep / (2 * P.diffElecSep) := rfl
theorem transportResPos_def (P : CellParams) :
    P.transportResPos = P.lenPos / (3 * P.diffElecPos) + P.lenSep / (2 * P.diffElecSep) := rfl
theorem avgElecSep_def (P : CellParams) (I : ℝ) :
    P.avgElecSep I = (P.initialElectrolyteMass + P.molarFluxFactor I *
      (P.porosityPos * P.lenPos * P.transportResPos -
        P.porosityNeg * P.lenNeg * P.transportResNeg)) / P.porosityVolume := rfl
theorem avgElecNeg_def (P : CellParams) (I : ℝ) :
    P.avgElecNeg I = P.avgElecSep I + P.molarFluxFactor I * P.transportResNeg := rfl
theorem avgElecPos_def (P : CellParams) (I : ℝ) :
    P.avgElecPos I = P.avgElecSep I - P.molarFluxFactor I * P.transportResPos := rfl
theorem collectorElecNeg_def (P : CellParams) (I : ℝ) :
    P.collectorElecNeg I =
      P.avgElecNeg I + P.molarFluxFactor I * (P.lenNeg / (6 * P.diffElecNeg)) := rfl
theorem interfaceElecNeg_def (P : CellParams) (I : ℝ) :
    P.interfaceElecNeg I =
      P.avgElecSep I + P.molarFluxFactor I * (P.lenSep / (2 * P.diffElecSep)) := rfl
theorem interfaceElecPos_def (P : CellParams) (I : ℝ) :
    P.interfaceElecPos I =
      P.avgElecSep I - P.molarFluxFactor I * (P.lenSep / (2 * P.diffElecSep)) := rfl
theorem collectorElecPos_def (P : CellParams) (I : ℝ) :
    P.collectorElecPos I =
      P.avgElecPos I - P.molarFluxFactor I * (P.lenPos / (6 * P.diffElecPos)) := rfl
theorem elecConcNegProfile_def (P : CellParams) (I x : ℝ) :
    P.elecConcNegProfile I x = P.collectorElecNeg I -
      P.molarFluxFactor I * ((x - P.xCn) ^ 2 / (2 * P.diffElecNeg * P.lenNeg)) := rfl
theorem elecConcSepProfile_def (P : CellParams) (I x : ℝ) :
    P.elecConcSepProfile I x =
      P.avgElecSep I - P.molarFluxFactor I * ((x - P.xMidSep) / P.diffElecSep) := rfl
theorem elecConcPosProfile_def (P : CellParams) (I x : ℝ) :
    P.elecConcPosProfile I x = P.collectorElecPos I +
      P.molarFluxFactor I * ((x - P.xCp) ^ 2 / (2 * P.lenPos * P.diffElecPos)) := rfl
theorem elecConcProfile_def (P : CellParams) (I x : ℝ) :
    P.elecConcProfile I x = if x ≤ P.xEn then P.elecConcNegProfile I x
      else if x ≤ P.xEp then P.elecConcSepProfile I x else P.elecConcPosProfile I x := rfl

/-- Strict positivity of `transportResNeg` for a physical cell. -/
theorem transportResNeg_pos (P : CellParams) [P.IsPhysical] : 0 < P.transportResNeg := by
  rw [transportResNeg_def]
  exact add_pos (div_pos IsPhysical.lenNeg_pos (mul_pos (by norm_num) IsPhysical.diffElecNeg_pos))
    (div_pos IsPhysical.lenSep_pos (mul_pos zero_lt_two IsPhysical.diffElecSep_pos))

/-- Strict positivity of `transportResPos` for a physical cell. -/
theorem transportResPos_pos (P : CellParams) [P.IsPhysical] : 0 < P.transportResPos := by
  rw [transportResPos_def]
  exact add_pos (div_pos IsPhysical.lenPos_pos (mul_pos (by norm_num) IsPhysical.diffElecPos_pos))
    (div_pos IsPhysical.lenSep_pos (mul_pos zero_lt_two IsPhysical.diffElecSep_pos))

@[simp, grind =] theorem molarFluxFactor_zero (P : CellParams) : P.molarFluxFactor 0 = 0 := by
  simp [molarFluxFactor_def]

@[simp, grind =] theorem avgElecSep_zero (P : CellParams) [P.IsPhysical] :
    P.avgElecSep 0 = P.initConcElec := by
  rw [avgElecSep_def, molarFluxFactor_zero, zero_mul, add_zero, initialElectrolyteMass_def,
    mul_div_cancel_left₀ _ P.porosityVolume_pos.ne']

@[simp, grind =] theorem avgElecNeg_zero (P : CellParams) [P.IsPhysical] :
    P.avgElecNeg 0 = P.initConcElec := by simp [avgElecNeg_def]
@[simp, grind =] theorem avgElecPos_zero (P : CellParams) [P.IsPhysical] :
    P.avgElecPos 0 = P.initConcElec := by simp [avgElecPos_def]
@[simp, grind =] theorem collectorElecNeg_zero (P : CellParams) [P.IsPhysical] :
    P.collectorElecNeg 0 = P.initConcElec := by simp [collectorElecNeg_def]
@[simp, grind =] theorem interfaceElecNeg_zero (P : CellParams) [P.IsPhysical] :
    P.interfaceElecNeg 0 = P.initConcElec := by simp [interfaceElecNeg_def]
@[simp, grind =] theorem interfaceElecPos_zero (P : CellParams) [P.IsPhysical] :
    P.interfaceElecPos 0 = P.initConcElec := by simp [interfaceElecPos_def]
@[simp, grind =] theorem collectorElecPos_zero (P : CellParams) [P.IsPhysical] :
    P.collectorElecPos 0 = P.initConcElec := by simp [collectorElecPos_def]
@[simp, grind =] theorem elecConcNegProfile_zero (P : CellParams) [P.IsPhysical] (x : ℝ) :
    P.elecConcNegProfile 0 x = P.initConcElec := by simp [elecConcNegProfile_def]
@[simp, grind =] theorem elecConcSepProfile_zero (P : CellParams) [P.IsPhysical] (x : ℝ) :
    P.elecConcSepProfile 0 x = P.initConcElec := by simp [elecConcSepProfile_def]
@[simp, grind =] theorem elecConcPosProfile_zero (P : CellParams) [P.IsPhysical] (x : ℝ) :
    P.elecConcPosProfile 0 x = P.initConcElec := by simp [elecConcPosProfile_def]
@[simp, grind =] theorem elecConcProfile_zero (P : CellParams) [P.IsPhysical] (x : ℝ) :
    P.elecConcProfile 0 x = P.initConcElec := by rw [elecConcProfile_def]; split_ifs <;> simp
@[simp, grind =] theorem elecConcNegProfile_xCn (P : CellParams) (I : ℝ) :
    P.elecConcNegProfile I P.xCn = P.collectorElecNeg I := by simp [elecConcNegProfile_def]

/-- Evaluation of `elecConcNegProfile` at the anode-separator interface $x_{en}$. -/
theorem elecConcNegProfile_xEn (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcNegProfile I P.xEn = P.interfaceElecNeg I := by
  have hL : P.lenNeg ≠ 0 := IsPhysical.lenNeg_pos.ne'
  have hD : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  have hsq : P.lenNeg ^ 2 / (2 * P.diffElecNeg * P.lenNeg) = P.lenNeg / (2 * P.diffElecNeg) := by
    field_simp [hL, hD]
  have hfrac : P.lenNeg / (3 * P.diffElecNeg) + P.lenNeg / (6 * P.diffElecNeg) -
      P.lenNeg / (2 * P.diffElecNeg) = 0 := by field_simp [hD]; ring
  rw [elecConcNegProfile_def, xEn_sub_xCn, hsq, collectorElecNeg_def, avgElecNeg_def,
    transportResNeg_def, interfaceElecNeg_def]
  linear_combination P.molarFluxFactor I * hfrac

/-- Evaluation of `elecConcSepProfile` at the anode-separator interface $x_{en}$. -/
theorem elecConcSepProfile_xEn (P : CellParams) (I : ℝ) :
    P.elecConcSepProfile I P.xEn = P.interfaceElecNeg I := by
  have hsub : P.xEn - P.xMidSep = -(P.lenSep / 2) := by linarith [P.xMidSep_sub_xEn]
  rw [elecConcSepProfile_def, hsub, interfaceElecNeg_def, neg_div, div_div]; ring

@[simp, grind =] theorem elecConcSepProfile_xMidSep (P : CellParams) (I : ℝ) :
    P.elecConcSepProfile I P.xMidSep = P.avgElecSep I := by simp [elecConcSepProfile_def]

/-- Evaluation of `elecConcSepProfile` at the separator-cathode interface $x_{ep}$. -/
theorem elecConcSepProfile_xEp (P : CellParams) (I : ℝ) :
    P.elecConcSepProfile I P.xEp = P.interfaceElecPos I := by
  rw [elecConcSepProfile_def, P.xEp_sub_xMidSep, interfaceElecPos_def, div_div]

/-- Evaluation of `elecConcPosProfile` at the separator-cathode interface $x_{ep}$. -/
theorem elecConcPosProfile_xEp (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcPosProfile I P.xEp = P.interfaceElecPos I := by
  have hL : P.lenPos ≠ 0 := IsPhysical.lenPos_pos.ne'
  have hD : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  have hsub : P.xEp - P.xCp = -P.lenPos := by linarith [P.xCp_sub_xEp]
  have hsq : (-P.lenPos) ^ 2 / (2 * P.lenPos * P.diffElecPos) = P.lenPos / (2 * P.diffElecPos) := by
    field_simp [hL, hD]
  have hfrac : -(P.lenPos / (3 * P.diffElecPos)) - P.lenPos / (6 * P.diffElecPos) +
      P.lenPos / (2 * P.diffElecPos) = 0 := by field_simp [hD]; ring
  rw [elecConcPosProfile_def, hsub, hsq, collectorElecPos_def, avgElecPos_def,
    transportResPos_def, interfaceElecPos_def]
  linear_combination P.molarFluxFactor I * hfrac

@[simp, grind =] theorem elecConcPosProfile_xCp (P : CellParams) (I : ℝ) :
    P.elecConcPosProfile I P.xCp = P.collectorElecPos I := by simp [elecConcPosProfile_def]

/-- On $\Omega_n = [x_{cn}, x_{en}]$, `elecConcProfile` agrees with `elecConcNegProfile`. -/
theorem elecConcProfile_eq_neg_of_mem_omegaNeg (P : CellParams) (I : ℝ) {x : ℝ}
    (hx : x ∈ P.omegaNeg) : P.elecConcProfile I x = P.elecConcNegProfile I x := by
  rw [elecConcProfile_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd (mem_omegaNeg.mp hx).2 hn

/-- On $\Omega_s = [x_{en}, x_{ep}]$, `elecConcProfile` agrees with `elecConcSepProfile`. -/
theorem elecConcProfile_eq_sep_of_mem_omegaSep (P : CellParams) [P.IsPhysical] (I : ℝ) {x : ℝ}
    (hx : x ∈ P.omegaSep) : P.elecConcProfile I x = P.elecConcSepProfile I x := by
  rcases mem_omegaSep.mp hx with ⟨hx1, hx2⟩
  rw [elecConcProfile_def]
  by_cases h1 : x ≤ P.xEn
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
      le_antisymm h1 hx1, P.elecConcNegProfile_xEn, P.elecConcSepProfile_xEn]
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle h1,
      ite_eq_left_iff.mpr fun hn ↦ absurd hx2 hn]

/-- On $\Omega_p = [x_{ep}, x_{cp}]$, `elecConcProfile` agrees with `elecConcPosProfile`. -/
theorem elecConcProfile_eq_pos_of_mem_omegaPos (P : CellParams) [P.IsPhysical] (I : ℝ) {x : ℝ}
    (hx : x ∈ P.omegaPos) : P.elecConcProfile I x = P.elecConcPosProfile I x := by
  rcases mem_omegaPos.mp hx with ⟨hx1, hx2⟩
  have hnot_en : ¬ x ≤ P.xEn := not_le.mpr (P.xEn_lt_xEp.trans_le hx1)
  rw [elecConcProfile_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot_en]
  by_cases h2 : x ≤ P.xEp
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
      le_antisymm h2 hx1, P.elecConcSepProfile_xEp, P.elecConcPosProfile_xEp]
  · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle h2

@[simp, grind =] theorem elecConcProfile_xCn (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcProfile I P.xCn = P.collectorElecNeg I := by
  rw [P.elecConcProfile_eq_neg_of_mem_omegaNeg I ⟨le_rfl, P.xCn_lt_xEn.le⟩,
    P.elecConcNegProfile_xCn]
@[simp, grind =] theorem elecConcProfile_xEn (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcProfile I P.xEn = P.interfaceElecNeg I := by
  rw [P.elecConcProfile_eq_neg_of_mem_omegaNeg I ⟨P.xCn_lt_xEn.le, le_rfl⟩,
    P.elecConcNegProfile_xEn]
@[simp, grind =] theorem elecConcProfile_xMidSep (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcProfile I P.xMidSep = P.avgElecSep I := by
  rw [P.elecConcProfile_eq_sep_of_mem_omegaSep I ⟨P.xEn_lt_xMidSep.le, P.xMidSep_lt_xEp.le⟩,
    P.elecConcSepProfile_xMidSep]
@[simp, grind =] theorem elecConcProfile_xEp (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcProfile I P.xEp = P.interfaceElecPos I := by
  rw [P.elecConcProfile_eq_sep_of_mem_omegaSep I ⟨P.xEn_lt_xEp.le, le_rfl⟩,
    P.elecConcSepProfile_xEp]
@[simp, grind =] theorem elecConcProfile_xCp (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.elecConcProfile I P.xCp = P.collectorElecPos I := by
  rw [P.elecConcProfile_eq_pos_of_mem_omegaPos I ⟨P.xEp_lt_xCp.le, le_rfl⟩,
    P.elecConcPosProfile_xCp]

private lemma continuous_elecConcNegProfile (P : CellParams) (I : ℝ) :
    Continuous (P.elecConcNegProfile I) := by unfold elecConcNegProfile; fun_prop
private lemma continuous_elecConcSepProfile (P : CellParams) (I : ℝ) :
    Continuous (P.elecConcSepProfile I) := by unfold elecConcSepProfile; fun_prop
private lemma continuous_elecConcPosProfile (P : CellParams) (I : ℝ) :
    Continuous (P.elecConcPosProfile I) := by unfold elecConcPosProfile; fun_prop

private lemma hasDerivAt_elecConcNegProfile (P : CellParams) (I x : ℝ) :
    HasDerivAt (P.elecConcNegProfile I)
      (-P.molarFluxFactor I * ((x - P.xCn) / (P.diffElecNeg * P.lenNeg))) x :=
  ((hasDerivAt_const x (P.collectorElecNeg I)).fun_sub
    (((((hasDerivAt_id' x).sub_const P.xCn).pow 2).div_const
      (2 * P.diffElecNeg * P.lenNeg)).const_mul (P.molarFluxFactor I))).congr_deriv (by ring)

private lemma hasDerivAt_elecConcSepProfile (P : CellParams) (I x : ℝ) :
    HasDerivAt (P.elecConcSepProfile I) (-P.molarFluxFactor I / P.diffElecSep) x :=
  ((hasDerivAt_const x (P.avgElecSep I)).fun_sub
    ((((hasDerivAt_id' x).sub_const P.xMidSep).div_const
      P.diffElecSep).const_mul (P.molarFluxFactor I))).congr_deriv (by ring)

private lemma hasDerivAt_elecConcPosProfile (P : CellParams) (I x : ℝ) :
    HasDerivAt (P.elecConcPosProfile I)
      (P.molarFluxFactor I * ((x - P.xCp) / (P.lenPos * P.diffElecPos))) x :=
  ((hasDerivAt_const x (P.collectorElecPos I)).fun_add
    (((((hasDerivAt_id' x).sub_const P.xCp).pow 2).div_const
      (2 * P.lenPos * P.diffElecPos)).const_mul (P.molarFluxFactor I))).congr_deriv (by ring)

/-- Global spatial continuity of the piecewise quasi-steady concentration profile
`P.elecConcProfile I`. -/
@[continuity, fun_prop]
theorem continuous_elecConcProfile (P : CellParams) [P.IsPhysical] (I : ℝ) :
    Continuous (P.elecConcProfile I) := by
  have hc_right : Continuous (fun x ↦
      if x ≤ P.xEp then P.elecConcSepProfile I x else P.elecConcPosProfile I x) :=
    Continuous.if_le (P.continuous_elecConcSepProfile I) (P.continuous_elecConcPosProfile I)
      continuous_id continuous_const fun x hx ↦ by
        rw [hx, P.elecConcSepProfile_xEp, P.elecConcPosProfile_xEp]
  exact Continuous.if_le (P.continuous_elecConcNegProfile I) hc_right continuous_id
    continuous_const fun x hx ↦ by
      rw [hx, ite_eq_left_iff.mpr fun hn ↦ absurd P.xEn_lt_xEp.le hn,
        P.elecConcNegProfile_xEn, P.elecConcSepProfile_xEn]

/-- Spatial average of `elecConcNegProfile` across $[x_{cn}, x_{en}]$ equals `avgElecNeg`. -/
theorem intervalAvg_elecConcNegProfile (P : CellParams) [P.IsPhysical] (I : ℝ) :
    intervalAvg (P.elecConcNegProfile I) P.xCn P.xEn = P.avgElecNeg I := by
  have hL := (IsPhysical.lenNeg_pos (P := P)).ne'
  have hD := (IsPhysical.diffElecNeg_pos (P := P)).ne'
  let F : ℝ → ℝ := fun x ↦ P.collectorElecNeg I * (x - P.xCn) -
    P.molarFluxFactor I * ((x - P.xCn) ^ 3 / (6 * P.diffElecNeg * P.lenNeg))
  have hderiv : ∀ x ∈ uIcc P.xCn P.xEn, HasDerivAt F (P.elecConcNegProfile I x) x := fun x _ ↦
    (((hasDerivAt_id' x).sub_const P.xCn).const_mul (P.collectorElecNeg I) |>.sub
      (((((hasDerivAt_id' x).sub_const P.xCn).pow 3).div_const
        (6 * P.diffElecNeg * P.lenNeg)).const_mul (P.molarFluxFactor I))).congr_deriv
      (by rw [elecConcNegProfile_def]; ring)
  rw [intervalAvg_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((P.continuous_elecConcNegProfile I).intervalIntegrable P.xCn P.xEn), xEn_sub_xCn]
  dsimp [F]; rw [sub_self, xEn_sub_xCn, collectorElecNeg_def]; field_simp [hL, hD]; ring

/-- Spatial average of `elecConcProfile` across $[x_{cn}, x_{en}]$ equals `avgElecNeg`. -/
theorem intervalAvg_elecConcProfile_neg (P : CellParams) [P.IsPhysical] (I : ℝ) :
    intervalAvg (P.elecConcProfile I) P.xCn P.xEn = P.avgElecNeg I := by
  rw [intervalAvg_congr P.xCn_lt_xEn.le (fun x hx ↦ P.elecConcProfile_eq_neg_of_mem_omegaNeg I hx),
    P.intervalAvg_elecConcNegProfile]

/-- Spatial average of `elecConcSepProfile` across $[x_{en}, x_{ep}]$ equals `avgElecSep`. -/
theorem intervalAvg_elecConcSepProfile (P : CellParams) [P.IsPhysical] (I : ℝ) :
    intervalAvg (P.elecConcSepProfile I) P.xEn P.xEp = P.avgElecSep I := by
  have hL := (IsPhysical.lenSep_pos (P := P)).ne'
  have hD := (IsPhysical.diffElecSep_pos (P := P)).ne'
  have hsub : P.xEn - P.xMidSep = -(P.lenSep / 2) := by linarith [P.xMidSep_sub_xEn]
  let F : ℝ → ℝ := fun x ↦ P.avgElecSep I * (x - P.xEn) -
    P.molarFluxFactor I * ((x - P.xMidSep) ^ 2 / (2 * P.diffElecSep))
  have hderiv : ∀ x ∈ uIcc P.xEn P.xEp, HasDerivAt F (P.elecConcSepProfile I x) x := fun x _ ↦
    (((hasDerivAt_id' x).sub_const P.xEn).const_mul (P.avgElecSep I) |>.sub
      (((((hasDerivAt_id' x).sub_const P.xMidSep).pow 2).div_const
        (2 * P.diffElecSep)).const_mul (P.molarFluxFactor I))).congr_deriv
      (by rw [elecConcSepProfile_def]; ring)
  rw [intervalAvg_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((P.continuous_elecConcSepProfile I).intervalIntegrable P.xEn P.xEp), xEp_sub_xEn]
  dsimp [F]; rw [sub_self, xEp_sub_xEn, P.xEp_sub_xMidSep, hsub]; field_simp [hL, hD]; ring

/-- Spatial average of `elecConcProfile` across $[x_{en}, x_{ep}]$ equals `avgElecSep`. -/
theorem intervalAvg_elecConcProfile_sep (P : CellParams) [P.IsPhysical] (I : ℝ) :
    intervalAvg (P.elecConcProfile I) P.xEn P.xEp = P.avgElecSep I := by
  rw [intervalAvg_congr P.xEn_lt_xEp.le (fun x hx ↦ P.elecConcProfile_eq_sep_of_mem_omegaSep I hx),
    P.intervalAvg_elecConcSepProfile]

/-- Spatial average of `elecConcPosProfile` across $[x_{ep}, x_{cp}]$ equals `avgElecPos`. -/
theorem intervalAvg_elecConcPosProfile (P : CellParams) [P.IsPhysical] (I : ℝ) :
    intervalAvg (P.elecConcPosProfile I) P.xEp P.xCp = P.avgElecPos I := by
  have hL := (IsPhysical.lenPos_pos (P := P)).ne'
  have hD := (IsPhysical.diffElecPos_pos (P := P)).ne'
  have hsub : P.xEp - P.xCp = -P.lenPos := by linarith [P.xCp_sub_xEp]
  let F : ℝ → ℝ := fun x ↦ P.collectorElecPos I * (x - P.xEp) +
    P.molarFluxFactor I * ((x - P.xCp) ^ 3 / (6 * P.lenPos * P.diffElecPos))
  have hderiv : ∀ x ∈ uIcc P.xEp P.xCp, HasDerivAt F (P.elecConcPosProfile I x) x := fun x _ ↦
    (((hasDerivAt_id' x).sub_const P.xEp).const_mul (P.collectorElecPos I) |>.add
      (((((hasDerivAt_id' x).sub_const P.xCp).pow 3).div_const
        (6 * P.lenPos * P.diffElecPos)).const_mul (P.molarFluxFactor I))).congr_deriv
      (by rw [elecConcPosProfile_def]; ring)
  rw [intervalAvg_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((P.continuous_elecConcPosProfile I).intervalIntegrable P.xEp P.xCp), xCp_sub_xEp]
  dsimp [F]; rw [sub_self, xCp_sub_xEp, hsub, collectorElecPos_def]; field_simp [hL, hD]; ring

/-- Spatial average of `elecConcProfile` across $[x_{ep}, x_{cp}]$ equals `avgElecPos`. -/
theorem intervalAvg_elecConcProfile_pos (P : CellParams) [P.IsPhysical] (I : ℝ) :
    intervalAvg (P.elecConcProfile I) P.xEp P.xCp = P.avgElecPos I := by
  rw [intervalAvg_congr P.xEp_lt_xCp.le (fun x hx ↦ P.elecConcProfile_eq_pos_of_mem_omegaPos I hx),
    P.intervalAvg_elecConcPosProfile]

/-- Exact global electrolyte $\mathrm{Li}^+$ mass conservation for the quasi-steady averages. -/
theorem avgElec_mass_conservation (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.porosityNeg * P.lenNeg * P.avgElecNeg I + P.porositySep * P.lenSep * P.avgElecSep I +
      P.porosityPos * P.lenPos * P.avgElecPos I = P.initialElectrolyteMass := by
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  rw [avgElecNeg_def, avgElecPos_def]
  have hcomb :
      P.porosityNeg * P.lenNeg * (P.avgElecSep I + P.molarFluxFactor I * P.transportResNeg) +
        P.porositySep * P.lenSep * P.avgElecSep I +
        P.porosityPos * P.lenPos * (P.avgElecSep I - P.molarFluxFactor I * P.transportResPos) =
      P.porosityVolume * P.avgElecSep I + P.molarFluxFactor I *
        (P.porosityNeg * P.lenNeg * P.transportResNeg -
          P.porosityPos * P.lenPos * P.transportResPos) := by rw [porosityVolume_def]; ring
  rw [hcomb, avgElecSep_def, mul_div_cancel₀ _ hV]; ring

/-- Necessary and sufficient characterization of the $3 \times 3$ linear algebraic system for the
quasi-steady subdomain average electrolyte concentrations $(\hat{c}_{en}, \hat{c}_{es},
\hat{c}_{ep})$. -/
theorem avgElec_system_iff (P : CellParams) [P.IsPhysical] (I c_en c_es c_ep : ℝ) :
    (c_en = c_es + P.molarFluxFactor I * P.transportResNeg ∧
      c_ep = c_es - P.molarFluxFactor I * P.transportResPos ∧
      P.porosityNeg * P.lenNeg * c_en + P.porositySep * P.lenSep * c_es +
        P.porosityPos * P.lenPos * c_ep = P.initialElectrolyteMass) ↔
      c_en = P.avgElecNeg I ∧ c_es = P.avgElecSep I ∧ c_ep = P.avgElecPos I := by
  constructor
  · rintro ⟨hen, hep, hmass⟩
    have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
    have hvol_eq : P.porosityVolume * c_es =
        P.initialElectrolyteMass + P.molarFluxFactor I *
          (P.porosityPos * P.lenPos * P.transportResPos -
            P.porosityNeg * P.lenNeg * P.transportResNeg) := by
      rw [porosityVolume_def]
      linear_combination hmass - P.porosityNeg * P.lenNeg * hen - P.porosityPos * P.lenPos * hep
    have hes : c_es = P.avgElecSep I := by rw [avgElecSep_def, eq_div_iff hV, mul_comm, hvol_eq]
    exact ⟨by rw [hen, hes, avgElecNeg_def], hes, by rw [hep, hes, avgElecPos_def]⟩
  · rintro ⟨hc_en, hc_es, hc_ep⟩
    rw [hc_en, hc_es, hc_ep]
    exact ⟨P.avgElecNeg_def I, P.avgElecPos_def I, P.avgElec_mass_conservation I⟩

/-- Unique solvability of the $3 \times 3$ quasi-steady electrolyte concentration linear system for
every cell current $I \in \mathbb{R}$. -/
theorem existsUnique_avgElec_system (P : CellParams) [P.IsPhysical] (I : ℝ) :
    ∃! c : ℝ × ℝ × ℝ,
      c.1 = c.2.1 + P.molarFluxFactor I * P.transportResNeg ∧
      c.2.2 = c.2.1 - P.molarFluxFactor I * P.transportResPos ∧
      P.porosityNeg * P.lenNeg * c.1 + P.porositySep * P.lenSep * c.2.1 +
        P.porosityPos * P.lenPos * c.2.2 = P.initialElectrolyteMass := by
  refine ⟨(P.avgElecNeg I, P.avgElecSep I, P.avgElecPos I),
    (P.avgElec_system_iff I _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨c_en, c_es, c_ep⟩ hsys
  rcases (P.avgElec_system_iff I c_en c_es c_ep).mp hsys with ⟨rfl, rfl, rfl⟩
  rfl

/-- Complete boundary-value problem characterization of the quasi-steady $\mathrm{Li}^+$ diffusion
system across $(\Omega_n, \Omega_s, \Omega_p)$: the second-order steady diffusion equations, zero
collector fluxes, interface concentration and diffusive-flux continuity, and global cation mass
conservation hold if and only if $(c_{en}, c_{es}, c_{ep})$ and their spatial derivatives coincide
with the quadratic-linear-quadratic polynomial profiles and slopes. -/
theorem elecConc_steady_bvp_iff (P : CellParams) [P.IsPhysical] (I : ℝ)
    {c_en dc_en c_es dc_es c_ep dc_ep : ℝ → ℝ} :
    ((∀ x ∈ P.omegaNeg, HasDerivWithinAt c_en (dc_en x) P.omegaNeg x) ∧
      (∀ x ∈ P.omegaSep, HasDerivWithinAt c_es (dc_es x) P.omegaSep x) ∧
      (∀ x ∈ P.omegaPos, HasDerivWithinAt c_ep (dc_ep x) P.omegaPos x) ∧
      (∀ x ∈ P.omegaNeg, HasDerivWithinAt (fun s ↦ P.diffElecNeg * dc_en s)
        (-((1 - P.transference) / (P.area * P.faraday * P.lenNeg) * I)) P.omegaNeg x) ∧
      (∀ x ∈ P.omegaPos, HasDerivWithinAt (fun s ↦ P.diffElecPos * dc_ep s)
        ((1 - P.transference) / (P.area * P.faraday * P.lenPos) * I) P.omegaPos x) ∧
      (∀ x ∈ P.omegaSep, HasDerivWithinAt (fun s ↦ P.diffElecSep * dc_es s) 0 P.omegaSep x) ∧
      dc_en P.xCn = 0 ∧ dc_ep P.xCp = 0 ∧
      P.diffElecNeg * dc_en P.xEn = P.diffElecSep * dc_es P.xEn ∧
      c_en P.xEn = c_es P.xEn ∧ c_ep P.xEp = c_es P.xEp ∧
      P.porosityNeg * P.lenNeg * intervalAvg c_en P.xCn P.xEn +
        P.porositySep * P.lenSep * intervalAvg c_es P.xEn P.xEp +
        P.porosityPos * P.lenPos * intervalAvg c_ep P.xEp P.xCp = P.initialElectrolyteMass) ↔
      (∀ x ∈ P.omegaNeg, c_en x = P.elecConcNegProfile I x ∧
        dc_en x = -P.molarFluxFactor I * ((x - P.xCn) / (P.diffElecNeg * P.lenNeg))) ∧
      (∀ x ∈ P.omegaSep, c_es x = P.elecConcSepProfile I x ∧
        dc_es x = -P.molarFluxFactor I / P.diffElecSep) ∧
      (∀ x ∈ P.omegaPos, c_ep x = P.elecConcPosProfile I x ∧
        dc_ep x = P.molarFluxFactor I * ((x - P.xCp) / (P.lenPos * P.diffElecPos))) := by
  have hLn := (IsPhysical.lenNeg_pos (P := P)).ne'; have hLp := (IsPhysical.lenPos_pos (P := P)).ne'
  have hDn := (IsPhysical.diffElecNeg_pos (P := P)).ne'
  have hDs := (IsPhysical.diffElecSep_pos (P := P)).ne'
  have hDp := (IsPhysical.diffElecPos_pos (P := P)).ne'
  have hCn_le_En := P.xCn_lt_xEn.le; have hEn_le_Ep := P.xEn_lt_xEp.le
  have hEp_le_Cp := P.xEp_lt_xCp.le
  have hsrc_n : -((1 - P.transference) / (P.area * P.faraday * P.lenNeg) * I) =
      -(P.molarFluxFactor I / P.lenNeg) := by
    rw [molarFluxFactor_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hsrc_p : (1 - P.transference) / (P.area * P.faraday * P.lenPos) * I =
      P.molarFluxFactor I / P.lenPos := by
    rw [molarFluxFactor_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hv_n : ∀ x ∈ Set.Icc P.xCn P.xEn,
      HasDerivWithinAt (fun y ↦ -(y - P.xCn) * (P.molarFluxFactor I / P.lenNeg))
        (-((1 - P.transference) / (P.area * P.faraday * P.lenNeg) * I))
        (Set.Icc P.xCn P.xEn) x := fun x _ ↦
    ((((hasDerivAt_id' x).sub_const P.xCn).neg.mul_const
      (P.molarFluxFactor I / P.lenNeg)).congr_deriv (by rw [hsrc_n]; ring)).hasDerivWithinAt
  have hv_p : ∀ x ∈ Set.Icc P.xEp P.xCp,
      HasDerivWithinAt (fun y ↦ (y - P.xCp) * (P.molarFluxFactor I / P.lenPos))
        ((1 - P.transference) / (P.area * P.faraday * P.lenPos) * I)
        (Set.Icc P.xEp P.xCp) x := fun x _ ↦
    ((((hasDerivAt_id' x).sub_const P.xCp).mul_const
      (P.molarFluxFactor I / P.lenPos)).congr_deriv (by rw [hsrc_p]; ring)).hasDerivWithinAt
  constructor
  · rintro ⟨hc_n, hc_s, hc_p, hode_n, hode_p, hode_s, hbc_n, hbc_p, hflux_en,
      hcont_en, hcont_ep, hmass⟩
    rw [omegaNeg_def] at hc_n hode_n; rw [omegaSep_def] at hc_s hode_s
    rw [omegaPos_def] at hc_p hode_p
    have hdc_n_flux := (hasDerivWithinAt_iff_eq_on_Icc hCn_le_En
      (left_mem_Icc.mpr hCn_le_En) hv_n).mp ⟨hode_n, by simp [hbc_n]⟩
    have hdc_n : ∀ x ∈ Set.Icc P.xCn P.xEn,
        dc_en x = -P.molarFluxFactor I * ((x - P.xCn) / (P.diffElecNeg * P.lenNeg)) := fun x hx ↦ by
      have h1 := hdc_n_flux x hx; field_simp [hDn, hLn] at h1 ⊢; linarith
    have hdc_p_flux := (hasDerivWithinAt_iff_eq_on_Icc hEp_le_Cp
      (right_mem_Icc.mpr hEp_le_Cp) hv_p).mp ⟨hode_p, by simp [hbc_p]⟩
    have hdc_p : ∀ x ∈ Set.Icc P.xEp P.xCp,
        dc_ep x = P.molarFluxFactor I * ((x - P.xCp) / (P.lenPos * P.diffElecPos)) := fun x hx ↦ by
      have h1 := hdc_p_flux x hx; field_simp [hDp, hLp] at h1 ⊢; linarith
    have hflux_val : P.diffElecSep * dc_es P.xEn = -P.molarFluxFactor I := by
      rw [← hflux_en, hdc_n_flux P.xEn (right_mem_Icc.mpr hCn_le_En), xEn_sub_xCn]; field_simp [hLn]
    have hdc_s_flux : ∀ x ∈ Set.Icc P.xEn P.xEp, P.diffElecSep * dc_es x = -P.molarFluxFactor I :=
      (hasDerivWithinAt_iff_eq_on_Icc hEn_le_Ep (left_mem_Icc.mpr hEn_le_Ep) fun x _ ↦
        (hasDerivAt_const x (-P.molarFluxFactor I)).hasDerivWithinAt).mp ⟨hode_s, hflux_val⟩
    have hdc_s : ∀ x ∈ Set.Icc P.xEn P.xEp, dc_es x = -P.molarFluxFactor I / P.diffElecSep :=
      fun x hx ↦ by rw [eq_div_iff hDs, mul_comm, hdc_s_flux x hx]
    set δn := c_en P.xCn - P.collectorElecNeg I
    set δs := c_es P.xMidSep - P.avgElecSep I
    set δp := c_ep P.xCp - P.collectorElecPos I
    have hc_n_eq := eq_on_Icc_of_hasDerivWithinAt_eq hCn_le_En (left_mem_Icc.mpr hCn_le_En) hc_n
      (fun x hx ↦ (((P.hasDerivAt_elecConcNegProfile I x).add_const δn).congr_deriv
        (hdc_n x hx).symm).hasDerivWithinAt) (by simp [δn])
    have hc_s_eq := eq_on_Icc_of_hasDerivWithinAt_eq hEn_le_Ep
      ⟨P.xEn_lt_xMidSep.le, P.xMidSep_lt_xEp.le⟩ hc_s
      (fun x hx ↦ (((P.hasDerivAt_elecConcSepProfile I x).add_const δs).congr_deriv
        (hdc_s x hx).symm).hasDerivWithinAt) (by simp [δs])
    have hc_p_eq := eq_on_Icc_of_hasDerivWithinAt_eq hEp_le_Cp (right_mem_Icc.mpr hEp_le_Cp) hc_p
      (fun x hx ↦ (((P.hasDerivAt_elecConcPosProfile I x).add_const δp).congr_deriv
        (hdc_p x hx).symm).hasDerivWithinAt) (by simp [δp])
    have hδ_en : δn = δs := by
      have h1 := hc_n_eq P.xEn (right_mem_Icc.mpr hCn_le_En)
      have h2 := hc_s_eq P.xEn (left_mem_Icc.mpr hEn_le_Ep)
      rw [P.elecConcNegProfile_xEn] at h1; rw [P.elecConcSepProfile_xEn] at h2
      linarith [h1, h2, hcont_en]
    have hδ_ep : δp = δs := by
      have h1 := hc_p_eq P.xEp (left_mem_Icc.mpr hEp_le_Cp)
      have h2 := hc_s_eq P.xEp (right_mem_Icc.mpr hEn_le_Ep)
      rw [P.elecConcPosProfile_xEp] at h1; rw [P.elecConcSepProfile_xEp] at h2
      linarith [h1, h2, hcont_ep]
    have havg_n : intervalAvg c_en P.xCn P.xEn = P.avgElecNeg I + δn := by
      rw [intervalAvg_congr hCn_le_En hc_n_eq,
        intervalAvg_add ((P.continuous_elecConcNegProfile I).intervalIntegrable _ _)
          intervalIntegrable_const, P.intervalAvg_elecConcNegProfile,
        intervalAvg_const P.xCn_lt_xEn.ne]
    have havg_s : intervalAvg c_es P.xEn P.xEp = P.avgElecSep I + δs := by
      rw [intervalAvg_congr hEn_le_Ep hc_s_eq,
        intervalAvg_add ((P.continuous_elecConcSepProfile I).intervalIntegrable _ _)
          intervalIntegrable_const, P.intervalAvg_elecConcSepProfile,
        intervalAvg_const P.xEn_lt_xEp.ne]
    have havg_p : intervalAvg c_ep P.xEp P.xCp = P.avgElecPos I + δp := by
      rw [intervalAvg_congr hEp_le_Cp hc_p_eq,
        intervalAvg_add ((P.continuous_elecConcPosProfile I).intervalIntegrable _ _)
          intervalIntegrable_const, P.intervalAvg_elecConcPosProfile,
        intervalAvg_const P.xEp_lt_xCp.ne]
    have hδs_zero : δs = 0 := by
      have hmass0 := P.avgElec_mass_conservation I
      rw [havg_n, havg_s, havg_p, hδ_en, hδ_ep] at hmass
      have hvol : P.porosityVolume * δs = 0 := by
        rw [porosityVolume_def]; linarith [hmass, hmass0]
      exact (mul_eq_zero.mp hvol).resolve_left P.porosityVolume_pos.ne'
    rw [omegaNeg_def, omegaSep_def, omegaPos_def]
    exact ⟨fun x hx ↦ ⟨by simpa [hδ_en.trans hδs_zero] using hc_n_eq x hx, hdc_n x hx⟩,
      fun x hx ↦ ⟨by simpa [hδs_zero] using hc_s_eq x hx, hdc_s x hx⟩,
      fun x hx ↦ ⟨by simpa [hδ_ep.trans hδs_zero] using hc_p_eq x hx, hdc_p x hx⟩⟩
  · rintro ⟨hn, hs, hp⟩
    rw [omegaNeg_def] at hn ⊢; rw [omegaSep_def] at hs ⊢; rw [omegaPos_def] at hp ⊢
    refine ⟨fun x hx ↦ (((P.hasDerivAt_elecConcNegProfile I x).congr_deriv
        (hn x hx).2.symm).hasDerivWithinAt).congr (fun y hy ↦ (hn y hy).1) (hn x hx).1,
      fun x hx ↦ (((P.hasDerivAt_elecConcSepProfile I x).congr_deriv
        (hs x hx).2.symm).hasDerivWithinAt).congr (fun y hy ↦ (hs y hy).1) (hs x hx).1,
      fun x hx ↦ (((P.hasDerivAt_elecConcPosProfile I x).congr_deriv
        (hp x hx).2.symm).hasDerivWithinAt).congr (fun y hy ↦ (hp y hy).1) (hp x hx).1,
      ((hasDerivWithinAt_iff_eq_on_Icc (u := fun s ↦ P.diffElecNeg * dc_en s)
        hCn_le_En (left_mem_Icc.mpr hCn_le_En) hv_n).mpr fun y hy ↦ by
          rw [(hn y hy).2]; field_simp [hDn, hLn]).1,
      ((hasDerivWithinAt_iff_eq_on_Icc (u := fun s ↦ P.diffElecPos * dc_ep s)
        hEp_le_Cp (right_mem_Icc.mpr hEp_le_Cp) hv_p).mpr fun y hy ↦ by
          rw [(hp y hy).2]; field_simp [hDp, hLp]).1,
      ((hasDerivWithinAt_iff_eq_on_Icc (u := fun s ↦ P.diffElecSep * dc_es s)
        hEn_le_Ep (left_mem_Icc.mpr hEn_le_Ep) fun x _ ↦
          (hasDerivAt_const x (-P.molarFluxFactor I)).hasDerivWithinAt).mpr fun y hy ↦ by
            rw [(hs y hy).2, mul_div_cancel₀ _ hDs]).1,
      by simp [(hn P.xCn (left_mem_Icc.mpr hCn_le_En)).2],
      by simp [(hp P.xCp (right_mem_Icc.mpr hEp_le_Cp)).2], ?_, ?_, ?_, ?_⟩
    · rw [(hn P.xEn (right_mem_Icc.mpr hCn_le_En)).2, (hs P.xEn (left_mem_Icc.mpr hEn_le_Ep)).2,
        xEn_sub_xCn]; field_simp [hDn, hDs, hLn]
    · rw [(hn P.xEn (right_mem_Icc.mpr hCn_le_En)).1, (hs P.xEn (left_mem_Icc.mpr hEn_le_Ep)).1,
        P.elecConcNegProfile_xEn, P.elecConcSepProfile_xEn]
    · rw [(hp P.xEp (left_mem_Icc.mpr hEp_le_Cp)).1, (hs P.xEp (right_mem_Icc.mpr hEn_le_Ep)).1,
        P.elecConcPosProfile_xEp, P.elecConcSepProfile_xEp]
    · rw [intervalAvg_congr hCn_le_En (fun x hx ↦ (hn x hx).1),
        intervalAvg_congr hEn_le_Ep (fun x hx ↦ (hs x hx).1),
        intervalAvg_congr hEp_le_Cp (fun x hx ↦ (hp x hx).1),
        P.intervalAvg_elecConcNegProfile, P.intervalAvg_elecConcSepProfile,
        P.intervalAvg_elecConcPosProfile]
      exact P.avgElec_mass_conservation I

/-! ### 4. Diffusion-Limited Current Bounds and Global Spatial Positivity -/

/-- Sensitivity slope of the negative-collector concentration $\hat{c}_{en,c}(I)$ in $I$. -/
noncomputable def collectorElecNegSlope (P : CellParams) : ℝ :=
  (1 - P.transference) / (P.area * P.faraday) *
    ((P.porosityPos * P.lenPos * (P.transportResPos + P.transportResNeg) +
        P.porositySep * P.lenSep * P.transportResNeg) / P.porosityVolume +
      P.lenNeg / (6 * P.diffElecNeg))

/-- Positive magnitude of the sensitivity slope of $\hat{c}_{ep,c}(I)$ in $I$. -/
noncomputable def collectorElecPosSlopeMag (P : CellParams) : ℝ :=
  (1 - P.transference) / (P.area * P.faraday) *
    ((P.porosityNeg * P.lenNeg * (P.transportResNeg + P.transportResPos) +
        P.porositySep * P.lenSep * P.transportResPos) / P.porosityVolume +
      P.lenPos / (6 * P.diffElecPos))

/-- Lower diffusion-limited current bound $I_e^- = c_e^0 / (c_e^0 - \hat{c}_{en,c}(1))$. -/
noncomputable def diffusionLimitNeg (P : CellParams) : ℝ :=
  P.initConcElec / (P.initConcElec - P.collectorElecNeg 1)
/-- Upper diffusion-limited current bound $I_e^+ = c_e^0 / (c_e^0 - \hat{c}_{ep,c}(1))$. -/
noncomputable def diffusionLimitPos (P : CellParams) : ℝ :=
  P.initConcElec / (P.initConcElec - P.collectorElecPos 1)

theorem collectorElecNegSlope_def (P : CellParams) :
    P.collectorElecNegSlope = (1 - P.transference) / (P.area * P.faraday) *
      ((P.porosityPos * P.lenPos * (P.transportResPos + P.transportResNeg) +
          P.porositySep * P.lenSep * P.transportResNeg) / P.porosityVolume +
        P.lenNeg / (6 * P.diffElecNeg)) := rfl
theorem collectorElecPosSlopeMag_def (P : CellParams) :
    P.collectorElecPosSlopeMag = (1 - P.transference) / (P.area * P.faraday) *
      ((P.porosityNeg * P.lenNeg * (P.transportResNeg + P.transportResPos) +
          P.porositySep * P.lenSep * P.transportResPos) / P.porosityVolume +
        P.lenPos / (6 * P.diffElecPos)) := rfl
theorem diffusionLimitNeg_def (P : CellParams) :
    P.diffusionLimitNeg = P.initConcElec / (P.initConcElec - P.collectorElecNeg 1) := rfl
theorem diffusionLimitPos_def (P : CellParams) :
    P.diffusionLimitPos = P.initConcElec / (P.initConcElec - P.collectorElecPos 1) := rfl

/-- Strict positivity of `collectorElecNegSlope` for every physical cell. -/
theorem collectorElecNegSlope_pos (P : CellParams) [P.IsPhysical] :
    0 < P.collectorElecNegSlope := by
  rw [collectorElecNegSlope_def]
  have hpref : 0 < (1 - P.transference) / (P.area * P.faraday) :=
    div_pos P.one_sub_transference_pos (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos)
  have hnum : 0 < P.porosityPos * P.lenPos * (P.transportResPos + P.transportResNeg) +
      P.porositySep * P.lenSep * P.transportResNeg :=
    add_pos (mul_pos (mul_pos IsPhysical.porosityPos_pos IsPhysical.lenPos_pos)
      (add_pos P.transportResPos_pos P.transportResNeg_pos))
      (mul_pos (mul_pos IsPhysical.porositySep_pos IsPhysical.lenSep_pos) P.transportResNeg_pos)
  exact mul_pos hpref (add_pos (div_pos hnum P.porosityVolume_pos)
    (div_pos IsPhysical.lenNeg_pos (mul_pos (by norm_num) IsPhysical.diffElecNeg_pos)))

/-- Strict positivity of `collectorElecPosSlopeMag` for every physical cell. -/
theorem collectorElecPosSlopeMag_pos (P : CellParams) [P.IsPhysical] :
    0 < P.collectorElecPosSlopeMag := by
  rw [collectorElecPosSlopeMag_def]
  have hpref : 0 < (1 - P.transference) / (P.area * P.faraday) :=
    div_pos P.one_sub_transference_pos (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos)
  have hnum : 0 < P.porosityNeg * P.lenNeg * (P.transportResNeg + P.transportResPos) +
      P.porositySep * P.lenSep * P.transportResPos :=
    add_pos (mul_pos (mul_pos IsPhysical.porosityNeg_pos IsPhysical.lenNeg_pos)
      (add_pos P.transportResNeg_pos P.transportResPos_pos))
      (mul_pos (mul_pos IsPhysical.porositySep_pos IsPhysical.lenSep_pos) P.transportResPos_pos)
  exact mul_pos hpref (add_pos (div_pos hnum P.porosityVolume_pos)
    (div_pos IsPhysical.lenPos_pos (mul_pos (by norm_num) IsPhysical.diffElecPos_pos)))

/-- Explicit affine representation $\hat{c}_{en,c}(I) = c_e^0 + s_n I$ with positive slope. -/
theorem collectorElecNeg_eq_affine (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.collectorElecNeg I = P.initConcElec + P.collectorElecNegSlope * I := by
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  have hA : P.area ≠ 0 := IsPhysical.area_pos.ne'
  have hF : P.faraday ≠ 0 := IsPhysical.faraday_pos.ne'
  have hD : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  have hnum : P.porosityPos * P.lenPos * P.transportResPos -
      P.porosityNeg * P.lenNeg * P.transportResNeg + P.porosityVolume * P.transportResNeg =
      P.porosityPos * P.lenPos * (P.transportResPos + P.transportResNeg) +
        P.porositySep * P.lenSep * P.transportResNeg := by rw [porosityVolume_def]; ring
  rw [collectorElecNeg_def, avgElecNeg_def, avgElecSep_def, initialElectrolyteMass_def,
    collectorElecNegSlope_def, molarFluxFactor_def]
  field_simp [hV, hA, hF, hD]
  linear_combination (1 - P.transference) * I * (6 * P.diffElecNeg) * hnum

/-- Explicit affine representation $\hat{c}_{ep,c}(I) = c_e^0 - s_p I$ with negative slope. -/
theorem collectorElecPos_eq_affine (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.collectorElecPos I = P.initConcElec - P.collectorElecPosSlopeMag * I := by
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  have hA : P.area ≠ 0 := IsPhysical.area_pos.ne'
  have hF : P.faraday ≠ 0 := IsPhysical.faraday_pos.ne'
  have hD : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  have hnum : P.porosityPos * P.lenPos * P.transportResPos -
      P.porosityNeg * P.lenNeg * P.transportResNeg - P.porosityVolume * P.transportResPos =
      -(P.porosityNeg * P.lenNeg * (P.transportResNeg + P.transportResPos) +
        P.porositySep * P.lenSep * P.transportResPos) := by rw [porosityVolume_def]; ring
  rw [collectorElecPos_def, avgElecPos_def, avgElecSep_def, initialElectrolyteMass_def,
    collectorElecPosSlopeMag_def, molarFluxFactor_def]
  field_simp [hV, hA, hF, hD]
  linear_combination (1 - P.transference) * I * (6 * P.diffElecPos) * hnum

/-- For every physical cell, $\hat{c}_{en,c}(I)$ is strictly increasing in $I$. -/
theorem strictMono_collectorElecNeg (P : CellParams) [P.IsPhysical] :
    StrictMono P.collectorElecNeg := fun _ _ hlt ↦ by
  rw [P.collectorElecNeg_eq_affine, P.collectorElecNeg_eq_affine]
  linarith [mul_lt_mul_of_pos_left hlt P.collectorElecNegSlope_pos]

/-- For every physical cell, $\hat{c}_{ep,c}(I)$ is strictly decreasing in $I$. -/
theorem strictAnti_collectorElecPos (P : CellParams) [P.IsPhysical] :
    StrictAnti P.collectorElecPos := fun _ _ hlt ↦ by
  rw [P.collectorElecPos_eq_affine, P.collectorElecPos_eq_affine]
  linarith [mul_lt_mul_of_pos_left hlt P.collectorElecPosSlopeMag_pos]

/-- For every physical cell, $\hat{c}_{en,c}(I)$ is not decreasing in $I$. -/
theorem not_antitone_collectorElecNeg (P : CellParams) [P.IsPhysical] :
    ¬ Antitone P.collectorElecNeg :=
  fun hanti ↦ absurd (hanti zero_le_one) (not_le.mpr (P.strictMono_collectorElecNeg zero_lt_one))

/-- For every physical cell, $\hat{c}_{ep,c}(I)$ is not increasing in $I$. -/
theorem not_monotone_collectorElecPos (P : CellParams) [P.IsPhysical] :
    ¬ Monotone P.collectorElecPos :=
  fun hmono ↦ absurd (hmono zero_le_one) (not_le.mpr (P.strictAnti_collectorElecPos zero_lt_one))

/-- Closed-form ratio $I_e^- = -c_e^0 / s_n$ for the lower diffusion-limited current bound. -/
theorem diffusionLimitNeg_eq_neg_div_slope (P : CellParams) [P.IsPhysical] :
    P.diffusionLimitNeg = -(P.initConcElec / P.collectorElecNegSlope) := by
  rw [diffusionLimitNeg_def, P.collectorElecNeg_eq_affine 1, mul_one,
    show P.initConcElec - (P.initConcElec + P.collectorElecNegSlope) =
      -P.collectorElecNegSlope by ring, div_neg]

/-- Closed-form ratio $I_e^+ = c_e^0 / s_p$ for the upper diffusion-limited current bound. -/
theorem diffusionLimitPos_eq_div_slope (P : CellParams) [P.IsPhysical] :
    P.diffusionLimitPos = P.initConcElec / P.collectorElecPosSlopeMag := by
  rw [diffusionLimitPos_def, P.collectorElecPos_eq_affine 1, mul_one,
    show P.initConcElec - (P.initConcElec - P.collectorElecPosSlopeMag) =
      P.collectorElecPosSlopeMag by ring]

/-- Strict negativity $I_e^- < 0$ of the charging diffusion-limited current bound. -/
theorem diffusionLimitNeg_neg (P : CellParams) [P.IsPhysical] : P.diffusionLimitNeg < 0 := by
  rw [P.diffusionLimitNeg_eq_neg_div_slope]
  exact neg_neg_of_pos (div_pos IsPhysical.initConcElec_pos P.collectorElecNegSlope_pos)

/-- Strict positivity $0 < I_e^+$ of the discharging diffusion-limited current bound. -/
theorem diffusionLimitPos_pos (P : CellParams) [P.IsPhysical] : 0 < P.diffusionLimitPos := by
  rw [P.diffusionLimitPos_eq_div_slope]
  exact div_pos IsPhysical.initConcElec_pos P.collectorElecPosSlopeMag_pos

/-- Strict ordering $I_e^- < I_e^+$ of the two diffusion-limited current bounds. -/
theorem diffusionLimitNeg_lt_diffusionLimitPos (P : CellParams) [P.IsPhysical] :
    P.diffusionLimitNeg < P.diffusionLimitPos :=
  P.diffusionLimitNeg_neg.trans P.diffusionLimitPos_pos

@[simp, grind =] theorem collectorElecNeg_diffusionLimitNeg (P : CellParams) [P.IsPhysical] :
    P.collectorElecNeg P.diffusionLimitNeg = 0 := by
  rw [P.collectorElecNeg_eq_affine, P.diffusionLimitNeg_eq_neg_div_slope, mul_neg,
    mul_div_cancel₀ _ P.collectorElecNegSlope_pos.ne', add_neg_cancel]
@[simp, grind =] theorem collectorElecPos_diffusionLimitPos (P : CellParams) [P.IsPhysical] :
    P.collectorElecPos P.diffusionLimitPos = 0 := by
  rw [P.collectorElecPos_eq_affine, P.diffusionLimitPos_eq_div_slope,
    mul_div_cancel₀ _ P.collectorElecPosSlopeMag_pos.ne', sub_self]
theorem collectorElecNeg_nonneg_iff (P : CellParams) [P.IsPhysical] (I : ℝ) :
    0 ≤ P.collectorElecNeg I ↔ P.diffusionLimitNeg ≤ I := by
  rw [← P.collectorElecNeg_diffusionLimitNeg, P.strictMono_collectorElecNeg.le_iff_le]
theorem collectorElecNeg_pos_iff (P : CellParams) [P.IsPhysical] (I : ℝ) :
    0 < P.collectorElecNeg I ↔ P.diffusionLimitNeg < I := by
  rw [← P.collectorElecNeg_diffusionLimitNeg, P.strictMono_collectorElecNeg.lt_iff_lt]
theorem collectorElecPos_nonneg_iff (P : CellParams) [P.IsPhysical] (I : ℝ) :
    0 ≤ P.collectorElecPos I ↔ I ≤ P.diffusionLimitPos := by
  rw [← P.collectorElecPos_diffusionLimitPos, P.strictAnti_collectorElecPos.le_iff_ge]
theorem collectorElecPos_pos_iff (P : CellParams) [P.IsPhysical] (I : ℝ) :
    0 < P.collectorElecPos I ↔ I < P.diffusionLimitPos := by
  rw [← P.collectorElecPos_diffusionLimitPos, P.strictAnti_collectorElecPos.lt_iff_gt]

private lemma antitoneOn_Icc_three {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c))
    (h3 : AntitoneOn f (Set.Icc c d)) : AntitoneOn f (Set.Icc a d) := by
  have h_right : AntitoneOn f (Set.Icc b d) := fun x hx y hy hxy ↦ by
    rcases le_total y c with hyc | hcy
    · exact h2 ⟨hx.1, hxy.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
    · rcases le_total x c with hxc | hcx
      · exact (h3 ⟨le_rfl, hcd⟩ ⟨hcy, hy.2⟩ hcy).trans (h2 ⟨hx.1, hxc⟩ ⟨hbc, le_rfl⟩ hxc)
      · exact h3 ⟨hcx, hx.2⟩ ⟨hcy, hy.2⟩ hxy
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · exact (h_right ⟨le_rfl, hbc.trans hcd⟩ ⟨hby, hy.2⟩ hby).trans
        (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
    · exact h_right ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma elecConcProfile_neg_add (P : CellParams) [P.IsPhysical] (I x : ℝ) :
    P.elecConcProfile (-I) x + P.elecConcProfile I x = 2 * P.initConcElec := by
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  have hC : P.molarFluxFactor (-I) = -P.molarFluxFactor I := by
    rw [molarFluxFactor_def, molarFluxFactor_def]; ring
  have hsep : P.avgElecSep (-I) + P.avgElecSep I = 2 * P.initConcElec := by
    rw [avgElecSep_def, avgElecSep_def, hC, initialElectrolyteMass_def]
    field_simp [hV]; ring
  rw [elecConcProfile_def, elecConcProfile_def]
  split_ifs
  · rw [elecConcNegProfile_def, elecConcNegProfile_def, collectorElecNeg_def,
      collectorElecNeg_def, avgElecNeg_def, avgElecNeg_def, hC]; linarith
  · rw [elecConcSepProfile_def, elecConcSepProfile_def, hC]; linarith
  · rw [elecConcPosProfile_def, elecConcPosProfile_def, collectorElecPos_def,
      collectorElecPos_def, avgElecPos_def, avgElecPos_def, hC]; linarith

/-- Under discharge ($I \ge 0$), `P.elecConcProfile I` is spatially nonincreasing across
$\Omega = [x_{cn}, x_{cp}]$. -/
theorem antitoneOn_elecConcProfile_of_nonneg (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : 0 ≤ I) : AntitoneOn (P.elecConcProfile I) P.omegaCell := by
  have hC : 0 ≤ P.molarFluxFactor I := by
    rw [molarFluxFactor_def]
    exact mul_nonneg (div_nonneg P.one_sub_transference_pos.le
      (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos).le) hI
  rw [omegaCell_def]
  refine antitoneOn_Icc_three P.xCn_lt_xEn.le P.xEn_lt_xEp.le P.xEp_lt_xCp.le ?_ ?_ ?_
  · intro x hx y hy hxy
    rw [P.elecConcProfile_eq_neg_of_mem_omegaNeg I hx,
      P.elecConcProfile_eq_neg_of_mem_omegaNeg I hy, elecConcNegProfile_def, elecConcNegProfile_def]
    have hsq : (x - P.xCn) ^ 2 ≤ (y - P.xCn) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_right hxy P.xCn) 2
    have hdiv := div_le_div_of_nonneg_right hsq
      (mul_pos (mul_pos zero_lt_two (IsPhysical.diffElecNeg_pos (P := P)))
        (IsPhysical.lenNeg_pos (P := P))).le
    linarith [mul_le_mul_of_nonneg_left hdiv hC]
  · intro x hx y hy hxy
    rw [P.elecConcProfile_eq_sep_of_mem_omegaSep I hx,
      P.elecConcProfile_eq_sep_of_mem_omegaSep I hy, elecConcSepProfile_def, elecConcSepProfile_def]
    have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hxy P.xMidSep)
      (IsPhysical.diffElecSep_pos (P := P)).le
    linarith [mul_le_mul_of_nonneg_left hdiv hC]
  · intro x hx y hy hxy
    rw [P.elecConcProfile_eq_pos_of_mem_omegaPos I hx,
      P.elecConcProfile_eq_pos_of_mem_omegaPos I hy, elecConcPosProfile_def, elecConcPosProfile_def]
    have hsq : (y - P.xCp) ^ 2 ≤ (x - P.xCp) ^ 2 := by
      rw [← neg_sq (y - P.xCp), ← neg_sq (x - P.xCp), neg_sub, neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy P.xCp) 2
    have hdiv := div_le_div_of_nonneg_right hsq
      (mul_pos (mul_pos zero_lt_two (IsPhysical.lenPos_pos (P := P)))
        (IsPhysical.diffElecPos_pos (P := P))).le
    linarith [mul_le_mul_of_nonneg_left hdiv hC]

/-- Under charge ($I \le 0$), `P.elecConcProfile I` is spatially nondecreasing across
$\Omega = [x_{cn}, x_{cp}]$. -/
theorem monotoneOn_elecConcProfile_of_nonpos (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ≤ 0) : MonotoneOn (P.elecConcProfile I) P.omegaCell := fun x hx y hy hxy ↦ by
  have hanti := P.antitoneOn_elecConcProfile_of_nonneg (neg_nonneg.mpr hI) hx hy hxy
  linarith [P.elecConcProfile_neg_add I x, P.elecConcProfile_neg_add I y]

/-- Lower bound $\min(\hat{c}_{en,c}(I), \hat{c}_{ep,c}(I)) \le c_e(x)$ across $\Omega$. -/
theorem min_collectorElec_le_elecConcProfile (P : CellParams) [P.IsPhysical] (I : ℝ) {x : ℝ}
    (hx : x ∈ P.omegaCell) :
    min (P.collectorElecNeg I) (P.collectorElecPos I) ≤ P.elecConcProfile I x := by
  rcases le_total 0 I with hI | hI
  · have hle := P.antitoneOn_elecConcProfile_of_nonneg hI hx ⟨P.xCn_lt_xCp.le, le_rfl⟩
      (mem_omegaCell.mp hx).2
    rw [P.elecConcProfile_xCp] at hle; exact (min_le_right _ _).trans hle
  · have hle := P.monotoneOn_elecConcProfile_of_nonpos hI ⟨le_rfl, P.xCn_lt_xCp.le⟩ hx
      (mem_omegaCell.mp hx).1
    rw [P.elecConcProfile_xCn] at hle; exact (min_le_left _ _).trans hle

/-- Upper bound $c_e(x) \le \max(\hat{c}_{en,c}(I), \hat{c}_{ep,c}(I))$ across $\Omega$. -/
theorem elecConcProfile_le_max_collectorElec (P : CellParams) [P.IsPhysical] (I : ℝ) {x : ℝ}
    (hx : x ∈ P.omegaCell) :
    P.elecConcProfile I x ≤ max (P.collectorElecNeg I) (P.collectorElecPos I) := by
  rcases le_total 0 I with hI | hI
  · have hle := P.antitoneOn_elecConcProfile_of_nonneg hI ⟨le_rfl, P.xCn_lt_xCp.le⟩ hx
      (mem_omegaCell.mp hx).1
    rw [P.elecConcProfile_xCn] at hle; exact hle.trans (le_max_left _ _)
  · have hle := P.monotoneOn_elecConcProfile_of_nonpos hI hx ⟨P.xCn_lt_xCp.le, le_rfl⟩
      (mem_omegaCell.mp hx).2
    rw [P.elecConcProfile_xCp] at hle; exact hle.trans (le_max_right _ _)

/-- Sharp global spatial nonnegativity: `0 ≤ P.elecConcProfile I` on $\Omega \iff
I \in [I_e^-, I_e^+]$. -/
theorem forall_omegaCell_elecConcProfile_nonneg_iff (P : CellParams) [P.IsPhysical] (I : ℝ) :
    (∀ x ∈ P.omegaCell, 0 ≤ P.elecConcProfile I x) ↔
      I ∈ Set.Icc P.diffusionLimitNeg P.diffusionLimitPos := by
  refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ x hx ↦
    (le_min ((P.collectorElecNeg_nonneg_iff I).mpr hlo)
      ((P.collectorElecPos_nonneg_iff I).mpr hhi)).trans
      (P.min_collectorElec_le_elecConcProfile I hx)⟩
  have hcn := hall P.xCn ⟨le_rfl, P.xCn_lt_xCp.le⟩
  have hcp := hall P.xCp ⟨P.xCn_lt_xCp.le, le_rfl⟩
  rw [P.elecConcProfile_xCn, P.collectorElecNeg_nonneg_iff] at hcn
  rw [P.elecConcProfile_xCp, P.collectorElecPos_nonneg_iff] at hcp
  exact ⟨hcn, hcp⟩

/-- Sharp global spatial positivity: `0 < P.elecConcProfile I` on $\Omega \iff
I \in (I_e^-, I_e^+)$. -/
theorem forall_omegaCell_elecConcProfile_pos_iff (P : CellParams) [P.IsPhysical] (I : ℝ) :
    (∀ x ∈ P.omegaCell, 0 < P.elecConcProfile I x) ↔
      I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos := by
  refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ x hx ↦
    (lt_min ((P.collectorElecNeg_pos_iff I).mpr hlo)
      ((P.collectorElecPos_pos_iff I).mpr hhi)).trans_le
      (P.min_collectorElec_le_elecConcProfile I hx)⟩
  have hcn := hall P.xCn ⟨le_rfl, P.xCn_lt_xCp.le⟩
  have hcp := hall P.xCp ⟨P.xCn_lt_xCp.le, le_rfl⟩
  rw [P.elecConcProfile_xCn, P.collectorElecNeg_pos_iff] at hcn
  rw [P.elecConcProfile_xCp, P.collectorElecPos_pos_iff] at hcp
  exact ⟨hcn, hcp⟩

/-- Strict positivity of `collectorElecNeg I` for $I \in (I_e^-, I_e^+)$. -/
theorem collectorElecNeg_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.collectorElecNeg I :=
  (P.collectorElecNeg_pos_iff I).mpr hI.1

/-- Strict positivity of `interfaceElecNeg I` for $I \in (I_e^-, I_e^+)$. -/
theorem interfaceElecNeg_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.interfaceElecNeg I := by
  rw [← P.elecConcProfile_xEn]
  exact (P.forall_omegaCell_elecConcProfile_pos_iff I).mpr hI P.xEn
    ⟨P.xCn_lt_xEn.le, (P.xEn_lt_xEp.trans P.xEp_lt_xCp).le⟩

/-- Strict positivity of `interfaceElecPos I` for $I \in (I_e^-, I_e^+)$. -/
theorem interfaceElecPos_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.interfaceElecPos I := by
  rw [← P.elecConcProfile_xEp]
  exact (P.forall_omegaCell_elecConcProfile_pos_iff I).mpr hI P.xEp
    ⟨(P.xCn_lt_xEn.trans P.xEn_lt_xEp).le, P.xEp_lt_xCp.le⟩

/-- Strict positivity of `collectorElecPos I` for $I \in (I_e^-, I_e^+)$. -/
theorem collectorElecPos_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.collectorElecPos I :=
  (P.collectorElecPos_pos_iff I).mpr hI.2

/-- Strict positivity of `avgElecSep I` for $I \in (I_e^-, I_e^+)$. -/
theorem avgElecSep_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.avgElecSep I := by
  have h1 := P.interfaceElecNeg_pos_of_mem_Ioo hI; have h2 := P.interfaceElecPos_pos_of_mem_Ioo hI
  rw [interfaceElecNeg_def] at h1; rw [interfaceElecPos_def] at h2; linarith

/-- Strict positivity of `avgElecNeg I` for $I \in (I_e^-, I_e^+)$. -/
theorem avgElecNeg_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.avgElecNeg I := by
  have hD : P.diffElecNeg ≠ 0 := IsPhysical.diffElecNeg_pos.ne'
  have hconv : 3 * P.avgElecNeg I = 2 * P.collectorElecNeg I + P.interfaceElecNeg I := by
    rw [collectorElecNeg_def, interfaceElecNeg_def, avgElecNeg_def, transportResNeg_def]
    have hfrac : P.lenNeg / (3 * P.diffElecNeg) - 2 * (P.lenNeg / (6 * P.diffElecNeg)) = 0 := by
      field_simp [hD]; ring
    linear_combination 3 * P.molarFluxFactor I * hfrac
  linarith [P.collectorElecNeg_pos_of_mem_Ioo hI, P.interfaceElecNeg_pos_of_mem_Ioo hI]

/-- Strict positivity of `avgElecPos I` for $I \in (I_e^-, I_e^+)$. -/
theorem avgElecPos_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.avgElecPos I := by
  have hD : P.diffElecPos ≠ 0 := IsPhysical.diffElecPos_pos.ne'
  have hconv : 3 * P.avgElecPos I = 2 * P.collectorElecPos I + P.interfaceElecPos I := by
    rw [collectorElecPos_def, interfaceElecPos_def, avgElecPos_def, transportResPos_def]
    have hfrac : -(P.lenPos / (3 * P.diffElecPos)) + 2 * (P.lenPos / (6 * P.diffElecPos)) = 0 := by
      field_simp [hD]; ring
    linear_combination 3 * P.molarFluxFactor I * hfrac
  linarith [P.collectorElecPos_pos_of_mem_Ioo hI, P.interfaceElecPos_pos_of_mem_Ioo hI]

/-! ### 5. Solid Species Rate Equations, Average Butler–Volmer Law, and External Circuit -/

/-- Negative-electrode solid-phase rate $\varepsilon_n \dot{\overline{c}}_n = -I / (A F L_n)$. -/
theorem solid_conc_neg_rate_eq (P : CellParams) [P.IsPhysical] {dc_n avg_jBV_n I : ℝ}
    (hconc : P.porosityNeg * dc_n = -avg_jBV_n / P.faraday)
    (hI : I = P.area * P.lenNeg * avg_jBV_n) :
    P.porosityNeg * dc_n = -I / (P.area * P.faraday * P.lenNeg) := by
  have hA := (IsPhysical.area_pos (P := P)).ne'; have hL := (IsPhysical.lenNeg_pos (P := P)).ne'
  rw [hconc, hI]; field_simp [hA, hL]

/-- Positive-electrode solid-phase rate $\varepsilon_p \dot{\overline{c}}_p = I / (A F L_p)$. -/
theorem solid_conc_pos_rate_eq (P : CellParams) [P.IsPhysical] {dc_p avg_jBV_p I : ℝ}
    (hconc : P.porosityPos * dc_p = -avg_jBV_p / P.faraday)
    (hI : I = -P.area * P.lenPos * avg_jBV_p) :
    P.porosityPos * dc_p = I / (P.area * P.faraday * P.lenPos) := by
  have hA := (IsPhysical.area_pos (P := P)).ne'; have hL := (IsPhysical.lenPos_pos (P := P)).ne'
  rw [hconc, hI]; field_simp [hA, hL]

/-- Global solid-phase lithium conservation rate across the anode and cathode. -/
theorem solid_conc_global_rate_balance (P : CellParams) [P.IsPhysical] {dc_n dc_p I : ℝ}
    (hn : P.porosityNeg * dc_n = -I / (P.area * P.faraday * P.lenNeg))
    (hp : P.porosityPos * dc_p = I / (P.area * P.faraday * P.lenPos)) :
    P.area * P.lenNeg * (P.porosityNeg * dc_n) +
      P.area * P.lenPos * (P.porosityPos * dc_p) = 0 := by
  have hA := (IsPhysical.area_pos (P := P)).ne'; have hLn := (IsPhysical.lenNeg_pos (P := P)).ne'
  have hLp := (IsPhysical.lenPos_pos (P := P)).ne'
  rw [hn, hp]; field_simp [hA, hLn, hLp]; ring

end CellParams

/-- Benchmark counterexample to antitone negative-collector concentration on `sampleCellParams`. -/
theorem not_antitone_sampleCellParams_collectorElecNeg :
    ¬ Antitone sampleCellParams.collectorElecNeg :=
  sampleCellParams.not_antitone_collectorElecNeg
/-- Benchmark counterexample to monotone positive-collector concentration on `sampleCellParams`. -/
theorem not_monotone_sampleCellParams_collectorElecPos :
    ¬ Monotone sampleCellParams.collectorElecPos :=
  sampleCellParams.not_monotone_collectorElecPos

/-- Average Butler–Volmer reaction current $2 j^0\,\mathrm{bsinh}(f \eta / 2, \alpha)$. -/
noncomputable def avgButlerVolmerCurrent (j0 f η α : ℝ) : ℝ :=
  2 * j0 * Real.bsinh (f * η / 2) α
/-- External circuit terminal voltage $R_{\mathrm{ext}} I + U_{\mathrm{ext}}$. -/
def externalCircuitPotential (R_ext U_ext I : ℝ) : ℝ := R_ext * I + U_ext

theorem avgButlerVolmerCurrent_def (j0 f η α : ℝ) :
    avgButlerVolmerCurrent j0 f η α = 2 * j0 * Real.bsinh (f * η / 2) α := rfl
theorem externalCircuitPotential_def (R_ext U_ext I : ℝ) :
    externalCircuitPotential R_ext U_ext I = R_ext * I + U_ext := rfl

/-- Equivalence between `avgButlerVolmerCurrent` and $j^0 \chi(f, \eta, \alpha)$. -/
theorem avgButlerVolmerCurrent_eq_mul_butlerVolmerChi (j0 f η α : ℝ) :
    avgButlerVolmerCurrent j0 f η α = j0 * Real.butlerVolmerChi f η α := by
  rw [avgButlerVolmerCurrent_def, Real.butlerVolmerChi_eq_two_mul_bsinh]; ring
@[simp, grind =] theorem avgButlerVolmerCurrent_zero_eta (j0 f α : ℝ) :
    avgButlerVolmerCurrent j0 f 0 α = 0 := by simp [avgButlerVolmerCurrent_def]
@[simp, grind =] theorem avgButlerVolmerCurrent_zero_j0 (f η α : ℝ) :
    avgButlerVolmerCurrent 0 f η α = 0 := by simp [avgButlerVolmerCurrent_def]
@[simp, grind =] theorem avgButlerVolmerCurrent_inv_two (j0 f η : ℝ) :
    avgButlerVolmerCurrent j0 f η 2⁻¹ = 2 * j0 * Real.sinh (f * η / 2) := by
  simp [avgButlerVolmerCurrent_def]

/-- At $\alpha = 1/2$, `avgButlerVolmerCurrent` reduces to $2 j^0 \sinh(f \eta / 2)$. -/
theorem avgButlerVolmerCurrent_half (j0 f η : ℝ) :
    avgButlerVolmerCurrent j0 f η (1 / 2) = 2 * j0 * Real.sinh (f * η / 2) := by
  simpa only [one_div] using avgButlerVolmerCurrent_inv_two j0 f η

@[simp, grind =] theorem externalCircuitPotential_zero_current (R_ext U_ext : ℝ) :
    externalCircuitPotential R_ext U_ext 0 = U_ext := by simp [externalCircuitPotential_def]
@[simp, grind =] theorem externalCircuitPotential_zero_res (U_ext I : ℝ) :
    externalCircuitPotential 0 U_ext I = U_ext := by simp [externalCircuitPotential_def]

/-- Kirchhoff external-circuit resistance characterization for nonzero cell current $I \neq 0$. -/
theorem externalCircuitPotential_eq_iff_res_eq {φ_cp φ_cn R_ext U_ext I : ℝ} (hI : I ≠ 0) :
    φ_cp - φ_cn = externalCircuitPotential R_ext U_ext I ↔
      R_ext = (φ_cp - φ_cn - U_ext) / I := by
  rw [externalCircuitPotential_def, eq_div_iff hI]
  constructor <;> intro h <;> linarith

end DoyleFullerNewman
