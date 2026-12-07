module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Lobe Dynamics,
   Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat
   Qubit", arXiv:2604.24042 (v1), https://arxiv.org/abs/2604.24042. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2604_24042.HamiltonianSkeleton
public import Papers.arxiv_2604_24042.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Perturbed Gate-Stage Vector Field and Aperiodic Melnikov Splitting Integral

Formalizes Section 5.1 and the analytic Melnikov kernel / derivative calculations of Appendix A.2
of Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
in the Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`) under standard Lean axioms:

1. **Perturbed gate-stage vector field (`Kerr_cat_qubit_Arxiv.tex:1046-1090`)**:
   the Gaussian gate envelope `gaussianPulse`, the gate-stage pump `gatePump`, the time-dependent
   perturbation `kpoGatePerturbation`, the exact decomposition `planarKpoField_gate_eq`,
   `ContDiff ℝ ⊤` smoothness, and uniform `C²` bounds (`exists_bound_kpoGatePerturbation`) on any
   bounded phase-space ball `‖u‖ ≤ R` for `Dynamics.malhotraWiggins_aperiodic_melnikov_splitting`.
2. **Evaluation of `Dynamics.aperiodicMelnikov` (`Kerr_cat_qubit_Arxiv.tex:1091-1205`)**:
   the scalar Melnikov kernel `melnikovKernelG`, splitting into pulse-modulation, dissipation, and
   detuning terms (`aperiodicMelnikov_kpoGatePerturbation_split`), exact detuning cancellation
   (`kpo_melnikov_detuning_zero`), dissipation offset `-κ * canonicalLobeArea K p₀`
   (`kpo_melnikov_dissipation`), integration by parts of the pulse term
   (`kpo_melnikov_pulse_ibp`), and the final simplified splitting formula
   `aperiodicMelnikov_kpoGatePerturbation` together with its value at `t₀ = 0`
   (`aperiodicMelnikov_canonical_eval_zero`).
3. **Analytic properties and derivative of `melnikovKernelG`
   (`Kerr_cat_qubit_Arxiv.tex:1515-1545`)**:
   the `sech²` representation `melnikovKernelG_eq_sech_sq`, oddness `melnikovKernelG_neg`,
   vanishing at `t₀ = 0` (`melnikovKernelG_zero`), positivity/negativity on `(0, ∞)` / `(-∞, 0)`,
   decay to `0` as `t₀ → ±∞`, and the folded half-line derivative representation
   `melnikovKernelGDeriv` together with `integrableOn_melnikovKernelGDeriv`,
   `hasDerivAt_melnikovKernelG`, and `continuous_melnikovKernelGDeriv`.

## Main declarations

* `gaussianPulse`, `gatePump`, `kpoGatePerturbation`, `planarKpoField_gate_eq`,
  `contDiff_kpoGatePerturbation`, `exists_bound_kpoGatePerturbation`.
* `melnikovKernelG`, `aperiodicMelnikov_kpoGatePerturbation_split`, `kpo_melnikov_detuning_zero`,
  `kpo_melnikov_dissipation`, `kpo_melnikov_pulse_ibp`, `aperiodicMelnikov_kpoGatePerturbation`,
  `aperiodicMelnikov_canonical_eval_zero`.
* `melnikovKernelG_eq_sech_sq`, `melnikovKernelG_neg`, `melnikovKernelG_zero`,
  `melnikovKernelG_pos_of_pos`, `melnikovKernelG_neg_of_neg`, `tendsto_melnikovKernelG_atTop`,
  `tendsto_melnikovKernelG_atBot`, `melnikovKernelGDeriv`, `integrableOn_melnikovKernelGDeriv`,
  `hasDerivAt_melnikovKernelG`, `continuous_melnikovKernelGDeriv`.

## Source correspondence

- `Kerr_cat_qubit_Arxiv.tex:1056-1090` (Eq. (33)): `gaussianPulse`, `gatePump`,
  `kpoGatePerturbation`, `planarKpoField_gate_eq`, `contDiff_kpoGatePerturbation`,
  `exists_bound_kpoGatePerturbation`.
- `Kerr_cat_qubit_Arxiv.tex:1096-1205` (Eqs. (34)–(37)): `melnikovKernelG`,
  `aperiodicMelnikov_kpoGatePerturbation_split`, `kpo_melnikov_detuning_zero`,
  `kpo_melnikov_dissipation`, `kpo_melnikov_pulse_ibp`, `aperiodicMelnikov_kpoGatePerturbation`,
  `aperiodicMelnikov_canonical_eval_zero`.
- `Kerr_cat_qubit_Arxiv.tex:1515-1545`: `melnikovKernelG_eq_sech_sq`, `melnikovKernelG_neg`,
  `melnikovKernelG_zero`, `melnikovKernelG_pos_of_pos`, `melnikovKernelG_neg_of_neg`,
  `tendsto_melnikovKernelG_atTop`, `tendsto_melnikovKernelG_atBot`, `melnikovKernelGDeriv`,
  `integrableOn_melnikovKernelGDeriv`, `hasDerivAt_melnikovKernelG`,
  `continuous_melnikovKernelGDeriv`.
-/

public section

namespace Papers.arxiv_2604_24042

open Filter MeasureTheory Set Topology

/-! ### 1. Perturbed Gate-Stage Vector Field and Uniform `C²` Bounds -/

section PerturbedGateVectorField

/-- Gaussian gate envelope `p₁(t) = A * exp (-t² / (2 σ²))`. -/
noncomputable def gaussianPulse (A σ t : ℝ) : ℝ :=
  A * Real.exp (-t ^ 2 / (2 * σ ^ 2))

/-- Defining function equation for `gaussianPulse`. -/
theorem gaussianPulse_def (A σ : ℝ) :
    gaussianPulse A σ = fun t ↦ A * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianPulse; rfl

/-- Applied evaluation formula for `gaussianPulse`. -/
@[simp]
theorem gaussianPulse_apply (A σ t : ℝ) :
    gaussianPulse A σ t = A * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianPulse; rfl

/-- Even symmetry `gaussianPulse A σ (-t) = gaussianPulse A σ t`. -/
theorem gaussianPulse_neg (A σ t : ℝ) :
    gaussianPulse A σ (-t) = gaussianPulse A σ t := by
  simp

private lemma exp_neg_sq_div_le_one (σ u : ℝ) :
    Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u))
    (by positivity))

/-- Pointwise bound `|gaussianPulse A σ t| ≤ |A|` for all `t : ℝ`. -/
theorem abs_gaussianPulse_le (A σ t : ℝ) :
    |gaussianPulse A σ t| ≤ |A| := by
  rw [gaussianPulse_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg A) (exp_neg_sq_div_le_one σ t)

/-- Gate-stage parametric pump `P(t) = p₀ + ε * p₁(t)` with baseline `p₀` and pulse `p₁`. -/
noncomputable def gatePump (p₀ ε A σ t : ℝ) : ℝ :=
  p₀ + ε * gaussianPulse A σ t

/-- Defining function equation for `gatePump`. -/
theorem gatePump_def (p₀ ε A σ : ℝ) :
    gatePump p₀ ε A σ = fun t ↦ p₀ + ε * gaussianPulse A σ t := by
  unfold gatePump; rfl

/-- Applied evaluation formula for `gatePump`. -/
@[simp]
theorem gatePump_apply (p₀ ε A σ t : ℝ) :
    gatePump p₀ ε A σ t = p₀ + ε * gaussianPulse A σ t := by
  unfold gatePump; rfl

/-- Nonautonomous first-order perturbation vector field `g(t, x, y)` in the gate stage,
combining Gaussian pulse modulation, single-photon dissipation `κ`, and detuning `Δ`. -/
noncomputable def kpoGatePerturbation (κ Δ A σ t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (gaussianPulse A σ t * u.1 - (κ / 2) * u.1 + Δ * u.2,
    -gaussianPulse A σ t * u.2 - (κ / 2) * u.2 - Δ * u.1)

/-- Defining function equation for `kpoGatePerturbation`. -/
theorem kpoGatePerturbation_def (κ Δ A σ t : ℝ) :
    kpoGatePerturbation κ Δ A σ t = fun u ↦
      (gaussianPulse A σ t * u.1 - (κ / 2) * u.1 + Δ * u.2,
        -gaussianPulse A σ t * u.2 - (κ / 2) * u.2 - Δ * u.1) := by
  unfold kpoGatePerturbation; rfl

/-- Applied evaluation formula for `kpoGatePerturbation`. -/
@[simp]
theorem kpoGatePerturbation_apply (κ Δ A σ t : ℝ) (u : ℝ × ℝ) :
    kpoGatePerturbation κ Δ A σ t u =
      (gaussianPulse A σ t * u.1 - (κ / 2) * u.1 + Δ * u.2,
        -gaussianPulse A σ t * u.2 - (κ / 2) * u.2 - Δ * u.1) := by
  unfold kpoGatePerturbation; rfl

/-- Exact perturbed-Hamiltonian decomposition of the gate-stage planar KPO vector field:
`planarKpoField (ε * κ) (ε * Δ) K (gatePump p₀ ε A σ t) u` equals
`X_{effectiveHamiltonian 0 K p₀} u + ε • kpoGatePerturbation κ Δ A σ t u`. -/
theorem planarKpoField_gate_eq (κ Δ K p₀ ε A σ t : ℝ) (u : ℝ × ℝ) :
    planarKpoField (ε * κ) (ε * Δ) K (gatePump p₀ ε A σ t) u =
      TauCeti.stdSymplecticForm.hamiltonianVectorField
          (effectiveHamiltonian 0 K p₀) u +
        ε • kpoGatePerturbation κ Δ A σ t u := by
  rw [hamiltonianVectorField_effectiveHamiltonian, planarKpoField_apply, planarKpoField_apply,
    gatePump_apply, kpoGatePerturbation_apply]
  ext <;> dsimp <;> ring

private lemma contDiff_gaussianPulse (A σ : ℝ) :
    ContDiff ℝ ⊤ (gaussianPulse A σ) := by
  rw [gaussianPulse_def]
  exact contDiff_const.mul ((((contDiff_id.pow 2).neg).div_const (2 * σ ^ 2)).exp)

/-- Joint space-time smoothness (`ContDiff ℝ ⊤`) of
`Function.uncurry (kpoGatePerturbation κ Δ A σ)`. -/
theorem contDiff_kpoGatePerturbation (κ Δ A σ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (kpoGatePerturbation κ Δ A σ)) := by
  have hpulse : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦ gaussianPulse A σ p.1) :=
    (contDiff_gaussianPulse A σ).comp contDiff_fst
  have hu1 : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hu2 : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hf1 : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦
      gaussianPulse A σ p.1 * p.2.1 - (κ / 2) * p.2.1 + Δ * p.2.2) :=
    ((hpulse.mul hu1).sub (contDiff_const.mul hu1)).add (contDiff_const.mul hu2)
  have hf2 : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦
      -gaussianPulse A σ p.1 * p.2.2 - (κ / 2) * p.2.2 - Δ * p.2.1) :=
    (((hpulse.neg).mul hu2).sub (contDiff_const.mul hu2)).sub (contDiff_const.mul hu1)
  have hprod : Function.uncurry (kpoGatePerturbation κ Δ A σ) = fun p : ℝ × (ℝ × ℝ) ↦
      (gaussianPulse A σ p.1 * p.2.1 - (κ / 2) * p.2.1 + Δ * p.2.2,
        -gaussianPulse A σ p.1 * p.2.2 - (κ / 2) * p.2.2 - Δ * p.2.1) :=
    funext fun p ↦ kpoGatePerturbation_apply κ Δ A σ p.1 p.2
  rw [hprod]
  exact hf1.prodMk hf2

private lemma hasDerivAt_gaussianPulse (A σ t : ℝ) :
    HasDerivAt (gaussianPulse A σ)
      (A * (-t / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) t := by
  rw [gaussianPulse_def]
  have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
    convert ((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2) using 1; ring
  convert hsq.exp.const_mul A using 1; ring

private lemma hasDerivAt_gaussianPulseDeriv (A σ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * (-s / σ ^ 2 * Real.exp (-s ^ 2 / (2 * σ ^ 2))))
      (A * (((t / σ) ^ 2 - 1) / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) t := by
  by_cases hσ : σ = 0
  · subst hσ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      Real.exp_zero, mul_zero, mul_one]
    exact hasDerivAt_const t (0 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ ↦ -s / σ ^ 2) (-1 / σ ^ 2) t := by
      convert (hasDerivAt_id' t).neg.div_const (σ ^ 2) using 1
    have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
      convert ((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2) using 1; ring
    convert (hlin.mul hsq.exp).const_mul A using 1
    field_simp [hσ]; ring

private lemma abs_mul_exp_neg_half_sq_le_one (z : ℝ) :
    |z| * Real.exp (-z ^ 2 / 2) ≤ 1 := by
  have hsq : 0 ≤ (|z| - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at hsq
  have hle : |z| ≤ Real.exp (z ^ 2 / 2) :=
    (by linarith : |z| ≤ z ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
  rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg,
    mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact hle

private lemma sq_add_one_mul_exp_neg_half_sq_le_two (z : ℝ) :
    (z ^ 2 + 1) * Real.exp (-z ^ 2 / 2) ≤ 2 := by
  have hle : z ^ 2 + 1 ≤ 2 * Real.exp (z ^ 2 / 2) :=
    (by linarith : z ^ 2 + 1 ≤ 2 * (z ^ 2 / 2 + 1)).trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
  rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg,
    mul_inv_le_iff₀ (Real.exp_pos _)]
  exact hle

private lemma abs_gauss_deriv_le {σ : ℝ} (hσ : σ ≠ 0) (u : ℝ) :
    |u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))| ≤ 1 / |σ| := by
  have heq : |u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))| =
      (1 / |σ|) * (|u / σ| * Real.exp (-(u / σ) ^ 2 / 2)) := by
    rw [abs_mul, abs_div, abs_pow, abs_div, abs_of_pos (Real.exp_pos _),
      show -(u / σ) ^ 2 / 2 = -u ^ 2 / (2 * σ ^ 2) by ring]
    field_simp [abs_pos.mpr hσ]
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) (abs_mul_exp_neg_half_sq_le_one (u / σ))

private lemma abs_neg_gauss_deriv_le {σ : ℝ} (hσ : σ ≠ 0) (u : ℝ) :
    |-u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))| ≤ 1 / |σ| := by
  rw [neg_div, neg_mul, abs_neg]; exact abs_gauss_deriv_le hσ u

private lemma abs_gaussianPulseDeriv_le (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    |A * (-t / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))| ≤ |A| / |σ| := by
  rw [abs_mul, div_eq_mul_one_div |A| |σ|]
  exact mul_le_mul_of_nonneg_left (abs_neg_gauss_deriv_le hσ t) (abs_nonneg A)

private lemma abs_gaussianPulseSecondDeriv_le (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    |A * (((t / σ) ^ 2 - 1) / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))| ≤
      2 * |A| / σ ^ 2 := by
  have hsub : |(t / σ) ^ 2 - 1| ≤ (t / σ) ^ 2 + 1 :=
    (abs_sub _ _).trans_eq (by rw [abs_sq, abs_one])
  have h1 : |A * (((t / σ) ^ 2 - 1) / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))| =
      (|A| / σ ^ 2) * (|(t / σ) ^ 2 - 1| * Real.exp (-(t / σ) ^ 2 / 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_sq,
      show -(t / σ) ^ 2 / 2 = -t ^ 2 / (2 * σ ^ 2) by ring]; ring
  rw [h1, show 2 * |A| / σ ^ 2 = (|A| / σ ^ 2) * 2 by ring]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le).trans
      (sq_add_one_mul_exp_neg_half_sq_le_two (t / σ))) (by positivity)

private noncomputable def gateLinearBase (κ Δ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(κ / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + Δ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(κ / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private noncomputable def gatePulseAxis : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma uncurry_kpoGatePerturbation_eq (κ Δ A σ : ℝ) (p : ℝ × (ℝ × ℝ)) :
    Function.uncurry (kpoGatePerturbation κ Δ A σ) p =
      gateLinearBase κ Δ p.2 + gaussianPulse A σ p.1 • gatePulseAxis p.2 := by
  rw [Function.uncurry_apply_pair, kpoGatePerturbation_apply]
  ext <;> simp [gateLinearBase, gatePulseAxis] <;> ring

/-- Uniform `C²` bounds on `kpoGatePerturbation` and its first two Fréchet derivatives over
`ℝ × {u | ‖u‖ ≤ R}` for any `R ≥ 0` and `σ ≠ 0`. -/
theorem exists_bound_kpoGatePerturbation (κ Δ A : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ M_g ≥ 0, ∀ t : ℝ, ∀ u : ℝ × ℝ, ‖u‖ ≤ R →
      ‖kpoGatePerturbation κ Δ A σ t u‖ ≤ M_g ∧
        ‖fderiv ℝ (Function.uncurry (kpoGatePerturbation κ Δ A σ)) (t, u)‖ ≤ M_g ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry (kpoGatePerturbation κ Δ A σ))) (t, u)‖ ≤
          M_g := by
  let L₀ := gateLinearBase κ Δ
  let J := gatePulseAxis
  let π₁ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let C₀ := L₀.comp π₂
  let K₁ := J.comp π₂
  let B₂ := (ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ) π₁).comp J
  let D₂a := π₁.smulRight K₁
  let D₂b := B₂.comp π₂
  let D₂c :=
    (ContinuousLinearMap.smulRightL ℝ (ℝ × (ℝ × ℝ)) ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) π₁).comp D₂b
  let φ := gaussianPulse A σ
  let φ' : ℝ → ℝ := fun t ↦ A * (-t / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
  let φ'' : ℝ → ℝ := fun t ↦
    A * (((t / σ) ^ 2 - 1) / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
  let g := Function.uncurry (kpoGatePerturbation κ Δ A σ)
  have hg_eq : g = fun p ↦ C₀ p + φ p.1 • K₁ p :=
    funext fun p ↦ uncurry_kpoGatePerturbation_eq κ Δ A σ p
  have hφ_fderiv : ∀ p : ℝ × (ℝ × ℝ),
      HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ φ q.1) (φ' p.1 • π₁) p := fun p ↦
    ((hasDerivAt_gaussianPulse A σ p.1).comp_hasFDerivAt p π₁.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp [φ', π₁])
  have hfderiv1 : ∀ p : ℝ × (ℝ × ℝ),
      HasFDerivAt g (C₀ + φ p.1 • K₁ + φ' p.1 • B₂ p.2) p := fun p ↦ by
    rw [hg_eq]
    have hsm : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ φ q.1 • K₁ q)
        (φ p.1 • K₁ + φ' p.1 • B₂ p.2) p :=
      ((hφ_fderiv p).smul K₁.hasFDerivAt).congr_fderiv
        (by congr 1; refine ContinuousLinearMap.ext fun q ↦ ?_; simp [B₂, K₁, π₁, π₂, smul_smul])
    exact (C₀.hasFDerivAt.add hsm).congr_fderiv (add_assoc _ _ _).symm
  have hfderiv1_eq : fderiv ℝ g = fun p ↦ C₀ + φ p.1 • K₁ + φ' p.1 • B₂ p.2 :=
    funext fun p ↦ (hfderiv1 p).fderiv
  have hfderiv2 : ∀ p : ℝ × (ℝ × ℝ),
      HasFDerivAt (fderiv ℝ g) (φ' p.1 • (D₂a + D₂b) + φ'' p.1 • D₂c p) p := fun p ↦ by
    rw [hfderiv1_eq]
    have h1 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ φ q.1 • K₁) (φ' p.1 • D₂a) p :=
      ((hφ_fderiv p).smul_const K₁).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ ContinuousLinearMap.ext fun v ↦ by
          simp [D₂a, π₁, smul_smul])
    have hφ' : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ φ' q.1) (φ'' p.1 • π₁) p :=
      ((hasDerivAt_gaussianPulseDeriv A σ p.1).comp_hasFDerivAt p π₁.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [φ'', π₁])
    have h2 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ φ' q.1 • B₂ q.2)
        (φ' p.1 • D₂b + φ'' p.1 • D₂c p) p :=
      (hφ'.smul D₂b.hasFDerivAt).congr_fderiv (by
        congr 1; refine ContinuousLinearMap.ext fun q ↦ ContinuousLinearMap.ext fun v ↦ ?_
        simp [D₂c, D₂b, π₁, π₂, smul_smul])
    exact (((hasFDerivAt_const C₀ p).add h1).add h2).congr_fderiv
      (by rw [zero_add, ← add_assoc, ← smul_add])
  have hfderiv2_eq : ∀ p, fderiv ℝ (fderiv ℝ g) p = φ' p.1 • (D₂a + D₂b) + φ'' p.1 • D₂c p :=
    fun p ↦ (hfderiv2 p).fderiv
  let M₀ := (‖L₀‖ + |A| * ‖J‖) * R
  let M₁ := ‖C₀‖ + |A| * ‖K₁‖ + (|A| / |σ|) * ‖B₂‖ * R
  let M₂ := (|A| / |σ|) * ‖D₂a + D₂b‖ + (2 * |A| / σ ^ 2) * ‖D₂c‖ * R
  refine ⟨max M₀ (max M₁ M₂), (by positivity : 0 ≤ M₀).trans (le_max_left _ _),
    fun t u hu ↦ ⟨?_, ?_, ?_⟩⟩
  · have h0 : ‖kpoGatePerturbation κ Δ A σ t u‖ ≤ M₀ := by
      change ‖Function.uncurry (kpoGatePerturbation κ Δ A σ) (t, u)‖ ≤ M₀
      rw [uncurry_kpoGatePerturbation_eq]
      have hL := (L₀.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
      have hJ := mul_le_mul (abs_gaussianPulse_le A σ t)
        ((J.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg A)
      calc ‖L₀ u + φ t • J u‖
          ≤ ‖L₀ u‖ + |φ t| * ‖J u‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (L₀ u) (φ t • J u)
        _ ≤ ‖L₀‖ * R + |A| * (‖J‖ * R) := add_le_add hL hJ
        _ = M₀ := by ring
    exact h0.trans (le_max_left _ _)
  · have h1 : ‖fderiv ℝ g (t, u)‖ ≤ M₁ := by
      rw [hfderiv1_eq]
      have hK := mul_le_mul_of_nonneg_right (abs_gaussianPulse_le A σ t) (norm_nonneg K₁)
      have hB := mul_le_mul (abs_gaussianPulseDeriv_le A hσ t)
        ((B₂.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg B₂)))
        (norm_nonneg _) (by positivity)
      calc ‖C₀ + φ t • K₁ + φ' t • B₂ u‖
          ≤ (‖C₀‖ + ‖φ t • K₁‖) + ‖φ' t • B₂ u‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖C₀‖ + |φ t| * ‖K₁‖ + |φ' t| * ‖B₂ u‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖C₀‖ + |A| * ‖K₁‖ + (|A| / |σ|) * (‖B₂‖ * R) :=
            add_le_add (add_le_add le_rfl hK) hB
        _ = M₁ := by ring
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h2 : ‖fderiv ℝ (fderiv ℝ g) (t, u)‖ ≤ M₂ := by
      rw [hfderiv2_eq (t, u)]
      have hD₂c_eq : D₂c (t, u) = D₂c (0, u) := by
        refine ContinuousLinearMap.ext fun q ↦ ContinuousLinearMap.ext fun v ↦ ?_
        simp [D₂c, D₂b, π₁, π₂]
      have hnorm_0u : ‖((0, u) : ℝ × (ℝ × ℝ))‖ ≤ R := by
        change max ‖(0 : ℝ)‖ ‖u‖ ≤ R; rw [norm_zero]; exact max_le hR hu
      have ha := mul_le_mul_of_nonneg_right (abs_gaussianPulseDeriv_le A hσ t)
        (norm_nonneg (D₂a + D₂b))
      have hb := mul_le_mul (abs_gaussianPulseSecondDeriv_le A hσ t)
        ((D₂c.le_opNorm (0, u)).trans (mul_le_mul_of_nonneg_left hnorm_0u (norm_nonneg D₂c)))
        (norm_nonneg _) (by positivity)
      calc ‖φ' t • (D₂a + D₂b) + φ'' t • D₂c (t, u)‖
          ≤ ‖φ' t • (D₂a + D₂b)‖ + ‖φ'' t • D₂c (t, u)‖ := norm_add_le _ _
        _ = |φ' t| * ‖D₂a + D₂b‖ + |φ'' t| * ‖D₂c (0, u)‖ := by
            rw [hD₂c_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|A| / |σ|) * ‖D₂a + D₂b‖ + (2 * |A| / σ ^ 2) * (‖D₂c‖ * R) := add_le_add ha hb
        _ = M₂ := by ring
    exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))

end PerturbedGateVectorField

/-! ### 2. Evaluation of `Dynamics.aperiodicMelnikov` Along `canonicalHomoclinic` -/

section MelnikovEvaluation

/-- Normalized pulse-ramp Melnikov kernel integral
`G_σ(t₀) = ∫ t, (-(t + t₀) / σ² * exp (-(t + t₀)² / (2 σ²))) * (x_h(t) * y_h(t))`. -/
noncomputable def melnikovKernelG (K p₀ σ t₀ : ℝ) : ℝ :=
  ∫ t : ℝ, (-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) *
    ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)

/-- Defining function equation for `melnikovKernelG`. -/
theorem melnikovKernelG_def (K p₀ σ : ℝ) :
    melnikovKernelG K p₀ σ = fun t₀ ↦
      ∫ t : ℝ, (-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) *
        ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2) := by
  unfold melnikovKernelG; rfl

/-- Applied evaluation formula for `melnikovKernelG`. -/
theorem melnikovKernelG_apply (K p₀ σ t₀ : ℝ) :
    melnikovKernelG K p₀ σ t₀ =
      ∫ t : ℝ, (-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) *
        ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2) := by
  unfold melnikovKernelG; rfl

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) volume := by
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Ioi 0) volume :=
    MeasureTheory.IntegrableOn.congr_fun
      (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0)
      (fun t ht ↦ by rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Iic 0) volume :=
    MeasureTheory.IntegrableOn.congr_fun
      (integrableOn_exp_mul_Iic (a := a) (by linarith) 0)
      (fun t ht ↦ by rw [abs_of_nonpos (mem_Iic.mp ht)]; congr 1; ring) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_neg.union hint_pos

private lemma tendsto_zero_of_abs_le_const_mul {l : Filter ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hg : Tendsto g l (𝓝 0)) (hle : ∀ t, |f t| ≤ C * |g t|) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun t ↦ C * |g t|) l (𝓝 0) := by
    simpa [abs_zero, mul_zero] using hg.abs.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun _ ↦ norm_nonneg _) fun t ↦ by simpa [Real.norm_eq_abs] using hle t

private lemma hasDerivAt_canonicalHomoclinic_fst {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).1)
      (p₀ * (canonicalHomoclinic K p₀ t).1 +
        K * (canonicalHomoclinic K p₀ t).2 *
          ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2)) t := by
  have hder := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (canonicalHomoclinic_hasDerivAt hK hp₀ t)
  change HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).1) _ t at hder
  convert hder using 1
  rw [ContinuousLinearMap.coe_fst', hamiltonianVectorField_effectiveHamiltonian,
    planarKpoField_apply]
  dsimp only; ring

private lemma hasDerivAt_canonicalHomoclinic_snd {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).2)
      (-p₀ * (canonicalHomoclinic K p₀ t).2 -
        K * (canonicalHomoclinic K p₀ t).1 *
          ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2)) t := by
  have hder := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (canonicalHomoclinic_hasDerivAt hK hp₀ t)
  change HasDerivAt (fun s ↦ (canonicalHomoclinic K p₀ s).2) _ t at hder
  convert hder using 1
  rw [ContinuousLinearMap.coe_snd', hamiltonianVectorField_effectiveHamiltonian,
    planarKpoField_apply]
  dsimp only; ring

private lemma continuous_cosh_two (p₀ : ℝ) :
    Continuous (fun s : ℝ ↦ Real.cosh (2 * p₀ * s)) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)

private lemma continuous_canonicalHomoclinic (K p₀ : ℝ) :
    Continuous (canonicalHomoclinic K p₀) := by
  rw [canonicalHomoclinic_def]
  have hne : ∀ t : ℝ, Real.cosh (2 * p₀ * t) ≠ 0 := fun t ↦ (Real.cosh_pos _).ne'
  refine Continuous.prodMk ?_ ?_ <;>
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).div (continuous_cosh_two p₀) hne

private lemma abs_canonicalHomoclinic_deriv_le {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (t : ℝ) :
    |deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t| ≤
        6 * p₀ * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) ∧
      |deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t| ≤
        6 * p₀ * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
  set u := canonicalHomoclinic K p₀ t
  have hu_norm := canonicalHomoclinic_exp_decay hK.le hp₀ t
  have hx : |u.1| ≤ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) :=
    (le_max_left _ _).trans hu_norm
  have hy : |u.2| ≤ 2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) :=
    (le_max_right _ _).trans hu_norm
  have hr2 := norm_sq_le_of_effectiveHamiltonian_eq_zero hK hp₀
    (effectiveHamiltonian_canonicalHomoclinic_eq_zero hK hp₀ t)
  have hr2_nn : 0 ≤ u.1 ^ 2 + u.2 ^ 2 := by positivity
  have hK_r2 : K * (u.1 ^ 2 + u.2 ^ 2) ≤ 2 * p₀ :=
    (mul_le_mul_of_nonneg_left hr2 hK.le).trans_eq (mul_div_cancel₀ _ hK.ne')
  constructor
  · rw [(hasDerivAt_canonicalHomoclinic_fst hK hp₀ t).deriv]
    calc |p₀ * u.1 + K * u.2 * (u.1 ^ 2 + u.2 ^ 2)|
        ≤ |p₀ * u.1| + |K * u.2 * (u.1 ^ 2 + u.2 ^ 2)| := abs_add_le _ _
      _ = p₀ * |u.1| + (K * (u.1 ^ 2 + u.2 ^ 2)) * |u.2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp₀, abs_of_pos hK,
            abs_of_nonneg hr2_nn]; ring
      _ ≤ p₀ * (2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) +
            (2 * p₀) * (2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) := by gcongr
      _ = 6 * p₀ * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by ring
  · rw [(hasDerivAt_canonicalHomoclinic_snd hK hp₀ t).deriv]
    calc |-p₀ * u.2 - K * u.1 * (u.1 ^ 2 + u.2 ^ 2)|
        ≤ |-p₀ * u.2| + |K * u.1 * (u.1 ^ 2 + u.2 ^ 2)| := abs_sub _ _
      _ = p₀ * |u.2| + (K * (u.1 ^ 2 + u.2 ^ 2)) * |u.1| := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hp₀, abs_of_pos hK,
            abs_of_nonneg hr2_nn]; ring
      _ ≤ p₀ * (2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) +
            (2 * p₀) * (2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) := by gcongr
      _ = 6 * p₀ * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by ring

private lemma integrable_canonicalHomoclinic_coord_deriv_mul {K p₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (a b : ℕ) :
    let comp : ℝ × ℝ → ℝ := fun u ↦ if a = 0 then u.1 else u.2
    let dcomp : ℝ → ℝ := fun t ↦
      if b = 0 then deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t
      else deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t
    Integrable (fun t : ℝ ↦ comp (canonicalHomoclinic K p₀ t) * dcomp t) volume := by
  intro comp dcomp
  have hc := continuous_canonicalHomoclinic K p₀
  have hc1 := continuous_fst.comp hc
  have hc2 := continuous_snd.comp hc
  have hd1 : Continuous (fun t ↦ deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) := by
    rw [show (fun t ↦ deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) = fun t ↦
        p₀ * (canonicalHomoclinic K p₀ t).1 + K * (canonicalHomoclinic K p₀ t).2 *
          ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2) from
      funext fun t ↦ (hasDerivAt_canonicalHomoclinic_fst hK hp₀.le t).deriv]
    exact (continuous_const.mul hc1).add
      ((continuous_const.mul hc2).mul ((hc1.pow 2).add (hc2.pow 2)))
  have hd2 : Continuous (fun t ↦ deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t) := by
    rw [show (fun t ↦ deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t) = fun t ↦
        -p₀ * (canonicalHomoclinic K p₀ t).2 - K * (canonicalHomoclinic K p₀ t).1 *
          ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2) from
      funext fun t ↦ (hasDerivAt_canonicalHomoclinic_snd hK hp₀.le t).deriv]
    exact (continuous_const.mul hc2).sub
      ((continuous_const.mul hc1).mul ((hc1.pow 2).add (hc2.pow 2)))
  have hcont : Continuous (fun t : ℝ ↦ comp (canonicalHomoclinic K p₀ t) * dcomp t) := by
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
      simp only [comp, dcomp, ha0, hb0, ↓reduceIte]
    · exact hc1.mul hd1
    · exact hc1.mul hd2
    · exact hc2.mul hd1
    · exact hc2.mul hd2
  let C : ℝ := 12 * p₀ * (p₀ / K)
  refine ((integrable_exp_neg_mul_abs (by positivity : 0 < 2 * p₀)).const_mul C).mono
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hcomp : |comp (canonicalHomoclinic K p₀ t)| ≤
      2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
    have hdec := canonicalHomoclinic_exp_decay hK.le hp₀.le t
    by_cases ha0 : a = 0 <;> simp only [comp, ha0, ↓reduceIte]
    · exact (le_max_left _ _).trans hdec
    · exact (le_max_right _ _).trans hdec
  have hdcomp : |dcomp t| ≤ 6 * p₀ * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|) := by
    have hdec := abs_canonicalHomoclinic_deriv_le hK hp₀.le t
    by_cases hb0 : b = 0 <;> simp only [dcomp, hb0, ↓reduceIte]
    · exact hdec.1
    · exact hdec.2
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
  calc |comp (canonicalHomoclinic K p₀ t)| * |dcomp t|
      ≤ (2 * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) *
          (6 * p₀ * Real.sqrt (p₀ / K) * Real.exp (-p₀ * |t|)) := by gcongr
    _ = 12 * p₀ * (Real.sqrt (p₀ / K) ^ 2) * (Real.exp (-p₀ * |t|) * Real.exp (-p₀ * |t|)) := by
        ring
    _ = C * Real.exp (-(2 * p₀) * |t|) := by
        rw [Real.sq_sqrt (div_pos hp₀ hK).le, ← Real.exp_add,
          show -p₀ * |t| + -p₀ * |t| = -(2 * p₀) * |t| by ring]

private lemma integrable_kpo_pulse_term (A σ t₀ : ℝ) {K p₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) :
    Integrable (fun t : ℝ ↦
      -gaussianPulse A σ (t + t₀) *
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t))
      volume := by
  have hint_sum := (integrable_canonicalHomoclinic_coord_deriv_mul hK hp₀ 0 1).add
    (integrable_canonicalHomoclinic_coord_deriv_mul hK hp₀ 1 0)
  have hbnd : AEStronglyMeasurable (fun t : ℝ ↦ -gaussianPulse A σ (t + t₀)) volume :=
    (((contDiff_gaussianPulse A σ).continuous.comp
      (continuous_id.add continuous_const)).neg).aestronglyMeasurable
  exact (hint_sum.norm.const_mul |A|).mono' (hbnd.mul hint_sum.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (abs_gaussianPulse_le A σ (t + t₀)) (by positivity))

private lemma integrable_kpo_detuning_term {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    Integrable (fun t : ℝ ↦
      (canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t +
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t)
      volume :=
  (integrable_canonicalHomoclinic_coord_deriv_mul hK hp₀ 0 0).add
    (integrable_canonicalHomoclinic_coord_deriv_mul hK hp₀ 1 1)

/-- Splitting of `Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation ...)`
into the pulse modulation, dissipation, and detuning integrals. -/
theorem aperiodicMelnikov_kpoGatePerturbation_split (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (_hσ : σ ≠ 0) (t₀ : ℝ) :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ =
      (∫ t : ℝ, -gaussianPulse A σ (t + t₀) *
          ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
            (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)) +
        (κ / 2) * (∫ t : ℝ,
          ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
            (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)) -
        Δ * (∫ t : ℝ,
          ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t +
            (canonicalHomoclinic K p₀ t).2 *
              deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t)) := by
  let f₁ : ℝ → ℝ := fun t ↦
    -gaussianPulse A σ (t + t₀) *
      ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)
  let f₂ : ℝ → ℝ := fun t ↦
    (κ / 2) * ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
      (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)
  let f₃ : ℝ → ℝ := fun t ↦
    Δ * ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t +
      (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t)
  have hf₁ := integrable_kpo_pulse_term A σ t₀ hK hp₀
  have hf₂ := (canonicalHomoclinic_signed_area_integrable hK hp₀).const_mul (κ / 2)
  have hf₃ := (integrable_kpo_detuning_term hK hp₀).const_mul Δ
  have hcongr :
      Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ =
        ∫ t : ℝ, (f₁ t + f₂ t) - f₃ t := by
    rw [Dynamics.aperiodicMelnikov_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [f₁, f₂, f₃]; rw [kpoGatePerturbation_apply]; ring
  rw [hcongr, integral_sub (f := fun t ↦ f₁ t + f₂ t) (g := f₃) (hf₁.add hf₂) hf₃,
    integral_add hf₁ hf₂, integral_const_mul, integral_const_mul]

/-- Exact vanishing of the first-order detuning contribution along the resonant homoclinic
separatrix: `-Δ * ∫ t, (x_h t * deriv x_h t + y_h t * deriv y_h t) = 0`. -/
theorem kpo_melnikov_detuning_zero (Δ : ℝ) {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    -Δ * (∫ t : ℝ,
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t +
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t)) =
      0 := by
  let F : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * ((canonicalHomoclinic K p₀ t).1 ^ 2 + (canonicalHomoclinic K p₀ t).2 ^ 2)
  have hder : ∀ t : ℝ, HasDerivAt F
      ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t +
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t) t := by
    intro t
    have h1 := (hasDerivAt_canonicalHomoclinic_fst hK hp₀.le t).differentiableAt.hasDerivAt
    have h2 := (hasDerivAt_canonicalHomoclinic_snd hK hp₀.le t).differentiableAt.hasDerivAt
    convert ((h1.pow 2).add (h2.pow 2)).const_mul (1 / 2 : ℝ) using 1; ring
  have hlim := canonicalHomoclinic_tendsto_atTop_atBot K hp₀
  have hF_lim : Tendsto (fun u : ℝ × ℝ ↦ (1 / 2 : ℝ) * (u.1 ^ 2 + u.2 ^ 2)) (𝓝 (0, 0))
      (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ × ℝ ↦ (1 / 2 : ℝ) * (u.1 ^ 2 + u.2 ^ 2)) :=
      continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    simpa using hcont.tendsto (0, 0)
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hder (integrable_kpo_detuning_term hK hp₀)
    (hF_lim.comp hlim.2) (hF_lim.comp hlim.1), sub_self, mul_zero]

/-- Dissipative Melnikov offset `(κ / 2) * ∫ (x_h y_h' - y_h x_h') = -κ * canonicalLobeArea K p₀`.
-/
theorem kpo_melnikov_dissipation (κ : ℝ) {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    (κ / 2) * (∫ t : ℝ,
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)) =
      -κ * canonicalLobeArea K p₀ := by
  have harea := canonicalHomoclinic_signed_area hK hp₀
  rw [show (κ / 2) * ∫ t : ℝ,
      ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) =
    κ * ((1 / 2 : ℝ) * ∫ t : ℝ,
      ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)) by
    ring, harea]
  ring

private lemma integrable_sech_sq_local {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * a * t) ^ 2) volume := by
  have hbd : Integrable (fun t : ℝ ↦ 4 * Real.exp (-(4 * a) * |t|)) volume :=
    (integrable_exp_neg_mul_abs (by positivity : 0 < 4 * a)).const_mul 4
  refine hbd.mono ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (continuous_const.div ((continuous_cosh_two a).pow 2)
      fun t ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hcosh_lb : Real.exp (2 * a * |t|) ≤ 2 * Real.cosh (2 * a * t) := by
      rw [Real.cosh_eq]
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * a * t))]
      · rw [abs_of_neg ht, show 2 * a * -t = -(2 * a * t) by ring]
        linarith [Real.exp_pos (2 * a * t)]
    have hsq : Real.exp (4 * a * |t|) ≤ 4 * Real.cosh (2 * a * t) ^ 2 := by
      calc Real.exp (4 * a * |t|) = Real.exp (2 * a * |t|) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (2 * Real.cosh (2 * a * t)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hcosh_lb 2
        _ = 4 * Real.cosh (2 * a * t) ^ 2 := by ring
    rw [div_le_iff₀ (pow_pos (Real.cosh_pos _) 2)]
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(4 * a) * |t|)).le
    have hexp_prod : Real.exp (-(4 * a) * |t|) * Real.exp (4 * a * |t|) = 1 := by
      rw [← Real.exp_add, show -(4 * a) * |t| + 4 * a * |t| = 0 by ring, Real.exp_zero]
    linarith

private lemma integrable_melnikovKernelG_integrand {K p₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (σ t₀ : ℝ) :
    Integrable (fun t : ℝ ↦
      (-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) *
        ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)) volume := by
  have hcont : Continuous (fun t : ℝ ↦
      -(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) :=
    (((continuous_id.add continuous_const).neg).div_const _).mul
      (Real.continuous_exp.comp ((((continuous_id.add continuous_const).pow 2).neg).div_const _))
  by_cases hσ : σ = 0
  · subst hσ; simp
  · refine ((integrable_sech_sq_local hp₀).const_mul ((p₀ / K) / |σ|)).mono
      (hcont.aestronglyMeasurable.mul
        (((continuous_fst.comp (continuous_canonicalHomoclinic K p₀)).mul
          (continuous_snd.comp (continuous_canonicalHomoclinic K p₀))).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, canonicalHomoclinic_prod hK hp₀.le t,
      Real.norm_of_nonneg (by positivity)]
    have h2 : |-(p₀ / K) / Real.cosh (2 * p₀ * t) ^ 2| =
        (p₀ / K) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) := by
      rw [abs_div, abs_neg, abs_of_nonneg (div_nonneg hp₀.le hK.le),
        abs_of_pos (pow_pos (Real.cosh_pos _) 2)]
      ring
    rw [h2]
    calc |-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))| *
          ((p₀ / K) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2))
        ≤ (1 / |σ|) * ((p₀ / K) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2)) :=
          mul_le_mul_of_nonneg_right (abs_neg_gauss_deriv_le hσ (t + t₀)) (by positivity)
      _ = (p₀ / K) / |σ| * (1 / Real.cosh (2 * p₀ * t) ^ 2) := by ring

/-- Integration by parts of the pulse-modulation Melnikov term:
`-∫ t, gaussianPulse A σ (t + t₀) * (x_h t * deriv y_h t + y_h t * deriv x_h t) =
A * melnikovKernelG K p₀ σ t₀`. -/
theorem kpo_melnikov_pulse_ibp (A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (_hσ : σ ≠ 0) (t₀ : ℝ) :
    -∫ t : ℝ, gaussianPulse A σ (t + t₀) *
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) =
      A * melnikovKernelG K p₀ σ t₀ := by
  let F : ℝ → ℝ := fun t ↦
    gaussianPulse A σ (t + t₀) * ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)
  let T₁ : ℝ → ℝ := fun t ↦
    (A * (-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2)))) *
      ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)
  let T₂ : ℝ → ℝ := fun t ↦
    gaussianPulse A σ (t + t₀) *
      ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
        (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)
  have hder : ∀ t : ℝ, HasDerivAt F (T₁ t + T₂ t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ gaussianPulse A σ (s + t₀))
        (A * (-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2)))) t := by
      have hc := (hasDerivAt_gaussianPulse A σ (t + t₀)).comp t ((hasDerivAt_id' t).add_const t₀)
      change HasDerivAt (fun s : ℝ ↦ gaussianPulse A σ (s + t₀)) _ t at hc
      rwa [mul_one] at hc
    have hx := (hasDerivAt_canonicalHomoclinic_fst hK hp₀.le t).differentiableAt.hasDerivAt
    have hy := (hasDerivAt_canonicalHomoclinic_snd hK hp₀.le t).differentiableAt.hasDerivAt
    convert hp.mul (hx.mul hy) using 1
    dsimp [T₁, T₂]; ring
  have hint₁ : Integrable T₁ volume := by
    rw [show T₁ = fun t ↦ A * ((-(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) *
        ((canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)) from
      funext fun t ↦ by dsimp [T₁]; ring]
    exact (integrable_melnikovKernelG_integrand hK hp₀ σ t₀).const_mul A
  have hint₂ : Integrable T₂ volume := by
    rw [show T₂ = fun t ↦ -(-gaussianPulse A σ (t + t₀) *
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t)) from
      funext fun t ↦ by dsimp [T₂]; ring]
    exact (integrable_kpo_pulse_term A σ t₀ hK hp₀).neg
  have hlim_hom := canonicalHomoclinic_tendsto_atTop_atBot K hp₀
  have hcont_prod : Continuous (fun u : ℝ × ℝ ↦ u.1 * u.2) := continuous_fst.mul continuous_snd
  have hprod_top : Tendsto (fun t ↦
      (canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2) atTop (𝓝 0) := by
    have hc := (hcont_prod.tendsto (0, 0)).comp hlim_hom.1
    change Tendsto (fun t ↦ (canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)
      atTop (𝓝 ((0 : ℝ) * 0)) at hc
    rwa [mul_zero] at hc
  have hprod_bot : Tendsto (fun t ↦
      (canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2) atBot (𝓝 0) := by
    have hc := (hcont_prod.tendsto (0, 0)).comp hlim_hom.2
    change Tendsto (fun t ↦ (canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2)
      atBot (𝓝 ((0 : ℝ) * 0)) at hc
    rwa [mul_zero] at hc
  have hF_bd : ∀ t,
      |F t| ≤ |A| * |(canonicalHomoclinic K p₀ t).1 * (canonicalHomoclinic K p₀ t).2| :=
    fun t ↦ by
      dsimp [F]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_gaussianPulse_le A σ (t + t₀)) (by positivity)
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hder (hint₁.add hint₂)
    (tendsto_zero_of_abs_le_const_mul hprod_bot hF_bd)
    (tendsto_zero_of_abs_le_const_mul hprod_top hF_bd)
  rw [integral_add hint₁ hint₂, sub_self] at hzero
  have hT₁_eq : ∫ t : ℝ, T₁ t = A * melnikovKernelG K p₀ σ t₀ := by
    rw [melnikovKernelG_apply, ← integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp [T₁]; ring)
  linarith

/-- Final simplified Melnikov function for the gate-stage KPO perturbation:
`Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ =
A * melnikovKernelG K p₀ σ t₀ - κ * canonicalLobeArea K p₀`. -/
theorem aperiodicMelnikov_kpoGatePerturbation (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : σ ≠ 0) (t₀ : ℝ) :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ =
      A * melnikovKernelG K p₀ σ t₀ - κ * canonicalLobeArea K p₀ := by
  rw [aperiodicMelnikov_kpoGatePerturbation_split κ Δ A hK hp₀ hσ t₀]
  have hpulse :
      ∫ t : ℝ, -gaussianPulse A σ (t + t₀) *
          ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t +
            (canonicalHomoclinic K p₀ t).2 *
              deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) =
        A * melnikovKernelG K p₀ σ t₀ := by
    rw [← kpo_melnikov_pulse_ibp A hK hp₀ hσ t₀, ← integral_neg]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
  have hdiss := kpo_melnikov_dissipation κ hK hp₀
  have hdet := kpo_melnikov_detuning_zero Δ hK hp₀
  rw [hpulse, hdiss]; linarith

end MelnikovEvaluation

/-! ### 3. Properties and Derivative Representation of `melnikovKernelG` -/

section MelnikovKernelProperties

/-- Explicit `sech²` representation of `melnikovKernelG`:
`melnikovKernelG K p₀ σ t₀ = (p₀ / K) * ∫ t, ((t + t₀) / σ² * exp (-(t + t₀)² / (2 σ²))) /
cosh(2 p₀ t)²`. -/
theorem melnikovKernelG_eq_sech_sq {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 ≤ p₀) (σ t₀ : ℝ) :
    melnikovKernelG K p₀ σ t₀ =
      (p₀ / K) * ∫ t : ℝ, ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
        Real.cosh (2 * p₀ * t) ^ 2 := by
  rw [melnikovKernelG_apply, ← integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [canonicalHomoclinic_prod hK hp₀ t]; ring

/-- Odd symmetry `melnikovKernelG K p₀ σ (-t₀) = -melnikovKernelG K p₀ σ t₀`. -/
theorem melnikovKernelG_neg (K p₀ σ t₀ : ℝ) :
    melnikovKernelG K p₀ σ (-t₀) = -melnikovKernelG K p₀ σ t₀ := by
  rw [melnikovKernelG_apply, melnikovKernelG_apply, ← integral_neg,
    ← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [canonicalHomoclinic_prod_even K p₀ t, show -((-t) + -t₀) ^ 2 = -(t + t₀) ^ 2 by ring,
    show (-t + -t₀) = -(t + t₀) by ring, neg_neg]
  ring

/-- Vanishing at the origin: `melnikovKernelG K p₀ σ 0 = 0`. -/
theorem melnikovKernelG_zero (K p₀ σ : ℝ) :
    melnikovKernelG K p₀ σ 0 = 0 := by
  have h := melnikovKernelG_neg K p₀ σ 0; rw [neg_zero] at h; linarith

/-- At cross-section time `t₀ = 0`, the Melnikov function reduces to
`-κ * canonicalLobeArea K p₀`, independent of `A`, `σ`, and `Δ`. -/
theorem aperiodicMelnikov_canonical_eval_zero (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : σ ≠ 0) :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) 0 =
      -κ * canonicalLobeArea K p₀ := by
  rw [aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ 0, melnikovKernelG_zero]; ring

private lemma integral_eq_setIntegral_Ioi_add_neg {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = ∫ x in Set.Ioi (0 : ℝ), (f x + f (-x)) := by
  have hadd := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf
  rw [compl_Iic, MeasureTheory.integral_Iic_eq_integral_Iio] at hadd
  have hfold : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x <;> simp [hx]
  rw [← hadd, hfold, add_comm, ← integral_add hf.integrableOn hf.comp_neg.integrableOn]

private lemma integrable_shifted_gaussian_sech_sq {p₀ : ℝ} (hp₀ : 0 < p₀) (σ t₀ : ℝ) :
    Integrable (fun u : ℝ ↦
      (u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))) /
        Real.cosh (2 * p₀ * (u - t₀)) ^ 2) volume := by
  let f : ℝ → ℝ := fun t ↦
    ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
      Real.cosh (2 * p₀ * t) ^ 2
  have hf_int : Integrable f volume := by
    by_cases hσ : σ = 0
    · subst hσ; simp [f]
    · have hcont : Continuous f :=
        (((continuous_id.add continuous_const).div_const _).mul
          (Real.continuous_exp.comp
            ((((continuous_id.add continuous_const).pow 2).neg).div_const _))).div
          ((continuous_cosh_two p₀).pow 2) fun t ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
      refine ((integrable_sech_sq_local hp₀).const_mul (1 / |σ|)).mono
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Real.cosh_pos _) 2),
        Real.norm_of_nonneg (by positivity)]
      calc |(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))| /
            Real.cosh (2 * p₀ * t) ^ 2
          ≤ (1 / |σ|) / Real.cosh (2 * p₀ * t) ^ 2 :=
            div_le_div_of_nonneg_right (abs_gauss_deriv_le hσ (t + t₀))
              (pow_pos (Real.cosh_pos _) 2).le
        _ = (1 / |σ|) * (1 / Real.cosh (2 * p₀ * t) ^ 2) := by ring
  exact (hf_int.comp_sub_right t₀).congr (Filter.Eventually.of_forall fun u ↦ by simp [f])

/-- Strict positivity `melnikovKernelG K p₀ σ t₀ > 0` for `0 < K`, `0 < p₀`, `0 < σ`, and
`0 < t₀`. -/
theorem melnikovKernelG_pos_of_pos {K p₀ σ t₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (ht₀ : 0 < t₀) :
    0 < melnikovKernelG K p₀ σ t₀ := by
  rw [melnikovKernelG_eq_sech_sq hK hp₀.le σ t₀]
  let f : ℝ → ℝ := fun u ↦
    (u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))) / Real.cosh (2 * p₀ * (u - t₀)) ^ 2
  have hint_f := integrable_shifted_gaussian_sech_sq hp₀ σ t₀
  have htrans : ∫ t : ℝ, ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
      Real.cosh (2 * p₀ * t) ^ 2 = ∫ u : ℝ, f u := by
    rw [show (fun t : ℝ ↦ ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
        Real.cosh (2 * p₀ * t) ^ 2) = fun t : ℝ ↦ f (t + t₀) from funext fun t ↦ by simp [f],
      MeasureTheory.integral_add_right_eq_self]
  have hpos_on : ∀ u ∈ Ioi (0 : ℝ), 0 < f u + f (-u) := fun u hu ↦ by
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have heq : f u + f (-u) =
        (u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))) *
          (1 / Real.cosh (2 * p₀ * (u - t₀)) ^ 2 - 1 / Real.cosh (2 * p₀ * (u + t₀)) ^ 2) := by
      dsimp [f]
      rw [show -(-u) ^ 2 = -u ^ 2 by ring,
        show 2 * p₀ * (-u - t₀) = -(2 * p₀ * (u + t₀)) by ring, Real.cosh_neg]
      ring
    rw [heq]
    have hcosh_lt : Real.cosh (2 * p₀ * (u - t₀)) < Real.cosh (2 * p₀ * (u + t₀)) := by
      rw [Real.cosh_lt_cosh, abs_of_pos (by positivity : 0 < 2 * p₀ * (u + t₀)), abs_lt]
      constructor <;> nlinarith
    have hsq_lt := pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos _).le two_ne_zero
    exact mul_pos (mul_pos (div_pos hu_pos (sq_pos_of_pos hσ)) (Real.exp_pos _))
      (sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos (Real.cosh_pos _) 2) hsq_lt))
  have hpos_int : 0 < ∫ u in Ioi (0 : ℝ), (f u + f (-u)) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ (hpos_on u hu).le)
      (hint_f.add hint_f.comp_neg).integrableOn]
    exact lt_of_lt_of_le (by simp [Real.volume_Ioi] : 0 < volume (Ioi (0 : ℝ)))
      (measure_mono (Set.subset_inter (fun u hu ↦ (hpos_on u hu).ne') Subset.rfl))
  rw [htrans, integral_eq_setIntegral_Ioi_add_neg hint_f]
  exact mul_pos (div_pos hp₀ hK) hpos_int

/-- Strict negativity `melnikovKernelG K p₀ σ t₀ < 0` for `0 < K`, `0 < p₀`, `0 < σ`, and
`t₀ < 0`. -/
theorem melnikovKernelG_neg_of_neg {K p₀ σ t₀ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (ht₀ : t₀ < 0) :
    melnikovKernelG K p₀ σ t₀ < 0 := by
  have hpos := melnikovKernelG_pos_of_pos hK hp₀ hσ (neg_pos.mpr ht₀)
  rw [melnikovKernelG_neg] at hpos; linarith

private lemma tendsto_gauss_deriv_atTop {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun t₀ : ℝ ↦ (t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2)))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun t₀ : ℝ ↦ t + t₀) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have hdom : Tendsto (fun t₀ : ℝ ↦ 2 / (t + t₀)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).comp hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hu (eventually_gt_atTop (0 : ℝ))] with t₀ ht₀
  set u := t + t₀
  have hu_pos : 0 < u := ht₀
  have hle : u ^ 2 ≤ (2 * σ ^ 2) * Real.exp (u ^ 2 / (2 * σ ^ 2)) := by
    have h1 : u ^ 2 / (2 * σ ^ 2) ≤ Real.exp (u ^ 2 / (2 * σ ^ 2)) := by
      linarith [Real.add_one_le_exp (u ^ 2 / (2 * σ ^ 2))]
    calc u ^ 2 = (2 * σ ^ 2) * (u ^ 2 / (2 * σ ^ 2)) := by field_simp [hσ.ne']
      _ ≤ (2 * σ ^ 2) * Real.exp (u ^ 2 / (2 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hexp : Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 2 * σ ^ 2 / u ^ 2 := by
    rw [show -u ^ 2 / (2 * σ ^ 2) = -(u ^ 2 / (2 * σ ^ 2)) by ring, Real.exp_neg,
      ← one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hu_pos)]
    simpa [mul_comm] using hle
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc u / σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))
      ≤ u / σ ^ 2 * (2 * σ ^ 2 / u ^ 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 / u := by field_simp [hσ.ne', hu_pos.ne']

/-- Asymptotic decay `melnikovKernelG K p₀ σ t₀ → 0` as `t₀ → +∞`. -/
theorem tendsto_melnikovKernelG_atTop {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    Tendsto (melnikovKernelG K p₀ σ) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun t₀ t ↦
    ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) / Real.cosh (2 * p₀ * t) ^ 2
  have hF_meas : ∀ t₀ : ℝ, AEStronglyMeasurable (F t₀) volume := fun t₀ ↦
    ((((continuous_id.add continuous_const).div_const _).mul
      (Real.continuous_exp.comp
        ((((continuous_id.add continuous_const).pow 2).neg).div_const _))).div
      ((continuous_cosh_two p₀).pow 2)
      fun t ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').aestronglyMeasurable
  let bound : ℝ → ℝ := fun t ↦ (1 / σ) / Real.cosh (2 * p₀ * t) ^ 2
  have hbound_int : Integrable bound volume := by
    rw [show bound = fun t ↦ (1 / σ) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) from
      funext fun t ↦ by dsimp [bound]; ring]
    exact (integrable_sech_sq_local hp₀).const_mul (1 / σ)
  have hbound_le : ∀ t₀ : ℝ, ∀ᵐ t ∂volume, ‖F t₀ t‖ ≤ bound t := fun t₀ ↦
    Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Real.cosh_pos _) 2)]
      have h1 : |(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))| ≤ 1 / σ := by
        simpa [abs_of_pos hσ] using abs_gauss_deriv_le hσ.ne' (t + t₀)
      exact div_le_div_of_nonneg_right h1 (pow_pos (Real.cosh_pos _) 2).le
  have hlim_pt : ∀ᵐ t ∂volume, Tendsto (fun t₀ ↦ F t₀ t) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa [F, zero_div] using (tendsto_gauss_deriv_atTop hσ t).div_const
        (Real.cosh (2 * p₀ * t) ^ 2)
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hbound_le)
    hbound_int hlim_pt
  rw [integral_zero] at hint_lim
  rw [show melnikovKernelG K p₀ σ = fun t₀ ↦ (p₀ / K) * ∫ t : ℝ, F t₀ t from
    funext fun t₀ ↦ melnikovKernelG_eq_sech_sq hK hp₀.le σ t₀]
  simpa [mul_zero] using hint_lim.const_mul (p₀ / K)

/-- Asymptotic decay `melnikovKernelG K p₀ σ t₀ → 0` as `t₀ → -∞`. -/
theorem tendsto_melnikovKernelG_atBot {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    Tendsto (melnikovKernelG K p₀ σ) atBot (𝓝 0) := by
  rw [show melnikovKernelG K p₀ σ = fun t₀ ↦ -melnikovKernelG K p₀ σ (-t₀) from
    funext fun t₀ ↦ by rw [melnikovKernelG_neg, neg_neg]]
  simpa using ((tendsto_melnikovKernelG_atTop hK hp₀ hσ).comp tendsto_neg_atBot_atTop).neg

/-- Folded half-line integral representation of `G_σ'(t₀)`:
`2 * exp (-t₀² / (2 σ²)) * ∫ s in Ioi 0, cosh(t₀ s / σ²) * exp(-s² / (2 σ²)) *
((8 p₀³ / K) * (3 / cosh(2 p₀ s)⁴ - 2 / cosh(2 p₀ s)²))`. -/
noncomputable def melnikovKernelGDeriv (K p₀ σ t₀ : ℝ) : ℝ :=
  2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
    ∫ s in Set.Ioi (0 : ℝ),
      Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
        ((8 * p₀ ^ 3 / K) *
          (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2))

/-- Defining function equation for `melnikovKernelGDeriv`. -/
theorem melnikovKernelGDeriv_def (K p₀ σ : ℝ) :
    melnikovKernelGDeriv K p₀ σ = fun t₀ ↦
      2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
        ∫ s in Set.Ioi (0 : ℝ),
          Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
            ((8 * p₀ ^ 3 / K) *
              (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2)) := by
  unfold melnikovKernelGDeriv; rfl

/-- Applied evaluation formula for `melnikovKernelGDeriv`. -/
theorem melnikovKernelGDeriv_apply (K p₀ σ t₀ : ℝ) :
    melnikovKernelGDeriv K p₀ σ t₀ =
      2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
        ∫ s in Set.Ioi (0 : ℝ),
          Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
            ((8 * p₀ ^ 3 / K) *
              (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2)) := by
  unfold melnikovKernelGDeriv; rfl

private lemma exp_neg_sub_sq_add_exp_neg_add_sq (σ t₀ s : ℝ) :
    Real.exp (-(t₀ - s) ^ 2 / (2 * σ ^ 2)) + Real.exp (-(t₀ + s) ^ 2 / (2 * σ ^ 2)) =
      2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
        (Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
  rw [Real.cosh_eq]
  have ha : Real.exp (-(t₀ - s) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
        Real.exp (t₀ * s / σ ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hb : Real.exp (-(t₀ + s) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-(t₀ * s / σ ^ 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [ha, hb]; ring

private lemma cosh_mul_exp_neg_sq_le (σ t₀ s : ℝ) :
    Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (t₀ ^ 2 / (2 * σ ^ 2)) := by
  have h1 : 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
      (Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) ≤ 2 := by
    rw [← exp_neg_sub_sq_add_exp_neg_add_sq]
    linarith [exp_neg_sq_div_le_one σ (t₀ - s), exp_neg_sq_div_le_one σ (t₀ + s)]
  have hmul : Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
      (Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) ≤
      Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) * Real.exp (t₀ ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, show -t₀ ^ 2 / (2 * σ ^ 2) + t₀ ^ 2 / (2 * σ ^ 2) = 0 by ring,
      Real.exp_zero]
    linarith
  exact le_of_mul_le_mul_left hmul (Real.exp_pos _)

private lemma abs_sech_quartic_sub_sq_le (x : ℝ) :
    |3 / Real.cosh x ^ 4 - 2 / Real.cosh x ^ 2| ≤ 5 / Real.cosh x ^ 2 := by
  have hsq_ge : 1 ≤ Real.cosh x ^ 2 := one_le_pow₀ (Real.one_le_cosh x)
  have hinv_le : 1 / Real.cosh x ^ 4 ≤ 1 / Real.cosh x ^ 2 := by
    rw [show Real.cosh x ^ 4 = Real.cosh x ^ 2 * Real.cosh x ^ 2 by ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc |3 / Real.cosh x ^ 4 - 2 / Real.cosh x ^ 2|
      ≤ |3 / Real.cosh x ^ 4| + |2 / Real.cosh x ^ 2| := abs_sub _ _
    _ = 3 * (1 / Real.cosh x ^ 4) + 2 * (1 / Real.cosh x ^ 2) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
    _ ≤ 3 * (1 / Real.cosh x ^ 2) + 2 * (1 / Real.cosh x ^ 2) := by gcongr
    _ = 5 / Real.cosh x ^ 2 := by ring

private lemma continuous_melnikovKernelGDeriv_integrand (K p₀ σ τ : ℝ) :
    Continuous (fun s : ℝ ↦
      Real.cosh (τ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
        ((8 * p₀ ^ 3 / K) *
          (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2))) := by
  refine ((Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const _)).mul
    (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))).mul
    (continuous_const.mul ?_)
  exact (continuous_const.div ((continuous_cosh_two p₀).pow 4)
      fun s ↦ pow_ne_zero 4 (Real.cosh_pos _).ne').sub
    (continuous_const.div ((continuous_cosh_two p₀).pow 2)
      fun s ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')

/-- Half-line integrability of the integrand of `melnikovKernelGDeriv` for `0 < K`, `0 < p₀`,
and `0 < σ`. -/
theorem integrableOn_melnikovKernelGDeriv {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (_hσ : 0 < σ) (t₀ : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
        ((8 * p₀ ^ 3 / K) *
          (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2)))
      (Set.Ioi 0) volume := by
  let C : ℝ := Real.exp (t₀ ^ 2 / (2 * σ ^ 2)) * ((40 * p₀ ^ 3) / K)
  have hbd : IntegrableOn (fun s : ℝ ↦ C * (1 / Real.cosh (2 * p₀ * s) ^ 2))
      (Set.Ioi 0) volume := ((integrable_sech_sq_local hp₀).const_mul C).integrableOn
  refine Integrable.mono hbd
    (continuous_melnikovKernelGDeriv_integrand K p₀ σ t₀).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < 8 * p₀ ^ 3 / K), abs_of_nonneg (by positivity : 0 ≤ C),
    abs_of_pos (one_div_pos.mpr (pow_pos (Real.cosh_pos _) 2))]
  calc Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
        ((8 * p₀ ^ 3 / K) * |3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2|)
      ≤ Real.exp (t₀ ^ 2 / (2 * σ ^ 2)) *
          ((8 * p₀ ^ 3 / K) * (5 / Real.cosh (2 * p₀ * s) ^ 2)) := by
        gcongr
        · exact cosh_mul_exp_neg_sq_le σ t₀ s
        · exact abs_sech_quartic_sub_sq_le (2 * p₀ * s)
    _ = C * (1 / Real.cosh (2 * p₀ * s) ^ 2) := by dsimp [C]; ring

private lemma hasDerivAt_sech_sq (p₀ s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ 1 / Real.cosh (2 * p₀ * τ) ^ 2)
      (-4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3) s := by
  have hch : HasDerivAt (fun τ : ℝ ↦ Real.cosh (2 * p₀ * τ))
      (Real.sinh (2 * p₀ * s) * (2 * p₀)) s :=
    (hasDerivAt_const_mul (2 * p₀)).cosh
  have hne : Real.cosh (2 * p₀ * s) ≠ 0 := (Real.cosh_pos _).ne'
  rw [show (fun τ : ℝ ↦ 1 / Real.cosh (2 * p₀ * τ) ^ 2) = fun τ ↦ (Real.cosh (2 * p₀ * τ) ^ 2)⁻¹
    from funext fun τ ↦ one_div _]
  convert (hch.pow 2).inv (pow_ne_zero 2 hne) using 1
  simp only [Pi.pow_apply]; field_simp [hne]; ring

private lemma hasDerivAt_sech_sq_deriv (p₀ s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ -4 * p₀ * Real.sinh (2 * p₀ * τ) / Real.cosh (2 * p₀ * τ) ^ 3)
      (8 * p₀ ^ 2 * (2 / Real.cosh (2 * p₀ * s) ^ 2 - 3 / Real.cosh (2 * p₀ * s) ^ 4)) s := by
  have hsh : HasDerivAt (fun τ : ℝ ↦ -4 * p₀ * Real.sinh (2 * p₀ * τ))
      (-4 * p₀ * (Real.cosh (2 * p₀ * s) * (2 * p₀))) s :=
    ((hasDerivAt_const_mul (2 * p₀)).sinh).const_mul (-4 * p₀)
  have hch : HasDerivAt (fun τ : ℝ ↦ Real.cosh (2 * p₀ * τ))
      (Real.sinh (2 * p₀ * s) * (2 * p₀)) s :=
    (hasDerivAt_const_mul (2 * p₀)).cosh
  have hne : Real.cosh (2 * p₀ * s) ≠ 0 := (Real.cosh_pos _).ne'
  convert hsh.div (hch.pow 3) (pow_ne_zero 3 hne) using 1
  simp only [Pi.pow_apply]
  field_simp [hne]
  rw [show Real.sinh (p₀ * 2 * s) ^ 2 = Real.cosh (p₀ * 2 * s) ^ 2 - 1 by
    linarith [Real.cosh_sq_sub_sinh_sq (p₀ * 2 * s)]]
  ring

private lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [abs_le, Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

private lemma abs_sech_sq_deriv_le (p₀ : ℝ) (hp₀ : 0 < p₀) (s : ℝ) :
    |-4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3| ≤
      4 * p₀ * (1 / Real.cosh (2 * p₀ * s) ^ 2) := by
  rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos hp₀, abs_of_pos (pow_pos (Real.cosh_pos _) 3)]
  have hsh := abs_sinh_le_cosh (2 * p₀ * s)
  have hne := (Real.cosh_pos (2 * p₀ * s)).ne'
  calc 4 * p₀ * |Real.sinh (2 * p₀ * s)| / Real.cosh (2 * p₀ * s) ^ 3
      ≤ 4 * p₀ * Real.cosh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3 := by gcongr
    _ = 4 * p₀ * (1 / Real.cosh (2 * p₀ * s) ^ 2) := by field_simp [hne]

private lemma continuous_gauss_shift (σ τ : ℝ) :
    Continuous (fun s : ℝ ↦ Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2))) :=
  Real.continuous_exp.comp ((((continuous_const.sub continuous_id).pow 2).neg).div_const _)

private lemma hasDerivAt_gauss_arg_const_sub (σ τ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(τ - x) ^ 2 / (2 * σ ^ 2)) ((τ - s) / σ ^ 2) s := by
  convert ((((hasDerivAt_id' s).const_sub τ).pow 2).neg).div_const (2 * σ ^ 2) using 1; ring

private lemma continuous_sech_sq_deriv (p₀ : ℝ) :
    Continuous (fun s : ℝ ↦ -4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3) :=
  (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div
    ((continuous_cosh_two p₀).pow 3) fun _ ↦ pow_ne_zero 3 (Real.cosh_pos _).ne'

private lemma continuous_sech_sq_second_deriv (p₀ : ℝ) :
    Continuous (fun s : ℝ ↦
      8 * p₀ ^ 2 * (2 / Real.cosh (2 * p₀ * s) ^ 2 - 3 / Real.cosh (2 * p₀ * s) ^ 4)) :=
  continuous_const.mul
    ((continuous_const.div ((continuous_cosh_two p₀).pow 2)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').sub
      (continuous_const.div ((continuous_cosh_two p₀).pow 4)
        fun _ ↦ pow_ne_zero 4 (Real.cosh_pos _).ne'))

private lemma integrable_sech_sq_deriv {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Integrable (fun s : ℝ ↦ -4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3)
      volume := by
  refine ((integrable_sech_sq_local hp₀).const_mul (4 * p₀)).mono
    (continuous_sech_sq_deriv p₀).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_sech_sq_deriv_le p₀ hp₀ s

private lemma integrable_sech_sq_second_deriv {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Integrable (fun s : ℝ ↦
      8 * p₀ ^ 2 * (2 / Real.cosh (2 * p₀ * s) ^ 2 - 3 / Real.cosh (2 * p₀ * s) ^ 4))
      volume := by
  refine ((integrable_sech_sq_local hp₀).const_mul (40 * p₀ ^ 2)).mono
    (continuous_sech_sq_second_deriv p₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 8 * p₀ ^ 2),
    Real.norm_of_nonneg (by positivity), abs_sub_comm]
  calc 8 * p₀ ^ 2 * |3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2|
      ≤ 8 * p₀ ^ 2 * (5 / Real.cosh (2 * p₀ * s) ^ 2) := by
        gcongr; exact abs_sech_quartic_sub_sq_le (2 * p₀ * s)
    _ = 40 * p₀ ^ 2 * (1 / Real.cosh (2 * p₀ * s) ^ 2) := by ring

private lemma tendsto_inv_cosh_atTop_atBot {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Tendsto (fun s : ℝ ↦ 1 / Real.cosh (2 * p₀ * s) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ 1 / Real.cosh (2 * p₀ * s) ^ 2) atBot (𝓝 0) :=
  ⟨tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop two_ne_zero).comp
        (Real.tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * p₀)))),
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop two_ne_zero).comp
        (Real.tendsto_cosh_atBot.comp (tendsto_id.const_mul_atBot (by positivity : 0 < 2 * p₀))))⟩

private lemma melnikovKernelG_eq_ibp {K p₀ σ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ)
    (τ : ℝ) :
    melnikovKernelG K p₀ σ τ =
      ∫ s : ℝ, Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2)) *
        (-(p₀ / K) * (-4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3)) := by
  let S : ℝ → ℝ := fun s ↦ 1 / Real.cosh (2 * p₀ * s) ^ 2
  let S' : ℝ → ℝ := fun s ↦ -4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3
  let F : ℝ → ℝ := fun s ↦ Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2)) * S s
  let T₁ : ℝ → ℝ := fun s ↦
    ((τ - s) / σ ^ 2 * Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2))) * S s
  let T₂ : ℝ → ℝ := fun s ↦ Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2)) * S' s
  have hder : ∀ s : ℝ, HasDerivAt F (T₁ s + T₂ s) s := fun s ↦ by
    convert (hasDerivAt_gauss_arg_const_sub σ τ s).exp.mul (hasDerivAt_sech_sq p₀ s) using 1
    dsimp [T₁, T₂]; ring
  have hint₁ : Integrable T₁ volume := by
    have hcont : Continuous T₁ :=
      (((continuous_const.sub continuous_id).div_const _).mul (continuous_gauss_shift σ τ)).mul
        (continuous_const.div ((continuous_cosh_two p₀).pow 2)
          fun s ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
    refine ((integrable_sech_sq_local hp₀).const_mul (1 / σ)).mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity),
      abs_of_pos (by positivity : 0 < S s)]
    have h1 : |(τ - s) / σ ^ 2 * Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2))| ≤ 1 / σ := by
      simpa [abs_of_pos hσ] using abs_gauss_deriv_le hσ.ne' (τ - s)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hint₂ : Integrable T₂ volume := by
    have hcont : Continuous T₂ := (continuous_gauss_shift σ τ).mul (continuous_sech_sq_deriv p₀)
    refine (integrable_sech_sq_deriv hp₀).mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_neg_sq_div_le_one σ (τ - s))
  have hS_lim := tendsto_inv_cosh_atTop_atBot hp₀
  have hF_bd : ∀ s, |F s| ≤ 1 * |S s| := fun s ↦ by
    dsimp [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_neg_sq_div_le_one σ (τ - s))
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hder (hint₁.add hint₂)
    (tendsto_zero_of_abs_le_const_mul hS_lim.2 hF_bd)
    (tendsto_zero_of_abs_le_const_mul hS_lim.1 hF_bd)
  rw [integral_add hint₁ hint₂, sub_self] at hibp
  have hT₁_eq : ∫ s : ℝ, T₁ s = -∫ s : ℝ, T₂ s := by linarith
  rw [melnikovKernelG_eq_sech_sq hK hp₀.le σ τ, ← MeasureTheory.integral_neg_eq_self]
  have hflip : (fun s : ℝ ↦ ((-s + τ) / σ ^ 2 * Real.exp (-(-s + τ) ^ 2 / (2 * σ ^ 2))) /
      Real.cosh (2 * p₀ * -s) ^ 2) = T₁ := by
    funext s; dsimp [T₁, S]
    rw [show 2 * p₀ * -s = -(2 * p₀ * s) by ring, Real.cosh_neg, show -s + τ = τ - s by ring]
    ring
  rw [hflip, hT₁_eq, ← integral_neg, ← integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
    dsimp [T₂, S']; ring)

/-- Differentiation under the integral sign gives `HasDerivAt` of `melnikovKernelG K p₀ σ` with
exact derivative `melnikovKernelGDeriv K p₀ σ t₀` whenever `0 < K`, `0 < p₀`, and `0 < σ`. -/
theorem hasDerivAt_melnikovKernelG {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (t₀ : ℝ) :
    HasDerivAt (melnikovKernelG K p₀ σ) (melnikovKernelGDeriv K p₀ σ t₀) t₀ := by
  let S' : ℝ → ℝ := fun s ↦ -4 * p₀ * Real.sinh (2 * p₀ * s) / Real.cosh (2 * p₀ * s) ^ 3
  let S'' : ℝ → ℝ := fun s ↦
    8 * p₀ ^ 2 * (2 / Real.cosh (2 * p₀ * s) ^ 2 - 3 / Real.cosh (2 * p₀ * s) ^ 4)
  let F : ℝ → ℝ → ℝ := fun τ s ↦ Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2)) * (-(p₀ / K) * S' s)
  let F' : ℝ → ℝ → ℝ := fun τ s ↦
    (-(τ - s) / σ ^ 2 * Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2))) * (-(p₀ / K) * S' s)
  have hF_meas : ∀ᶠ τ in 𝓝 t₀, AEStronglyMeasurable (F τ) volume :=
    Filter.Eventually.of_forall fun τ ↦
      ((continuous_gauss_shift σ τ).mul
        (continuous_const.mul (continuous_sech_sq_deriv p₀))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    refine ((integrable_sech_sq_deriv hp₀).const_mul (-(p₀ / K))).mono
      (hF_meas.self_of_nhds) (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_neg_sq_div_le_one σ (t₀ - s))
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    (((((continuous_const.sub continuous_id).neg).div_const _).mul
      (continuous_gauss_shift σ t₀)).mul
      (continuous_const.mul (continuous_sech_sq_deriv p₀))).aestronglyMeasurable
  let bound : ℝ → ℝ := fun s ↦ (1 / σ) * ((p₀ / K) * |S' s|)
  have hbound_int : Integrable bound volume :=
    ((integrable_sech_sq_deriv hp₀).abs.const_mul (p₀ / K)).const_mul (1 / σ)
  have hbound_le : ∀ᵐ s ∂volume, ∀ τ ∈ (Set.univ : Set ℝ), ‖F' τ s‖ ≤ bound s :=
    Filter.Eventually.of_forall fun s τ _ ↦ by
      dsimp [F', bound]
      rw [abs_mul, show |-(p₀ / K) * S' s| = p₀ / K * |S' s| by
        rw [abs_mul, abs_neg, abs_of_pos (div_pos hp₀ hK)]]
      have h1 : |-(τ - s) / σ ^ 2 * Real.exp (-(τ - s) ^ 2 / (2 * σ ^ 2))| ≤ 1 / σ := by
        simpa [abs_of_pos hσ] using abs_neg_gauss_deriv_le hσ.ne' (τ - s)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hdiff : ∀ᵐ s ∂volume, ∀ τ ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun x ↦ F x s) (F' τ s) τ :=
    Filter.Eventually.of_forall fun s τ _ ↦ by
      have hexp_arg : HasDerivAt (fun x : ℝ ↦ -(x - s) ^ 2 / (2 * σ ^ 2))
          (-(τ - s) / σ ^ 2) τ := by
        convert ((((hasDerivAt_id' τ).sub_const s).pow 2).neg).div_const (2 * σ ^ 2) using 1; ring
      convert hexp_arg.exp.mul_const (-(p₀ / K) * S' s) using 1; dsimp [F']; ring
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas hF_int
    hF'_meas hbound_le hbound_int hdiff).2
  rw [← show melnikovKernelG K p₀ σ = fun τ ↦ ∫ s : ℝ, F τ s from
    funext fun τ ↦ melnikovKernelG_eq_ibp hK hp₀ hσ τ] at hd_int
  let P : ℝ → ℝ := fun s ↦ Real.exp (-(t₀ - s) ^ 2 / (2 * σ ^ 2)) * ((p₀ / K) * S' s)
  let Q₂ : ℝ → ℝ := fun s ↦ Real.exp (-(t₀ - s) ^ 2 / (2 * σ ^ 2)) * ((p₀ / K) * S'' s)
  have hP_der : ∀ s : ℝ, HasDerivAt P (F' t₀ s + Q₂ s) s := fun s ↦ by
    convert (hasDerivAt_gauss_arg_const_sub σ t₀ s).exp.mul
      ((hasDerivAt_sech_sq_deriv p₀ s).const_mul (p₀ / K)) using 1
    dsimp [F', Q₂]; ring
  have hint_F' : Integrable (F' t₀) volume :=
    hbound_int.mono hF'_meas
      (hbound_le.mono fun s hs ↦ (hs t₀ trivial).trans (Real.le_norm_self _))
  have hint_Q₂ : Integrable Q₂ volume := by
    have hcont : Continuous Q₂ :=
      (continuous_gauss_shift σ t₀).mul
        (continuous_const.mul (continuous_sech_sq_second_deriv p₀))
    refine ((integrable_sech_sq_second_deriv hp₀).const_mul (p₀ / K)).mono
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_neg_sq_div_le_one σ (t₀ - s))
  have hS_lim := tendsto_inv_cosh_atTop_atBot hp₀
  have hS'_top : Tendsto S' atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_const_mul hS_lim.1 fun s ↦ by
      rw [abs_of_pos (one_div_pos.mpr (pow_pos (Real.cosh_pos _) 2))]
      exact abs_sech_sq_deriv_le p₀ hp₀ s
  have hS'_bot : Tendsto S' atBot (𝓝 0) :=
    tendsto_zero_of_abs_le_const_mul hS_lim.2 fun s ↦ by
      rw [abs_of_pos (one_div_pos.mpr (pow_pos (Real.cosh_pos _) 2))]
      exact abs_sech_sq_deriv_le p₀ hp₀ s
  have hP_bd : ∀ s, |P s| ≤ (p₀ / K) * |S' s| := fun s ↦ by
    dsimp [P]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (div_pos hp₀ hK)]
    exact mul_le_of_le_one_left (by positivity) (exp_neg_sq_div_le_one σ (t₀ - s))
  have hibp2 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hP_der (hint_F'.add hint_Q₂)
    (tendsto_zero_of_abs_le_const_mul hS'_bot hP_bd)
    (tendsto_zero_of_abs_le_const_mul hS'_top hP_bd)
  rw [integral_add hint_F' hint_Q₂, sub_self] at hibp2
  let h : ℝ → ℝ := fun s ↦ Real.exp (-(t₀ - s) ^ 2 / (2 * σ ^ 2)) * (-(p₀ / K) * S'' s)
  have hint_h : Integrable h volume := by
    rw [show h = fun s ↦ -Q₂ s from funext fun s ↦ by dsimp [h, Q₂]; ring]
    exact hint_Q₂.neg
  have hF'_eq : ∫ s : ℝ, F' t₀ s = ∫ s : ℝ, h s := by
    have hneg_eq : ∫ s : ℝ, F' t₀ s = -∫ s : ℝ, Q₂ s := by linarith
    rw [hneg_eq, ← integral_neg]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp [h, Q₂]; ring)
  have hfold_eq : ∫ s in Set.Ioi (0 : ℝ), (h s + h (-s)) = melnikovKernelGDeriv K p₀ σ t₀ := by
    rw [melnikovKernelGDeriv_apply, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hS''_even : S'' (-s) = S'' s := by
      dsimp [S'']; rw [show 2 * p₀ * -s = -(2 * p₀ * s) by ring, Real.cosh_neg]
    have hS''_mul : -(p₀ / K) * S'' s =
        (8 * p₀ ^ 3 / K) * (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2) := by
      dsimp [S'']; ring
    calc h s + h (-s)
        = (Real.exp (-(t₀ - s) ^ 2 / (2 * σ ^ 2)) + Real.exp (-(t₀ - -s) ^ 2 / (2 * σ ^ 2))) *
            (-(p₀ / K) * S'' s) := by dsimp [h]; rw [hS''_even]; ring
      _ = 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
            (Real.cosh (t₀ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
              ((8 * p₀ ^ 3 / K) *
                (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2))) := by
          rw [show t₀ - -s = t₀ + s by ring, exp_neg_sub_sq_add_exp_neg_add_sq, hS''_mul]; ring
  rw [hF'_eq, integral_eq_setIntegral_Ioi_add_neg hint_h, hfold_eq] at hd_int
  exact hd_int

/-- Continuity of `melnikovKernelGDeriv K p₀ σ` on `ℝ` for `0 < K`, `0 < p₀`, and `0 < σ`. -/
theorem continuous_melnikovKernelGDeriv {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    Continuous (melnikovKernelGDeriv K p₀ σ) := by
  rw [melnikovKernelGDeriv_def]
  have hpref : Continuous (fun t₀ : ℝ ↦ 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2))) :=
    continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
  refine hpref.mul (continuous_iff_continuousAt.mpr fun t₀ ↦ ?_)
  let F : ℝ → ℝ → ℝ := fun τ s ↦
    Real.cosh (τ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
      ((8 * p₀ ^ 3 / K) *
        (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2))
  let bound : ℝ → ℝ := fun s ↦
    Real.exp ((|t₀| + 1) ^ 2 / (2 * σ ^ 2)) * ((40 * p₀ ^ 3) / K) *
      (1 / Real.cosh (2 * p₀ * s) ^ 2)
  have hF_meas : ∀ᶠ τ in 𝓝 t₀,
      AEStronglyMeasurable (F τ) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun τ ↦
      (continuous_melnikovKernelGDeriv_integrand K p₀ σ τ).aestronglyMeasurable.restrict
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    ((integrable_sech_sq_local hp₀).const_mul
      (Real.exp ((|t₀| + 1) ^ 2 / (2 * σ ^ 2)) * ((40 * p₀ ^ 3) / K))).integrableOn
  have hbound_le : ∀ᶠ τ in 𝓝 t₀, ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ‖F τ s‖ ≤ bound s := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with τ hτ
    have hτ_sq : τ ^ 2 ≤ (|t₀| + 1) ^ 2 := by
      have hsub : |τ - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hτ
      have habs : |τ| ≤ |t₀| + 1 := by
        calc |τ| = |(τ - t₀) + t₀| := by ring_nf
          _ ≤ |τ - t₀| + |t₀| := abs_add_le _ _
          _ ≤ |t₀| + 1 := by linarith
      rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) habs 2
    refine Filter.Eventually.of_forall fun s ↦ ?_
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 8 * p₀ ^ 3 / K)]
    have hexp_le := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right hτ_sq (by positivity : 0 ≤ 2 * σ ^ 2))
    calc Real.cosh (τ * s / σ ^ 2) * Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
          ((8 * p₀ ^ 3 / K) * |3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2|)
        ≤ Real.exp (τ ^ 2 / (2 * σ ^ 2)) *
            ((8 * p₀ ^ 3 / K) * (5 / Real.cosh (2 * p₀ * s) ^ 2)) := by
          gcongr
          · exact cosh_mul_exp_neg_sq_le σ τ s
          · exact abs_sech_quartic_sub_sq_le (2 * p₀ * s)
      _ ≤ Real.exp ((|t₀| + 1) ^ 2 / (2 * σ ^ 2)) *
            ((8 * p₀ ^ 3 / K) * (5 / Real.cosh (2 * p₀ * s) ^ 2)) := by gcongr
      _ = bound s := by dsimp [bound]; ring
  have hcont_pt : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ContinuousAt (fun τ ↦ F τ s) t₀ :=
    Filter.Eventually.of_forall fun s ↦
      (((Real.continuous_cosh.comp ((continuous_id.mul continuous_const).div_const _)).mul
        continuous_const).mul continuous_const).continuousAt
  exact MeasureTheory.continuousAt_of_dominated hF_meas hbound_le hbound_int hcont_pt

end MelnikovKernelProperties

end Papers.arxiv_2604_24042

end
