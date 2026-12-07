module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2602_09137.SpectralModes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2602_09137.ParitySpaces
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Galerkin Projection, Eq. (I5) Closed Form, and Mode-Gain Crossover

Formalization of Appendix I (`\label{app.Galerkin}`) of Dušan Božić, Anubhav Dwivedi, and
Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Modal Galerkin projection & `1-OS-2-Sq` truncation** (`\label{eq.Galerkin}`,
   `\label{eq.psi-u-os-sq}`, `\label{eq.psi_m-u_m}`): finite Galerkin expansions in the
   1-based Orr--Sommerfeld (`osMode`) and Squire (`squireMode`) eigenbases, exact PDE-to-ODE
   projection identities for $\Delta_{2k_z}^2 \psi$ and $\Delta_{2k_z} u + 4 k_z y \psi$,
   steady-state equivalences, and the `1-OS-2-Sq` truncation (`\psi_2 \phi_2` and
   `u_1 \varphi_1 + u_3 \varphi_3`).
2. **Parity selection & Eq. `(I5)` closed-form evaluation**: vanishing of odd-indexed OS steady
   coefficients for antisymmetric forcing $d_{\psi,2k_z}^{(2)}$, vanishing of even-to-even and
   odd-to-odd coupling coefficients, non-resonance $-4 p_{2m'}^2(2k_z) + m^2\pi^2 \ne 0$, exact
   closed-form evaluation of `galerkinCoupling kz m (2 * m')` matching Eq. `(I5)`
   (`galerkinI5TermPrinted` and simplified `galerkinI5Term`), and strict positivity of the
   leading mode coupling `galerkinCoupling kz 1 2` for all $k_z > 0$.
3. **Symmetric vs. antisymmetric mode-gain crossover & Appendix I erratum**: positivity of the
   symmetric (`A_1 / (\lambda_1 \gamma_2)`) and antisymmetric (`B_2 / (\lambda_2 \gamma_1)`)
   mode-gain estimates, proof that the antisymmetric estimate dominates at small spanwise
   wavenumber ($k_z = 1/10$, $2k_z = 0.2 < 0.9$), and counterexample at $k_z = 1$ ($2k_z = 2 > 0.9$)
   showing that the printed inequality in Appendix I holds in the reverse direction.

## Main declarations

* Projection & steady state: `streamwiseLaplacian`, `galerkinStreamFn`, `galerkinStreak`,
  `galerkinCoupling`, `galerkinPsiRHS`, `galerkinURHS`, `galerkinPsiSteady`, `galerkinUSteady`,
  `osEigenvalue_two_mul_neg`, `osEigenvalue_two_mul_ne_zero`, `squireEigenvalue_two_mul_neg`,
  `squireEigenvalue_two_mul_ne_zero`, `galerkinPsiRHS_eq_zero_iff`, `galerkinURHS_eq_zero_iff`,
  `neg_integral_osMode_mul_streamwiseLaplacian_galerkinStreamFn`,
  `galerkin_projection_os_equation`, `integral_squireMode_mul_galerkinStreak`,
  `galerkin_projection_squire_equation`, `galerkinOneOSTwoSq_truncation`.
* Parity & Eq. `(I5)`: `integral_osMode_mul_eq_zero_of_odd`,
  `galerkinPsiSteady_eq_zero_of_odd_index`, `galerkinCoupling_eq_zero_of_even`,
  `galerkinCoupling_eq_zero_of_odd`, `galerkinUSteady_eq_zero_of_even`,
  `two_mul_osRoot_even_mem_Ioo`, `neg_four_sq_osRoot_add_sq_ne_zero`, `galerkinI5TermPrinted`,
  `galerkinI5Term`, `galerkinI5TermPrinted_eq`, `galerkinCoupling_even_eq_i5`,
  `galerkinUSteady_evenForce_eq_I5`, `galerkinCoupling_m1_m2_pos`,
  `galerkinCoupling_m1_m2_ne_zero`.
* Mode-gain comparison & erratum: `galerkinSymModeGain`, `galerkinAntiModeGain`,
  `galerkinSymModeGain_pos`, `galerkinAntiModeGain_pos`,
  `erratum_galerkin_gain_ineq_reversed_at_one`, `galerkin_gain_antisymmetric_gt_at_tenth`.

## Source correspondence

From `PRF2026_channel_wnl_arxiv_final.tex` (`arXiv:2602.09137v3`):
* `\label{app.Galerkin}` (`\label{eq.Galerkin}`, `\label{eq.psi-u-os-sq}`): Section 1.
* 1-OS-2-Sq truncation (lines 2771--2785): `galerkinOneOSTwoSq_truncation`.
* Gain comparison (lines 2814--2835): Section 3.
* `\label{eq.psi_m-u_m}` and Eq. `(I5)` (lines 2837--2885): Sections 1 and 2.

## Formalization notes

* **Printed gain inequality direction in Appendix I** (`arXiv:2602.09137v3`, lines 2831--2835):
  Appendix I states that equating $A_1(2k_z)/(\lambda_1(2k_z)\gamma_2(2k_z))$ and
  $B_2(2k_z)/(\lambda_2(2k_z)\gamma_1(2k_z))$ yields $2k_z \approx 0.9$, and writes that for
  $2k_z > 0.9$ one has
  $B_2(2k_z)/(\lambda_2(2k_z)\gamma_1(2k_z)) > A_1(2k_z)/(\lambda_1(2k_z)\gamma_2(2k_z))$.
  In fact, the inequality runs in the opposite direction: for $2k_z > 0.9$ (witnessed at
  $k_z = 1$, $2k_z = 2$, in `erratum_galerkin_gain_ineq_reversed_at_one`) we have
  $B_2(2)/(\lambda_2(2)\gamma_1(2)) < A_1(2)/(\lambda_1(2)\gamma_2(2))$, whereas
  $A_1(2k_z)/(\lambda_1(2k_z)\gamma_2(2k_z)) < B_2(2k_z)/(\lambda_2(2k_z)\gamma_1(2k_z))$ holds
  below the crossover (witnessed at $k_z = 1/10$, $2k_z = 0.2$, in
  `galerkin_gain_antisymmetric_gt_at_tenth`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open MeasureTheory Set intervalIntegral
open scoped BigOperators ContDiff Real

/-! ### Section 1: Galerkin Series, Modal ODE System, Steady State & `1-OS-2-Sq` Truncation -/

/-- The 1D streamwise-constant Laplacian operator $\Delta_\xi f(y) = f''(y) - \xi^2 f(y)$. -/
def streamwiseLaplacian (ξ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv f) y - ξ ^ 2 * f y

/-- Evaluation formula for `streamwiseLaplacian`. -/
@[simp, grind =]
theorem streamwiseLaplacian_apply (ξ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    streamwiseLaplacian ξ f y = deriv (deriv f) y - ξ ^ 2 * f y := rfl

/-- Truncated Orr--Sommerfeld Galerkin series
$\psi_{\mathrm{s},2k_z}^{(2)}(y) = \sum_{m=1}^N \psi_m \phi_m(y, 2k_z)$ (`eq.Galerkin`). -/
def galerkinStreamFn (N : ℕ) (ψ : ℕ → ℝ) (kz y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, ψ m * osMode m (2 * kz) y

/-- Evaluation formula for `galerkinStreamFn` (`eq.Galerkin`). -/
@[simp, grind =]
theorem galerkinStreamFn_apply (N : ℕ) (ψ : ℕ → ℝ) (kz y : ℝ) :
    galerkinStreamFn N ψ kz y = ∑ m ∈ Finset.Icc 1 N, ψ m * osMode m (2 * kz) y := rfl

/-- Truncated Squire Galerkin series
$u_{\mathrm{s}1,2k_z}^{(2)}(y) = \sum_{m=1}^N u_m \varphi_m(y)$ (`eq.Galerkin`). -/
def galerkinStreak (N : ℕ) (u : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, u m * squireMode m y

/-- Evaluation formula for `galerkinStreak` (`eq.Galerkin`). -/
@[simp, grind =]
theorem galerkinStreak_apply (N : ℕ) (u : ℕ → ℝ) (y : ℝ) :
    galerkinStreak N u y = ∑ m ∈ Finset.Icc 1 N, u m * squireMode m y := rfl

/-- Lift-up Galerkin coupling coefficient
$\langle \varphi_m, \mathcal{C}_{p,2k_z} \phi_i \rangle
= \int_{-1}^1 \varphi_m(y) (4 k_z y \phi_i(y, 2k_z))\,dy$. -/
def galerkinCoupling (kz : ℝ) (m i : ℕ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, squireMode m y * (4 * kz * y * osMode i (2 * kz) y)

/-- Definitional unfolding of `galerkinCoupling`. -/
lemma galerkinCoupling_def (kz : ℝ) (m i : ℕ) :
    galerkinCoupling kz m i =
      ∫ y in (-1 : ℝ)..1, squireMode m y * (4 * kz * y * osMode i (2 * kz) y) := rfl

/-- Right-hand side of the $m$-th Orr--Sommerfeld modal ODE in `eq.psi-u-os-sq`. -/
def galerkinPsiRHS (Re kz : ℝ) (dPsi2kzLap : ℝ → ℝ) (m : ℕ) (psiCoeff : ℝ) : ℝ :=
  (1 / Re) * osEigenvalue m (2 * kz) * psiCoeff -
    ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y

/-- Definitional unfolding of `galerkinPsiRHS` (`eq.psi-u-os-sq`). -/
lemma galerkinPsiRHS_def (Re kz : ℝ) (dPsi2kzLap : ℝ → ℝ) (m : ℕ) (psiCoeff : ℝ) :
    galerkinPsiRHS Re kz dPsi2kzLap m psiCoeff =
      (1 / Re) * osEigenvalue m (2 * kz) * psiCoeff -
        ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y := rfl

/-- Right-hand side of the $m$-th Squire modal ODE in `eq.psi-u-os-sq`. -/
def galerkinURHS (N : ℕ) (Re kz : ℝ) (psiVec : ℕ → ℝ) (m : ℕ) (uCoeff : ℝ) : ℝ :=
  (1 / Re) * squireEigenvalue m (2 * kz) * uCoeff +
    ∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * psiVec i

/-- Definitional unfolding of `galerkinURHS` (`eq.psi-u-os-sq`). -/
lemma galerkinURHS_def (N : ℕ) (Re kz : ℝ) (psiVec : ℕ → ℝ) (m : ℕ) (uCoeff : ℝ) :
    galerkinURHS N Re kz psiVec m uCoeff =
      (1 / Re) * squireEigenvalue m (2 * kz) * uCoeff +
        ∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * psiVec i := rfl

/-- Steady-state Orr--Sommerfeld modal coefficient $\psi_m$ from `eq.psi_m-u_m`. -/
def galerkinPsiSteady (Re kz : ℝ) (dPsi2kzLap : ℝ → ℝ) (m : ℕ) : ℝ :=
  (Re / osEigenvalue m (2 * kz)) * ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y

/-- Definitional unfolding of `galerkinPsiSteady` (`eq.psi_m-u_m`). -/
lemma galerkinPsiSteady_def (Re kz : ℝ) (dPsi2kzLap : ℝ → ℝ) (m : ℕ) :
    galerkinPsiSteady Re kz dPsi2kzLap m =
      (Re / osEigenvalue m (2 * kz)) *
        ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y := rfl

/-- Steady-state Squire modal coefficient $u_m$ from `eq.psi_m-u_m`. -/
def galerkinUSteady (N : ℕ) (Re kz : ℝ) (psiVec : ℕ → ℝ) (m : ℕ) : ℝ :=
  -(Re / squireEigenvalue m (2 * kz)) * ∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * psiVec i

/-- Definitional unfolding of `galerkinUSteady` (`eq.psi_m-u_m`). -/
lemma galerkinUSteady_def (N : ℕ) (Re kz : ℝ) (psiVec : ℕ → ℝ) (m : ℕ) :
    galerkinUSteady N Re kz psiVec m =
      -(Re / squireEigenvalue m (2 * kz)) *
        ∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * psiVec i := rfl

/-- Strict negativity of `osEigenvalue m (2 * kz)` for $m \ge 1$ and $k_z > 0$. -/
theorem osEigenvalue_two_mul_neg {m : ℕ} (hm : 1 ≤ m) {kz : ℝ} (hkz : 0 < kz) :
    osEigenvalue m (2 * kz) < 0 := by
  rw [osEigenvalue_def]
  have hp := osRoot_pos hm (by positivity : 0 < 2 * kz)
  nlinarith [sq_pos_of_pos hp, sq_pos_of_pos hkz]

/-- Nonvanishing of `osEigenvalue m (2 * kz)` for $m \ge 1$ and $k_z > 0$. -/
theorem osEigenvalue_two_mul_ne_zero {m : ℕ} (hm : 1 ≤ m) {kz : ℝ} (hkz : 0 < kz) :
    osEigenvalue m (2 * kz) ≠ 0 :=
  (osEigenvalue_two_mul_neg hm hkz).ne

/-- Strict negativity of `squireEigenvalue m (2 * kz)` for $m \ge 1$. -/
theorem squireEigenvalue_two_mul_neg {m : ℕ} (hm : 1 ≤ m) (kz : ℝ) :
    squireEigenvalue m (2 * kz) < 0 := by
  rw [squireEigenvalue_def]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hmpi : 0 < (m : ℝ) ^ 2 * Real.pi ^ 2 := mul_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
  linarith [sq_nonneg (2 * kz)]

/-- Nonvanishing of `squireEigenvalue m (2 * kz)` for $m \ge 1$. -/
theorem squireEigenvalue_two_mul_ne_zero {m : ℕ} (hm : 1 ≤ m) (kz : ℝ) :
    squireEigenvalue m (2 * kz) ≠ 0 :=
  (squireEigenvalue_two_mul_neg hm kz).ne

/-- Steady-state characterization of `galerkinPsiRHS = 0` (`eq.psi_m-u_m`). -/
theorem galerkinPsiRHS_eq_zero_iff {Re kz : ℝ} (hRe : Re ≠ 0) (hkz : 0 < kz)
    (dPsi2kzLap : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) (psiCoeff : ℝ) :
    galerkinPsiRHS Re kz dPsi2kzLap m psiCoeff = 0 ↔
      psiCoeff = galerkinPsiSteady Re kz dPsi2kzLap m := by
  have hlam : osEigenvalue m (2 * kz) ≠ 0 := osEigenvalue_two_mul_ne_zero hm hkz
  rw [galerkinPsiRHS_def, galerkinPsiSteady_def]
  constructor <;> intro h
  · have h1 : (1 / Re) * osEigenvalue m (2 * kz) * psiCoeff =
        ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y := sub_eq_zero.mp h
    calc psiCoeff = (Re / osEigenvalue m (2 * kz)) *
          ((1 / Re) * osEigenvalue m (2 * kz) * psiCoeff) := by field_simp [hRe, hlam]
      _ = (Re / osEigenvalue m (2 * kz)) *
          ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y := by rw [h1]
  · rw [h]; field_simp [hRe, hlam]; ring

/-- Steady-state characterization of `galerkinURHS = 0` (`eq.psi_m-u_m`). -/
theorem galerkinURHS_eq_zero_iff (N : ℕ) {Re : ℝ} (hRe : Re ≠ 0) (kz : ℝ)
    (psiVec : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (uCoeff : ℝ) :
    galerkinURHS N Re kz psiVec m uCoeff = 0 ↔
      uCoeff = galerkinUSteady N Re kz psiVec m := by
  have hgam : squireEigenvalue m (2 * kz) ≠ 0 := squireEigenvalue_two_mul_ne_zero hm kz
  rw [galerkinURHS_def, galerkinUSteady_def]
  constructor <;> intro h
  · have h1 : (1 / Re) * squireEigenvalue m (2 * kz) * uCoeff =
        -∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * psiVec i := eq_neg_of_add_eq_zero_left h
    calc uCoeff = (Re / squireEigenvalue m (2 * kz)) *
          ((1 / Re) * squireEigenvalue m (2 * kz) * uCoeff) := by field_simp [hRe, hgam]
      _ = -(Re / squireEigenvalue m (2 * kz)) *
          ∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * psiVec i := by rw [h1]; ring
  · rw [h]; field_simp [hRe, hgam]; ring

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    IntervalIntegrable (fun y ↦ ∑ i ∈ s, f i y) volume (-1) 1 := by
  have heq : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by ext y; simp
  rw [heq]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-1) 1) :
    ∫ y in (-1 : ℝ)..1, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y in (-1 : ℝ)..1, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IntervalIntegrable (f a) volume (-1) 1 := hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun y ↦ ∑ i ∈ s, f i y) volume (-1) 1 :=
      intervalIntegrable_finset_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma deriv_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (y : ℝ) :
    deriv (fun t ↦ ∑ i ∈ s, c i * f i t) y = ∑ i ∈ s, c i * deriv (f i) y :=
  (HasDerivAt.fun_sum fun i hi ↦ ((hf i hi y).hasDerivAt).const_mul (c i)).deriv

private lemma streamwiseLaplacian_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (ξ y : ℝ) :
    streamwiseLaplacian ξ (fun t ↦ ∑ i ∈ s, c i * f i t) y =
      ∑ i ∈ s, c i * streamwiseLaplacian ξ (f i) y := by
  have hf1 : ∀ i ∈ s, Differentiable ℝ (f i) :=
    fun i hi ↦ (hf i hi).differentiable (by norm_num)
  have hf' : ∀ i ∈ s, Differentiable ℝ (deriv (f i)) := fun i hi ↦
    ((hf i hi).deriv' (n := 1)).differentiable (by norm_num)
  have hd1 : deriv (fun t ↦ ∑ i ∈ s, c i * f i t) = fun t ↦ ∑ i ∈ s, c i * deriv (f i) t :=
    funext (deriv_sum_const_mul s c f hf1)
  have hd2 : deriv (deriv (fun t ↦ ∑ i ∈ s, c i * f i t)) y =
      ∑ i ∈ s, c i * deriv (deriv (f i)) y := by
    rw [hd1]; exact deriv_sum_const_mul s c (fun i ↦ deriv (f i)) hf' y
  simp only [streamwiseLaplacian_apply, hd2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma contDiff_streamwiseLaplacian_osMode (i : ℕ) (ξ : ℝ) :
    ContDiff ℝ 2 (streamwiseLaplacian ξ (osMode i ξ)) := by
  rw [show streamwiseLaplacian ξ (osMode i ξ) = fun t ↦
      osEigenvalue i ξ * (osEvenCoeff i ξ * Real.cos (osRoot i ξ * t) +
        osOddCoeff i ξ * Real.sin (osRoot i ξ * t)) from
    funext fun t ↦ by simpa only [streamwiseLaplacian_apply] using osMode_laplacian_eq i ξ t]
  exact contDiff_const.mul
    ((contDiff_const.mul (contDiff_const.mul contDiff_id).cos).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id).sin))

private lemma streamwiseLaplacian_galerkinStreamFn (N : ℕ) (ψ : ℕ → ℝ) (kz y : ℝ) :
    streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz) y =
      ∑ i ∈ Finset.Icc 1 N, ψ i * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y := by
  rw [show galerkinStreamFn N ψ kz = fun t ↦ ∑ i ∈ Finset.Icc 1 N, ψ i * osMode i (2 * kz) t from
    funext (galerkinStreamFn_apply N ψ kz)]
  exact streamwiseLaplacian_sum_const_mul (Finset.Icc 1 N) ψ (fun i ↦ osMode i (2 * kz))
    (fun i _ ↦ contDiff_osMode i (2 * kz)) (2 * kz) y

private lemma biharmonic_galerkinStreamFn (N : ℕ) (ψ : ℕ → ℝ) (kz y : ℝ) :
    streamwiseLaplacian (2 * kz)
        (streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz)) y =
      ∑ i ∈ Finset.Icc 1 N,
        (ψ i * osEigenvalue i (2 * kz)) *
          streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y := by
  rw [show streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz) =
      fun t ↦ ∑ i ∈ Finset.Icc 1 N, ψ i * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) t from
    funext (streamwiseLaplacian_galerkinStreamFn N ψ kz)]
  rw [streamwiseLaplacian_sum_const_mul (Finset.Icc 1 N) ψ
    (fun i ↦ streamwiseLaplacian (2 * kz) (osMode i (2 * kz)))
    (fun i _ ↦ contDiff_streamwiseLaplacian_osMode i (2 * kz)) (2 * kz) y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : streamwiseLaplacian (2 * kz) (streamwiseLaplacian (2 * kz) (osMode i (2 * kz))) y =
      osEigenvalue i (2 * kz) * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y := by
    rw [streamwiseLaplacian_apply,
      show streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) = fun t ↦
        deriv (deriv (osMode i (2 * kz))) t - (2 * kz) ^ 2 * osMode i (2 * kz) t from
        funext (streamwiseLaplacian_apply _ _)]
    exact osMode_eigen_eq i (2 * kz) y
  rw [heig]; ring

private lemma neg_integral_osMode_mul_sum_streamwiseLaplacian {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (c : ℕ → ℝ) {kz : ℝ} (hkz : 0 < kz) :
    -(∑ i ∈ Finset.Icc 1 N,
        ∫ y in (-1 : ℝ)..1,
          c i * (osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y)) =
      c m := by
  have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
  rw [← Finset.sum_neg_distrib]
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      -(∫ y in (-1 : ℝ)..1,
          c i * (osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y)) =
        if m = i then c i else 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [intervalIntegral.integral_const_mul,
      show -(c i * ∫ y in (-1 : ℝ)..1,
          osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y) =
        c i * (-∫ y in (-1 : ℝ)..1,
          osMode m (2 * kz) y * (deriv (deriv (osMode i (2 * kz))) y -
            (2 * kz) ^ 2 * osMode i (2 * kz) y)) by simp only [streamwiseLaplacian_apply]; ring,
      neg_integral_osMode_mul_laplacian_eq_ite hm1 hi1 (by positivity : 0 < 2 * kz)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h]

private lemma intervalIntegrable_osMode_mul_laplacian (m i : ℕ) (kz c : ℝ) :
    IntervalIntegrable
      (fun y ↦ c * (osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y))
      volume (-1) 1 :=
  (continuous_const.mul ((contDiff_osMode m (2 * kz) (n := 1)).continuous.mul
    (contDiff_streamwiseLaplacian_osMode i (2 * kz)).continuous)).intervalIntegrable (-1) 1

/-- Time-derivative projection identity for the Orr--Sommerfeld Galerkin series:
$-\int_{-1}^1 \phi_m(y,2k_z)\, \Delta_{2k_z} (\sum_{i=1}^N \dot\psi_i \phi_i(y,2k_z))\,dy =
\dot\psi_m$ for $1 \le m \le N$ and $k_z > 0$. -/
theorem neg_integral_osMode_mul_streamwiseLaplacian_galerkinStreamFn {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (dψ : ℕ → ℝ) {kz : ℝ} (hkz : 0 < kz) :
    -∫ y in (-1 : ℝ)..1,
        osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (galerkinStreamFn N dψ kz) y =
      dψ m := by
  have hcongr : (fun y ↦ osMode m (2 * kz) y *
        streamwiseLaplacian (2 * kz) (galerkinStreamFn N dψ kz) y) =
      fun y ↦ ∑ i ∈ Finset.Icc 1 N,
        dψ i * (osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y) := by
    ext y; rw [streamwiseLaplacian_galerkinStreamFn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcongr, intervalIntegral_finset_sum _ _
    (fun i _ ↦ intervalIntegrable_osMode_mul_laplacian m i kz (dψ i))]
  exact neg_integral_osMode_mul_sum_streamwiseLaplacian hm1 hmN dψ hkz

/-- PDE-to-ODE Galerkin projection of the Orr--Sommerfeld equation in `eq.psi-u-os-sq`. -/
theorem galerkin_projection_os_equation {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (Re : ℝ)
    {kz : ℝ} (hkz : 0 < kz) (ψ : ℕ → ℝ) {dPsi2kzLap : ℝ → ℝ}
    (hd : IntervalIntegrable (fun y ↦ osMode m (2 * kz) y * dPsi2kzLap y) volume (-1) 1) :
    -∫ y in (-1 : ℝ)..1,
        osMode m (2 * kz) y *
          ((1 / Re) *
            streamwiseLaplacian (2 * kz)
              (streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz)) y +
            dPsi2kzLap y) =
      galerkinPsiRHS Re kz dPsi2kzLap m (ψ m) := by
  let c : ℕ → ℝ := fun i ↦ (1 / Re) * osEigenvalue i (2 * kz) * ψ i
  have hint : ∀ i ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun y ↦ c i * (osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y))
      volume (-1) 1 := fun i _ ↦ intervalIntegrable_osMode_mul_laplacian m i kz (c i)
  have hbih_eq : (fun y ↦ osMode m (2 * kz) y * ((1 / Re) *
      streamwiseLaplacian (2 * kz)
        (streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz)) y)) =
      fun y ↦ ∑ i ∈ Finset.Icc 1 N,
        c i * (osMode m (2 * kz) y * streamwiseLaplacian (2 * kz) (osMode i (2 * kz)) y) := by
    ext y; rw [biharmonic_galerkinStreamFn, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
  have hbih : IntervalIntegrable
      (fun y ↦ osMode m (2 * kz) y * ((1 / Re) *
        streamwiseLaplacian (2 * kz)
          (streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz)) y))
      volume (-1) 1 := by rw [hbih_eq]; exact intervalIntegrable_finset_sum _ _ hint
  have hsplit : (fun y ↦ osMode m (2 * kz) y * ((1 / Re) *
      streamwiseLaplacian (2 * kz)
        (streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz)) y + dPsi2kzLap y)) =
      fun y ↦ osMode m (2 * kz) y * ((1 / Re) *
        streamwiseLaplacian (2 * kz)
          (streamwiseLaplacian (2 * kz) (galerkinStreamFn N ψ kz)) y) +
        osMode m (2 * kz) y * dPsi2kzLap y := funext fun y ↦ by ring
  rw [hsplit, intervalIntegral.integral_add hbih hd, neg_add, hbih_eq,
    intervalIntegral_finset_sum _ _ hint,
    neg_integral_osMode_mul_sum_streamwiseLaplacian hm1 hmN c hkz, galerkinPsiRHS_def]
  dsimp [c]; ring

private lemma integral_squireMode_mul_sum_squireMode {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (c : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 N, ∫ y in (-1 : ℝ)..1, c j * (squireMode m y * squireMode j y) =
      c m := by
  have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      ∫ y in (-1 : ℝ)..1, c j * (squireMode m y * squireMode j y) =
        if m = j then c j else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m0, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    obtain ⟨j0, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [intervalIntegral.integral_const_mul, integral_squireMode_mul_squireMode]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h]

private lemma intervalIntegrable_squireMode_mul (m j : ℕ) (c : ℝ) :
    IntervalIntegrable (fun y ↦ c * (squireMode m y * squireMode j y)) volume (-1) 1 :=
  (continuous_const.mul ((contDiff_squireMode m (n := 0)).continuous.mul
    (contDiff_squireMode j (n := 0)).continuous)).intervalIntegrable (-1) 1

/-- Time-derivative projection identity for the Squire Galerkin series:
$\int_{-1}^1 \varphi_m(y) (\sum_{j=1}^N \dot u_j \varphi_j(y))\,dy = \dot u_m$
for $1 \le m \le N$. -/
theorem integral_squireMode_mul_galerkinStreak {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (du : ℕ → ℝ) :
    ∫ y in (-1 : ℝ)..1, squireMode m y * galerkinStreak N du y = du m := by
  have hcongr : (fun y ↦ squireMode m y * galerkinStreak N du y) =
      fun y ↦ ∑ j ∈ Finset.Icc 1 N, du j * (squireMode m y * squireMode j y) := by
    ext y; rw [galerkinStreak_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, intervalIntegral_finset_sum _ _
    (fun j _ ↦ intervalIntegrable_squireMode_mul m j (du j))]
  exact integral_squireMode_mul_sum_squireMode hm1 hmN du

/-- PDE-to-ODE Galerkin projection of the Squire equation in `eq.psi-u-os-sq`. -/
theorem galerkin_projection_squire_equation {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (Re kz : ℝ) (ψ u : ℕ → ℝ) :
    ∫ y in (-1 : ℝ)..1,
        squireMode m y *
          ((1 / Re) * streamwiseLaplacian (2 * kz) (galerkinStreak N u) y +
            4 * kz * y * galerkinStreamFn N ψ kz y) =
      galerkinURHS N Re kz ψ m (u m) := by
  let c : ℕ → ℝ := fun j ↦ (1 / Re) * squireEigenvalue j (2 * kz) * u j
  have hlap : ∀ y, streamwiseLaplacian (2 * kz) (galerkinStreak N u) y =
      ∑ j ∈ Finset.Icc 1 N, (u j * squireEigenvalue j (2 * kz)) * squireMode j y := fun y ↦ by
    rw [show galerkinStreak N u = fun t ↦ ∑ j ∈ Finset.Icc 1 N, u j * squireMode j t from
        funext (galerkinStreak_apply N u),
      streamwiseLaplacian_sum_const_mul (Finset.Icc 1 N) u squireMode
        (fun j _ ↦ contDiff_squireMode j) (2 * kz) y]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [streamwiseLaplacian_apply, squireMode_eigen_eq]; ring
  have hint1 : ∀ j ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun y ↦ c j * (squireMode m y * squireMode j y)) volume (-1) 1 :=
    fun j _ ↦ intervalIntegrable_squireMode_mul m j (c j)
  have hint2 : ∀ i ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun y ↦ ψ i * (squireMode m y * (4 * kz * y * osMode i (2 * kz) y))) volume (-1) 1 :=
    fun i _ ↦ (continuous_const.mul ((contDiff_squireMode m (n := 0)).continuous.mul
      ((continuous_const.mul continuous_id).mul
        (contDiff_osMode i (2 * kz) (n := 0)).continuous))).intervalIntegrable (-1) 1
  have h1_eq : (fun y ↦ squireMode m y *
      ((1 / Re) * streamwiseLaplacian (2 * kz) (galerkinStreak N u) y)) =
      fun y ↦ ∑ j ∈ Finset.Icc 1 N, c j * (squireMode m y * squireMode j y) := by
    ext y; rw [hlap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
  have h2_eq : (fun y ↦ squireMode m y * (4 * kz * y * galerkinStreamFn N ψ kz y)) =
      fun y ↦ ∑ i ∈ Finset.Icc 1 N, ψ i *
        (squireMode m y * (4 * kz * y * osMode i (2 * kz) y)) := by
    ext y; rw [galerkinStreamFn_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : IntervalIntegrable
      (fun y ↦ squireMode m y * ((1 / Re) * streamwiseLaplacian (2 * kz) (galerkinStreak N u) y))
      volume (-1) 1 := by rw [h1_eq]; exact intervalIntegrable_finset_sum _ _ hint1
  have h2 : IntervalIntegrable
      (fun y ↦ squireMode m y * (4 * kz * y * galerkinStreamFn N ψ kz y)) volume (-1) 1 := by
    rw [h2_eq]; exact intervalIntegrable_finset_sum _ _ hint2
  have hsplit : (fun y ↦ squireMode m y *
      ((1 / Re) * streamwiseLaplacian (2 * kz) (galerkinStreak N u) y +
        4 * kz * y * galerkinStreamFn N ψ kz y)) =
      fun y ↦ squireMode m y * ((1 / Re) * streamwiseLaplacian (2 * kz) (galerkinStreak N u) y) +
        squireMode m y * (4 * kz * y * galerkinStreamFn N ψ kz y) := funext fun y ↦ by ring
  have hp2 : ∑ i ∈ Finset.Icc 1 N,
        ∫ y in (-1 : ℝ)..1, ψ i * (squireMode m y * (4 * kz * y * osMode i (2 * kz) y)) =
      ∑ i ∈ Finset.Icc 1 N, galerkinCoupling kz m i * ψ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, galerkinCoupling_def, mul_comm]
  rw [hsplit, intervalIntegral.integral_add h1 h2, h1_eq, h2_eq,
    intervalIntegral_finset_sum _ _ hint1, intervalIntegral_finset_sum _ _ hint2,
    integral_squireMode_mul_sum_squireMode hm1 hmN c, hp2, galerkinURHS_def]

/-- `1-OS-2-Sq` reduced Galerkin truncation retaining the second Orr--Sommerfeld mode
($\psi_1 = 0$) and the first and third Squire modes ($u_2 = 0$). -/
theorem galerkinOneOSTwoSq_truncation {ψ u : ℕ → ℝ} (hψ1 : ψ 1 = 0) (hu2 : u 2 = 0)
    (kz y : ℝ) :
    galerkinStreamFn 2 ψ kz y = ψ 2 * osMode 2 (2 * kz) y ∧
      galerkinStreak 3 u y = u 1 * squireMode 1 y + u 3 * squireMode 3 y := by
  have hI2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hI3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  exact ⟨by simp [galerkinStreamFn, hI2, hψ1], by simp [galerkinStreak, hI3, hu2]⟩

/-! ### Section 2: Parity Vanishing & Eq. `(I5)` Closed-Form Evaluation -/

private lemma integral_eq_zero_of_odd {h : ℝ → ℝ} (hh : Function.Odd h) :
    ∫ y in (-1 : ℝ)..1, h y = 0 := by
  have h1 : ∫ y in (-1 : ℝ)..1, reflectFun h y = ∫ y in (-1 : ℝ)..1, h y := by
    simp only [reflectFun_apply]; rw [intervalIntegral.integral_comp_neg]; norm_num
  have h2 : reflectFun h = fun y ↦ -h y := funext fun y ↦ by rw [reflectFun_apply, hh y]
  rw [h2, intervalIntegral.integral_neg] at h1
  linarith

/-- Projection of an odd forcing function $d_{\psi,2k_z}^{(2)}$ onto an odd-indexed (even in $y$)
Orr--Sommerfeld mode vanishes identically. -/
theorem integral_osMode_mul_eq_zero_of_odd {m : ℕ} (hm : Odd m) (kz : ℝ)
    {dPsi2kzLap : ℝ → ℝ} (hd : Function.Odd dPsi2kzLap) :
    ∫ y in (-1 : ℝ)..1, osMode m (2 * kz) y * dPsi2kzLap y = 0 := by
  refine integral_eq_zero_of_odd fun y ↦ ?_
  rw [osMode_even_of_odd hm (2 * kz) y, hd y]; ring

/-- Vanishing of odd-indexed steady Orr--Sommerfeld coefficients $\psi_m$ when $d_{\psi,2k_z}^{(2)}$
is antisymmetric in $y$. -/
theorem galerkinPsiSteady_eq_zero_of_odd_index (Re kz : ℝ) {dPsi2kzLap : ℝ → ℝ}
    (hd : Function.Odd dPsi2kzLap) {m : ℕ} (hm : Odd m) :
    galerkinPsiSteady Re kz dPsi2kzLap m = 0 := by
  rw [galerkinPsiSteady_def, integral_osMode_mul_eq_zero_of_odd hm kz hd, mul_zero]

/-- Parity vanishing of the lift-up Galerkin coupling $\langle \varphi_m, \mathcal{C}_{p,2k_z}
\phi_i \rangle$ when both $m$ and $i$ are even (both modes are odd in $y$). -/
theorem galerkinCoupling_eq_zero_of_even (kz : ℝ) {m i : ℕ} (hm : Even m) (hi : Even i) :
    galerkinCoupling kz m i = 0 := by
  rw [galerkinCoupling_def]
  refine integral_eq_zero_of_odd fun y ↦ ?_
  rw [squireMode_odd_of_even hm y, osMode_odd_of_even hi (2 * kz) y]; ring

/-- Parity vanishing of the lift-up Galerkin coupling $\langle \varphi_m, \mathcal{C}_{p,2k_z}
\phi_i \rangle$ when both $m$ and $i$ are odd (both modes are even in $y$). -/
theorem galerkinCoupling_eq_zero_of_odd (kz : ℝ) {m i : ℕ} (hm : Odd m) (hi : Odd i) :
    galerkinCoupling kz m i = 0 := by
  rw [galerkinCoupling_def]
  refine integral_eq_zero_of_odd fun y ↦ ?_
  rw [squireMode_even_of_odd hm y, osMode_even_of_odd hi (2 * kz) y]; ring

/-- Vanishing of even-indexed steady Squire coefficients $u_m$ when $d_{\psi,2k_z}^{(2)}$ is
antisymmetric in $y$. -/
theorem galerkinUSteady_eq_zero_of_even (N : ℕ) (Re kz : ℝ) {dPsi2kzLap : ℝ → ℝ}
    (hd : Function.Odd dPsi2kzLap) {m : ℕ} (hm : Even m) :
    galerkinUSteady N Re kz (galerkinPsiSteady Re kz dPsi2kzLap) m = 0 := by
  rw [galerkinUSteady_def]
  have hsum : ∑ i ∈ Finset.Icc 1 N,
      galerkinCoupling kz m i * galerkinPsiSteady Re kz dPsi2kzLap i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases Nat.even_or_odd i with hi_even | hi_odd
    · rw [galerkinCoupling_eq_zero_of_even kz hm hi_even, zero_mul]
    · rw [galerkinPsiSteady_eq_zero_of_odd_index Re kz hd hi_odd, mul_zero]
  rw [hsum, mul_zero]

/-- Twice the even-mode Orr--Sommerfeld wavenumber satisfies
$2 p_{2m'}(2k_z) \in (2m'\pi, (2m' + 1)\pi)$ for $m' \ge 1$ and $k_z > 0$. -/
theorem two_mul_osRoot_even_mem_Ioo {m' : ℕ} (hm' : 1 ≤ m') {kz : ℝ} (hkz : 0 < kz) :
    2 * osRoot (2 * m') (2 * kz) ∈
      Set.Ioo ((2 * (m' : ℝ)) * Real.pi) (((2 * (m' : ℝ)) + 1) * Real.pi) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm'
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, osRoot_two_mul_add_two]
  have hmem := osOddRoot_mem_Ioo k (by positivity : 0 < 2 * kz)
  push_cast
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Non-resonance denominator $-4 p_{2m'}^2(2k_z) + m^2\pi^2 \ne 0$ for all $m \in \mathbb{N}$,
$m' \ge 1$, and $k_z > 0$. -/
theorem neg_four_sq_osRoot_add_sq_ne_zero {m' : ℕ} (hm' : 1 ≤ m') {kz : ℝ} (hkz : 0 < kz)
    (m : ℕ) :
    -4 * osRoot (2 * m') (2 * kz) ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by
  intro heq
  have hmem := two_mul_osRoot_even_mem_Ioo hm' hkz
  have hsq : (2 * osRoot (2 * m') (2 * kz)) ^ 2 = ((m : ℝ) * Real.pi) ^ 2 := by linarith
  have hpos1 : 0 ≤ 2 * osRoot (2 * m') (2 * kz) := le_trans (by positivity) hmem.1.le
  have heq' : 2 * osRoot (2 * m') (2 * kz) = (m : ℝ) * Real.pi :=
    (sq_eq_sq₀ hpos1 (by positivity)).mp hsq
  rw [heq'] at hmem
  have hpi : 0 < Real.pi := Real.pi_pos
  have hloN : 2 * m' < m := by exact_mod_cast (by nlinarith [hmem.1] : (2 * m' : ℝ) < (m : ℝ))
  have hhiN : m < 2 * m' + 1 := by
    exact_mod_cast (by nlinarith [hmem.2] : (m : ℝ) < (2 * m' + 1 : ℝ))
  omega

/-- Literal printed coefficient from Appendix I, Eq. `(I5)` (`arXiv:2602.09137v3`, lines
2867--2882), including the `sin(m * π)` terms that vanish identically for integer `m`. -/
def galerkinI5TermPrinted (kz : ℝ) (m m' : ℕ) : ℝ :=
  let p := osRoot (2 * m') (2 * kz)
  let B := osOddCoeff (2 * m') (2 * kz)
  let coth2 := Real.cosh (2 * kz) / Real.sinh (2 * kz)
  let denom1 := 16 * kz ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
  let denom2 := -4 * p ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
  (8 * kz / denom1) *
    ((4 * B * Real.sin p / denom1 ^ 2) *
        (-(m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) * (denom1 - 16 * kz * coth2) +
          2 * (-16 * kz ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 + 2 * kz * denom1 * coth2) *
            Real.sin ((m : ℝ) * Real.pi)) +
      (1 / denom2 ^ 2) *
        (4 * B * (m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) *
            (-8 * p * Real.cos p + denom2 * Real.sin p) -
          8 * B * ((-4 * p ^ 3 + (m : ℝ) ^ 2 * p * Real.pi ^ 2) * Real.cos p +
            (4 * p ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2) * Real.sin p) * Real.sin ((m : ℝ) * Real.pi)))

/-- Definitional unfolding of `galerkinI5TermPrinted`. -/
lemma galerkinI5TermPrinted_def (kz : ℝ) (m m' : ℕ) :
    galerkinI5TermPrinted kz m m' =
      let p := osRoot (2 * m') (2 * kz)
      let B := osOddCoeff (2 * m') (2 * kz)
      let coth2 := Real.cosh (2 * kz) / Real.sinh (2 * kz)
      let denom1 := 16 * kz ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
      let denom2 := -4 * p ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
      (8 * kz / denom1) *
        ((4 * B * Real.sin p / denom1 ^ 2) *
            (-(m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) *
                (denom1 - 16 * kz * coth2) +
              2 * (-16 * kz ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2 + 2 * kz * denom1 * coth2) *
                Real.sin ((m : ℝ) * Real.pi)) +
          (1 / denom2 ^ 2) *
            (4 * B * (m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) *
                (-8 * p * Real.cos p + denom2 * Real.sin p) -
              8 * B * ((-4 * p ^ 3 + (m : ℝ) ^ 2 * p * Real.pi ^ 2) * Real.cos p +
                (4 * p ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2) * Real.sin p) *
                Real.sin ((m : ℝ) * Real.pi))) := rfl

/-- Simplified Eq. `(I5)` coefficient with the vanishing $\sin(m\pi) = 0$ summands removed. -/
def galerkinI5Term (kz : ℝ) (m m' : ℕ) : ℝ :=
  let p := osRoot (2 * m') (2 * kz)
  let B := osOddCoeff (2 * m') (2 * kz)
  let coth2 := Real.cosh (2 * kz) / Real.sinh (2 * kz)
  let denom1 := 16 * kz ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
  let denom2 := -4 * p ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
  (8 * kz / denom1) *
    ((4 * B * Real.sin p / denom1 ^ 2) *
        (-(m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) * (denom1 - 16 * kz * coth2)) +
      (1 / denom2 ^ 2) *
        (4 * B * (m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) *
          (-8 * p * Real.cos p + denom2 * Real.sin p)))

/-- Definitional unfolding of `galerkinI5Term`. -/
lemma galerkinI5Term_def (kz : ℝ) (m m' : ℕ) :
    galerkinI5Term kz m m' =
      let p := osRoot (2 * m') (2 * kz)
      let B := osOddCoeff (2 * m') (2 * kz)
      let coth2 := Real.cosh (2 * kz) / Real.sinh (2 * kz)
      let denom1 := 16 * kz ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
      let denom2 := -4 * p ^ 2 + (m : ℝ) ^ 2 * Real.pi ^ 2
      (8 * kz / denom1) *
        ((4 * B * Real.sin p / denom1 ^ 2) *
            (-(m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) *
              (denom1 - 16 * kz * coth2)) +
          (1 / denom2 ^ 2) *
            (4 * B * (m : ℝ) * Real.pi * (-1 + Real.cos ((m : ℝ) * Real.pi)) *
              (-8 * p * Real.cos p + denom2 * Real.sin p))) := rfl

/-- Equality of `galerkinI5TermPrinted` and `galerkinI5Term` for every integer mode `m`. -/
theorem galerkinI5TermPrinted_eq (kz : ℝ) (m m' : ℕ) :
    galerkinI5TermPrinted kz m m' = galerkinI5Term kz m m' := by
  simp only [galerkinI5TermPrinted, galerkinI5Term, Real.sin_nat_mul_pi, mul_zero, add_zero,
    sub_zero]

private lemma cos_sin_odd_half_pi (k : ℕ) :
    Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2) = 0 ∧
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ k := by
  have ha : ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + (k : ℝ) * Real.pi := by
    push_cast; ring
  rw [ha, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  exact ⟨rfl, rfl⟩

private lemma integral_y_mul_sin_on_unit {w : ℝ} (hw : w ≠ 0) :
    ∫ y in (-1 : ℝ)..1, y * Real.sin (w * y) =
      2 * (Real.sin w - w * Real.cos w) / w ^ 2 := by
  let F : ℝ → ℝ := fun y ↦ (Real.sin (w * y) - w * y * Real.cos (w * y)) / w ^ 2
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (y * Real.sin (w * y)) y := fun y _ ↦ by
    have hsin : HasDerivAt (fun t ↦ Real.sin (w * t)) (w * Real.cos (w * y)) y :=
      (((hasDerivAt_id' y).const_mul w).sin).congr_deriv (by ring)
    have hcos : HasDerivAt (fun t ↦ Real.cos (w * t)) (-w * Real.sin (w * y)) y :=
      (((hasDerivAt_id' y).const_mul w).cos).congr_deriv (by ring)
    refine ((hsin.fun_sub (((hasDerivAt_id' y).const_mul w).fun_mul hcos)).div_const
      (w ^ 2)).congr_deriv ?_
    field_simp [hw]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  simp only [F, mul_one, mul_neg, Real.sin_neg, Real.cos_neg]; ring

private lemma alg_sin_odd_combine {a p c s : ℝ}
    (hpa : p + a ≠ 0) (hma : p - a ≠ 0) (hden : a ^ 2 - p ^ 2 ≠ 0) :
    (1 / 2 : ℝ) * (2 * (c - (p + a) * -s) / (p + a) ^ 2 + 2 * (-c - (p - a) * s) / (p - a) ^ 2) =
      2 * a * (-2 * p * c + (a ^ 2 - p ^ 2) * s) / (a ^ 2 - p ^ 2) ^ 2 := by
  field_simp [hpa, hma, hden]; ring

private lemma integral_y_mul_cos_mul_sin_odd {k : ℕ} {p : ℝ}
    (hp_add : p + ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2 ≠ 0)
    (hp_sub : p - ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2 ≠ 0) :
    let a := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2
    ∫ y in (-1 : ℝ)..1, y * Real.cos (a * y) * Real.sin (p * y) =
      (-1 : ℝ) ^ k * (2 * a * (-2 * p * Real.cos p + (a ^ 2 - p ^ 2) * Real.sin p)) /
        (a ^ 2 - p ^ 2) ^ 2 := by
  intro a
  have hdecomp : (fun y ↦ y * Real.cos (a * y) * Real.sin (p * y)) =
      fun y ↦ (1 / 2 : ℝ) * (y * Real.sin ((p + a) * y) + y * Real.sin ((p - a) * y)) := by
    ext y
    rw [show (p + a) * y = p * y + a * y by ring, show (p - a) * y = p * y - a * y by ring,
      Real.sin_add, Real.sin_sub]; ring
  rw [hdecomp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
    integral_y_mul_sin_on_unit hp_add, integral_y_mul_sin_on_unit hp_sub]
  obtain ⟨hcos_a, hsin_a⟩ := cos_sin_odd_half_pi k
  have h1 : Real.sin (p + a) = (-1 : ℝ) ^ k * Real.cos p := by
    rw [Real.sin_add, hcos_a, hsin_a]; ring
  have h2 : Real.cos (p + a) = -((-1 : ℝ) ^ k * Real.sin p) := by
    rw [Real.cos_add, hcos_a, hsin_a]; ring
  have h3 : Real.sin (p - a) = -((-1 : ℝ) ^ k * Real.cos p) := by
    rw [Real.sin_sub, hcos_a, hsin_a]; ring
  have h4 : Real.cos (p - a) = (-1 : ℝ) ^ k * Real.sin p := by
    rw [Real.cos_sub, hcos_a, hsin_a]; ring
  have hden : a ^ 2 - p ^ 2 ≠ 0 := by
    rw [show a ^ 2 - p ^ 2 = -(p + a) * (p - a) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hp_add) hp_sub
  rw [h1, h2, h3, h4]
  have halg := alg_sin_odd_combine hp_add hp_sub hden (c := Real.cos p) (s := Real.sin p)
  calc (1 / 2 : ℝ) *
        (2 * ((-1 : ℝ) ^ k * Real.cos p - (p + a) * -((-1 : ℝ) ^ k * Real.sin p)) / (p + a) ^ 2 +
          2 * (-((-1 : ℝ) ^ k * Real.cos p) - (p - a) * ((-1 : ℝ) ^ k * Real.sin p)) /
            (p - a) ^ 2)
      = (-1 : ℝ) ^ k * ((1 / 2 : ℝ) *
          (2 * (Real.cos p - (p + a) * -Real.sin p) / (p + a) ^ 2 +
            2 * (-Real.cos p - (p - a) * Real.sin p) / (p - a) ^ 2)) := by ring
    _ = _ := by rw [halg]; ring

private lemma integral_y_mul_cos_mul_sinh_odd {k : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    let a := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2
    ∫ y in (-1 : ℝ)..1, y * Real.cos (a * y) * Real.sinh (ξ * y) =
      (-1 : ℝ) ^ k * (2 * a * ((a ^ 2 + ξ ^ 2) * Real.sinh ξ - 2 * ξ * Real.cosh ξ)) /
        (a ^ 2 + ξ ^ 2) ^ 2 := by
  intro a
  let D : ℝ := a ^ 2 + ξ ^ 2
  have hD : D ≠ 0 := by dsimp [D]; positivity
  let F : ℝ → ℝ := fun y ↦
    y * (ξ * (Real.cos (a * y) * Real.cosh (ξ * y)) +
        a * (Real.sin (a * y) * Real.sinh (ξ * y))) / D -
      ((ξ ^ 2 - a ^ 2) * (Real.cos (a * y) * Real.sinh (ξ * y)) +
        2 * a * ξ * (Real.sin (a * y) * Real.cosh (ξ * y))) / D ^ 2
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (y * Real.cos (a * y) * Real.sinh (ξ * y)) y :=
    fun y _ ↦ by
    have hdc : HasDerivAt (fun t ↦ Real.cos (a * t)) (-a * Real.sin (a * y)) y :=
      (((hasDerivAt_id' y).const_mul a).cos).congr_deriv (by ring)
    have hds : HasDerivAt (fun t ↦ Real.sin (a * t)) (a * Real.cos (a * y)) y :=
      (((hasDerivAt_id' y).const_mul a).sin).congr_deriv (by ring)
    have hdch : HasDerivAt (fun t ↦ Real.cosh (ξ * t)) (ξ * Real.sinh (ξ * y)) y :=
      (((hasDerivAt_id' y).const_mul ξ).cosh).congr_deriv (by ring)
    have hdsh : HasDerivAt (fun t ↦ Real.sinh (ξ * t)) (ξ * Real.cosh (ξ * y)) y :=
      (((hasDerivAt_id' y).const_mul ξ).sinh).congr_deriv (by ring)
    have hP := ((hasDerivAt_id' y).fun_mul
      (((hdc.fun_mul hdch).const_mul ξ).fun_add ((hds.fun_mul hdsh).const_mul a))).div_const D
    have hQ := (((hdc.fun_mul hdsh).const_mul (ξ ^ 2 - a ^ 2)).fun_add
      ((hds.fun_mul hdch).const_mul (2 * a * ξ))).div_const (D ^ 2)
    refine (hP.fun_sub hQ).congr_deriv ?_
    dsimp [D]; field_simp [hD]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  obtain ⟨hcos_raw, hsin_raw⟩ := cos_sin_odd_half_pi k
  have hcos_a : Real.cos a = 0 := hcos_raw
  have hsin_a : Real.sin a = (-1 : ℝ) ^ k := hsin_raw
  simp only [F, mul_one, mul_neg, Real.cos_neg, Real.sin_neg, Real.cosh_neg, Real.sinh_neg,
    hcos_a, hsin_a]
  dsimp [D]; field_simp [hD]; ring

private lemma squireMode_odd_eq_cos (k : ℕ) (y : ℝ) :
    squireMode (2 * k + 1) y =
      (-1 : ℝ) ^ k * Real.cos ((((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2) * y) := by
  obtain ⟨hcos, hsin⟩ := cos_sin_odd_half_pi k
  rw [squireMode_def, show ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2 * (y + 1) =
      (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2) * y + (((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2) by ring,
    Real.sin_add, hcos, hsin]; ring

private lemma alg_i5_odd {a ξ p B sp cp sh ch e : ℝ}
    (hsh : sh ≠ 0) (hden1 : a ^ 2 + ξ ^ 2 ≠ 0) (hden2 : a ^ 2 - p ^ 2 ≠ 0) (he : e ^ 2 = 1) :
    -(1 / -(a ^ 2 + ξ ^ 2)) *
        ((4 * (ξ / 2) * B * e) * (e * (2 * a * (-2 * p * cp + (a ^ 2 - p ^ 2) * sp)) /
            (a ^ 2 - p ^ 2) ^ 2) -
          (4 * (ξ / 2) * B * e * (sp / sh)) *
            (e * (2 * a * ((a ^ 2 + ξ ^ 2) * sh - 2 * ξ * ch)) / (a ^ 2 + ξ ^ 2) ^ 2)) =
      -((8 * (ξ / 2) / (4 * (a ^ 2 + ξ ^ 2))) *
          ((4 * B * sp / (4 * (a ^ 2 + ξ ^ 2)) ^ 2) *
              (-(2 * a) * (-1 + -1) * (4 * (a ^ 2 + ξ ^ 2) - 16 * (ξ / 2) * (ch / sh))) +
            (1 / (4 * (a ^ 2 - p ^ 2)) ^ 2) *
              (4 * B * (2 * a) * (-1 + -1) * (-8 * p * cp + 4 * (a ^ 2 - p ^ 2) * sp)))) := by
  have hL :
      (4 * (ξ / 2) * B * e) * (e * (2 * a * (-2 * p * cp + (a ^ 2 - p ^ 2) * sp)) /
          (a ^ 2 - p ^ 2) ^ 2) -
        (4 * (ξ / 2) * B * e * (sp / sh)) *
          (e * (2 * a * ((a ^ 2 + ξ ^ 2) * sh - 2 * ξ * ch)) / (a ^ 2 + ξ ^ 2) ^ 2) =
      e ^ 2 * ((4 * (ξ / 2) * B) * (2 * a * (-2 * p * cp + (a ^ 2 - p ^ 2) * sp)) /
          (a ^ 2 - p ^ 2) ^ 2 -
        (4 * (ξ / 2) * B * (sp / sh)) *
          (2 * a * ((a ^ 2 + ξ ^ 2) * sh - 2 * ξ * ch)) / (a ^ 2 + ξ ^ 2) ^ 2) := by ring
  rw [hL, he, one_mul]; field_simp [hsh, hden1, hden2]; ring

/-- Closed-form evaluation of the even-forcing lift-up Galerkin coupling in Appendix I, Eq. `(I5)`:
$-(1/\gamma_m(2k_z)) \langle \varphi_m, \mathcal{C}_{p,2k_z}\phi_{2m'}\rangle$ equals
the negative of `galerkinI5TermPrinted kz m m'` for all $m, m' \ge 1$ and $k_z > 0$. -/
theorem galerkinCoupling_even_eq_i5 {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    {kz : ℝ} (hkz : 0 < kz) :
    -(1 / squireEigenvalue m (2 * kz)) * galerkinCoupling kz m (2 * m') =
      -galerkinI5TermPrinted kz m m' := by
  rw [galerkinI5TermPrinted_eq]
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rw [galerkinCoupling_eq_zero_of_even kz hm_even (even_two_mul m'), mul_zero]
    obtain ⟨k, rfl⟩ := hm_even
    rw [galerkinI5Term_def]
    have hcos : Real.cos (((k + k : ℕ) : ℝ) * Real.pi) = 1 := by
      rw [show (k + k : ℕ) = 2 * k by omega, Real.cos_nat_mul_pi]; simp
    dsimp only; rw [hcos]; norm_num
  · obtain ⟨k, rfl⟩ := hm_odd
    set ξ : ℝ := 2 * kz
    set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / 2
    set p : ℝ := osRoot (2 * m') ξ
    set B : ℝ := osOddCoeff (2 * m') ξ
    have hξ : 0 < ξ := by positivity
    have hsh : Real.sinh ξ ≠ 0 := (Real.sinh_pos_iff.mpr hξ).ne'
    have hden1 : a ^ 2 + ξ ^ 2 ≠ 0 := by positivity
    have hden2 : a ^ 2 - p ^ 2 ≠ 0 := by
      have hne := neg_four_sq_osRoot_add_sq_ne_zero hm' hkz (2 * k + 1)
      have heq : 4 * (a ^ 2 - p ^ 2) = -4 * p ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
        dsimp [a]; ring
      intro h0; rw [h0, mul_zero] at heq; exact hne heq.symm
    have hp_add : p + a ≠ 0 := (add_pos (osRoot_pos (by omega) hξ) (by dsimp [a]; positivity)).ne'
    have hp_sub : p - a ≠ 0 := fun h0 ↦ hden2 (by rw [sub_eq_zero.mp h0, sub_self])
    have hcoup : galerkinCoupling kz (2 * k + 1) (2 * m') =
        (4 * kz * B * (-1 : ℝ) ^ k) *
          (∫ y in (-1 : ℝ)..1, y * Real.cos (a * y) * Real.sin (p * y)) -
        (4 * kz * B * (-1 : ℝ) ^ k * (Real.sin p / Real.sinh ξ)) *
          (∫ y in (-1 : ℝ)..1, y * Real.cos (a * y) * Real.sinh (ξ * y)) := by
      rw [galerkinCoupling_def]
      have hinter : (fun y ↦ squireMode (2 * k + 1) y * (4 * kz * y * osMode (2 * m') ξ y)) =
          fun y ↦ (4 * kz * B * (-1 : ℝ) ^ k) * (y * Real.cos (a * y) * Real.sin (p * y)) -
            (4 * kz * B * (-1 : ℝ) ^ k * (Real.sin p / Real.sinh ξ)) *
              (y * Real.cos (a * y) * Real.sinh (ξ * y)) := by
        ext y; rw [squireMode_odd_eq_cos, osMode_of_even (even_two_mul m')]
        dsimp only [a, p, B, ξ]; ring
      rw [hinter, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcoup, integral_y_mul_cos_mul_sin_odd hp_add hp_sub, integral_y_mul_cos_mul_sinh_odd hξ,
      galerkinI5Term_def]
    have hcos_odd : Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      rw [Real.cos_nat_mul_pi]; simp [pow_add, pow_mul]
    have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsquire : squireEigenvalue (2 * k + 1) ξ = -(a ^ 2 + ξ ^ 2) := by
      rw [squireEigenvalue_def]; dsimp [a, ξ]; ring
    have h16 : 16 * kz ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 = 4 * (a ^ 2 + ξ ^ 2) := by
      dsimp [a, ξ]; ring
    have h4p : -4 * p ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 = 4 * (a ^ 2 - p ^ 2) := by
      dsimp [a]; ring
    have hneg_pi : -((2 * k + 1 : ℕ) : ℝ) * Real.pi = -(2 * a) := by dsimp [a]; ring
    have hpos_pi : 4 * B * ((2 * k + 1 : ℕ) : ℝ) * Real.pi = 4 * B * (2 * a) := by
      dsimp [a]; ring
    have hkz_xi : kz = ξ / 2 := by dsimp [ξ]; ring
    dsimp only
    rw [show 2 * kz = ξ from rfl, hsquire, hcos_odd, h16, h4p, hkz_xi]
    conv_rhs => rw [hneg_pi, hpos_pi]
    exact alg_i5_odd (a := a) (ξ := ξ) (p := p) (B := B) (sp := Real.sin p) (cp := Real.cos p)
      (sh := Real.sinh ξ) (ch := Real.cosh ξ) (e := (-1 : ℝ) ^ k) hsh hden1 hden2 hpow

private lemma sum_Icc_two_mul_of_odd {f : ℕ → ℝ} (hf : ∀ i, Odd i → f i = 0) (N' : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * N'), f i = ∑ m' ∈ Finset.Icc 1 N', f (2 * m') := by
  induction N' with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      ih, hf (2 * k + 1) ⟨k, rfl⟩, add_zero]
    rfl

/-- Exact Eq. `(I5)` representation of the truncated steady Squire response `u_m` for any
antisymmetric Orr--Sommerfeld forcing $d_{\psi,2k_z}^{(2)}$. -/
theorem galerkinUSteady_evenForce_eq_I5 (N' : ℕ) (Re : ℝ) {kz : ℝ} (hkz : 0 < kz)
    {dPsi2kzLap : ℝ → ℝ} (hd : Function.Odd dPsi2kzLap) {m : ℕ} (hm : 1 ≤ m) :
    galerkinUSteady (2 * N') Re kz (galerkinPsiSteady Re kz dPsi2kzLap) m =
      -Re * ∑ m' ∈ Finset.Icc 1 N',
        galerkinPsiSteady Re kz dPsi2kzLap (2 * m') * galerkinI5TermPrinted kz m m' := by
  rw [galerkinUSteady_def]
  have heven_sum :
      ∑ i ∈ Finset.Icc 1 (2 * N'),
        galerkinCoupling kz m i * galerkinPsiSteady Re kz dPsi2kzLap i =
      ∑ m' ∈ Finset.Icc 1 N',
        galerkinCoupling kz m (2 * m') * galerkinPsiSteady Re kz dPsi2kzLap (2 * m') := by
    refine sum_Icc_two_mul_of_odd (fun i hi ↦ ?_) N'
    rw [galerkinPsiSteady_eq_zero_of_odd_index Re kz hd hi, mul_zero]
  rw [heven_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hc := galerkinCoupling_even_eq_i5 hm (Finset.mem_Icc.mp hm').1 hkz
  calc -(Re / squireEigenvalue m (2 * kz)) *
        (galerkinCoupling kz m (2 * m') * galerkinPsiSteady Re kz dPsi2kzLap (2 * m'))
      = Re * galerkinPsiSteady Re kz dPsi2kzLap (2 * m') *
          (-(1 / squireEigenvalue m (2 * kz)) * galerkinCoupling kz m (2 * m')) := by ring
    _ = -Re * (galerkinPsiSteady Re kz dPsi2kzLap (2 * m') * galerkinI5TermPrinted kz m m') := by
        rw [hc]; ring

private lemma mul_cosh_lt_poly_mul_sinh {x : ℝ} (hx : 0 < x) :
    x * Real.cosh x < (1 + x ^ 2 / 3) * Real.sinh x := by
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2 / 3) * Real.sinh t - t * Real.cosh t
  have hsub : ∀ t, 0 < t → 0 < t * Real.cosh t - Real.sinh t := fun t ht ↦ by
    let h : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
    have hmono : StrictMonoOn h (Set.Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) (by fun_prop) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hd : HasDerivAt h (s * Real.sinh s) s :=
        (((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
          (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
      rw [hd.deriv]; exact mul_pos hs.1 (Real.sinh_pos_iff.mpr hs.1)
    simpa [h] using hmono (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
  have hmono : StrictMonoOn g (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 3) (2 / 3 * t) t := by
      simpa using (((hasDerivAt_pow 2 t).div_const 3).const_add (1 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2 / 3) * Real.sinh s)
        (2 / 3 * t * Real.sinh t + (1 + t ^ 2 / 3) * Real.cosh t) t :=
      h1.fun_mul (Real.hasDerivAt_sinh t)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)
    have hd : HasDerivAt g (t / 3 * (t * Real.cosh t - Real.sinh t)) t :=
      (h2.fun_sub h3).congr_deriv (by ring)
    rw [hd.deriv]; exact mul_pos (div_pos ht.1 (by norm_num)) (hsub t ht.1)
  simpa [g] using hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx

/-- Strict positivity of the leading lift-up coupling coefficient `galerkinCoupling kz 1 2`
for every positive spanwise wavenumber $k_z > 0$. -/
theorem galerkinCoupling_m1_m2_pos {kz : ℝ} (hkz : 0 < kz) :
    0 < galerkinCoupling kz 1 2 := by
  have heq := galerkinCoupling_even_eq_i5 (m := 1) (m' := 1) le_rfl le_rfl hkz
  rw [galerkinI5TermPrinted_eq, galerkinI5Term_def] at heq
  set ξ : ℝ := 2 * kz
  set p : ℝ := osRoot 2 ξ
  set B : ℝ := osOddCoeff 2 ξ
  have hξ : 0 < ξ := by positivity
  have hp_mem : p ∈ Set.Ioo Real.pi (Real.pi + Real.pi / 2) := by
    dsimp [p]; rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, osRoot_two_mul_add_two]
    simpa using osOddRoot_mem_Ioo 0 hξ
  have hp_pos : 0 < p := lt_trans Real.pi_pos hp_mem.1
  have hB_pos : 0 < B := osOddCoeff_pos le_rfl (by norm_num) hξ
  have hθ : p - Real.pi ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [hp_mem.1], by linarith [hp_mem.2]⟩
  have hsin_neg : Real.sin p < 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))
    have hrel : Real.sin p = -Real.sin (p - Real.pi) := by
      rw [← Real.sin_add_pi (p - Real.pi)]; ring_nf
    linarith
  have hcos_neg : Real.cos p < 0 := by
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrel : Real.cos p = -Real.cos (p - Real.pi) := by
      rw [← Real.cos_add_pi (p - Real.pi)]; ring_nf
    linarith
  have hdenom2_neg : -4 * p ^ 2 + Real.pi ^ 2 < 0 := by nlinarith [Real.pi_pos, hp_mem.1]
  have hpoly_pos : 0 < 16 * kz ^ 2 + Real.pi ^ 2 - 16 * kz * (Real.cosh ξ / Real.sinh ξ) := by
    have hcoth : ξ * (Real.cosh ξ / Real.sinh ξ) < 1 + ξ ^ 2 / 3 := by
      rw [← mul_div_assoc, div_lt_iff₀ (Real.sinh_pos_iff.mpr hξ)]
      exact mul_cosh_lt_poly_mul_sinh hξ
    have hpi_sq : (8 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h16 : 16 * kz * (Real.cosh ξ / Real.sinh ξ) = 8 * (ξ * (Real.cosh ξ / Real.sinh ξ)) := by
      dsimp [ξ]; ring
    have hkz_sq : 16 * kz ^ 2 = 4 * ξ ^ 2 := by dsimp [ξ]; ring
    nlinarith [sq_pos_of_pos hξ]
  have hterm1_neg :
      (4 * B * Real.sin p / (16 * kz ^ 2 + Real.pi ^ 2) ^ 2) *
          (-Real.pi * (-1 + -1) * (16 * kz ^ 2 + Real.pi ^ 2 -
            16 * kz * (Real.cosh ξ / Real.sinh ξ))) < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hsin_neg) (by positivity))
      (mul_pos (by nlinarith [Real.pi_pos]) hpoly_pos)
  have hterm2_neg :
      (1 / (-4 * p ^ 2 + Real.pi ^ 2) ^ 2) *
          (4 * B * Real.pi * (-1 + -1) *
            (-8 * p * Real.cos p + (-4 * p ^ 2 + Real.pi ^ 2) * Real.sin p)) < 0 := by
    have hcoeff : 4 * B * Real.pi * (-1 + (-1 : ℝ)) < 0 := by nlinarith [Real.pi_pos]
    have hbrack : 0 < -8 * p * Real.cos p + (-4 * p ^ 2 + Real.pi ^ 2) * Real.sin p := by
      nlinarith [mul_pos_of_neg_of_neg hdenom2_neg hsin_neg]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr (sq_pos_of_ne_zero hdenom2_neg.ne))
      (mul_neg_of_neg_of_pos hcoeff hbrack)
  have hpre_pos : 0 < -(1 / squireEigenvalue 1 (2 * kz)) * galerkinCoupling kz 1 2 := by
    dsimp only at heq
    simp only [Nat.cast_one, one_pow, one_mul, mul_one, Real.cos_pi] at heq
    rw [heq]
    have hfac_pos : 0 < 8 * kz / (16 * kz ^ 2 + Real.pi ^ 2) := by positivity
    nlinarith [add_neg hterm1_neg hterm2_neg]
  exact pos_of_mul_pos_right hpre_pos
    (neg_pos.mpr (one_div_neg.mpr (squireEigenvalue_two_mul_neg (m := 1) le_rfl kz))).le

/-- Nonvanishing of the leading lift-up coupling coefficient `galerkinCoupling kz 1 2`
for $k_z > 0$. -/
theorem galerkinCoupling_m1_m2_ne_zero {kz : ℝ} (hkz : 0 < kz) :
    galerkinCoupling kz 1 2 ≠ 0 :=
  (galerkinCoupling_m1_m2_pos hkz).ne'

/-! ### Section 3: Appendix I Gain Comparison, Erratum Counterexample, and Crossover -/

/-- Symmetric-input Galerkin mode-gain estimate
$A_1(2k_z) / (\lambda_1(2k_z) \gamma_2(2k_z))$ from Appendix I. -/
def galerkinSymModeGain (kz : ℝ) : ℝ :=
  osEvenCoeff 1 (2 * kz) / (osEigenvalue 1 (2 * kz) * squireEigenvalue 2 (2 * kz))

/-- Definitional unfolding of `galerkinSymModeGain`. -/
lemma galerkinSymModeGain_def (kz : ℝ) :
    galerkinSymModeGain kz =
      osEvenCoeff 1 (2 * kz) / (osEigenvalue 1 (2 * kz) * squireEigenvalue 2 (2 * kz)) := rfl

/-- Antisymmetric-input Galerkin mode-gain estimate
$B_2(2k_z) / (\lambda_2(2k_z) \gamma_1(2k_z))$ from Appendix I. -/
def galerkinAntiModeGain (kz : ℝ) : ℝ :=
  osOddCoeff 2 (2 * kz) / (osEigenvalue 2 (2 * kz) * squireEigenvalue 1 (2 * kz))

/-- Definitional unfolding of `galerkinAntiModeGain`. -/
lemma galerkinAntiModeGain_def (kz : ℝ) :
    galerkinAntiModeGain kz =
      osOddCoeff 2 (2 * kz) / (osEigenvalue 2 (2 * kz) * squireEigenvalue 1 (2 * kz)) := rfl

/-- Strict positivity of `galerkinSymModeGain kz` for $k_z > 0$. -/
theorem galerkinSymModeGain_pos {kz : ℝ} (hkz : 0 < kz) :
    0 < galerkinSymModeGain kz := by
  rw [galerkinSymModeGain_def]
  exact div_pos (osEvenCoeff_pos (m := 1) odd_one (by positivity))
    (mul_pos_of_neg_of_neg (osEigenvalue_two_mul_neg (m := 1) le_rfl hkz)
      (squireEigenvalue_two_mul_neg (m := 2) (by norm_num) kz))

/-- Strict positivity of `galerkinAntiModeGain kz` for $k_z > 0$. -/
theorem galerkinAntiModeGain_pos {kz : ℝ} (hkz : 0 < kz) :
    0 < galerkinAntiModeGain kz := by
  rw [galerkinAntiModeGain_def]
  exact div_pos (osOddCoeff_pos (m := 2) le_rfl (by norm_num) (by positivity))
    (mul_pos_of_neg_of_neg (osEigenvalue_two_mul_neg (m := 2) (by norm_num) hkz)
      (squireEigenvalue_two_mul_neg (m := 1) le_rfl kz))

private lemma galerkinSymModeGain_inv_sq {kz : ℝ} (hkz : 0 < kz) :
    (galerkinSymModeGain kz)⁻¹ ^ 2 =
      (osRoot 1 (2 * kz) ^ 2 + (2 * kz) ^ 2) ^ 3 * (Real.pi ^ 2 + (2 * kz) ^ 2) ^ 2 *
        (1 + Real.sin (2 * osRoot 1 (2 * kz)) / (2 * osRoot 1 (2 * kz))) := by
  rw [galerkinSymModeGain_def, inv_div, div_pow, mul_pow,
    osEvenCoeff_of_odd odd_one, osEvenNormConst_sq (osRoot_pos le_rfl (by positivity))]
  have hlam : osEigenvalue 1 (2 * kz) ^ 2 = (osRoot 1 (2 * kz) ^ 2 + (2 * kz) ^ 2) ^ 2 := by
    rw [osEigenvalue_def]; ring
  have hgam : squireEigenvalue 2 (2 * kz) ^ 2 = (Real.pi ^ 2 + (2 * kz) ^ 2) ^ 2 := by
    rw [squireEigenvalue_def]; norm_num; ring
  rw [hlam, hgam, div_inv_eq_mul]; ring

private lemma galerkinAntiModeGain_inv_sq {kz : ℝ} (hkz : 0 < kz) :
    (galerkinAntiModeGain kz)⁻¹ ^ 2 =
      (osRoot 2 (2 * kz) ^ 2 + (2 * kz) ^ 2) ^ 3 * (Real.pi ^ 2 / 4 + (2 * kz) ^ 2) ^ 2 *
        (1 - Real.sin (2 * osRoot 2 (2 * kz)) / (2 * osRoot 2 (2 * kz))) := by
  rw [galerkinAntiModeGain_def, inv_div, div_pow, mul_pow,
    osOddCoeff_of_even le_rfl (by norm_num),
    osOddNormConst_sq (osRoot_pos (by norm_num) (by positivity))]
  have hlam : osEigenvalue 2 (2 * kz) ^ 2 = (osRoot 2 (2 * kz) ^ 2 + (2 * kz) ^ 2) ^ 2 := by
    rw [osEigenvalue_def]; ring
  have hgam : squireEigenvalue 1 (2 * kz) ^ 2 = (Real.pi ^ 2 / 4 + (2 * kz) ^ 2) ^ 2 := by
    rw [squireEigenvalue_def]; norm_num; ring
  rw [hlam, hgam, div_inv_eq_mul]; ring

private lemma lt_of_inv_sq_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y⁻¹ ^ 2 < x⁻¹ ^ 2) :
    x < y :=
  (inv_lt_inv₀ hy hx).mp (by nlinarith [inv_pos.mpr hx, inv_pos.mpr hy])

private lemma tanh_two_gt : (15 : ℝ) / 17 < Real.tanh 2 := by
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp2 : 4 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hE : 16 < Real.exp 2 ^ 2 := by nlinarith
  have htanh : Real.tanh 2 = 1 - 2 / (Real.exp 2 ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    field_simp [hpos.ne']; ring
  rw [htanh]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < (17 : ℝ))
    (by linarith : (17 : ℝ) < Real.exp 2 ^ 2 + 1)]

private lemma osEvenRoot_zero_ivt {kz a b : ℝ} (hkz : 0 < kz) (hab : a ≤ b)
    (ha : Real.pi / 2 ≤ a) (hb : b ≤ Real.pi)
    (hFa : 0 < a * Real.sin a + kz * Real.tanh kz * Real.cos a)
    (hFb : b * Real.sin b + kz * Real.tanh kz * Real.cos b < 0) :
    osEvenRoot 0 kz ∈ Set.Ioo a b := by
  let F : ℝ → ℝ := fun p ↦ p * Real.sin p + kz * Real.tanh kz * Real.cos p
  obtain ⟨p, hpIcc, hpF⟩ :=
    intermediate_value_Icc' hab (by fun_prop : ContinuousOn F (Set.Icc a b)) ⟨hFb.le, hFa.le⟩
  have hpIoo : p ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hpIcc.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hpIcc.2 (fun h ↦ by subst h; linarith)⟩
  have hmem : p ∈ Set.Ioo ((0 : ℕ) * Real.pi + Real.pi / 2) (((0 : ℕ) + 1) * Real.pi) := by
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨lt_of_le_of_lt ha hpIoo.1, lt_of_lt_of_le hpIoo.2 hb⟩
  have hcos : Real.cos p ≠ 0 := by
    have h0 : p ∈ Set.Ioo (Real.pi / 2) Real.pi := by simpa using hmem
    have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi - p)
      ⟨by linarith [h0.2, Real.pi_pos], by linarith [h0.1]⟩
    rw [Real.cos_pi_sub] at hc; linarith
  have htan : p * Real.tan p = -kz * Real.tanh kz := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; dsimp [F] at hpF; linarith
  rw [osEvenRoot_eq_of_mem_Ioo (n := 0) hkz hmem htan]
  exact hpIoo

private lemma osEvenRoot_zero_two_lt : osEvenRoot 0 2 < 5 * Real.pi / 6 := by
  have hsqrt : (17 : ℝ) / 10 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hFa : 0 < (Real.pi / 2) * Real.sin (Real.pi / 2) +
      2 * Real.tanh 2 * Real.cos (Real.pi / 2) := by
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero]
    exact half_pos Real.pi_pos
  have hFb : (5 * Real.pi / 6) * Real.sin (5 * Real.pi / 6) +
      2 * Real.tanh 2 * Real.cos (5 * Real.pi / 6) < 0 := by
    have hsin : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    have hcos : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]; ring
    rw [hsin, hcos]
    have hc3 : 3 < 2 * Real.tanh 2 * Real.sqrt 3 := by nlinarith [tanh_two_gt]
    nlinarith [Real.pi_lt_d2]
  exact (osEvenRoot_zero_ivt (kz := 2) (by norm_num) (by linarith [Real.pi_pos])
    le_rfl (by linarith [Real.pi_pos]) hFa hFb).2

private lemma osOddRoot_zero_two_gt : 4 * Real.pi / 3 < osOddRoot 0 2 := by
  let a : ℝ := 4 * Real.pi / 3
  let b : ℝ := Real.pi + Real.pi / 2
  let F : ℝ → ℝ := fun p ↦ -(p * Real.cos p * Real.sinh 2 - 2 * Real.sin p * Real.cosh 2)
  have hch_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
  have hFa : 0 < F a := by
    have hsqrt : Real.sqrt 3 < (174 : ℝ) / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsin : Real.sin a = -Real.sqrt 3 / 2 := by
      rw [show a = Real.pi / 3 + Real.pi by dsimp [a]; ring, Real.sin_add_pi,
        Real.sin_pi_div_three]; ring
    have hcos : Real.cos a = -1 / 2 := by
      rw [show a = Real.pi / 3 + Real.pi by dsimp [a]; ring, Real.cos_add_pi,
        Real.cos_pi_div_three]; ring
    have hsh : Real.sinh 2 = Real.tanh 2 * Real.cosh 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch_pos.ne']
    have hF_eq : F a = Real.cosh 2 * (a / 2 * Real.tanh 2 - Real.sqrt 3) := by
      dsimp [F]; rw [hsin, hcos, hsh]; ring
    have ha_lo : 2 * 3.14 / 3 < a / 2 := by dsimp [a]; linarith [Real.pi_gt_d2]
    rw [hF_eq]; exact mul_pos hch_pos (by nlinarith [tanh_two_gt])
  have hFb : F b < 0 := by
    have hsin : Real.sin b = -1 := by
      dsimp [b]; rw [add_comm, Real.sin_add_pi, Real.sin_pi_div_two]
    have hcos : Real.cos b = 0 := by
      dsimp [b]; rw [add_comm, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    dsimp [F]; rw [hsin, hcos]; linarith
  obtain ⟨p, hpIcc, hpF⟩ := intermediate_value_Icc' (by dsimp [a, b]; linarith [Real.pi_pos])
    (by fun_prop : ContinuousOn F (Set.Icc a b)) ⟨hFb.le, hFa.le⟩
  have hpIoo : p ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hpIcc.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hpIcc.2 (fun h ↦ by subst h; linarith)⟩
  have hmem : p ∈ Set.Ioo (((0 : ℕ) + 1) * Real.pi) (((0 : ℕ) + 1) * Real.pi + Real.pi / 2) :=
    ⟨by simpa using lt_trans (by dsimp [a]; linarith [Real.pi_pos]) hpIoo.1,
      by simpa [b] using hpIoo.2⟩
  have heq : p * Real.cos p * Real.sinh 2 - 2 * Real.sin p * Real.cosh 2 = 0 := by
    dsimp [F] at hpF; linarith
  rw [osOddRoot_eq_of_mem_Ioo (n := 0) (by norm_num) hmem heq]
  exact hpIoo.1

/-- Appendix I erratum counterexample (`arXiv:2602.09137v3`, lines 2831--2835): at $k_z = 1$
($2k_z = 2 > 0.9$), the antisymmetric gain estimate is strictly smaller than the symmetric gain
estimate, opposite to the printed inequality direction. -/
theorem erratum_galerkin_gain_ineq_reversed_at_one :
    galerkinAntiModeGain 1 < galerkinSymModeGain 1 := by
  refine lt_of_inv_sq_lt (galerkinAntiModeGain_pos one_pos) (galerkinSymModeGain_pos one_pos) ?_
  rw [galerkinSymModeGain_inv_sq one_pos, galerkinAntiModeGain_inv_sq one_pos]
  norm_num only [mul_one]
  set p1 := osRoot 1 2
  set p2 := osRoot 2 2
  have hp1_mem : p1 ∈ Set.Ioo (Real.pi / 2) Real.pi := by
    have h := osRoot_mem_Ioo (m := 1) le_rfl (kz := 2) (by norm_num)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hp1_ub : p1 < 5 * Real.pi / 6 := by
    dsimp [p1]; rw [show osRoot 1 2 = osEvenRoot 0 2 from osRoot_two_mul_add_one 0 2]
    exact osEvenRoot_zero_two_lt
  have hp2_lb : 4 * Real.pi / 3 < p2 := by
    dsimp [p2]; rw [show osRoot 2 2 = osOddRoot 0 2 from osRoot_two_mul_add_two 0 2]
    exact osOddRoot_zero_two_gt
  have hsin1_nonpos : Real.sin (2 * p1) ≤ 0 := by
    have hs := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp1_mem.1] : 0 < 2 * p1 - Real.pi)
      (by linarith [hp1_mem.2] : 2 * p1 - Real.pi < Real.pi)).le
    have hrel : Real.sin (2 * p1) = -Real.sin (2 * p1 - Real.pi) := by
      rw [← Real.sin_add_pi (2 * p1 - Real.pi)]; ring_nf
    linarith
  have hnorm1_le : 1 + Real.sin (2 * p1) / (2 * p1) ≤ 1 := by
    have hpos : 0 ≤ 2 * p1 := by linarith [hp1_mem.1, Real.pi_pos]
    linarith [div_nonpos_of_nonpos_of_nonneg hsin1_nonpos hpos]
  have hnorm2_ge : (7 : ℝ) / 8 ≤ 1 - Real.sin (2 * p2) / (2 * p2) := by
    have hp2_8 : (8 : ℝ) < 2 * p2 := by linarith [Real.pi_gt_d2]
    have hdiv : Real.sin (2 * p2) / (2 * p2) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith [Real.sin_le_one (2 * p2)]
    linarith
  have hp1_pos : 0 < p1 := lt_trans (half_pos Real.pi_pos) hp1_mem.1
  have hp2_pos : 0 < p2 := lt_trans (by positivity) hp2_lb
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hsym_ub :
      (p1 ^ 2 + 2 ^ 2) ^ 3 * (Real.pi ^ 2 + 2 ^ 2) ^ 2 * (1 + Real.sin (2 * p1) / (2 * p1)) ≤
        ((5 * (3.15 : ℝ) / 6) ^ 2 + 4) ^ 3 * ((3.15 : ℝ) ^ 2 + 4) ^ 2 := by
    have hA : (p1 ^ 2 + 2 ^ 2) ^ 3 ≤ ((5 * (3.15 : ℝ) / 6) ^ 2 + 4) ^ 3 := by
      have hp1' : p1 ≤ 5 * (3.15 : ℝ) / 6 := by linarith
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
    have hB : (Real.pi ^ 2 + 2 ^ 2) ^ 2 ≤ ((3.15 : ℝ) ^ 2 + 4) ^ 2 := by
      have hpi' : Real.pi ≤ 3.15 := hpi_hi.le
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
    calc _ ≤ (p1 ^ 2 + 2 ^ 2) ^ 3 * (Real.pi ^ 2 + 2 ^ 2) ^ 2 * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have hanti_lb :
      ((4 * (3.14 : ℝ) / 3) ^ 2 + 4) ^ 3 * ((3.14 : ℝ) ^ 2 / 4 + 4) ^ 2 * (7 / 8) ≤
        (p2 ^ 2 + 2 ^ 2) ^ 3 * (Real.pi ^ 2 / 4 + 2 ^ 2) ^ 2 *
          (1 - Real.sin (2 * p2) / (2 * p2)) := by
    have hA : ((4 * (3.14 : ℝ) / 3) ^ 2 + 4) ^ 3 ≤ (p2 ^ 2 + 2 ^ 2) ^ 3 := by
      have hp2' : 4 * (3.14 : ℝ) / 3 ≤ p2 := by linarith
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
    have hB : ((3.14 : ℝ) ^ 2 / 4 + 4) ^ 2 ≤ (Real.pi ^ 2 / 4 + 2 ^ 2) ^ 2 := by
      have hpi' : (3.14 : ℝ) ≤ Real.pi := hpi_lo.le
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
    gcongr
  have hnum : ((5 * (3.15 : ℝ) / 6) ^ 2 + 4) ^ 3 * ((3.15 : ℝ) ^ 2 + 4) ^ 2 <
      ((4 * (3.14 : ℝ) / 3) ^ 2 + 4) ^ 3 * ((3.14 : ℝ) ^ 2 / 4 + 4) ^ 2 * (7 / 8) := by
    norm_num
  linarith

private lemma id_lt_tan_on_Ioo {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    x < Real.tan x := by
  let g : ℝ → ℝ := fun t ↦ Real.tan t - t
  have hcos_ne : ∀ t ∈ Set.Icc 0 x, Real.cos t ≠ 0 := fun t ht ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hxpi⟩).ne'
  have hcont : ContinuousOn g (Set.Icc 0 x) := by
    have hfun : g = fun t ↦ Real.sin t / Real.cos t - t :=
      funext fun t ↦ by dsimp [g]; rw [Real.tan_eq_sin_div_cos]
    rw [hfun]
    exact (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn hcos_ne).sub
      continuousOn_id
  have hmono : StrictMonoOn g (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hct_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_trans ht.2 hxpi⟩
    have hct_lt : Real.cos t < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one t) fun heq ↦ ?_
      have hsq := Real.sin_sq_add_cos_sq t
      rw [heq, one_pow] at hsq
      have hs0 : Real.sin t = 0 := sq_eq_zero_iff.mp (by linarith)
      have hs_pos := Real.sin_pos_of_pos_of_lt_pi ht.1
        (lt_trans ht.2 (lt_trans hxpi (half_lt_self Real.pi_pos)))
      linarith
    have hd : HasDerivAt g (1 / Real.cos t ^ 2 - 1) t :=
      ((Real.hasDerivAt_tan hct_pos.ne').fun_sub (hasDerivAt_id' t)).congr_deriv (by simp)
    rw [hd.deriv, sub_pos, one_lt_div (sq_pos_of_pos hct_pos)]
    nlinarith
  simpa [g] using hmono (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0

private lemma osEvenRoot_zero_fifth_gt : Real.pi - 1 / 10 < osEvenRoot 0 (1 / 5) := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h10_lt : (1 : ℝ) / 10 < Real.pi / 2 := by linarith
  have htan : (1 : ℝ) / 10 < Real.tan (1 / 10) := id_lt_tan_on_Ioo (by norm_num) h10_lt
  have hcos10 : 0 < Real.cos (1 / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h10_lt⟩
  have hsin10 : 0 < Real.sin (1 / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have htanh_lt : Real.tanh (1 / 5) < 1 := by
    have h1 := Real.one_sub_tanh (1 / 5 : ℝ)
    linarith [div_pos (Real.exp_pos (-(1 / 5 : ℝ))) (Real.cosh_pos (1 / 5 : ℝ))]
  have hc_lt : (1 / 5 : ℝ) * Real.tanh (1 / 5) < 1 / 5 := by linarith
  have hFa : 0 < (Real.pi - 1 / 10) * Real.sin (Real.pi - 1 / 10) +
      (1 / 5 : ℝ) * Real.tanh (1 / 5) * Real.cos (Real.pi - 1 / 10) := by
    rw [Real.sin_pi_sub, Real.cos_pi_sub]
    have hmul : 1 / 10 * Real.cos (1 / 10) < Real.sin (1 / 10) := by
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos10] at htan; exact htan
    have h1 : (1 / 5 : ℝ) * Real.tanh (1 / 5) * Real.cos (1 / 10) <
        (1 / 5 : ℝ) * Real.cos (1 / 10) := mul_lt_mul_of_pos_right hc_lt hcos10
    have h2 : (1 / 5 : ℝ) * Real.cos (1 / 10) <
        (Real.pi - 1 / 10) * (1 / 10 * Real.cos (1 / 10)) := by nlinarith
    have h3 : (Real.pi - 1 / 10) * (1 / 10 * Real.cos (1 / 10)) <
        (Real.pi - 1 / 10) * Real.sin (1 / 10) :=
      mul_lt_mul_of_pos_left hmul (by linarith)
    linarith
  have hFb :
      Real.pi * Real.sin Real.pi + (1 / 5 : ℝ) * Real.tanh (1 / 5) * Real.cos Real.pi < 0 := by
    rw [Real.sin_pi, Real.cos_pi]
    have htanh_pos : 0 < Real.tanh (1 / 5) :=
      Real.tanh_strictMono.lt_iff_lt.2 (by norm_num : (0 : ℝ) < 1 / 5) |>.trans_le' (by simp)
    linarith
  exact (osEvenRoot_zero_ivt (kz := 1 / 5) (by norm_num) (by norm_num)
    (by linarith) le_rfl hFa hFb).1

/-- Below the Appendix I crossover ($k_z = 1/10$, $2k_z = 0.2 < 0.9$), the antisymmetric
mode-gain estimate strictly exceeds the symmetric mode-gain estimate. -/
theorem galerkin_gain_antisymmetric_gt_at_tenth :
    galerkinSymModeGain (1 / 10) < galerkinAntiModeGain (1 / 10) := by
  refine lt_of_inv_sq_lt (galerkinSymModeGain_pos (by norm_num))
    (galerkinAntiModeGain_pos (by norm_num)) ?_
  rw [galerkinSymModeGain_inv_sq (by norm_num), galerkinAntiModeGain_inv_sq (by norm_num)]
  norm_num only
  set p1 := osRoot 1 (1 / 5)
  set p2 := osRoot 2 (1 / 5)
  have hp1_mem : p1 ∈ Set.Ioo (Real.pi / 2) Real.pi := by
    have h := osRoot_mem_Ioo (m := 1) le_rfl (kz := 1 / 5) (by norm_num)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hp1_lb : Real.pi - 1 / 10 < p1 := by
    dsimp [p1]; rw [show osRoot 1 (1 / 5) = osEvenRoot 0 (1 / 5) from osRoot_two_mul_add_one 0 _]
    exact osEvenRoot_zero_fifth_gt
  have hp2_mem : p2 ∈ Set.Ioo Real.pi (Real.pi + Real.pi / 2) := by
    dsimp [p2]; rw [show osRoot 2 (1 / 5) = osOddRoot 0 (1 / 5) from osRoot_two_mul_add_two 0 _]
    simpa using osOddRoot_mem_Ioo 0 (kz := 1 / 5) (by norm_num)
  have hsin2_pos : 0 < Real.sin (2 * p2) := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith [hp2_mem.1] : 0 < 2 * p2 - 2 * Real.pi)
      (by linarith [hp2_mem.2] : 2 * p2 - 2 * Real.pi < Real.pi)
    have hrel : Real.sin (2 * p2) = Real.sin (2 * p2 - 2 * Real.pi) := by
      calc Real.sin (2 * p2) = Real.sin ((2 * p2 - 2 * Real.pi) + (2 : ℕ) * Real.pi) := by
            push_cast; ring_nf
        _ = Real.sin (2 * p2 - 2 * Real.pi) := by simp
    linarith
  have hnorm2_le : 1 - Real.sin (2 * p2) / (2 * p2) ≤ 1 := by
    have hp2_pos : 0 < p2 := lt_trans Real.pi_pos hp2_mem.1
    linarith [div_nonneg hsin2_pos.le (by positivity : 0 ≤ 2 * p2)]
  have hsin1_gt : -(1 / 5 : ℝ) < Real.sin (2 * p1) := by
    have hθ_pos : 0 < 2 * Real.pi - 2 * p1 := by linarith [hp1_mem.2]
    have hsin_lt : Real.sin (2 * Real.pi - 2 * p1) < 2 * Real.pi - 2 * p1 := Real.sin_lt hθ_pos
    have hrel : Real.sin (2 * p1) = -Real.sin (2 * Real.pi - 2 * p1) := by
      calc Real.sin (2 * p1) = Real.sin (-(2 * Real.pi - 2 * p1) + (2 : ℕ) * Real.pi) := by
            push_cast; ring_nf
        _ = -Real.sin (2 * Real.pi - 2 * p1) := by rw [Real.sin_add_nat_mul_pi]; simp
    linarith [hp1_lb]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hnorm1_ge : (29 : ℝ) / 30 ≤ 1 + Real.sin (2 * p1) / (2 * p1) := by
    have hp1_gt : (3 : ℝ) < p1 := by linarith
    have hdiv : -(1 / 30 : ℝ) ≤ Real.sin (2 * p1) / (2 * p1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hanti_ub :
      (p2 ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 3 * (Real.pi ^ 2 / 4 + (1 / 5 : ℝ) ^ 2) ^ 2 *
          (1 - Real.sin (2 * p2) / (2 * p2)) ≤
        ((3 * (3.15 : ℝ) / 2) ^ 2 + 1 / 25) ^ 3 * ((3.15 : ℝ) ^ 2 / 4 + 1 / 25) ^ 2 := by
    have hp2_pos : 0 < p2 := lt_trans Real.pi_pos hp2_mem.1
    have hA : (p2 ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 3 ≤ ((3 * (3.15 : ℝ) / 2) ^ 2 + 1 / 25) ^ 3 := by
      have hp2' : p2 ≤ 3 * (3.15 : ℝ) / 2 := by linarith [hp2_mem.2]
      rw [show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num]; gcongr
    have hB : (Real.pi ^ 2 / 4 + (1 / 5 : ℝ) ^ 2) ^ 2 ≤ ((3.15 : ℝ) ^ 2 / 4 + 1 / 25) ^ 2 := by
      have hpi' : Real.pi ≤ 3.15 := hpi_hi.le
      rw [show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num]; gcongr
    calc _ ≤ (p2 ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 3 * (Real.pi ^ 2 / 4 + (1 / 5 : ℝ) ^ 2) ^ 2 * 1 := by
          gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have hsym_lb :
      ((3.14 - 1 / 10 : ℝ) ^ 2 + 1 / 25) ^ 3 * ((3.14 : ℝ) ^ 2 + 1 / 25) ^ 2 * (29 / 30) ≤
        (p1 ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 3 * (Real.pi ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 2 *
          (1 + Real.sin (2 * p1) / (2 * p1)) := by
    have hA : ((3.14 - 1 / 10 : ℝ) ^ 2 + 1 / 25) ^ 3 ≤ (p1 ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 3 := by
      have hp1' : 3.14 - 1 / 10 ≤ p1 := by linarith
      rw [show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num]; gcongr
    have hB : ((3.14 : ℝ) ^ 2 + 1 / 25) ^ 2 ≤ (Real.pi ^ 2 + (1 / 5 : ℝ) ^ 2) ^ 2 := by
      have hpi' : (3.14 : ℝ) ≤ Real.pi := hpi_lo.le
      rw [show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num]; gcongr
    gcongr
  have hnum :
      ((3 * (3.15 : ℝ) / 2) ^ 2 + 1 / 25) ^ 3 * ((3.15 : ℝ) ^ 2 / 4 + 1 / 25) ^ 2 <
      ((3.14 - 1 / 10 : ℝ) ^ 2 + 1 / 25) ^ 3 * ((3.14 : ℝ) ^ 2 + 1 / 25) ^ 2 * (29 / 30) := by
    norm_num
  linarith

end Papers.arxiv_2602_09137

end
