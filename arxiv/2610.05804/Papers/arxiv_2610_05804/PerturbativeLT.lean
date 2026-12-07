module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_05804.Characteristics

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# First-Order Perturbative Laplace Transform and Single-Ancestor Rescaling

This module formalizes the first-order small-mutation-rate ($\theta \to 0^+$) perturbation expansion
of the multi-type branching diffusion Laplace transform, its single-founder and single-ancestor
conditional survival limits, and the rescaled Laplace-space decomposition for Conrad J. Burden,
*Multi-type branching diffusions with small mutation rates* (`arXiv:2610.05804`), under standard
Lean axioms.

## Main declarations

* `zetaZero`, `exactBranchingLT_zero_gamma_eq_zetaZero`:
  unperturbed multi-type Laplace transform $\zeta^{(0)}(t, \bm{\phi})$.
* `driftGap`, `phiZero`, `xiZero`,
  `phiOne`: drift-shift kernel, unperturbed characteristic maps $\bm{\phi}^{(0)}$
  and $\bm{\xi}^{(0)}$ with mutual inverse and partial derivative identities, and forward
  first-order perturbation $\bm{\phi}^{(1)}$ solving the linearized inhomogeneous ODE.
* `xiOne`, `xiOneClosedForm`,
  `xiOne_eq_xiOneClosedForm`: nonsingular integral and closed-form
  rational-logarithmic formulas for $\bm{\xi}^{(1)}(t, \bm{\phi})$.
* `isBigO_backwardCharInit_sub_firstOrder`,
  `isBigO_exactBranchingLT_sub_firstOrder`,
  `isBigO_exactBranchingLT_sub_xiOneClosedForm`: $\mathcal{O}(\theta^2)$
  perturbation expansions of $\bm{\psi}(0; t, \bm{\phi})$ and $\zeta(t, \bm{\phi}; \mathbf{x}_0)$.
* `zetaOneAncestorExact`, `tendsto_zetaOneAncestorExact`,
  `isBigO_zetaOneAncestorExact_sub_firstOrder`: single-ancestor conditional
  survival Laplace transform, exact $x_0 \to 0^+$ limit, and $\mathcal{O}(\theta^2)$ expansion.
* `tildeFOne`, `tildeT1`, `tildeT2`,
  `tildeT3`, `tildeT3_eq_partialFractions`,
  `tildeFOne_eq_parts`: rescaled $\tilde{F}^{(1)}(\mathbf{s})$ and its
  decomposition into $\tilde{T}_1$, $\tilde{T}_2$, and $\tilde{T}_3$.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 4.1 (Lemma 1, lines 373–430): `zetaZero`,
  `xiOneClosedForm`, `isBigO_exactBranchingLT_sub_firstOrder`,
  `isBigO_exactBranchingLT_sub_xiOneClosedForm`,
  `isBigO_exactBranchingLT_single_sub_firstOrder`,
  `zetaOneAncestorExact`, `tendsto_zetaOneAncestorExact`,
  `isBigO_zetaOneAncestorExact_sub_firstOrder`.
* Appendix B (lines 737–866): `driftGap`, `phiZero`,
  `xiZero`, `coordPartial_phiZero`, `phiOne`,
  `hasDerivAt_phiOne`, `xiOne`,
  `xiOne_eq_xiOneClosedForm`,
  `isBigO_backwardCharInit_sub_firstOrder`.
* Appendix C (Eq. (37),
  lines 876–916): `tildeFOne`, `tildeT1`,
  `tildeT2`, `tildeT3`,
  `tildeT3_eq_partialFractions`, `tildeFOne_eq_parts`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter intervalIntegral MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_05804

open ProbabilityTheory

/-! ## Section 1: Unperturbed & First-Order Characteristic Perturbation Functions -/

section PerturbationFunctions

/-- Unperturbed multi-type Laplace transform. -/
noncomputable def zetaZero {d : ℕ} (α t : ℝ) (φ x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, zetaOneAllele α (x₀ j) t (φ j)

/-- Definitional expansion of `zetaZero`. -/
theorem zetaZero_def {d : ℕ} (α t : ℝ) (φ x₀ : EuclideanSpace ℝ (Fin d)) :
    zetaZero α t φ x₀ = ∏ j : Fin d, zetaOneAllele α (x₀ j) t (φ j) := by rfl

/-- Bridge identifying `exactBranchingLT α 0 t φ x₀` with `zetaZero α t φ x₀`. -/
theorem exactBranchingLT_zero_gamma_eq_zetaZero {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 ≤ φ j) (x₀ : EuclideanSpace ℝ (Fin d)) :
    exactBranchingLT α 0 t φ x₀ = zetaZero α t φ x₀ := by
  rw [exactBranchingLT_zero_gamma α ht hφ x₀, zetaZero_def]

/-- Smooth drift-shift kernel $(e^{-\alpha \tau} - e^{-\alpha t}) / (2\alpha)$ (with $\alpha = 0$
value $(t - \tau) / 2$; Appendix B, lines 818–825). -/
noncomputable def driftGap (α τ t : ℝ) : ℝ :=
  if α = 0 then (t - τ) / 2 else (Real.exp (-α * τ) - Real.exp (-α * t)) / (2 * α)

/-- Definitional expansion of `driftGap`. -/
theorem driftGap_def (α τ t : ℝ) : driftGap α τ t =
    if α = 0 then (t - τ) / 2 else (Real.exp (-α * τ) - Real.exp (-α * t)) / (2 * α) := by rfl

@[simp, grind =] theorem driftGap_zero_alpha (τ t : ℝ) : driftGap 0 τ t = (t - τ) / 2 := by
  simp [driftGap_def]

/-- Evaluation of `driftGap` when `α ≠ 0`. -/
theorem driftGap_of_ne_zero {α : ℝ} (hα : α ≠ 0) (τ t : ℝ) :
    driftGap α τ t = (Real.exp (-α * τ) - Real.exp (-α * t)) / (2 * α) := by simp [driftGap_def, hα]

@[simp, grind =] theorem driftGap_self (α t : ℝ) : driftGap α t t = 0 := by
  by_cases hα : α = 0 <;> simp [driftGap_def, hα]

/-- Everywhere-valid identity `driftGap α 0 t = exp (-α * t) * fellerBeta α t`. -/
theorem driftGap_zero_left_eq_mul_fellerBeta (α t : ℝ) :
    driftGap α 0 t = Real.exp (-α * t) * fellerBeta α t := by
  by_cases hα : α = 0
  · subst hα; simp [driftGap_zero_alpha, fellerBeta_zero]
  · rw [driftGap_of_ne_zero hα, fellerBeta_of_ne_zero hα]
    have hexp : Real.exp (-α * t) * (Real.exp (α * t) - 1) = 1 - Real.exp (-α * t) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
    rw [mul_div_assoc', hexp]; simp

/-- For `0 < t`, `driftGap α 0 t = (fellerMu α t)⁻¹`. -/
theorem driftGap_zero_left (α : ℝ) {t : ℝ} (ht : 0 < t) : driftGap α 0 t = (fellerMu α t)⁻¹ := by
  rw [driftGap_zero_left_eq_mul_fellerBeta, fellerMu_inv α ht]

private lemma driftGap_eq_sub (α τ t : ℝ) : driftGap α τ t = driftGap α 0 t - driftGap α 0 τ := by
  by_cases hα : α = 0
  · subst hα; simp only [driftGap_zero_alpha]; ring
  · simp only [driftGap_of_ne_zero hα, mul_zero, Real.exp_zero]; ring

/-- Nonnegativity `0 ≤ driftGap α τ t` for all `α : ℝ` whenever `τ ≤ t`. -/
theorem driftGap_nonneg (α : ℝ) {τ t : ℝ} (hτt : τ ≤ t) : 0 ≤ driftGap α τ t := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [driftGap_of_ne_zero hα.ne]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
  · rw [driftGap_zero_alpha]; linarith
  · rw [driftGap_of_ne_zero hα.ne']
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)

private lemma hasDerivAt_driftGap_left (α τ t : ℝ) :
    HasDerivAt (fun s ↦ driftGap α s t) (-(1 / 2 : ℝ) * Real.exp (-α * τ)) τ := by
  by_cases hα : α = 0
  · subst hα; simp only [driftGap_zero_alpha, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact (((hasDerivAt_id' τ).const_sub t).div_const 2).congr_deriv (by ring)
  · simp_rw [driftGap_of_ne_zero hα]
    have hd : HasDerivAt (fun s ↦ Real.exp (-α * s) - Real.exp (-α * t))
        (Real.exp (-α * τ) * (-α)) τ := by
      simpa using (((hasDerivAt_id' τ).const_mul (-α)).exp).sub_const (Real.exp (-α * t))
    exact (hd.div_const (2 * α)).congr_deriv (by field_simp)

private lemma hasDerivAt_driftGap_right (α τ t : ℝ) :
    HasDerivAt (fun s ↦ driftGap α τ s) ((1 / 2 : ℝ) * Real.exp (-α * t)) t := by
  by_cases hα : α = 0
  · subst hα; simp only [driftGap_zero_alpha, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact (((hasDerivAt_id' t).sub_const τ).div_const 2).congr_deriv (by ring)
  · simp_rw [driftGap_of_ne_zero hα]
    have hd : HasDerivAt (fun s ↦ Real.exp (-α * τ) - Real.exp (-α * s))
        (-(Real.exp (-α * t) * (-α))) t := by
      simpa using (((hasDerivAt_id' t).const_mul (-α)).exp).const_sub (Real.exp (-α * τ))
    exact (hd.div_const (2 * α)).congr_deriv (by field_simp)

private lemma continuous_driftGap_left (α t : ℝ) : Continuous (fun s ↦ driftGap α s t) :=
  Differentiable.continuous fun s ↦ (hasDerivAt_driftGap_left α s t).differentiableAt

private lemma continuous_driftGap_right (α τ : ℝ) : Continuous (fun s ↦ driftGap α τ s) :=
  Differentiable.continuous fun s ↦ (hasDerivAt_driftGap_right α τ s).differentiableAt

/-- Forward unperturbed characteristic map $\bm{\phi}^{(0)}(t, \bm{\xi})$. -/
noncomputable def phiZero {d : ℕ} (α t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ξ i / (1 - ξ i * Real.exp (-α * t) * fellerBeta α t)

/-- Definitional expansion of `phiZero`. -/
theorem phiZero_def {d : ℕ} (α t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : phiZero α t ξ =
    WithLp.toLp 2 fun i ↦ ξ i / (1 - ξ i * Real.exp (-α * t) * fellerBeta α t) := by rfl

@[simp, grind =] theorem phiZero_apply {d : ℕ} (α t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phiZero α t ξ i = ξ i / (1 - ξ i * Real.exp (-α * t) * fellerBeta α t) := by rfl

@[simp] theorem phiZero_zero {d : ℕ} (α : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    phiZero α 0 ξ = ξ := by
  ext i; have hb0 : fellerBeta α 0 = 0 := by by_cases hα : α = 0 <;> simp [fellerBeta_def, hα]
  simp [phiZero_apply, hb0]

/-- Representation of `phiZero` via `fellerMu α t` for `0 < t`. -/
theorem phiZero_eq_div_fellerMu {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phiZero α t ξ i = ξ i / (1 - ξ i / fellerMu α t) := by
  rw [phiZero_apply, mul_assoc, ← fellerMu_inv α ht, ← div_eq_mul_inv (ξ i) (fellerMu α t)]

/-- Backward unperturbed characteristic map $\bm{\xi}^{(0)}(t, \bm{\phi})$. -/
noncomputable def xiZero {d : ℕ} (α t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ φ i / (1 + φ i * Real.exp (-α * t) * fellerBeta α t)

/-- Definitional expansion of `xiZero`. -/
theorem xiZero_def {d : ℕ} (α t : ℝ) (φ : EuclideanSpace ℝ (Fin d)) : xiZero α t φ =
    WithLp.toLp 2 fun i ↦ φ i / (1 + φ i * Real.exp (-α * t) * fellerBeta α t) := by rfl

@[simp, grind =] theorem xiZero_apply {d : ℕ} (α t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    xiZero α t φ i = φ i / (1 + φ i * Real.exp (-α * t) * fellerBeta α t) := by rfl

@[simp] theorem xiZero_zero {d : ℕ} (α : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    xiZero α 0 φ = φ := by
  ext i; have hb0 : fellerBeta α 0 = 0 := by by_cases hα : α = 0 <;> simp [fellerBeta_def, hα]
  simp [xiZero_apply, hb0]

/-- Representation of `xiZero` via `fellerMu α t` for `0 < t`. -/
theorem xiZero_eq_div_fellerMu {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    xiZero α t φ i = φ i / (1 + φ i / fellerMu α t) := by
  rw [xiZero_apply, mul_assoc, ← fellerMu_inv α ht, ← div_eq_mul_inv (φ i) (fellerMu α t)]

/-- Identification `backwardCharInit α 0 t φ = xiZero α t φ` for `0 < t` and `0 ≤ φ`. -/
theorem xiZero_eq_backwardCharInit {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) :
    xiZero α t φ = backwardCharInit α 0 t φ := by
  ext i; rw [xiZero_eq_div_fellerMu α ht, (backwardCharCurve_zero_gamma α ht hφ).2 i]

/-- Right-inverse identity `phiZero α t (xiZero α t φ) = φ` for `0 ≤ t` and `0 ≤ φ`. -/
theorem phiZero_xiZero {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) :
    phiZero α t (xiZero α t φ) = φ := by
  ext i; rw [phiZero_apply, xiZero_apply]
  set c : ℝ := Real.exp (-α * t) * fellerBeta α t
  have hc : 0 ≤ c := by
    rw [show c = driftGap α 0 t from (driftGap_zero_left_eq_mul_fellerBeta α t).symm]
    exact driftGap_nonneg α ht
  have h1 : 1 + φ i * c ≠ 0 := by nlinarith [hφ i, hc]
  rw [mul_assoc (φ i), mul_assoc (φ i / (1 + φ i * c))]
  change (φ i / (1 + φ i * c)) / (1 - (φ i / (1 + φ i * c)) * c) = φ i
  have h2 : 1 - (φ i / (1 + φ i * c)) * c = 1 / (1 + φ i * c) := by field_simp; ring
  rw [h2]; field_simp

/-- Left-inverse identity `xiZero α t (phiZero α t ξ) = ξ` when `0 < t` and
`∀ i, 1 - ξ i / fellerMu α t ≠ 0`. -/
theorem xiZero_phiZero {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, 1 - ξ i / fellerMu α t ≠ 0) :
    xiZero α t (phiZero α t ξ) = ξ := by
  ext i; rw [xiZero_eq_div_fellerMu α ht, phiZero_eq_div_fellerMu α ht]
  have hμ : fellerMu α t ≠ 0 := (fellerMu_pos α ht).ne'
  set r : ℝ := ξ i / fellerMu α t; have hr : 1 - r ≠ 0 := hξ i
  change (ξ i / (1 - r)) / (1 + (ξ i / (1 - r)) / fellerMu α t) = ξ i
  have h2 : 1 + (ξ i / (1 - r)) / fellerMu α t = 1 / (1 - r) := by
    rw [div_right_comm, show ξ i / fellerMu α t = r from rfl]; field_simp; ring
  rw [h2]; field_simp

/-- Coordinate partial derivative $\partial_j \phi_i^{(0)}(t, \bm{\xi})$ (Appendix B, line 804). -/
theorem coordPartial_phiZero {d : ℕ} (α t : ℝ) (i j : Fin d) (ξ : Fin d → ℝ)
    (hden : 1 - ξ i * Real.exp (-α * t) * fellerBeta α t ≠ 0) :
    coordPartial j (fun y : Fin d → ℝ ↦ phiZero α t (WithLp.toLp 2 y) i) ξ =
      (if i = j then 1 else 0) / (1 - ξ i * Real.exp (-α * t) * fellerBeta α t) ^ 2 := by
  rw [coordPartial_eq_deriv_update]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    set c : ℝ := Real.exp (-α * t) * fellerBeta α t
    have heq : (fun s : ℝ ↦ phiZero α t (WithLp.toLp 2 (Function.update ξ i s)) i) =
        fun s : ℝ ↦ s / (1 - s * c) := funext fun s ↦ by simp [phiZero_apply, c, mul_assoc]
    have hden' : 1 - ξ i * c ≠ 0 := by simpa [c, mul_assoc] using hden
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 - s * c) (-c) (ξ i) := by
      simpa using ((hasDerivAt_id' (ξ i)).mul_const c).const_sub 1
    have hq : HasDerivAt (fun s : ℝ ↦ s / (1 - s * c))
        ((1 * (1 - ξ i * c) - ξ i * -c) / (1 - ξ i * c) ^ 2) (ξ i) :=
      (hasDerivAt_id' (ξ i)).div hd_den hden'
    rw [heq, hq.deriv, mul_assoc (ξ i)]
    change (1 * (1 - ξ i * c) - ξ i * -c) / (1 - ξ i * c) ^ 2 = 1 / (1 - ξ i * c) ^ 2
    field_simp; ring
  · have hc : (fun s : ℝ ↦ phiZero α t (WithLp.toLp 2 (Function.update ξ j s)) i) =
        fun _ : ℝ ↦ phiZero α t (WithLp.toLp 2 ξ) i :=
      funext fun s ↦ by simp [phiZero_apply, hij]
    rw [hc]; simp [hij]

/-- Forward first-order characteristic perturbation $\bm{\phi}^{(1)}(t, \bm{\xi})$
(Eq. (31), lines 771–775). -/
noncomputable def phiOne {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ -(1 / 2 : ℝ) * ∑ j : Fin d, Q i j *
    ∫ τ in (0 : ℝ)..t, phiZero α τ ξ j *
      ((1 - ξ i * Real.exp (-α * τ) * fellerBeta α τ) /
        (1 - ξ i * Real.exp (-α * t) * fellerBeta α t)) ^ 2

/-- Definitional expansion of `phiOne`. -/
theorem phiOne_def {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : phiOne α Q t ξ =
  WithLp.toLp 2 fun i ↦ -(1 / 2 : ℝ) * ∑ j : Fin d, Q i j *
    ∫ τ in (0 : ℝ)..t, phiZero α τ ξ j *
      ((1 - ξ i * Real.exp (-α * τ) * fellerBeta α τ) /
        (1 - ξ i * Real.exp (-α * t) * fellerBeta α t)) ^ 2 := by rfl

@[simp, grind =] theorem phiOne_apply {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : phiOne α Q t ξ i =
  -(1 / 2 : ℝ) * ∑ j : Fin d, Q i j * ∫ τ in (0 : ℝ)..t, phiZero α τ ξ j *
    ((1 - ξ i * Real.exp (-α * τ) * fellerBeta α τ) /
      (1 - ξ i * Real.exp (-α * t) * fellerBeta α t)) ^ 2 := by rfl

@[simp] theorem phiOne_zero {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : phiOne α Q 0 ξ = 0 := by ext i; simp [phiOne_apply]

/-- `phiOne` solves the inhomogeneous linear ODE
$\frac{d}{dt}\phi_i^{(1)}(t) = \phi_i^{(0)}(t)\phi_i^{(1)}(t)e^{-\alpha t} -
\frac{1}{2}\sum_j Q_{ij}\phi_j^{(0)}(t)$ (Appendix B, lines 751–763). -/
theorem hasDerivAt_phiOne {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hden : ∀ τ ∈ Set.Icc 0 t, ∀ j, 0 < 1 - ξ j * Real.exp (-α * τ) * fellerBeta α τ)
    (i : Fin d) :
    HasDerivAt (fun s ↦ phiOne α Q s ξ i)
      (phiZero α t ξ i * phiOne α Q t ξ i * Real.exp (-α * t) -
        (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * phiZero α t ξ j) t := by
  let c : ℝ → ℝ := fun s ↦ driftGap α 0 s
  have hc_eq : ∀ s : ℝ, Real.exp (-α * s) * fellerBeta α s = c s := fun s ↦
    (driftGap_zero_left_eq_mul_fellerBeta α s).symm
  have hc_cont : Continuous c := continuous_driftGap_right α 0
  have hpos_all : ∀ τ ∈ Set.Icc 0 t, ∀ j : Fin d, 0 < 1 - ξ j * c τ := fun τ hτ j ↦ by
    have h := hden τ hτ j; rwa [mul_assoc, hc_eq] at h
  have hpos_j : ∀ j : Fin d, 0 < 1 - ξ j * c t := fun j ↦ hpos_all t ⟨ht, le_rfl⟩ j
  let F : Fin d → ℝ → ℝ := fun j τ ↦ phiZero α τ ξ j * (1 - ξ i * c τ) ^ 2
  have hF_eq : ∀ j : Fin d, F j = fun r ↦ (ξ j / (1 - ξ j * c r)) * (1 - ξ i * c r) ^ 2 :=
    fun j ↦ funext fun r ↦ by dsimp only [F]; rw [phiZero_apply, mul_assoc, hc_eq]
  have hF_meas : ∀ j : Fin d, Measurable (F j) := fun j ↦ by
    rw [hF_eq j]; have := hc_cont.measurable; fun_prop
  have hF_contAt_of : ∀ (j : Fin d) (r : ℝ), 1 - ξ j * c r ≠ 0 → ContinuousAt (F j) r :=
    fun j r hr ↦ by rw [hF_eq j]; fun_prop (disch := exact hr)
  have hsum_deriv : HasDerivAt
      (fun s ↦ -(1 / 2 : ℝ) * ∑ j : Fin d, Q i j * ∫ τ in (0 : ℝ)..s, F j τ)
      (-(1 / 2 : ℝ) * ∑ j : Fin d, Q i j * F j t) t :=
    (HasDerivAt.fun_sum fun j _ ↦ (intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc ht fun τ hτ ↦
        (hF_contAt_of j τ (hpos_all τ hτ j).ne').continuousWithinAt)
      (hF_meas j).stronglyMeasurable.stronglyMeasurableAtFilter
      (hF_contAt_of j t (hpos_j j).ne')).const_mul (Q i j)).const_mul (-(1 / 2 : ℝ))
  have hc_deriv : HasDerivAt (fun s ↦ ((1 - ξ i * c s) ^ 2)⁻¹)
      (phiZero α t ξ i * Real.exp (-α * t) * ((1 - ξ i * c t) ^ 2)⁻¹) t := by
    have hd1 : HasDerivAt (fun s ↦ 1 - ξ i * c s)
        (-(ξ i * ((1 / 2 : ℝ) * Real.exp (-α * t)))) t := by
      simpa using ((hasDerivAt_driftGap_right α 0 t).const_mul (ξ i)).const_sub 1
    have hd2 : HasDerivAt (fun s ↦ (1 - ξ i * c s) ^ 2)
        (2 * (1 - ξ i * c t) * -(ξ i * ((1 / 2 : ℝ) * Real.exp (-α * t)))) t := by
      simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring)
    convert hd2.inv (pow_ne_zero 2 (hpos_j i).ne') using 1
    set w : ℝ := 1 - ξ i * c t; have hw : w ≠ 0 := (hpos_j i).ne'
    rw [show phiZero α t ξ i = ξ i / w by rw [phiZero_apply, mul_assoc, hc_eq]]; field_simp
  have hphiOne_eq : (fun s ↦ phiOne α Q s ξ i) = fun s ↦ ((1 - ξ i * c s) ^ 2)⁻¹ *
      (-(1 / 2 : ℝ) * ∑ j : Fin d, Q i j * ∫ τ in (0 : ℝ)..s, F j τ) := by
    ext s; rw [phiOne_apply]
    have hsum_pull : (∑ j : Fin d, Q i j * ∫ τ in (0 : ℝ)..s, phiZero α τ ξ j *
        ((1 - ξ i * Real.exp (-α * τ) * fellerBeta α τ) /
          (1 - ξ i * Real.exp (-α * s) * fellerBeta α s)) ^ 2) =
        ((1 - ξ i * c s) ^ 2)⁻¹ * ∑ j : Fin d, Q i j * ∫ τ in (0 : ℝ)..s, F j τ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : (∫ τ in (0 : ℝ)..s, phiZero α τ ξ j *
          ((1 - ξ i * Real.exp (-α * τ) * fellerBeta α τ) /
            (1 - ξ i * Real.exp (-α * s) * fellerBeta α s)) ^ 2) =
          ((1 - ξ i * c s) ^ 2)⁻¹ * ∫ τ in (0 : ℝ)..s, F j τ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        dsimp only [F]; rw [mul_assoc (ξ i), hc_eq τ, mul_assoc (ξ i), hc_eq s, div_pow]; ring
      rw [hp]; ring
    rw [hsum_pull]; ring
  rw [hphiOne_eq]; convert hc_deriv.mul hsum_deriv using 1; rw [congr_fun hphiOne_eq t]
  set w2 : ℝ := (1 - ξ i * c t) ^ 2; have hw2 : w2 ≠ 0 := pow_ne_zero 2 (hpos_j i).ne'
  rw [show (∑ j : Fin d, Q i j * F j t) = w2 * ∑ j : Fin d, Q i j * phiZero α t ξ j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [F, w2]; ring]
  field_simp; ring

/-- Specialization of `hasDerivAt_phiOne` to `0 < t` when
`∀ j, 0 < 1 - ξ j / fellerMu α t` (Appendix B, lines 735, 751–763). -/
theorem hasDerivAt_phiOne_of_fellerMu {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) {t : ℝ}
    (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ∀ j, 0 < 1 - ξ j / fellerMu α t)
    (i : Fin d) :
    HasDerivAt (fun s ↦ phiOne α Q s ξ i)
      (phiZero α t ξ i * phiOne α Q t ξ i * Real.exp (-α * t) -
        (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * phiZero α t ξ j) t := by
  refine hasDerivAt_phiOne α Q ht.le (fun τ hτ j ↦ ?_) i
  rw [mul_assoc, ← driftGap_zero_left_eq_mul_fellerBeta]
  have hτ0 : 0 ≤ driftGap α 0 τ := driftGap_nonneg α hτ.1
  have hτt : driftGap α 0 τ ≤ driftGap α 0 t := by
    have h := driftGap_nonneg α hτ.2; rw [driftGap_eq_sub] at h; linarith
  rcases le_or_gt (ξ j) 0 with hle | hgt
  · nlinarith
  · have hmul := mul_le_mul_of_nonneg_left hτt hgt.le
    have h1 := hξ j; rw [div_eq_mul_inv, ← driftGap_zero_left α ht] at h1; linarith

/-- Smooth everywhere-nonsingular integral definition of $\bm{\xi}^{(1)}(t, \bm{\phi})$
(Appendix B, lines 823–825). -/
noncomputable def xiOne {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (1 / (2 * (1 + φ i * driftGap α 0 t) ^ 2)) *
    ∑ j : Fin d, Q i j * φ j *
      ∫ τ in (0 : ℝ)..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t)

/-- Definitional expansion of `xiOne`. -/
theorem xiOne_def {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : xiOne α Q t φ =
  WithLp.toLp 2 fun i ↦ (1 / (2 * (1 + φ i * driftGap α 0 t) ^ 2)) *
    ∑ j : Fin d, Q i j * φ j *
      ∫ τ in (0 : ℝ)..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t) := by rfl

@[simp, grind =] theorem xiOne_apply {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : xiOne α Q t φ i =
  (1 / (2 * (1 + φ i * driftGap α 0 t) ^ 2)) *
    ∑ j : Fin d, Q i j * φ j *
      ∫ τ in (0 : ℝ)..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t) := by rfl

/-- Diagonal neutrality check: for any Markov generator `Q`, `xiOne α Q t` vanishes on constant
vectors `WithLp.toLp 2 fun _ ↦ c`. -/
@[simp] theorem xiOne_const {d : ℕ} (α : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) (t c : ℝ) : xiOne α Q t (WithLp.toLp 2 fun _ ↦ c) = 0 := by
  ext i; simp only [xiOne_apply, PiLp.zero_apply]
  rw [show (∑ j : Fin d, Q i j * c *
      ∫ τ in (0 : ℝ)..t, (1 + c * driftGap α τ t) ^ 2 / (1 + c * driftGap α τ t)) = 0 by
    simp_rw [mul_assoc, ← Finset.sum_mul, hQ.row_sum i, zero_mul], mul_zero]

/-- Closed-form rational-logarithmic formula for $\xi_i^{(1)}(t, \bm{\phi})$ (Lemma 1,
lines 393–396). -/
noncomputable def xiOneClosedForm {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ((φ i / (2 * α)) ^ 2 / (1 + φ i / fellerMu α t) ^ 2) *
    ∑ j : Fin d, Q i j * (1 / (2 * α / φ j - Real.exp (-α * t))) *
      ((2 * α / φ i - Real.exp (-α * t)) ^ 2 * (α * t) -
        (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / fellerMu α t))

/-- Definitional expansion of `xiOneClosedForm`. -/
theorem xiOneClosedForm_def {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : xiOneClosedForm α Q t φ i =
  ((φ i / (2 * α)) ^ 2 / (1 + φ i / fellerMu α t) ^ 2) *
    ∑ j : Fin d, Q i j * (1 / (2 * α / φ j - Real.exp (-α * t))) *
      ((2 * α / φ i - Real.exp (-α * t)) ^ 2 * (α * t) -
        (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / fellerMu α t)) := by rfl

/-- Exact evaluation of `xiOne` to `xiOneClosedForm` when
$\alpha \ne 0$, $t > 0$, $Q$ is a Markov generator, and $2\alpha / \phi_j \ne e^{-\alpha t}$ for
all $j$ (Appendix B, lines 828–856). -/
theorem xiOne_eq_xiOneClosedForm {d : ℕ} {α : ℝ} (hα : α ≠ 0) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ j, 0 < φ j ∧ 2 * α / φ j ≠ Real.exp (-α * t)) (i : Fin d) :
    xiOne α Q t φ i = xiOneClosedForm α Q t φ i := by
  have hφi : 0 < φ i := (hφ i).1
  set A : ℝ := 2 * α / φ i - Real.exp (-α * t)
  have hint_eval : ∀ j : Fin d,
      φ j * (∫ τ in (0 : ℝ)..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t)) =
        (φ i ^ 2 / (2 * α ^ 2)) * ((1 / (2 * α / φ j - Real.exp (-α * t))) *
          (A ^ 2 * (α * t) -
            (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / fellerMu α t)) +
          (1 - Real.exp (-α * t))) := by
    intro j
    have hφj : 0 < φ j := (hφ j).1
    set B : ℝ := 2 * α / φ j - Real.exp (-α * t); have hB : B ≠ 0 := sub_ne_zero.mpr (hφ j).2
    let D_j : ℝ → ℝ := fun τ ↦ 1 + φ j * driftGap α τ t
    have hDj_pos : ∀ τ ≤ t, 0 < D_j τ := fun τ hτ ↦ by
      dsimp only [D_j]; linarith [mul_nonneg hφj.le (driftGap_nonneg α hτ)]
    have hDj_eq : ∀ τ : ℝ, D_j τ = (φ j / (2 * α)) * (B + Real.exp (-α * τ)) := fun τ ↦ by
      dsimp only [D_j, B]; rw [driftGap_of_ne_zero hα]; have := hφj.ne'; field_simp; ring
    have hDi_eq : ∀ τ : ℝ, 1 + φ i * driftGap α τ t =
        (φ i / (2 * α)) * (A + Real.exp (-α * τ)) := fun τ ↦ by
      dsimp only [A]; rw [driftGap_of_ne_zero hα]; have := hφi.ne'; field_simp; ring
    let f : ℝ → ℝ := fun τ ↦ φ j * ((1 + φ i * driftGap α τ t) ^ 2 / D_j τ)
    let G : ℝ → ℝ := fun τ ↦ (φ i ^ 2 / (2 * α ^ 2)) *
      ((1 / B) * (A ^ 2 * (α * τ) + (A - B) ^ 2 * Real.log (D_j τ)) - Real.exp (-α * τ))
    have hc_dg : Continuous (fun s ↦ driftGap α s t) := continuous_driftGap_left α t
    have hd_cont : Continuous D_j := by dsimp only [D_j]; fun_prop
    have hG_cont : ContinuousOn G (Set.Icc 0 t) := fun τ hτ ↦ by
      have hne := (hDj_pos τ hτ.2).ne'; dsimp only [G]; fun_prop (disch := exact hne)
    have hf_cont : ContinuousOn f (Set.Icc 0 t) := fun τ hτ ↦ by
      have hne := (hDj_pos τ hτ.2).ne'; dsimp only [f]; fun_prop (disch := exact hne)
    have hG_deriv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt G (f τ) τ := by
      intro τ hτ
      have hpos : 0 < D_j τ := hDj_pos τ hτ.2.le
      set v : ℝ := Real.exp (-α * τ); have hv_eq : Real.exp (-α * τ) = v := rfl
      have hv : B + v ≠ 0 := fun h0 ↦ hpos.ne' (by rw [hDj_eq τ, hv_eq, h0, mul_zero])
      have hd_Dj : HasDerivAt D_j (φ j * (-(1 / 2 : ℝ) * v)) τ := by
        simpa [D_j, v] using ((hasDerivAt_driftGap_left α τ t).const_mul (φ j)).const_add 1
      have hd_log : HasDerivAt (fun s ↦ Real.log (D_j s)) (-α * v / (B + v)) τ := by
        convert hd_Dj.log hpos.ne' using 1; rw [hDj_eq τ, hv_eq]; have := hφj.ne'; field_simp
      have hd_lin : HasDerivAt (fun s ↦ A ^ 2 * (α * s)) (A ^ 2 * α) τ := by
        simpa using ((hasDerivAt_id' τ).const_mul α).const_mul (A ^ 2)
      have hd_exp : HasDerivAt (fun s ↦ Real.exp (-α * s)) (v * (-α)) τ := by
        simpa [v] using ((hasDerivAt_id' τ).const_mul (-α)).exp
      convert (((hd_lin.add (hd_log.const_mul ((A - B) ^ 2))).const_mul (1 / B)).sub
        hd_exp).const_mul (φ i ^ 2 / (2 * α ^ 2)) using 1
      dsimp only [f]; rw [hDi_eq τ, hDj_eq τ, hv_eq]; have := hφj.ne'; field_simp; ring
    rw [← intervalIntegral.integral_const_mul]; change ∫ τ in (0 : ℝ)..t, f τ = _
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le hG_cont
      (fun τ hτ ↦ (hG_deriv τ hτ).hasDerivWithinAt) (hf_cont.intervalIntegrable_of_Icc ht.le)]
    have hGt : D_j t = 1 := by simp [D_j]
    have hG0 : D_j 0 = 1 + φ j / fellerMu α t := by
      dsimp only [D_j]; rw [driftGap_zero_left α ht, div_eq_mul_inv]
    have hAB : A - B = 2 * α / φ i - 2 * α / φ j := by dsimp only [A, B]; ring
    dsimp only [G]; simp only [hGt, hG0, Real.log_one, mul_zero, Real.exp_zero, add_zero, hAB]; ring
  rw [xiOne_apply, xiOneClosedForm_def, driftGap_zero_left α ht, ← div_eq_mul_inv (φ i)]
  have hsum_eq : (∑ j : Fin d, Q i j * φ j *
      ∫ τ in (0 : ℝ)..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t)) =
      (φ i ^ 2 / (2 * α ^ 2)) * ∑ j : Fin d, Q i j * (1 / (2 * α / φ j - Real.exp (-α * t))) *
        ((2 * α / φ i - Real.exp (-α * t)) ^ 2 * (α * t) -
          (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / fellerMu α t)) := by
    rw [show (∑ j : Fin d, Q i j * φ j *
        ∫ τ in (0 : ℝ)..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t)) =
        (φ i ^ 2 / (2 * α ^ 2)) * ∑ j : Fin d, Q i j * ((1 / (2 * α / φ j - Real.exp (-α * t))) *
          (A ^ 2 * (α * t) -
            (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / fellerMu α t)) +
          (1 - Real.exp (-α * t))) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc (Q i j), hint_eval j]; ring]; congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.row_sum i, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [A]; ring
  rw [hsum_eq]
  set w2 : ℝ := (1 + φ i / fellerMu α t) ^ 2
  have hw2 : w2 ≠ 0 := pow_ne_zero 2 (by linarith [div_nonneg hφi.le (fellerMu_pos α ht).le])
  field_simp

end PerturbationFunctions

/-! ## Section 2: Rigorous $\mathcal{O}(\theta^2)$ Perturbation Theorem for `exactBranchingLT` -/

section PerturbativeLTTheorem

private lemma backwardCharCurve_zero_gamma_eq_driftGap {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) {s : ℝ} (hs : s ∈ Set.Icc 0 t)
    (i : Fin d) : backwardCharCurve α 0 t φ s i = φ i / (1 + φ i * driftGap α s t) := by
  have hzero := backwardCharCurve_zero_gamma α ht hφ
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [← backwardCharInit_def, hzero.2 i, driftGap_zero_left α ht, ← div_eq_mul_inv (φ i)]
  · rw [hzero.1 s ⟨hs0, hs.2⟩ i, driftGap_eq_sub, driftGap_zero_left α ht,
      driftGap_zero_left α hs0]

private noncomputable def firstOrderCharCurve {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (φ : EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((1 + φ i * driftGap α s t) ^ 2)⁻¹ *
    ((1 / 2 : ℝ) * ∑ j : Fin d, Q i j * φ j *
      ∫ τ in s..t, (1 + φ i * driftGap α τ t) ^ 2 / (1 + φ j * driftGap α τ t))

private lemma hasDerivAt_firstOrderCharCurve {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    {t : ℝ} (ht : 0 < t) {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 ≤ φ j) :
    let ψ₀ := backwardCharCurve α 0 t φ
    let η := firstOrderCharCurve α Q t φ
    ∀ s ∈ Set.Icc 0 t, HasDerivAt η (WithLp.toLp 2 fun i ↦
      Real.exp (-α * s) * ψ₀ s i * η s i - (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * ψ₀ s j) s := by
  intro ψ₀ η s hs
  have hc_dg : Continuous (fun r ↦ driftGap α r t) := continuous_driftGap_left α t
  have hcoord : ∀ i : Fin d, HasDerivAt (fun r ↦ η r i)
      (Real.exp (-α * s) * ψ₀ s i * η s i - (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * ψ₀ s j) s := by
    intro i
    let D : Fin d → ℝ → ℝ := fun k r ↦ 1 + φ k * driftGap α r t
    have hD_pos : ∀ (k : Fin d) (r : ℝ), r ≤ t → 0 < D k r := fun k r hr ↦ by
      dsimp only [D]; linarith [mul_nonneg (hφ k) (driftGap_nonneg α hr)]
    let g : Fin d → ℝ → ℝ := fun j τ ↦ D i τ ^ 2 / D j τ
    have hg_meas : ∀ j : Fin d, Measurable (g j) := fun j ↦ by
      have := hc_dg.measurable; dsimp only [g, D]; fun_prop
    have hg_contAt : ∀ (j : Fin d) (r : ℝ), r ≤ t → ContinuousAt (g j) r := fun j r hr ↦ by
      have hne := (hD_pos j r hr).ne'; dsimp only [g, D]; fun_prop (disch := exact hne)
    have hsum_deriv : HasDerivAt
        (fun r ↦ (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * φ j * ∫ τ in r..t, g j τ)
        ((1 / 2 : ℝ) * ∑ j : Fin d, Q i j * φ j * (-g j s)) s :=
      (HasDerivAt.fun_sum fun j _ ↦ (intervalIntegral.integral_hasDerivAt_left
        (ContinuousOn.intervalIntegrable_of_Icc hs.2 fun r hr ↦
          (hg_contAt j r hr.2).continuousWithinAt)
        (hg_meas j).stronglyMeasurable.stronglyMeasurableAtFilter
        (hg_contAt j s hs.2)).const_mul (Q i j * φ j)).const_mul (1 / 2 : ℝ)
    have hD_deriv : HasDerivAt (fun r ↦ (D i r ^ 2)⁻¹)
        (Real.exp (-α * s) * ψ₀ s i * (D i s ^ 2)⁻¹) s := by
      have hd1 : HasDerivAt (D i) (φ i * (-(1 / 2 : ℝ) * Real.exp (-α * s))) s := by
        simpa [D] using ((hasDerivAt_driftGap_left α s t).const_mul (φ i)).const_add 1
      have hd2 : HasDerivAt (fun r ↦ D i r ^ 2)
          (2 * D i s * (φ i * (-(1 / 2 : ℝ) * Real.exp (-α * s)))) s := by
        simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring)
      convert hd2.inv (pow_ne_zero 2 (hD_pos i s hs.2).ne') using 1
      have hψ₀_i : ψ₀ s i = φ i / D i s := backwardCharCurve_zero_gamma_eq_driftGap α ht hφ hs i
      set w : ℝ := D i s; have hw : w ≠ 0 := (hD_pos i s hs.2).ne'; rw [hψ₀_i]; field_simp
    have hη_eq : (fun r ↦ η r i) = fun r ↦
        (D i r ^ 2)⁻¹ * ((1 / 2 : ℝ) * ∑ j : Fin d, Q i j * φ j * ∫ τ in r..t, g j τ) := rfl
    rw [hη_eq]; convert hD_deriv.mul hsum_deriv using 1; rw [congr_fun hη_eq s]
    rw [show (∑ j : Fin d, Q i j * φ j * (-g j s)) = -(D i s ^ 2 * ∑ j : Fin d, Q i j * ψ₀ s j) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hψ₀_j : ψ₀ s j = φ j / D j s := backwardCharCurve_zero_gamma_eq_driftGap α ht hφ hs j
      dsimp only [g]; rw [hψ₀_j]; have hDj : D j s ≠ 0 := (hD_pos j s hs.2).ne'; field_simp]
    set w2 : ℝ := D i s ^ 2; have hw2 : w2 ≠ 0 := pow_ne_zero 2 (hD_pos i s hs.2).ne'
    field_simp; ring
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.2 hcoord)

private lemma norm_coord_le_euclidean' {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum (f := fun j : Fin d ↦ ‖x j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma euclidean_norm_le_of_coord_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (B : ℝ)
    (hB : 0 ≤ B) (hv : ∀ i : Fin d, |v i| ≤ B) : ‖v‖ ≤ (d : ℝ) * B := by
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    by_cases hd0 : d = 0
    · subst hd0; norm_num
    · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      nlinarith
  have hsq : ‖v‖ ^ 2 ≤ ((d : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc (∑ i : Fin d, (v i) ^ 2)
      _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (neg_le_of_abs_le (hv i)) ((le_abs_self _).trans (hv i))
      _ = (d : ℝ) * B ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hd_sq (sq_nonneg B)
      _ = ((d : ℝ) * B) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma abs_sum_matrix_mul_le {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    {v : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j, |v j| ≤ M) :
    |∑ j : Fin d, Q i j * v j| ≤ (∑ k : Fin d, ∑ j : Fin d, |Q k j|) * M := by
  calc |∑ j : Fin d, Q i j * v j|
    _ ≤ ∑ j : Fin d, |Q i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, |Q i j| * M := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : Fin d, |Q i j|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ k : Fin d, ∑ j : Fin d, |Q k j|) * M := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k ↦ ∑ j : Fin d, |Q k j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hM

private lemma charVectorField_lip_on_symmBox {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    {θ r R Emax : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hEmax : Real.exp (-α * r) ≤ Emax)
    {u w : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, |u i| ≤ R) (hw : ∀ i, |w i| ≤ R) :
    ‖charVectorField α (mutationRateMatrix θ Q) r u -
      charVectorField α (mutationRateMatrix θ Q) r w‖ ≤
      ((d : ℝ) * (R * Emax + (1 / 2 : ℝ) * ∑ k, ∑ j, |Q k j|)) * ‖u - w‖ := by
  have hE0 : 0 ≤ Emax := (Real.exp_pos _).le.trans hEmax
  have hCQ : 0 ≤ ∑ k : Fin d, ∑ j : Fin d, |Q k j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (euclidean_norm_le_of_coord_le ((R * Emax + (1 / 2 : ℝ) * ∑ k, ∑ j, |Q k j|) * ‖u - w‖)
    (by positivity) fun i ↦ ?_).trans_eq (by ring)
  simp only [PiLp.sub_apply, charVectorField_apply]
  have hmut_diff : (∑ j : Fin d, mutationRateMatrix θ Q i j * u j) -
      ∑ j : Fin d, mutationRateMatrix θ Q i j * w j =
      (θ / 2) * ∑ j : Fin d, Q i j * (u j - w j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mutationRateMatrix_apply]; ring
  rw [show (1 / 2 : ℝ) * Real.exp (-α * r) * (u i) ^ 2 - ∑ j, mutationRateMatrix θ Q i j * u j -
      ((1 / 2 : ℝ) * Real.exp (-α * r) * (w i) ^ 2 - ∑ j, mutationRateMatrix θ Q i j * w j) =
      (1 / 2 : ℝ) * Real.exp (-α * r) * ((u i + w i) * (u i - w i)) -
        (θ / 2) * ∑ j : Fin d, Q i j * (u j - w j) by
    have hsq_uw : (u i) ^ 2 - (w i) ^ 2 = (u i + w i) * (u i - w i) := by ring
    linarith [hmut_diff, hsq_uw]]
  have hquad : |(1 / 2 : ℝ) * Real.exp (-α * r) * ((u i + w i) * (u i - w i))| ≤
      R * Emax * ‖u - w‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    have hsum_uw : |u i + w i| ≤ 2 * R := (abs_add_le _ _).trans (by linarith [hu i, hw i])
    have hdiff_uw : |u i - w i| ≤ ‖u - w‖ := by
      simpa [PiLp.sub_apply] using norm_coord_le_euclidean' (u - w) i
    calc (1 / 2 : ℝ) * Real.exp (-α * r) * (|u i + w i| * |u i - w i|)
      _ ≤ (1 / 2 : ℝ) * Emax * (2 * R * ‖u - w‖) := by gcongr
      _ = R * Emax * ‖u - w‖ := by ring
  have hlin : |(θ / 2) * ∑ j : Fin d, Q i j * (u j - w j)| ≤
      (1 / 2 : ℝ) * (∑ k, ∑ j, |Q k j|) * ‖u - w‖ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hθ.1 zero_le_two)]
    have hq := abs_sum_matrix_mul_le Q i (norm_nonneg (u - w)) fun j ↦ by
      simpa [PiLp.sub_apply] using norm_coord_le_euclidean' (u - w) j
    have hθ_half : θ / 2 ≤ 1 / 2 := by linarith [hθ.2]
    exact (mul_le_mul hθ_half hq (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  exact (abs_sub _ _).trans (by linarith)

private lemma exists_norm_backwardCharInit_sub_firstOrder_le {d : ℕ} (α : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 ≤ φ j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖backwardCharInit α (mutationRateMatrix θ Q) t φ -
        (xiZero α t φ + θ • xiOne α Q t φ)‖ ≤ K * θ ^ 2 := by
  let ψ₀ := backwardCharCurve α 0 t φ; let η := firstOrderCharCurve α Q t φ
  have hspec₀ :=
    isBackwardCharCurve_iff.mp (backwardCharCurve_spec α Matrix.isMarkovGenerator_zero ht.le hφ)
  have hη_deriv := hasDerivAt_firstOrderCharCurve α Q ht hφ
  have hη_cont : ContinuousOn η (Set.Icc 0 t) := fun s hs ↦
    (hη_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨Mη_raw, hMη_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cont
  let Mη : ℝ := max 0 Mη_raw; have hMη_nn : 0 ≤ Mη := le_max_left 0 Mη_raw
  have hη_bound : ∀ s ∈ Set.Icc 0 t, ‖η s‖ ≤ Mη := fun s hs ↦
    (hMη_raw s hs).trans (le_max_right 0 Mη_raw)
  let R : ℝ := maxCoord φ + Mη; have hR_nn : 0 ≤ R := add_nonneg (maxCoord_nonneg φ) hMη_nn
  let boxR : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ i : Fin d, |w i| ≤ R}
  let Emax : ℝ := max 1 (Real.exp (-α * t))
  have hEmax_nn : 0 ≤ Emax := zero_le_one.trans (le_max_left 1 _)
  let CQ : ℝ := ∑ i : Fin d, ∑ j : Fin d, |Q i j|
  have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let L : ℝ := (d : ℝ) * (R * Emax + (1 / 2 : ℝ) * CQ); have hL_nn : 0 ≤ L := by positivity
  let C_def : ℝ := (d : ℝ) * ((1 / 2 : ℝ) * Emax * Mη ^ 2 + (1 / 2 : ℝ) * CQ * Mη)
  have hC_nn : 0 ≤ C_def := by positivity
  have hexp_le : ∀ r ∈ Set.Icc 0 t, Real.exp (-α * r) ≤ Emax := fun r hr ↦ by
    by_cases hα : 0 ≤ α
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hα) hr.1)).trans (le_max_left 1 _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hr.2, not_le.mp hα])).trans (le_max_right 1 _)
  have hK_nn : 0 ≤ gronwallBound 0 L C_def t := by
    by_cases hL0 : L = 0
    · rw [hL0, congr_fun (gronwallBound_K0 0 C_def) t]; positivity
    · rw [congr_fun (gronwallBound_of_K_ne_0 hL0) t, zero_mul, zero_add]
      have hpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      exact mul_nonneg (div_nonneg hC_nn hpos.le)
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hpos.le ht.le)))
  refine ⟨gronwallBound 0 L C_def t, hK_nn, fun θ hθ ↦ ?_⟩
  have hspecθ := isBackwardCharCurve_iff.mp
    (backwardCharCurve_spec α (isMarkovGenerator_mutationRateMatrix hθ.1 hQ) ht.le hφ)
  let ψθ := backwardCharCurve α (mutationRateMatrix θ Q) t φ
  let yθ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ψ₀ s + θ • η s
  let v₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun s _ ↦
    charVectorField α 0 s (ψ₀ s) + θ • WithLp.toLp 2 (fun i ↦
      Real.exp (-α * s) * ψ₀ s i * η s i - (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * ψ₀ s j)
  have hxs : ∀ r ∈ Set.Ioo 0 t, ψθ r ∈ boxR := fun r hr i ↦ by
    have hb := mem_nonnegBox.mp (hspecθ.2.2.1 r (Ioo_subset_Icc_self hr)) i
    rw [abs_of_nonneg hb.1]; linarith [hb.2, hMη_nn]
  have hys : ∀ r ∈ Set.Ioo 0 t, yθ r ∈ boxR := fun r hr i ↦ by
    have hb0 := mem_nonnegBox.mp (hspec₀.2.2.1 r (Ioo_subset_Icc_self hr)) i
    have hηi := (norm_coord_le_euclidean' (η r) i).trans (hη_bound r (Ioo_subset_Icc_self hr))
    simp only [yθ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |ψ₀ r i + θ * η r i|
      _ ≤ |ψ₀ r i| + |θ * η r i| := abs_add_le _ _
      _ = ψ₀ r i + θ * |η r i| := by rw [abs_of_nonneg hb0.1, abs_mul, abs_of_nonneg hθ.1]
      _ ≤ maxCoord φ + 1 * Mη := add_le_add hb0.2 (mul_le_mul hθ.2 hηi (abs_nonneg _) zero_le_one)
      _ = R := by ring
  have hpert : ∀ r ∈ Set.Ioo 0 t,
      ‖charVectorField α (mutationRateMatrix θ Q) r (yθ r) - v₂ r (yθ r)‖ ≤ C_def * θ ^ 2 := by
    intro r hr
    refine (euclidean_norm_le_of_coord_le
      (((1 / 2 : ℝ) * Emax * Mη ^ 2 + (1 / 2 : ℝ) * CQ * Mη) * θ ^ 2)
      (by positivity) fun i ↦ ?_).trans_eq (by dsimp only [C_def]; ring)
    have hmut_split : (∑ j : Fin d, mutationRateMatrix θ Q i j * (ψ₀ r j + θ * η r j)) =
        (θ / 2) * ∑ j : Fin d, Q i j * ψ₀ r j + (θ ^ 2 / 2) * ∑ j : Fin d, Q i j * η r j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mutationRateMatrix_apply]; ring
    rw [show (charVectorField α (mutationRateMatrix θ Q) r (yθ r) - v₂ r (yθ r)) i =
        θ ^ 2 * ((1 / 2 : ℝ) * Real.exp (-α * r) * (η r i) ^ 2 -
          (1 / 2 : ℝ) * ∑ j : Fin d, Q i j * η r j) by
      simp only [PiLp.sub_apply, yθ, v₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        charVectorField_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [hmut_split]; ring, abs_mul, abs_of_nonneg (sq_nonneg θ)]
    have hηr : ∀ j : Fin d, |η r j| ≤ Mη := fun j ↦
      (norm_coord_le_euclidean' (η r) j).trans (hη_bound r (Ioo_subset_Icc_self hr))
    have h1 : |(1 / 2 : ℝ) * Real.exp (-α * r) * (η r i) ^ 2| ≤ (1 / 2 : ℝ) * Emax * Mη ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      have := sq_le_sq' (neg_le_of_abs_le (hηr i)) ((le_abs_self _).trans (hηr i))
      have := hexp_le r (Ioo_subset_Icc_self hr); gcongr
    have h2 : |(1 / 2 : ℝ) * ∑ j : Fin d, Q i j * η r j| ≤ (1 / 2 : ℝ) * CQ * Mη := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sum_matrix_mul_le Q i hMη_nn hηr) (by norm_num)
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2))
      (sq_nonneg θ)).trans_eq (by ring)
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := charVectorField α (mutationRateMatrix θ Q)) (v₂ := v₂) (s := fun _ ↦ boxR) (L := L)
    (δ := C_def * θ ^ 2) hspecθ.1 hspecθ.2.2.2.2 hxs (hspec₀.1.add (hη_cont.const_smul θ))
    (fun r hr ↦ (hspec₀.2.2.2.2 r hr).add ((hη_deriv r (Ioo_subset_Icc_self hr)).const_smul θ))
    hys (fun r hr u hu w hw ↦
      charVectorField_lip_on_symmBox α Q hθ hR_nn (hexp_le r (Ioo_subset_Icc_self hr)) hu hw)
    hpert 0 ⟨le_rfl, ht.le⟩
  change ‖ψθ 0 - yθ 0‖ ≤ gronwallBound ‖ψθ t - yθ t‖ L (C_def * θ ^ 2) (t - 0) at hgr
  have hterm : ‖ψθ t - yθ t‖ = 0 := by
    have hηt : η t = 0 := by ext i; simp [η, firstOrderCharCurve]
    simp [ψθ, yθ, ψ₀, hspecθ.2.1, hspec₀.2.1, hηt]
  have h0_eq : yθ 0 = xiZero α t φ + θ • xiOne α Q t φ := by
    have hη0 : η 0 = xiOne α Q t φ := by
      ext i; simp only [η, firstOrderCharCurve, xiOne_apply, one_div, mul_inv_rev]; ring
    simp [yθ, ψ₀, ← backwardCharInit_def, xiZero_eq_backwardCharInit α ht hφ, hη0]
  have hgb_sq : gronwallBound 0 L (C_def * θ ^ 2) t = gronwallBound 0 L C_def t * θ ^ 2 := by
    by_cases hL0 : L = 0
    · rw [hL0, congr_fun (gronwallBound_K0 0 (C_def * θ ^ 2)) t,
        congr_fun (gronwallBound_K0 0 C_def) t]; ring
    · rw [congr_fun (gronwallBound_of_K_ne_0 hL0) t,
        congr_fun (gronwallBound_of_K_ne_0 hL0) t]; ring
  rw [hterm, sub_zero, hgb_sq, h0_eq] at hgr
  simpa [ψθ, ← backwardCharInit_def] using hgr

/-- Rigorous $\mathcal{O}(\theta^2)$ small-mutation perturbation expansion of
`backwardCharInit` (Appendix B, lines 789–825). -/
theorem isBigO_backwardCharInit_sub_firstOrder {d : ℕ} (α : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ j, 0 ≤ φ j) :
    (fun θ ↦ backwardCharInit α (mutationRateMatrix θ Q) t φ -
      (xiZero α t φ + θ • xiOne α Q t φ)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  obtain ⟨K, _, hK⟩ := exists_norm_backwardCharInit_sub_firstOrder_le α hQ ht hφ
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ)]; exact hK θ (Ioo_subset_Icc_self hθ)

/-- First-order perturbative Laplace transform expansion: for ANY $\alpha \in \mathbb{R}$,
Markov generator $Q$, $t > 0$,
$\bm{\phi} \ge 0$, and initial condition $\mathbf{x}_0$,
$\zeta(t, \bm{\phi}; \mathbf{x}_0) - \zeta^{(0)}(t, \bm{\phi}; \mathbf{x}_0)
\bigl(1 - \theta \sum_j x_{0,j} \xi_j^{(1)}(t, \bm{\phi})\bigr) = \mathcal{O}(\theta^2)$
as $\theta \to 0^+$. -/
theorem isBigO_exactBranchingLT_sub_firstOrder {d : ℕ} (α : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ j, 0 ≤ φ j) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun θ ↦ exactBranchingLT α (mutationRateMatrix θ Q) t φ x₀ -
      zetaZero α t φ x₀ * (1 - θ * ∑ j : Fin d, x₀ j * xiOne α Q t φ j))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  obtain ⟨K, hK_nn, hK⟩ := exists_norm_backwardCharInit_sub_firstOrder_le α hQ ht hφ
  let Cx : ℝ := ∑ j : Fin d, |x₀ j|
  have hCx_nn : 0 ≤ Cx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let CR : ℝ := Cx * K; have hCR_nn : 0 ≤ CR := mul_nonneg hCx_nn hK_nn
  let B : ℝ := ∑ j : Fin d, x₀ j * xiOne α Q t φ j
  let M_u : ℝ := |B| + CR; have hMu_nn : 0 ≤ M_u := by positivity
  let δθ : ℝ := min 1 (1 / (M_u + 1))
  have hδθ_pos : 0 < δθ := lt_min zero_lt_one (div_pos one_pos (by positivity))
  refine Asymptotics.IsBigO.of_bound (|zetaZero α t φ x₀| * (M_u ^ 2 + CR)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδθ_pos] with θ hθ
  have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le.trans (min_le_left _ _)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ)]
  let Rθ : ℝ := ∑ j : Fin d, x₀ j *
    (backwardCharInit α (mutationRateMatrix θ Q) t φ j -
      (xiZero α t φ j + θ * xiOne α Q t φ j))
  have hRθ_le : |Rθ| ≤ CR * θ ^ 2 := by
    calc |Rθ|
      _ ≤ ∑ j : Fin d, |x₀ j * (backwardCharInit α (mutationRateMatrix θ Q) t φ j -
          (xiZero α t φ j + θ * xiOne α Q t φ j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |x₀ j| * (K * θ ^ 2) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hc := norm_coord_le_euclidean'
            (backwardCharInit α (mutationRateMatrix θ Q) t φ -
              (xiZero α t φ + θ • xiOne α Q t φ)) j
          simpa [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            hc.trans (hK θ hθ_Icc)
      _ = CR * θ ^ 2 := by rw [← Finset.sum_mul]; dsimp only [CR, Cx]; ring
  have hζ0_eq : zetaZero α t φ x₀ = Real.exp (-∑ j : Fin d, x₀ j * xiZero α t φ j) := by
    rw [zetaZero_def, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [zetaOneAllele_def, xiZero_eq_div_fellerMu α ht]; congr 1; ring
  have hexact_eq : exactBranchingLT α (mutationRateMatrix θ Q) t φ x₀ =
      zetaZero α t φ x₀ * Real.exp (-(θ * B + Rθ)) := by
    rw [exactBranchingLT_def, hζ0_eq, ← Real.exp_add]; congr 1
    have hsplit : (∑ j : Fin d, x₀ j * xiZero α t φ j) + (θ * B + Rθ) =
        ∑ j : Fin d, x₀ j * backwardCharInit α (mutationRateMatrix θ Q) t φ j := by
      dsimp only [B, Rθ]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  let u : ℝ := -(θ * B + Rθ)
  have hu_theta : |u| ≤ M_u * θ := by
    have hθ2 : θ ^ 2 ≤ θ := by nlinarith [hθ_Icc.1, hθ_Icc.2]
    have hBθ : |θ * B| = |B| * θ := by rw [abs_mul, abs_of_pos hθ.1]; ring
    dsimp only [u, M_u]; rw [abs_neg]
    linarith [abs_add_le (θ * B) Rθ, mul_le_mul_of_nonneg_left hθ2 hCR_nn]
  have hu_le_one : |u| ≤ 1 := by
    have hθ_le : θ ≤ 1 / (M_u + 1) := hθ.2.le.trans (min_le_right _ _)
    calc |u|
      _ ≤ M_u * (1 / (M_u + 1)) := hu_theta.trans (mul_le_mul_of_nonneg_left hθ_le hMu_nn)
      _ = M_u / (M_u + 1) := by ring
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hexp_rem : |Real.exp u - (1 + u)| ≤ M_u ^ 2 * θ ^ 2 := by
    have h1 : |Real.exp u - (1 + u)| ≤ u ^ 2 := by
      rw [show Real.exp u - (1 + u) = Real.exp u - 1 - u by ring]
      exact Real.abs_exp_sub_one_sub_id_le hu_le_one
    exact h1.trans ((sq_le_sq' (neg_le_of_abs_le hu_theta)
      ((le_abs_self _).trans hu_theta)).trans_eq (by ring))
  rw [show exactBranchingLT α (mutationRateMatrix θ Q) t φ x₀ - zetaZero α t φ x₀ * (1 - θ * B) =
    zetaZero α t φ x₀ * ((Real.exp u - (1 + u)) - Rθ) by rw [hexact_eq]; dsimp only [u]; ring,
    abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hexp_rem hRθ_le))
    (abs_nonneg _)).trans_eq (by ring)

/-- Closed-form perturbative Laplace transform expansion substituting `xiOneClosedForm`. -/
theorem isBigO_exactBranchingLT_sub_xiOneClosedForm {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 < φ j ∧ 2 * α / φ j ≠ Real.exp (-α * t))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun θ ↦ exactBranchingLT α (mutationRateMatrix θ Q) t φ x₀ -
      zetaZero α t φ x₀ * (1 - θ * ∑ j : Fin d, x₀ j * xiOneClosedForm α Q t φ j))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  have hsum_eq : (∑ j : Fin d, x₀ j * xiOneClosedForm α Q t φ j) =
      ∑ j : Fin d, x₀ j * xiOne α Q t φ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [xiOne_eq_xiOneClosedForm hα hQ ht hφ j]
  simp_rw [hsum_eq]
  exact isBigO_exactBranchingLT_sub_firstOrder α hQ ht (fun j ↦ (hφ j).1.le) x₀

end PerturbativeLTTheorem

/-! ## Section 3: Single-Founder Specialization & Exact Single-Ancestor Conditional LT -/

section SingleAncestorLT

@[simp] theorem zetaZero_single {d : ℕ} (α t : ℝ) (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (x₀ : ℝ) : zetaZero α t φ (EuclideanSpace.single i x₀) = zetaOneAllele α x₀ t (φ i) := by
  rw [zetaZero_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji, zetaOneAllele_def]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Single-founder evaluation of `exactBranchingLT`. -/
theorem exactBranchingLT_single {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (x₀ : ℝ) :
    exactBranchingLT α γ t φ (EuclideanSpace.single i x₀) =
      Real.exp (-x₀ * backwardCharInit α γ t φ i) := by
  rw [exactBranchingLT_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Single-founder specialization of the first-order perturbative Laplace transform expansion
(Section 4.1, lines 403–408). -/
theorem isBigO_exactBranchingLT_single_sub_firstOrder {d : ℕ} (α : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 ≤ φ j) (i : Fin d) (x₀ : ℝ) :
    (fun θ ↦ exactBranchingLT α (mutationRateMatrix θ Q) t φ (EuclideanSpace.single i x₀) -
      Real.exp (-x₀ * φ i / (1 + φ i / fellerMu α t)) * (1 - θ * x₀ * xiOne α Q t φ i))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  have hmain := isBigO_exactBranchingLT_sub_firstOrder α hQ ht hφ (EuclideanSpace.single i x₀)
  have hsum : (∑ j : Fin d, (EuclideanSpace.single i x₀) j * xiOne α Q t φ j) =
      x₀ * xiOne α Q t φ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine hmain.congr_left fun θ ↦ ?_
  rw [hsum, zetaZero_single, zetaOneAllele_def]; ring

/-- Exact single-ancestor conditional survival Laplace transform. -/
noncomputable def zetaOneAncestorExact {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (t : ℝ) (φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - backwardCharInit α γ t φ i / fellerMu α t

/-- Definitional expansion of `zetaOneAncestorExact`. -/
theorem zetaOneAncestorExact_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (t : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    zetaOneAncestorExact α γ i t φ = 1 - backwardCharInit α γ t φ i / fellerMu α t := by rfl

/-- Unperturbed ($\gamma = 0$) evaluation of `zetaOneAncestorExact` to
`(1 + φ i / fellerMu α t)⁻¹` (Section 4.1, lines 421, 428). -/
theorem zetaOneAncestorExact_zero_gamma {d : ℕ} (α : ℝ) (i : Fin d) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 ≤ φ j) :
    zetaOneAncestorExact α 0 i t φ = (1 + φ i / fellerMu α t)⁻¹ := by
  rw [zetaOneAncestorExact_def, (backwardCharCurve_zero_gamma α ht hφ).2 i]
  set μ : ℝ := fellerMu α t; have hμ : 0 < μ := fellerMu_pos α ht
  have hμ0 : μ ≠ 0 := hμ.ne'; have hsum_ne : μ + φ i ≠ 0 := by linarith [hφ i, hμ]
  rw [show 1 + φ i / μ = (μ + φ i) / μ by field_simp, inv_div]; field_simp; ring

/-- Exact $x_0 \to 0^+$ single-ancestor conditional survival Laplace transform limit
(Section 4.1, line 417). -/
theorem tendsto_zetaOneAncestorExact {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) {t : ℝ} (ht : 0 < t) (φ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x₀ : ℝ ↦
        (exactBranchingLT α γ t φ (EuclideanSpace.single i x₀) -
          Real.exp (-x₀ * fellerMu α t)) / (1 - Real.exp (-x₀ * fellerMu α t)))
      (𝓝[>] 0) (𝓝 (zetaOneAncestorExact α γ i t φ)) := by
  set c : ℝ := backwardCharInit α γ t φ i
  set μ : ℝ := fellerMu α t; have hμ : 0 < μ := fellerMu_pos α ht
  have hslope_one_sub_exp : ∀ r : ℝ,
      Tendsto (fun x₀ : ℝ ↦ (1 - Real.exp (-x₀ * r)) / x₀) (𝓝[>] 0) (𝓝 r) := fun r ↦ by
    have hd : HasDerivAt (fun x₀ : ℝ ↦ 1 - Real.exp (-x₀ * r)) r 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).neg.mul_const r).exp).const_sub 1
    refine (hd.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ hx ↦ (hx : (0 : ℝ) < _).ne'))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x₀ _; simp [sub_zero, div_eq_mul_inv, mul_comm]
  have hnum : Tendsto (fun x₀ : ℝ ↦ (Real.exp (-x₀ * c) - Real.exp (-x₀ * μ)) / x₀)
      (𝓝[>] 0) (𝓝 (μ - c)) :=
    ((hslope_one_sub_exp μ).sub (hslope_one_sub_exp c)).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with x₀ _; ring
  have hquot := hnum.div (hslope_one_sub_exp μ) hμ.ne'
  rw [show (μ - c) / μ = zetaOneAncestorExact α γ i t φ by
    rw [zetaOneAncestorExact_def]; dsimp only [c, μ]
    have hμ0 : fellerMu α t ≠ 0 := hμ.ne'; field_simp] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  rw [exactBranchingLT_single]
  change ((Real.exp (-x₀ * c) - Real.exp (-x₀ * μ)) / x₀) / ((1 - Real.exp (-x₀ * μ)) / x₀) =
    (Real.exp (-x₀ * c) - Real.exp (-x₀ * μ)) / (1 - Real.exp (-x₀ * μ))
  have hx₀' : x₀ ≠ 0 := hx₀.ne'
  have hden_ne : 1 - Real.exp (-x₀ * μ) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx₀) hμ)).ne'
  field_simp

/-- First-order small-mutation perturbation expansion of `zetaOneAncestorExact`
(Section 4.1, line 421). -/
theorem isBigO_zetaOneAncestorExact_sub_firstOrder {d : ℕ} (α : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) (i : Fin d) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ j, 0 ≤ φ j) :
    (fun θ ↦ zetaOneAncestorExact α (mutationRateMatrix θ Q) i t φ -
      ((1 + φ i / fellerMu α t)⁻¹ - θ * xiOne α Q t φ i / fellerMu α t))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  have hproj : (fun θ ↦ (backwardCharInit α (mutationRateMatrix θ Q) t φ -
      (xiZero α t φ + θ • xiOne α Q t φ)) i) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).isBigO_comp _ _).trans
      (isBigO_backwardCharInit_sub_firstOrder α hQ ht hφ)
  refine (hproj.const_mul_left (-(fellerMu α t)⁻¹)).congr_left fun θ ↦ ?_
  simp only [zetaOneAncestorExact_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, xiZero_eq_div_fellerMu α ht]
  set μ : ℝ := fellerMu α t; have hμ : 0 < μ := fellerMu_pos α ht
  have hμ0 : μ ≠ 0 := hμ.ne'; have hsum_ne : μ + φ i ≠ 0 := by linarith [hφ i, hμ]
  rw [show 1 + φ i / μ = (μ + φ i) / μ by field_simp, inv_div]; field_simp; ring

end SingleAncestorLT

/-! ## Section 4: Appendix C Rescaled `tildeFOne` Decomposition -/

section RescaledTildeFOne

/-- Rescaled first-order single-ancestor Laplace perturbation
$\tilde{F}^{(1)}(\mathbf{s}) := -\xi_i^{(1)}(t, \mu(t)\mathbf{s}) / \mu(t)$
(Eq. (37), line 886). -/
noncomputable def tildeFOne {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (t : ℝ) (s : Fin d → ℝ) : ℝ :=
  -xiOne α Q t (WithLp.toLp 2 fun k ↦ fellerMu α t * s k) i / fellerMu α t

/-- Definitional expansion of `tildeFOne`. -/
theorem tildeFOne_def {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (t : ℝ) (s : Fin d → ℝ) : tildeFOne α Q i t s =
  -xiOne α Q t (WithLp.toLp 2 fun k ↦ fellerMu α t * s k) i / fellerMu α t := by rfl

/-- Closed-form sum representation of `tildeFOne` (Eq. (39),
lines 886–888). -/
theorem tildeFOne_eq_sum {d : ℕ} {α : ℝ} (hα : α ≠ 0) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) (i : Fin d) {t : ℝ} (ht : 0 < t) :
    let a : ℝ := Real.exp (α * t) - 1
    ∀ {s : Fin d → ℝ}, (∀ k, 0 < s k ∧ s k ≠ a) →
      tildeFOne α Q i t s = (-a / (2 * α * (1 + s i) ^ 2)) *
        ∑ j : Fin d, Q i j * (s j / (a - s j)) *
          (α * t * (a - s i) ^ 2 / a ^ 2 - ((s j - s i) ^ 2 / s j ^ 2) * Real.log (1 + s j)) := by
  intro a s hs
  let μ : ℝ := fellerMu α t; let E : ℝ := Real.exp (-α * t)
  have hμ_pos : 0 < μ := fellerMu_pos α ht
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'; have hE_ne : E ≠ 0 := (Real.exp_pos _).ne'
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rcases lt_or_gt_of_ne hα with h | h
    · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht)).ne
    · exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos h ht)).ne'
  have hμ_formula : μ = 2 * α / (a * E) := by
    have hE_mul : Real.exp (α * t) * E = 1 := by
      dsimp only [E]; rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero]
    dsimp only [μ, a]; rw [fellerMu_of_ne_zero hα, eq_inv_of_mul_eq_one_left hE_mul]; field_simp
  let φ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ μ * s k
  have h2α_div_φ : ∀ k : Fin d, 2 * α / φ k = (a / s k) * E := fun k ↦ by
    change 2 * α / (μ * s k) = (a / s k) * E
    have hsk : s k ≠ 0 := (hs k).1.ne'; rw [hμ_formula]; field_simp
  have hφ_cond : ∀ k : Fin d, 0 < φ k ∧ 2 * α / φ k ≠ E := fun k ↦ by
    refine ⟨mul_pos hμ_pos (hs k).1, ?_⟩
    rw [h2α_div_φ k]; intro heq
    exact (hs k).2 ((div_eq_one_iff_eq (hs k).1.ne').mp
      (mul_right_cancel₀ hE_ne (by simpa using heq))).symm
  rw [tildeFOne_def]; change -xiOne α Q t φ i / μ = _
  rw [xiOne_eq_xiOneClosedForm hα hQ ht hφ_cond i, xiOneClosedForm_def]
  have hφ_div_μ : ∀ k : Fin d, φ k / μ = s k := fun k ↦ mul_div_cancel_left₀ (s k) hμ_ne
  have hφi_div_2α : φ i / (2 * α) = s i / (a * E) := by
    change μ * s i / (2 * α) = s i / (a * E); rw [hμ_formula]; field_simp
  have hsi_ne : s i ≠ 0 := (hs i).1.ne'
  have h1si : (1 + s i) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [(hs i).1])
  rw [hφi_div_2α, hφ_div_μ i]
  rw [show -(((s i / (a * E)) ^ 2 / (1 + s i) ^ 2) *
      ∑ j : Fin d, Q i j * (1 / (2 * α / φ j - E)) * ((2 * α / φ i - E) ^ 2 * (α * t) -
        (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / μ))) / μ =
      ∑ j : Fin d, ((s i / (a * E)) ^ 2 / (1 + s i) ^ 2) *
        (Q i j * (1 / (2 * α / φ j - E)) * ((2 * α / φ i - E) ^ 2 * (α * t) -
          (2 * α / φ i - 2 * α / φ j) ^ 2 * Real.log (1 + φ j / μ))) * (-1 / μ) by
    rw [← Finset.sum_mul, Finset.mul_sum]; ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h2α_div_φ j, h2α_div_φ i, hφ_div_μ j, hμ_formula]
  generalize (a : ℝ) = a' at ha_ne hs ⊢; generalize (E : ℝ) = E' at hE_ne ⊢
  have hsj_ne : s j ≠ 0 := (hs j).1.ne'
  have hasj_ne : a' - s j ≠ 0 := sub_ne_zero.mpr (hs j).2.symm
  have hden_j_ne : ((a' - s j) / s j) * E' ≠ 0 :=
    mul_ne_zero (div_ne_zero hasj_ne hsj_ne) hE_ne
  rw [show (a' / s j) * E' - E' = ((a' - s j) / s j) * E' by field_simp]; field_simp

/-- Diagonal Laplace-space component $\tilde{T}_1(s_i)$ (Eq. (42), line 907). -/
noncomputable def tildeT1 (a t si : ℝ) : ℝ := -(t / (2 * a)) * (si * (a - si) / (1 + si) ^ 2)

/-- Definitional expansion of `tildeT1`. -/
theorem tildeT1_def (a t si : ℝ) :
    tildeT1 a t si = -(t / (2 * a)) * (si * (a - si) / (1 + si) ^ 2) := by rfl

/-- First off-diagonal Laplace-space component $\tilde{T}_2(s_i, s_j)$ (Eq. (42),
line 910). -/
noncomputable def tildeT2 (a t si sj : ℝ) : ℝ :=
  -(t / (2 * a)) * ((a - si) ^ 2 / (1 + si) ^ 2) * (sj / (a - sj))

/-- Definitional expansion of `tildeT2`. -/
theorem tildeT2_def (a t si sj : ℝ) :
    tildeT2 a t si sj = -(t / (2 * a)) * ((a - si) ^ 2 / (1 + si) ^ 2) * (sj / (a - sj)) := by rfl

/-- Logarithmic off-diagonal Laplace-space component $\tilde{T}_3(s_i, s_j)$ (Eq. (42),
line 914). -/
noncomputable def tildeT3 (α a si sj : ℝ) : ℝ :=
  (a / (2 * α * (1 + si) ^ 2)) * (1 / (a - sj)) * ((sj - si) ^ 2 / sj) * Real.log (1 + sj)

/-- Definitional expansion of `tildeT3`. -/
theorem tildeT3_def (α a si sj : ℝ) : tildeT3 α a si sj =
    (a / (2 * α * (1 + si) ^ 2)) * (1 / (a - sj)) * ((sj - si) ^ 2 / sj) * Real.log (1 + sj) := by
  rfl

/-- Partial-fraction decomposition in $s_j$ of `tildeT3` (Appendix C,
line 915). -/
theorem tildeT3_eq_partialFractions (α : ℝ) {a si sj : ℝ} (ha : a ≠ 0) (hsi : -1 < si)
    (hsj0 : sj ≠ 0) (hsja : sj ≠ a) :
    tildeT3 α a si sj = -(a / (2 * α * (1 + si) ^ 2)) *
      (1 + (a - 2 * si + si ^ 2 / a) / (sj - a) - (si ^ 2 / a) / sj) * Real.log (1 + sj) := by
  rw [tildeT3_def]
  by_cases hα : α = 0
  · subst hα; simp
  · have h1si : 1 + si ≠ 0 := by linarith
    have hasj : a - sj ≠ 0 := sub_ne_zero.mpr hsja.symm
    have hsja' : sj - a ≠ 0 := sub_ne_zero.mpr hsja
    field_simp; ring

/-- Decomposition of `tildeFOne` into `tildeT1`, `tildeT2`, and `tildeT3`
(Eqs. (39)–(42), lines 902–916). -/
theorem tildeFOne_eq_parts {d : ℕ} {α : ℝ} (hα : α ≠ 0) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) (i : Fin d) {t : ℝ} (ht : 0 < t) :
    let a : ℝ := Real.exp (α * t) - 1
    ∀ {s : Fin d → ℝ}, (∀ k, 0 < s k ∧ s k ≠ a) →
      tildeFOne α Q i t s = Q i i * tildeT1 a t (s i) +
        ∑ j ∈ Finset.univ.erase i, Q i j * (tildeT2 a t (s i) (s j) + tildeT3 α a (s i) (s j)) := by
  intro a s hs
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rcases lt_or_gt_of_ne hα with h | h
    · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht)).ne
    · exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos h ht)).ne'
  have hsum := tildeFOne_eq_sum hα hQ i ht hs
  change tildeFOne α Q i t s = (-a / (2 * α * (1 + s i) ^ 2)) *
    ∑ j : Fin d, Q i j * (s j / (a - s j)) *
      (α * t * (a - s i) ^ 2 / a ^ 2 - ((s j - s i) ^ 2 / s j ^ 2) * Real.log (1 + s j)) at hsum
  rw [hsum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  generalize (a : ℝ) = a' at ha_ne hs ⊢
  have h1si : (1 + s i) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [(hs i).1])
  have hdiag : (-a' / (2 * α * (1 + s i) ^ 2)) *
      (Q i i * (s i / (a' - s i)) * (α * t * (a' - s i) ^ 2 / a' ^ 2 -
        ((s i - s i) ^ 2 / s i ^ 2) * Real.log (1 + s i))) = Q i i * tildeT1 a' t (s i) := by
    simp only [tildeT1_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_mul, sub_zero]
    have hasi : a' - s i ≠ 0 := sub_ne_zero.mpr (hs i).2.symm
    field_simp
  rw [hdiag]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tildeT2_def, tildeT3_def]
  have hsj : s j ≠ 0 := (hs j).1.ne'
  have hasj : a' - s j ≠ 0 := sub_ne_zero.mpr (hs j).2.symm
  field_simp; ring

end RescaledTildeFOne

end Papers.arxiv_2610_05804
