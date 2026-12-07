module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vajahat Karim Khan, "A Time-Varying
   Coefficient-Based Fixed-Time Neurodynamic Approach for Generalized Monotone Inclusion
   Problems and Its Applications", arXiv:2610.05142v1, https://arxiv.org/abs/2610.05142v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2610_05142.Preliminaries
public import Papers.arxiv_2610_05142.LyapunovComparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Nominal and Fixed-Time Time-Varying Neurodynamic Models (`arXiv:2610.05142`, Section 3)

Lean 4 formalization under standard Lean axioms of Section 3 (`\label{ICFxTsec3}`): nominal and
fixed-time neurodynamic models (`nominalTVCNDM`, `fxtTVCNDM`, `fxtUnitDir`), model reductions
(`\label{reduemodel}`), equilibrium equivalences (Propositions 1–3), residual coercivity
(Remark 5), global forward well-posedness (Proposition 4), and fixed-time convergence (Theorem 2
and Corollary 1, cases (i)–(iv), eqs. (`T1`)–(`T4`)). Note: eq. (10) in the source repeats
$\phi_1(s)$ in the second term of $\theta(w, s)$; eqs. (11), (18), and (25) use $\phi_2(s)$, and
`fxtGainCoeff` follows $\phi_2(s)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_05142

/-! ### 1. Nominal Time-Varying Neurodynamic Model and Proposition 1 -/

section NominalModel

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Nominal time-varying coefficient-based neurodynamic model
$\dot{w}(s) = -\sigma(s)(w(s) - \mathscr{R}_{\mu \mathcal{P}}(w(s) - \mu \mathcal{Q}(w(s))))$. -/
@[expose] noncomputable def nominalTVCNDM (P : H → Set H) (Q : H → H) (μ : ℝ) (σ : ℝ → ℝ)
    (s : ℝ) (w : H) : H := -(σ s) • (w - fbOp P Q μ w)

/-- Definitional unfolding of `nominalTVCNDM`. -/
theorem nominalTVCNDM_def (P : H → Set H) (Q : H → H) (μ : ℝ) (σ : ℝ → ℝ) :
    nominalTVCNDM P Q μ σ = fun s w ↦ -(σ s) • (w - fbOp P Q μ w) := rfl

/-- Pointwise evaluation formula for `nominalTVCNDM`. -/
@[simp, grind =] theorem nominalTVCNDM_apply (P : H → Set H) (Q : H → H) (μ : ℝ) (σ : ℝ → ℝ)
    (s : ℝ) (w : H) : nominalTVCNDM P Q μ σ s w = -(σ s) • (w - fbOp P Q μ w) := rfl

end NominalModel

section Proposition1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward implication of Proposition 1 without maximality: every solution $w^*$ of
$0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ is an equilibrium of `nominalTVCNDM P Q μ σ` after
$s_0$. -/
theorem isEquilibriumAfter_nominalTVCNDM_of_isInclusionSolution {P : H → Set H} {Q : H → H}
    {piP μ s₀ : ℝ} {σ : ℝ → ℝ} {wStar : H} (hP : IsPiMonotone piP P) (hμ : 0 < μ)
    (h1μ : 0 < 1 + μ * piP) (hsol : IsInclusionSolution P Q wStar) :
    IsEquilibriumAfter (nominalTVCNDM P Q μ σ) s₀ wStar := by
  have hw_mem := (isInclusionSolution_iff_mem_setResolvent hμ.ne').mp hsol
  have hfix : fbOp P Q μ wStar = wStar :=
    (isAtMostSingleValued_setResolvent_of_isPiMonotone hP hμ h1μ) _
      (MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists
        ⟨wStar, MonotoneOperator.mem_setResolvent_iff.mp hw_mem⟩)) hw_mem
  intro s _; rw [nominalTVCNDM_apply, hfix, sub_self, smul_zero]

/-- **Proposition 1**: on a real Hilbert space, under maximal $\Pi_{\mathcal{P}}$-monotonicity
with $\mu > 0$, $1 + \mu \Pi_{\mathcal{P}} > 0$, and $\sigma(s) \ne 0$ for $s > s_0$,
$0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ iff $w^*$ is an equilibrium of `nominalTVCNDM`
after $s_0$. -/
theorem isInclusionSolution_iff_isEquilibriumAfter_nominalTVCNDM [CompleteSpace H]
    {P : H → Set H} {Q : H → H} {piP μ s₀ : ℝ} {σ : ℝ → ℝ} {wStar : H}
    (hP : IsMaximalPiMonotone piP P) (hμ : 0 < μ) (h1μ : 0 < 1 + μ * piP)
    (hσ : ∀ s > s₀, σ s ≠ 0) :
    IsInclusionSolution P Q wStar ↔ IsEquilibriumAfter (nominalTVCNDM P Q μ σ) s₀ wStar := by
  refine ⟨isEquilibriumAfter_nominalTVCNDM_of_isInclusionSolution hP.isPiMonotone hμ h1μ,
    fun heq ↦ ?_⟩
  rcases smul_eq_zero.mp (heq (s₀ + 1) (lt_add_one s₀)) with hσ_zero | hsub_zero
  · exact False.elim (hσ (s₀ + 1) (lt_add_one s₀) (neg_eq_zero.mp hσ_zero))
  · exact (hP.isInclusionSolution_iff_fbOp_eq hμ h1μ).mpr (sub_eq_zero.mp hsub_zero).symm

/-- Proposition 1 specialized to `IsStandingAssumption`. -/
theorem IsStandingAssumption.isInclusionSolution_iff_isEquilibriumAfter_nominalTVCNDM
    [CompleteSpace H] {P : H → Set H} {Q : H → H} {piP piQ ξ μ s₀ : ℝ} {σ : ℝ → ℝ}
    {wStar : H} (h : IsStandingAssumption P Q piP piQ ξ μ) (hσ : ∀ s > s₀, σ s ≠ 0) :
    IsInclusionSolution P Q wStar ↔ IsEquilibriumAfter (nominalTVCNDM P Q μ σ) s₀ wStar :=
  _root_.Papers.arxiv_2610_05142.isInclusionSolution_iff_isEquilibriumAfter_nominalTVCNDM
    h.isMaximalPiMonotone h.mu_pos h.one_add_mul_pos hσ

end Proposition1

/-! ### 2. Fixed-Time TVCNDM, Unit-Direction Form, and Model Reductions -/

section FxTModel

variable {H : Type*} [NormedAddCommGroup H]

private lemma div_rpow_one_sub_mul {a r lam : ℝ} (hr : 0 < r) :
    a / r ^ (1 - lam) * r = a * r ^ lam := by
  rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hr _).ne',
    mul_assoc, ← Real.rpow_add hr, show lam + (1 - lam) = 1 by ring, Real.rpow_one]

section GainDef

/-- Time-varying bi-exponent gain coefficient $\theta(w, s)$ of the fixed-time neurodynamic model:
$\phi_1(s) / \|w - \Psi(w)\|^{1 - \lambda_1} + \phi_2(s) / \|w - \Psi(w)\|^{1 - \lambda_2}$ for
$w \notin \mathrm{Fix}(\Psi)$, and $0$ for $w \in \mathrm{Fix}(\Psi)$. -/
@[expose] noncomputable def fxtGainCoeff (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    (w : H) (s : ℝ) : ℝ := by
  classical
  exact if w ∈ Function.fixedPoints Ψ then 0
    else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂)

/-- Definitional unfolding of `fxtGainCoeff`. -/
theorem fxtGainCoeff_def (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) :
    fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ = fun w s ↦ by
      classical
      exact if w ∈ Function.fixedPoints Ψ then 0
        else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂) := rfl

/-- Pointwise evaluation formula for `fxtGainCoeff`. -/
@[simp, grind =] theorem fxtGainCoeff_apply (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    (w : H) (s : ℝ) :
    fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s = by
      classical
      exact if w ∈ Function.fixedPoints Ψ then 0
        else φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂) := rfl

end GainDef

/-- On $\mathrm{Fix}(\Psi)$, `fxtGainCoeff` vanishes. -/
theorem fxtGainCoeff_of_mem_fixedPoints {Ψ : H → H} (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    {w : H} (hw : w ∈ Function.fixedPoints Ψ) (s : ℝ) :
    fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s = 0 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

/-- Off $\mathrm{Fix}(\Psi)$, `fxtGainCoeff` equals the sum of the two power-law gain ratios. -/
theorem fxtGainCoeff_of_not_mem_fixedPoints {Ψ : H → H} (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    {w : H} (hw : w ∉ Function.fixedPoints Ψ) (s : ℝ) :
    fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s =
      φ₁ s / ‖w - Ψ w‖ ^ (1 - lam₁) + φ₂ s / ‖w - Ψ w‖ ^ (1 - lam₂) := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hw

/-- Strict positivity of `fxtGainCoeff` off $\mathrm{Fix}(\Psi)$ when
$\phi_1(s), \phi_2(s) > 0$. -/
theorem fxtGainCoeff_pos {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} (lam₁ lam₂ : ℝ)
    {w : H} (hw : w ∉ Function.fixedPoints Ψ) {s : ℝ} (hφ₁ : 0 < φ₁ s) (hφ₂ : 0 < φ₂ s) :
    0 < fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s := by
  have hr : 0 < ‖w - Ψ w‖ := norm_sub_pos_iff.mpr fun h ↦ hw h.symm
  rw [fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw]
  exact add_pos (div_pos hφ₁ (Real.rpow_pos_of_pos hr _))
    (div_pos hφ₂ (Real.rpow_pos_of_pos hr _))

/-- Nonnegativity of `fxtGainCoeff` when $\phi_1(s) \ge 0$ and $\phi_2(s) \ge 0$. -/
theorem fxtGainCoeff_nonneg {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} (lam₁ lam₂ : ℝ) (w : H) {s : ℝ}
    (hφ₁ : 0 ≤ φ₁ s) (hφ₂ : 0 ≤ φ₂ s) :
    0 ≤ fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s := by
  by_cases hw : w ∈ Function.fixedPoints Ψ
  · rw [fxtGainCoeff_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw]
  · rw [fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw]
    exact add_nonneg (div_nonneg hφ₁ (Real.rpow_nonneg (norm_nonneg _) _))
      (div_nonneg hφ₂ (Real.rpow_nonneg (norm_nonneg _) _))

section VectorField

variable [NormedSpace ℝ H]

/-- Fixed-time neurodynamic model $\dot{w} = -\theta(w, s)(w - \Psi(w))$. -/
@[expose] noncomputable def fxtTVCNDM (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    (s : ℝ) (w : H) : H := -(fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s) • (w - Ψ w)

/-- Definitional unfolding of `fxtTVCNDM`. -/
theorem fxtTVCNDM_def (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) :
    fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ =
      fun s w ↦ -(fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s) • (w - Ψ w) := rfl

/-- Pointwise evaluation formula for `fxtTVCNDM`. -/
@[simp, grind =] theorem fxtTVCNDM_apply (Ψ : H → H) (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    (s : ℝ) (w : H) :
    fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w = -(fxtGainCoeff Ψ φ₁ φ₂ lam₁ lam₂ w s) • (w - Ψ w) := rfl

/-- On $\mathrm{Fix}(\Psi)$, the vector field `fxtTVCNDM` vanishes. -/
theorem fxtTVCNDM_of_mem_fixedPoints {Ψ : H → H} (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    {w : H} (hw : w ∈ Function.fixedPoints Ψ) (s : ℝ) :
    fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w = 0 := by
  rw [fxtTVCNDM_apply, fxtGainCoeff_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw, neg_zero, zero_smul]

/-- Off $\mathrm{Fix}(\Psi)$, `fxtTVCNDM` expands in power-law form. -/
theorem fxtTVCNDM_of_not_mem_fixedPoints {Ψ : H → H} (φ₁ φ₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
    {w : H} (hw : w ∉ Function.fixedPoints Ψ) (s : ℝ) :
    fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w =
      -(φ₁ s * ‖w - Ψ w‖ ^ (lam₁ - 1) + φ₂ s * ‖w - Ψ w‖ ^ (lam₂ - 1)) • (w - Ψ w) := by
  have hr : 0 < ‖w - Ψ w‖ := norm_sub_pos_iff.mpr fun h ↦ hw h.symm
  rw [fxtTVCNDM_apply, fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hr.le, neg_sub]

/-- Exact norm formula for `fxtTVCNDM` when $\lambda_1, \lambda_2 > 0$ and
$\phi_1(s), \phi_2(s) \ge 0$. -/
theorem norm_fxtTVCNDM_eq {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hφ₁ : 0 ≤ φ₁ s) (hφ₂ : 0 ≤ φ₂ s) (w : H) :
    ‖fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w‖ =
      φ₁ s * ‖w - Ψ w‖ ^ lam₁ + φ₂ s * ‖w - Ψ w‖ ^ lam₂ := by
  by_cases hw : w ∈ Function.fixedPoints Ψ
  · rw [fxtTVCNDM_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw, norm_zero, sub_eq_zero.mpr hw.symm,
      norm_zero, Real.zero_rpow hlam₁.ne', Real.zero_rpow hlam₂.ne']; ring
  · have hr : 0 < ‖w - Ψ w‖ := norm_sub_pos_iff.mpr fun h ↦ hw h.symm
    rw [fxtTVCNDM_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (fxtGainCoeff_nonneg lam₁ lam₂ w hφ₁ hφ₂),
      fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw, add_mul,
      div_rpow_one_sub_mul hr, div_rpow_one_sub_mul hr]

/-- Normalized residual direction $\Sigma(w) = \|w - \Psi(w)\|^{-1} (w - \Psi(w))$. -/
@[expose] noncomputable def fxtUnitDir (Ψ : H → H) (w : H) : H := (‖w - Ψ w‖)⁻¹ • (w - Ψ w)

/-- Definitional unfolding of `fxtUnitDir`. -/
theorem fxtUnitDir_def (Ψ : H → H) : fxtUnitDir Ψ = fun w ↦ (‖w - Ψ w‖)⁻¹ • (w - Ψ w) := rfl

/-- Pointwise evaluation formula for `fxtUnitDir`. -/
@[simp, grind =] theorem fxtUnitDir_apply (Ψ : H → H) (w : H) :
    fxtUnitDir Ψ w = (‖w - Ψ w‖)⁻¹ • (w - Ψ w) := rfl

/-- Off $\mathrm{Fix}(\Psi)$, `fxtUnitDir Ψ w` is a unit vector. -/
theorem norm_fxtUnitDir_of_not_mem_fixedPoints {Ψ : H → H} {w : H}
    (hw : w ∉ Function.fixedPoints Ψ) : ‖fxtUnitDir Ψ w‖ = 1 := by
  have hr : 0 < ‖w - Ψ w‖ := norm_sub_pos_iff.mpr fun h ↦ hw h.symm
  rw [fxtUnitDir_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_cancel₀ hr.ne']

/-- Unit-direction reformulation of `fxtTVCNDM` (eqs. (11)–(12)) whenever $\phi_1(s) \ne 0$ and
$\lambda_1 > 0$. -/
theorem fxtTVCNDM_eq_unitDir {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s : ℝ}
    (hφ₁ : φ₁ s ≠ 0) (hlam₁ : 0 < lam₁) (w : H) :
    fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w =
      -(φ₁ s) • (‖w - Ψ w‖ ^ lam₁ • fxtUnitDir Ψ w +
        (φ₂ s / φ₁ s * ‖w - Ψ w‖ ^ (lam₂ - lam₁)) • (‖w - Ψ w‖ ^ lam₁ • fxtUnitDir Ψ w)) := by
  by_cases hw : w ∈ Function.fixedPoints Ψ
  · simp [sub_eq_zero.mpr hw.symm, Real.zero_rpow hlam₁.ne']
  · have hr : 0 < ‖w - Ψ w‖ := norm_sub_pos_iff.mpr fun h ↦ hw h.symm
    have hunit : ‖w - Ψ w‖ ^ lam₁ • fxtUnitDir Ψ w = ‖w - Ψ w‖ ^ (lam₁ - 1) • (w - Ψ w) := by
      rw [fxtUnitDir_apply, smul_smul, ← Real.rpow_neg_one ‖w - Ψ w‖, ← Real.rpow_add hr,
        ← sub_eq_add_neg]
    have hpow : φ₂ s / φ₁ s * ‖w - Ψ w‖ ^ (lam₂ - lam₁) * ‖w - Ψ w‖ ^ (lam₁ - 1) =
        φ₂ s / φ₁ s * ‖w - Ψ w‖ ^ (lam₂ - 1) := by
      rw [mul_assoc, ← Real.rpow_add hr]; congr 2; ring
    rw [fxtTVCNDM_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw, hunit, smul_smul, ← add_smul,
      smul_smul, hpow]
    congr 2; field_simp

/-- Remark (i): specialization of the unit-direction form at $\phi_2 \equiv 1$. -/
theorem fxtTVCNDM_unitDir_of_phi2_eq_one {Ψ : H → H} {φ₁ : ℝ → ℝ} {lam₁ lam₂ s : ℝ}
    (hφ₁ : φ₁ s ≠ 0) (hlam₁ : 0 < lam₁) (w : H) :
    fxtTVCNDM Ψ φ₁ (fun _ ↦ 1) lam₁ lam₂ s w =
      -(φ₁ s) • (‖w - Ψ w‖ ^ lam₁ • fxtUnitDir Ψ w +
        ((φ₁ s)⁻¹ * ‖w - Ψ w‖ ^ (lam₂ - lam₁)) • (‖w - Ψ w‖ ^ lam₁ • fxtUnitDir Ψ w)) := by
  simpa only [one_div] using fxtTVCNDM_eq_unitDir (φ₂ := fun _ ↦ 1) hφ₁ hlam₁ w

/-- Remark (ii): when $\phi_2 \equiv 0$, $\phi_1 \equiv \sigma$, and $\lambda_1 = 1$,
`fxtTVCNDM` reduces to the autonomous linear model $\dot{w} = -\sigma(w - \Psi(w))$. -/
theorem fxtTVCNDM_eq_const_linear (Ψ : H → H) (σ lam₂ s : ℝ) (w : H) :
    fxtTVCNDM Ψ (fun _ ↦ σ) (fun _ ↦ 0) 1 lam₂ s w = -(σ • (w - Ψ w)) := by
  by_cases hw : w ∈ Function.fixedPoints Ψ
  · rw [fxtTVCNDM_of_mem_fixedPoints _ _ _ _ hw, sub_eq_zero.mpr hw.symm, smul_zero, neg_zero]
  · rw [fxtTVCNDM_of_not_mem_fixedPoints _ _ _ _ hw]; simp [neg_smul]

/-- Remark (ii) on $\Psi = \mathrm{fbOp}\ P\ Q\ \mu$: reduction to `nominalTVCNDM` with constant
gain $\sigma$. -/
theorem fxtTVCNDM_eq_nominalTVCNDM_const (P : H → Set H) (Q : H → H) (μ σ lam₂ s : ℝ) (w : H) :
    fxtTVCNDM (fbOp P Q μ) (fun _ ↦ σ) (fun _ ↦ 0) 1 lam₂ s w =
      nominalTVCNDM P Q μ (fun _ ↦ σ) s w := by
  rw [fxtTVCNDM_eq_const_linear, nominalTVCNDM_apply, neg_smul]

end VectorField

end FxTModel

/-! ### 3. Equilibrium Equivalence: Propositions 2 and 3 -/

section Propositions2And3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of equilibria of `fxtTVCNDM` after $s_0$ as fixed points of $\Psi$ whenever
$\phi_1(s) > 0$ and $\phi_2(s) > 0$ for $s > s_0$. -/
theorem isEquilibriumAfter_fxtTVCNDM_iff_mem_fixedPoints {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ}
    {lam₁ lam₂ s₀ : ℝ} {wStar : H} (hφ₁ : ∀ s > s₀, 0 < φ₁ s) (hφ₂ : ∀ s > s₀, 0 < φ₂ s) :
    IsEquilibriumAfter (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ wStar ↔
      wStar ∈ Function.fixedPoints Ψ := by
  refine ⟨fun heq ↦ ?_, fun hfix _ _ ↦ fxtTVCNDM_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hfix _⟩
  by_contra hnot
  have hs1 : s₀ < s₀ + 1 := lt_add_one s₀
  have hpos := fxtGainCoeff_pos lam₁ lam₂ hnot (hφ₁ (s₀ + 1) hs1) (hφ₂ (s₀ + 1) hs1)
  rcases smul_eq_zero.mp (heq (s₀ + 1) hs1) with hcoeff | hsub
  · linarith [neg_eq_zero.mp hcoeff]
  · exact hnot (sub_eq_zero.mp hsub).symm

/-- **Proposition 2**: when $\sigma(s) \ne 0$, $\phi_1(s) > 0$, and $\phi_2(s) > 0$ for all
$s > s_0$, the fixed-time model `fxtTVCNDM` and the nominal model `nominalTVCNDM` share the
exact same equilibrium points after $s_0$. -/
theorem isEquilibriumAfter_fxtTVCNDM_iff_nominalTVCNDM {P : H → Set H} {Q : H → H}
    {μ s₀ lam₁ lam₂ : ℝ} {σ φ₁ φ₂ : ℝ → ℝ} {wStar : H}
    (hσ : ∀ s > s₀, σ s ≠ 0) (hφ₁ : ∀ s > s₀, 0 < φ₁ s) (hφ₂ : ∀ s > s₀, 0 < φ₂ s) :
    IsEquilibriumAfter (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) s₀ wStar ↔
      IsEquilibriumAfter (nominalTVCNDM P Q μ σ) s₀ wStar := by
  rw [isEquilibriumAfter_fxtTVCNDM_iff_mem_fixedPoints hφ₁ hφ₂]
  refine ⟨fun hfix _ _ ↦ ?_, fun heq ↦ ?_⟩
  · have hΨw : fbOp P Q μ wStar = wStar := hfix
    rw [nominalTVCNDM_apply, hΨw, sub_self, smul_zero]
  · have hs1 : s₀ < s₀ + 1 := lt_add_one s₀
    rcases smul_eq_zero.mp (heq (s₀ + 1) hs1) with hσ_zero | hsub
    · exact False.elim (hσ (s₀ + 1) hs1 (neg_eq_zero.mp hσ_zero))
    · exact (sub_eq_zero.mp hsub).symm

/-- **Proposition 3**: under `IsStandingAssumption` on a real Hilbert space, when $\phi_1(s) > 0$
and $\phi_2(s) > 0$ for $s > s_0$, $w^*$ solves $0 \in \mathcal{P}(w^*) + \mathcal{Q}(w^*)$ iff
$w^*$ is an equilibrium point of `fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂` after $s_0$. -/
theorem isInclusionSolution_iff_isEquilibriumAfter_fxtTVCNDM [CompleteSpace H]
    {P : H → Set H} {Q : H → H} {piP piQ ξ μ s₀ lam₁ lam₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} {wStar : H}
    (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hφ₁ : ∀ s > s₀, 0 < φ₁ s) (hφ₂ : ∀ s > s₀, 0 < φ₂ s) :
    IsInclusionSolution P Q wStar ↔
      IsEquilibriumAfter (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) s₀ wStar :=
  (h.isMaximalPiMonotone.isInclusionSolution_iff_mem_fixedPoints_fbOp
    h.mu_pos h.one_add_mul_pos).trans
    (isEquilibriumAfter_fxtTVCNDM_iff_mem_fixedPoints hφ₁ hφ₂).symm

end Propositions2And3

/-! ### 4. Residual Inner-Product Bound (Remark 5) and Well-Posedness (Proposition 4) -/

section WellPosedness

section CoerciveRemark

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Remark 5 (contraction form)**: if $\Psi : H \to H$ is $\aleph$-Lipschitz with $\aleph < 1$
and $\Psi(w^*) = w^*$, then
$\langle w - w^*, w - \Psi(w) \rangle = \|w - w^*\|^2 + \langle w - w^*, w^* - \Psi(w) \rangle \ge
(1 - \aleph)\|w - w^*\|^2 > 0$ for all $w \ne w^*$. -/
theorem inner_sub_fbOp_ge_of_contraction {Ψ : H → H} {ℵ : ℝ} (hℵ : ℵ < 1)
    (hΨ : ∀ w₁ w₂ : H, ‖Ψ w₁ - Ψ w₂‖ ≤ ℵ * ‖w₁ - w₂‖) {wStar : H}
    (hfix : wStar ∈ Function.fixedPoints Ψ) (w : H) :
    ⟪w - wStar, w - Ψ w⟫ = ‖w - wStar‖ ^ 2 + ⟪w - wStar, wStar - Ψ w⟫ ∧
      -ℵ * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, wStar - Ψ w⟫ ∧
      (1 - ℵ) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, w - Ψ w⟫ ∧
      (w ≠ wStar → 0 < ⟪w - wStar, w - Ψ w⟫) := by
  have heq : ⟪w - wStar, w - Ψ w⟫ = ‖w - wStar‖ ^ 2 + ⟪w - wStar, wStar - Ψ w⟫ := by
    rw [show w - Ψ w = (w - wStar) + (wStar - Ψ w) by abel, inner_add_right,
      real_inner_self_eq_norm_sq]
  have hbounds := fixedPoint_residual_bounds_of_norm_sub_le hΨ hfix w
  have hcoerc : (1 - ℵ) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, w - Ψ w⟫ := by
    rw [real_inner_comm]; exact hbounds.2.1
  exact ⟨heq, by linarith, hcoerc, fun hne ↦
    (mul_pos (sub_pos.mpr hℵ) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))).trans_le hcoerc⟩

/-- **Remark 5 under `IsStandingAssumption`**: on a real Hilbert space, for
$w^* = \mathrm{uniqueInclusionSolution}\ h$, $\langle w - w^*, w - \Psi(w) \rangle \ge
(1 - \aleph)\|w - w^*\|^2 > 0$ for all $w \ne w^*$. -/
theorem IsStandingAssumption.inner_sub_fbOp_ge_and_pos [CompleteSpace H]
    {P : H → Set H} {Q : H → H} {piP piQ ξ μ : ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ) (w : H) :
    let ℵ := fbStrictContractionConst piP piQ ξ μ
    let wStar := uniqueInclusionSolution h
    ⟪w - wStar, w - fbOp P Q μ w⟫ = ‖w - wStar‖ ^ 2 + ⟪w - wStar, wStar - fbOp P Q μ w⟫ ∧
      -ℵ * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, wStar - fbOp P Q μ w⟫ ∧
      (1 - ℵ) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, w - fbOp P Q μ w⟫ ∧
      (w ≠ wStar → 0 < ⟪w - wStar, w - fbOp P Q μ w⟫) := by
  intro ℵ wStar
  obtain ⟨hℵ_mem, hc_le⟩ :=
    fbStrictContractionConst_mem_Ioo_and_ge h.mu_pos h.one_add_mul_pos h.quad_cond_pos
  exact inner_sub_fbOp_ge_of_contraction hℵ_mem.2
    (fun w₁ w₂ ↦ (h.norm_fbOp_sub_le w₁ w₂).trans
      (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)))
    (fbOp_uniqueInclusionSolution h) w

end CoerciveRemark

section ContinuityAndLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma continuousWithinAt_uncurry_fxtTVCNDM_of_mem_fixedPoints {Ψ : H → H}
    {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s₀ s : ℝ} {w : H}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hs : s ∈ Set.Ici s₀) (hw_fix : Ψ w = w) (hΨ_at : ContinuousAt Ψ w) :
    ContinuousWithinAt (Function.uncurry (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂))
      (Set.Ici s₀ ×ˢ Set.univ) (s, w) := by
  have hsub : Tendsto (fun p : ℝ × H ↦ p.2 - Ψ p.2)
      (𝓝[Set.Ici s₀ ×ˢ Set.univ] (s, w)) (𝓝 (w - Ψ w)) :=
    (continuous_snd.continuousWithinAt).sub (hΨ_at.comp continuousAt_snd).continuousWithinAt
  rw [hw_fix, sub_self] at hsub
  have hres : Tendsto (fun p : ℝ × H ↦ ‖p.2 - Ψ p.2‖)
      (𝓝[Set.Ici s₀ ×ˢ Set.univ] (s, w)) (𝓝 0) := by simpa using hsub.norm
  have hfst : MapsTo Prod.fst (Set.Ici s₀ ×ˢ (Set.univ : Set H)) (Set.Ici s₀) := fun _ hp ↦ hp.1
  have hnorm_lim : Tendsto (fun p : ℝ × H ↦
      |φ₁ p.1| * ‖p.2 - Ψ p.2‖ ^ lam₁ + |φ₂ p.1| * ‖p.2 - Ψ p.2‖ ^ lam₂)
      (𝓝[Set.Ici s₀ ×ˢ Set.univ] (s, w)) (𝓝 0) := by
    simpa [Real.zero_rpow hlam₁.ne', Real.zero_rpow hlam₂.ne'] using
      ((((hφ₁ s hs).comp continuousWithinAt_fst hfst).abs).tendsto.mul
        (hres.rpow_const (Or.inr hlam₁.le))).add
        ((((hφ₂ s hs).comp continuousWithinAt_fst hfst).abs).tendsto.mul
          (hres.rpow_const (Or.inr hlam₂.le)))
  rw [ContinuousWithinAt, Function.uncurry_apply_pair,
    fxtTVCNDM_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw_fix, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hnorm_lim
  by_cases hp_fix : p.2 ∈ Function.fixedPoints Ψ
  · rw [Function.uncurry_apply_pair, fxtTVCNDM_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hp_fix,
      norm_zero, show Ψ p.2 = p.2 from hp_fix, sub_self, norm_zero,
      Real.zero_rpow hlam₁.ne', Real.zero_rpow hlam₂.ne']; ring_nf; exact le_rfl
  · have hr : 0 < ‖p.2 - Ψ p.2‖ := norm_sub_pos_iff.mpr fun h ↦ hp_fix h.symm
    rw [Function.uncurry_apply_pair, fxtTVCNDM_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hp_fix]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans_eq ?_
    rw [add_mul, abs_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos hr (1 - lam₁)),
      abs_of_pos (Real.rpow_pos_of_pos hr (1 - lam₂)),
      div_rpow_one_sub_mul hr, div_rpow_one_sub_mul hr]

/-- Joint continuity of `(s, w) ↦ fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w` on `[s₀, +∞) × H`
whenever $\lambda_1, \lambda_2 > 0$, $\phi_1, \phi_2$ are continuous on $[s_0, +\infty)$,
$\Psi(w^*) = w^*$, $\Psi$ is continuous at $w^*$, and $\Psi$ is continuous on
$H \setminus \{w^*\}$. -/
theorem continuousOn_uncurry_fxtTVCNDM {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s₀ : ℝ}
    {wStar : H} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hfix : Ψ wStar = wStar) (hΨ_at : ContinuousAt Ψ wStar)
    (hΨ_off : ContinuousOn Ψ {w | w ≠ wStar}) :
    ContinuousOn (Function.uncurry (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂)) (Set.Ici s₀ ×ˢ Set.univ) := by
  rintro ⟨s, w⟩ ⟨hs, _⟩
  by_cases hw_star : w = wStar
  · subst hw_star
    exact continuousWithinAt_uncurry_fxtTVCNDM_of_mem_fixedPoints
      hlam₁ hlam₂ hφ₁ hφ₂ hs hfix hΨ_at
  have hΨ_cont_w : ContinuousAt Ψ w :=
    (hΨ_off w hw_star).continuousAt (isOpen_ne.mem_nhds hw_star)
  by_cases hw_fix : w ∈ Function.fixedPoints Ψ
  · exact continuousWithinAt_uncurry_fxtTVCNDM_of_mem_fixedPoints
      hlam₁ hlam₂ hφ₁ hφ₂ hs hw_fix hΨ_cont_w
  have hres_ne : w - Ψ w ≠ 0 := fun h ↦ hw_fix (sub_eq_zero.mp h).symm
  have h_ev : ∀ᶠ p : ℝ × H in 𝓝[Set.Ici s₀ ×ˢ Set.univ] (s, w),
      p.2 ∉ Function.fixedPoints Ψ := by
    filter_upwards [nhdsWithin_le_nhds (continuousAt_snd
      ((continuousAt_id.sub hΨ_cont_w) (isOpen_ne.mem_nhds hres_ne)))] with p hp hfix_p
    exact hp (sub_eq_zero.mpr hfix_p.symm)
  let g : ℝ × H → H := fun p ↦
    -(φ₁ p.1 / ‖p.2 - Ψ p.2‖ ^ (1 - lam₁) + φ₂ p.1 / ‖p.2 - Ψ p.2‖ ^ (1 - lam₂)) •
      (p.2 - Ψ p.2)
  have hres_p : ContinuousWithinAt (fun p : ℝ × H ↦ p.2 - Ψ p.2)
      (Set.Ici s₀ ×ˢ Set.univ) (s, w) :=
    (continuous_snd.continuousWithinAt).sub (hΨ_cont_w.comp continuousAt_snd).continuousWithinAt
  have hfst : MapsTo Prod.fst (Set.Ici s₀ ×ˢ (Set.univ : Set H)) (Set.Ici s₀) := fun _ hp ↦ hp.1
  have hg_cont : ContinuousWithinAt g (Set.Ici s₀ ×ˢ Set.univ) (s, w) :=
    (((((hφ₁ s hs).comp continuousWithinAt_fst hfst).div
      (hres_p.norm.rpow_const (p := 1 - lam₁) (Or.inl (norm_ne_zero_iff.mpr hres_ne)))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hres_ne) _).ne').add
      (((hφ₂ s hs).comp continuousWithinAt_fst hfst).div
        (hres_p.norm.rpow_const (p := 1 - lam₂) (Or.inl (norm_ne_zero_iff.mpr hres_ne)))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hres_ne) _).ne')).neg).smul hres_p
  refine hg_cont.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [h_ev] with p hp; dsimp only [g]
    rw [Function.uncurry_apply_pair, fxtTVCNDM_apply,
      fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hp]
  · dsimp only [g]; rw [Function.uncurry_apply_pair, fxtTVCNDM_apply,
      fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hw_fix]

private lemma rpow_abs_sub_le_Icc {a b r : ℝ} (ha : 0 < a) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    |t₁ ^ r - t₂ ^ r| ≤ (|r| * (a ^ (r - 1) + b ^ (r - 1))) * |t₁ - t₂| := by
  have hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun x : ℝ ↦ x ^ r) (r * t ^ (r - 1))
      (Set.Icc a b) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc a b, ‖r * t ^ (r - 1)‖ ≤ |r| * (a ^ (r - 1) + b ^ (r - 1)) := by
    intro t ht; have ht_pos : 0 < t := ha.trans_le ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    rcases le_total 0 (r - 1) with hpos | hneg
    · linarith [Real.rpow_le_rpow ht_pos.le ht.2 hpos, Real.rpow_nonneg ha.le (r - 1)]
    · linarith [Real.rpow_le_rpow_of_nonpos ha ht.1 hneg,
        Real.rpow_nonneg (ha.trans_le (ht.1.trans ht.2)).le (r - 1)]
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ht₂ ht₁

private lemma lipschitzOnWith_fxtTVCNDM_of_bounds {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ}
    {lam₁ lam₂ δ M M₁ M₂ : ℝ} {K_Ψ : ℝ≥0} {B : Set H}
    (hδ : 0 < δ) (hδM : δ ≤ M) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hΨ_lip : LipschitzOnWith K_Ψ Ψ B)
    (hlow : ∀ w ∈ B, δ ≤ ‖w - Ψ w‖) (hhigh : ∀ w ∈ B, ‖w - Ψ w‖ ≤ M) :
    ∃ K : ℝ≥0, ∀ s : ℝ, 0 ≤ φ₁ s → φ₁ s ≤ M₁ → 0 ≤ φ₂ s → φ₂ s ≤ M₂ →
      LipschitzOnWith K (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s) B := by
  have hM_nn : 0 ≤ M := hδ.le.trans hδM
  let Lu : ℝ := 1 + (K_Ψ : ℝ); have hLu_nn : 0 ≤ Lu := by positivity
  let C : ℝ → ℝ := fun r ↦ |r - 1| * (δ ^ (r - 2) + M ^ (r - 2)) * Lu
  let P : ℝ → ℝ := fun r ↦ δ ^ (r - 1) + M ^ (r - 1)
  let Lc : ℝ := M₁ * C lam₁ + M₂ * C lam₂; let Mc : ℝ := M₁ * P lam₁ + M₂ * P lam₂
  have hLc_nn : 0 ≤ Lc := by dsimp only [Lc, C]; positivity
  have hMc_nn : 0 ≤ Mc := by dsimp only [Mc, P]; positivity
  let K_val : ℝ := Lc * M + Mc * Lu
  refine ⟨(⟨K_val, by positivity⟩ : ℝ≥0), fun s hφ₁_nn hφ₁_le hφ₂_nn hφ₂_le ↦
    LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hnot : ∀ w ∈ B, w ∉ Function.fixedPoints Ψ := fun w hw hfix ↦ by
    have := hlow w hw; rw [show Ψ w = w from hfix, sub_self, norm_zero] at this; linarith
  have hu_lip : ‖(w₁ - Ψ w₁) - (w₂ - Ψ w₂)‖ ≤ Lu * ‖w₁ - w₂‖ := by
    have hΨ_d : ‖Ψ w₁ - Ψ w₂‖ ≤ (K_Ψ : ℝ) * ‖w₁ - w₂‖ := by
      simpa only [dist_eq_norm] using hΨ_lip.dist_le_mul w₁ hw₁ w₂ hw₂
    rw [show (w₁ - Ψ w₁) - (w₂ - Ψ w₂) = (w₁ - w₂) - (Ψ w₁ - Ψ w₂) by abel]
    exact (norm_sub_le _ _).trans (by dsimp only [Lu]; linarith)
  have hr_lip : ∀ r : ℝ, |‖w₁ - Ψ w₁‖ ^ (r - 1) - ‖w₂ - Ψ w₂‖ ^ (r - 1)| ≤
      C r * ‖w₁ - w₂‖ := fun r ↦ by
    have hr := rpow_abs_sub_le_Icc (r := r - 1) hδ ⟨hlow w₁ hw₁, hhigh w₁ hw₁⟩
      ⟨hlow w₂ hw₂, hhigh w₂ hw₂⟩
    rw [show r - 1 - 1 = r - 2 by ring] at hr
    exact hr.trans ((mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans hu_lip)
      (by positivity)).trans_eq (by dsimp only [C]; ring))
  have hr_bd : ∀ r : ℝ, ‖w₂ - Ψ w₂‖ ^ (r - 1) ≤ P r := fun r ↦ by
    rcases le_total 0 (r - 1) with hpos | hneg
    · linarith [Real.rpow_le_rpow (norm_nonneg _) (hhigh w₂ hw₂) hpos,
        Real.rpow_nonneg hδ.le (r - 1)]
    · linarith [Real.rpow_le_rpow_of_nonpos hδ (hlow w₂ hw₂) hneg,
        Real.rpow_nonneg (hδ.le.trans hδM) (r - 1)]
  let c : H → ℝ := fun w ↦ φ₁ s * ‖w - Ψ w‖ ^ (lam₁ - 1) + φ₂ s * ‖w - Ψ w‖ ^ (lam₂ - 1)
  have hc_lip : |c w₁ - c w₂| ≤ Lc * ‖w₁ - w₂‖ := by
    have h1 : |c w₁ - c w₂| ≤ φ₁ s * |‖w₁ - Ψ w₁‖ ^ (lam₁ - 1) - ‖w₂ - Ψ w₂‖ ^ (lam₁ - 1)| +
        φ₂ s * |‖w₁ - Ψ w₁‖ ^ (lam₂ - 1) - ‖w₂ - Ψ w₂‖ ^ (lam₂ - 1)| := by
      rw [show c w₁ - c w₂ = φ₁ s * (‖w₁ - Ψ w₁‖ ^ (lam₁ - 1) - ‖w₂ - Ψ w₂‖ ^ (lam₁ - 1)) +
        φ₂ s * (‖w₁ - Ψ w₁‖ ^ (lam₂ - 1) - ‖w₂ - Ψ w₂‖ ^ (lam₂ - 1)) by dsimp only [c]; ring]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg hφ₁_nn, abs_of_nonneg hφ₂_nn])
    exact h1.trans ((add_le_add (mul_le_mul hφ₁_le (hr_lip lam₁) (abs_nonneg _) hM₁)
      (mul_le_mul hφ₂_le (hr_lip lam₂) (abs_nonneg _) hM₂)).trans_eq (by dsimp only [Lc]; ring))
  have hc_bd : |c w₂| ≤ Mc := by
    rw [abs_of_nonneg (by dsimp only [c]; positivity)]
    exact add_le_add (mul_le_mul hφ₁_le (hr_bd lam₁) (Real.rpow_nonneg (norm_nonneg _) _) hM₁)
      (mul_le_mul hφ₂_le (hr_bd lam₂) (Real.rpow_nonneg (norm_nonneg _) _) hM₂)
  rw [dist_eq_norm, dist_eq_norm, fxtTVCNDM_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ (hnot w₁ hw₁),
    fxtTVCNDM_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ (hnot w₂ hw₂),
    show -(c w₁) • (w₁ - Ψ w₁) - -(c w₂) • (w₂ - Ψ w₂) =
      -((c w₁ - c w₂) • (w₁ - Ψ w₁) + c w₂ • ((w₁ - Ψ w₁) - (w₂ - Ψ w₂))) by
      simp only [neg_smul, sub_smul, smul_sub]; abel, norm_neg]
  calc ‖(c w₁ - c w₂) • (w₁ - Ψ w₁) + c w₂ • ((w₁ - Ψ w₁) - (w₂ - Ψ w₂))‖
      ≤ ‖(c w₁ - c w₂) • (w₁ - Ψ w₁)‖ + ‖c w₂ • ((w₁ - Ψ w₁) - (w₂ - Ψ w₂))‖ := norm_add_le _ _
    _ = |c w₁ - c w₂| * ‖w₁ - Ψ w₁‖ + |c w₂| * ‖(w₁ - Ψ w₁) - (w₂ - Ψ w₂)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ Lc * ‖w₁ - w₂‖ * M + Mc * (Lu * ‖w₁ - w₂‖) :=
        add_le_add (mul_le_mul hc_lip (hhigh w₁ hw₁) (norm_nonneg _)
          (mul_nonneg hLc_nn (norm_nonneg _))) (mul_le_mul hc_bd hu_lip (norm_nonneg _) hMc_nn)
    _ = K_val * ‖w₁ - w₂‖ := by dsimp only [K_val]; ring

end ContinuityAndLipschitz

section UniquenessAndExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fxtTVCNDM_inner_nonpos {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s : ℝ} {wStar : H}
    (hφ₁ : 0 ≤ φ₁ s) (hφ₂ : 0 ≤ φ₂ s) (hpos : ∀ w ≠ wStar, 0 < ⟪w - wStar, w - Ψ w⟫) (w : H) :
    ⟪w - wStar, fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s w⟫ ≤ 0 := by
  rw [fxtTVCNDM_apply, real_inner_smul_right, neg_mul, neg_nonpos]
  by_cases hw : w = wStar
  · simp [hw]
  · exact mul_nonneg (fxtGainCoeff_nonneg lam₁ lam₂ w hφ₁ hφ₂) (hpos w hw).le

private def IsSolOn (vf : ℝ → H → H) (a b : ℝ) (x₀ : H) (w : ℝ → H) : Prop :=
  ContinuousOn w (Set.Icc a b) ∧ w a = x₀ ∧
    ∀ s ∈ Set.Icc a b, HasDerivWithinAt w (vf s (w s)) (Set.Icc a b) s

private lemma isSolOn_norm_sub_antitone {vf : ℝ → H → H} {s₀ a b : ℝ} {wStar x₀ : H} {w : ℝ → H}
    (ha : s₀ ≤ a) (hab : a ≤ b)
    (hinner_nn : ∀ s ≥ s₀, ∀ x : H, ⟪x - wStar, vf s x⟫ ≤ 0)
    (hw : IsSolOn vf a b x₀ w) :
    AntitoneOn (fun s ↦ ‖w s - wStar‖) (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, ‖w s - wStar‖ ≤ ‖x₀ - wStar‖ := by
  let wext : ℝ → H := fun s ↦ w (min s b)
  let V : ℝ → ℝ := fun s ↦ ‖wext s - wStar‖ ^ 2 / 2
  let V' : ℝ → ℝ := fun s ↦ if s < b then ⟪w s - wStar, vf s (w s)⟫ else 0
  have hVd : ∀ s > a, 0 < V s → HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs _ ↦ by
    by_cases hsb : s < b
    · have hwext_rhs : HasDerivWithinAt wext (vf s (w s)) (Set.Ici s) s :=
        ((hw.2.2 s ⟨hs.le, hsb.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Set.Iio b, isOpen_Iio, hsb, fun _ hx ↦ ⟨hs.le.trans hx.2, hx.1.le⟩⟩))
          |>.congr_of_eventuallyEq
            (by filter_upwards [Ico_mem_nhdsGE hsb] with t ht; simp [wext, min_eq_left ht.2.le])
            (by simp [wext, min_eq_left hsb.le])
      have hsq : HasDerivWithinAt (fun t ↦ ‖wext t - wStar‖ ^ 2)
          (⟪wext s - wStar, vf s (w s)⟫ + ⟪vf s (w s), wext s - wStar⟫) (Set.Ici s) s := by
        simpa only [real_inner_self_eq_norm_sq] using
          (hwext_rhs.sub_const wStar).inner ℝ (hwext_rhs.sub_const wStar)
      simpa [V, V', hsb, wext, min_eq_left hsb.le] using (hsq.div_const 2).congr_deriv
        (by simp only [wext, min_eq_left hsb.le]; rw [real_inner_comm, add_self_div_two])
    · push Not at hsb
      simpa [V', not_lt.mpr hsb] using
        (hasDerivWithinAt_const s (Set.Ici s) (V s)).congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : s ≤ t)
              simp [V, wext, min_eq_right (hsb.trans ht), min_eq_right hsb]) rfl
  have hanti_V : AntitoneOn V (Set.Ici a) := antitoneOn_of_pos_hasDerivWithinAt_nonpos
    ((((hw.1.comp (continuous_id.min continuous_const).continuousOn
      fun _ hs ↦ ⟨le_min hs hab, min_le_right _ _⟩).sub continuousOn_const).norm).pow 2
        |>.div_const 2) (fun _ _ ↦ by positivity) hVd fun s hs _ ↦ by
    dsimp only [V']; split_ifs; exacts [hinner_nn s (ha.trans hs.le) (w s), le_rfl]
  have hanti : AntitoneOn (fun s ↦ ‖w s - wStar‖) (Set.Icc a b) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    have hV_le := hanti_V hs₁.1 hs₂.1 h12
    simp only [V, wext, min_eq_left hs₁.2, min_eq_left hs₂.2] at hV_le
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  exact ⟨hanti, fun s hs ↦ by simpa [hw.2.1] using hanti ⟨le_rfl, hab⟩ hs hs.1⟩

private lemma isSolOn_mono {vf : ℝ → H → H} {a b c : ℝ} {x₀ : H} {w : ℝ → H}
    (hw : IsSolOn vf a b x₀ w) (hc : c ∈ Set.Icc a b) : IsSolOn vf a c x₀ w :=
  ⟨hw.1.mono (Icc_subset_Icc_right hc.2), hw.2.1,
    fun s hs ↦ (hw.2.2 s ⟨hs.1, hs.2.trans hc.2⟩).mono (Icc_subset_Icc_right hc.2)⟩

private lemma isSolOn_trans {vf : ℝ → H → H} {a c b : ℝ} {x₀ : H} {w₁ w₂ : ℝ → H}
    (hac : a ≤ c) (hcb : c ≤ b) (hw₁ : IsSolOn vf a c x₀ w₁) (hw₂ : IsSolOn vf c b (w₁ c) w₂) :
    IsSolOn vf a b x₀ (fun s ↦ if s ≤ c then w₁ s else w₂ s) := by
  let w : ℝ → H := fun s ↦ if s ≤ c then w₁ s else w₂ s
  have hw_left : EqOn w w₁ (Set.Iic c) := fun _ hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hw_right : EqOn w w₂ (Set.Ici c) := fun _ (hs : c ≤ _) ↦
    hs.eq_or_lt.elim (fun h ↦ by simp [w, ← h, hw₂.2.1])
      fun hlt ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  refine ⟨?_, by simp [hac, hw₁.2.1], fun s hs ↦ ?_⟩
  · rw [(Icc_union_Icc_eq_Icc hac hcb).symm]
    exact ContinuousOn.union_of_isClosed (hw₁.1.congr fun _ hs ↦ hw_left hs.2)
      (hw₂.1.congr fun _ hs ↦ hw_right hs.1) isClosed_Icc isClosed_Icc
  · change HasDerivWithinAt w (vf s (w s)) (Set.Icc a b) s
    rcases lt_trichotomy s c with hlt | rfl | hgt
    · rw [hw_left hlt.le]
      exact (((hw₁.2.2 s ⟨hs.1, hlt.le⟩).mono
        (fun _ hx ↦ ⟨hx.1.1, hx.2.le⟩ : Set.Icc a b ∩ Set.Iio c ⊆ Set.Icc a c)).congr
        (fun _ hx ↦ hw_left hx.2.le) (hw_left hlt.le)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
    · have hleft : HasDerivWithinAt w (vf s (w s)) (Set.Icc a s) s := by
        rw [hw_left le_rfl]
        exact (hw₁.2.2 s ⟨hs.1, le_rfl⟩).congr (fun _ hx ↦ hw_left hx.2) (hw_left le_rfl)
      have hright : HasDerivWithinAt w (vf s (w s)) (Set.Icc s b) s := by
        rw [hw_right le_rfl]
        exact (hw₂.2.2 s ⟨le_rfl, hs.2⟩).congr (fun _ hx ↦ hw_right hx.1) (hw_right le_rfl)
      simpa only [Icc_union_Icc_eq_Icc hs.1 hs.2] using hleft.union hright
    · rw [hw_right hgt.le]
      exact (((hw₂.2.2 s ⟨hgt.le, hs.2⟩).mono
        (fun _ hx ↦ ⟨hx.2.le, hx.1.2⟩ : Set.Icc a b ∩ Set.Ioi c ⊆ Set.Icc c b)).congr
        (fun _ hx ↦ hw_right hx.2.le) (hw_right hgt.le)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))

private lemma exists_ball_lipschitzOnWith_fxtTVCNDM {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ}
    {lam₁ lam₂ s₀ a b : ℝ} {wStar x : H}
    (ha : s₀ ≤ a) (_hab : a ≤ b)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_nn : ∀ s ≥ s₀, 0 ≤ φ₁ s) (hφ₂_nn : ∀ s ≥ s₀, 0 ≤ φ₂ s)
    (hx_ne : x ≠ wStar) (hpos : ∀ w ≠ wStar, 0 < ⟪w - wStar, w - Ψ w⟫)
    (hΨ_loc : ∀ y ≠ wStar, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K Ψ (Metric.closedBall y r)) :
    ∃ r > 0, ∃ K : ℝ≥0, ∀ s ∈ Set.Icc a b,
      LipschitzOnWith K (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s) (Metric.closedBall x r) := by
  have hres_pos : 0 < ‖x - Ψ x‖ :=
    pos_of_mul_pos_right ((hpos x hx_ne).trans_le (real_inner_le_norm _ _)) (norm_nonneg _)
  obtain ⟨r₀, hr₀, K_Ψ, hΨ_lip⟩ := hΨ_loc x hx_ne
  let Lu : ℝ := 1 + (K_Ψ : ℝ); have hLu_pos : 0 < Lu := by positivity
  let r : ℝ := min r₀ (‖x - Ψ x‖ / (2 * Lu)); have hr : 0 < r := lt_min hr₀ (by positivity)
  have hB_sub : Metric.closedBall x r ⊆ Metric.closedBall x r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hB_bounds : ∀ w ∈ Metric.closedBall x r,
      ‖x - Ψ x‖ / 2 ≤ ‖w - Ψ w‖ ∧ ‖w - Ψ w‖ ≤ 2 * ‖x - Ψ x‖ := fun w hw ↦ by
    have hwx : ‖w - x‖ ≤ r := by simpa [dist_eq_norm] using hw
    have hΨ_d : ‖Ψ w - Ψ x‖ ≤ (K_Ψ : ℝ) * ‖w - x‖ := by
      simpa only [dist_eq_norm] using
        (hΨ_lip.mono hB_sub).dist_le_mul w hw x (Metric.mem_closedBall_self hr.le)
    have hu_d : ‖(w - Ψ w) - (x - Ψ x)‖ ≤ ‖x - Ψ x‖ / 2 := by
      calc ‖(w - Ψ w) - (x - Ψ x)‖ = ‖(w - x) - (Ψ w - Ψ x)‖ := by congr 1; abel
        _ ≤ Lu * ‖w - x‖ := (norm_sub_le _ _).trans (by dsimp only [Lu]; linarith)
        _ ≤ Lu * (‖x - Ψ x‖ / (2 * Lu)) :=
            mul_le_mul_of_nonneg_left (hwx.trans (min_le_right _ _)) hLu_pos.le
        _ = ‖x - Ψ x‖ / 2 := by field_simp [hLu_pos.ne']
    have habs := abs_norm_sub_norm_le (w - Ψ w) (x - Ψ x); rw [abs_le] at habs
    exact ⟨by linarith [habs.1, hu_d], by linarith [habs.2, hu_d]⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ₁.mono (fun _ hs ↦ ha.trans hs.1 : Set.Icc a b ⊆ Set.Ici s₀))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ₂.mono (fun _ hs ↦ ha.trans hs.1 : Set.Icc a b ⊆ Set.Ici s₀))
  obtain ⟨K, hK⟩ := lipschitzOnWith_fxtTVCNDM_of_bounds (φ₁ := φ₁) (φ₂ := φ₂)
    (lam₁ := lam₁) (lam₂ := lam₂) (δ := ‖x - Ψ x‖ / 2) (M := 2 * ‖x - Ψ x‖)
    (M₁ := max M₁ 0) (M₂ := max M₂ 0) (by positivity) (by linarith) (le_max_right _ _)
    (le_max_right _ _) (hΨ_lip.mono hB_sub) (fun w hw ↦ (hB_bounds w hw).1)
    (fun w hw ↦ (hB_bounds w hw).2)
  exact ⟨r, hr, K, fun s hs ↦ hK s (hφ₁_nn s (ha.trans hs.1))
    ((le_abs_self _).trans ((hM₁ s hs).trans (le_max_left _ _)))
    (hφ₂_nn s (ha.trans hs.1)) ((le_abs_self _).trans ((hM₂ s hs).trans (le_max_left _ _)))⟩

private lemma isSolOn_unique_Icc {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s₀ a b : ℝ}
    {wStar x₀ : H} {w₁ w₂ : ℝ → H} (ha : s₀ ≤ a) (_hab : a ≤ b)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_nn : ∀ s ≥ s₀, 0 ≤ φ₁ s) (hφ₂_nn : ∀ s ≥ s₀, 0 ≤ φ₂ s)
    (hpos : ∀ w ≠ wStar, 0 < ⟪w - wStar, w - Ψ w⟫)
    (hΨ_loc : ∀ x ≠ wStar, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K Ψ (Metric.closedBall x r))
    (hw₁ : IsSolOn (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) a b x₀ w₁)
    (hw₂ : IsSolOn (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) a b x₀ w₂) :
    EqOn w₁ w₂ (Set.Icc a b) := by
  intro t ht; by_contra hne_t
  let S : Set ℝ := {s ∈ Set.Icc a t | w₁ s = w₂ s}
  have hS_closed : IsClosed S := by
    rw [show S = Set.Icc a t ∩ {s | ‖w₁ s - w₂ s‖ ≤ 0} by ext s; simp [S, sub_eq_zero]]
    exact (((hw₁.1.mono (Icc_subset_Icc_right ht.2)).sub
      (hw₂.1.mono (Icc_subset_Icc_right ht.2))).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S :=
    hS_closed.csSup_mem ⟨a, ⟨le_rfl, ht.1⟩, hw₁.2.1.trans hw₂.2.1.symm⟩ ⟨t, fun _ h ↦ h.1.2⟩
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ hne_t (heq ▸ ht₁_mem.2)
  set x₁ : H := w₁ t₁
  have hinner_nn : ∀ s ≥ s₀, ∀ x : H, ⟪x - wStar, fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s x⟫ ≤ 0 :=
    fun s hs x ↦ fxtTVCNDM_inner_nonpos (hφ₁_nn s hs) (hφ₂_nn s hs) hpos x
  by_cases hx₁_star : x₁ = wStar
  · have hsub_sol : ∀ u : ℝ → H, u t₁ = wStar →
        IsSolOn (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) a b x₀ u → u t = wStar := fun u hu_t₁ hu ↦ by
      have h1 := (isSolOn_norm_sub_antitone (ha.trans ht₁_mem.1.1) ht₁_lt.le hinner_nn
        ⟨hu.1.mono (Icc_subset_Icc ht₁_mem.1.1 ht.2), hu_t₁,
          fun s hs ↦ (hu.2.2 s ⟨ht₁_mem.1.1.trans hs.1, hs.2.trans ht.2⟩).mono
            (Icc_subset_Icc ht₁_mem.1.1 ht.2)⟩).2 t ⟨ht₁_lt.le, le_rfl⟩
      rw [sub_self, norm_zero] at h1
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
    exact hne_t ((hsub_sol w₁ hx₁_star hw₁).trans
      (hsub_sol w₂ (ht₁_mem.2.symm.trans hx₁_star) hw₂).symm)
  obtain ⟨r, hr, K, hK⟩ := exists_ball_lipschitzOnWith_fxtTVCNDM (lam₁ := lam₁) (lam₂ := lam₂)
    (ha.trans ht₁_mem.1.1) ht₁_lt.le hφ₁ hφ₂ hφ₁_nn hφ₂_nn hx₁_star hpos hΨ_loc
  have hball : ∀ u : ℝ → H, u t₁ = x₁ → IsSolOn (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) a b x₀ u →
      ∀ᶠ s in 𝓝[Set.Icc t₁ t] t₁, u s ∈ Metric.ball x₁ r := fun u hu_t₁ hu ↦ by
    have hc := (hu.1.mono (Icc_subset_Icc ht₁_mem.1.1 ht.2)) t₁ ⟨le_rfl, ht₁_lt.le⟩
    rw [ContinuousWithinAt, hu_t₁] at hc; exact hc (Metric.ball_mem_nhds x₁ hr)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hball w₁ rfl hw₁).and (hball w₂ ht₁_mem.2.symm hw₂))
  let δ : ℝ := min (δ₁ / 2) ((t - t₁) / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr ht₁_lt))
  have hIcc_sub : Set.Icc t₁ (t₁ + δ) ⊆ Set.Icc t₁ t := fun s hs ↦
    ⟨hs.1, by linarith [hs.2, min_le_right (δ₁ / 2) ((t - t₁) / 2)]⟩
  have hmem_B : ∀ s ∈ Set.Icc t₁ (t₁ + δ),
      w₁ s ∈ Metric.closedBall x₁ r ∧ w₂ s ∈ Metric.closedBall x₁ r := fun s hs ↦ by
    have hdist : dist s t₁ < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, min_le_left (δ₁ / 2) ((t - t₁) / 2)]
    obtain ⟨h1, h2⟩ := hsub₁ ⟨hdist, hIcc_sub hs⟩
    exact ⟨Metric.ball_subset_closedBall h1, Metric.ball_subset_closedBall h2⟩
  have hrhs : ∀ u : ℝ → H, IsSolOn (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) a b x₀ u →
      ∀ s ∈ Set.Ico t₁ (t₁ + δ),
        HasDerivWithinAt u (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s (u s)) (Set.Ici s) s :=
    fun u hu s hs ↦
      (hu.2.2 s ⟨ht₁_mem.1.1.trans hs.1,
        ((hs.2.trans_le (by linarith [min_le_right (δ₁ / 2) ((t - t₁) / 2)])).trans_le
          ht.2).le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio,
          (hs.2.trans_le (by linarith [min_le_right (δ₁ / 2) ((t - t₁) / 2)])).trans_le ht.2,
          fun _ hx ↦ ⟨(ht₁_mem.1.1.trans hs.1).trans hx.2, hx.1.le⟩⟩)
  have heq_Icc := ODE_solution_unique_of_mem_Icc_right
    (s := fun _ ↦ Metric.closedBall x₁ r) (K := K)
    (fun s hs ↦ hK s (hIcc_sub (Ico_subset_Icc_self hs)))
    (hw₁.1.mono ((Icc_subset_Icc ht₁_mem.1.1 ht.2).trans' hIcc_sub)) (hrhs w₁ hw₁)
    (fun s hs ↦ (hmem_B s (Ico_subset_Icc_self hs)).1)
    (hw₂.1.mono ((Icc_subset_Icc ht₁_mem.1.1 ht.2).trans' hIcc_sub)) (hrhs w₂ hw₂)
    (fun s hs ↦ (hmem_B s (Ico_subset_Icc_self hs)).2) ht₁_mem.2
  linarith [le_csSup ⟨t, fun _ (hmem : _ ∈ S) ↦ hmem.1.2⟩
    (⟨Icc_subset_Icc_left ht₁_mem.1.1 (hIcc_sub ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩),
      heq_Icc ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩⟩ : t₁ + δ ∈ S)]

/-- **Forward trajectory uniqueness (Proposition 4, uniqueness)**: if $\phi_1, \phi_2 \ge 0$ are
continuous on $[s_0, +\infty)$, $\Psi(w^*) = w^*$, $\langle w - w^*, w - \Psi(w) \rangle > 0$
for $w \ne w^*$, and $\Psi$ is locally Lipschitz off $w^*$, trajectories coincide. -/
theorem fxtTVCNDM_trajectory_unique {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s₀ : ℝ}
    {wStar w₀ : H} {w₁ w₂ : ℝ → H}
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_nn : ∀ s ≥ s₀, 0 ≤ φ₁ s) (hφ₂_nn : ∀ s ≥ s₀, 0 ≤ φ₂ s)
    (_hfix : Ψ wStar = wStar) (hpos : ∀ w ≠ wStar, 0 < ⟪w - wStar, w - Ψ w⟫)
    (hΨ_loc : ∀ x ≠ wStar, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K Ψ (Metric.closedBall x r))
    (hw₁ : IsForwardTrajectory (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ w₀ w₁)
    (hw₂ : IsForwardTrajectory (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ w₀ w₂) :
    ∀ s ≥ s₀, w₁ s = w₂ s := fun t ht ↦
  isSolOn_unique_Icc le_rfl (ht : s₀ ≤ t) hφ₁ hφ₂ hφ₁_nn hφ₂_nn hpos hΨ_loc
    ⟨hw₁.continuousOn.mono Icc_subset_Ici_self, hw₁.init_eq,
      fun s hs ↦ (hw₁.hasDerivWithinAt_Ici_init (hs.1 : s₀ ≤ s)).mono Icc_subset_Ici_self⟩
    ⟨hw₂.continuousOn.mono Icc_subset_Ici_self, hw₂.init_eq,
      fun s hs ↦ (hw₂.hasDerivWithinAt_Ici_init (hs.1 : s₀ ≤ s)).mono Icc_subset_Ici_self⟩
    ⟨(ht : s₀ ≤ t), le_rfl⟩

private lemma isSolOn_singleton (vf : ℝ → H → H) (s₀ : ℝ) (x₀ : H) :
    IsSolOn vf s₀ s₀ x₀ (fun _ ↦ x₀) :=
  ⟨continuousOn_const, rfl, fun s hs ↦ by
    have hseq : s = s₀ := le_antisymm hs.2 hs.1
    subst hseq; rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
    simpa using tendsto_pure_nhds
      (fun x' ↦ ‖x' - s‖⁻¹ * ‖x₀ - x₀ - (x' - s) • vf s ((fun _ ↦ x₀) s)‖) s⟩

private lemma global_existence_of_uniform_annulus_bounds [CompleteSpace H]
    {vf : ℝ → H → H} {s₀ : ℝ} {wStar : H}
    (hcont : ContinuousOn (Function.uncurry vf) (Set.Ici s₀ ×ˢ Set.univ))
    (hvf_wStar : ∀ s ≥ s₀, vf s wStar = 0)
    (hinner_nn : ∀ s ≥ s₀, ∀ w : H, ⟪w - wStar, vf s w⟫ ≤ 0)
    (huniq_Icc : ∀ a b : ℝ, s₀ ≤ a → a ≤ b → ∀ x₀ : H, ∀ u₁ u₂ : ℝ → H,
      IsSolOn vf a b x₀ u₁ → IsSolOn vf a b x₀ u₂ → EqOn u₁ u₂ (Set.Icc a b))
    (hbound_ball : ∀ T ≥ s₀, ∀ R ≥ 0, ∃ L : ℝ≥0,
      ∀ s ∈ Set.Icc s₀ T, ∀ w ∈ Metric.closedBall wStar R, ‖vf s w‖ ≤ L)
    (huniform_lip : ∀ T ≥ s₀, ∀ dmin > 0, ∀ R ≥ dmin, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ x₀ : H, dmin ≤ ‖x₀ - wStar‖ → ‖x₀ - wStar‖ ≤ R →
        ∀ s ∈ Set.Icc s₀ T, LipschitzOnWith K (vf s) (Metric.closedBall x₀ r)) :
    ∀ w₀ : H, ∃ w : ℝ → H, IsForwardTrajectory vf s₀ w₀ w := by
  intro w₀; by_cases hw₀ : w₀ = wStar
  · subst hw₀; exact ⟨fun _ ↦ w₀, isForwardTrajectory_const_of_isEquilibriumOn hvf_wStar⟩
  set R : ℝ := ‖w₀ - wStar‖; have hR : 0 < R := norm_sub_pos_iff.mpr hw₀
  have h_step_or_hit : ∀ T > s₀, ∀ dmin > 0, dmin ≤ R →
      (∃ w : ℝ → H, IsSolOn vf s₀ T w₀ w) ∨
        (∃ τ ∈ Set.Icc s₀ T, ∃ w : ℝ → H, IsSolOn vf s₀ τ w₀ w ∧ ‖w τ - wStar‖ < dmin) := by
    intro T hT dmin hdmin hdmin_le
    obtain ⟨L, hL⟩ := hbound_ball T hT.le (R + 1) (by linarith)
    obtain ⟨r, hr, K, hK⟩ := huniform_lip T hT.le dmin hdmin R hdmin_le
    let a_rad : ℝ≥0 :=
      ⟨min 1 (min r (dmin / 2)), le_min zero_le_one (le_min hr.le (by positivity))⟩
    have ha_pos : 0 < (a_rad : ℝ) := lt_min zero_lt_one (lt_min hr (half_pos hdmin))
    let δ : ℝ := (a_rad : ℝ) / ((L : ℝ) + 1); have hδ : 0 < δ := div_pos ha_pos (by positivity)
    have h_iter : ∀ k : ℕ, ∃ τ ∈ Set.Icc s₀ T, ∃ w : ℝ → H, IsSolOn vf s₀ τ w₀ w ∧
        (τ = T ∨ ‖w τ - wStar‖ < dmin ∨ s₀ + (k : ℝ) * δ ≤ τ) := by
      intro k; induction k with
      | zero => exact ⟨s₀, ⟨le_rfl, hT.le⟩, fun _ ↦ w₀, isSolOn_singleton vf s₀ w₀,
          Or.inr (Or.inr (by simp))⟩
      | succ m ih =>
        rcases ih with ⟨τ, hτ, w, hw, hτT | hhit | hprog⟩
        · exact ⟨T, hτT ▸ hτ, w, hτT ▸ hw, Or.inl rfl⟩
        · exact ⟨τ, hτ, w, hw, Or.inr (Or.inl hhit)⟩
        · by_cases hτT : τ = T
          · exact ⟨T, ⟨hT.le, le_rfl⟩, w, hτT ▸ hw, Or.inl rfl⟩
          by_cases hhit : ‖w τ - wStar‖ < dmin
          · exact ⟨τ, hτ, w, hw, Or.inr (Or.inl hhit)⟩
          let τ' : ℝ := min T (τ + δ); have hτ_le_τ' : τ ≤ τ' := le_min hτ.2 (by linarith)
          have hpl : IsPicardLindelof vf ⟨τ, ⟨le_rfl, hτ_le_τ'⟩⟩ (w τ) a_rad 0 L K :=
            { lipschitzOnWith := fun s hs ↦ (hK (w τ) (not_lt.mp hhit)
                  ((isSolOn_norm_sub_antitone le_rfl hτ.1 hinner_nn hw).2 τ ⟨hτ.1, le_rfl⟩)
                  s ⟨hτ.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩).mono
                    (Metric.closedBall_subset_closedBall
                      ((min_le_right _ _).trans (min_le_left _ _)))
              continuousOn := fun x _ ↦ hcont.comp (continuousOn_id.prodMk continuousOn_const)
                fun s hs ↦ ⟨hτ.1.trans hs.1, trivial⟩
              norm_le := fun s hs x hx ↦ hL s ⟨hτ.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩ x
                (by rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
                    linarith [show ‖x - wStar‖ ≤ ‖x - w τ‖ + ‖w τ - wStar‖ by
                      simpa only [sub_add_sub_cancel] using norm_add_le (x - w τ) (w τ - wStar),
                      (isSolOn_norm_sub_antitone le_rfl hτ.1 hinner_nn hw).2 τ ⟨hτ.1, le_rfl⟩,
                      show (a_rad : ℝ) ≤ 1 from min_le_left _ _])
              mul_max_le := by
                simp only [sub_self, NNReal.coe_zero, sub_zero,
                  max_eq_left (sub_nonneg.mpr hτ_le_τ')]
                calc (L : ℝ) * (τ' - τ) ≤ (L : ℝ) * δ :=
                      mul_le_mul_of_nonneg_left (by linarith [min_le_right T (τ + δ)]) L.2
                  _ ≤ ((L : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
                  _ = (a_rad : ℝ) := by
                      dsimp only [δ]; field_simp [(by positivity : (L : ℝ) + 1 ≠ 0)] }
          obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
          refine ⟨τ', ⟨hτ.1.trans hτ_le_τ', min_le_left _ _⟩, fun s ↦ if s ≤ τ then w s else α s,
            isSolOn_trans hτ.1 hτ_le_τ' hw
              ⟨fun s hs ↦ (hαd s hs).continuousWithinAt, hα0, hαd⟩, ?_⟩
          rcases le_total T (τ + δ) with hle | (hgt : τ + δ ≤ T)
          · exact Or.inl (min_eq_left hle)
          · refine Or.inr (Or.inr ?_); dsimp only [τ']; rw [min_eq_right hgt]; push_cast; linarith
    obtain ⟨τ, hτ, w, hw, hτT | hhit | _⟩ := h_iter (⌊(T - s₀) / δ⌋₊ + 1)
    · exact Or.inl ⟨w, hτT ▸ hw⟩
    · exact Or.inr ⟨τ, hτ, w, hw, hhit⟩
    · have hgt : (T - s₀) / δ < (⌊(T - s₀) / δ⌋₊ + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      linarith [(div_lt_iff₀ hδ).mp hgt, hτ.2]
  let S : Set ℝ := {T ∈ Set.Ici s₀ | ∃ w : ℝ → H, IsSolOn vf s₀ T w₀ w}
  have hs₀_mem : s₀ ∈ S := ⟨le_rfl, fun _ ↦ w₀, isSolOn_singleton vf s₀ w₀⟩
  have hcont_Iio : ∀ {u v : ℝ → H} {U : Set ℝ} {T s : ℝ}, U ⊆ Set.Ici s₀ → s ∈ Set.Ico s₀ T →
      EqOn u v (Set.Ico s₀ T) → ContinuousWithinAt v (Set.Icc s₀ T) s →
      ContinuousWithinAt u U s := fun {u v U T s} hU hs heq hc ↦
    ((hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio T, isOpen_Iio, hs.2, fun _ hx ↦ ⟨hU hx.2, hx.1.le⟩⟩)).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs.2), self_mem_nhdsWithin]
            with t ht1 ht2; exact heq ⟨hU ht2, ht1⟩) (heq hs))
  have hderiv_Iio : ∀ {u v : ℝ → H} {U : Set ℝ} {T s : ℝ}, U ⊆ Set.Ici s₀ → s ∈ Set.Ico s₀ T →
      EqOn u v (Set.Ico s₀ T) → HasDerivWithinAt v (vf s (v s)) (Set.Icc s₀ T) s →
      HasDerivWithinAt u (vf s (u s)) U s := fun {u v U T s} hU hs heq hd ↦ by
    rw [heq hs]
    exact ((hd.mono Ico_subset_Icc_self).congr (fun _ ht ↦ heq ht)
      (heq hs)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hs.2, fun _ hx ↦ ⟨hU hx.2, hx.1⟩⟩)
  by_cases hbdd : BddAbove S
  · let tStar : ℝ := sSup S
    have htStar_gt : s₀ < tStar := by
      rcases h_step_or_hit (s₀ + 1) (lt_add_one s₀) (R / 2) (half_pos hR) (by linarith) with
        ⟨w, hw⟩ | ⟨τ, hτ, w, hw, hhit⟩
      · exact (lt_add_one s₀).trans_le (le_csSup hbdd ⟨(by linarith : s₀ ≤ s₀ + 1), w, hw⟩)
      · have hτ_ne : τ ≠ s₀ := fun heq ↦ by
          rw [heq, hw.2.1] at hhit; change R < R / 2 at hhit; linarith
        exact (lt_of_le_of_ne hτ.1 hτ_ne.symm).trans_le (le_csSup hbdd ⟨hτ.1, w, hw⟩)
    have h_lt_tStar_mem : ∀ b ∈ Set.Ico s₀ tStar, b ∈ S := fun b hb ↦ by
      obtain ⟨T, ⟨_, w, hw⟩, hbT⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀_mem⟩ hb.2
      exact ⟨hb.1, w, isSolOn_mono hw ⟨hb.1, hbT.le⟩⟩
    have h_ex_gt : ∀ s ∈ Set.Ico s₀ tStar, ∃ T ∈ S, s < T ∧ T < tStar := fun s hs ↦
      ⟨(s + tStar) / 2, h_lt_tStar_mem _ ⟨(hs.1 : s₀ ≤ s).trans (by linarith [hs.2]),
        by linarith [hs.2]⟩, by linarith [hs.2], by linarith [hs.2]⟩
    let w_open : ℝ → H := fun s ↦ if hs : s ∈ Set.Ico s₀ tStar then
      Classical.choose (Classical.choose_spec (h_ex_gt s hs)).1.2 s else wStar
    have hw_open_agree : ∀ {T : ℝ} (hT : T < tStar) {wT : ℝ → H} (hwT : IsSolOn vf s₀ T w₀ wT),
        EqOn w_open wT (Set.Ico s₀ T) := fun {T} hT {wT} hwT s hs ↦ by
      have hs' : s ∈ Set.Ico s₀ tStar := ⟨hs.1, hs.2.trans hT⟩
      simp only [w_open, dite_eq_left hs']
      set T_s : ℝ := Classical.choose (h_ex_gt s hs')
      have hTs := Classical.choose_spec (h_ex_gt s hs')
      have hmin_ge : s₀ ≤ min T_s T := le_min hTs.1.1 (hs.1.trans hs.2.le)
      exact huniq_Icc s₀ (min T_s T) le_rfl hmin_ge w₀ (Classical.choose hTs.1.2) wT
        (isSolOn_mono (Classical.choose_spec hTs.1.2) ⟨hmin_ge, min_le_left T_s T⟩)
        (isSolOn_mono hwT ⟨hmin_ge, min_le_right T_s T⟩) ⟨hs.1, le_min hTs.2.1.le hs.2.le⟩
    have hw_open_deriv : ∀ s ∈ Set.Ico s₀ tStar,
        HasDerivWithinAt w_open (vf s (w_open s)) (Set.Ico s₀ tStar) s := fun s hs ↦ by
      obtain ⟨T, hTS, hsT, hTt⟩ := h_ex_gt s hs; obtain ⟨wT, hwT⟩ := hTS.2
      exact hderiv_Iio Ico_subset_Ici_self ⟨hs.1, hsT⟩
        (hw_open_agree hTt hwT) (hwT.2.2 s ⟨hs.1, hsT.le⟩)
    have h_not_tStar1 : tStar + 1 ∉ S := fun hmem ↦ by linarith [le_csSup hbdd hmem]
    have h_hit_le_tStar : ∀ ε > 0, ε ≤ R → ∃ τ ∈ Set.Icc s₀ tStar, ∃ w : ℝ → H,
        IsSolOn vf s₀ τ w₀ w ∧ ‖w τ - wStar‖ < ε := fun ε hε hεR ↦ by
      rcases h_step_or_hit (tStar + 1) (by linarith) ε hε hεR with ⟨w, hw⟩ | ⟨τ, hτ, w, hw, hhit⟩
      · exact False.elim (h_not_tStar1 ⟨(by linarith : s₀ ≤ tStar + 1), w, hw⟩)
      · exact ⟨τ, ⟨hτ.1, le_csSup hbdd ⟨hτ.1, w, hw⟩⟩, w, hw, hhit⟩
    have h_enter : ∀ n : ℕ, ∃ τ ∈ Set.Ico s₀ tStar,
        ‖w_open τ - wStar‖ < R / ((n : ℝ) + 2) := fun n ↦ by
      obtain ⟨τ, hτ, w, hw, hhit⟩ := h_hit_le_tStar (R / ((n : ℝ) + 2))
        (div_pos hR (by positivity))
        (div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hτ_ne : τ ≠ tStar := by
        rintro rfl
        have hw_tStar_eq : w tStar = wStar := by
          refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
            (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
          obtain ⟨τ', hτ', w', hw', hhit'⟩ := h_hit_le_tStar (min R (ε / 2))
            (lt_min hR (half_pos hε)) (min_le_left _ _)
          have heq_τ' :=
            huniq_Icc s₀ τ' le_rfl hτ'.1 w₀ w w' (isSolOn_mono hw hτ') hw' ⟨hτ'.1, le_rfl⟩
          calc ‖w tStar - wStar‖ ≤ ‖w τ' - wStar‖ :=
                (isSolOn_norm_sub_antitone le_rfl htStar_gt.le hinner_nn hw).1
                  hτ' ⟨htStar_gt.le, le_rfl⟩ hτ'.2
            _ = ‖w' τ' - wStar‖ := by rw [heq_τ']
            _ ≤ 0 + ε := by linarith [hhit'.le, min_le_right R (ε / 2), half_pos hε]
        refine h_not_tStar1 ⟨(by linarith : s₀ ≤ tStar + 1), _,
          isSolOn_trans (w₂ := fun _ ↦ wStar) htStar_gt.le
            (le_add_of_nonneg_right zero_le_one) hw ⟨continuousOn_const, hw_tStar_eq.symm,
              fun s hs ↦ (hasDerivWithinAt_const s (Set.Icc tStar (tStar + 1)) wStar).congr_deriv
                (by simp [hvf_wStar s (htStar_gt.le.trans hs.1)])⟩⟩
      have hτ_lt : τ < tStar := lt_of_le_of_ne hτ.2 hτ_ne
      obtain ⟨wb, hwb⟩ :=
        (h_lt_tStar_mem ((τ + tStar) / 2) ⟨hτ.1.trans (by linarith), by linarith⟩).2
      have heq_w : w_open τ = w τ := by
        rw [hw_open_agree (by linarith) hwb ⟨hτ.1, by linarith⟩]
        exact huniq_Icc s₀ τ le_rfl hτ.1 w₀ wb w
          (isSolOn_mono hwb ⟨hτ.1, by linarith⟩) hw ⟨hτ.1, le_rfl⟩
      exact ⟨τ, ⟨hτ.1, hτ_lt⟩, heq_w ▸ hhit⟩
    have hw_open_lim : Tendsto w_open (𝓝[<] tStar) (𝓝 wStar) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt (R / ε); obtain ⟨τ, hτ, hτ_norm⟩ := h_enter n
      filter_upwards [Ioo_mem_nhdsLT hτ.2] with s hs; rw [dist_eq_norm]
      have hs₀_s : s₀ ≤ s := hτ.1.trans hs.1.le
      obtain ⟨T, hTS, hsT, hTt⟩ := h_ex_gt s ⟨hs₀_s, hs.2⟩; obtain ⟨wT, hwT⟩ := hTS.2
      rw [hw_open_agree hTt hwT ⟨hτ.1, lt_of_lt_of_le hs.1 hsT.le⟩] at hτ_norm
      rw [hw_open_agree hTt hwT ⟨hs₀_s, hsT⟩]
      exact ((isSolOn_norm_sub_antitone le_rfl (hs₀_s.trans hsT.le) hinner_nn hwT).1
        ⟨hτ.1, (lt_of_lt_of_le hs.1 hsT.le).le⟩ ⟨hs₀_s, hsT.le⟩ hs.1.le).trans_lt
        (hτ_norm.trans (by rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hε).mp hn]))
    let w : ℝ → H := fun s ↦ if s < tStar then w_open s else wStar
    have hw_open : EqOn w w_open (Set.Ico s₀ tStar) := fun _ hs ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
    have hw_star : EqOn w (fun _ ↦ wStar) (Set.Ici tStar) := fun _ (hs : tStar ≤ _) ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)
    have hw_tStar : w tStar = wStar := hw_star le_rfl
    have hw_cont_tStar : ContinuousAt w tStar := continuousAt_iff_continuous_left'_right'.mpr
      ⟨by rw [ContinuousWithinAt, hw_tStar]; exact hw_open_lim.congr'
            (by filter_upwards [Ioo_mem_nhdsLT htStar_gt] with s hs
                exact (hw_open ⟨hs.1.le, hs.2⟩).symm),
       by rw [ContinuousWithinAt, hw_tStar]; exact tendsto_const_nhds.congr'
            (by filter_upwards [self_mem_nhdsWithin] with s (hs : tStar < s)
                exact (hw_star (Ioi_subset_Ici_self hs)).symm)⟩
    have hw_deriv_tStar : HasDerivAt w (vf tStar (w tStar)) tStar := by
      rw [hw_tStar, hvf_wStar tStar htStar_gt.le, hasDerivAt_iff_isLittleO_nhds_zero,
        Asymptotics.isLittleO_iff]
      intro c hc
      have hcomp_lim : Tendsto (fun u : ℝ ↦ vf u (w u)) (𝓝 tStar) (𝓝 0) := by
        rw [← hvf_wStar tStar htStar_gt.le]
        exact (hcont (tStar, wStar) ⟨htStar_gt.le, trivial⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hw_tStar ▸ (continuousAt_id.prodMk hw_cont_tStar).tendsto, by
              filter_upwards [Ioi_mem_nhds htStar_gt] with u hu; exact ⟨hu.le, trivial⟩⟩)
      rw [Metric.tendsto_nhds] at hcomp_lim
      obtain ⟨δ₁, hδ₁, hsub₁⟩ :=
        Metric.mem_nhds_iff.mp ((hcomp_lim c hc).and (Ioi_mem_nhds htStar_gt))
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with h hh
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
      simp only [smul_zero, sub_zero, Real.norm_eq_abs]; rw [hw_tStar]
      rcases le_or_gt 0 h with hh_nn | hh_neg
      · rw [hw_star (by linarith : tStar ≤ tStar + h), sub_self, norm_zero]
        exact mul_nonneg hc.le (abs_nonneg h)
      · have ht_lt : tStar + h < tStar := by linarith
        have ht_s₀ : s₀ < tStar + h :=
          (hsub₁ (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hh)).2
        have hmvt : ∀ b ∈ Set.Ioo (tStar + h) tStar,
            ‖w b - w (tStar + h)‖ ≤ c * |b - (tStar + h)| := fun b hb ↦ by
          have hsub_open : Set.Icc (tStar + h) b ⊆ Set.Ico s₀ tStar := fun u hu ↦
            ⟨ht_s₀.le.trans hu.1, hu.2.trans_lt hb.2⟩
          have hd : ∀ u ∈ Set.Icc (tStar + h) b,
              HasDerivWithinAt w (vf u (w u)) (Set.Icc (tStar + h) b) u := fun u hu ↦ by
            have hd_open := (hw_open_deriv u (hsub_open hu)).mono hsub_open
            rw [← hw_open (hsub_open hu)] at hd_open
            exact hd_open.congr (fun v hv ↦ hw_open (hsub_open hv)) (hw_open (hsub_open hu))
          rw [norm_sub_rev, abs_sub_comm]
          simpa only [Real.norm_eq_abs] using
            (convex_Icc (tStar + h) b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
              (fun u hu ↦ by
                have hu_mem : u ∈ Metric.ball tStar δ₁ := by
                  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                  exact ⟨by linarith [hu.1, abs_of_neg hh_neg],
                    by linarith [hu.2, hb.2, abs_nonneg h]⟩
                have h1 := (hsub₁ hu_mem).1; rw [dist_zero_right] at h1; exact h1.le)
              ⟨hb.1.le, le_rfl⟩ ⟨le_rfl, hb.1.le⟩
        have hlim1 : Tendsto (fun b : ℝ ↦ ‖w b - w (tStar + h)‖) (𝓝[<] tStar)
            (𝓝 ‖wStar - w (tStar + h)‖) :=
          hw_tStar ▸ ((hw_cont_tStar.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio tStar))).sub tendsto_const_nhds).norm
        have hle_lim := le_of_tendsto_of_tendsto hlim1
          ((((continuous_id.sub continuous_const).abs.const_mul c).tendsto tStar).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio tStar)))
          (eventually_nhdsWithin_iff.mpr (by
            filter_upwards [Ioi_mem_nhds ht_lt] with b (hb_gt : tStar + h < b)
              (hb_lt : b < tStar)
            simpa only [Pi.sub_apply, id_eq] using hmvt b ⟨hb_gt, hb_lt⟩))
        simp only [Pi.sub_apply, id_eq] at hle_lim
        rwa [norm_sub_rev, show tStar - (tStar + h) = -h by ring, abs_neg] at hle_lim
    refine ⟨w, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
    · rcases lt_trichotomy s tStar with hlt | rfl | hgt
      · obtain ⟨T, hTS, hsT, hTt⟩ := h_ex_gt s ⟨hs, hlt⟩; obtain ⟨wT, hwT⟩ := hTS.2
        exact hcont_Iio subset_rfl ⟨hs, hsT⟩
          (fun _ ht ↦ (hw_open ⟨ht.1, ht.2.trans hTt⟩).trans (hw_open_agree hTt hwT ht))
          (hwT.1 s ⟨hs, hsT.le⟩)
      · exact hw_cont_tStar.continuousWithinAt
      · exact (continuousWithinAt_const (b := wStar)).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t (ht : tStar < t)
              exact hw_star ht.le) (hw_star hgt.le)
    · obtain ⟨T, hTS, hs₀T, hTt⟩ := h_ex_gt s₀ ⟨le_rfl, htStar_gt⟩; obtain ⟨wT, hwT⟩ := hTS.2
      rw [hw_open ⟨le_rfl, htStar_gt⟩, hw_open_agree hTt hwT ⟨le_rfl, hs₀T⟩, hwT.2.1]
    · rcases lt_trichotomy s tStar with hlt | rfl | hgt
      · have hd := (hw_open_deriv s ⟨hs, hlt⟩).congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hw_open ht)
          (hw_open ⟨hs, hlt⟩)
        rw [hw_open ⟨hs, hlt⟩]
        exact hd.mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Set.Iio tStar, isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩)
      · exact hw_deriv_tStar.hasDerivWithinAt
      · rw [hw_star hgt.le, hvf_wStar s hs]
        exact (hasDerivWithinAt_const s (Set.Ici s₀) wStar).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t (ht : tStar < t)
              exact hw_star ht.le) (hw_star hgt.le)
  · rw [not_bddAbove_iff] at hbdd
    let T_of : ℝ → ℝ := fun x ↦ Classical.choose (hbdd x)
    have hT_mem : ∀ x : ℝ, T_of x ∈ S := fun x ↦ (Classical.choose_spec (hbdd x)).1
    have hT_gt : ∀ x : ℝ, x < T_of x := fun x ↦ (Classical.choose_spec (hbdd x)).2
    let w : ℝ → H := fun s ↦ Classical.choose (hT_mem s).2 s
    have hw_agree_T : ∀ {T : ℝ} (hTS : T ∈ S) {wT : ℝ → H} (hwT : IsSolOn vf s₀ T w₀ wT),
        EqOn w wT (Set.Icc s₀ T) := fun {T} hTS {wT} hwT s hs ↦ by
      simp only [w]; have hTs_mem : T_of s ∈ S := hT_mem s
      have hmin_ge : s₀ ≤ min (T_of s) T := le_min hTs_mem.1 (hs.1.trans hs.2)
      exact huniq_Icc s₀ (min (T_of s) T) le_rfl hmin_ge w₀ (Classical.choose hTs_mem.2) wT
        (isSolOn_mono (Classical.choose_spec hTs_mem.2) ⟨hmin_ge, min_le_left _ T⟩)
        (isSolOn_mono hwT ⟨hmin_ge, min_le_right _ T⟩) ⟨hs.1, le_min (hT_gt s).le hs.2⟩
    refine ⟨w, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
    · obtain ⟨wT, hwT⟩ := (hT_mem (s + 1)).2
      exact hcont_Iio subset_rfl ⟨hs, by linarith [hT_gt (s + 1)]⟩
        (hw_agree_T (hT_mem (s + 1)) hwT |>.mono Ico_subset_Icc_self)
        (hwT.1 s ⟨hs, (by linarith [hT_gt (s + 1)] : s < T_of (s + 1)).le⟩)
    · obtain ⟨wT, hwT⟩ := (hT_mem s₀).2
      rw [hw_agree_T (hT_mem s₀) hwT ⟨le_rfl, (hT_gt s₀).le⟩, hwT.2.1]
    · obtain ⟨wT, hwT⟩ := (hT_mem (s + 1)).2
      exact hderiv_Iio subset_rfl ⟨hs, by linarith [hT_gt (s + 1)]⟩
        (hw_agree_T (hT_mem (s + 1)) hwT |>.mono Ico_subset_Icc_self)
        (hwT.2.2 s ⟨hs, (by linarith [hT_gt (s + 1)] : s < T_of (s + 1)).le⟩)

/-- **Proposition 4 (Hilbert contraction regime)**: for $0 < \lambda_1, \lambda_2$, continuous
$\phi_1, \phi_2 \ge 0$ on $[s_0, +\infty)$, and an $\aleph$-contraction $\Psi$ ($\aleph < 1$)
fixing $w^*$, `fxtTVCNDM` admits a unique global forward trajectory from every $w_0 \in H$. -/
theorem existsUnique_forwardTrajectory_fxtTVCNDM_of_contraction [CompleteSpace H]
    {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s₀ ℵ : ℝ} {wStar : H}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hℵ_nn : 0 ≤ ℵ) (hℵ_lt : ℵ < 1)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_nn : ∀ s ≥ s₀, 0 ≤ φ₁ s) (hφ₂_nn : ∀ s ≥ s₀, 0 ≤ φ₂ s)
    (hfix : Ψ wStar = wStar) (hΨ : LipschitzWith ⟨ℵ, hℵ_nn⟩ Ψ) :
    ∀ w₀ : H, ∃ w : ℝ → H, IsForwardTrajectory (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ w₀ w ∧
      ∀ w' : ℝ → H, IsForwardTrajectory (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ w₀ w' →
        ∀ s ≥ s₀, w' s = w s := by
  have hΨ_norm : ∀ w₁ w₂ : H, ‖Ψ w₁ - Ψ w₂‖ ≤ ℵ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    simpa only [dist_eq_norm] using show dist (Ψ w₁) (Ψ w₂) ≤ ℵ * dist w₁ w₂ from
      hΨ.dist_le_mul w₁ w₂
  have hpos : ∀ w ≠ wStar, 0 < ⟪w - wStar, w - Ψ w⟫ := fun w hw ↦
    (inner_sub_fbOp_ge_of_contraction hℵ_lt hΨ_norm hfix w).2.2.2 hw
  have hΨ_loc : ∀ x ≠ wStar, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K Ψ (Metric.closedBall x r) :=
    fun _ _ ↦ ⟨1, zero_lt_one, ⟨ℵ, hℵ_nn⟩, hΨ.lipschitzOnWith⟩
  have hφ_bdd : ∀ T ≥ s₀, ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ s ∈ Set.Icc s₀ T, φ₁ s ≤ M₁) ∧ ∀ s ∈ Set.Icc s₀ T, φ₂ s ≤ M₂ := fun T _ ↦ by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ₁.mono Icc_subset_Ici_self)
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ₂.mono Icc_subset_Ici_self)
    exact ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _,
      fun s hs ↦ (le_abs_self _).trans ((hM₁ s hs).trans (le_max_left _ _)),
      fun s hs ↦ (le_abs_self _).trans ((hM₂ s hs).trans (le_max_left _ _))⟩
  have hex := global_existence_of_uniform_annulus_bounds (wStar := wStar)
    (continuousOn_uncurry_fxtTVCNDM hlam₁ hlam₂ hφ₁ hφ₂ hfix
      hΨ.continuous.continuousAt hΨ.continuous.continuousOn)
    (fun s _ ↦ fxtTVCNDM_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hfix s)
    (fun s hs w ↦ fxtTVCNDM_inner_nonpos (hφ₁_nn s hs) (hφ₂_nn s hs) hpos w)
    (fun _ _ ha hab _ _ _ ↦ isSolOn_unique_Icc ha hab hφ₁ hφ₂ hφ₁_nn hφ₂_nn hpos hΨ_loc)
    (fun T hT R _ ↦ by
      obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ := hφ_bdd T hT
      refine ⟨(⟨M₁ * ((1 + ℵ) * R) ^ lam₁ + M₂ * ((1 + ℵ) * R) ^ lam₂, by positivity⟩ : ℝ≥0),
        fun s hs w hw ↦ ?_⟩
      rw [norm_fxtTVCNDM_eq hlam₁ hlam₂ (hφ₁_nn s hs.1) (hφ₂_nn s hs.1)]
      have hres : ‖w - Ψ w‖ ≤ (1 + ℵ) * R :=
        ((fixedPoint_residual_bounds_of_norm_sub_le hΨ_norm hfix w).2.2.1.2).trans
          (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hw) (by linarith))
      exact add_le_add
        (mul_le_mul (hM₁ s hs) (Real.rpow_le_rpow (norm_nonneg _) hres hlam₁.le)
          (Real.rpow_nonneg (norm_nonneg _) _) hM₁_nn)
        (mul_le_mul (hM₂ s hs) (Real.rpow_le_rpow (norm_nonneg _) hres hlam₂.le)
          (Real.rpow_nonneg (norm_nonneg _) _) hM₂_nn))
    (fun T hT dmin hdmin R _ ↦ by
      obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩ := hφ_bdd T hT
      let Ann : Set H := {w : H | dmin / 2 ≤ ‖w - wStar‖ ∧ ‖w - wStar‖ ≤ R + dmin / 2}
      obtain ⟨K, hK⟩ := lipschitzOnWith_fxtTVCNDM_of_bounds (φ₁ := φ₁) (φ₂ := φ₂)
        (lam₁ := lam₁) (lam₂ := lam₂)
        (δ := (1 - ℵ) * (dmin / 2)) (M := (1 + ℵ) * (R + dmin / 2)) (M₁ := M₁) (M₂ := M₂)
        (mul_pos (sub_pos.mpr hℵ_lt) (half_pos hdmin)) (by nlinarith) hM₁_nn hM₂_nn
        hΨ.lipschitzOnWith
        (fun w (hw : w ∈ Ann) ↦ (mul_le_mul_of_nonneg_left hw.1 (sub_pos.mpr hℵ_lt).le).trans
          (fixedPoint_residual_bounds_of_norm_sub_le hΨ_norm hfix w).2.2.1.1)
        (fun w (hw : w ∈ Ann) ↦
          ((fixedPoint_residual_bounds_of_norm_sub_le hΨ_norm hfix w).2.2.1.2).trans
            (mul_le_mul_of_nonneg_left hw.2 (by linarith)))
      refine ⟨dmin / 2, half_pos hdmin, K, fun x₀ hx₀_low hx₀_high s hs ↦
        (hK s (hφ₁_nn s hs.1) (hM₁ s hs) (hφ₂_nn s hs.1) (hM₂ s hs)).mono fun w hw ↦ ?_⟩
      have hwx : ‖w - x₀‖ ≤ dmin / 2 := by simpa [dist_eq_norm] using hw
      have h1 : ‖w - wStar‖ ≤ ‖w - x₀‖ + ‖x₀ - wStar‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (w - x₀) (x₀ - wStar)
      have h2 : ‖x₀ - wStar‖ ≤ ‖w - x₀‖ + ‖w - wStar‖ := by
        simpa only [norm_sub_rev x₀ w, sub_add_sub_cancel] using norm_add_le (x₀ - w) (w - wStar)
      exact ⟨by linarith, by linarith⟩)
  exact fun w₀ ↦ ⟨Classical.choose (hex w₀), Classical.choose_spec (hex w₀),
    fun w' hw' ↦ fxtTVCNDM_trajectory_unique hφ₁ hφ₂ hφ₁_nn hφ₂_nn hfix hpos hΨ_loc
      hw' (Classical.choose_spec (hex w₀))⟩

/-- **Proposition 4 (finite-dimensional locally Lipschitz regime)**: on a finite-dimensional real
Hilbert space, if $\lambda_1, \lambda_2 > 0$, $\phi_1, \phi_2 \ge 0$ are continuous on
$[s_0, +\infty)$, and $\Psi$ is locally Lipschitz with $\Psi(w^*) = w^*$ and
$\langle w - w^*, w - \Psi(w) \rangle > 0$ for $w \ne w^*$, then `fxtTVCNDM` admits a unique
global forward trajectory from every $w_0 \in H$. -/
theorem existsUnique_forwardTrajectory_fxtTVCNDM_of_finiteDimensional [FiniteDimensional ℝ H]
    {Ψ : H → H} {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ s₀ : ℝ} {wStar : H}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_nn : ∀ s ≥ s₀, 0 ≤ φ₁ s) (hφ₂_nn : ∀ s ≥ s₀, 0 ≤ φ₂ s)
    (hfix : Ψ wStar = wStar) (hpos : ∀ w ≠ wStar, 0 < ⟪w - wStar, w - Ψ w⟫)
    (hΨ_loc : ∀ x : H, ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K Ψ (Metric.closedBall x r)) :
    ∀ w₀ : H, ∃ w : ℝ → H, IsForwardTrajectory (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ w₀ w ∧
      ∀ w' : ℝ → H, IsForwardTrajectory (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂) s₀ w₀ w' →
        ∀ s ≥ s₀, w' s = w s := by
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun x ↦
    let ⟨r, hr, _, hlip⟩ := hΨ_loc x
    hlip.continuousOn.continuousAt (Metric.closedBall_mem_nhds x hr)
  have hcont := continuousOn_uncurry_fxtTVCNDM hlam₁ hlam₂ hφ₁ hφ₂ hfix
    hΨ_cont.continuousAt hΨ_cont.continuousOn
  have hex := global_existence_of_uniform_annulus_bounds (wStar := wStar) hcont
    (fun s _ ↦ fxtTVCNDM_of_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hfix s)
    (fun s hs w ↦ fxtTVCNDM_inner_nonpos (hφ₁_nn s hs) (hφ₂_nn s hs) hpos w)
    (fun _ _ ha hab _ _ _ ↦
      isSolOn_unique_Icc ha hab hφ₁ hφ₂ hφ₁_nn hφ₂_nn hpos fun x _ ↦ hΨ_loc x)
    (fun _ _ R _ ↦ by
      obtain ⟨L, hL⟩ :=
        (isCompact_Icc.prod (isCompact_closedBall wStar R)).exists_bound_of_continuousOn
          (hcont.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _)))
      exact ⟨⟨max L 0, le_max_right _ _⟩,
        fun s hs w hw ↦ (hL (s, w) ⟨hs, hw⟩).trans (le_max_left _ _)⟩)
    (fun T hT dmin hdmin R _ ↦ by
      have hAnn_comp : IsCompact {x : H | dmin ≤ ‖x - wStar‖ ∧ ‖x - wStar‖ ≤ R} :=
        (isCompact_closedBall wStar R).of_isClosed_subset
          ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
            (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
          fun x hx ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2
      have h_ball : ∀ y ≠ wStar, ∃ r_y > 0, ∃ K_y : ℝ≥0, ∀ s ∈ Set.Icc s₀ T,
          LipschitzOnWith K_y (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s) (Metric.closedBall y r_y) :=
        fun y hy ↦ exists_ball_lipschitzOnWith_fxtTVCNDM le_rfl hT hφ₁ hφ₂ hφ₁_nn hφ₂_nn
          hy hpos (fun x _ ↦ hΨ_loc x)
      classical
      let r_of : H → ℝ := fun y ↦
        if hy : y ≠ wStar then Classical.choose (h_ball y hy) else dmin / 2
      let K_of : H → ℝ≥0 := fun y ↦
        if hy : y ≠ wStar then Classical.choose (Classical.choose_spec (h_ball y hy)).2 else 0
      obtain ⟨F, _, hF_cover⟩ := hAnn_comp.elim_nhds_subcover (fun y ↦ Metric.ball y (r_of y))
        fun y _ ↦ Metric.ball_mem_nhds y (by
          dsimp only [r_of]; split_ifs with hy
          · exact (Classical.choose_spec (h_ball y hy)).1
          · exact half_pos hdmin)
      obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (ι := F)
        (c := fun y : F ↦ Metric.ball y.1 (r_of y.1))
        hAnn_comp (fun _ ↦ Metric.isOpen_ball) (by simpa [Set.iUnion_subtype] using hF_cover)
      refine ⟨δ / 2, half_pos hδ, F.sup K_of, fun x₀ hx₀_low hx₀_high s hs ↦ ?_⟩
      obtain ⟨⟨y, hyF⟩, hy_sub⟩ := hleb x₀ ⟨hx₀_low, hx₀_high⟩
      have hx₀_ball : x₀ ∈ Metric.ball y (r_of y) := hy_sub (Metric.mem_ball_self hδ)
      have hy_ne : y ≠ wStar := by
        rintro rfl
        simp only [r_of, ne_eq, not_true_eq_false, ↓reduceDIte, Metric.mem_ball, dist_eq_norm]
          at hx₀_ball
        linarith
      exact ((by
        simp only [r_of, K_of, hy_ne, ne_eq, not_false_eq_true, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (h_ball y hy_ne)).2) s hs :
          LipschitzOnWith (K_of y) (fxtTVCNDM Ψ φ₁ φ₂ lam₁ lam₂ s)
            (Metric.closedBall y (r_of y))).mono
        ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans
          (hy_sub.trans Metric.ball_subset_closedBall))).weaken (Finset.le_sup hyF))
  exact fun w₀ ↦ ⟨Classical.choose (hex w₀), Classical.choose_spec (hex w₀),
    fun w' hw' ↦ fxtTVCNDM_trajectory_unique hφ₁ hφ₂ hφ₁_nn hφ₂_nn hfix hpos (fun x _ ↦ hΨ_loc x)
      hw' (Classical.choose_spec (hex w₀))⟩

end UniquenessAndExistence

end WellPosedness

/-! ### 5. Global Fixed-Time Convergence (Theorem 2) and Explicit Settling Bounds (Corollary 1) -/

section FixedTimeStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fxt_term_le {φ c b r res inn lam : ℝ} (hφ : 0 ≤ φ) (hc : 0 ≤ c) (hb : b ≠ 0)
    (hr : 0 < r) (hres : 0 < res) (hcoerc : c * r ^ 2 ≤ inn)
    (hpow : res ^ (1 - lam) ≤ b * r ^ (1 - lam)) :
    (2 ^ ((1 + lam) / 2) * (c / b)) * φ * (r ^ 2 / 2) ^ ((1 + lam) / 2) ≤
      φ / res ^ (1 - lam) * inn := by
  have hr_sq : (r ^ 2 / 2) ^ ((1 + lam) / 2) = r ^ (1 + lam) / 2 ^ ((1 + lam) / 2) := by
    rw [Real.div_rpow (sq_nonneg _) zero_le_two, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 2; ring
  have halg : φ * (c * r ^ 2) / (b * r ^ (1 - lam)) =
      (2 ^ ((1 + lam) / 2) * (c / b)) * φ * (r ^ 2 / 2) ^ ((1 + lam) / 2) := by
    have h2 : r ^ (2 : ℕ) = r ^ (2 : ℝ) := by norm_num
    rw [hr_sq, h2, show φ * (c * r ^ (2 : ℝ)) / (b * r ^ (1 - lam)) =
      φ * (c / b) * (r ^ (2 : ℝ) / r ^ (1 - lam)) by ring, ← Real.rpow_sub hr,
      show (2 : ℝ) - (1 - lam) = 1 + lam by ring]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two _).ne']
  rw [← halg, div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hφ ((mul_nonneg hc (sq_nonneg _)).trans hcoerc))
    (mul_le_mul_of_nonneg_left hcoerc hφ) (Real.rpow_pos_of_pos hres _) hpow

/-- **Theorem 2**: on a real Hilbert space, under `IsStandingAssumption P Q piP piQ ξ μ`,
for $0 < \lambda_1 < 1 < \lambda_2$ and continuous positive gains $\phi_1, \phi_2$ on
$[s_0, +\infty)$ satisfying the improper-integral reachability inequalities with
$\aleph = \mathrm{fbStrictContractionConst}\ \Pi_{\mathcal{P}}\ \Pi_{\mathcal{Q}}\ \xi\ \mu$,
$\vartheta_i = (1 + \lambda_i) / 2$, $m_1 = 2^{\vartheta_1} (1 - \aleph) /
(1 + \aleph)^{1 - \lambda_1}$, and $m_2 = 2^{\vartheta_2} (1 - \aleph)^{\lambda_2}$, every
trajectory from $w_0 \in H$ is unique and reaches $w^* = \mathrm{uniqueInclusionSolution}\ h$ in
fixed time `lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂`. -/
theorem fxtTVCNDM_fixedTimeStable {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ lam₁ lam₂ s₀ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici s₀)) (hφ₂ : ContinuousOn φ₂ (Set.Ici s₀))
    (hφ₁_pos : ∀ s ≥ s₀, 0 < φ₁ s) (hφ₂_pos : ∀ s ≥ s₀, 0 < φ₂ s)
    (hint₂ :
      let ℵ := fbStrictContractionConst piP piQ ξ μ
      let ϑ₂ := (1 + lam₂) / 2; let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
      ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₂ x))
    (hint₁ :
      let ℵ := fbStrictContractionConst piP piQ ξ μ
      let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
      let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
      ENNReal.ofReal
        (gainPrimitive φ₁ s₀ (gainPrimitiveInv φ₂ s₀ (1 / (m₂ * (ϑ₂ - 1)))) +
          1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi s₀, ENNReal.ofReal (φ₁ x)) :
    let ℵ := fbStrictContractionConst piP piQ ξ μ
    let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
    let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
    let wStar := uniqueInclusionSolution h
    (∀ w₀ : H, ∃ w : ℝ → H, IsForwardTrajectory (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) s₀ w₀ w ∧
      ∀ w' : ℝ → H, IsForwardTrajectory (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) s₀ w₀ w' →
        ∀ s ≥ s₀, w' s = w s) ∧
      IsFixedTimeStableAt (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) s₀ wStar ∧
      ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) s₀ w₀ w →
        ∀ s ≥ lyapunovSettlingBound φ₁ φ₂ s₀ m₁ m₂ ϑ₁ ϑ₂, w s = wStar := by
  intro ℵ ϑ₁ ϑ₂ m₁ m₂ wStar
  obtain ⟨hℵ_mem, hc_le⟩ :=
    fbStrictContractionConst_mem_Ioo_and_ge h.mu_pos h.one_add_mul_pos h.quad_cond_pos
  have h1m_pos : 0 < 1 - ℵ := sub_pos.mpr hℵ_mem.2
  have h1p_pos : 0 < 1 + ℵ := by linarith [hℵ_mem.1]
  have hΨ_norm : ∀ w₁ w₂ : H, ‖fbOp P Q μ w₁ - fbOp P Q μ w₂‖ ≤ ℵ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦
    (h.norm_fbOp_sub_le w₁ w₂).trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _))
  have hfix : fbOp P Q μ wStar = wStar := fbOp_uniqueInclusionSolution h
  have hstab := isFixedTimeStableAt_of_half_norm_sq_odi
    ((isEquilibriumAfter_fxtTVCNDM_iff_mem_fixedPoints
      (fun s hs ↦ hφ₁_pos s hs.le) (fun s hs ↦ hφ₂_pos s hs.le)).mpr hfix)
    (by positivity) (by positivity) (by linarith) (by linarith)
    hφ₁ hφ₂ hφ₁_pos hφ₂_pos hint₂ hint₁ fun _ w _ s hs hne ↦ by
      set x : H := w s
      have hx_not_fix : x ∉ Function.fixedPoints (fbOp P Q μ) := fun hfx ↦
        hne ((mem_fixedPoints_fbOp_iff_eq_uniqueInclusionSolution h).mp hfx)
      have hr_pos : 0 < ‖x - wStar‖ := norm_sub_pos_iff.mpr hne
      have hres_pos : 0 < ‖x - fbOp P Q μ x‖ := norm_sub_pos_iff.mpr fun he ↦ hx_not_fix he.symm
      have hbounds := fixedPoint_residual_bounds_of_norm_sub_le hΨ_norm hfix x
      have hcoerc : (1 - ℵ) * ‖x - wStar‖ ^ 2 ≤ ⟪x - wStar, x - fbOp P Q μ x⟫ := by
        rw [real_inner_comm]; exact hbounds.2.1
      have hterm1 := fxt_term_le (hφ₁_pos s hs.le).le h1m_pos.le
        (Real.rpow_pos_of_pos h1p_pos _).ne' hr_pos hres_pos hcoerc
        (by rw [← Real.mul_rpow h1p_pos.le (norm_nonneg _)]
            exact Real.rpow_le_rpow hres_pos.le hbounds.2.2.1.2 (sub_pos.mpr hlam₁_lt).le)
      have hterm2 := fxt_term_le (hφ₂_pos s hs.le).le h1m_pos.le
        (Real.rpow_pos_of_pos h1m_pos _).ne' hr_pos hres_pos hcoerc
        (by rw [← Real.mul_rpow h1m_pos.le (norm_nonneg _)]
            exact Real.rpow_le_rpow_of_nonpos (mul_pos h1m_pos hr_pos) hbounds.2.2.1.1
              (sub_nonpos.mpr hlam₂_gt.le))
      have h1m_sub : (1 - ℵ) / (1 - ℵ) ^ (1 - lam₂) = (1 - ℵ) ^ lam₂ := by
        rw [div_eq_iff (Real.rpow_pos_of_pos h1m_pos _).ne', ← Real.rpow_add h1m_pos,
          show lam₂ + (1 - lam₂) = 1 by ring, Real.rpow_one]
      rw [fxtTVCNDM_apply, real_inner_smul_right,
        fxtGainCoeff_of_not_mem_fixedPoints φ₁ φ₂ lam₁ lam₂ hx_not_fix]
      dsimp only [m₁, m₂, ϑ₁, ϑ₂] at *; rw [← h1m_sub]; linarith
  exact ⟨existsUnique_forwardTrajectory_fxtTVCNDM_of_contraction
    hlam₁_pos (zero_lt_one.trans hlam₂_gt) hℵ_mem.1.le hℵ_mem.2 hφ₁ hφ₂
    (fun s hs ↦ (hφ₁_pos s hs).le) (fun s hs ↦ (hφ₂_pos s hs).le) hfix
    (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hΨ_norm w₁ w₂),
    hstab.1, hstab.2⟩

private lemma fxtTVCNDM_fixedTimeStable_cor {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ lam₁ lam₂ Tmax : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    (hφ₁ : ContinuousOn φ₁ (Set.Ici 0)) (hφ₂ : ContinuousOn φ₂ (Set.Ici 0))
    (hφ₁_pos : ∀ s ≥ 0, 0 < φ₁ s) (hφ₂_pos : ∀ s ≥ 0, 0 < φ₂ s)
    (hspec :
      let ℵ := fbStrictContractionConst piP piQ ξ μ
      let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
      let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
      0 < m₁ → 0 < m₂ → ϑ₁ < 1 → 1 < ϑ₂ →
        (ENNReal.ofReal (1 / (m₂ * (ϑ₂ - 1))) <
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ₂ x)) ∧
        (ENNReal.ofReal (gainPrimitive φ₁ 0 (gainPrimitiveInv φ₂ 0 (1 / (m₂ * (ϑ₂ - 1)))) +
          1 / (m₁ * (1 - ϑ₁))) < ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ₁ x)) ∧
        lyapunovSettlingBound φ₁ φ₂ 0 m₁ m₂ ϑ₁ ϑ₂ = Tmax) :
    IsFixedTimeStableAt (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) 0
        (uniqueInclusionSolution h) ∧
      ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory (fxtTVCNDM (fbOp P Q μ) φ₁ φ₂ lam₁ lam₂) 0 w₀ w →
        ∀ s ≥ Tmax, w s = uniqueInclusionSolution h := by
  obtain ⟨hℵ_mem, _⟩ :=
    fbStrictContractionConst_mem_Ioo_and_ge h.mu_pos h.one_add_mul_pos h.quad_cond_pos
  have h1m : 0 < 1 - fbStrictContractionConst piP piQ ξ μ := sub_pos.mpr hℵ_mem.2
  have h1p : 0 < 1 + fbStrictContractionConst piP piQ ξ μ := by linarith [hℵ_mem.1]
  obtain ⟨hint₂, hint₁, hT⟩ := hspec (by positivity) (by positivity) (by linarith) (by linarith)
  have hth := (fxtTVCNDM_fixedTimeStable h hlam₁_pos hlam₁_lt hlam₂_gt
    hφ₁ hφ₂ hφ₁_pos hφ₂_pos hint₂ hint₁).2
  rwa [hT] at hth

/-- **Corollary 1 (i)**: constant gains $\phi_1 \equiv \varpi_0 > 0$,
$\phi_2 \equiv \varrho_0 > 0$ yield fixed-time stability from $s_0 = 0$ with bound
$(\varpi_0 m_1 (1 - \vartheta_1))^{-1} + (\varrho_0 m_2 (\vartheta_2 - 1))^{-1}$. -/
theorem fxtTVCNDM_fixedTimeStable_const {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ lam₁ lam₂ ϖ₀ ϱ₀ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) :
    let ℵ := fbStrictContractionConst piP piQ ξ μ
    let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
    let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
    let wStar := uniqueInclusionSolution h
    let Tmax := 1 / (ϖ₀ * m₁ * (1 - ϑ₁)) + 1 / (ϱ₀ * m₂ * (ϑ₂ - 1))
    IsFixedTimeStableAt (fxtTVCNDM (fbOp P Q μ) (fun _ ↦ ϖ₀) (fun _ ↦ ϱ₀) lam₁ lam₂) 0 wStar ∧
      ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory (fxtTVCNDM (fbOp P Q μ) (fun _ ↦ ϖ₀) (fun _ ↦ ϱ₀) lam₁ lam₂) 0 w₀ w →
        ∀ s ≥ Tmax, w s = wStar :=
  fxtTVCNDM_fixedTimeStable_cor h hlam₁_pos hlam₁_lt hlam₂_gt continuousOn_const
    continuousOn_const (fun _ _ ↦ hϖ₀) (fun _ _ ↦ hϱ₀) fun hm₁ hm₂ hϑ₁ hϑ₂ ↦
    ⟨by rw [lintegral_const_gain hϱ₀]; exact ENNReal.ofReal_lt_top,
     by rw [lintegral_const_gain hϖ₀]; exact ENNReal.ofReal_lt_top,
     lyapunovSettlingBound_const_const hϖ₀ hϱ₀ hm₁ hm₂ hϑ₁ hϑ₂⟩

/-- **Corollary 1 (ii)**: harmonic gains $\phi_1(s) = \varpi_0 / (s + \tau)$,
$\phi_2(s) = \varrho_0 / (s + \tau)$ ($\varpi_0, \varrho_0, \tau > 0$) yield fixed-time stability
from $s_0 = 0$ with bound
$\tau \exp((\varpi_0 m_1 (1 - \vartheta_1))^{-1} + (\varrho_0 m_2 (\vartheta_2 - 1))^{-1})
- \tau$. -/
theorem fxtTVCNDM_fixedTimeStable_harmonic {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ lam₁ lam₂ ϖ₀ ϱ₀ τ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hτ : 0 < τ) :
    let ℵ := fbStrictContractionConst piP piQ ξ μ
    let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
    let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
    let wStar := uniqueInclusionSolution h
    let Tmax := τ * Real.exp (1 / (ϖ₀ * m₁ * (1 - ϑ₁)) + 1 / (ϱ₀ * m₂ * (ϑ₂ - 1))) - τ
    IsFixedTimeStableAt
        (fxtTVCNDM (fbOp P Q μ) (fun s ↦ ϖ₀ / (s + τ)) (fun s ↦ ϱ₀ / (s + τ)) lam₁ lam₂)
        0 wStar ∧
      ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory
          (fxtTVCNDM (fbOp P Q μ) (fun s ↦ ϖ₀ / (s + τ)) (fun s ↦ ϱ₀ / (s + τ)) lam₁ lam₂)
          0 w₀ w →
        ∀ s ≥ Tmax, w s = wStar :=
  fxtTVCNDM_fixedTimeStable_cor h hlam₁_pos hlam₁_lt hlam₂_gt
    (continuousOn_harmonic_gain ϖ₀ hτ) (continuousOn_harmonic_gain ϱ₀ hτ)
    (fun _ hs ↦ harmonic_gain_pos hϖ₀ hτ hs) (fun _ hs ↦ harmonic_gain_pos hϱ₀ hτ hs)
    fun hm₁ hm₂ hϑ₁ hϑ₂ ↦
    ⟨by rw [lintegral_harmonic_gain hϱ₀ hτ]; exact ENNReal.ofReal_lt_top,
     by rw [lintegral_harmonic_gain hϖ₀ hτ]; exact ENNReal.ofReal_lt_top,
     lyapunovSettlingBound_harmonic_harmonic hϖ₀ hϱ₀ hτ hm₁ hm₂ hϑ₁ hϑ₂⟩

/-- **Corollary 1 (iii)**: mixed gains $\phi_1 \equiv \varpi_0$,
$\phi_2(s) = \varrho_0 / (s + \tau)$ ($\varpi_0, \varrho_0, \tau > 0$) yield fixed-time stability
from $s_0 = 0$ with bound
$\tau \exp((\varrho_0 m_2 (\vartheta_2 - 1))^{-1}) + (\varpi_0 m_1 (1 - \vartheta_1))^{-1}
- \tau$. -/
theorem fxtTVCNDM_fixedTimeStable_const_harmonic {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ lam₁ lam₂ ϖ₀ ϱ₀ τ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hτ : 0 < τ) :
    let ℵ := fbStrictContractionConst piP piQ ξ μ
    let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
    let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
    let wStar := uniqueInclusionSolution h
    let Tmax := τ * Real.exp (1 / (ϱ₀ * m₂ * (ϑ₂ - 1))) + 1 / (ϖ₀ * m₁ * (1 - ϑ₁)) - τ
    IsFixedTimeStableAt
        (fxtTVCNDM (fbOp P Q μ) (fun _ ↦ ϖ₀) (fun s ↦ ϱ₀ / (s + τ)) lam₁ lam₂) 0 wStar ∧
      ∀ (w₀ : H) (w : ℝ → H),
        IsForwardTrajectory
          (fxtTVCNDM (fbOp P Q μ) (fun _ ↦ ϖ₀) (fun s ↦ ϱ₀ / (s + τ)) lam₁ lam₂) 0 w₀ w →
        ∀ s ≥ Tmax, w s = wStar :=
  fxtTVCNDM_fixedTimeStable_cor h hlam₁_pos hlam₁_lt hlam₂_gt
    continuousOn_const (continuousOn_harmonic_gain ϱ₀ hτ)
    (fun _ _ ↦ hϖ₀) (fun _ hs ↦ harmonic_gain_pos hϱ₀ hτ hs) fun hm₁ hm₂ hϑ₁ hϑ₂ ↦
    ⟨by rw [lintegral_harmonic_gain hϱ₀ hτ]; exact ENNReal.ofReal_lt_top,
     by rw [lintegral_const_gain hϖ₀]; exact ENNReal.ofReal_lt_top,
     lyapunovSettlingBound_const_harmonic hϖ₀ hϱ₀ hτ hm₁ hm₂ hϑ₁ hϑ₂⟩

/-- **Corollary 1 (iv)**: power-law gains $\phi_1(s) = \varpi_0 / (s + \tau)^{\alpha_1}$,
$\phi_2(s) = \varrho_0 / (s + \tau)^{\alpha_2}$ ($\varpi_0, \varrho_0, \tau > 0$,
$\alpha_1, \alpha_2 \ne 1$) yield fixed-time stability from $s_0 = 0$ with bound
$(\alpha^{(1 - \alpha_1)/(1 - \alpha_2)} + (1 - \alpha_1) /
(\varpi_0 m_1 (1 - \vartheta_1)))^{1 / (1 - \alpha_1)} - \tau$, where
$\alpha = (1 - \alpha_2) / (\varrho_0 m_2 (\vartheta_2 - 1)) + \tau^{1 - \alpha_2}$. -/
theorem fxtTVCNDM_fixedTimeStable_power {P : H → Set H} {Q : H → H}
    {piP piQ ξ μ lam₁ lam₂ ϖ₀ ϱ₀ τ α₁ α₂ : ℝ} (h : IsStandingAssumption P Q piP piQ ξ μ)
    (hlam₁_pos : 0 < lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂_gt : 1 < lam₂)
    (hϖ₀ : 0 < ϖ₀) (hϱ₀ : 0 < ϱ₀) (hτ : 0 < τ) (hα₁ : α₁ ≠ 1) (hα₂ : α₂ ≠ 1)
    (hα_pos :
      let ℵ := fbStrictContractionConst piP piQ ξ μ
      let ϑ₂ := (1 + lam₂) / 2; let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
      0 < (1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) + τ ^ (1 - α₂))
    (hβ_pos :
      let ℵ := fbStrictContractionConst piP piQ ξ μ
      let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
      let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
      let α := (1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) + τ ^ (1 - α₂)
      0 < α ^ ((1 - α₁) / (1 - α₂)) + (1 - α₁) / (ϖ₀ * m₁ * (1 - ϑ₁))) :
    let ℵ := fbStrictContractionConst piP piQ ξ μ
    let ϑ₁ := (1 + lam₁) / 2; let ϑ₂ := (1 + lam₂) / 2
    let m₁ := 2 ^ ϑ₁ * ((1 - ℵ) / (1 + ℵ) ^ (1 - lam₁)); let m₂ := 2 ^ ϑ₂ * (1 - ℵ) ^ lam₂
    let α := (1 - α₂) / (ϱ₀ * m₂ * (ϑ₂ - 1)) + τ ^ (1 - α₂)
    let wStar := uniqueInclusionSolution h
    let Tmax :=
      (α ^ ((1 - α₁) / (1 - α₂)) + (1 - α₁) / (ϖ₀ * m₁ * (1 - ϑ₁))) ^ (1 / (1 - α₁)) - τ
    IsFixedTimeStableAt (fxtTVCNDM (fbOp P Q μ)
        (fun s ↦ ϖ₀ / (s + τ) ^ α₁) (fun s ↦ ϱ₀ / (s + τ) ^ α₂) lam₁ lam₂) 0 wStar ∧
      ∀ (w₀ : H) (w : ℝ → H), IsForwardTrajectory (fxtTVCNDM (fbOp P Q μ)
          (fun s ↦ ϖ₀ / (s + τ) ^ α₁) (fun s ↦ ϱ₀ / (s + τ) ^ α₂) lam₁ lam₂) 0 w₀ w →
        ∀ s ≥ Tmax, w s = wStar :=
  fxtTVCNDM_fixedTimeStable_cor h hlam₁_pos hlam₁_lt hlam₂_gt
    (continuousOn_power_gain ϖ₀ α₁ hτ) (continuousOn_power_gain ϱ₀ α₂ hτ)
    (fun _ hs ↦ power_gain_pos hϖ₀ hτ α₁ hs) (fun _ hs ↦ power_gain_pos hϱ₀ hτ α₂ hs)
    fun hm₁ hm₂ hϑ₁ hϑ₂ ↦
    lyapunovSettlingBound_power_power hϖ₀ hϱ₀ hτ hα₁ hα₂ hm₁ hm₂ hϑ₁ hϑ₂ hα_pos hβ_pos

end FixedTimeStability

end Papers.arxiv_2610_05142
