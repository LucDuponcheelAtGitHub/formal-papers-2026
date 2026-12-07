module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2603_26460.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Fisher Information Matrices and Observational Pullback (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of the observational,
interventional, and mixed Fisher information matrices, positive definiteness, exact determinants,
and the Jacobian pullback identity relating structures `S1` and `S2` along the observational
equivalence map `gamma` in `arXiv:2603.26460`.

## Main declarations

- **Observational & interventional Fisher information matrices**:
  `fisherObs1`, `fisherObs2`, `fisherObs3`, `fisherInt1`, `fisherInt2`, `fisherInt3`.
- **Mixed Fisher information matrices & limiting Hessian matrices**:
  `fisherMix1`, `fisherMix2`, `hessianMix2Lim`, `fisherMix3`, diagonal representations, positive
  definiteness (`fisherObs1_posDef`, `fisherObs2_posDef`, `fisherObs3_posDef`, `fisherMix1_posDef`,
  `hessianMix2Lim_posDef`, `fisherMix2_posDef`, `fisherMix3_posDef`), and exact determinants
  (`det_fisherObs1`, `det_fisherObs2`, `det_fisherObs3`, `det_fisherMix1`, `det_hessianMix2Lim`,
  `det_fisherMix2`, `det_fisherMix3`).
- **Observational equivalence pullback**:
  `gammaJac`, `det_gammaJac`, `fisherObs1_eq_pullback_fisherObs2`,
  `det_fisherObs1_eq_det_fisherObs2_gamma`, `det_fisherObs2_gamma_rpow_div`, and the
  formalization-note counterexample `det_fisherMix3_ne_one_sub_eta_formula`.

## Source correspondence

Corresponds to `arXiv:2603.26460`:
- Appendix B (`uai2026-template.tex:763–781`): `fisherObs1`, `fisherObs2`,
  `fisherObs3`, `fisherObs1_eq_pullback_fisherObs2`, `det_fisherObs1_eq_det_fisherObs2_gamma`,
  `det_fisherObs2_gamma_rpow_div`.
- Appendix F (Eqs. (55)–(57), `uai2026-template.tex:1060–1089`): `fisherInt1`,
  `fisherInt2`, `fisherInt3`, `fisherMix1`, `fisherMix2`, `fisherMix3`, `det_fisherMix1`,
  `det_fisherMix2`, `det_fisherMix3`.

## Formalization Notes

- In Appendix F (Eq. (57), `uai2026-template.tex:1088`), the determinant of
  $\eta I_3^X(\theta^*) + (1 - \eta) I_3^Y(\theta^*)$ is printed as
  $(1 - \eta) / (4 \tau_2^{*4} \tau_1^{*4})$, whereas the $(2, 2)$ entry of $I_3^Y$ is $0$ so the
  exact determinant is $\eta / (4 \tau_2^{*4} \tau_1^{*4})$ (`det_fisherMix3`, with counterexample
  `det_fisherMix3_ne_one_sub_eta_formula` for $\eta \neq 1/2$).
- In Appendix B (`uai2026-template.tex:770`) and Appendix F (`uai2026-template.tex:1067`), the
  displayed diagonal entries of $I_2^X$ and $I_2^Y$ swap the positions of $\tau_1^2$ and $\tau_2^2$
  relative to the parameter ordering $\theta = (w, \tau_1^2, \tau_2^2)$; `fisherObs2` and
  `fisherInt2` use the coordinate-aligned parameter ordering so that
  $J_\gamma(\theta)^\top I_2(\gamma(\theta)) J_\gamma(\theta) = I_1(\theta)$ holds literally
  (`fisherObs1_eq_pullback_fisherObs2`).
-/

public section

noncomputable section

open Real
open scoped Matrix

namespace Papers.arxiv_2603_26460

/-- Observational Fisher information matrix under `S1` at `(w, τ₁Sq, τ₂Sq)`. -/
def fisherObs1 (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![θ.2.2 / θ.2.1, 1 / (2 * θ.2.1 ^ 2), 1 / (2 * θ.2.2 ^ 2)]

/-- Observational Fisher information matrix under `S2` at `(w, τ₁Sq, τ₂Sq)`. -/
def fisherObs2 (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![θ.2.1 / θ.2.2, 1 / (2 * θ.2.1 ^ 2), 1 / (2 * θ.2.2 ^ 2)]

/-- Observational Fisher information matrix under `S3` at `(τ₁Sq, τ₂Sq)`. -/
def fisherObs3 (θ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / (2 * θ.1 ^ 2), 1 / (2 * θ.2 ^ 2)]

/-- Interventional Fisher information matrix under `S1` for `do(Y(2) = y)`. -/
def fisherInt1 (y : ℝ) (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![y ^ 2 / θ.2.1, 1 / (2 * θ.2.1 ^ 2), 0]

/-- Interventional Fisher information matrix under `S2` for `do(Y(2) = y)`. -/
def fisherInt2 (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 1 / (2 * θ.2.1 ^ 2), 0]

/-- Interventional Fisher information matrix under `S3` for `do(Y(2) = y)`. -/
def fisherInt3 (θ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / (2 * θ.1 ^ 2), 0]

/-- Mixed Fisher information matrix `η I₁^X + (1 - η) I₁^Y` under `S1`. -/
def fisherMix1 (η y : ℝ) (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  η • fisherObs1 θ + (1 - η) • fisherInt1 y θ

/-- Mixed Fisher information matrix `η I₂^X + (1 - η) I₂^Y` under `S2`. -/
def fisherMix2 (η : ℝ) (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  η • fisherObs2 θ + (1 - η) • fisherInt2 θ

/-- Limiting scaled negative Hessian under `S2` with observational-variance numerator `α`. -/
def hessianMix2Lim (α η : ℝ) (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![α / θ.2.2, 1 / (2 * θ.2.1 ^ 2), η / (2 * θ.2.2 ^ 2)]

/-- Mixed Fisher information matrix `η I₃^X + (1 - η) I₃^Y` under `S3`. -/
def fisherMix3 (η : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  η • fisherObs3 θ + (1 - η) • fisherInt3 θ

theorem fisherObs1_def (θ : ℝ × ℝ × ℝ) :
    fisherObs1 θ = Matrix.diagonal ![θ.2.2 / θ.2.1, 1 / (2 * θ.2.1 ^ 2), 1 / (2 * θ.2.2 ^ 2)] := by
  rfl

theorem fisherObs2_def (θ : ℝ × ℝ × ℝ) :
    fisherObs2 θ = Matrix.diagonal ![θ.2.1 / θ.2.2, 1 / (2 * θ.2.1 ^ 2), 1 / (2 * θ.2.2 ^ 2)] := by
  rfl

theorem fisherObs3_def (θ : ℝ × ℝ) :
    fisherObs3 θ = Matrix.diagonal ![1 / (2 * θ.1 ^ 2), 1 / (2 * θ.2 ^ 2)] := by rfl

theorem fisherInt1_def (y : ℝ) (θ : ℝ × ℝ × ℝ) :
    fisherInt1 y θ = Matrix.diagonal ![y ^ 2 / θ.2.1, 1 / (2 * θ.2.1 ^ 2), 0] := by rfl

theorem fisherInt2_def (θ : ℝ × ℝ × ℝ) :
    fisherInt2 θ = Matrix.diagonal ![0, 1 / (2 * θ.2.1 ^ 2), 0] := by rfl

theorem fisherInt3_def (θ : ℝ × ℝ) :
    fisherInt3 θ = Matrix.diagonal ![1 / (2 * θ.1 ^ 2), 0] := by rfl

theorem fisherMix1_def (η y : ℝ) (θ : ℝ × ℝ × ℝ) :
    fisherMix1 η y θ = η • fisherObs1 θ + (1 - η) • fisherInt1 y θ := by rfl

theorem fisherMix2_def (η : ℝ) (θ : ℝ × ℝ × ℝ) :
    fisherMix2 η θ = η • fisherObs2 θ + (1 - η) • fisherInt2 θ := by rfl

theorem hessianMix2Lim_def (α η : ℝ) (θ : ℝ × ℝ × ℝ) :
    hessianMix2Lim α η θ =
      Matrix.diagonal ![α / θ.2.2, 1 / (2 * θ.2.1 ^ 2), η / (2 * θ.2.2 ^ 2)] := by rfl

theorem fisherMix3_def (η : ℝ) (θ : ℝ × ℝ) :
    fisherMix3 η θ = η • fisherObs3 θ + (1 - η) • fisherInt3 θ := by rfl

/-- Diagonal form of the mixed Fisher information matrix `fisherMix1`. -/
theorem fisherMix1_eq_diagonal (η y : ℝ) (θ : ℝ × ℝ × ℝ) :
    fisherMix1 η y θ = Matrix.diagonal ![(η * θ.2.2 + (1 - η) * y ^ 2) / θ.2.1,
      1 / (2 * θ.2.1 ^ 2), η / (2 * θ.2.2 ^ 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fisherMix1_def, fisherObs1_def, fisherInt1_def] <;> ring

/-- `fisherMix2` agrees with `hessianMix2Lim` at `α = η * θ.2.1`. -/
theorem fisherMix2_eq_hessianMix2Lim (η : ℝ) (θ : ℝ × ℝ × ℝ) :
    fisherMix2 η θ = hessianMix2Lim (η * θ.2.1) η θ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fisherMix2_def, fisherObs2_def, fisherInt2_def, hessianMix2Lim_def] <;> ring

/-- Diagonal form of the mixed Fisher information matrix `fisherMix3`. -/
theorem fisherMix3_eq_diagonal (η : ℝ) (θ : ℝ × ℝ) :
    fisherMix3 η θ = Matrix.diagonal ![1 / (2 * θ.1 ^ 2), η / (2 * θ.2 ^ 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fisherMix3_def, fisherObs3_def, fisherInt3_def] <;> ring

/-- `fisherObs1 θ` is positive definite whenever both noise variances are positive. -/
theorem fisherObs1_posDef {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherObs1 θ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity

/-- `fisherObs2 θ` is positive definite whenever both noise variances are positive. -/
theorem fisherObs2_posDef {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherObs2 θ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity

/-- `fisherObs3 θ` is positive definite whenever both noise variances are positive. -/
theorem fisherObs3_posDef {θ : ℝ × ℝ} (h₁ : 0 < θ.1) (h₂ : 0 < θ.2) :
    (fisherObs3 θ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity

/-- `fisherMix1 η y θ` is positive definite for `0 < η ≤ 1` and positive noise variances. -/
theorem fisherMix1_posDef {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (y : ℝ) {θ : ℝ × ℝ × ℝ}
    (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) : (fisherMix1 η y θ).PosDef := by
  rw [fisherMix1_eq_diagonal]; have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity

/-- `hessianMix2Lim α η θ` is positive definite for `α > 0`, `η > 0`, and positive variances. -/
theorem hessianMix2Lim_posDef {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {θ : ℝ × ℝ × ℝ}
    (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) : (hessianMix2Lim α η θ).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity

/-- `fisherMix2 η θ` is positive definite for `η > 0` and positive noise variances. -/
theorem fisherMix2_posDef {η : ℝ} (hη : 0 < η) {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherMix2 η θ).PosDef :=
  fisherMix2_eq_hessianMix2Lim η θ ▸ hessianMix2Lim_posDef (mul_pos hη h₁) hη h₁ h₂

/-- `fisherMix3 η θ` is positive definite for `η > 0` and positive noise variances. -/
theorem fisherMix3_posDef {η : ℝ} (hη : 0 < η) {θ : ℝ × ℝ} (h₁ : 0 < θ.1) (h₂ : 0 < θ.2) :
    (fisherMix3 η θ).PosDef := by
  rw [fisherMix3_eq_diagonal]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity

/-- Exact determinant of `fisherObs1 θ`. -/
theorem det_fisherObs1 {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherObs1 θ).det = 1 / (4 * θ.2.1 ^ 3 * θ.2.2) := by
  rw [fisherObs1_def, Matrix.det_diagonal, Fin.prod_univ_three]; dsimp
  field_simp [h₁.ne', h₂.ne']; ring

/-- Exact determinant of `fisherObs2 θ`. -/
theorem det_fisherObs2 {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherObs2 θ).det = 1 / (4 * θ.2.1 * θ.2.2 ^ 3) := by
  rw [fisherObs2_def, Matrix.det_diagonal, Fin.prod_univ_three]; dsimp
  field_simp [h₁.ne', h₂.ne']; ring

/-- Exact determinant of `fisherObs3 θ`. -/
theorem det_fisherObs3 (θ : ℝ × ℝ) : (fisherObs3 θ).det = 1 / (4 * θ.1 ^ 2 * θ.2 ^ 2) := by
  rw [fisherObs3_def, Matrix.det_diagonal, Fin.prod_univ_two]; dsimp; ring

/-- Exact determinant of `fisherMix1 η y θ` (Appendix F, Eq. (55), `uai2026-template.tex:1076`). -/
theorem det_fisherMix1 (η y : ℝ) (θ : ℝ × ℝ × ℝ) :
    (fisherMix1 η y θ).det = η * (η * θ.2.2 + (1 - η) * y ^ 2) / (4 * θ.2.1 ^ 3 * θ.2.2 ^ 2) := by
  rw [fisherMix1_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_three]; dsimp; ring

/-- Exact determinant of `hessianMix2Lim α η θ`. -/
theorem det_hessianMix2Lim (α η : ℝ) (θ : ℝ × ℝ × ℝ) :
    (hessianMix2Lim α η θ).det = α * η / (4 * θ.2.1 ^ 2 * θ.2.2 ^ 3) := by
  rw [hessianMix2Lim_def, Matrix.det_diagonal, Fin.prod_univ_three]; dsimp; ring

/-- Exact determinant of `fisherMix2 η θ` (Appendix F, Eq. (56), `uai2026-template.tex:1082`). -/
theorem det_fisherMix2 (η : ℝ) (θ : ℝ × ℝ × ℝ) :
    (fisherMix2 η θ).det = η ^ 2 / (4 * θ.2.1 * θ.2.2 ^ 3) := by
  rw [fisherMix2_eq_hessianMix2Lim, det_hessianMix2Lim]
  by_cases h : θ.2.1 = 0
  · simp [h]
  · field_simp [h]

/-- Exact determinant of `fisherMix3 η θ` (repaired Appendix F Eq. (57), with numerator `η`). -/
theorem det_fisherMix3 (η : ℝ) (θ : ℝ × ℝ) :
    (fisherMix3 η θ).det = η / (4 * θ.1 ^ 2 * θ.2 ^ 2) := by
  rw [fisherMix3_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]; dsimp; ring

/-- **Formalization-note counterexample** for Eq. (57) (`uai2026-template.tex:1088`): whenever
$\eta \neq 1/2$ and $\tau_1^2, \tau_2^2 > 0$, $\det(\eta I_3^X(\theta) + (1 - \eta) I_3^Y(\theta))$
differs strictly from $(1 - \eta) / (4 \tau_2^4 \tau_1^4)$. -/
theorem det_fisherMix3_ne_one_sub_eta_formula {η : ℝ} (hη : η ≠ 1 / 2) {θ : ℝ × ℝ}
    (h₁ : 0 < θ.1) (h₂ : 0 < θ.2) :
    (fisherMix3 η θ).det ≠ (1 - η) / (4 * θ.2 ^ 2 * θ.1 ^ 2) := by
  rw [det_fisherMix3, show 4 * θ.2 ^ 2 * θ.1 ^ 2 = 4 * θ.1 ^ 2 * θ.2 ^ 2 by ring]
  intro h
  have hden : 4 * θ.1 ^ 2 * θ.2 ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden] at h
  have hnum := mul_right_cancel₀ hden h
  exact hη (by linarith)

/-- Jacobian matrix $J_\gamma(\theta)$ of `gamma` in coordinates `(w, τ₁Sq, τ₂Sq)`. -/
def gammaJac (θ : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := θ.1 ^ 2 * θ.2.2 + θ.2.1
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => θ.2.2 * (θ.2.1 - θ.1 ^ 2 * θ.2.2) / v ^ 2
    | 0, 1 => -θ.1 * θ.2.2 / v ^ 2
    | 0, 2 => θ.1 * θ.2.1 / v ^ 2
    | 1, 0 => 2 * θ.1 * θ.2.2
    | 1, 1 => 1
    | 1, 2 => θ.1 ^ 2
    | 2, 0 => -2 * θ.1 * θ.2.1 * θ.2.2 ^ 2 / v ^ 2
    | 2, 1 => θ.1 ^ 2 * θ.2.2 ^ 2 / v ^ 2
    | 2, 2 => θ.2.1 ^ 2 / v ^ 2

theorem gammaJac_def (θ : ℝ × ℝ × ℝ) :
    gammaJac θ =
      (let v := θ.1 ^ 2 * θ.2.2 + θ.2.1
       Matrix.of fun i j ↦ match i, j with
         | 0, 0 => θ.2.2 * (θ.2.1 - θ.1 ^ 2 * θ.2.2) / v ^ 2
         | 0, 1 => -θ.1 * θ.2.2 / v ^ 2
         | 0, 2 => θ.1 * θ.2.1 / v ^ 2
         | 1, 0 => 2 * θ.1 * θ.2.2
         | 1, 1 => 1
         | 1, 2 => θ.1 ^ 2
         | 2, 0 => -2 * θ.1 * θ.2.1 * θ.2.2 ^ 2 / v ^ 2
         | 2, 1 => θ.1 ^ 2 * θ.2.2 ^ 2 / v ^ 2
         | 2, 2 => θ.2.1 ^ 2 / v ^ 2) := by rfl

/-- Exact determinant of the Jacobian matrix `gammaJac θ` equals `gammaJacDet θ`. -/
theorem det_gammaJac {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (gammaJac θ).det = gammaJacDet θ := by
  have hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0 := by positivity
  simp only [gammaJac_def, gammaJacDet_def, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue]
  generalize hv_eq : θ.1 ^ 2 * θ.2.2 + θ.2.1 = v at hv ⊢
  field_simp [hv]; rw [← hv_eq]; ring

/-- Fisher information pullback identity along `gamma`:
$J_\gamma(\theta)^\top I_2(\gamma(\theta)) J_\gamma(\theta) = I_1(\theta)$. -/
theorem fisherObs1_eq_pullback_fisherObs2 {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (gammaJac θ)ᵀ * fisherObs2 (gamma θ) * gammaJac θ = fisherObs1 θ := by
  have hv : θ.1 ^ 2 * θ.2.2 + θ.2.1 ≠ 0 := by positivity
  have h1' : θ.2.1 ≠ 0 := h₁.ne'
  have h2' : θ.2.2 ≠ 0 := h₂.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, gammaJac_def, fisherObs2_def, fisherObs1_def,
      gamma_def] <;>
    · field_simp [hv, h1', h2']; ring

/-- Determinant pullback relation $\det I_1(\theta) = \det I_2(\gamma(\theta)) \cdot
(\det J_\gamma(\theta))^2$. -/
theorem det_fisherObs1_eq_det_fisherObs2_gamma {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherObs1 θ).det = (fisherObs2 (gamma θ)).det * (gammaJacDet θ) ^ 2 := by
  have h := congrArg Matrix.det (fisherObs1_eq_pullback_fisherObs2 h₁ h₂)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_gammaJac h₁ h₂] at h
  linarith [show gammaJacDet θ * (fisherObs2 (gamma θ)).det * gammaJacDet θ =
    (fisherObs2 (gamma θ)).det * (gammaJacDet θ) ^ 2 by ring]

/-- Square-root determinant ratio $(\det I_2(\gamma(\theta)))^{-1/2} / (\det I_1(\theta))^{-1/2} =
\det J_\gamma(\theta)$ governing the Laplace ratio between `S2` and `S1`. -/
theorem det_fisherObs2_gamma_rpow_div {θ : ℝ × ℝ × ℝ} (h₁ : 0 < θ.2.1) (h₂ : 0 < θ.2.2) :
    (fisherObs2 (gamma θ)).det ^ (-(1 : ℝ) / 2) / (fisherObs1 θ).det ^ (-(1 : ℝ) / 2) =
      gammaJacDet θ := by
  obtain ⟨hg₁, hg₂⟩ := gamma_pos h₁ h₂
  have hd1 : 0 < (fisherObs1 θ).det := (fisherObs1_posDef h₁ h₂).det_pos
  have hd2 : 0 < (fisherObs2 (gamma θ)).det := (fisherObs2_posDef hg₁ hg₂).det_pos
  have hj : 0 < gammaJacDet θ := gammaJacDet_pos h₁ h₂
  rw [det_fisherObs1_eq_det_fisherObs2_gamma h₁ h₂, Real.mul_rpow hd2.le (sq_nonneg _),
    ← Real.rpow_natCast (gammaJacDet θ) 2, ← Real.rpow_mul hj.le,
    show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  field_simp [(Real.rpow_pos_of_pos hd2 _).ne', hj.ne']

end Papers.arxiv_2603_26460

end
