module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Malinzi, Amina Eladdadi, Rachid
   Ouifki, Raluca Eftimie, Anotida Madzvamuse, Helen M. Byrne, "A Predictive Model for
   Synergistic Oncolytic Virotherapy: Unveiling the Ping-Pong Mechanism and Optimal Timing of
   Combined Vesicular Stomatitis and Vaccinia Viruses", arXiv:2601.10405 (v1),
   https://arxiv.org/abs/2601.10405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2601_10405.Defs
public import Papers.arxiv_2601_10405.WellPosedness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Exact 5D Jacobian Matrix and Fréchet Differentiability of the Combined QSSA Model

This module defines the explicit $5 \times 5$ Jacobian matrix `qssaJacobianAt` of the
5-dimensional dimensionless quasi-steady-state approximation (QSSA) vector field `qssaVectorField`
for combined Vaccinia Virus (VV) and Vesicular Stomatitis Virus (VSV) oncolytic virotherapy, and
proves that `qssaVectorField` has Fréchet derivative given by `qssaJacobianAt` at every regular
state under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.qssaJacobianAt`: The explicit $5 \times 5$ Jacobian matrix of
  `qssaVectorField p` at an arbitrary state $Y = (y_u, y_1, y_2, x_1, x_2) \in \mathbb{R}^5$,
  incorporating logistic competition, Michaelis–Menten viral saturation, and
  B18R/$\mathrm{IFN}$-$\alpha$ ping-pong synergy derivatives.
* `Papers.arxiv_2601_10405.hasFDerivAt_qssaVectorField_at`: Exact Fréchet derivative of
  `qssaVectorField p` at any state $Y \in \mathbb{R}^5$ with non-zero Michaelis–Menten and
  molecular synergy denominators.
* `Papers.arxiv_2601_10405.hasFDerivAt_qssaVectorField_of_mem_regularDomain`: Specialization of
  `hasFDerivAt_qssaVectorField_at` to any state $Y \in \mathrm{regularDomain}\;p$ (and in
  particular every state in $\mathbb{R}^5_+$ when `p.IsPositive`).

## Source correspondence

* Section 4.2.3, Theorem 4, and Appendix D.4 of `arXiv:2601.10405v1`:
  5-dimensional linearization infrastructure for `qssaVectorField` underlying the combined
  equilibrium stability analysis.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_10405

private abbrev proj5_0 : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)
private abbrev proj5_1 : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)
private abbrev proj5_2 : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5)
private abbrev proj5_3 : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)
private abbrev proj5_4 : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5)

private def rowCLM5 (a₀ a₁ a₂ a₃ a₄ : ℝ) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  a₀ • proj5_0 + a₁ • proj5_1 + a₂ • proj5_2 + a₃ • proj5_3 + a₄ • proj5_4

@[simp]
private lemma rowCLM5_apply (a₀ a₁ a₂ a₃ a₄ : ℝ) (v : Fin 5 → ℝ) :
    rowCLM5 a₀ a₁ a₂ a₃ a₄ v =
      a₀ * v 0 + a₁ * v 1 + a₂ * v 2 + a₃ * v 3 + a₄ * v 4 := by
  simp [rowCLM5, add_assoc]

private lemma pi_rowCLM5_eq_toContinuousLinearMap_mulVecLin (J : Matrix (Fin 5) (Fin 5) ℝ) :
    ContinuousLinearMap.pi (fun i ↦ rowCLM5 (J i 0) (J i 1) (J i 2) (J i 3) (J i 4)) =
      LinearMap.toContinuousLinearMap J.mulVecLin := by
  ext v i
  simp [rowCLM5, Matrix.mulVec, dotProduct, Fin.sum_univ_five, add_assoc]

/-- The $5 \times 5$ Jacobian matrix of `qssaVectorField p` at an arbitrary state
$Y = (y_u, y_1, y_2, x_1, x_2) \in \mathbb{R}^5$. -/
@[expose]
noncomputable def qssaJacobianAt (p : NondimParams) (Y : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let D₁ := p.κ₁ + Y 0 + Y 1 + Y 2
  let D₂ := p.κ₂ + Y 0 + Y 1 + Y 2
  let T := p.θ₂ + Y 1
  let S := 1 + (p.θ₁ / T) * Y 2
  let β₂eff := p.β₂ / S
  let d₁₀ := p.β₁ * Y 3 * (p.κ₁ + Y 1 + Y 2) / D₁ ^ 2
  let d₁₁ := -p.β₁ * (Y 0 * Y 3) / D₁ ^ 2
  let d₁₂ := -p.β₁ * (Y 0 * Y 3) / D₁ ^ 2
  let d₁₃ := p.β₁ * Y 0 / D₁
  let d₂₀ := β₂eff * Y 4 * (p.κ₂ + Y 1 + Y 2) / D₂ ^ 2
  let d₂₁ := (p.β₂ * p.θ₁ * Y 2 / (S ^ 2 * T ^ 2)) * (Y 0 * Y 4) / D₂ -
    β₂eff * (Y 0 * Y 4) / D₂ ^ 2
  let d₂₂ := -(p.β₂ * p.θ₁ / (S ^ 2 * T)) * (Y 0 * Y 4) / D₂ -
    β₂eff * (Y 0 * Y 4) / D₂ ^ 2
  let d₂₄ := β₂eff * Y 0 / D₂
  Matrix.of
    ![![1 - 2 * Y 0 - Y 1 - Y 2 - d₁₀ - d₂₀, -Y 0 - d₁₁ - d₂₁, -Y 0 - d₁₂ - d₂₂, -d₁₃, -d₂₄],
      ![d₁₀, d₁₁ - p.a₁, d₁₂, d₁₃, 0],
      ![d₂₀, d₂₁, d₂₂ - p.a₂, 0, d₂₄],
      ![-d₁₀, p.b₁ - d₁₁, -d₁₂, -d₁₃ - p.δ₁, 0],
      ![-d₂₀, -d₂₁, p.b₂ - d₂₂, 0, -d₂₄ - p.δ₂]]

private noncomputable def vvInf5Aux (p : NondimParams) (Y : Fin 5 → ℝ) : ℝ :=
  p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2)

private lemma hasFDerivAt_vvInf5Aux (p : NondimParams) (Y : Fin 5 → ℝ)
    (hD₁ : p.κ₁ + Y 0 + Y 1 + Y 2 ≠ 0) :
    HasFDerivAt (vvInf5Aux p)
      (rowCLM5
        (p.β₁ * Y 3 * (p.κ₁ + Y 1 + Y 2) / (p.κ₁ + Y 0 + Y 1 + Y 2) ^ 2)
        (-p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) ^ 2)
        (-p.β₁ * (Y 0 * Y 3) / (p.κ₁ + Y 0 + Y 1 + Y 2) ^ 2)
        (p.β₁ * Y 0 / (p.κ₁ + Y 0 + Y 1 + Y 2))
        0) Y := by
  have h0 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 0) proj5_0 Y := proj5_0.hasFDerivAt
  have h1 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 1) proj5_1 Y := proj5_1.hasFDerivAt
  have h2 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 2) proj5_2 Y := proj5_2.hasFDerivAt
  have h3 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 3) proj5_3 Y := proj5_3.hasFDerivAt
  have hnum := (h0.mul h3).const_mul p.β₁
  have hD_d :
      HasFDerivAt (fun Z : Fin 5 → ℝ ↦ p.κ₁ + Z 0 + Z 1 + Z 2)
        (((0 + proj5_0) + proj5_1) + proj5_2) Y :=
    (((hasFDerivAt_const p.κ₁ Y).add h0).add h1).add h2
  have hD_inv := (hasDerivAt_inv hD₁).comp_hasFDerivAt Y hD_d
  have hprod := hnum.mul hD_inv
  change HasFDerivAt
    (fun Z : Fin 5 → ℝ ↦ (p.β₁ * (Z 0 * Z 3)) * (p.κ₁ + Z 0 + Z 1 + Z 2)⁻¹) _ Y at hprod
  have hfun :
      (fun Z : Fin 5 → ℝ ↦ (p.β₁ * (Z 0 * Z 3)) * (p.κ₁ + Z 0 + Z 1 + Z 2)⁻¹) = vvInf5Aux p := by
    ext Z; simp [vvInf5Aux, div_eq_mul_inv]
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_
  ext v
  simp only [rowCLM5_apply, add_apply, smul_apply, zero_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hD₁]; ring

private noncomputable def vsvInf5Aux (p : NondimParams) (Y : Fin 5 → ℝ) : ℝ :=
  (p.β₂ / (1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2)) * (Y 0 * Y 4) / (p.κ₂ + Y 0 + Y 1 + Y 2)

private lemma hasFDerivAt_vsvInf5Aux (p : NondimParams) (Y : Fin 5 → ℝ)
    (hT : p.θ₂ + Y 1 ≠ 0)
    (hS : 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 ≠ 0)
    (hD₂ : p.κ₂ + Y 0 + Y 1 + Y 2 ≠ 0) :
    let T := p.θ₂ + Y 1
    let S := 1 + (p.θ₁ / T) * Y 2
    let β₂eff := p.β₂ / S
    let D₂ := p.κ₂ + Y 0 + Y 1 + Y 2
    HasFDerivAt (vsvInf5Aux p)
      (rowCLM5
        (β₂eff * Y 4 * (p.κ₂ + Y 1 + Y 2) / D₂ ^ 2)
        ((p.β₂ * p.θ₁ * Y 2 / (S ^ 2 * T ^ 2)) * (Y 0 * Y 4) / D₂ -
          β₂eff * (Y 0 * Y 4) / D₂ ^ 2)
        (-(p.β₂ * p.θ₁ / (S ^ 2 * T)) * (Y 0 * Y 4) / D₂ -
          β₂eff * (Y 0 * Y 4) / D₂ ^ 2)
        0
        (β₂eff * Y 0 / D₂)) Y := by
  intro T S β₂eff D₂
  have hTS : p.θ₂ + Y 1 + p.θ₁ * Y 2 ≠ 0 := by
    intro h0; apply hS; field_simp [hT]; linarith
  have hTS2 : p.θ₂ * Y 1 * 2 + p.θ₂ * p.θ₁ * Y 2 * 2 + p.θ₂ ^ 2 + Y 1 * p.θ₁ * Y 2 * 2 +
      Y 1 ^ 2 + p.θ₁ ^ 2 * Y 2 ^ 2 ≠ 0 := by
    have hsq : p.θ₂ * Y 1 * 2 + p.θ₂ * p.θ₁ * Y 2 * 2 + p.θ₂ ^ 2 + Y 1 * p.θ₁ * Y 2 * 2 +
        Y 1 ^ 2 + p.θ₁ ^ 2 * Y 2 ^ 2 = (p.θ₂ + Y 1 + p.θ₁ * Y 2) ^ 2 := by ring
    rw [hsq]; exact pow_ne_zero 2 hTS
  have h0 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 0) proj5_0 Y := proj5_0.hasFDerivAt
  have h1 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 1) proj5_1 Y := proj5_1.hasFDerivAt
  have h2 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 2) proj5_2 Y := proj5_2.hasFDerivAt
  have h4 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 4) proj5_4 Y := proj5_4.hasFDerivAt
  have hT_d : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ p.θ₂ + Z 1) (0 + proj5_1) Y :=
    (hasFDerivAt_const p.θ₂ Y).add h1
  have hT_inv := (hasDerivAt_inv hT).comp_hasFDerivAt Y hT_d
  have hS_d := (hasFDerivAt_const (1 : ℝ) Y).add ((hT_inv.const_mul p.θ₁).mul h2)
  change HasFDerivAt
    (fun Z : Fin 5 → ℝ ↦ 1 + (p.θ₁ * (p.θ₂ + Z 1)⁻¹) * Z 2) _ Y at hS_d
  have hS_eq : 1 + (p.θ₁ * (p.θ₂ + Y 1)⁻¹) * Y 2 ≠ 0 := by
    simpa [div_eq_mul_inv] using hS
  have hS_inv := (hasDerivAt_inv hS_eq).comp_hasFDerivAt Y hS_d
  have hnum := (hS_inv.const_mul p.β₂).mul (h0.mul h4)
  have hD_d :
      HasFDerivAt (fun Z : Fin 5 → ℝ ↦ p.κ₂ + Z 0 + Z 1 + Z 2)
        (((0 + proj5_0) + proj5_1) + proj5_2) Y :=
    (((hasFDerivAt_const p.κ₂ Y).add h0).add h1).add h2
  have hD_inv := (hasDerivAt_inv hD₂).comp_hasFDerivAt Y hD_d
  have hprod := hnum.mul hD_inv
  change HasFDerivAt
    (fun Z : Fin 5 → ℝ ↦
      (p.β₂ * (1 + (p.θ₁ * (p.θ₂ + Z 1)⁻¹) * Z 2)⁻¹ * (Z 0 * Z 4)) *
        (p.κ₂ + Z 0 + Z 1 + Z 2)⁻¹) _ Y at hprod
  have hfun :
      (fun Z : Fin 5 → ℝ ↦
        (p.β₂ * (1 + (p.θ₁ * (p.θ₂ + Z 1)⁻¹) * Z 2)⁻¹ * (Z 0 * Z 4)) *
          (p.κ₂ + Z 0 + Z 1 + Z 2)⁻¹) = vsvInf5Aux p := by
    ext Z; simp [vsvInf5Aux, div_eq_mul_inv]
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_
  ext v
  simp only [T, S, β₂eff, D₂, rowCLM5_apply, add_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hT, hS, hS_eq, hD₂, hTS, hTS2]; ring

private lemma hasFDerivAt_logistic5Aux (Y : Fin 5 → ℝ) :
    HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 0 * (1 - Z 0 - Z 1 - Z 2))
      (rowCLM5 (1 - 2 * Y 0 - Y 1 - Y 2) (-Y 0) (-Y 0) 0 0) Y := by
  have h0 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 0) proj5_0 Y := proj5_0.hasFDerivAt
  have h1 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 1) proj5_1 Y := proj5_1.hasFDerivAt
  have h2 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 2) proj5_2 Y := proj5_2.hasFDerivAt
  have hsub :
      HasFDerivAt (fun Z : Fin 5 → ℝ ↦ 1 - Z 0 - Z 1 - Z 2)
        (((0 - proj5_0) - proj5_1) - proj5_2) Y :=
    (((hasFDerivAt_const (1 : ℝ) Y).sub h0).sub h1).sub h2
  refine (h0.mul hsub).congr_fderiv ?_
  ext v
  simp [rowCLM5_apply]; ring

/-- Exact Fréchet derivative of `qssaVectorField p` at any state $Y \in \mathbb{R}^5$ with non-zero
Michaelis–Menten and molecular synergy denominators. -/
theorem hasFDerivAt_qssaVectorField_at (p : NondimParams) (Y : Fin 5 → ℝ)
    (hD₁ : p.κ₁ + Y 0 + Y 1 + Y 2 ≠ 0)
    (hD₂ : p.κ₂ + Y 0 + Y 1 + Y 2 ≠ 0)
    (hT : p.θ₂ + Y 1 ≠ 0)
    (hS : 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 ≠ 0) :
    HasFDerivAt (qssaVectorField p)
      (LinearMap.toContinuousLinearMap (qssaJacobianAt p Y).mulVecLin) Y := by
  rw [← pi_rowCLM5_eq_toContinuousLinearMap_mulVecLin, hasFDerivAt_pi]
  have hI₁ := hasFDerivAt_vvInf5Aux p Y hD₁
  have hI₂ := hasFDerivAt_vsvInf5Aux p Y hT hS hD₂
  have hlog := hasFDerivAt_logistic5Aux Y
  have h1 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 1) proj5_1 Y := proj5_1.hasFDerivAt
  have h2 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 2) proj5_2 Y := proj5_2.hasFDerivAt
  have h3 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 3) proj5_3 Y := proj5_3.hasFDerivAt
  have h4 : HasFDerivAt (fun Z : Fin 5 → ℝ ↦ Z 4) proj5_4 Y := proj5_4.hasFDerivAt
  intro i; fin_cases i
  · refine ((hlog.sub hI₁).sub hI₂).congr_fderiv ?_
    ext v; simp [qssaJacobianAt, rowCLM5_apply]; ring
  · refine (hI₁.sub (h1.const_mul p.a₁)).congr_fderiv ?_
    ext v; simp [qssaJacobianAt, rowCLM5_apply]; ring
  · refine (hI₂.sub (h2.const_mul p.a₂)).congr_fderiv ?_
    ext v; simp [qssaJacobianAt, rowCLM5_apply]; ring
  · refine (((h1.const_mul p.b₁).sub hI₁).sub (h3.const_mul p.δ₁)).congr_fderiv ?_
    ext v; simp [qssaJacobianAt, rowCLM5_apply]; ring
  · refine (((h2.const_mul p.b₂).sub hI₂).sub (h4.const_mul p.δ₂)).congr_fderiv ?_
    ext v; simp [qssaJacobianAt, rowCLM5_apply]; ring

/-- At any state $Y \in \mathrm{regularDomain}\;p$, `qssaVectorField p` has Fréchet derivative
given by `qssaJacobianAt p Y`. -/
theorem hasFDerivAt_qssaVectorField_of_mem_regularDomain {p : NondimParams} {Y : Fin 5 → ℝ}
    (hY : Y ∈ regularDomain p) :
    HasFDerivAt (qssaVectorField p)
      (LinearMap.toContinuousLinearMap (qssaJacobianAt p Y).mulVecLin) Y := by
  rcases hY with ⟨hD₁, hD₂, hT, hTS⟩
  have hS : 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 ≠ 0 := by
    have hpos : 0 < 1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 := by
      have heq :
          1 + (p.θ₁ / (p.θ₂ + Y 1)) * Y 2 = (p.θ₂ + Y 1 + p.θ₁ * Y 2) / (p.θ₂ + Y 1) := by
        field_simp [hT.ne']
      rw [heq]; exact div_pos hTS hT
    exact hpos.ne'
  exact hasFDerivAt_qssaVectorField_at p Y hD₁.ne' hD₂.ne' hT.ne' hS

end Papers.arxiv_2601_10405

end
