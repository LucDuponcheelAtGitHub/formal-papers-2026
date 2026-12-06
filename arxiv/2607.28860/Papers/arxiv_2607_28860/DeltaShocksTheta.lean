module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2607_28860.LinearHyperbolic
public import Papers.arxiv_2607_28860.PolarDecomposition

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delta Shocks for Purely Angular Keyfitz–Kranzer Systems

Formalization of Section 5.2 (The Case $\phi = \phi(\Theta)$) of Ralph Saxton and Katarzyna
Saxton, *Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, lines 1414–1585).

## Main declarations

- **Fixed-point operator (`\re{ful}`, `\re{ent}`, `\re{fix}`)**: `alphaMinus`, `alphaPlus`,
  `rhoAmp`, `kkFixedPointMap`, `kkFixedPointMap_mem_sphere`, `kkFixedPointMap_eq_left`,
  `kkFixedPointMap_eq_right`, `kkFixedPointMap_eq_iff_deltaRH`, `deltaRH_rhs_eq_kkFlux_deficit`,
  `deltaRH_rhs_unitTheta_eq_kkFlux_deficit`.
- **Existence and uniqueness (`\re{fixl}`, `\re{fixr}`)**: `paramNorm`, `paramTheta`,
  `fixedPointGap`, `exists_fixedPoint_paramTheta`, `deriv_paramTheta_ne_zero`,
  `existsUnique_fixedPointGap_eq_zero`, `canonWeightMinus`, `canonWeightPlus`,
  `existsUnique_fixedPointGap_canonWeights`.
- **Orthogonal projections (`\re{fin}`–`\re{fin3b}`)**: `deltaRH_orth_eq`,
  `deltaRH_speed_of_orth`, `deltaRH_vec_of_orth`, `rho_eq_of_orth`,
  `norm_sq_orth_wedge_eq_sin_sq`, `rho_eq_sin_of_orth`.
- **Orthonormal basis & projective tangent (`\re{fin3}`–`\re{taubit}`)**: `kkBasisE`, `kkBasisF`,
  `orthonormal_kkBasis`, `paramTheta_canonWeights_eq`, `cos_smul_add_sin_smul_eq_tan`,
  `deltaRH_speed_angle`, `deltaRH_speed_tan`, `projTan`, `eq_smul_projTan`,
  `deltaRH_projTan_eq`, `deltaRH_speed_projTan`.
- **Linear case (`\re{lin}`, `\re{quad2}`, `\re{lins}`, `\re{taulin}`, `\re{bitlin}`,
  `\re{wherelin}`)**: `linearSpeedRoot`, `linearWedgeCoord`, `linearSpeed_eq_iff_quad`,
  `linearSpeedRoot_admissible`, `linearSpeedRoot_satisfies_quad`,
  `existsUnique_linearSpeed_quad`, `deltaRH_linear_formulas`.
- **Concrete witness**: `witnessTwoLin_properties`.

## Source correspondence

- `Ohio-finref4.tex`, Section 5.2 (lines 1414–1585).

## Formalization Notes

- Footnote on line 1512 of `Ohio-finref4.tex`: the source prints
  $\mathbf{e} = (\sin\beta)^{-1}(\Theta_+ \sin\gamma_- - \Theta_- \sin\gamma_+)$, which has the
  opposite sign for $\mathbf{e}$ and fails $\cos\gamma_\pm \mathbf{e} + \sin\gamma_\pm \mathbf{f}
  = \Theta_\pm$. We formalize the sign-corrected formula
  $\mathbf{e} = (\sin\beta)^{-1}(\sin\gamma_+ \Theta_- - \sin\gamma_- \Theta_+)$ in `kkBasisE`
  and verify both reconstruction and the failure of the negated formula.
-/

@[expose] public section

noncomputable section

open Filter Metric Module Set Submodule
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28860

section WedgeGeometry

variable {n : ℕ}

private lemma norm_sq_add_smul {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = a ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring

private lemma norm_smul_eq_self {v : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hv : v ∈ sphere 0 1) (ha : 0 < a) : ‖a • v‖ = a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp hv, mul_one]

private lemma inner_basis_comb {e f : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • e + b₁ • f, a₂ • e + b₂ • f⟫ = a₁ * a₂ + b₁ * b₂ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, hf, hef]
  rw [real_inner_comm, hef]; ring

private lemma quad_pos_of_abs_lt_one {a b c : ℝ} (hc : |c| < 1) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 + 2 * a * b * c + b ^ 2 := by
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [abs_lt.mp hc]
  rcases hab with ha | hb
  · rw [show a ^ 2 + 2 * a * b * c + b ^ 2 = (b + a * c) ^ 2 + (1 - c ^ 2) * a ^ 2 by ring]
    positivity
  · rw [show a ^ 2 + 2 * a * b * c + b ^ 2 = (a + b * c) ^ 2 + (1 - c ^ 2) * b ^ 2 by ring]
    positivity

/-- On `Metric.sphere 0 1`, `|⟪ΘMinus, ΘPlus⟫| < 1` iff `ΘPlus ≠ ΘMinus ∧ ΘPlus ≠ -ΘMinus`. -/
theorem abs_inner_lt_one_iff_ne_and_ne_neg {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) :
    |⟪ΘMinus, ΘPlus⟫| < 1 ↔ ΘPlus ≠ ΘMinus ∧ ΘPlus ≠ -ΘMinus := by
  rw [mem_sphere_zero_iff_norm] at hMinus hPlus
  have hle : |⟪ΘMinus, ΘPlus⟫| ≤ 1 := by
    simpa [hMinus, hPlus] using abs_real_inner_le_norm ΘMinus ΘPlus
  refine ⟨fun hlt ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ⟨hne, hneg⟩ ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  · rw [h, real_inner_self_eq_norm_sq, hMinus] at hlt; norm_num at hlt
  · rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hMinus] at hlt; norm_num at hlt
  · rcases eq_or_eq_neg_of_abs_eq heq with h | h
    · have h0 : ‖ΘPlus - ΘMinus‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hPlus, hMinus, real_inner_comm, h]; norm_num
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
    · have h0 : ‖ΘPlus + ΘMinus‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hPlus, hMinus, real_inner_comm, h]; norm_num
      exact hneg (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))

/-- Linear combination uniqueness for two non-collinear unit vectors (`|⟪ΘMinus, ΘPlus⟫| < 1`). -/
theorem smul_add_smul_eq_zero_iff {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) {a b : ℝ} : a • ΘMinus + b • ΘPlus = 0 ↔ a = 0 ∧ b = 0 := by
  rw [mem_sphere_zero_iff_norm] at hMinus hPlus
  refine ⟨fun h0 ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hsq : a ^ 2 + 2 * a * b * ⟪ΘMinus, ΘPlus⟫ + b ^ 2 = 0 := by
    rw [← norm_sq_add_smul hMinus hPlus a b, h0, norm_zero, zero_pow two_ne_zero]
  by_contra hne; exact (quad_pos_of_abs_lt_one hnon (not_and_or.mp hne)).ne' hsq

theorem smul_add_smul_eq_iff {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) {a₁ b₁ a₂ b₂ : ℝ} :
    a₁ • ΘMinus + b₁ • ΘPlus = a₂ • ΘMinus + b₂ • ΘPlus ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [← sub_eq_zero, show (a₁ • ΘMinus + b₁ • ΘPlus) - (a₂ • ΘMinus + b₂ • ΘPlus) =
      (a₁ - a₂) • ΘMinus + (b₁ - b₂) • ΘPlus by module,
    smul_add_smul_eq_zero_iff hMinus hPlus hnon, sub_eq_zero, sub_eq_zero]

end WedgeGeometry

section FixedPointOperator

variable {n : ℕ}

/-- Left deficit coefficient `α₋(Θ) = (φ ΘMinus - φ Θ) * rMinus` (`\re{fixr}`). -/
def alphaMinus (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘMinus : EuclideanSpace ℝ (Fin n))
    (rMinus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) : ℝ := (φ ΘMinus - φ Θ) * rMinus
theorem alphaMinus_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘMinus : EuclideanSpace ℝ (Fin n))
    (rMinus : ℝ) : alphaMinus φ ΘMinus rMinus = fun Θ ↦ (φ ΘMinus - φ Θ) * rMinus := rfl
@[simp, grind =] theorem alphaMinus_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus : EuclideanSpace ℝ (Fin n)) (rMinus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) :
    alphaMinus φ ΘMinus rMinus Θ = (φ ΘMinus - φ Θ) * rMinus := rfl

/-- Right deficit coefficient `α₊(Θ) = (φ Θ - φ ΘPlus) * rPlus` (`\re{fixr}`). -/
def alphaPlus (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘPlus : EuclideanSpace ℝ (Fin n))
    (rPlus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) : ℝ := (φ Θ - φ ΘPlus) * rPlus
theorem alphaPlus_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘPlus : EuclideanSpace ℝ (Fin n))
    (rPlus : ℝ) : alphaPlus φ ΘPlus rPlus = fun Θ ↦ (φ Θ - φ ΘPlus) * rPlus := rfl
@[simp, grind =] theorem alphaPlus_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘPlus : EuclideanSpace ℝ (Fin n)) (rPlus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) :
    alphaPlus φ ΘPlus rPlus Θ = (φ Θ - φ ΘPlus) * rPlus := rfl

/-- Delta-shock mass amplitude `ρ(Θ) = ‖α₋(Θ) • ΘMinus + α₊(Θ) • ΘPlus‖` (`\re{fixr}`). -/
def rhoAmp (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (rMinus rPlus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus‖
theorem rhoAmp_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (rMinus rPlus : ℝ) : rhoAmp φ ΘMinus ΘPlus rMinus rPlus = fun Θ ↦
      ‖alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus‖ := rfl
@[simp, grind =] theorem rhoAmp_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (rMinus rPlus : ℝ)
    (Θ : EuclideanSpace ℝ (Fin n)) : rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ =
      ‖alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus‖ := rfl

/-- Fixed-point operator `F(Θ) = ρ(Θ)⁻¹ • (α₋(Θ) • ΘMinus + α₊(Θ) • ΘPlus)` (`\re{fix}`). -/
def kkFixedPointMap (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (rMinus rPlus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ)⁻¹ •
    (alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus)
theorem kkFixedPointMap_def (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (rMinus rPlus : ℝ) :
    kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus = fun Θ ↦
      (rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ)⁻¹ •
        (alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus) := rfl
@[simp, grind =] theorem kkFixedPointMap_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (rMinus rPlus : ℝ)
    (Θ : EuclideanSpace ℝ (Fin n)) : kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus Θ =
      (rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ)⁻¹ •
        (alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus) := rfl

theorem alphaMinus_pos {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ΘMinus Θ : EuclideanSpace ℝ (Fin n)}
    {rMinus : ℝ} (hr : 0 < rMinus) (hφ : φ Θ < φ ΘMinus) :
    0 < alphaMinus φ ΘMinus rMinus Θ := mul_pos (sub_pos.mpr hφ) hr

theorem alphaPlus_pos {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ΘPlus Θ : EuclideanSpace ℝ (Fin n)}
    {rPlus : ℝ} (hr : 0 < rPlus) (hφ : φ ΘPlus < φ Θ) :
    0 < alphaPlus φ ΘPlus rPlus Θ := mul_pos (sub_pos.mpr hφ) hr

theorem rhoAmp_sq (φ : EuclideanSpace ℝ (Fin n) → ℝ) {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (rMinus rPlus : ℝ) (Θ : EuclideanSpace ℝ (Fin n)) :
    rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ ^ 2 = alphaMinus φ ΘMinus rMinus Θ ^ 2 +
      2 * alphaMinus φ ΘMinus rMinus Θ * alphaPlus φ ΘPlus rPlus Θ * ⟪ΘMinus, ΘPlus⟫ +
      alphaPlus φ ΘPlus rPlus Θ ^ 2 :=
  norm_sq_add_smul (mem_sphere_zero_iff_norm.mp hMinus) (mem_sphere_zero_iff_norm.mp hPlus) _ _

theorem rhoAmp_pos {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus Θ : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) (hnon : |⟪ΘMinus, ΘPlus⟫| < 1)
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φ ΘPlus < φ ΘMinus) :
    0 < rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ := by
  rw [rhoAmp_apply, norm_pos_iff]; intro h0
  rw [smul_add_smul_eq_zero_iff hMinus hPlus hnon] at h0
  have := (mul_eq_zero.mp h0.1).resolve_right hrMinus.ne'
  have := (mul_eq_zero.mp h0.2).resolve_right hrPlus.ne'; linarith

/-- `kkFixedPointMap` maps into `Metric.sphere 0 1` whenever `φ ΘPlus < φ ΘMinus`. -/
theorem kkFixedPointMap_mem_sphere {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus Θ : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) (hnon : |⟪ΘMinus, ΘPlus⟫| < 1)
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φ ΘPlus < φ ΘMinus) :
    kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus Θ ∈ sphere 0 1 := by
  have hpos := rhoAmp_pos (Θ := Θ) hMinus hPlus hnon hrMinus hrPlus hφ
  rw [mem_sphere_zero_iff_norm, kkFixedPointMap_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), ← rhoAmp_apply, inv_mul_cancel₀ hpos.ne']

theorem kkFixedPointMap_mem_span (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus ΘPlus Θ : EuclideanSpace ℝ (Fin n)) (rMinus rPlus : ℝ) :
    kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus Θ ∈
      Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))) :=
  Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))

/-- At `ΘMinus`, `kkFixedPointMap` evaluates to `ΘPlus ≠ ΘMinus`. -/
theorem kkFixedPointMap_eq_left {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) (hnon : |⟪ΘMinus, ΘPlus⟫| < 1)
    (hrPlus : 0 < rPlus) (hφ : φ ΘPlus < φ ΘMinus) :
    kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus ΘMinus = ΘPlus ∧
      kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus ΘMinus ≠ ΘMinus := by
  have ha := alphaPlus_pos hrPlus hφ
  have hval : kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus ΘMinus = ΘPlus := by
    rw [kkFixedPointMap_apply, rhoAmp_apply, alphaMinus_apply, sub_self, zero_mul, zero_smul,
      zero_add, norm_smul_eq_self hPlus ha, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  exact ⟨hval, ne_of_eq_of_ne hval ((abs_inner_lt_one_iff_ne_and_ne_neg hMinus hPlus).mp hnon).1⟩

/-- At `ΘPlus`, `kkFixedPointMap` evaluates to `ΘMinus ≠ ΘPlus`. -/
theorem kkFixedPointMap_eq_right {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) (hnon : |⟪ΘMinus, ΘPlus⟫| < 1)
    (hrMinus : 0 < rMinus) (hφ : φ ΘPlus < φ ΘMinus) :
    kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus ΘPlus = ΘMinus ∧
      kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus ΘPlus ≠ ΘPlus := by
  have ha := alphaMinus_pos hrMinus hφ
  have hval : kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus ΘPlus = ΘMinus := by
    rw [kkFixedPointMap_apply, rhoAmp_apply, alphaPlus_apply, sub_self, zero_mul, zero_smul,
      add_zero, norm_smul_eq_self hMinus ha, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  exact ⟨hval,
    ne_of_eq_of_ne hval ((abs_inner_lt_one_iff_ne_and_ne_neg hMinus hPlus).mp hnon).1.symm⟩

/-- Fixed points of `kkFixedPointMap` correspond to `\re{ful}` (`s = φ Θσ`, `ρ > 0`). -/
theorem kkFixedPointMap_eq_iff_deltaRH {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) (hσ : Θσ ∈ sphere 0 1)
    (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hφ : φ ΘPlus < φ ΘMinus) :
    kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus Θσ = Θσ ↔ ∃ ρ : ℝ, 0 < ρ ∧ ρ • Θσ =
      ((φ Θσ - φ ΘPlus) * rPlus) • ΘPlus + ((φ ΘMinus - φ Θσ) * rMinus) • ΘMinus := by
  have hpos := rhoAmp_pos (Θ := Θσ) hMinus hPlus hnon hrMinus hrPlus hφ
  refine ⟨fun hfix ↦ ⟨rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θσ, hpos, ?_⟩, fun ⟨ρ, hρ, hful⟩ ↦ ?_⟩
  · have hm := congrArg (rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θσ • ·) hfix
    rw [kkFixedPointMap_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hm
    rw [← hm, add_comm]; rfl
  · have hρeq : ρ = rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θσ := by
      have hn := congrArg norm hful
      rw [norm_smul_eq_self hσ hρ] at hn; rw [hn, rhoAmp_apply, add_comm]; rfl
    rw [kkFixedPointMap_apply, ← hρeq]
    have hm := congrArg (ρ⁻¹ • ·) hful
    rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul] at hm; rw [add_comm] at hm; exact hm.symm

/-- For purely angular `φ`, `\re{ful}`'s right-hand side equals the `kkFlux` deficit. -/
theorem deltaRH_rhs_eq_kkFlux_deficit {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus s : ℝ}
    (hscaleMinus : φ (rMinus • ΘMinus) = φ ΘMinus)
    (hscalePlus : φ (rPlus • ΘPlus) = φ ΘPlus) :
    ((s - φ ΘPlus) * rPlus) • ΘPlus + ((φ ΘMinus - s) * rMinus) • ΘMinus =
      (kkFlux φ (rMinus • ΘMinus) - kkFlux φ (rPlus • ΘPlus)) -
        s • (rMinus • ΘMinus - rPlus • ΘPlus) := by
  simp only [kkFlux_def, hscaleMinus, hscalePlus, smul_smul]; module

/-- Polar-decomposition bridge: on `rad`/`unitTheta` of a state field `u`, `\re{ful}`'s right-hand
side equals the `kkFlux` deficit on `u pMinus, u pPlus`. -/
theorem deltaRH_rhs_unitTheta_eq_kkFlux_deficit {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {pMinus pPlus : ℝ × ℝ} {s : ℝ}
    (hscaleMinus : φ (u pMinus) = φ (unitTheta u pMinus))
    (hscalePlus : φ (u pPlus) = φ (unitTheta u pPlus)) :
    ((s - φ (unitTheta u pPlus)) * rad u pPlus) • unitTheta u pPlus +
        ((φ (unitTheta u pMinus) - s) * rad u pMinus) • unitTheta u pMinus =
      (kkFlux φ (u pMinus) - kkFlux φ (u pPlus)) - s • (u pMinus - u pPlus) := by
  have h := deltaRH_rhs_eq_kkFlux_deficit (rMinus := rad u pMinus) (rPlus := rad u pPlus)
    (s := s) (by rw [rad_smul_unitTheta]; exact hscaleMinus)
    (by rw [rad_smul_unitTheta]; exact hscalePlus)
  rwa [rad_smul_unitTheta, rad_smul_unitTheta] at h

end FixedPointOperator

section ExistenceAndUniqueness

variable {n : ℕ}

/-- Scalar normalization factor `p(γ) = ‖pMinus γ • ΘMinus + pPlus γ • ΘPlus‖` (`\re{fixl}`). -/
def paramNorm (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (pMinus pPlus : ℝ → ℝ) (γ : ℝ) : ℝ :=
  ‖pMinus γ • ΘMinus + pPlus γ • ΘPlus‖
theorem paramNorm_def (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (pMinus pPlus : ℝ → ℝ) :
    paramNorm ΘMinus ΘPlus pMinus pPlus = fun γ ↦ ‖pMinus γ • ΘMinus + pPlus γ • ΘPlus‖ := rfl
@[simp, grind =] theorem paramNorm_apply (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (pMinus pPlus : ℝ → ℝ) (γ : ℝ) :
    paramNorm ΘMinus ΘPlus pMinus pPlus γ = ‖pMinus γ • ΘMinus + pPlus γ • ΘPlus‖ := rfl

/-- Parametrized direction `Θ(γ) = p(γ)⁻¹ • (pMinus γ • ΘMinus + pPlus γ • ΘPlus)`
(`\re{fixl}`). -/
def paramTheta (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (pMinus pPlus : ℝ → ℝ) (γ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (paramNorm ΘMinus ΘPlus pMinus pPlus γ)⁻¹ • (pMinus γ • ΘMinus + pPlus γ • ΘPlus)
theorem paramTheta_def (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (pMinus pPlus : ℝ → ℝ) :
    paramTheta ΘMinus ΘPlus pMinus pPlus = fun γ ↦
      (paramNorm ΘMinus ΘPlus pMinus pPlus γ)⁻¹ • (pMinus γ • ΘMinus + pPlus γ • ΘPlus) := rfl
@[simp, grind =] theorem paramTheta_apply (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (pMinus pPlus : ℝ → ℝ) (γ : ℝ) : paramTheta ΘMinus ΘPlus pMinus pPlus γ =
      (paramNorm ΘMinus ΘPlus pMinus pPlus γ)⁻¹ • (pMinus γ • ΘMinus + pPlus γ • ΘPlus) := rfl

/-- Scalar IVT witness `f(γ) = pMinus γ * α₊(Θ(γ)) - pPlus γ * α₋(Θ(γ))`. -/
def fixedPointGap (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n))
    (rMinus rPlus : ℝ) (pMinus pPlus : ℝ → ℝ) (γ : ℝ) : ℝ :=
  pMinus γ * alphaPlus φ ΘPlus rPlus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) -
    pPlus γ * alphaMinus φ ΘMinus rMinus (paramTheta ΘMinus ΘPlus pMinus pPlus γ)
theorem fixedPointGap_def (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (rMinus rPlus : ℝ) (pMinus pPlus : ℝ → ℝ) :
    fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus = fun γ ↦
      pMinus γ * alphaPlus φ ΘPlus rPlus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) -
        pPlus γ * alphaMinus φ ΘMinus rMinus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) := rfl
@[simp, grind =] theorem fixedPointGap_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (rMinus rPlus : ℝ) (pMinus pPlus : ℝ → ℝ)
    (γ : ℝ) : fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γ =
      pMinus γ * alphaPlus φ ΘPlus rPlus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) -
        pPlus γ * alphaMinus φ ΘMinus rMinus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) := rfl

theorem paramNorm_sq {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} (hMinus : ΘMinus ∈ sphere 0 1)
    (hPlus : ΘPlus ∈ sphere 0 1) (pMinus pPlus : ℝ → ℝ) (γ : ℝ) :
    paramNorm ΘMinus ΘPlus pMinus pPlus γ ^ 2 =
      pMinus γ ^ 2 + 2 * pMinus γ * pPlus γ * ⟪ΘMinus, ΘPlus⟫ + pPlus γ ^ 2 :=
  norm_sq_add_smul (mem_sphere_zero_iff_norm.mp hMinus) (mem_sphere_zero_iff_norm.mp hPlus) _ _

theorem paramNorm_pos {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} (hMinus : ΘMinus ∈ sphere 0 1)
    (hPlus : ΘPlus ∈ sphere 0 1) (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) {pMinus pPlus : ℝ → ℝ} {γ : ℝ}
    (hp : pMinus γ ≠ 0 ∨ pPlus γ ≠ 0) : 0 < paramNorm ΘMinus ΘPlus pMinus pPlus γ := by
  rw [paramNorm_apply, norm_pos_iff]; intro h0
  rw [smul_add_smul_eq_zero_iff hMinus hPlus hnon] at h0
  rcases hp with h | h <;> [exact h h0.1; exact h h0.2]

theorem paramTheta_mem_sphere {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {pMinus pPlus : ℝ → ℝ}
    {γ : ℝ} (hp : 0 < paramNorm ΘMinus ΘPlus pMinus pPlus γ) :
    paramTheta ΘMinus ΘPlus pMinus pPlus γ ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, paramTheta_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), ← paramNorm_apply, inv_mul_cancel₀ hp.ne']

theorem paramTheta_mem_span (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) (pMinus pPlus : ℝ → ℝ)
    (γ : ℝ) : paramTheta ΘMinus ΘPlus pMinus pPlus γ ∈
      Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))) :=
  Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))

theorem paramTheta_eq_left {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hMinus : ΘMinus ∈ sphere 0 1) {pMinus pPlus : ℝ → ℝ} {γMinus : ℝ}
    (hm : 0 < pMinus γMinus) (hp : pPlus γMinus = 0) :
    paramTheta ΘMinus ΘPlus pMinus pPlus γMinus = ΘMinus := by
  rw [paramTheta_apply, paramNorm_apply, hp, zero_smul, add_zero, norm_smul_eq_self hMinus hm,
    smul_smul, inv_mul_cancel₀ hm.ne', one_smul]

theorem paramTheta_eq_right {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hPlus : ΘPlus ∈ sphere 0 1) {pMinus pPlus : ℝ → ℝ} {γPlus : ℝ}
    (hm : pMinus γPlus = 0) (hp : 0 < pPlus γPlus) :
    paramTheta ΘMinus ΘPlus pMinus pPlus γPlus = ΘPlus := by
  rw [paramTheta_apply, paramNorm_apply, hm, zero_smul, zero_add, norm_smul_eq_self hPlus hp,
    smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

theorem paramTheta_continuousOn {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {pMinus pPlus : ℝ → ℝ}
    {s : Set ℝ} (hm : ContinuousOn pMinus s) (hp : ContinuousOn pPlus s)
    (hpos : ∀ γ ∈ s, paramNorm ΘMinus ΘPlus pMinus pPlus γ ≠ 0) :
    ContinuousOn (paramTheta ΘMinus ΘPlus pMinus pPlus) s :=
  (((hm.smul continuousOn_const).add (hp.smul continuousOn_const)).norm.inv₀ hpos).smul
    ((hm.smul continuousOn_const).add (hp.smul continuousOn_const))

theorem fixedPointGap_left_pos {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ} {pMinus pPlus : ℝ → ℝ}
    {γMinus : ℝ} (hMinus : ΘMinus ∈ sphere 0 1) (hrPlus : 0 < rPlus)
    (hφ : φ ΘPlus < φ ΘMinus) (hm : 0 < pMinus γMinus) (hp : pPlus γMinus = 0) :
    fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γMinus =
        pMinus γMinus * (φ ΘMinus - φ ΘPlus) * rPlus ∧
      0 < fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γMinus := by
  have heq : fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γMinus =
      pMinus γMinus * (φ ΘMinus - φ ΘPlus) * rPlus := by
    rw [fixedPointGap_apply, paramTheta_eq_left hMinus hm hp, hp, zero_mul, sub_zero,
      alphaPlus_apply, mul_assoc]
  exact ⟨heq, heq ▸ mul_pos (mul_pos hm (sub_pos.mpr hφ)) hrPlus⟩

theorem fixedPointGap_right_neg {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ} {pMinus pPlus : ℝ → ℝ}
    {γPlus : ℝ} (hPlus : ΘPlus ∈ sphere 0 1) (hrMinus : 0 < rMinus)
    (hφ : φ ΘPlus < φ ΘMinus) (hm : pMinus γPlus = 0) (hp : 0 < pPlus γPlus) :
    fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γPlus =
        -(pPlus γPlus * (φ ΘMinus - φ ΘPlus) * rMinus) ∧
      fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γPlus < 0 := by
  have heq : fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γPlus =
      -(pPlus γPlus * (φ ΘMinus - φ ΘPlus) * rMinus) := by
    rw [fixedPointGap_apply, paramTheta_eq_right hPlus hm hp, hm, zero_mul, zero_sub,
      alphaMinus_apply, mul_assoc]
  exact ⟨heq, heq ▸ neg_lt_zero.mpr (mul_pos (mul_pos hp (sub_pos.mpr hφ)) hrMinus)⟩

/-- Any root of `fixedPointGap` with positive weights satisfies `\re{ent}`, `p⁻¹ p_± = ρ⁻¹ α_±`,
and `kkFixedPointMap Θ = Θ` (`\re{fix}`). -/
theorem fixedPoint_and_ent_of_fixedPointGap_eq_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus : ℝ} {pMinus pPlus : ℝ → ℝ} {γ : ℝ}
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φ ΘPlus < φ ΘMinus)
    (hm : 0 < pMinus γ) (hp : 0 < pPlus γ)
    (hgap : fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γ = 0) :
    let Θ := paramTheta ΘMinus ΘPlus pMinus pPlus γ
    φ ΘPlus < φ Θ ∧ φ Θ < φ ΘMinus ∧
      (paramNorm ΘMinus ΘPlus pMinus pPlus γ)⁻¹ * pMinus γ =
        (rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ)⁻¹ * alphaMinus φ ΘMinus rMinus Θ ∧
      (paramNorm ΘMinus ΘPlus pMinus pPlus γ)⁻¹ * pPlus γ =
        (rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ)⁻¹ * alphaPlus φ ΘPlus rPlus Θ ∧
      kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus Θ = Θ := by
  dsimp only
  set Θ := paramTheta ΘMinus ΘPlus pMinus pPlus γ; set pm := pMinus γ; set pp := pPlus γ
  have hden_pos : 0 < pm * rPlus + pp * rMinus := add_pos (mul_pos hm hrPlus) (mul_pos hp hrMinus)
  have hbal : pm * ((φ Θ - φ ΘPlus) * rPlus) = pp * ((φ ΘMinus - φ Θ) * rMinus) := by
    rw [fixedPointGap_apply, sub_eq_zero] at hgap; exact hgap
  have hlt1 : φ ΘPlus < φ Θ := by
    rw [← sub_pos]; refine (mul_pos_iff_of_pos_right hden_pos).mp ?_
    nlinarith [mul_pos (mul_pos hp hrMinus) (sub_pos.mpr hφ)]
  have hlt2 : φ Θ < φ ΘMinus := by
    rw [← sub_pos]; refine (mul_pos_iff_of_pos_right hden_pos).mp ?_
    nlinarith [mul_pos (mul_pos hm hrPlus) (sub_pos.mpr hφ)]
  set c : ℝ := alphaMinus φ ΘMinus rMinus Θ / pm
  have hc : 0 < c := div_pos (alphaMinus_pos hrMinus hlt2) hm
  have hcm : alphaMinus φ ΘMinus rMinus Θ = c * pm := by dsimp [c]; field_simp [hm.ne']
  have hcp : alphaPlus φ ΘPlus rPlus Θ = c * pp := by
    dsimp [c]; field_simp [hm.ne']; linarith [hbal]
  have hvec : alphaMinus φ ΘMinus rMinus Θ • ΘMinus + alphaPlus φ ΘPlus rPlus Θ • ΘPlus =
      c • (pm • ΘMinus + pp • ΘPlus) := by rw [hcm, hcp, smul_add, smul_smul, smul_smul]
  have hrho : rhoAmp φ ΘMinus ΘPlus rMinus rPlus Θ =
      c * paramNorm ΘMinus ΘPlus pMinus pPlus γ := by
    rw [rhoAmp_apply, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hc, paramNorm_apply]
  refine ⟨hlt1, hlt2, ?_, ?_, ?_⟩
  · rw [hrho, hcm, mul_inv_rev]; field_simp [hc.ne']
  · rw [hrho, hcp, mul_inv_rev]; field_simp [hc.ne']
  · rw [kkFixedPointMap_apply, hrho, hvec, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]; rfl

/-- **Existence Lemma**: via `intermediate_value_Ioo`, there exists `γσ ∈ (γMinus, γPlus)` giving
a fixed point of `kkFixedPointMap` satisfying `\re{ent}`. -/
theorem exists_fixedPoint_paramTheta {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus γMinus γPlus : ℝ}
    {pMinus pPlus : ℝ → ℝ} (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hφ : φ ΘPlus < φ ΘMinus) (hγ : γMinus < γPlus)
    (hm_cont : ContinuousOn pMinus (Icc γMinus γPlus))
    (hp_cont : ContinuousOn pPlus (Icc γMinus γPlus))
    (hm_left : 0 < pMinus γMinus) (hm_right : pMinus γPlus = 0)
    (hp_left : pPlus γMinus = 0) (hp_right : 0 < pPlus γPlus)
    (hm_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < pMinus γ)
    (hp_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < pPlus γ)
    (hφ_cont :
      ContinuousOn (fun γ ↦ φ (paramTheta ΘMinus ΘPlus pMinus pPlus γ)) (Icc γMinus γPlus)) :
    ∃ γσ ∈ Ioo γMinus γPlus, let Θσ := paramTheta ΘMinus ΘPlus pMinus pPlus γσ
      Θσ ∈ sphere 0 1 ∧
        Θσ ∈ Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))) ∧
        φ ΘPlus < φ Θσ ∧ φ Θσ < φ ΘMinus ∧
        kkFixedPointMap φ ΘMinus ΘPlus rMinus rPlus Θσ = Θσ ∧
        fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γσ = 0 := by
  have hgap_cont : ContinuousOn (fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus)
      (Icc γMinus γPlus) :=
    (hm_cont.mul ((hφ_cont.sub continuousOn_const).mul continuousOn_const)).sub
      (hp_cont.mul ((continuousOn_const.sub hφ_cont).mul continuousOn_const))
  obtain ⟨γσ, hγσ, hneg⟩ := intermediate_value_Ioo hγ.le hgap_cont.neg
    ⟨neg_lt_zero.mpr (fixedPointGap_left_pos hMinus hrPlus hφ hm_left hp_left).2,
      neg_pos.mpr (fixedPointGap_right_neg hPlus hrMinus hφ hm_right hp_right).2⟩
  have hgap0 : fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γσ = 0 :=
    neg_eq_zero.mp (by simpa using hneg)
  have hprop := fixedPoint_and_ent_of_fixedPointGap_eq_zero hrMinus hrPlus hφ
    (hm_pos γσ hγσ) (hp_pos γσ hγσ) hgap0
  exact ⟨γσ, hγσ, paramTheta_mem_sphere (paramNorm_pos hMinus hPlus hnon (pPlus := pPlus)
    (Or.inl (hm_pos γσ hγσ).ne')), paramTheta_mem_span ΘMinus ΘPlus pMinus pPlus γσ,
    hprop.1, hprop.2.1, hprop.2.2.2.2, hgap0⟩

/-- Under `pMinus' < 0 < pPlus'` with `pMinus, pPlus > 0`, `paramTheta` has `Θ'(γ) ≠ 0`. -/
theorem deriv_paramTheta_ne_zero {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {pMinus pPlus : ℝ → ℝ}
    {γ pm' pp' : ℝ} (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) (hm : 0 < pMinus γ) (hp : 0 < pPlus γ)
    (hdm : HasDerivAt pMinus pm' γ) (hdp : HasDerivAt pPlus pp' γ)
    (hdm_neg : pm' < 0) (hdp_pos : 0 < pp') :
    ∃ Θ' : EuclideanSpace ℝ (Fin n),
      HasDerivAt (paramTheta ΘMinus ΘPlus pMinus pPlus) Θ' γ ∧ Θ' ≠ 0 := by
  have hpnorm := paramNorm_pos hMinus hPlus hnon (pPlus := pPlus) (Or.inl hm.ne')
  have hsq_d := ((hdm.mul hdm).add (((((hasDerivAt_const γ 2).mul hdm).mul hdp).mul_const
    ⟪ΘMinus, ΘPlus⟫))).add (hdp.mul hdp)
  have hsq_d' := hsq_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    show paramNorm ΘMinus ΘPlus pMinus pPlus t ^ 2 = _ from by
      simp only [Pi.add_apply, Pi.mul_apply, paramNorm_sq hMinus hPlus pMinus pPlus t, sq])
  have hnorm_d := (hsq_d'.sqrt (sq_pos_of_pos hpnorm).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦
      (Real.sqrt_sq (by rw [paramNorm_apply]; exact norm_nonneg _)).symm)
  set inv' := deriv (fun t ↦ (paramNorm ΘMinus ΘPlus pMinus pPlus t)⁻¹) γ
  have hinv' : HasDerivAt (fun t ↦ (paramNorm ΘMinus ΘPlus pMinus pPlus t)⁻¹) inv' γ :=
    (hnorm_d.inv hpnorm.ne').differentiableAt.hasDerivAt
  refine ⟨_, hinv'.smul ((hdm.smul_const ΘMinus).add (hdp.smul_const ΘPlus)), fun h0 ↦ ?_⟩
  have hmul := congrArg (paramNorm ΘMinus ΘPlus pMinus pPlus γ • ·) h0
  rw [smul_zero, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hpnorm.ne', one_smul] at hmul
  have hlin : (paramNorm ΘMinus ΘPlus pMinus pPlus γ * inv' * pMinus γ + pm') • ΘMinus +
      (paramNorm ΘMinus ΘPlus pMinus pPlus γ * inv' * pPlus γ + pp') • ΘPlus = 0 := by
    rw [← hmul]; module
  obtain ⟨hc1, hc2⟩ := (smul_add_smul_eq_zero_iff hMinus hPlus hnon).mp hlin
  have hcontra : pPlus γ * pm' - pMinus γ * pp' = 0 := by nlinarith
  nlinarith [mul_neg_of_pos_of_neg hp hdm_neg, mul_pos hm hdp_pos]

/-- **Uniqueness Lemma**: when `pMinus' < 0 < pPlus'` and `(φ ∘ paramTheta)' < 0` on
`(γMinus, γPlus)`, `fixedPointGap` has a unique zero in `(γMinus, γPlus)`. -/
theorem existsUnique_fixedPointGap_eq_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus γMinus γPlus : ℝ}
    {pMinus pPlus : ℝ → ℝ} (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hnon : |⟪ΘMinus, ΘPlus⟫| < 1) (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hφ : φ ΘPlus < φ ΘMinus) (hγ : γMinus < γPlus)
    (hm_cont : ContinuousOn pMinus (Icc γMinus γPlus))
    (hp_cont : ContinuousOn pPlus (Icc γMinus γPlus))
    (hm_left : 0 < pMinus γMinus) (hm_right : pMinus γPlus = 0)
    (hp_left : pPlus γMinus = 0) (hp_right : 0 < pPlus γPlus)
    (hm_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < pMinus γ)
    (hp_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < pPlus γ)
    (hm_deriv : ∀ γ ∈ Ioo γMinus γPlus, ∃ pm' < 0, HasDerivAt pMinus pm' γ)
    (hp_deriv : ∀ γ ∈ Ioo γMinus γPlus, ∃ pp' > 0, HasDerivAt pPlus pp' γ)
    (hφ_cont :
      ContinuousOn (fun γ ↦ φ (paramTheta ΘMinus ΘPlus pMinus pPlus γ)) (Icc γMinus γPlus))
    (hφ_deriv : ∀ γ ∈ Ioo γMinus γPlus,
      ∃ φ' < 0, HasDerivAt (fun t ↦ φ (paramTheta ΘMinus ΘPlus pMinus pPlus t)) φ' γ) :
    ∃! γσ ∈ Ioo γMinus γPlus, fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus γσ = 0 := by
  have hφ_anti : StrictAntiOn (fun γ ↦ φ (paramTheta ΘMinus ΘPlus pMinus pPlus γ))
      (Icc γMinus γPlus) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc γMinus γPlus) hφ_cont fun γ hγint ↦ ?_
    rw [interior_Icc] at hγint
    obtain ⟨φ', hφ'_neg, hd⟩ := hφ_deriv γ hγint; rwa [hd.deriv]
  have hgap_cont : ContinuousOn (fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus)
      (Icc γMinus γPlus) :=
    (hm_cont.mul ((hφ_cont.sub continuousOn_const).mul continuousOn_const)).sub
      (hp_cont.mul ((continuousOn_const.sub hφ_cont).mul continuousOn_const))
  have hgap_anti : StrictAntiOn (fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus)
      (Icc γMinus γPlus) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc γMinus γPlus) hgap_cont fun γ hγint ↦ ?_
    rw [interior_Icc] at hγint
    obtain ⟨pm', hpm'_neg, hdm⟩ := hm_deriv γ hγint
    obtain ⟨pp', hpp'_pos, hdp⟩ := hp_deriv γ hγint
    obtain ⟨φ', hφ'_neg, hdφ⟩ := hφ_deriv γ hγint
    have hap : 0 < alphaPlus φ ΘPlus rPlus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) := by
      refine alphaPlus_pos hrPlus ?_
      have h1 := hφ_anti (Ioo_subset_Icc_self hγint) (right_mem_Icc.mpr hγ.le) hγint.2
      dsimp only at h1; rwa [paramTheta_eq_right hPlus hm_right hp_right] at h1
    have ham : 0 < alphaMinus φ ΘMinus rMinus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) := by
      refine alphaMinus_pos hrMinus ?_
      have h1 := hφ_anti (left_mem_Icc.mpr hγ.le) (Ioo_subset_Icc_self hγint) hγint.1
      dsimp only at h1; rwa [paramTheta_eq_left hMinus hm_left hp_left] at h1
    have hdg : HasDerivAt (fixedPointGap φ ΘMinus ΘPlus rMinus rPlus pMinus pPlus)
        (pm' * alphaPlus φ ΘPlus rPlus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) -
          pp' * alphaMinus φ ΘMinus rMinus (paramTheta ΘMinus ΘPlus pMinus pPlus γ) +
          φ' * (pMinus γ * rPlus + pPlus γ * rMinus)) γ := by
      refine ((hdm.mul ((hdφ.sub (hasDerivAt_const γ (φ ΘPlus))).mul_const rPlus)).sub
        (hdp.mul (((hasDerivAt_const γ (φ ΘMinus)).sub hdφ).mul_const rMinus))).congr_deriv ?_
      simp only [Pi.sub_apply, alphaPlus_apply, alphaMinus_apply]; ring
    rw [hdg.deriv]
    nlinarith [mul_neg_of_neg_of_pos hpm'_neg hap, mul_pos hpp'_pos ham, mul_neg_of_neg_of_pos
      hφ'_neg (add_pos (mul_pos (hm_pos γ hγint) hrPlus) (mul_pos (hp_pos γ hγint) hrMinus))]
  obtain ⟨γσ, hγσ, _, _, _, _, _, hgap0⟩ := exists_fixedPoint_paramTheta hMinus hPlus hnon
    hrMinus hrPlus hφ hγ hm_cont hp_cont hm_left hm_right hp_left hp_right hm_pos hp_pos hφ_cont
  exact ⟨γσ, ⟨hγσ, hgap0⟩, fun γ₁ ⟨hγ₁, hgap1⟩ ↦
    hgap_anti.injOn (Ioo_subset_Icc_self hγ₁) (Ioo_subset_Icc_self hγσ) (hgap1.trans hgap0.symm)⟩

/-! #### Canonical sine weights `sin (γPlus - γ)` and `sin (γ - γMinus)` -/

/-- Canonical left weight `p₋(γ) = sin (γPlus - γ)`. -/
def canonWeightMinus (γPlus γ : ℝ) : ℝ := Real.sin (γPlus - γ)
theorem canonWeightMinus_def (γPlus : ℝ) :
    canonWeightMinus γPlus = fun γ ↦ Real.sin (γPlus - γ) := rfl
@[simp, grind =] theorem canonWeightMinus_apply (γPlus γ : ℝ) :
    canonWeightMinus γPlus γ = Real.sin (γPlus - γ) := rfl

/-- Canonical right weight `p₊(γ) = sin (γ - γMinus)`. -/
def canonWeightPlus (γMinus γ : ℝ) : ℝ := Real.sin (γ - γMinus)
theorem canonWeightPlus_def (γMinus : ℝ) :
    canonWeightPlus γMinus = fun γ ↦ Real.sin (γ - γMinus) := rfl
@[simp, grind =] theorem canonWeightPlus_apply (γMinus γ : ℝ) :
    canonWeightPlus γMinus γ = Real.sin (γ - γMinus) := rfl

theorem paramNorm_canonWeights_eq_sin {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    {γMinus γPlus : ℝ} (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus))
    (γ : ℝ) : paramNorm ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus) γ =
      Real.sin (γPlus - γMinus) := by
  have hsq : paramNorm ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus) γ ^ 2 =
      Real.sin (γPlus - γMinus) ^ 2 := by
    rw [paramNorm_sq hMinus hPlus, hdot, canonWeightMinus_apply, canonWeightPlus_apply,
      show γPlus - γMinus = (γPlus - γ) + (γ - γMinus) by ring, Real.cos_add, Real.sin_add]
    have h1 := Real.sin_sq_add_cos_sq (γPlus - γ); have h2 := Real.sin_sq_add_cos_sq (γ - γMinus)
    nlinarith [sq_nonneg (Real.sin (γPlus - γ) * Real.sin (γ - γMinus))]
  have hsin_pos : 0 < Real.sin (γPlus - γMinus) := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hnn : 0 ≤ paramNorm ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus) γ :=
    norm_nonneg _
  nlinarith

private lemma strictAntiOn_div_canonWeights {γMinus γPlus : ℝ}
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) :
    StrictAntiOn (fun γ ↦ canonWeightMinus γPlus γ / canonWeightPlus γMinus γ)
      (Ioo γMinus γPlus) := by
  have hm_c : ContinuousOn (canonWeightMinus γPlus) (Ioo γMinus γPlus) :=
    (Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
  have hp_c : ContinuousOn (canonWeightPlus γMinus) (Ioo γMinus γPlus) :=
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
  have hp_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < canonWeightPlus γMinus γ := fun γ hγm ↦
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hγm.1) (by linarith [hβ.2, hγm.2])
  refine strictAntiOn_of_deriv_neg (convex_Ioo γMinus γPlus)
    (hm_c.div hp_c fun γ hγm ↦ (hp_pos γ hγm).ne') fun γ hγint ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hγint
  have hmd : HasDerivAt (canonWeightMinus γPlus) (-Real.cos (γPlus - γ)) γ := by
    convert (Real.hasDerivAt_sin (γPlus - γ)).comp γ
      ((hasDerivAt_const γ γPlus).sub (hasDerivAt_id γ)) using 1
    · ext t; rfl
    · ring
  have hpd : HasDerivAt (canonWeightPlus γMinus) (Real.cos (γ - γMinus)) γ := by
    convert (Real.hasDerivAt_sin (γ - γMinus)).comp γ
      ((hasDerivAt_id γ).sub (hasDerivAt_const γ γMinus)) using 1
    · ext t; rfl
    · ring
  rw [(hmd.fun_div hpd (hp_pos γ hγint).ne').deriv]
  have hnum : -Real.cos (γPlus - γ) * Real.sin (γ - γMinus) -
      Real.sin (γPlus - γ) * Real.cos (γ - γMinus) = -Real.sin (γPlus - γMinus) := by
    rw [show γPlus - γMinus = (γPlus - γ) + (γ - γMinus) by ring, Real.sin_add]; ring
  rw [canonWeightMinus_apply, canonWeightPlus_apply, hnum]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2))
    (sq_pos_of_pos (hp_pos γ hγint))

/-- Existence and uniqueness for canonical sine weights over `0 < γPlus - γMinus < π`. -/
theorem existsUnique_fixedPointGap_canonWeights {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {rMinus rPlus γMinus γPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus))
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φ ΘPlus < φ ΘMinus)
    (hφ_cont : ContinuousOn
      (fun γ ↦ φ (paramTheta ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus) γ))
      (Icc γMinus γPlus))
    (hφ_anti : StrictAntiOn
      (fun γ ↦ φ (paramTheta ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus) γ))
      (Ioo γMinus γPlus)) :
    ∃! γσ ∈ Ioo γMinus γPlus, fixedPointGap φ ΘMinus ΘPlus rMinus rPlus
      (canonWeightMinus γPlus) (canonWeightPlus γMinus) γσ = 0 := by
  have hsin_pos : 0 < Real.sin (γPlus - γMinus) := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hnon : |⟪ΘMinus, ΘPlus⟫| < 1 := by
    rw [hdot, abs_lt]
    have : Real.cos (γPlus - γMinus) ^ 2 < 1 := by
      linarith [Real.sin_sq_add_cos_sq (γPlus - γMinus), sq_pos_of_pos hsin_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  have hm_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < canonWeightMinus γPlus γ := fun γ hγm ↦
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hγm.2) (by linarith [hβ.2, hγm.1])
  have hp_pos : ∀ γ ∈ Ioo γMinus γPlus, 0 < canonWeightPlus γMinus γ := fun γ hγm ↦
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hγm.1) (by linarith [hβ.2, hγm.2])
  obtain ⟨γσ, hγσ, _, _, _, _, _, hgap0⟩ := exists_fixedPoint_paramTheta hMinus hPlus hnon
    hrMinus hrPlus hφ (sub_pos.mp hβ.1)
    (Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
    hsin_pos (by simp) (by simp) hsin_pos hm_pos hp_pos hφ_cont
  refine ⟨γσ, ⟨hγσ, hgap0⟩, ?_⟩
  let Θ : ℝ → EuclideanSpace ℝ (Fin n) :=
    paramTheta ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus)
  let q : ℝ → ℝ := fun γ ↦ canonWeightMinus γPlus γ / canonWeightPlus γMinus γ
  have hq_anti := strictAntiOn_div_canonWeights hβ
  have horder : ∀ a ∈ Ioo γMinus γPlus, ∀ b ∈ Ioo γMinus γPlus, a < b →
      fixedPointGap φ ΘMinus ΘPlus rMinus rPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus)
        a = 0 → fixedPointGap φ ΘMinus ΘPlus rMinus rPlus (canonWeightMinus γPlus)
        (canonWeightPlus γMinus) b = 0 → False := by
    intro a ha b hb hab hga hgb
    have hb_ent := fixedPoint_and_ent_of_fixedPointGap_eq_zero hrMinus hrPlus hφ
      (hm_pos b hb) (hp_pos b hb) hgb
    have hqb := hq_anti ha hb hab; have hqb_pos : 0 < q b := div_pos (hm_pos b hb) (hp_pos b hb)
    have hφab := hφ_anti ha hb hab
    have hap_lt : alphaPlus φ ΘPlus rPlus (Θ b) < alphaPlus φ ΘPlus rPlus (Θ a) := by
      simp only [alphaPlus_apply]; nlinarith
    have hap_pos : 0 < alphaPlus φ ΘPlus rPlus (Θ b) := alphaPlus_pos hrPlus hb_ent.1
    have ham_lt : alphaMinus φ ΘMinus rMinus (Θ a) < alphaMinus φ ΘMinus rMinus (Θ b) := by
      simp only [alphaMinus_apply]; nlinarith
    have hbal : ∀ x ∈ Ioo γMinus γPlus, fixedPointGap φ ΘMinus ΘPlus rMinus rPlus
          (canonWeightMinus γPlus) (canonWeightPlus γMinus) x = 0 →
        q x * alphaPlus φ ΘPlus rPlus (Θ x) = alphaMinus φ ΘMinus rMinus (Θ x) := by
      intro x hx hgx
      rw [fixedPointGap_apply, sub_eq_zero] at hgx
      exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff (hp_pos x hx).ne').mpr
        (by rw [mul_comm _ (canonWeightPlus γMinus x)]; exact hgx))
    have hga' := hbal a ha hga; have hgb' := hbal b hb hgb
    nlinarith [mul_lt_mul' hqb.le hap_lt hap_pos.le (hqb_pos.trans hqb)]
  rintro γ₁ ⟨hγ₁, hgap1⟩
  rcases lt_trichotomy γ₁ γσ with hlt | rfl | hgt
  · exact False.elim (horder γ₁ hγ₁ γσ hγσ hlt hgap1 hgap0)
  · rfl
  · exact False.elim (horder γσ hγσ γ₁ hγ₁ hgt hgap0 hgap1)

end ExistenceAndUniqueness

section OrthogonalProjections

variable {n : ℕ}

/-- Orthogonal projection of `\re{ful}` onto `ΘσPerp` (`\re{fin}`). -/
theorem deltaRH_orth_eq {ΘMinus ΘPlus Θσ ΘσPerp : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ : ℝ}
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus)
    (horth : ⟪ΘσPerp, Θσ⟫ = 0) :
    0 = (s - φPlus) * rPlus * ⟪ΘσPerp, ΘPlus⟫ + (φMinus - s) * rMinus * ⟪ΘσPerp, ΘMinus⟫ := by
  simpa [real_inner_smul_right, horth, inner_add_right] using congrArg (⟪ΘσPerp, ·⟫) hful

/-- Speed formula `\re{fin2}` (`s = [φ q r] / [q r]`). -/
theorem deltaRH_speed_of_orth {rMinus rPlus φMinus φPlus qMinus qPlus s : ℝ}
    (hfin : 0 = (s - φPlus) * rPlus * qPlus + (φMinus - s) * rMinus * qMinus)
    (hden : qMinus * rMinus - qPlus * rPlus ≠ 0) : s =
      (φMinus * qMinus * rMinus - φPlus * qPlus * rPlus) / (qMinus * rMinus - qPlus * rPlus) := by
  field_simp [hden]; linarith

theorem deltaRH_speed_mem_Ioo_of_orth {rMinus rPlus φMinus φPlus qMinus qPlus s : ℝ}
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φPlus < φMinus)
    (hqMinus : 0 < qMinus) (hqPlus : qPlus < 0)
    (hfin : 0 = (s - φPlus) * rPlus * qPlus + (φMinus - s) * rMinus * qMinus) :
    φPlus < s ∧ s < φMinus := by
  have hden : 0 < qMinus * rMinus - qPlus * rPlus := by
    nlinarith [mul_pos hqMinus hrMinus, mul_neg_of_neg_of_pos hqPlus hrPlus]
  rw [deltaRH_speed_of_orth hfin hden.ne', lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> nlinarith [mul_pos hqMinus hrMinus, mul_neg_of_neg_of_pos hqPlus hrPlus]

/-- Vector form of `\re{ful}` after substituting `s` from `\re{fin2}`. -/
theorem deltaRH_vec_of_orth {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus qMinus qPlus s ρ : ℝ}
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus)
    (hfin : 0 = (s - φPlus) * rPlus * qPlus + (φMinus - s) * rMinus * qMinus)
    (hden : qMinus * rMinus - qPlus * rPlus ≠ 0) :
    ρ • Θσ = ((φMinus - φPlus) / (qMinus * rMinus - qPlus * rPlus) * (rMinus * rPlus)) •
      (qMinus • ΘPlus - qPlus • ΘMinus) := by
  have hs := deltaRH_speed_of_orth hfin hden
  have hc1 : (s - φPlus) * rPlus =
      ((φMinus - φPlus) / (qMinus * rMinus - qPlus * rPlus) * (rMinus * rPlus)) * qMinus := by
    rw [hs]; field_simp [hden]; ring
  have hc2 : (φMinus - s) * rMinus =
      ((φMinus - φPlus) / (qMinus * rMinus - qPlus * rPlus) * (rMinus * rPlus)) * (-qPlus) := by
    rw [hs]; field_simp [hden]; ring
  rw [hful, hc1, hc2]; module

/-- Amplitude formula `\re{fin3a}`. -/
theorem rho_eq_of_orth {ΘMinus ΘPlus Θσ ΘσPerp : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ : ℝ} (hMinus : ΘMinus ∈ sphere 0 1)
    (hPlus : ΘPlus ∈ sphere 0 1) (hσ : Θσ ∈ sphere 0 1) (hρ : 0 ≤ ρ)
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φPlus < φMinus)
    (hqMinus : 0 < ⟪ΘσPerp, ΘMinus⟫) (hqPlus : ⟪ΘσPerp, ΘPlus⟫ < 0) (horth : ⟪ΘσPerp, Θσ⟫ = 0)
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus) :
    let qMinus := ⟪ΘσPerp, ΘMinus⟫; let qPlus := ⟪ΘσPerp, ΘPlus⟫
    ρ = (φMinus - φPlus) / (qMinus * rMinus - qPlus * rPlus) * rMinus * rPlus *
      √(qMinus ^ 2 - 2 * qMinus * qPlus * ⟪ΘMinus, ΘPlus⟫ + qPlus ^ 2) := by
  dsimp only; set qMinus := ⟪ΘσPerp, ΘMinus⟫; set qPlus := ⟪ΘσPerp, ΘPlus⟫
  have hden : 0 < qMinus * rMinus - qPlus * rPlus := by
    nlinarith [mul_pos hqMinus hrMinus, mul_neg_of_neg_of_pos hqPlus hrPlus]
  have hvec := deltaRH_vec_of_orth hful (deltaRH_orth_eq hful horth) hden.ne'
  have hc_pos : 0 < (φMinus - φPlus) / (qMinus * rMinus - qPlus * rPlus) * (rMinus * rPlus) :=
    mul_pos (div_pos (sub_pos.mpr hφ) hden) (mul_pos hrMinus hrPlus)
  have hnorm_w : ‖qMinus • ΘPlus - qPlus • ΘMinus‖ =
      √(qMinus ^ 2 - 2 * qMinus * qPlus * ⟪ΘMinus, ΘPlus⟫ + qPlus ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), show qMinus • ΘPlus - qPlus • ΘMinus =
      qMinus • ΘPlus + (-qPlus) • ΘMinus by module, norm_sq_add_smul
      (mem_sphere_zero_iff_norm.mp hPlus) (mem_sphere_zero_iff_norm.mp hMinus),
      real_inner_comm]
    congr 1; ring
  have hn := congrArg norm hvec
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, mem_sphere_zero_iff_norm.mp hσ, mul_one,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hnorm_w] at hn
  rw [hn]; ring

private lemma orth_pair_coords {e f v : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (hv : ‖v‖ = 1) {a b : ℝ} (hveq : a • e + b • f = v) :
    ⟪e, v⟫ = a ∧ a ^ 2 + b ^ 2 = 1 := by
  refine ⟨by rw [← hveq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hef]; ring, ?_⟩
  have hsq := congrArg (fun w ↦ ‖w‖ ^ 2) hveq
  rw [norm_sq_add_smul he hf, hef, hv] at hsq; linarith

/-- Lagrange–Gram identity in `span {ΘMinus, ΘPlus}`: for an orthonormal pair
`{ΘσPerp, Θσ} ⊆ span {ΘMinus, ΘPlus}`, `qMinus^2 - 2 qMinus qPlus cos β + qPlus^2 = sin^2 β`. -/
theorem norm_sq_orth_wedge_eq_sin_sq {ΘMinus ΘPlus Θσ ΘσPerp : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1) (hσ : Θσ ∈ sphere 0 1)
    (hσPerp : ΘσPerp ∈ sphere 0 1)
    (hσ_span : Θσ ∈ Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))))
    (hperp_span : ΘσPerp ∈ Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))))
    (horth : ⟪ΘσPerp, Θσ⟫ = 0) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos β) :
    ⟪ΘσPerp, ΘMinus⟫ ^ 2 - 2 * ⟪ΘσPerp, ΘMinus⟫ * ⟪ΘσPerp, ΘPlus⟫ * ⟪ΘMinus, ΘPlus⟫ +
        ⟪ΘσPerp, ΘPlus⟫ ^ 2 = Real.sin β ^ 2 := by
  have hnσ := mem_sphere_zero_iff_norm.mp hσ; have hnPerp := mem_sphere_zero_iff_norm.mp hσPerp
  have hortho : Orthonormal ℝ ![ΘσPerp, Θσ] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [hnPerp, hnσ, horth, show ⟪Θσ, ΘσPerp⟫ = 0 by rw [real_inner_comm]; exact horth]
  have hle : Submodule.span ℝ (Set.range ![ΘσPerp, Θσ]) ≤
      Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [hperp_span, hσ_span]
  have hdim1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![ΘσPerp, Θσ])) = 2 := by
    rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fin]
  have hdim2 : Module.finrank ℝ
      (Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n)))) ≤ 2 :=
    (finrank_span_le_ncard (R := ℝ) ({ΘMinus, ΘPlus} : Set _)
      ((Set.finite_singleton _).insert _)).trans
        ((Set.ncard_insert_le ΘMinus {ΘPlus}).trans (by simp))
  have hsp := Submodule.eq_of_le_of_finrank_le hle (hdim1 ▸ hdim2)
  rw [show Set.range ![ΘσPerp, Θσ] = {ΘσPerp, Θσ} by
    ext x; simp [Set.mem_insert_iff]; tauto] at hsp
  obtain ⟨qM, cM, hMeq⟩ := Submodule.mem_span_pair.mp
    (hsp ▸ Submodule.subset_span (Set.mem_insert ΘMinus {ΘPlus}))
  obtain ⟨qP, cP, hPeq⟩ := Submodule.mem_span_pair.mp
    (hsp ▸ Submodule.subset_span (Set.mem_insert_of_mem ΘMinus (rfl : ΘPlus ∈ ({ΘPlus} : Set _))))
  obtain ⟨hqM, hnM2⟩ :=
    orth_pair_coords hnPerp hnσ horth (mem_sphere_zero_iff_norm.mp hMinus) hMeq
  obtain ⟨hqP, hnP2⟩ :=
    orth_pair_coords hnPerp hnσ horth (mem_sphere_zero_iff_norm.mp hPlus) hPeq
  have hMP : qM * qP + cM * cP = Real.cos β := by
    rw [← hdot, ← hMeq, ← hPeq, inner_basis_comb hnPerp hnσ horth]
  have hlag : qM ^ 2 - 2 * qM * qP * (qM * qP + cM * cP) + qP ^ 2 =
      1 - (qM * qP + cM * cP) ^ 2 := by nlinarith [sq_nonneg (qM * cP - qP * cM)]
  rw [hqM, hqP, hdot, ← hMP, hlag, hMP, Real.sin_sq]

/-- Sine amplitude formula `\re{fin3b}`. -/
theorem rho_eq_sin_of_orth {ΘMinus ΘPlus Θσ ΘσPerp : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ β : ℝ} (hMinus : ΘMinus ∈ sphere 0 1)
    (hPlus : ΘPlus ∈ sphere 0 1) (hσ : Θσ ∈ sphere 0 1) (hσPerp : ΘσPerp ∈ sphere 0 1)
    (hσ_span : Θσ ∈ Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))))
    (hperp_span : ΘσPerp ∈ Submodule.span ℝ ({ΘMinus, ΘPlus} : Set (EuclideanSpace ℝ (Fin n))))
    (hβ : β ∈ Ioo 0 Real.pi) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos β)
    (hρ : 0 ≤ ρ) (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hφ : φPlus < φMinus)
    (hqMinus : 0 < ⟪ΘσPerp, ΘMinus⟫) (hqPlus : ⟪ΘσPerp, ΘPlus⟫ < 0) (horth : ⟪ΘσPerp, Θσ⟫ = 0)
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus) :
    ρ = (φMinus - φPlus) / (⟪ΘσPerp, ΘMinus⟫ * rMinus - ⟪ΘσPerp, ΘPlus⟫ * rPlus) *
      rMinus * rPlus * Real.sin β := by
  have hamp := rho_eq_of_orth hMinus hPlus hσ hρ hrMinus hrPlus hφ hqMinus hqPlus horth hful
  dsimp only at hamp
  rwa [norm_sq_orth_wedge_eq_sin_sq hMinus hPlus hσ hσPerp hσ_span hperp_span horth hdot,
    Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).le] at hamp

end OrthogonalProjections

section OrthonormalBasisAndTangent

variable {n : ℕ}

/-- First orthonormal basis vector `e = (sin (γPlus - γMinus))⁻¹ • (sin γPlus • ΘMinus -
sin γMinus • ΘPlus)` (sign-repaired footnote). -/
def kkBasisE (γMinus γPlus : ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (Real.sin (γPlus - γMinus))⁻¹ • (Real.sin γPlus • ΘMinus - Real.sin γMinus • ΘPlus)
theorem kkBasisE_def (γMinus γPlus : ℝ) : kkBasisE (n := n) γMinus γPlus = fun ΘMinus ΘPlus ↦
    (Real.sin (γPlus - γMinus))⁻¹ • (Real.sin γPlus • ΘMinus - Real.sin γMinus • ΘPlus) := rfl
@[simp, grind =] theorem kkBasisE_apply (γMinus γPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) : kkBasisE γMinus γPlus ΘMinus ΘPlus =
      (Real.sin (γPlus - γMinus))⁻¹ • (Real.sin γPlus • ΘMinus - Real.sin γMinus • ΘPlus) := rfl

/-- Second orthonormal basis vector `f = (sin (γPlus - γMinus))⁻¹ • (cos γMinus • ΘPlus -
cos γPlus • ΘMinus)`. -/
def kkBasisF (γMinus γPlus : ℝ) (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (Real.sin (γPlus - γMinus))⁻¹ • (Real.cos γMinus • ΘPlus - Real.cos γPlus • ΘMinus)
theorem kkBasisF_def (γMinus γPlus : ℝ) : kkBasisF (n := n) γMinus γPlus = fun ΘMinus ΘPlus ↦
    (Real.sin (γPlus - γMinus))⁻¹ • (Real.cos γMinus • ΘPlus - Real.cos γPlus • ΘMinus) := rfl
@[simp, grind =] theorem kkBasisF_apply (γMinus γPlus : ℝ)
    (ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)) : kkBasisF γMinus γPlus ΘMinus ΘPlus =
      (Real.sin (γPlus - γMinus))⁻¹ • (Real.cos γMinus • ΘPlus - Real.cos γPlus • ΘMinus) := rfl

private lemma lin_comb_kkBasis {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (c s : ℝ) : c • kkBasisE γMinus γPlus ΘMinus ΘPlus + s • kkBasisF γMinus γPlus ΘMinus ΘPlus =
      (Real.sin (γPlus - γMinus))⁻¹ • ((c * Real.sin γPlus - s * Real.cos γPlus) • ΘMinus +
        (s * Real.cos γMinus - c * Real.sin γMinus) • ΘPlus) := by
  simp only [kkBasisE_apply, kkBasisF_apply]; module

private lemma norm_sub_smul_eq_sin {u v : EuclideanSpace ℝ (Fin n)} {β : ℝ} (a b : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hdot : ⟪u, v⟫ = Real.cos β) (hsin : 0 < Real.sin β)
    (hid : a ^ 2 - 2 * a * b * Real.cos β + b ^ 2 = Real.sin β ^ 2) :
    ‖a • u - b • v‖ = Real.sin β := by
  have hsq : ‖a • u - b • v‖ ^ 2 = Real.sin β ^ 2 := by
    rw [show a • u - b • v = a • u + (-b) • v by module, norm_sq_add_smul hu hv, hdot]; linarith
  nlinarith [norm_nonneg (a • u - b • v)]

theorem norm_kkBasisE {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi)
    (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus)) :
    ‖kkBasisE γMinus γPlus ΘMinus ΘPlus‖ = 1 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hn := norm_sub_smul_eq_sin (Real.sin γPlus) (Real.sin γMinus)
    (mem_sphere_zero_iff_norm.mp hMinus) (mem_sphere_zero_iff_norm.mp hPlus) hdot hsin (by
      rw [Real.cos_sub, Real.sin_sub]
      nlinarith [Real.sin_sq_add_cos_sq γPlus, Real.sin_sq_add_cos_sq γMinus])
  rw [kkBasisE_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), hn,
    inv_mul_cancel₀ hsin.ne']

theorem norm_kkBasisF {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi)
    (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus)) :
    ‖kkBasisF γMinus γPlus ΘMinus ΘPlus‖ = 1 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
  have hdot' : ⟪ΘPlus, ΘMinus⟫ = Real.cos (γPlus - γMinus) := by rw [real_inner_comm]; exact hdot
  have hn := norm_sub_smul_eq_sin (Real.cos γMinus) (Real.cos γPlus)
    (mem_sphere_zero_iff_norm.mp hPlus) (mem_sphere_zero_iff_norm.mp hMinus) hdot' hsin (by
      rw [Real.cos_sub, Real.sin_sub]
      nlinarith [Real.sin_sq_add_cos_sq γPlus, Real.sin_sq_add_cos_sq γMinus])
  rw [kkBasisF_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), hn,
    inv_mul_cancel₀ hsin.ne']

theorem inner_kkBasisE_kkBasisF {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus)) :
    ⟪kkBasisE γMinus γPlus ΘMinus ΘPlus, kkBasisF γMinus γPlus ΘMinus ΘPlus⟫ = 0 := by
  have hdot' : ⟪ΘPlus, ΘMinus⟫ = Real.cos (γPlus - γMinus) := by rw [real_inner_comm]; exact hdot
  have hnM : ‖ΘMinus‖ = 1 := mem_sphere_zero_iff_norm.mp hMinus
  have hnP : ‖ΘPlus‖ = 1 := mem_sphere_zero_iff_norm.mp hPlus
  simp only [kkBasisE_apply, kkBasisF_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hnM, hnP, hdot, hdot', Real.cos_sub]
  trans (Real.sin (γPlus - γMinus))⁻¹ ^ 2 *
      (Real.sin γPlus * Real.cos γPlus * (Real.sin γMinus ^ 2 + Real.cos γMinus ^ 2 - 1) +
        Real.sin γMinus * Real.cos γMinus * (Real.sin γPlus ^ 2 + Real.cos γPlus ^ 2 - 1))
  · ring
  · rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]; ring

theorem orthonormal_kkBasis {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus)) :
    Orthonormal ℝ ![kkBasisE γMinus γPlus ΘMinus ΘPlus, kkBasisF γMinus γPlus ΘMinus ΘPlus] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
  · change ⟪kkBasisE γMinus γPlus ΘMinus ΘPlus, kkBasisE γMinus γPlus ΘMinus ΘPlus⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_kkBasisE hMinus hPlus hβ hdot, one_pow]
  · change ⟪kkBasisE γMinus γPlus ΘMinus ΘPlus, kkBasisF γMinus γPlus ΘMinus ΘPlus⟫ = 0
    exact inner_kkBasisE_kkBasisF hMinus hPlus hdot
  · change ⟪kkBasisF γMinus γPlus ΘMinus ΘPlus, kkBasisE γMinus γPlus ΘMinus ΘPlus⟫ = 0
    rw [real_inner_comm]; exact inner_kkBasisE_kkBasisF hMinus hPlus hdot
  · change ⟪kkBasisF γMinus γPlus ΘMinus ΘPlus, kkBasisF γMinus γPlus ΘMinus ΘPlus⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_kkBasisF hMinus hPlus hβ hdot, one_pow]

theorem cos_smul_kkBasisE_add_sin_smul_kkBasisF_left
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) :
    Real.cos γMinus • kkBasisE γMinus γPlus ΘMinus ΘPlus +
      Real.sin γMinus • kkBasisF γMinus γPlus ΘMinus ΘPlus = ΘMinus := by
  rw [lin_comb_kkBasis, show Real.cos γMinus * Real.sin γPlus - Real.sin γMinus * Real.cos γPlus =
      Real.sin (γPlus - γMinus) by rw [Real.sin_sub]; ring,
    show Real.sin γMinus * Real.cos γMinus - Real.cos γMinus * Real.sin γMinus = 0 by ring,
    zero_smul, add_zero, smul_smul,
    inv_mul_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne', one_smul]

theorem cos_smul_kkBasisE_add_sin_smul_kkBasisF_right
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) :
    Real.cos γPlus • kkBasisE γMinus γPlus ΘMinus ΘPlus +
      Real.sin γPlus • kkBasisF γMinus γPlus ΘMinus ΘPlus = ΘPlus := by
  rw [lin_comb_kkBasis,
    show Real.cos γPlus * Real.sin γPlus - Real.sin γPlus * Real.cos γPlus = 0 by ring,
    show Real.sin γPlus * Real.cos γMinus - Real.cos γPlus * Real.sin γMinus =
      Real.sin (γPlus - γMinus) by rw [Real.sin_sub],
    zero_smul, zero_add, smul_smul,
    inv_mul_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne', one_smul]

/-- Sign-negated basis vector fails `cos γMinus • (-e) + sin γMinus • f = ΘMinus` when
`cos γMinus ≠ 0`. -/
theorem neg_kkBasisE_fails_reconstruction {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    {γMinus γPlus : ℝ} (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus))
    (hcos : Real.cos γMinus ≠ 0) :
    Real.cos γMinus • (-kkBasisE γMinus γPlus ΘMinus ΘPlus) +
      Real.sin γMinus • kkBasisF γMinus γPlus ΘMinus ΘPlus ≠ ΘMinus := by
  intro heq
  have h1 := cos_smul_kkBasisE_add_sin_smul_kkBasisF_left (ΘMinus := ΘMinus) (ΘPlus := ΘPlus) hβ
  have hzero : (2 * Real.cos γMinus) • kkBasisE γMinus γPlus ΘMinus ΘPlus = 0 := calc
    (2 * Real.cos γMinus) • kkBasisE γMinus γPlus ΘMinus ΘPlus
      = (Real.cos γMinus • kkBasisE γMinus γPlus ΘMinus ΘPlus +
          Real.sin γMinus • kkBasisF γMinus γPlus ΘMinus ΘPlus) -
        (Real.cos γMinus • (-kkBasisE γMinus γPlus ΘMinus ΘPlus) +
          Real.sin γMinus • kkBasisF γMinus γPlus ΘMinus ΘPlus) := by module
    _ = ΘMinus - ΘMinus := by rw [h1, heq]
    _ = 0 := sub_self ΘMinus
  rcases smul_eq_zero.mp hzero with hc | he0
  · exact hcos (by linarith)
  · have hn := norm_kkBasisE hMinus hPlus hβ hdot; rw [he0, norm_zero] at hn; exact zero_ne_one hn

theorem paramTheta_canonWeights_eq {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} {γMinus γPlus : ℝ}
    (hMinus : ΘMinus ∈ sphere 0 1) (hPlus : ΘPlus ∈ sphere 0 1)
    (hβ : γPlus - γMinus ∈ Ioo 0 Real.pi) (hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus))
    (γ : ℝ) : paramTheta ΘMinus ΘPlus (canonWeightMinus γPlus) (canonWeightPlus γMinus) γ =
      Real.cos γ • kkBasisE γMinus γPlus ΘMinus ΘPlus +
        Real.sin γ • kkBasisF γMinus γPlus ΘMinus ΘPlus := by
  rw [paramTheta_apply, paramNorm_canonWeights_eq_sin hMinus hPlus hβ hdot γ, lin_comb_kkBasis]
  simp only [canonWeightMinus_apply, canonWeightPlus_apply]
  rw [show Real.cos γ * Real.sin γPlus - Real.sin γ * Real.cos γPlus = Real.sin (γPlus - γ) by
      rw [Real.sin_sub]; ring,
    show Real.sin γ * Real.cos γMinus - Real.cos γ * Real.sin γMinus = Real.sin (γ - γMinus) by
      rw [Real.sin_sub]]

theorem cos_smul_add_sin_smul_eq_tan {e f : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos γ • e + Real.sin γ • f =
      (1 + Real.tan γ ^ 2) ^ (-(1 / 2 : ℝ)) • (e + Real.tan γ • f) := by
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo hγ
  have htan_sq : 1 + Real.tan γ ^ 2 = (Real.cos γ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']; linarith [Real.sin_sq_add_cos_sq γ]
  have hrpow : (1 + Real.tan γ ^ 2) ^ (-(1 / 2 : ℝ)) = Real.cos γ := by
    rw [htan_sq, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos.le]
  rw [hrpow, smul_add, smul_smul, Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']

/-- Trigonometric speed formula `\re{fin3}`. -/
theorem deltaRH_speed_angle {e f ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ γMinus γPlus γσ : ℝ} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (hM : ΘMinus = Real.cos γMinus • e + Real.sin γMinus • f)
    (hP : ΘPlus = Real.cos γPlus • e + Real.sin γPlus • f)
    (hσ : Θσ = Real.cos γσ • e + Real.sin γσ • f) (hγ1 : γMinus < γσ) (hγ2 : γσ < γPlus)
    (hβ : γPlus - γMinus < Real.pi) (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus) :
    ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * Real.sin γσ -
        (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus) * Real.cos γσ) ≠ 0 ∧
      s = ((φMinus * rMinus * Real.cos γMinus - φPlus * rPlus * Real.cos γPlus) * Real.sin γσ -
            (φMinus * rMinus * Real.sin γMinus - φPlus * rPlus * Real.sin γPlus) * Real.cos γσ) /
          ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * Real.sin γσ -
            (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus) * Real.cos γσ) := by
  let ΘσPerp : EuclideanSpace ℝ (Fin n) := Real.sin γσ • e + (-Real.cos γσ) • f
  have horth : ⟪ΘσPerp, Θσ⟫ = 0 := by rw [hσ]; rw [inner_basis_comb he hf hef]; ring
  have hqM : ⟪ΘσPerp, ΘMinus⟫ = Real.sin (γσ - γMinus) := by
    rw [hM]; rw [inner_basis_comb he hf hef, Real.sin_sub]; ring
  have hqP : ⟪ΘσPerp, ΘPlus⟫ = Real.sin (γσ - γPlus) := by
    rw [hP]; rw [inner_basis_comb he hf hef, Real.sin_sub]; ring
  have hqM_pos : 0 < ⟪ΘσPerp, ΘMinus⟫ := by
    rw [hqM]; exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hγ1) (by linarith)
  have hqP_neg : ⟪ΘσPerp, ΘPlus⟫ < 0 := by
    rw [hqP, show γσ - γPlus = -(γPlus - γσ) by ring, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hγ2) (by linarith)
  have hden_pos : 0 < ⟪ΘσPerp, ΘMinus⟫ * rMinus - ⟪ΘσPerp, ΘPlus⟫ * rPlus := by
    nlinarith [mul_pos hqM_pos hrMinus, mul_neg_of_neg_of_pos hqP_neg hrPlus]
  have hs := deltaRH_speed_of_orth (deltaRH_orth_eq hful horth) hden_pos.ne'
  have hden_id : ⟪ΘσPerp, ΘMinus⟫ * rMinus - ⟪ΘσPerp, ΘPlus⟫ * rPlus =
      (rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * Real.sin γσ -
        (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus) * Real.cos γσ := by
    rw [hqM, hqP, Real.sin_sub, Real.sin_sub]; ring
  have hnum_id : φMinus * ⟪ΘσPerp, ΘMinus⟫ * rMinus - φPlus * ⟪ΘσPerp, ΘPlus⟫ * rPlus =
      (φMinus * rMinus * Real.cos γMinus - φPlus * rPlus * Real.cos γPlus) * Real.sin γσ -
        (φMinus * rMinus * Real.sin γMinus - φPlus * rPlus * Real.sin γPlus) * Real.cos γσ := by
    rw [hqM, hqP, Real.sin_sub, Real.sin_sub]; ring
  exact ⟨hden_id ▸ hden_pos.ne', by rw [hs, hden_id, hnum_id]⟩

/-- Tangent speed formula `\re{fin4}` when `γσ ∈ (-π/2, π/2)`. -/
theorem deltaRH_speed_tan {e f ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ γMinus γPlus γσ : ℝ} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (hM : ΘMinus = Real.cos γMinus • e + Real.sin γMinus • f)
    (hP : ΘPlus = Real.cos γPlus • e + Real.sin γPlus • f)
    (hσ : Θσ = Real.cos γσ • e + Real.sin γσ • f) (hγ1 : γMinus < γσ) (hγ2 : γσ < γPlus)
    (hβ : γPlus - γMinus < Real.pi) (hγσ : γσ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus) :
    ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * Real.tan γσ -
        (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus)) ≠ 0 ∧
      s = ((φMinus * rMinus * Real.cos γMinus - φPlus * rPlus * Real.cos γPlus) * Real.tan γσ -
            (φMinus * rMinus * Real.sin γMinus - φPlus * rPlus * Real.sin γPlus)) /
          ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * Real.tan γσ -
            (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus)) := by
  obtain ⟨hden, hs⟩ := deltaRH_speed_angle he hf hef hM hP hσ hγ1 hγ2 hβ hrMinus hrPlus hful
  have hcos : 0 < Real.cos γσ := Real.cos_pos_of_mem_Ioo hγσ
  have hden' : ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * Real.tan γσ -
      (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus)) ≠ 0 := by
    intro h0; apply hden
    have hm := congrArg (· * Real.cos γσ) h0
    rwa [sub_mul, mul_assoc, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne', zero_mul] at hm
  exact ⟨hden', by rw [hs, Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']⟩

/-- Projective tangent ratio `τ_{kj}(Θ) = Θ_k / Θ_j` (`\re{stij1}`, `\re{taubit}`). -/
def projTan (Θ : EuclideanSpace ℝ (Fin n)) (k j : Fin n) : ℝ := Θ k / Θ j
theorem projTan_def (Θ : EuclideanSpace ℝ (Fin n)) (k j : Fin n) :
    projTan Θ k j = Θ k / Θ j := rfl
@[simp, grind =] theorem projTan_apply (Θ : EuclideanSpace ℝ (Fin n)) (k j : Fin n) :
    projTan Θ k j = Θ k / Θ j := rfl

theorem projTan_self {Θ : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hj : Θ j ≠ 0) :
    projTan Θ j j = 1 := div_self hj

/-- Projective reconstruction `\re{tautau}`: `u k = u j * projTan Θσ k j` when `u = rσ • Θσ`. -/
theorem eq_smul_projTan {u Θσ : EuclideanSpace ℝ (Fin n)} {rσ : ℝ} {j : Fin n}
    (hu : u = rσ • Θσ) (hj : Θσ j ≠ 0) (k : Fin n) : u k = u j * projTan Θσ k j := by
  rw [hu]; simp only [PiLp.smul_apply, smul_eq_mul, projTan_apply]; field_simp [hj]

theorem deltaRH_coord_eq_jump {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ : ℝ}
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus)
    (k : Fin n) : ρ * Θσ k =
      (φMinus * (rMinus • ΘMinus) k - φPlus * (rPlus • ΘPlus) k) -
        s * ((rMinus • ΘMinus) k - (rPlus • ΘPlus) k) := by
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hful
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢; rw [hk]; ring

/-- Projective equations `\re{taubit}` and `\re{fultau}`. -/
theorem deltaRH_projTan_eq {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ : ℝ} {j : Fin n}
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus)
    (hρ : ρ ≠ 0) (hj : Θσ j ≠ 0) :
    let uMinus := rMinus • ΘMinus; let uPlus := rPlus • ΘPlus
    (φMinus * uMinus j - φPlus * uPlus j) - s * (uMinus j - uPlus j) ≠ 0 ∧
      (∀ k : Fin n, projTan Θσ k j =
        ((φMinus * uMinus k - φPlus * uPlus k) - s * (uMinus k - uPlus k)) /
          ((φMinus * uMinus j - φPlus * uPlus j) - s * (uMinus j - uPlus j))) ∧
      (∀ k : Fin n, (ρ • Θσ) k =
        ((φMinus * uMinus j - φPlus * uPlus j) - s * (uMinus j - uPlus j)) * projTan Θσ k j) := by
  dsimp only; have hcj := (deltaRH_coord_eq_jump hful j).symm
  refine ⟨hcj ▸ mul_ne_zero hρ hj, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hck := (deltaRH_coord_eq_jump hful k).symm
    rw [hcj, hck, projTan_apply]; field_simp [hρ, hj]
  · rw [hcj, projTan_apply]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hj]

/-- Projective speed formula `\re{stij1}`. -/
theorem deltaRH_speed_projTan {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus s ρ : ℝ} {i j : Fin n}
    (hful : ρ • Θσ = ((s - φPlus) * rPlus) • ΘPlus + ((φMinus - s) * rMinus) • ΘMinus)
    (hρ : ρ ≠ 0) (hj : Θσ j ≠ 0)
    (hden : ((rMinus * ΘMinus j - rPlus * ΘPlus j) * projTan Θσ i j -
      (rMinus * ΘMinus i - rPlus * ΘPlus i)) ≠ 0) :
    s = ((φMinus * rMinus * ΘMinus j - φPlus * rPlus * ΘPlus j) * projTan Θσ i j -
          (φMinus * rMinus * ΘMinus i - φPlus * rPlus * ΘPlus i)) /
        ((rMinus * ΘMinus j - rPlus * ΘPlus j) * projTan Θσ i j -
          (rMinus * ΘMinus i - rPlus * ΘPlus i)) := by
  obtain ⟨hdenj, htau, _⟩ := deltaRH_projTan_eq hful hρ hj
  have hti := htau i; dsimp only at hti hdenj
  simp only [PiLp.smul_apply, smul_eq_mul] at hti hdenj
  have hcross : projTan Θσ i j * ((φMinus * (rMinus * ΘMinus j) - φPlus * (rPlus * ΘPlus j)) -
      s * (rMinus * ΘMinus j - rPlus * ΘPlus j)) =
      (φMinus * (rMinus * ΘMinus i) - φPlus * (rPlus * ΘPlus i)) -
        s * (rMinus * ΘMinus i - rPlus * ΘPlus i) := by rw [hti, div_mul_cancel₀ _ hdenj]
  rw [eq_div_iff hden]; linarith [hcross]

end OrthonormalBasisAndTangent

section LinearCase

variable {n : ℕ}

/-- Explicit admissible shock speed `\re{lins}` for `φ(u) = u_i / u_j`. -/
def linearSpeedRoot (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  (uPlus i * √|uMinus j| + uMinus i * √|uPlus j|) /
    (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|)
theorem linearSpeedRoot_def (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    linearSpeedRoot uMinus uPlus i j = (uPlus i * √|uMinus j| + uMinus i * √|uPlus j|) /
      (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|) := rfl
@[simp, grind =] theorem linearSpeedRoot_apply (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : linearSpeedRoot uMinus uPlus i j =
      (uPlus i * √|uMinus j| + uMinus i * √|uPlus j|) /
        (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|) := rfl

/-- Explicit coordinate weight `ς_j(u_k)` (`\re{wherelin}`). -/
def linearWedgeCoord (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (j k : Fin n) : ℝ :=
  (uPlus k * √|uMinus j| + uMinus k * √|uPlus j|) /
    (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|)
theorem linearWedgeCoord_def (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    linearWedgeCoord uMinus uPlus j k = (uPlus k * √|uMinus j| + uMinus k * √|uPlus j|) /
      (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|) := rfl
@[simp, grind =] theorem linearWedgeCoord_apply (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    (j k : Fin n) : linearWedgeCoord uMinus uPlus j k =
      (uPlus k * √|uMinus j| + uMinus k * √|uPlus j|) /
        (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|) := rfl

theorem linearWedgeCoord_eq_linearSpeedRoot (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : linearWedgeCoord uMinus uPlus j i = linearSpeedRoot uMinus uPlus i j := rfl

private lemma sign_mul_sqrt_abs_sq_of_mul_pos {x y : ℝ} (h : 0 < x * y) :
    Real.sign x ≠ 0 ∧ x = Real.sign x * √|x| ^ 2 ∧ y = Real.sign x * √|y| ^ 2 := by
  rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [Real.sign_of_pos hx, Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y),
      abs_of_pos hx, abs_of_pos hy]
    exact ⟨one_ne_zero, (one_mul x).symm, (one_mul y).symm⟩
  · rw [Real.sign_of_neg hx, Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y),
      abs_of_neg hx, abs_of_neg hy]
    exact ⟨neg_ne_zero.mpr one_ne_zero, by ring, by ring⟩

private lemma denom_sign_identity {x y : ℝ} (h : 0 < x * y) :
    y * √|x| + x * √|y| = Real.sign x * √|x| * √|y| * (√|x| + √|y|) := by
  obtain ⟨_, hx, hy⟩ := sign_mul_sqrt_abs_sq_of_mul_pos h
  calc y * √|x| + x * √|y|
      = Real.sign x * √|y| ^ 2 * √|x| + Real.sign x * √|x| ^ 2 * √|y| := by rw [← hx, ← hy]
    _ = _ := by ring

private lemma scalar_root_eq {a b x y ε s₁ s₂ : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hden1 : y * s₁ + x * s₂ ≠ 0) (hden2 : s₁ + s₂ ≠ 0)
    (hx : x = ε * s₁ ^ 2) (hy : y = ε * s₂ ^ 2) :
    (b * s₁ + a * s₂) / (y * s₁ + x * s₂) = ((a / x) * s₁ + (b / y) * s₂) / (s₁ + s₂) := by
  rw [div_eq_div_iff hden1 hden2]; field_simp [hx0, hy0]; rw [hx, hy]; ring

private lemma scalar_sgn_deficit {a b x y ε s₁ s₂ : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hden2 : s₁ + s₂ ≠ 0) (hx : x = ε * s₁ ^ 2) (hy : y = ε * s₂ ^ 2) :
    ε * (a / x - b / y) * (s₁ * s₂) =
      x * ((a / x - b / y) / (s₁ + s₂) * s₂) + y * ((a / x - b / y) / (s₁ + s₂) * s₁) := by
  field_simp [hx0, hy0, hden2]; rw [hx, hy]; ring

private lemma sqrt_abs_pos {x y : ℝ} (h : 0 < x * y) : 0 < √|x| ∧ 0 < √|y| :=
  ⟨Real.sqrt_pos.mpr (abs_pos.mpr (left_ne_zero_of_mul h.ne')),
    Real.sqrt_pos.mpr (abs_pos.mpr (right_ne_zero_of_mul h.ne'))⟩

theorem linearCaseDenom_ne_zero {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hprod : 0 < uMinus j * uPlus j) : uPlus j * √|uMinus j| + uMinus j * √|uPlus j| ≠ 0 := by
  obtain ⟨hε, _, _⟩ := sign_mul_sqrt_abs_sq_of_mul_pos hprod
  obtain ⟨hsM, hsP⟩ := sqrt_abs_pos hprod
  rw [denom_sign_identity hprod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hε hsM.ne') hsP.ne') (add_pos hsM hsP).ne'

theorem linearWedgeCoord_self {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hprod : 0 < uMinus j * uPlus j) : linearWedgeCoord uMinus uPlus j j = 1 :=
  div_self (linearCaseDenom_ne_zero hprod)

theorem linearSpeedDenom_ne_zero {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {i j : Fin n} {s : ℝ}
    (hprod : 0 < uMinus j * uPlus j) (hs1 : uPlus i / uPlus j < s)
    (hs2 : s < uMinus i / uMinus j) : (uMinus i - uPlus i) - s * (uMinus j - uPlus j) ≠ 0 := by
  rw [show (uMinus i - uPlus i) - s * (uMinus j - uPlus j) =
      uMinus j * (uMinus i / uMinus j - s) + uPlus j * (s - uPlus i / uPlus j) by
    field_simp [left_ne_zero_of_mul hprod.ne', right_ne_zero_of_mul hprod.ne']; ring]
  rcases mul_pos_iff.mp hprod with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · exact (add_pos (mul_pos hm (sub_pos.mpr hs2)) (mul_pos hp (sub_pos.mpr hs1))).ne'
  · exact (add_neg (mul_neg_of_neg_of_pos hm (sub_pos.mpr hs2))
      (mul_neg_of_neg_of_pos hp (sub_pos.mpr hs1))).ne

/-- Equivalence between `\re{lin}` and `\re{quad2}`. -/
theorem linearSpeed_eq_iff_quad {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {i j : Fin n} {s : ℝ}
    (hprod : 0 < uMinus j * uPlus j)
    (hs1 : uPlus i / uPlus j < s) (hs2 : s < uMinus i / uMinus j) :
    s = ((uMinus i ^ 2 / uMinus j - uPlus i ^ 2 / uPlus j) - s * (uMinus i - uPlus i)) /
          ((uMinus i - uPlus i) - s * (uMinus j - uPlus j)) ↔
      uMinus j * (uMinus i / uMinus j - s) ^ 2 = uPlus j * (s - uPlus i / uPlus j) ^ 2 := by
  have hm_ne := left_ne_zero_of_mul hprod.ne'; have hp_ne := right_ne_zero_of_mul hprod.ne'
  rw [eq_div_iff (linearSpeedDenom_ne_zero hprod hs1 hs2),
    show (s * ((uMinus i - uPlus i) - s * (uMinus j - uPlus j)) =
        (uMinus i ^ 2 / uMinus j - uPlus i ^ 2 / uPlus j) - s * (uMinus i - uPlus i)) ↔
      (uMinus i ^ 2 / uMinus j - 2 * s * uMinus i + s ^ 2 * uMinus j =
        uPlus i ^ 2 / uPlus j - 2 * s * uPlus i + s ^ 2 * uPlus j) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    show uMinus i ^ 2 / uMinus j - 2 * s * uMinus i + s ^ 2 * uMinus j =
        uMinus j * (uMinus i / uMinus j - s) ^ 2 by field_simp [hm_ne]; ring,
    show uPlus i ^ 2 / uPlus j - 2 * s * uPlus i + s ^ 2 * uPlus j =
        uPlus j * (s - uPlus i / uPlus j) ^ 2 by field_simp [hp_ne]; ring]

theorem linearSpeedRoot_eq_weighted {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hprod : 0 < uMinus j * uPlus j) : linearSpeedRoot uMinus uPlus i j =
      ((uMinus i / uMinus j) * √|uMinus j| + (uPlus i / uPlus j) * √|uPlus j|) /
        (√|uMinus j| + √|uPlus j|) := by
  obtain ⟨hsM, hsP⟩ := sqrt_abs_pos hprod
  obtain ⟨_, hx, hy⟩ := sign_mul_sqrt_abs_sq_of_mul_pos hprod
  exact scalar_root_eq (left_ne_zero_of_mul hprod.ne') (right_ne_zero_of_mul hprod.ne')
    (linearCaseDenom_ne_zero hprod) (add_pos hsM hsP).ne' hx hy

/-- Admissibility `(u_i / u_j)_+ < linearSpeedRoot < (u_i / u_j)_-`. -/
theorem linearSpeedRoot_admissible {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hprod : 0 < uMinus j * uPlus j) (hφ : uPlus i / uPlus j < uMinus i / uMinus j) :
    uPlus i / uPlus j < linearSpeedRoot uMinus uPlus i j ∧
      linearSpeedRoot uMinus uPlus i j < uMinus i / uMinus j := by
  obtain ⟨hsM, hsP⟩ := sqrt_abs_pos hprod
  have hden : 0 < √|uMinus j| + √|uPlus j| := add_pos hsM hsP
  rw [linearSpeedRoot_eq_weighted hprod, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> nlinarith

/-- Explicit root `\re{lins}` satisfies `\re{quad2}`. -/
theorem linearSpeedRoot_satisfies_quad {uMinus uPlus : EuclideanSpace ℝ (Fin n)} (i j : Fin n)
    (hprod : 0 < uMinus j * uPlus j) :
    uMinus j * (uMinus i / uMinus j - linearSpeedRoot uMinus uPlus i j) ^ 2 =
      uPlus j * (linearSpeedRoot uMinus uPlus i j - uPlus i / uPlus j) ^ 2 := by
  obtain ⟨hsM, hsP⟩ := sqrt_abs_pos hprod
  have hden : √|uMinus j| + √|uPlus j| ≠ 0 := (add_pos hsM hsP).ne'
  obtain ⟨_, hx, hy⟩ := sign_mul_sqrt_abs_sq_of_mul_pos hprod
  have hbal : uMinus j * √|uPlus j| ^ 2 = uPlus j * √|uMinus j| ^ 2 := by
    calc uMinus j * √|uPlus j| ^ 2
        = Real.sign (uMinus j) * √|uMinus j| ^ 2 * √|uPlus j| ^ 2 := by rw [← hx]
      _ = _ := by rw [mul_right_comm, ← hy]
  rw [linearSpeedRoot_eq_weighted hprod,
    show uMinus i / uMinus j - ((uMinus i / uMinus j) * √|uMinus j| +
        (uPlus i / uPlus j) * √|uPlus j|) / (√|uMinus j| + √|uPlus j|) =
      (uMinus i / uMinus j - uPlus i / uPlus j) * √|uPlus j| / (√|uMinus j| + √|uPlus j|) by
      field_simp [hden]; ring,
    show ((uMinus i / uMinus j) * √|uMinus j| + (uPlus i / uPlus j) * √|uPlus j|) /
        (√|uMinus j| + √|uPlus j|) - uPlus i / uPlus j =
      (uMinus i / uMinus j - uPlus i / uPlus j) * √|uMinus j| / (√|uMinus j| + √|uPlus j|) by
      field_simp [hden]; ring,
    div_pow, div_pow, mul_pow, mul_pow]
  field_simp [hden]; rw [mul_right_comm (uMinus j), hbal]; ring

/-- Uniqueness of the admissible root of `\re{quad2}` in `((u_i/u_j)_+, (u_i/u_j)_-)`. -/
theorem existsUnique_linearSpeed_quad {uMinus uPlus : EuclideanSpace ℝ (Fin n)} (i j : Fin n)
    (hprod : 0 < uMinus j * uPlus j) (hφ : uPlus i / uPlus j < uMinus i / uMinus j) :
    ∃! s ∈ Ioo (uPlus i / uPlus j) (uMinus i / uMinus j),
      uMinus j * (uMinus i / uMinus j - s) ^ 2 = uPlus j * (s - uPlus i / uPlus j) ^ 2 := by
  refine ⟨linearSpeedRoot uMinus uPlus i j,
    ⟨linearSpeedRoot_admissible hprod hφ, linearSpeedRoot_satisfies_quad i j hprod⟩, ?_⟩
  rintro s ⟨⟨hs1, hs2⟩, hquad⟩
  have habs : |uMinus j| * (uMinus i / uMinus j - s) ^ 2 =
      |uPlus j| * (s - uPlus i / uPlus j) ^ 2 := by
    rcases mul_pos_iff.mp hprod with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · rwa [abs_of_pos hm, abs_of_pos hp]
    · rw [abs_of_neg hm, abs_of_neg hp]; linarith
  have hsq : (√|uMinus j| * (uMinus i / uMinus j - s)) ^ 2 =
      (√|uPlus j| * (s - uPlus i / uPlus j)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _), habs]
  obtain ⟨hsM, hsP⟩ := sqrt_abs_pos hprod
  have heq : √|uMinus j| * (uMinus i / uMinus j - s) = √|uPlus j| * (s - uPlus i / uPlus j) := by
    nlinarith [mul_pos hsM (sub_pos.mpr hs2), mul_pos hsP (sub_pos.mpr hs1)]
  rw [linearSpeedRoot_eq_weighted hprod, eq_div_iff (add_pos hsM hsP).ne']; linarith

/-- Linear-case formulas `\re{taulin}`, `\re{bitlin}`, `\re{lin}`, and `\re{wherelin}`. -/
theorem deltaRH_linear_formulas {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus ρ : ℝ} {i j : Fin n}
    (hprod : 0 < (rMinus • ΘMinus) j * (rPlus • ΘPlus) j)
    (hφ : (rPlus • ΘPlus) i / (rPlus • ΘPlus) j < (rMinus • ΘMinus) i / (rMinus • ΘMinus) j)
    (hρ : ρ ≠ 0) (hj : Θσ j ≠ 0)
    (hs1 : (rPlus • ΘPlus) i / (rPlus • ΘPlus) j < projTan Θσ i j)
    (hs2 : projTan Θσ i j < (rMinus • ΘMinus) i / (rMinus • ΘMinus) j)
    (hful : ρ • Θσ =
      ((projTan Θσ i j - (rPlus • ΘPlus) i / (rPlus • ΘPlus) j) * rPlus) • ΘPlus +
        (((rMinus • ΘMinus) i / (rMinus • ΘMinus) j - projTan Θσ i j) * rMinus) • ΘMinus) :
    let uMinus := rMinus • ΘMinus; let uPlus := rPlus • ΘPlus; let s := projTan Θσ i j
    s = linearSpeedRoot uMinus uPlus i j ∧
      (∀ k : Fin n, projTan Θσ k j =
        ((uMinus i * uMinus k / uMinus j - uPlus i * uPlus k / uPlus j) -
            s * (uMinus k - uPlus k)) / ((uMinus i - uPlus i) - s * (uMinus j - uPlus j))) ∧
      (∀ k : Fin n, (ρ • Θσ) k = ((uMinus i - uPlus i) - s * (uMinus j - uPlus j)) *
        projTan Θσ k j) ∧
      (∀ k : Fin n, projTan Θσ k j = linearWedgeCoord uMinus uPlus j k) ∧
      (∀ k : Fin n, (ρ • Θσ) k = Real.sign (uMinus j) *
        (uMinus i / uMinus j - uPlus i / uPlus j) * √(uMinus j * uPlus j) *
          linearWedgeCoord uMinus uPlus j k) := by
  dsimp only; set uMinus := rMinus • ΘMinus; set uPlus := rPlus • ΘPlus; set s := projTan Θσ i j
  have hm_ne := left_ne_zero_of_mul hprod.ne'; have hp_ne := right_ne_zero_of_mul hprod.ne'
  obtain ⟨_, htau, hful_tau⟩ := deltaRH_projTan_eq hful hρ hj
  have hden_eq : (uMinus i / uMinus j * uMinus j - uPlus i / uPlus j * uPlus j) -
      s * (uMinus j - uPlus j) = (uMinus i - uPlus i) - s * (uMinus j - uPlus j) := by
    rw [div_mul_cancel₀ _ hm_ne, div_mul_cancel₀ _ hp_ne]
  have htau' : ∀ k : Fin n, projTan Θσ k j =
      ((uMinus i * uMinus k / uMinus j - uPlus i * uPlus k / uPlus j) -
          s * (uMinus k - uPlus k)) /
        ((uMinus i - uPlus i) - s * (uMinus j - uPlus j)) := fun k ↦ by
    have hk := htau k; dsimp only at hk
    rwa [hden_eq, show uMinus i / uMinus j * uMinus k - uPlus i / uPlus j * uPlus k -
        s * (uMinus k - uPlus k) = uMinus i * uMinus k / uMinus j - uPlus i * uPlus k / uPlus j -
        s * (uMinus k - uPlus k) by ring] at hk
  have hful_tau' : ∀ k : Fin n, (ρ • Θσ) k =
      ((uMinus i - uPlus i) - s * (uMinus j - uPlus j)) * projTan Θσ k j := fun k ↦ by
    have hf := hful_tau k; dsimp only at hf
    change (ρ • Θσ) k = ((uMinus i / uMinus j * uMinus j - uPlus i / uPlus j * uPlus j) -
      s * (uMinus j - uPlus j)) * projTan Θσ k j at hf
    rwa [hden_eq] at hf
  have hlin_s : s = ((uMinus i ^ 2 / uMinus j - uPlus i ^ 2 / uPlus j) -
      s * (uMinus i - uPlus i)) / ((uMinus i - uPlus i) - s * (uMinus j - uPlus j)) := by
    simpa only [pow_two] using htau' i
  obtain ⟨s₀, _, hs₀_uniq⟩ := existsUnique_linearSpeed_quad i j hprod hφ
  have hs_root : s = linearSpeedRoot uMinus uPlus i j :=
    (hs₀_uniq s ⟨⟨hs1, hs2⟩, (linearSpeed_eq_iff_quad hprod hs1 hs2).mp hlin_s⟩).trans
      (hs₀_uniq _ ⟨linearSpeedRoot_admissible hprod hφ,
        linearSpeedRoot_satisfies_quad i j hprod⟩).symm
  obtain ⟨hsM, hsP⟩ := sqrt_abs_pos hprod
  have hden_rt : √|uMinus j| + √|uPlus j| ≠ 0 := (add_pos hsM hsP).ne'
  set c := (uMinus i / uMinus j - uPlus i / uPlus j) / (√|uMinus j| + √|uPlus j|)
  have hc_ne : c ≠ 0 := div_ne_zero (sub_pos.mpr hφ).ne' hden_rt
  have hsm_minus : uMinus i / uMinus j - s = c * √|uPlus j| := by
    rw [hs_root, linearSpeedRoot_eq_weighted hprod]; dsimp [c]; field_simp [hden_rt]; ring
  have hsm_plus : s - uPlus i / uPlus j = c * √|uMinus j| := by
    rw [hs_root, linearSpeedRoot_eq_weighted hprod]; dsimp [c]; field_simp [hden_rt]; ring
  have hsqrt_prod : √|uMinus j| * √|uPlus j| = √(uMinus j * uPlus j) := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, abs_of_pos hprod]
  obtain ⟨_, hx, hy⟩ := sign_mul_sqrt_abs_sq_of_mul_pos hprod
  have hsgn : Real.sign (uMinus j) * (uMinus i / uMinus j - uPlus i / uPlus j) *
      √(uMinus j * uPlus j) = (uMinus i - uPlus i) - s * (uMinus j - uPlus j) := by
    rw [show (uMinus i - uPlus i) - s * (uMinus j - uPlus j) =
        uMinus j * (uMinus i / uMinus j - s) + uPlus j * (s - uPlus i / uPlus j) by
      field_simp [hm_ne, hp_ne]; ring, hsm_minus, hsm_plus, ← hsqrt_prod]
    exact scalar_sgn_deficit hm_ne hp_ne hden_rt hx hy
  have hwedge : ∀ k : Fin n, projTan Θσ k j = linearWedgeCoord uMinus uPlus j k := fun k ↦ by
    rw [htau' k, show (uMinus i * uMinus k / uMinus j - uPlus i * uPlus k / uPlus j) -
        s * (uMinus k - uPlus k) = (uMinus i / uMinus j - s) * uMinus k +
        (s - uPlus i / uPlus j) * uPlus k by ring,
      show (uMinus i - uPlus i) - s * (uMinus j - uPlus j) =
        (uMinus i / uMinus j - s) * uMinus j + (s - uPlus i / uPlus j) * uPlus j by
        field_simp [hm_ne, hp_ne]; ring,
      hsm_minus, hsm_plus, show (c * √|uPlus j|) * uMinus k + (c * √|uMinus j|) * uPlus k =
        c * (uPlus k * √|uMinus j| + uMinus k * √|uPlus j|) by ring,
      show (c * √|uPlus j|) * uMinus j + (c * √|uMinus j|) * uPlus j =
        c * (uPlus j * √|uMinus j| + uMinus j * √|uPlus j|) by ring,
      mul_div_mul_left _ _ hc_ne, linearWedgeCoord_apply]
  exact ⟨hs_root, htau', hful_tau', hwedge, fun k ↦ by rw [hful_tau' k, hsgn, hwedge k]⟩

end LinearCase

section Witness

private lemma norm_two_vec (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_two]

private lemma inv_sqrt_smul_mem_sphere {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    (√(a ^ 2 + b ^ 2))⁻¹ • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, norm_two_vec,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hab)), inv_mul_cancel₀ (Real.sqrt_pos.mpr hab).ne']

/-- Concrete non-degenerate `n = 2` witness (`uMinus = !₂[2, 1]`, `uPlus = !₂[1, 4]`,
`s = 5 / 6`) verifying admissibility, `\re{quad2}`, `\re{lins}`, and `\re{ful}`/`\re{fix}`. -/
theorem witnessTwoLin_properties :
    let uMinus : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let uPlus : EuclideanSpace ℝ (Fin 2) := !₂[1, 4]
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 0 / u 1
    let ΘMinus : EuclideanSpace ℝ (Fin 2) := ‖uMinus‖⁻¹ • uMinus
    let ΘPlus : EuclideanSpace ℝ (Fin 2) := ‖uPlus‖⁻¹ • uPlus
    let Θσ : EuclideanSpace ℝ (Fin 2) := (√61)⁻¹ • !₂[5, 6]
    0 < uMinus 1 * uPlus 1 ∧ uPlus 0 / uPlus 1 < uMinus 0 / uMinus 1 ∧
      linearSpeedRoot uMinus uPlus 0 1 = 5 / 6 ∧
      uMinus 1 * (uMinus 0 / uMinus 1 - 5 / 6) ^ 2 =
        uPlus 1 * (5 / 6 - uPlus 0 / uPlus 1) ^ 2 ∧
      ΘMinus ∈ sphere 0 1 ∧ ΘPlus ∈ sphere 0 1 ∧ Θσ ∈ sphere 0 1 ∧
      |⟪ΘMinus, ΘPlus⟫| < 1 ∧ kkFixedPointMap φ ΘMinus ΘPlus ‖uMinus‖ ‖uPlus‖ Θσ = Θσ := by
  dsimp only
  set uMinus : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  set uPlus : EuclideanSpace ℝ (Fin 2) := !₂[1, 4]
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 0 / u 1
  set ΘMinus : EuclideanSpace ℝ (Fin 2) := ‖uMinus‖⁻¹ • uMinus
  set ΘPlus : EuclideanSpace ℝ (Fin 2) := ‖uPlus‖⁻¹ • uPlus
  set Θσ : EuclideanSpace ℝ (Fin 2) := (√61)⁻¹ • !₂[5, 6]
  have huM : ‖uMinus‖ = √5 := by rw [norm_two_vec]; norm_num
  have huP : ‖uPlus‖ = √17 := by rw [norm_two_vec]; norm_num
  have hΘM : ΘMinus ∈ sphere 0 1 := by
    simpa [ΘMinus, uMinus, huM, show (5 : ℝ) = 2 ^ 2 + 1 ^ 2 by norm_num] using
      inv_sqrt_smul_mem_sphere (a := 2) (b := 1) (by norm_num)
  have hΘP : ΘPlus ∈ sphere 0 1 := by
    simpa [ΘPlus, uPlus, huP, show (17 : ℝ) = 1 ^ 2 + 4 ^ 2 by norm_num] using
      inv_sqrt_smul_mem_sphere (a := 1) (b := 4) (by norm_num)
  have hΘσ : Θσ ∈ sphere 0 1 := by
    simpa [Θσ, show (61 : ℝ) = 5 ^ 2 + 6 ^ 2 by norm_num] using
      inv_sqrt_smul_mem_sphere (a := 5) (b := 6) (by norm_num)
  have hs5 : √5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs17 : √17 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs61 : √61 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdot : |⟪ΘMinus, ΘPlus⟫| < 1 := by
    rw [abs_inner_lt_one_iff_ne_and_ne_neg hΘM hΘP]
    constructor <;> intro h <;>
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h <;>
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h <;>
      simp only [ΘMinus, ΘPlus, uMinus, uPlus, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        huM, huP, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    · exact absurd (mul_left_cancel₀ (inv_ne_zero hs5) (by linarith : (√5)⁻¹ * 8 = (√5)⁻¹ * 1))
        (by norm_num)
    · exact absurd (mul_left_cancel₀ (inv_ne_zero hs5)
        (by linarith : (√5)⁻¹ * (-8) = (√5)⁻¹ * 1)) (by norm_num)
  have hφM : φ ΘMinus = 2 := by simp [φ, ΘMinus, huM, uMinus]; field_simp [hs5]
  have hφP : φ ΘPlus = 1 / 4 := by simp [φ, ΘPlus, huP, uPlus]; field_simp [hs17]
  have hφσ : φ Θσ = 5 / 6 := by simp [φ, Θσ]; field_simp [hs61]
  have hful : (7 / 12 * √61) • Θσ =
      ((φ Θσ - φ ΘPlus) * ‖uPlus‖) • ΘPlus + ((φ ΘMinus - φ Θσ) * ‖uMinus‖) • ΘMinus := by
    rw [hφσ, hφP, hφM]; ext k; fin_cases k <;>
      simp [Θσ, ΘPlus, ΘMinus, uPlus, uMinus, huP, huM] <;> field_simp [hs5, hs17, hs61] <;> ring
  refine ⟨by norm_num [uMinus, uPlus], by norm_num [uMinus, uPlus], ?_,
    by norm_num [uMinus, uPlus], hΘM, hΘP, hΘσ, hdot, ?_⟩
  · rw [linearSpeedRoot_apply]; norm_num [uMinus, uPlus]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [kkFixedPointMap_eq_iff_deltaRH hΘM hΘP hΘσ hdot
      (huM ▸ Real.sqrt_pos.mpr (by norm_num)) (huP ▸ Real.sqrt_pos.mpr (by norm_num))
      (by rw [hφP, hφM]; norm_num)]
    exact ⟨7 / 12 * √61, by positivity, hful⟩

end Witness

end Papers.arxiv_2607_28860
