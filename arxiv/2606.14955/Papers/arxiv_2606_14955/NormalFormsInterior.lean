module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14955.NormalFormsBoundary
public import Papers.arxiv_2606_14955.SaddleNode

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interior Saddle-Node Normal Form (Appendix A(iii)) and Proposition 5.6

This module completes Appendix A(iii) and **Proposition 5.6** of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- `IsPerkoSaddleNodeAtZero`: reduced center-manifold saddle-node predicate of Perko
  (`[Pe01, Theorem 1, Section 2.11]`, even leading jet order `m ≥ 2` with `ψ⁽ʲ⁾(0) = 0` for `j < m`
  and `ψ⁽ᵐ⁾(0) ≠ 0`), bridged from `Dynamics.IsSaddleNodeAtZero` (`m = 2`).
- **Appendix A(iii)**: Translated and diagonalized normal form Eqs. (A.7)--(A.9), quadratic jet
  identity `α_{2,0} = (a + b)² x₃⋆ (y₃⋆)² L''_{g⋆}(y₃⋆) / (2 ν₂³)` (`appendixA_eqE3`), and exact
  center-curve factorization `ψ_{E3}(x̄) = W(x̄) · L_{g⋆}(y(x̄))` proving one-sided flow
  `ψ_{E3}(x̄) > 0` on `𝓝[≠] 0` and `IsPerkoSaddleNodeAtZero ψ_{E3}` (`m ∈ {2, 4}`) unconditionally
  under strict concavity of `L_{g⋆}` on `(0, y_C]` (`appendixA_eqE3_general`).
- **Proposition 5.6 (`prop_sn`)**: Unified saddle-node characterization of `B` at `g = g₁`, `C` at
  `g = g₀`, and `E₃⋆` at `g = g⋆` under the exact standing hypotheses of `arXiv:2606.14955`.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Perko Saddle-Node Predicate (`[Pe01, Sec. 2.11]`) -/

/-- A scalar center-manifold reduced vector field `ψ : ℝ → ℝ` defines a **saddle-node point** at `0`
in the sense of Perko (`[Pe01, Theorem 1, Section 2.11]`) if there exists an even order `m ≥ 2`
such that `ψ` is `Cᵐ` at `0`, `iteratedDeriv j ψ 0 = 0` for all `j < m`, and
`iteratedDeriv m ψ 0 ≠ 0`. -/
@[expose] def IsPerkoSaddleNodeAtZero (ψ : ℝ → ℝ) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ContDiffAt ℝ m ψ 0 ∧
    (∀ j < m, iteratedDeriv j ψ 0 = 0) ∧ iteratedDeriv m ψ 0 ≠ 0

theorem isPerkoSaddleNodeAtZero_def (ψ : ℝ → ℝ) :
    IsPerkoSaddleNodeAtZero ψ =
      (∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ContDiffAt ℝ m ψ 0 ∧
        (∀ j < m, iteratedDeriv j ψ 0 = 0) ∧ iteratedDeriv m ψ 0 ≠ 0) :=
  rfl

theorem isPerkoSaddleNodeAtZero_iff {ψ : ℝ → ℝ} :
    IsPerkoSaddleNodeAtZero ψ ↔
      ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ContDiffAt ℝ m ψ 0 ∧
        (∀ j < m, iteratedDeriv j ψ 0 = 0) ∧ iteratedDeriv m ψ 0 ≠ 0 :=
  Iff.rfl

/-- Every quadratic saddle-node `Dynamics.IsSaddleNodeAtZero E ψ` (`m = 2`) is a Perko saddle-node
point at `0`. -/
theorem IsPerkoSaddleNodeAtZero.of_isSaddleNodeAtZero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : Submodule ℝ V} {ψ : ℝ → ℝ} (hsn : Dynamics.IsSaddleNodeAtZero E ψ) :
    IsPerkoSaddleNodeAtZero ψ := by
  rcases hsn with ⟨_, hψ_c2, hψ0, hψ1, hψ2⟩
  refine ⟨2, le_rfl, even_two, hψ_c2, ?_, hψ2⟩
  intro j hj
  interval_cases j
  · simpa [iteratedDeriv_zero] using hψ0
  · simpa [iteratedDeriv_one] using hψ1

/-! ### 2. Appendix A(iii): Normal Form at `E₃⋆ = (x₃⋆, y₃⋆)` at `g = g⋆` -/

/-- Nonzero stable eigenvalue `ν₂ = tr J(E₃⋆) = -x₃⋆ γ - y₃⋆(b + δ d (y₃⋆)^{δ - 1}) < 0`
at `E₃⋆ = (K(y₃⋆), y₃⋆)` (Appendix A(iii), `june.tex:1217`). -/
@[expose] def eigenvalueE3Nu2 (p : ModelParams) (y₃ : ℝ) : ℝ :=
  -coralNullcline p y₃ * p.γ - y₃ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1))

theorem eigenvalueE3Nu2_def (p : ModelParams) (y₃ : ℝ) :
    eigenvalueE3Nu2 p y₃ =
      -coralNullcline p y₃ * p.γ - y₃ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) :=
  rfl

theorem eigenvalueE3Nu2_apply (p : ModelParams) (y₃ : ℝ) :
    eigenvalueE3Nu2 p y₃ =
      -coralNullcline p y₃ * p.γ - y₃ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) :=
  rfl

theorem eigenvalueE3Nu2_neg {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) :
    eigenvalueE3Nu2 p y₃ < 0 := by
  rw [eigenvalueE3Nu2_apply]
  have hx₃ : 0 < coralNullcline p y₃ := (coralNullcline_mem_Ioo h hy₃).1
  have hpow : 0 < y₃ ^ (p.δ - 1) := Real.rpow_pos_of_pos hy₃.1 _
  have hfac : 0 < p.b + p.δ * p.d * y₃ ^ (p.δ - 1) :=
    add_pos h.b_pos (mul_pos (mul_pos h.δ_pos h.d_pos) hpow)
  nlinarith [h.γ_pos, hx₃, hy₃.1, hfac]

/-- Coefficient `κ = x₃⋆ γ / ((a + b) y₃⋆)` in Eq. (A.8) (`june.tex`, line 1233). -/
@[expose] def normalKappaE3 (p : ModelParams) (y₃ : ℝ) : ℝ :=
  coralNullcline p y₃ * p.γ / ((p.a + p.b) * y₃)

theorem normalKappaE3_def (p : ModelParams) (y₃ : ℝ) :
    normalKappaE3 p y₃ = coralNullcline p y₃ * p.γ / ((p.a + p.b) * y₃) :=
  rfl

theorem normalKappaE3_apply (p : ModelParams) (y₃ : ℝ) :
    normalKappaE3 p y₃ = coralNullcline p y₃ * p.γ / ((p.a + p.b) * y₃) :=
  rfl

/-- Coefficient `σ = -(b + δ d (y₃⋆)^{δ - 1}) / (a + b)` in Eq. (A.8)
(`june.tex`, line 1233). -/
@[expose] def normalSigmaE3 (p : ModelParams) (y₃ : ℝ) : ℝ :=
  -(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b)

theorem normalSigmaE3_def (p : ModelParams) (y₃ : ℝ) :
    normalSigmaE3 p y₃ = -(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) :=
  rfl

theorem normalSigmaE3_apply (p : ModelParams) (y₃ : ℝ) :
    normalSigmaE3 p y₃ = -(p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) :=
  rfl

/-- Determinant `Δ = σ - κ = ν₂ / ((a + b) y₃⋆) < 0` of Eq. (A.8)
(`june.tex`, line 1233). -/
@[expose] def normalDeltaE3 (p : ModelParams) (y₃ : ℝ) : ℝ :=
  normalSigmaE3 p y₃ - normalKappaE3 p y₃

theorem normalDeltaE3_def (p : ModelParams) (y₃ : ℝ) :
    normalDeltaE3 p y₃ = normalSigmaE3 p y₃ - normalKappaE3 p y₃ :=
  rfl

theorem normalDeltaE3_apply (p : ModelParams) (y₃ : ℝ) :
    normalDeltaE3 p y₃ = normalSigmaE3 p y₃ - normalKappaE3 p y₃ :=
  rfl

theorem normalDeltaE3_eq_div {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) :
    normalDeltaE3 p y₃ = eigenvalueE3Nu2 p y₃ / ((p.a + p.b) * y₃) := by
  simp only [normalDeltaE3_apply, normalSigmaE3_apply, normalKappaE3_apply, eigenvalueE3Nu2_apply]
  field_simp [h.a_add_b_pos.ne', hy₃.1.ne']
  ring

theorem normalDeltaE3_neg {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) :
    normalDeltaE3 p y₃ < 0 := by
  rw [normalDeltaE3_eq_div h hy₃]
  exact div_neg_of_neg_of_pos (eigenvalueE3Nu2_neg h hy₃) (mul_pos h.a_add_b_pos hy₃.1)

/-- Forward linear diagonalizing map `(x̄, ȳ) = (X - κ Y, -X + σ Y)` at `E₃⋆`
(Eq. (A.8)). -/
@[expose] def normalCoordsFwdE3 (p : ModelParams) (y₃ : ℝ) (X : ℝ × ℝ) : ℝ × ℝ :=
  (X.1 - normalKappaE3 p y₃ * X.2, -X.1 + normalSigmaE3 p y₃ * X.2)

theorem normalCoordsFwdE3_def (p : ModelParams) (y₃ : ℝ) (X : ℝ × ℝ) :
    normalCoordsFwdE3 p y₃ X =
      (X.1 - normalKappaE3 p y₃ * X.2, -X.1 + normalSigmaE3 p y₃ * X.2) :=
  rfl

theorem normalCoordsFwdE3_apply (p : ModelParams) (y₃ X Y : ℝ) :
    normalCoordsFwdE3 p y₃ (X, Y) =
      (X - normalKappaE3 p y₃ * Y, -X + normalSigmaE3 p y₃ * Y) :=
  rfl

/-- Inverse linear diagonalizing map `(X, Y) = ((σ x̄ + κ ȳ) / Δ, (x̄ + ȳ) / Δ)` at `E₃⋆`
(Eq. (A.8)). -/
@[expose] def normalCoordsInvE3 (p : ModelParams) (y₃ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((normalSigmaE3 p y₃ * q.1 + normalKappaE3 p y₃ * q.2) / normalDeltaE3 p y₃,
    (q.1 + q.2) / normalDeltaE3 p y₃)

theorem normalCoordsInvE3_def (p : ModelParams) (y₃ : ℝ) (q : ℝ × ℝ) :
    normalCoordsInvE3 p y₃ q =
      ((normalSigmaE3 p y₃ * q.1 + normalKappaE3 p y₃ * q.2) / normalDeltaE3 p y₃,
        (q.1 + q.2) / normalDeltaE3 p y₃) :=
  rfl

theorem normalCoordsInvE3_apply (p : ModelParams) (y₃ x y : ℝ) :
    normalCoordsInvE3 p y₃ (x, y) =
      ((normalSigmaE3 p y₃ * x + normalKappaE3 p y₃ * y) / normalDeltaE3 p y₃,
        (x + y) / normalDeltaE3 p y₃) :=
  rfl

theorem normalCoordsFwdE3_normalCoordsInvE3 {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) (q : ℝ × ℝ) :
    normalCoordsFwdE3 p y₃ (normalCoordsInvE3 p y₃ q) = q := by
  have hdel : normalDeltaE3 p y₃ ≠ 0 := (normalDeltaE3_neg h hy₃).ne
  rcases q with ⟨x, y⟩
  simp only [normalCoordsInvE3_apply, normalCoordsFwdE3_apply, Prod.mk.injEq]
  have hsk : normalSigmaE3 p y₃ - normalKappaE3 p y₃ ≠ 0 := by
    simpa [normalDeltaE3_apply] using hdel
  simp only [normalDeltaE3_apply]
  refine ⟨?_, ?_⟩ <;>
    · field_simp [hsk]
      ring

/-- Center component `P_{E3}(x̄, ȳ)` of the time-rescaled normal form Eq. (A.9a)
at `E₃⋆` (`τ = ν₂ t`). -/
@[expose] def normalFieldPE3 (p : ModelParams) (y₃ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let pStar := p.withGrazing (gStar p)
  let X := normalCoordsInvE3 p y₃ q
  (normalCoordsFwdE3 p y₃ (planarField pStar (coralNullcline p y₃ + X.1, y₃ + X.2))).1 /
    eigenvalueE3Nu2 p y₃

theorem normalFieldPE3_def (p : ModelParams) (y₃ : ℝ) (q : ℝ × ℝ) :
    normalFieldPE3 p y₃ q =
      (normalCoordsFwdE3 p y₃
        (planarField (p.withGrazing (gStar p))
          (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
            y₃ + (normalCoordsInvE3 p y₃ q).2))).1 /
        eigenvalueE3Nu2 p y₃ :=
  rfl

theorem normalFieldPE3_apply (p : ModelParams) (y₃ x y : ℝ) :
    normalFieldPE3 p y₃ (x, y) =
      (normalCoordsFwdE3 p y₃
        (planarField (p.withGrazing (gStar p))
          (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (x, y)).1,
            y₃ + (normalCoordsInvE3 p y₃ (x, y)).2))).1 /
        eigenvalueE3Nu2 p y₃ :=
  rfl

/-- Hyperbolic component `Q_{E3}(x̄, ȳ) = ȳ_τ - ȳ` of the time-rescaled normal form
Eq. (A.9b) at `E₃⋆` (`τ = ν₂ t`). -/
@[expose] def normalFieldQE3 (p : ModelParams) (y₃ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let pStar := p.withGrazing (gStar p)
  let X := normalCoordsInvE3 p y₃ q
  (normalCoordsFwdE3 p y₃ (planarField pStar (coralNullcline p y₃ + X.1, y₃ + X.2))).2 /
    eigenvalueE3Nu2 p y₃ - q.2

theorem normalFieldQE3_def (p : ModelParams) (y₃ : ℝ) (q : ℝ × ℝ) :
    normalFieldQE3 p y₃ q =
      (normalCoordsFwdE3 p y₃
        (planarField (p.withGrazing (gStar p))
          (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
            y₃ + (normalCoordsInvE3 p y₃ q).2))).2 /
        eigenvalueE3Nu2 p y₃ - q.2 :=
  rfl

theorem normalFieldQE3_apply (p : ModelParams) (y₃ x y : ℝ) :
    normalFieldQE3 p y₃ (x, y) =
      (normalCoordsFwdE3 p y₃
        (planarField (p.withGrazing (gStar p))
          (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (x, y)).1,
            y₃ + (normalCoordsInvE3 p y₃ (x, y)).2))).2 /
        eigenvalueE3Nu2 p y₃ - y :=
  rfl

/-- Quadratic coefficient `α_{2,0} = ((a + b)² x₃⋆ (y₃⋆)² / (2 ν₂³)) L''(y₃⋆)` in
Eq. (A.9a) (`june.tex`, line 1318). -/
@[expose] def normalCoeffE3Alpha20 (p : ModelParams) (y₃ : ℝ) : ℝ :=
  ((p.a + p.b) ^ 2 * coralNullcline p y₃ * y₃ ^ 2 / (2 * (eigenvalueE3Nu2 p y₃) ^ 3)) *
    reducedLSecondDeriv (p.withGrazing (gStar p)) y₃

theorem normalCoeffE3Alpha20_def (p : ModelParams) (y₃ : ℝ) :
    normalCoeffE3Alpha20 p y₃ =
      ((p.a + p.b) ^ 2 * coralNullcline p y₃ * y₃ ^ 2 / (2 * (eigenvalueE3Nu2 p y₃) ^ 3)) *
        reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ :=
  rfl

theorem normalCoeffE3Alpha20_apply (p : ModelParams) (y₃ : ℝ) :
    normalCoeffE3Alpha20 p y₃ =
      ((p.a + p.b) ^ 2 * coralNullcline p y₃ * y₃ ^ 2 / (2 * (eigenvalueE3Nu2 p y₃) ^ 3)) *
        reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ :=
  rfl

/-- Exact algebraic equivalence between the unsimplified quadratic coefficient in
`june.tex` line 1241 and `α_{2,0} = ((a + b)² x₃⋆ (y₃⋆)² / (2 ν₂³)) L''(y₃⋆)` in line 1318. -/
theorem normalCoeffE3Alpha20_eq_expanded {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p)) :
    normalCoeffE3Alpha20 p y₃ =
      (1 / (eigenvalueE3Nu2 p y₃ * (normalDeltaE3 p y₃) ^ 2)) *
        (-gStar p * coralNullcline p y₃ / (1 - y₃) ^ 3 +
          normalKappaE3 p y₃ *
            ((p.a + p.b) * normalSigmaE3 p y₃ + p.b +
              1 / 2 * p.δ * (p.δ + 1) * p.d * y₃ ^ (p.δ - 1))) := by
  have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
  have h1y_ne : 1 - y₃ ≠ 0 := (sub_pos.mpr (lt_trans hy₃.2 (yC_lt_one h))).ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hnu_ne : eigenvalueE3Nu2 p y₃ ≠ 0 := (eigenvalueE3Nu2_neg h hy₃).ne
  have hdel_eq := normalDeltaE3_eq_div h hy₃
  have hrpow : y₃ * y₃ ^ (p.δ - 2) = y₃ ^ (p.δ - 1) := by
    have hsub : p.δ - 2 = (p.δ - 1) - 1 := by ring
    rw [hsub, Real.rpow_sub_one hy₃_ne (p.δ - 1)]
    field_simp [hy₃_ne]
  rw [normalCoeffE3Alpha20_apply, hdel_eq]
  simp only [reducedLSecondDeriv_apply, normalKappaE3_apply, normalSigmaE3_apply,
    ModelParams.withGrazing_a, ModelParams.withGrazing_b, ModelParams.withGrazing_γ,
    ModelParams.withGrazing_g, ModelParams.withGrazing_d, ModelParams.withGrazing_δ]
  have hrpow' : y₃ ^ (p.δ - 1) = y₃ * y₃ ^ (p.δ - 2) := hrpow.symm
  rw [hrpow']
  field_simp [hy₃_ne, h1y_ne, hab_ne, hnu_ne]
  ring

/-- Strict positivity `α_{2,0} > 0` when `L''(y₃⋆) < 0` (`june.tex`, line 1321). -/
theorem normalCoeffE3Alpha20_pos {p : ModelParams} (h : GeneralAssumptions p)
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL'' : reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ < 0) :
    0 < normalCoeffE3Alpha20 p y₃ := by
  rw [normalCoeffE3Alpha20_apply]
  have hx₃ : 0 < coralNullcline p y₃ := (coralNullcline_mem_Ioo h hy₃).1
  have hnu_neg : eigenvalueE3Nu2 p y₃ < 0 := eigenvalueE3Nu2_neg h hy₃
  have hnum_pos : 0 < (p.a + p.b) ^ 2 * coralNullcline p y₃ * y₃ ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_pos h.a_add_b_pos) hx₃) (sq_pos_of_pos hy₃.1)
  have hden_neg : 2 * (eigenvalueE3Nu2 p y₃) ^ 3 < 0 :=
    mul_neg_of_pos_of_neg two_pos (Odd.pow_neg (by decide) hnu_neg)
  exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hnum_pos hden_neg) hL''

private lemma hasFDerivAt_normalCoordsInvE3 (p : ModelParams) (y₃ : ℝ) :
    HasFDerivAt (normalCoordsInvE3 p y₃)
      (((normalSigmaE3 p y₃ / normalDeltaE3 p y₃) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (normalKappaE3 p y₃ / normalDeltaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((1 / normalDeltaE3 p y₃) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / normalDeltaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
  have h1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (normalSigmaE3 p y₃ * q.1 + normalKappaE3 p y₃ * q.2) / normalDeltaE3 p y₃)
      ((normalSigmaE3 p y₃ / normalDeltaE3 p y₃) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (normalKappaE3 p y₃ / normalDeltaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
      (normalSigmaE3 p y₃)
    have hb := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
      (normalKappaE3 p y₃)
    refine (hasFDerivAt_div_const_real (ha.fun_add hb) (normalDeltaE3 p y₃)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (q.1 + q.2) / normalDeltaE3 p y₃)
      ((1 / normalDeltaE3 p y₃) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / normalDeltaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
    refine (hasFDerivAt_div_const_real ha (normalDeltaE3 p y₃)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  exact h1.prodMk h2

private lemma hasFDerivAt_normalCoordsFwdE3 (p : ModelParams) (y₃ : ℝ) :
    HasFDerivAt (normalCoordsFwdE3 p y₃)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ -
          (normalKappaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (normalSigmaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - normalKappaE3 p y₃ * q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ -
        (normalKappaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_sub
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
        (normalKappaE3 p y₃))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1 + normalSigmaE3 p y₃ * q.2)
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (normalSigmaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).neg.fun_add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
        (normalSigmaE3 p y₃))
  exact h1.prodMk h2


private lemma contDiff_normalCoordsInvE3_order (n : ℕ) (p : ModelParams) (y₃ : ℝ) :
    ContDiff ℝ n (normalCoordsInvE3 p y₃) :=
  (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).div_const _).prodMk
    ((contDiff_fst.add contDiff_snd).div_const _)

private lemma contDiff_normalCoordsFwdE3_order (n : ℕ) (p : ModelParams) (y₃ : ℝ) :
    ContDiff ℝ n (normalCoordsFwdE3 p y₃) :=
  (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).prodMk
    (contDiff_fst.neg.add (contDiff_const.mul contDiff_snd))

/-- Origin vanishing, zero Jacobian, and `Cⁿ` regularity of `(P_{E3}, Q_{E3})` at `(0, 0)`
(Eq. (A.9)). -/
theorem normalFieldE3_jet_props_order (n : ℕ) {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    normalFieldPE3 p y₃ (0, 0) = 0 ∧
      HasFDerivAt (normalFieldPE3 p y₃) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ n (normalFieldPE3 p y₃) (0, 0) ∧
      normalFieldQE3 p y₃ (0, 0) = 0 ∧
      HasFDerivAt (normalFieldQE3 p y₃) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ n (normalFieldQE3 p y₃) (0, 0) := by
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 (yC_lt_one h)
  have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
  have h1y_ne : 1 - y₃ ≠ 0 := (sub_pos.mpr hy₃_lt1).ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hnu_ne : eigenvalueE3Nu2 p y₃ ≠ 0 := (eigenvalueE3Nu2_neg h hy₃).ne
  have hdel_ne : normalDeltaE3 p y₃ ≠ 0 := (normalDeltaE3_neg h hy₃).ne
  have hint := (isInteriorEquilibrium_iff_reducedL hpStar (coralNullcline p y₃) y₃).mpr
    ⟨hy₃_star, rfl, hL⟩
  have heqE3 : planarField pStar (coralNullcline p y₃, y₃) = (0, 0) := hint.2
  have hP0 : normalFieldPE3 p y₃ (0, 0) = 0 := by
    rw [normalFieldPE3_apply, normalCoordsInvE3_apply]
    simp only [mul_zero, add_zero, zero_div]
    change (normalCoordsFwdE3 p y₃ (planarField pStar (coralNullcline p y₃, y₃))).1 /
      eigenvalueE3Nu2 p y₃ = 0
    rw [heqE3]
    simp [normalCoordsFwdE3_apply]
  have hQ0 : normalFieldQE3 p y₃ (0, 0) = 0 := by
    rw [normalFieldQE3_apply, normalCoordsInvE3_apply]
    simp only [mul_zero, add_zero, zero_div, sub_zero]
    change (normalCoordsFwdE3 p y₃ (planarField pStar (coralNullcline p y₃, y₃))).2 /
      eigenvalueE3Nu2 p y₃ = 0
    rw [heqE3]
    simp [normalCoordsFwdE3_apply]
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦
    normalCoordsFwdE3 p y₃
      (planarField pStar
        (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
          y₃ + (normalCoordsInvE3 p y₃ q).2))
  have hinner_at0 :
      (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (0, 0)).1,
        y₃ + (normalCoordsInvE3 p y₃ (0, 0)).2) = (coralNullcline p y₃, y₃) := by
    simp [normalCoordsInvE3_apply]
  have hg0 : g (0, 0) = (0, 0) := by
    dsimp only [g]
    rw [hinner_at0, heqE3]
    simp [normalCoordsFwdE3_apply]
  have hinner_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦
        (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
          y₃ + (normalCoordsInvE3 p y₃ q).2))
      (((normalSigmaE3 p y₃ / normalDeltaE3 p y₃) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (normalKappaE3 p y₃ / normalDeltaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((1 / normalDeltaE3 p y₃) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / normalDeltaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    have h1 := hasFDerivAt_normalCoordsInvE3 p y₃
    have hshift : HasFDerivAt (fun X : ℝ × ℝ ↦ (coralNullcline p y₃ + X.1, y₃ + X.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (normalCoordsInvE3 p y₃ (0, 0)) := by
      have ha := (hasFDerivAt_const (coralNullcline p y₃)
        (normalCoordsInvE3 p y₃ (0, 0))).fun_add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := normalCoordsInvE3 p y₃ (0, 0)))
      have hb := (hasFDerivAt_const y₃ (normalCoordsInvE3 p y₃ (0, 0))).fun_add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := normalCoordsInvE3 p y₃ (0, 0)))
      refine (ha.prodMk hb).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp
    have hc := hshift.comp (0, 0) h1
    refine hc.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hpf_fd : HasFDerivAt (planarField pStar)
      (ODE.prodMatrixCLM (planarJacobian pStar (coralNullcline p y₃) y₃))
      (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (0, 0)).1,
        y₃ + (normalCoordsInvE3 p y₃ (0, 0)).2) := by
    rw [hinner_at0]
    exact hasFDerivAt_planarField hpStar.δ_pos hy₃_lt1.ne
  have hfwd_at0 :
      planarField pStar
        (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (0, 0)).1,
          y₃ + (normalCoordsInvE3 p y₃ (0, 0)).2) = (0, 0) := by
    rw [hinner_at0, heqE3]
  have hfwd_fd : HasFDerivAt (normalCoordsFwdE3 p y₃)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ -
          (normalKappaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (normalSigmaE3 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (planarField pStar
        (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (0, 0)).1,
          y₃ + (normalCoordsInvE3 p y₃ (0, 0)).2)) := by
    rw [hfwd_at0]
    exact hasFDerivAt_normalCoordsFwdE3 p y₃
  have hg_fd := hfwd_fd.comp (0, 0) (hpf_fd.comp (0, 0) hinner_fd)
  have hF0 : macroFactor pStar (coralNullcline p y₃) y₃ = 0 := by
    have h1 := congrArg Prod.fst heqE3
    simp only [planarField_apply, mul_eq_zero] at h1
    exact h1.resolve_left (coralNullcline_mem_Ioo h hy₃).1.ne'
  have hG0 : coralFactor pStar (coralNullcline p y₃) y₃ = 0 := by
    have h2 := congrArg Prod.snd heqE3
    simp only [planarField_apply, mul_eq_zero] at h2
    exact h2.resolve_left hy₃_ne
  have hFy_eq : p.a - p.γ - gStar p / (1 - y₃) ^ 2 = p.γ * normalSigmaE3 p y₃ := by
    have hL'_exp : p.γ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) +
        (p.a - p.γ) - gStar p / (1 - y₃) ^ 2 = 0 := by
      simpa [reducedLDeriv_apply, pStar] using hL'
    simp only [normalSigmaE3_apply]
    field_simp [hab_ne] at hL'_exp ⊢
    linarith
  have hg_fd_simp : HasFDerivAt g
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueE3Nu2 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
    refine hg_fd.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      sub_apply, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      ODE.prodMatrixCLM_apply, planarJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, pStar, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
      ModelParams.withGrazing_γ, ModelParams.withGrazing_g, ModelParams.withGrazing_d,
      ModelParams.withGrazing_δ, hF0, hG0, zero_sub, hFy_eq]
    have hdel_eq := normalDeltaE3_eq_div h hy₃
    rw [hdel_eq]
    simp only [normalKappaE3_apply, normalSigmaE3_apply]
    ext
    · simp only [zero_apply]
      field_simp [hab_ne, hy₃_ne, hnu_ne]
      rw [eigenvalueE3Nu2_apply]
      ring
    · field_simp [hab_ne, hy₃_ne, hnu_ne]
      rw [eigenvalueE3Nu2_apply]
      ring
  have hfst_g : HasFDerivAt (fun q : ℝ × ℝ ↦ (g q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueE3Nu2 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (0, 0) := by
    have hfst0 : HasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (g (0, 0)) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    exact hfst0.comp (0, 0) hg_fd_simp
  have hsnd_g : HasFDerivAt (fun q : ℝ × ℝ ↦ (g q).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueE3Nu2 p y₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (0, 0) := by
    have hsnd0 : HasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (g (0, 0)) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact hsnd0.comp (0, 0) hg_fd_simp
  have hP_fd : HasFDerivAt (normalFieldPE3 p y₃) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    refine (hasFDerivAt_div_const_real hfst_g (eigenvalueE3Nu2 p y₃)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hQ_fd : HasFDerivAt (normalFieldQE3 p y₃) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    have h2 := (hasFDerivAt_div_const_real hsnd_g (eigenvalueE3Nu2 p y₃)).fun_sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, zero_apply]
    field_simp [hnu_ne]
    ring
  have hg_c2 : ContDiffAt ℝ n g (0, 0) := by
    have hinner_c2 : ContDiff ℝ n
        (fun q : ℝ × ℝ ↦
          (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
            y₃ + (normalCoordsInvE3 p y₃ q).2)) :=
      (contDiff_const.add (contDiff_fst.comp (contDiff_normalCoordsInvE3_order n p y₃))).prodMk
        (contDiff_const.add (contDiff_snd.comp (contDiff_normalCoordsInvE3_order n p y₃)))
    have hpf_c2 : ContDiffAt ℝ n (planarField pStar)
        (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (0, 0)).1,
          y₃ + (normalCoordsInvE3 p y₃ (0, 0)).2) := by
      rw [hinner_at0]
      exact contDiffAt_planarField_of_pos_order n pStar hy₃_ne hy₃_lt1.ne
    have hcomp1 : ContDiffAt ℝ n
        (fun q : ℝ × ℝ ↦
          planarField pStar
            (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
              y₃ + (normalCoordsInvE3 p y₃ q).2)) (0, 0) :=
      ContDiffAt.comp (f := fun q : ℝ × ℝ ↦
        (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ q).1,
          y₃ + (normalCoordsInvE3 p y₃ q).2))
        (0, 0) hpf_c2 hinner_c2.contDiffAt
    have hfwd_c2 : ContDiffAt ℝ n (normalCoordsFwdE3 p y₃)
        (planarField pStar
          (coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (0, 0)).1,
            y₃ + (normalCoordsInvE3 p y₃ (0, 0)).2)) :=
      (contDiff_normalCoordsFwdE3_order n p y₃).contDiffAt
    exact hfwd_c2.comp (0, 0) hcomp1
  have hP_c2 : ContDiffAt ℝ n (normalFieldPE3 p y₃) (0, 0) :=
    (contDiffAt_fst.comp (0, 0) hg_c2).div_const (eigenvalueE3Nu2 p y₃)
  have hQ_c2 : ContDiffAt ℝ n (normalFieldQE3 p y₃) (0, 0) :=
    ((contDiffAt_snd.comp (0, 0) hg_c2).div_const (eigenvalueE3Nu2 p y₃)).sub contDiffAt_snd
  exact ⟨hP0, hP_fd, hP_c2, hQ0, hQ_fd, hQ_c2⟩

/-- Origin vanishing, zero Jacobian, and `C²` regularity of `(P_{E3}, Q_{E3})` at `(0, 0)`
(Eq. (A.9)). -/
theorem normalFieldE3_jet_props {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    normalFieldPE3 p y₃ (0, 0) = 0 ∧
      HasFDerivAt (normalFieldPE3 p y₃) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ 2 (normalFieldPE3 p y₃) (0, 0) ∧
      normalFieldQE3 p y₃ (0, 0) = 0 ∧
      HasFDerivAt (normalFieldQE3 p y₃) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ 2 (normalFieldQE3 p y₃) (0, 0) :=
  normalFieldE3_jet_props_order 2 h hgStar hy₃ hL hL'

/-- Exact quadratic jet of `P_{E3}(x̄, 0)` at `0` (Eq. (A.9a),
`june.tex`, line 1318): `iteratedDeriv 2 (fun x ↦ P_{E3}(x, 0)) 0 = 2 * α_{2,0}`. -/
theorem iteratedDeriv_two_normalFieldPE3_zero {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPE3 p y₃ (x, 0)) 0 =
      2 * normalCoeffE3Alpha20 p y₃ := by
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 (yC_lt_one h)
  have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
  have h1y_pos : 0 < 1 - y₃ := sub_pos.mpr hy₃_lt1
  have h1y_ne : 1 - y₃ ≠ 0 := h1y_pos.ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hnu_ne : eigenvalueE3Nu2 p y₃ ≠ 0 := (eigenvalueE3Nu2_neg h hy₃).ne
  have hdel_ne : normalDeltaE3 p y₃ ≠ 0 := (normalDeltaE3_neg h hy₃).ne
  set x₃ : ℝ := coralNullcline p y₃
  set s : ℝ := normalSigmaE3 p y₃ / normalDeltaE3 p y₃
  set r : ℝ := 1 / normalDeltaE3 p y₃
  let F : ℝ → ℝ := fun x ↦ macroFactor pStar (x₃ + s * x) (y₃ + r * x)
  let G : ℝ → ℝ := fun x ↦ coralFactor pStar (x₃ + s * x) (y₃ + r * x)
  have hint := (isInteriorEquilibrium_iff_reducedL hpStar x₃ y₃).mpr ⟨hy₃_star, rfl, hL⟩
  have hF0 : F 0 = 0 := by
    have h1 : (planarField pStar (x₃, y₃)).1 = 0 := by rw [hint.2]; rfl
    rw [planarField_apply] at h1
    simpa [F] using (mul_eq_zero.mp h1).resolve_left (coralNullcline_mem_Ioo h hy₃).1.ne'
  have hG0 : G 0 = 0 := by
    have h2 : (planarField pStar (x₃, y₃)).2 = 0 := by rw [hint.2]; rfl
    rw [planarField_apply] at h2
    simpa [G] using (mul_eq_zero.mp h2).resolve_left hy₃_ne
  have hFy_eq : p.a - p.γ - gStar p / (1 - y₃) ^ 2 = p.γ * normalSigmaE3 p y₃ := by
    have hL'_exp : p.γ * (p.b + p.δ * p.d * y₃ ^ (p.δ - 1)) / (p.a + p.b) +
        (p.a - p.γ) - gStar p / (1 - y₃) ^ 2 = 0 := by
      simpa [reducedLDeriv_apply, pStar] using hL'
    simp only [normalSigmaE3_apply]
    field_simp [hab_ne] at hL'_exp ⊢
    linarith
  have hF_c2 : ContDiffAt ℝ 2 F 0 := by
    have hlin : ContDiff ℝ 2
        (fun x : ℝ ↦ p.γ * (1 - (x₃ + s * x)) - p.n + (p.a - p.γ) * (y₃ + r * x)) := by
      have hx_aff : ContDiff ℝ 2 (fun x : ℝ ↦ x₃ + s * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      have hy_aff : ContDiff ℝ 2 (fun x : ℝ ↦ y₃ + r * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact ((contDiff_const.mul (contDiff_const.sub hx_aff)).sub contDiff_const).add
        (contDiff_const.mul hy_aff)
    have hden0 : 1 - (y₃ + r * (0 : ℝ)) ≠ 0 := by simpa using h1y_ne
    have hfrac : ContDiffAt ℝ 2 (fun x : ℝ ↦ gStar p / (1 - (y₃ + r * x))) 0 :=
      contDiffAt_const.div
        (contDiff_const.sub (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt hden0
    exact hlin.contDiffAt.sub hfrac
  have hG_c2 : ContDiffAt ℝ 2 G 0 := by
    have hlin : ContDiff ℝ 2
        (fun x : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * (x₃ + s * x) - p.b * (y₃ + r * x)) := by
      have hx_aff : ContDiff ℝ 2 (fun x : ℝ ↦ x₃ + s * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      have hy_aff : ContDiff ℝ 2 (fun x : ℝ ↦ y₃ + r * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact (contDiff_const.sub (contDiff_const.mul hx_aff)).sub (contDiff_const.mul hy_aff)
    have hrpow : ContDiffAt ℝ 2 (fun x : ℝ ↦ (y₃ + r * x) ^ p.δ) 0 :=
      (Real.contDiffAt_rpow_const (Or.inl (by simpa using hy₃_ne))).comp 0
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    exact hlin.contDiffAt.sub (contDiffAt_const.mul hrpow)
  have hF1 : deriv F 0 = 0 := by
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - (y₃ + r * x)) (-r) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul r))
    have hfrac : HasDerivAt (fun x : ℝ ↦ gStar p / (1 - (y₃ + r * x)))
        (gStar p * r / (1 - y₃) ^ 2) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (gStar p)).fun_div hden
        (by simpa using h1y_ne)).congr_deriv ?_
      simp only [mul_zero, add_zero, zero_mul]
      field_simp [h1y_ne]
      ring
    have hlin : HasDerivAt
        (fun x : ℝ ↦ p.γ * (1 - (x₃ + s * x)) - p.n + (p.a - p.γ) * (y₃ + r * x))
        (-p.γ * s + (p.a - p.γ) * r) 0 := by
      refine (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_const (0 : ℝ) x₃).fun_add
          ((hasDerivAt_id (0 : ℝ)).const_mul s))).const_mul p.γ).sub_const
        p.n).fun_add
        (((hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul r)).const_mul
          (p.a - p.γ))).congr_deriv ?_
      ring
    have hFd : HasDerivAt F (-p.γ * s + (p.a - p.γ) * r - gStar p * r / (1 - y₃) ^ 2) 0 :=
      hlin.fun_sub hfrac
    rw [hFd.deriv]
    have hlin2 : -p.γ * s + (p.a - p.γ) * r - gStar p * r / (1 - y₃) ^ 2 =
        -p.γ * s + (p.a - p.γ - gStar p / (1 - y₃) ^ 2) * r := by ring
    rw [hlin2, hFy_eq]
    dsimp [s, r]
    field_simp [hdel_ne]
    ring
  have hG1 : deriv G 0 = 0 := by
    have hlin : HasDerivAt
        (fun x : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * (x₃ + s * x) - p.b * (y₃ + r * x))
        (-(p.a + p.b) * s - p.b * r) 0 := by
      refine ((((hasDerivAt_const (0 : ℝ) (p.b - p.m₀)).fun_sub
        (((hasDerivAt_const (0 : ℝ) x₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul s)).const_mul
          (p.a + p.b))).fun_sub
        (((hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul r)).const_mul
          p.b))).congr_deriv ?_
      ring
    have hrpow : HasDerivAt (fun x : ℝ ↦ (y₃ + r * x) ^ p.δ) (p.δ * y₃ ^ (p.δ - 1) * r) 0 := by
      have hbase : HasDerivAt (fun x : ℝ ↦ y₃ + r * x) r 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul r)
      have hc := (Real.hasDerivAt_rpow_const (p := p.δ)
        (Or.inl (by simpa using hy₃_ne))).comp (0 : ℝ) hbase
      simpa [Function.comp_def, mul_assoc] using hc
    have hGd : HasDerivAt G (-(p.a + p.b) * s - p.b * r - p.d * (p.δ * y₃ ^ (p.δ - 1) * r)) 0 :=
      hlin.fun_sub (hrpow.const_mul p.d)
    rw [hGd.deriv]
    dsimp [s, r, normalSigmaE3]
    field_simp [hab_ne, hdel_ne]
    ring
  have hF2 : iteratedDeriv 2 F 0 = -2 * gStar p * r ^ 2 / (1 - y₃) ^ 3 := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - (y₃ + r * x)) :=
      continuous_const.sub (continuous_const.add (continuous_const.mul continuous_id))
    have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), 1 - (y₃ + r * x) ≠ 0 :=
      (hcont.continuousAt.tendsto.eventually (lt_mem_nhds (by simpa using h1y_pos))).mono
        fun _ hx ↦ hx.ne'
    have hd1 : deriv F =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ ↦ -p.γ * s + (p.a - p.γ) * r - gStar p * r / (1 - (y₃ + r * x)) ^ 2 := by
      filter_upwards [hnhds] with x hx
      have hden : HasDerivAt (fun t : ℝ ↦ 1 - (y₃ + r * t)) (-r) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub
          ((hasDerivAt_const x y₃).fun_add ((hasDerivAt_id x).const_mul r))
      have hfrac : HasDerivAt (fun t : ℝ ↦ gStar p / (1 - (y₃ + r * t)))
          (gStar p * r / (1 - (y₃ + r * x)) ^ 2) x := by
        refine ((hasDerivAt_const x (gStar p)).fun_div hden hx).congr_deriv ?_
        field_simp [hx]
        ring
      have hlin : HasDerivAt
          (fun t : ℝ ↦ p.γ * (1 - (x₃ + s * t)) - p.n + (p.a - p.γ) * (y₃ + r * t))
          (-p.γ * s + (p.a - p.γ) * r) x := by
        refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub
          ((hasDerivAt_const x x₃).fun_add
            ((hasDerivAt_id x).const_mul s))).const_mul p.γ).sub_const
          p.n).fun_add
          (((hasDerivAt_const x y₃).fun_add ((hasDerivAt_id x).const_mul r)).const_mul
            (p.a - p.γ))).congr_deriv ?_
        ring
      exact (hlin.fun_sub hfrac).deriv
    have hsq0 : HasDerivAt (fun x : ℝ ↦ (1 - (y₃ + r * x)) ^ 2) (-2 * (1 - y₃) * r) 0 := by
      have hden : HasDerivAt (fun x : ℝ ↦ 1 - (y₃ + r * x)) (-r) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
          ((hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul r))
      refine (hden.pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_zero, add_zero]
      ring
    have hfrac2 : HasDerivAt (fun x : ℝ ↦ gStar p * r / (1 - (y₃ + r * x)) ^ 2)
        (2 * gStar p * r ^ 2 / (1 - y₃) ^ 3) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (gStar p * r)).fun_div hsq0
        (pow_ne_zero 2 (by simpa using h1y_ne))).congr_deriv ?_
      simp only [mul_zero, add_zero, zero_mul, zero_sub]
      field_simp [h1y_ne]
    have hd2 : HasDerivAt
        (fun x : ℝ ↦ -p.γ * s + (p.a - p.γ) * r - gStar p * r / (1 - (y₃ + r * x)) ^ 2)
        (-2 * gStar p * r ^ 2 / (1 - y₃) ^ 3) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (-p.γ * s + (p.a - p.γ) * r)).fun_sub hfrac2).congr_deriv ?_
      ring
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv_eq, hd2.deriv]
  have hG2 : iteratedDeriv 2 G 0 = -p.d * p.δ * (p.δ - 1) * y₃ ^ (p.δ - 2) * r ^ 2 := by
    have hcont : Continuous (fun x : ℝ ↦ y₃ + r * x) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), y₃ + r * x ≠ 0 :=
      (hcont.continuousAt.tendsto.eventually (lt_mem_nhds (by simpa using hy₃.1))).mono
        fun _ hx ↦ hx.ne'
    have hd1 : deriv G =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ ↦ -(p.a + p.b) * s - p.b * r - p.d * (p.δ * (y₃ + r * x) ^ (p.δ - 1) * r) := by
      filter_upwards [hnhds] with x hx
      have hlin : HasDerivAt
          (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * (x₃ + s * t) - p.b * (y₃ + r * t))
          (-(p.a + p.b) * s - p.b * r) x := by
        refine ((((hasDerivAt_const x (p.b - p.m₀)).fun_sub
          (((hasDerivAt_const x x₃).fun_add ((hasDerivAt_id x).const_mul s)).const_mul
            (p.a + p.b))).fun_sub
          (((hasDerivAt_const x y₃).fun_add ((hasDerivAt_id x).const_mul r)).const_mul
            p.b))).congr_deriv ?_
        ring
      have hrpow : HasDerivAt (fun t : ℝ ↦ (y₃ + r * t) ^ p.δ)
          (p.δ * (y₃ + r * x) ^ (p.δ - 1) * r) x := by
        have hbase : HasDerivAt (fun t : ℝ ↦ y₃ + r * t) r x := by
          simpa using (hasDerivAt_const x y₃).fun_add ((hasDerivAt_id x).const_mul r)
        have hc := (Real.hasDerivAt_rpow_const (p := p.δ) (Or.inl hx)).comp x hbase
        simpa [Function.comp_def, mul_assoc] using hc
      exact (hlin.fun_sub (hrpow.const_mul p.d)).deriv
    have hrpow2 : HasDerivAt (fun x : ℝ ↦ (y₃ + r * x) ^ (p.δ - 1))
        ((p.δ - 1) * y₃ ^ (p.δ - 2) * r) 0 := by
      have hbase : HasDerivAt (fun x : ℝ ↦ y₃ + r * x) r 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) y₃).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul r)
      have hc := (Real.hasDerivAt_rpow_const (p := p.δ - 1)
        (Or.inl (by simpa using hy₃_ne))).comp (0 : ℝ) hbase
      have hexp : p.δ - 1 - 1 = p.δ - 2 := by ring
      simpa [Function.comp_def, hexp, mul_assoc] using hc
    have hd2 : HasDerivAt
        (fun x : ℝ ↦ -(p.a + p.b) * s - p.b * r - p.d * (p.δ * (y₃ + r * x) ^ (p.δ - 1) * r))
        (-p.d * p.δ * (p.δ - 1) * y₃ ^ (p.δ - 2) * r ^ 2) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (-(p.a + p.b) * s - p.b * r)).fun_sub
        (((hrpow2.const_mul p.δ).mul_const r).const_mul p.d)).congr_deriv ?_
      ring
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv_eq, hd2.deriv]
  have hfun : (fun x : ℝ ↦ normalFieldPE3 p y₃ (x, 0)) =
      fun x : ℝ ↦
        (1 / eigenvalueE3Nu2 p y₃) *
          ((x₃ + s * x) * F x - normalKappaE3 p y₃ * (y₃ + r * x) * G x) := by
    ext x
    simp only [normalFieldPE3_apply, normalCoordsInvE3_apply, normalCoordsFwdE3_apply,
      planarField_apply, mul_zero, add_zero]
    have hsx : normalSigmaE3 p y₃ * x / normalDeltaE3 p y₃ = s * x := by dsimp [s]; ring
    have hrx : x / normalDeltaE3 p y₃ = r * x := by dsimp [r]; ring
    rw [hsx, hrx]
    dsimp only [F, G, pStar, x₃]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have hA_c2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ x₃ + s * x) 0 :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
  have hB_c2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ y₃ + r * x) 0 :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
  have hprod1_c2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ (x₃ + s * x) * F x) 0 := hA_c2.mul hF_c2
  have hprod2_c2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ normalKappaE3 p y₃ * ((y₃ + r * x) * G x)) 0 :=
    contDiffAt_const.mul (hB_c2.mul hG_c2)
  have hsub_eq : (fun x : ℝ ↦ (x₃ + s * x) * F x - normalKappaE3 p y₃ * (y₃ + r * x) * G x) =
      fun x : ℝ ↦ (x₃ + s * x) * F x - normalKappaE3 p y₃ * ((y₃ + r * x) * G x) := by
    ext x; ring
  rw [hsub_eq, iteratedDeriv_fun_sub hprod1_c2 hprod2_c2, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_mul_of_eq_zero hA_c2 hF_c2 hF0 hF1,
    iteratedDeriv_two_mul_of_eq_zero hB_c2 hG_c2 hG0 hG1, hF2, hG2]
  simp only [mul_zero, add_zero]
  have hdel_eq := normalDeltaE3_eq_div h hy₃
  rw [normalCoeffE3Alpha20_apply]
  simp only [reducedLSecondDeriv_apply, normalKappaE3_apply, x₃, r, hdel_eq,
    ModelParams.withGrazing_a, ModelParams.withGrazing_b, ModelParams.withGrazing_γ,
    ModelParams.withGrazing_g, ModelParams.withGrazing_d, ModelParams.withGrazing_δ]
  field_simp [hab_ne, hy₃_ne, h1y_ne, hnu_ne]
  ring

/-- **Appendix A(iii)**: Under `(GA)`, `g₁ < g⋆`, and `L''(y₃⋆) < 0` at
an interior saddle-node point `y₃⋆ ∈ (0, y_C)` (`L_{g⋆}(y₃⋆) = L'_{g⋆}(y₃⋆) = 0`), the
center-manifold reduced flow `ψ_{E3}(x̄) = P_{E3}(x̄, φ_{E3}(x̄))` at `E₃⋆ = (K(y₃⋆), y₃⋆)` has
strictly positive quadratic jet `2 α_{2,0} = (a + b)² x₃⋆ (y₃⋆)² L''(y₃⋆) / ν₂³ > 0` and
defines a saddle-node point at `0`. -/
theorem appendixA_eqE3 {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p) {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0)
    (hL'' : reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ < 0) :
    let hjet := normalFieldE3_jet_props h hgStar hy₃ hL hL'
    let φ_E3 := implicitCenterGraph (fun q ↦ q.2 + normalFieldQE3 p y₃ q) 2
      (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
    let ψ_E3 : ℝ → ℝ := fun x ↦ normalFieldPE3 p y₃ (x, φ_E3 x)
    ContDiffAt ℝ 2 ψ_E3 0 ∧
      ψ_E3 0 = 0 ∧
      deriv ψ_E3 0 = 0 ∧
      iteratedDeriv 2 ψ_E3 0 = 2 * normalCoeffE3Alpha20 p y₃ ∧
      0 < normalCoeffE3Alpha20 p y₃ ∧
      Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_E3 := by
  intro hjet φ_E3 ψ_E3
  obtain ⟨hψ_c2, hψ0, hψ1, hψ2, hsn⟩ :=
    reducedFlow_jet_and_saddleNode hjet.1 hjet.2.1 hjet.2.2.1
      hjet.2.2.2.1 hjet.2.2.2.2.1 hjet.2.2.2.2.2
  have hP2 := iteratedDeriv_two_normalFieldPE3_zero h hgStar hy₃ hL hL'
  have hpos := normalCoeffE3Alpha20_pos h hy₃ hL''
  have hne : iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPE3 p y₃ (x, 0)) 0 ≠ 0 := by
    rw [hP2]
    exact mul_ne_zero two_ne_zero hpos.ne'
  exact ⟨hψ_c2, hψ0, hψ1, hψ2.trans hP2, hpos, hsn hne⟩

/-! ### 3. Exact Center-Curve Factorization and Unconditional Proposition 5.6 -/

private lemma iteratedDeriv_four_comp_reducedL_of_vanish {p : ModelParams} {y₃ : ℝ}
    (hy₃0 : 0 < y₃) (hy₃1 : y₃ < 1)
    (hL0 : reducedL p y₃ = 0) (hL1 : reducedLDeriv p y₃ = 0)
    (hL2 : reducedLSecondDeriv p y₃ = 0) (hL3 : reducedLThirdDeriv p y₃ = 0)
    {γ : ℝ → ℝ} (hγ : ContDiffAt ℝ 4 γ 0) (hγ0 : γ 0 = y₃) :
    let g : ℝ → ℝ := fun x ↦ reducedL p (γ x)
    ContDiffAt ℝ 4 g 0 ∧
      g 0 = 0 ∧
      deriv g 0 = 0 ∧
      iteratedDeriv 2 g 0 = 0 ∧
      iteratedDeriv 3 g 0 = 0 ∧
      iteratedDeriv 4 g 0 = reducedLFourthDeriv p y₃ * (deriv γ 0) ^ 4 := by
  intro g
  have hL_c4 : ContDiffAt ℝ 4 (reducedL p) (γ 0) := by
    rw [hγ0]
    have h1y : 1 - y₃ ≠ 0 := (sub_pos.mpr hy₃1).ne'
    have hrpow : ContDiffAt ℝ 4 (fun t : ℝ ↦ t ^ p.δ) y₃ :=
      Real.contDiffAt_rpow_const (Or.inl hy₃0.ne')
    have hnum : ContDiffAt ℝ 4
        (fun t : ℝ ↦ p.γ * (p.a + p.m₀ + p.b * t + p.d * t ^ p.δ) / (p.a + p.b) -
          p.n + (p.a - p.γ) * t) y₃ :=
      (((contDiffAt_const.mul
        ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
          (contDiffAt_const.mul hrpow))).div_const _).sub contDiffAt_const).add
        (contDiffAt_const.mul contDiffAt_id)
    have hgraz : ContDiffAt ℝ 4 (fun t : ℝ ↦ p.g / (1 - t)) y₃ :=
      contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) h1y
    exact hnum.sub hgraz
  have hg_c4 : ContDiffAt ℝ 4 g 0 := hL_c4.comp 0 hγ
  have hg0 : g 0 = 0 := by change reducedL p (γ 0) = 0; rw [hγ0, hL0]
  set γ₁ := deriv γ
  set γ₂ := deriv γ₁
  set γ₃ := deriv γ₂
  have hγ₁_c3 : ContDiffAt ℝ 3 γ₁ 0 := contDiffAt_deriv_of_succ (k := 3) hγ
  have hγ₂_c2 : ContDiffAt ℝ 2 γ₂ 0 := contDiffAt_deriv_of_succ (k := 2) hγ₁_c3
  have hγ₃_c1 : ContDiffAt ℝ 1 γ₃ 0 := contDiffAt_deriv_of_succ (k := 1) hγ₂_c2
  have hγ_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < γ x ∧ γ x < 1 := by
    have hc : ContinuousAt γ 0 := hγ.continuousAt
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 (γ 0) := by rw [hγ0]; exact Ioo_mem_nhds hy₃0 hy₃1
    exact (hc.tendsto.eventually hmem).mono fun _ hx ↦ hx
  have hγ_ev1 : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ x :=
    (hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hγ₁_ev1 : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ₁ x :=
    (hγ₁_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hγ₂_ev1 : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ₂ x :=
    (hγ₂_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  let g₁ : ℝ → ℝ := fun x ↦ reducedLDeriv p (γ x) * γ₁ x
  let g₂ : ℝ → ℝ := fun x ↦
    reducedLSecondDeriv p (γ x) * (γ₁ x) ^ 2 + reducedLDeriv p (γ x) * γ₂ x
  let g₃ : ℝ → ℝ := fun x ↦
    reducedLThirdDeriv p (γ x) * (γ₁ x) ^ 3 +
      3 * reducedLSecondDeriv p (γ x) * γ₁ x * γ₂ x +
      reducedLDeriv p (γ x) * γ₃ x
  have hd1 : deriv g =ᶠ[𝓝 (0 : ℝ)] g₁ := by
    filter_upwards [hγ_nhds, hγ_ev1] with x hx hdx
    exact ((hasDerivAt_reducedL (p := p) hx.1 hx.2.ne).comp x hdx.hasDerivAt).deriv
  have hd2 : deriv g₁ =ᶠ[𝓝 (0 : ℝ)] g₂ := by
    filter_upwards [hγ_nhds, hγ_ev1, hγ₁_ev1] with x hx hdx hdx1
    have ha := (hasDerivAt_reducedLDeriv (p := p) hx.1 hx.2.ne).comp x hdx.hasDerivAt
    refine (ha.fun_mul hdx1.hasDerivAt).congr_deriv (by dsimp [g₂]; ring) |>.deriv
  have hd3 : deriv g₂ =ᶠ[𝓝 (0 : ℝ)] g₃ := by
    filter_upwards [hγ_nhds, hγ_ev1, hγ₁_ev1, hγ₂_ev1] with x hx hdx hdx1 hdx2
    have ha := (hasDerivAt_reducedLSecondDeriv (p := p) hx.1 hx.2.ne).comp x hdx.hasDerivAt
    have hb := (hasDerivAt_reducedLDeriv (p := p) hx.1 hx.2.ne).comp x hdx.hasDerivAt
    have hsq : HasDerivAt (fun t : ℝ ↦ (γ₁ t) ^ 2) (2 * γ₁ x * γ₂ x) x := by
      refine (hdx1.hasDerivAt.pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hsum := (ha.fun_mul hsq).fun_add (hb.fun_mul hdx2.hasDerivAt)
    exact (hsum.congr_deriv (by dsimp [g₃]; ring)).deriv
  have hg1_0 : deriv g 0 = 0 := by
    rw [hd1.self_of_nhds]
    dsimp only [g₁]
    rw [hγ0, hL1, zero_mul]
  have hg2_0 : iteratedDeriv 2 g 0 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv_eq, hd2.self_of_nhds]
    dsimp only [g₂]
    rw [hγ0, hL1, hL2]
    ring
  have hg3_0 : iteratedDeriv 3 g 0 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv.deriv_eq, hd2.deriv_eq, hd3.self_of_nhds]
    dsimp only [g₃]
    rw [hγ0, hL1, hL2, hL3]
    ring
  have hγ_d0 : HasDerivAt γ (γ₁ 0) 0 :=
    ((hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableAt one_ne_zero).hasDerivAt
  have hγ₁_d0 : HasDerivAt γ₁ (γ₂ 0) 0 :=
    ((hγ₁_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero).hasDerivAt
  have hγ₂_d0 : HasDerivAt γ₂ (γ₃ 0) 0 :=
    ((hγ₂_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero).hasDerivAt
  have hγ₃_d0 : DifferentiableAt ℝ γ₃ 0 := hγ₃_c1.differentiableAt one_ne_zero
  have hL3_d0 : HasDerivAt (fun x : ℝ ↦ reducedLThirdDeriv p (γ x))
      (reducedLFourthDeriv p y₃ * γ₁ 0) 0 := by
    have h0 : HasDerivAt (reducedLThirdDeriv p) (reducedLFourthDeriv p y₃) (γ 0) := by
      rw [hγ0]
      exact hasDerivAt_reducedLThirdDeriv (p := p) hy₃0 hy₃1.ne
    exact h0.comp (0 : ℝ) hγ_d0
  have hL2_d0 : HasDerivAt (fun x : ℝ ↦ reducedLSecondDeriv p (γ x))
      (reducedLThirdDeriv p y₃ * γ₁ 0) 0 := by
    have h0 : HasDerivAt (reducedLSecondDeriv p) (reducedLThirdDeriv p y₃) (γ 0) := by
      rw [hγ0]
      exact hasDerivAt_reducedLSecondDeriv (p := p) hy₃0 hy₃1.ne
    exact h0.comp (0 : ℝ) hγ_d0
  have hL1_d0 : HasDerivAt (fun x : ℝ ↦ reducedLDeriv p (γ x))
      (reducedLSecondDeriv p y₃ * γ₁ 0) 0 := by
    have h0 : HasDerivAt (reducedLDeriv p) (reducedLSecondDeriv p y₃) (γ 0) := by
      rw [hγ0]
      exact hasDerivAt_reducedLDeriv (p := p) hy₃0 hy₃1.ne
    exact h0.comp (0 : ℝ) hγ_d0
  have hpow3_d0 : HasDerivAt (fun x : ℝ ↦ (γ₁ x) ^ 3) (3 * (γ₁ 0) ^ 2 * γ₂ 0) 0 := by
    refine (hγ₁_d0.pow 3).congr_deriv ?_
    simp only [Nat.cast_ofNat]
  have hterm1 : HasDerivAt (fun x : ℝ ↦ reducedLThirdDeriv p (γ x) * (γ₁ x) ^ 3)
      (reducedLFourthDeriv p y₃ * (γ₁ 0) ^ 4) 0 := by
    refine (hL3_d0.fun_mul hpow3_d0).congr_deriv ?_
    rw [hγ0, hL3]
    ring
  have hterm2 : HasDerivAt (fun x : ℝ ↦ 3 * reducedLSecondDeriv p (γ x) * γ₁ x * γ₂ x) 0 0 := by
    have ha := ((hL2_d0.const_mul 3).fun_mul hγ₁_d0).fun_mul hγ₂_d0
    refine ha.congr_deriv ?_
    rw [hγ0, hL2, hL3]
    ring
  have hterm3 : HasDerivAt (fun x : ℝ ↦ reducedLDeriv p (γ x) * γ₃ x) 0 0 := by
    refine (hL1_d0.fun_mul hγ₃_d0.hasDerivAt).congr_deriv ?_
    rw [hγ0, hL1, hL2]
    ring
  have hg₃_d0 : HasDerivAt g₃ (reducedLFourthDeriv p y₃ * (γ₁ 0) ^ 4) 0 := by
    refine ((hterm1.fun_add hterm2).fun_add hterm3).congr_deriv ?_
    ring
  have hg4_0 : iteratedDeriv 4 g 0 = reducedLFourthDeriv p y₃ * (γ₁ 0) ^ 4 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv.deriv.deriv_eq, hd2.deriv.deriv_eq, hd3.deriv_eq, hg₃_d0.deriv]
  exact ⟨hg_c4, hg0, hg1_0, hg2_0, hg3_0, hg4_0⟩

/-- **Appendix A(iii) (strict-concavity theorem)**: Under `(GA)`,
`g₁ < g⋆`, and strict concavity of `L_{g⋆}` on `(0, y_C]`, at the unique critical interior
equilibrium `E₃⋆ = (K(y₃⋆), y₃⋆)` (`L_{g⋆}(y₃⋆) = L'_{g⋆}(y₃⋆) = 0`), the `C⁴` center-manifold
reduced vector field `ψ_{E3}(x̄) = P_{E3}(x̄, φ_{E3}(x̄))` satisfies:
1. `ψ_{E3}(0) = 0`, `ψ'_{E3}(0) = 0`, and `ψ''_{E3}(0) = 2 α_{2,0}`;
2. One-sided reduced flow `ψ_{E3}(x̄) > 0` for all `x̄ ≠ 0` in a punctured neighborhood of `0`;
3. `IsPerkoSaddleNodeAtZero ψ_{E3}` (`m = 2` with `Dynamics.IsSaddleNodeAtZero` when
   `L''_{g⋆}(y₃⋆) < 0`, and `m = 4` with `ψ⁽⁴⁾_{E3}(0) > 0` when `L''_{g⋆}(y₃⋆) = 0`). -/
theorem appendixA_eqE3_general {p : ModelParams} (h : GeneralAssumptions p)
    (hgStar : g1 p < gStar p)
    (hconc : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL (p.withGrazing (gStar p))))
    {y₃ : ℝ} (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
    (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0) :
    let hjet := normalFieldE3_jet_props_order 4 h hgStar hy₃ hL hL'
    let φ_E3 := implicitCenterGraph (fun q ↦ q.2 + normalFieldQE3 p y₃ q) 4
      (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
    let ψ_E3 : ℝ → ℝ := fun x ↦ normalFieldPE3 p y₃ (x, φ_E3 x)
    ContDiffAt ℝ 4 ψ_E3 0 ∧
      ψ_E3 0 = 0 ∧
      deriv ψ_E3 0 = 0 ∧
      iteratedDeriv 2 ψ_E3 0 = 2 * normalCoeffE3Alpha20 p y₃ ∧
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < ψ_E3 x) ∧
      IsPerkoSaddleNodeAtZero ψ_E3 ∧
      (reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ < 0 →
        0 < normalCoeffE3Alpha20 p y₃ ∧
          Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_E3) := by
  intro hjet φ_E3 ψ_E3
  obtain ⟨hφ_c4_raw, hφ0_raw, hφ1_raw, hev_Q_raw, hψ_c4, hψ0, hψ1, hψ2_raw, hsn2⟩ :=
    reducedFlow_jet_and_saddleNode_order 4 (by decide) (by norm_num)
      hjet.1 hjet.2.1 hjet.2.2.1 hjet.2.2.2.1 hjet.2.2.2.2.1 hjet.2.2.2.2.2
  have hφ_c4 : ContDiffAt ℝ 4 φ_E3 0 := hφ_c4_raw
  have hφ0 : φ_E3 0 = 0 := hφ0_raw
  have hφ1 : deriv φ_E3 0 = 0 := hφ1_raw
  have hev_Q : ∀ᶠ x in 𝓝 (0 : ℝ), φ_E3 x + normalFieldQE3 p y₃ (x, φ_E3 x) = 0 := hev_Q_raw
  have hP2 := iteratedDeriv_two_normalFieldPE3_zero h hgStar hy₃ hL hL'
  have hψ2 : iteratedDeriv 2 ψ_E3 0 = 2 * normalCoeffE3Alpha20 p y₃ := hψ2_raw.trans hP2
  set pStar := p.withGrazing (gStar p)
  obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
  have hconc_star : StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC pStar)) (reducedL pStar) := by
    rwa [hyC_eq]
  have hconc_icc : StrictConcaveOn ℝ (Icc (0 : ℝ) (yC p)) (reducedL pStar) := by
    have h2 := (strictConcaveOn_reducedL_Icc_iff_Ioc hpStar).mpr hconc_star
    rwa [hyC_eq] at h2
  have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC pStar) := by rwa [hyC_eq]
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 hyC_lt1
  have hy₃_ne : y₃ ≠ 0 := hy₃.1.ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hnu_neg : eigenvalueE3Nu2 p y₃ < 0 := eigenvalueE3Nu2_neg h hy₃
  have hnu_ne : eigenvalueE3Nu2 p y₃ ≠ 0 := hnu_neg.ne
  have hdel_neg : normalDeltaE3 p y₃ < 0 := normalDeltaE3_neg h hy₃
  have hdel_ne : normalDeltaE3 p y₃ ≠ 0 := hdel_neg.ne
  have hx₃_pos : 0 < coralNullcline p y₃ := (coralNullcline_mem_Ioo h hy₃).1
  -- Center-curve coordinates and smooth factorization `ψ_E3(x) = W(x) * reducedL pStar (yOrig x)`
  let xOrig : ℝ → ℝ := fun x ↦ coralNullcline p y₃ + (normalCoordsInvE3 p y₃ (x, φ_E3 x)).1
  let yOrig : ℝ → ℝ := fun x ↦ y₃ + (normalCoordsInvE3 p y₃ (x, φ_E3 x)).2
  have hxOrig_c4 : ContDiffAt ℝ 4 xOrig 0 :=
    contDiffAt_const.add
      (contDiffAt_fst.comp 0
        ((contDiff_normalCoordsInvE3_order 4 p y₃).contDiffAt.comp 0
          (contDiffAt_id.prodMk hφ_c4)))
  have hyOrig_c4 : ContDiffAt ℝ 4 yOrig 0 :=
    contDiffAt_const.add
      (contDiffAt_snd.comp 0
        ((contDiff_normalCoordsInvE3_order 4 p y₃).contDiffAt.comp 0
          (contDiffAt_id.prodMk hφ_c4)))
  have hxOrig_0 : xOrig 0 = coralNullcline p y₃ := by
    dsimp only [xOrig]
    rw [normalCoordsInvE3_apply, hφ0]
    simp
  have hyOrig_0 : yOrig 0 = y₃ := by
    dsimp only [yOrig]
    rw [normalCoordsInvE3_apply, hφ0]
    simp
  have hyOrig_deriv0 : deriv yOrig 0 = 1 / normalDeltaE3 p y₃ := by
    have hφ_d : HasDerivAt φ_E3 0 0 :=
      (((hφ_c4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableAt
        one_ne_zero).hasDerivAt).congr_deriv hφ1
    have hd : HasDerivAt (fun x : ℝ ↦ y₃ + (1 / normalDeltaE3 p y₃) * (x + φ_E3 x))
        ((1 / normalDeltaE3 p y₃) * (1 + 0)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) y₃).fun_add
        (((hasDerivAt_id (0 : ℝ)).fun_add hφ_d).const_mul (1 / normalDeltaE3 p y₃))
    have hfun : yOrig = fun x : ℝ ↦ y₃ + (1 / normalDeltaE3 p y₃) * (x + φ_E3 x) := by
      ext x
      simp only [yOrig, normalCoordsInvE3_apply]
      ring
    rw [hfun, hd.deriv]
    ring
  have hK_c4 : ContDiffAt ℝ 4 (fun x : ℝ ↦ coralNullcline p (yOrig x)) 0 := by
    have hKy : ContDiffAt ℝ 4 (coralNullcline p) (yOrig 0) := by
      rw [hyOrig_0]
      have hlin : ContDiffAt ℝ 4 (fun t : ℝ ↦ p.b - p.m₀ - p.b * t) y₃ :=
        (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
      have hrpow : ContDiffAt ℝ 4 (fun t : ℝ ↦ p.d * t ^ p.δ) y₃ :=
        contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl hy₃_ne))
      exact (hlin.sub hrpow).div_const (p.a + p.b)
    exact hKy.comp 0 hyOrig_c4
  have hLy_c4 : ContDiffAt ℝ 4 (fun x : ℝ ↦ reducedL pStar (yOrig x)) 0 := by
    have hLy : ContDiffAt ℝ 4 (reducedL pStar) (yOrig 0) := by
      rw [hyOrig_0]
      have h1y : 1 - y₃ ≠ 0 := (sub_pos.mpr hy₃_lt1).ne'
      have hrpow : ContDiffAt ℝ 4 (fun t : ℝ ↦ t ^ pStar.δ) y₃ :=
        Real.contDiffAt_rpow_const (Or.inl hy₃_ne)
      have hnum : ContDiffAt ℝ 4
          (fun t : ℝ ↦ pStar.γ * (pStar.a + pStar.m₀ + pStar.b * t + pStar.d * t ^ pStar.δ) /
              (pStar.a + pStar.b) - pStar.n + (pStar.a - pStar.γ) * t) y₃ :=
        (((contDiffAt_const.mul
          ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
            (contDiffAt_const.mul hrpow))).div_const _).sub contDiffAt_const).add
          (contDiffAt_const.mul contDiffAt_id)
      exact hnum.sub (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) h1y)
    exact hLy.comp 0 hyOrig_c4
  let uOrig : ℝ → ℝ := fun x ↦ coralNullcline p (yOrig x) - xOrig x
  let denomOrig : ℝ → ℝ := fun x ↦
    normalSigmaE3 p y₃ * (p.a + p.b) * yOrig x + reducedL pStar (yOrig x) +
      p.γ * uOrig x - p.γ * coralNullcline p (yOrig x)
  have huOrig_c4 : ContDiffAt ℝ 4 uOrig 0 := hK_c4.sub hxOrig_c4
  have hdenom_c4 : ContDiffAt ℝ 4 denomOrig 0 :=
    (((contDiffAt_const.mul hyOrig_c4).add hLy_c4).add (contDiffAt_const.mul huOrig_c4)).sub
      (contDiffAt_const.mul hK_c4)
  have hdenom_0 : denomOrig 0 = eigenvalueE3Nu2 p y₃ := by
    simp only [denomOrig, uOrig, hyOrig_0, hxOrig_0, hL, sub_self, mul_zero, add_zero,
      normalSigmaE3_apply, eigenvalueE3Nu2_apply]
    field_simp [hab_ne]
    ring
  let weightOrig : ℝ → ℝ := fun x ↦ yOrig x * coralNullcline p (yOrig x) / (y₃ * denomOrig x)
  have hweight_c4 : ContDiffAt ℝ 4 weightOrig 0 :=
    (hyOrig_c4.mul hK_c4).div (contDiffAt_const.mul hdenom_c4)
      (by rw [hdenom_0]; exact mul_ne_zero hy₃_ne hnu_ne)
  have hweight_0 : weightOrig 0 = coralNullcline p y₃ / eigenvalueE3Nu2 p y₃ := by
    simp only [weightOrig, hyOrig_0, hdenom_0]
    field_simp [hy₃_ne, hnu_ne]
  have hweight_0_neg : weightOrig 0 < 0 := by
    rw [hweight_0]
    exact div_neg_of_pos_of_neg hx₃_pos hnu_neg
  have hyOrig_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), yOrig x ∈ Ioo (0 : ℝ) (yC p) :=
    hyOrig_c4.continuousAt.tendsto.eventually
      (by rw [hyOrig_0]; exact Ioo_mem_nhds hy₃.1 hy₃.2)
  have hdenom_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), denomOrig x < 0 :=
    hdenom_c4.continuousAt.tendsto.eventually
      (by rw [hdenom_0]; exact gt_mem_nhds hnu_neg)
  have hweight_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), weightOrig x < 0 :=
    hweight_c4.continuousAt.tendsto.eventually (gt_mem_nhds hweight_0_neg)
  have hev_fac : ψ_E3 =ᶠ[𝓝 (0 : ℝ)] fun x ↦ weightOrig x * reducedL pStar (yOrig x) := by
    filter_upwards [hev_Q, hyOrig_nhds, hdenom_nhds] with x hQx hyx hdenx
    have hyx_lt1 : yOrig x < 1 := lt_trans hyx.2 hyC_lt1
    have h1yx : 1 - yOrig x ≠ 0 := (sub_pos.mpr hyx_lt1).ne'
    have hdenx_ne : denomOrig x ≠ 0 := hdenx.ne
    -- Extract `-f₁ + σ f₂ = 0` from `φ_E3 x + normalFieldQE3 p y₃ (x, φ_E3 x) = 0`
    have hQ_zero :
        (normalCoordsFwdE3 p y₃ (planarField pStar (xOrig x, yOrig x))).2 /
          eigenvalueE3Nu2 p y₃ = 0 := by
      have hQ_def : normalFieldQE3 p y₃ (x, φ_E3 x) =
          (normalCoordsFwdE3 p y₃ (planarField pStar (xOrig x, yOrig x))).2 /
            eigenvalueE3Nu2 p y₃ - φ_E3 x := rfl
      linarith [hQx, hQ_def]
    have hf1_eq :
        xOrig x * macroFactor pStar (xOrig x) (yOrig x) =
          normalSigmaE3 p y₃ * (yOrig x * coralFactor pStar (xOrig x) (yOrig x)) := by
      have hnum := (div_eq_zero_iff.mp hQ_zero).resolve_right hnu_ne
      simp only [normalCoordsFwdE3_apply, planarField_apply] at hnum
      linarith
    have hpsi_f2 :
        ψ_E3 x = yOrig x * coralFactor pStar (xOrig x) (yOrig x) / ((p.a + p.b) * y₃) := by
      change (normalCoordsFwdE3 p y₃ (planarField pStar (xOrig x, yOrig x))).1 /
        eigenvalueE3Nu2 p y₃ = _
      simp only [normalCoordsFwdE3_apply, planarField_apply]
      rw [hf1_eq]
      have hdel_div := normalDeltaE3_eq_div h hy₃
      rw [normalDeltaE3_apply] at hdel_div
      calc (normalSigmaE3 p y₃ * (yOrig x * coralFactor pStar (xOrig x) (yOrig x)) -
              normalKappaE3 p y₃ * (yOrig x * coralFactor pStar (xOrig x) (yOrig x))) /
              eigenvalueE3Nu2 p y₃
          = (normalSigmaE3 p y₃ - normalKappaE3 p y₃) *
              (yOrig x * coralFactor pStar (xOrig x) (yOrig x)) / eigenvalueE3Nu2 p y₃ := by ring
        _ = yOrig x * coralFactor pStar (xOrig x) (yOrig x) / ((p.a + p.b) * y₃) := by
            rw [hdel_div]
            field_simp [hab_ne, hy₃_ne, hnu_ne]
    have hcor_u : coralFactor pStar (xOrig x) (yOrig x) = (p.a + p.b) * uOrig x := by
      simp only [coralFactor_apply, coralNullcline_apply, uOrig, pStar,
        ModelParams.withGrazing_b, ModelParams.withGrazing_m₀, ModelParams.withGrazing_a,
        ModelParams.withGrazing_d, ModelParams.withGrazing_δ]
      field_simp [hab_ne]
      ring
    have hmac_u :
        macroFactor pStar (xOrig x) (yOrig x) = reducedL pStar (yOrig x) + p.γ * uOrig x := by
      simp only [macroFactor_apply, reducedL_apply, coralNullcline_apply, uOrig, pStar,
        ModelParams.withGrazing_γ, ModelParams.withGrazing_n, ModelParams.withGrazing_a,
        ModelParams.withGrazing_g, ModelParams.withGrazing_m₀, ModelParams.withGrazing_b,
        ModelParams.withGrazing_d, ModelParams.withGrazing_δ]
      field_simp [hab_ne, h1yx]
      ring
    have hx_u : xOrig x = coralNullcline p (yOrig x) - uOrig x := by dsimp [uOrig]; ring
    have hrel_u :
        coralNullcline p (yOrig x) * reducedL pStar (yOrig x) = uOrig x * denomOrig x := by
      have hsub := hf1_eq
      rw [hmac_u, hcor_u] at hsub
      nth_rw 1 [hx_u] at hsub
      dsimp only [denomOrig]
      linear_combination hsub
    have hu_eq : uOrig x = coralNullcline p (yOrig x) * reducedL pStar (yOrig x) / denomOrig x := by
      rw [eq_div_iff hdenx_ne]
      exact hrel_u.symm
    rw [hpsi_f2, hcor_u, hu_eq]
    dsimp only [weightOrig]
    field_simp [hab_ne, hy₃_ne, hdenx_ne]
  -- Strict negativity `reducedL pStar y < 0` for `y ∈ Ioo 0 (yC p), y ≠ y₃`
  have hL_strict_neg : ∀ y ∈ Ioo (0 : ℝ) (yC p), y ≠ y₃ → reducedL pStar y < 0 := by
    intro y hy hne
    have hnonpos : ∀ z ∈ Icc (0 : ℝ) (yC p), reducedL pStar z ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      rcases eq_or_ne z y₃ with rfl | hzne
      · linarith [hL]
      · rcases lt_or_gt_of_ne hzne with hlt | hgt
        · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedL pStar)
            (reducedLDeriv pStar) hlt
            ((continuousOn_reducedL_Icc hpStar).mono fun t ht ↦
              ⟨by linarith [hz.1, ht.1], by rw [hyC_eq]; linarith [hy₃.2, ht.2]⟩)
            (fun t ht ↦ hasDerivAt_reducedL (by linarith [hz.1, ht.1])
              (by linarith [ht.2, hy₃_lt1]))
          have hc_neg : reducedLDeriv pStar c < 0 := by
            rw [hc_eq, hL, zero_sub]
            exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (sub_pos.mpr hlt)
          have hconc_ioo : StrictConcaveOn ℝ (Ioo 0 (yC p)) (reducedL pStar) :=
            ⟨convex_Ioo 0 (yC p), fun a ha b hb hab u v hu hv huv ↦
              hconc_icc.2 ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab hu hv huv⟩
          have hanti := hconc_ioo.strictAntiOn_deriv fun t ht ↦
            (hasDerivAt_reducedL (p := pStar) ht.1 (lt_trans ht.2 hyC_lt1).ne).differentiableAt
          have hgt_d : reducedLDeriv pStar y₃ < reducedLDeriv pStar c := by
            rw [← (hasDerivAt_reducedL (p := pStar) hy₃.1 hy₃_lt1.ne).deriv,
              ← (hasDerivAt_reducedL (p := pStar) (by linarith [hz.1, hc.1])
                (by linarith [hc.2, hy₃_lt1])).deriv]
            exact hanti ⟨by linarith [hz.1, hc.1], lt_trans hc.2 hy₃.2⟩ hy₃ hc.2
          linarith [hL']
        · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedL pStar)
            (reducedLDeriv pStar) hgt
            ((continuousOn_reducedL_Icc hpStar).mono fun t ht ↦
              ⟨by linarith [hy₃.1, ht.1], by rw [hyC_eq]; linarith [hz.2, ht.2]⟩)
            (fun t ht ↦ hasDerivAt_reducedL (by linarith [hy₃.1, ht.1])
              (by linarith [ht.2, hz.2, hyC_lt1]))
          have hc_pos : 0 < reducedLDeriv pStar c := by
            rw [hc_eq, hL, sub_zero]
            exact div_pos hpos (sub_pos.mpr hgt)
          have hconc_ioo : StrictConcaveOn ℝ (Ioo 0 (yC p)) (reducedL pStar) :=
            ⟨convex_Ioo 0 (yC p), fun a ha b hb hab u v hu hv huv ↦
              hconc_icc.2 ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab hu hv huv⟩
          have hanti := hconc_ioo.strictAntiOn_deriv fun t ht ↦
            (hasDerivAt_reducedL (p := pStar) ht.1 (lt_trans ht.2 hyC_lt1).ne).differentiableAt
          have hlt_d : reducedLDeriv pStar c < reducedLDeriv pStar y₃ := by
            rw [← (hasDerivAt_reducedL (p := pStar) (by linarith [hy₃.1, hc.1])
                (by linarith [hc.2, hz.2, hyC_lt1])).deriv,
              ← (hasDerivAt_reducedL (p := pStar) hy₃.1 hy₃_lt1.ne).deriv]
            exact hanti hy₃ ⟨by linarith [hy₃.1, hc.1], lt_of_lt_of_le hc.2 hz.2⟩ hc.1
          linarith [hL']
    refine lt_of_le_of_ne (hnonpos y ⟨hy.1.le, hy.2.le⟩) fun heq0 ↦ ?_
    have hmid_mem : (y + y₃) / 2 ∈ Icc (0 : ℝ) (yC p) :=
      ⟨by linarith [hy.1, hy₃.1], by linarith [hy.2, hy₃.2]⟩
    have hineq := hconc_icc.2 ⟨hy.1.le, hy.2.le⟩ ⟨hy₃.1.le, hy₃.2.le⟩ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * y₃ = (y + y₃) / 2 := by ring
    simp only [smul_eq_mul] at hineq
    rw [hcomb, heq0, hL] at hineq
    linarith [hnonpos _ hmid_mem]
  -- Punctured-neighborhood positivity `∀ᶠ x in 𝓝[≠] 0, 0 < ψ_E3 x`
  have hpsi_pos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < ψ_E3 x := by
    have hyOrig_diff : DifferentiableAt ℝ yOrig 0 :=
      (hyOrig_c4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableAt one_ne_zero
    have hdslope_ne : dslope yOrig 0 0 ≠ 0 := by
      rw [dslope_same, hyOrig_deriv0]
      exact one_div_ne_zero hdel_ne
    have hdslope_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), dslope yOrig 0 x ≠ 0 :=
      (continuousAt_dslope_same.mpr hyOrig_diff).eventually (isOpen_ne.mem_nhds hdslope_ne)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev_fac, hyOrig_nhds, hweight_nhds, hdslope_nhds] with
      x hfac hyx hwx hdsx hx_ne
    have hyx_ne : yOrig x ≠ y₃ := by
      intro hy_eq
      have hsub := sub_smul_dslope yOrig 0 x
      rw [hyOrig_0, hy_eq, sub_self, sub_zero, smul_eq_mul] at hsub
      exact mul_ne_zero hx_ne hdsx hsub
    rw [hfac]
    exact mul_pos_of_neg_of_neg hwx (hL_strict_neg (yOrig x) hyx hyx_ne)
  -- Perko saddle-node dichotomy (`m = 2` vs `m = 4`)
  have hquad :
      reducedLSecondDeriv pStar y₃ < 0 →
        0 < normalCoeffE3Alpha20 p y₃ ∧
          Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_E3 := by
    intro hL''_neg
    have hpos := normalCoeffE3Alpha20_pos h hy₃ hL''_neg
    have hne : iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPE3 p y₃ (x, 0)) 0 ≠ 0 := by
      rw [hP2]
      exact mul_ne_zero two_ne_zero hpos.ne'
    exact ⟨hpos, hsn2 hne⟩
  have hperko : IsPerkoSaddleNodeAtZero ψ_E3 := by
    rcases reducedLSecondDeriv_neg_or_fourthDeriv_eq hpStar hconc_star hy₃_star with
        hL''_neg | ⟨hL''0, hL'''0, _, hL4_neg⟩
    · exact IsPerkoSaddleNodeAtZero.of_isSaddleNodeAtZero (hquad hL''_neg).2
    · obtain ⟨hg_c4, hg0, hg1, hg2, hg3, hg4⟩ :=
        iteratedDeriv_four_comp_reducedL_of_vanish hy₃.1 hy₃_lt1 hL hL' hL''0 hL'''0
          hyOrig_c4 hyOrig_0
      obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ :=
        iteratedDeriv_four_mul_of_vanish hweight_c4 hg_c4 hg0 hg1 hg2 hg3
      refine ⟨4, by decide, by decide, hψ_c4, ?_, ?_⟩
      · intro j hj
        rw [Filter.EventuallyEq.iteratedDeriv_eq j hev_fac]
        interval_cases j
        · exact hp0
        · exact hp1
        · exact hp2
        · exact hp3
      · rw [Filter.EventuallyEq.iteratedDeriv_eq 4 hev_fac, hp4, hg4, hyOrig_deriv0]
        have hpow4_pos : 0 < (1 / normalDeltaE3 p y₃) ^ 4 := by
          have h1 : 1 / normalDeltaE3 p y₃ ≠ 0 := one_div_ne_zero hdel_ne
          positivity
        have hg4_neg : reducedLFourthDeriv pStar y₃ * (1 / normalDeltaE3 p y₃) ^ 4 < 0 :=
          mul_neg_of_neg_of_pos hL4_neg hpow4_pos
        exact (mul_pos_of_neg_of_neg hweight_0_neg hg4_neg).ne'
  exact ⟨hψ_c4, hψ0, hψ1, hψ2, hpsi_pos, hperko, hquad⟩

/-- **Proposition 5.6**: Under `(GA)`, each nonhyperbolic equilibrium is a
saddle-node point at its bifurcation threshold in the sense of Perko (`[Pe01, Sec. 2.11]`):
- **(i)** The macroalgae-only state `B = (x_B, 0)` at `g = g₁`, provided `δ = k ∈ ℕ` and
  Eq. (5.4) holds (`m = 2`, both `Dynamics.IsSaddleNodeAtZero` and
  `IsPerkoSaddleNodeAtZero`);
- **(ii)** The coral-only state `C = (0, y_C)` at `g = g₀`, provided Eq. (5.5) holds
  (`m = 2`, both `Dynamics.IsSaddleNodeAtZero` and `IsPerkoSaddleNodeAtZero`);
- **(iii)** The unique interior equilibrium `E₃⋆ = (K(y₃⋆), y₃⋆)` at `g = g⋆`, whenever `g⋆ > g₁`
  and `L_{g⋆}` is strictly concave on `(0, y_C]` (`IsPerkoSaddleNodeAtZero`, one-sided positive
  reduced flow `ψ_{E3}(x̄) > 0` on `𝓝[≠] 0`, and `Dynamics.IsSaddleNodeAtZero` whenever
  `L''_{g⋆}(y₃⋆) < 0`). -/
theorem prop_sn {p : ModelParams} (h : GeneralAssumptions p) :
    (∀ (k : ℕ) (hδ : p.δ = (k : ℝ)), nondegTranscritB p k →
      let hjet := normalFieldB_jet_props h hδ
      let φ_B := implicitCenterGraph (fun q ↦ q.2 + normalFieldQB p q) 2
        (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
      let ψ_B := fun x ↦ normalFieldPB p (x, φ_B x)
      Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_B ∧
        IsPerkoSaddleNodeAtZero ψ_B) ∧
    (nondegTranscritC p →
      let hjet := normalFieldC_jet_props h
      let φ_C := implicitCenterGraph (fun q ↦ q.2 + normalFieldQC p q) 2
        (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
      let ψ_C := fun x ↦ normalFieldPC p (x, φ_C x)
      Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_C ∧
        IsPerkoSaddleNodeAtZero ψ_C) ∧
    (∀ (hgStar : g1 p < gStar p),
      StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL (p.withGrazing (gStar p))) →
      ∃! y₃ : ℝ,
        ∃ (hy₃ : y₃ ∈ Ioo (0 : ℝ) (yC p))
          (hL : reducedL (p.withGrazing (gStar p)) y₃ = 0)
          (hL' : reducedLDeriv (p.withGrazing (gStar p)) y₃ = 0),
          IsInteriorEquilibrium (p.withGrazing (gStar p)) (coralNullcline p y₃, y₃) ∧
          IsNonhyperbolic (p.withGrazing (gStar p)) (coralNullcline p y₃, y₃) ∧
          let hjet := normalFieldE3_jet_props_order 4 h hgStar hy₃ hL hL'
          let φ_E3 := implicitCenterGraph (fun q ↦ q.2 + normalFieldQE3 p y₃ q) 4
            (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2)
            (by norm_num)
          let ψ_E3 := fun x ↦ normalFieldPE3 p y₃ (x, φ_E3 x)
          IsPerkoSaddleNodeAtZero ψ_E3 ∧
            (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < ψ_E3 x) ∧
            (reducedLSecondDeriv (p.withGrazing (gStar p)) y₃ < 0 →
              Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_E3)) := by
  refine ⟨fun k hδ hnd ↦ ?_, fun hnd ↦ ?_, fun hgStar hconc ↦ ?_⟩
  · have hB := (appendixA_eqB h hδ hnd).2.2.2.2.2
    exact ⟨hB, IsPerkoSaddleNodeAtZero.of_isSaddleNodeAtZero hB⟩
  · have hC := (appendixA_eqC h hnd).2.2.2.2.2
    exact ⟨hC, IsPerkoSaddleNodeAtZero.of_isSaddleNodeAtZero hC⟩
  · obtain ⟨y₃, ⟨hy₃, hint, hL, hL', _, hstrict_max⟩, _⟩ :=
      existsUnique_y3_at_gStar h hgStar hconc
    obtain ⟨hpStar, hyC_eq⟩ := generalAssumptions_withGrazing_gStar h hgStar
    have hy₃_star : y₃ ∈ Ioo (0 : ℝ) (yC (p.withGrazing (gStar p))) := by rwa [hyC_eq]
    have hnh := (interior_nonhyperbolic_of_reducedLDeriv_eq_zero hpStar hy₃_star hL hL').1
    have hE3 := appendixA_eqE3_general h hgStar hconc hy₃ hL hL'
    refine ⟨y₃, ⟨hy₃, hL, hL', hint, hnh, hE3.2.2.2.2.2.1, hE3.2.2.2.2.1,
      fun hL'' ↦ (hE3.2.2.2.2.2.2 hL'').2⟩, ?_⟩
    rintro y' ⟨hy', hL_y', hL'_y', _, _, _, _, _⟩
    have hy'_lt1 : y' < 1 := lt_trans hy'.2 (yC_lt_one h)
    have htilde_y' : tildeG p y' = gStar p := by
      have hdiv := hL_y'
      rw [reducedL_eq_tildeG_div _ hy'_lt1.ne, tildeG_withGrazing, ModelParams.withGrazing_g,
        div_eq_zero_iff] at hdiv
      have hnum := hdiv.resolve_right (sub_ne_zero.mpr hy'_lt1.ne')
      linarith
    by_contra hne
    exact (hstrict_max y' ⟨hy'.1.le, hy'.2.le⟩ hne).ne htilde_y'

/-- **Counterexample to quadratic order `m = 2` in Appendix A(iii) / Proposition 5.6(iii)
(`june.tex`, lines 896, 1321)**: At `quarticTangencyParams` (`δ = 3`, `y₃⋆ = 1/4`), `(GA)`,
`g₁ < g⋆`, and `StrictConcaveOn ℝ (Ioc 0 y_C) L_{g⋆}` all hold, yet `α_{2,0} = 0` and
`ψ''_{E3}(0) = 0`, so `Dynamics.IsSaddleNodeAtZero` (`m = 2`) fails while `IsPerkoSaddleNodeAtZero`
holds at order `m = 4`. -/
theorem appendixA_eqE3_quartic_tangency_counterexample :
    let p := quarticTangencyParams
    let h := saddlenode_quartic_tangency_counterexample
    let hjet := normalFieldE3_jet_props_order 4 h.1 h.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    let φ_E3 := implicitCenterGraph (fun q ↦ q.2 + normalFieldQE3 p (1 / 4) q) 4
      (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
    let ψ_E3 : ℝ → ℝ := fun x ↦ normalFieldPE3 p (1 / 4) (x, φ_E3 x)
    normalCoeffE3Alpha20 p (1 / 4) = 0 ∧
      iteratedDeriv 2 ψ_E3 0 = 0 ∧
      ¬ Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_E3 ∧
      IsPerkoSaddleNodeAtZero ψ_E3 ∧
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < ψ_E3 x) := by
  intro p h hjet φ_E3 ψ_E3
  have hL''0 : reducedLSecondDeriv (p.withGrazing (gStar p)) (1 / 4) = 0 :=
    h.2.2.2.2.2.2.2.1
  have halpha0 : normalCoeffE3Alpha20 p (1 / 4) = 0 := by
    rw [normalCoeffE3Alpha20_apply, hL''0, mul_zero]
  have hE3 := appendixA_eqE3_general h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  have hψ2 : iteratedDeriv 2 ψ_E3 0 = 0 := by
    rw [hE3.2.2.2.1, halpha0, mul_zero]
  have hnot_sn2 :
      ¬ Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_E3 := by
    intro hsn
    rcases hsn with ⟨_, _, _, _, hne⟩
    exact hne hψ2
  exact ⟨halpha0, hψ2, hnot_sn2, hE3.2.2.2.2.2.1, hE3.2.2.2.2.1⟩

end

end Papers.arxiv_2606_14955
