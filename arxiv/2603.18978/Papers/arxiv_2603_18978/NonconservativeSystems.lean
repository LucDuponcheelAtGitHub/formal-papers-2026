module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2603_18978.NonconservativeFluctuations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Linear-Combination Schemes for Nonconservative Systems

Formalization of the second half of Section 3 of Artiano–Ranocha (`arXiv:2603.18978`): the
one-parameter (`α`) and multi-term per-parameter (`α k`) affine linear combinations of the first
and third nonconservative forms, their unique numerical entropy fluxes and algebraic equivalence
theorems, intended-domain non-vacuity via the coupled Burgers system, and the polynomial sharpness
obstruction showing that `IsNCConvexEntropyConservative` can fail for all `α` and `HNum`.

## Main declarations

* **Single-parameter `α`-linear-combination semi-discretization**:
  `fvNCConvexCellRHS`, `fvNCConvexCellRHS_zero`, `fvNCConvexCellRHS_one`,
  `IsNCConvexEntropyStable`, `IsNCConvexEntropyConservative`,
  `IsNCConvexEntropyConservative.isNCConvexEntropyStable`,
  `ncConvexNumericalEntropyFlux`, `isConsistentFlux_ncConvexNumericalEntropyFlux`,
  `algebraic_lemma_nc_convex_ineq`, `algebraic_lemma_nc_convex_unique_entropyFlux`,
  `algebraic_lemma_nc_convex_eq`, `th_ec_linear_combination_es`,
  `th_ec_linear_combination_ec`.
* **Multi-term per-parameter linear-combination semi-discretization**:
  `fvNCMultiConvexCellRHS`, `IsNCMultiConvexEntropyStable`, `IsNCMultiConvexEntropyConservative`,
  `IsNCMultiConvexEntropyConservative.isNCMultiConvexEntropyStable`,
  `ncMultiConvexNumericalEntropyFlux`, `isConsistentFlux_ncMultiConvexNumericalEntropyFlux`,
  `fvNCMultiConvex_isFVEntropyStable_iff`, `fvNCMultiConvex_isFVEntropyConservative_iff`,
  `algebraic_lemma_nc_multi_convex_unique_entropyFlux`.
* **Intended-domain non-vacuity and sharpness witnesses**:
  `coupledBurgers_isNCConvexEntropyConservative`,
  `coupledBurgers_fvNCConvex_isFVEntropyConservative`,
  `not_exists_alpha_hNum_even_monomial_u2_dx_u2`.

## Source correspondence

* `3_nonconservative_hyperbolic_systems.tex`:
  - Eq. (84) (Theorem 3.12), and
    per-term/obstruction remarks (lines 515–603):
    `fvNCConvexCellRHS`, `fvNCConvexCellRHS_zero`, `fvNCConvexCellRHS_one`,
    `IsNCConvexEntropyStable`, `IsNCConvexEntropyConservative`,
    `ncConvexNumericalEntropyFlux`, `isConsistentFlux_ncConvexNumericalEntropyFlux`,
    `algebraic_lemma_nc_convex_ineq`, `algebraic_lemma_nc_convex_unique_entropyFlux`,
    `algebraic_lemma_nc_convex_eq`, `th_ec_linear_combination_es`,
    `th_ec_linear_combination_ec`, `fvNCMultiConvexCellRHS`, `IsNCMultiConvexEntropyStable`,
    `IsNCMultiConvexEntropyConservative`, `ncMultiConvexNumericalEntropyFlux`,
    `isConsistentFlux_ncMultiConvexNumericalEntropyFlux`,
    `fvNCMultiConvex_isFVEntropyStable_iff`, `fvNCMultiConvex_isFVEntropyConservative_iff`,
    `algebraic_lemma_nc_multi_convex_unique_entropyFlux`,
    `coupledBurgers_isNCConvexEntropyConservative`,
    `coupledBurgers_fvNCConvex_isFVEntropyConservative`,
    `not_exists_alpha_hNum_even_monomial_u2_dx_u2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Generalized Linear-Combination Semi-Discretizations -/

section GeneralizedLinearCombination

/-- Generalized three-point finite-volume cell operator forming an affine `α`-linear combination
of the third (`α`) and first (`1 - α`) nonconservative forms. -/
@[expose] noncomputable def fvNCConvexCellRHS {n m : ℕ} (Δx α : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
    (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
      HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
    ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) + H u0 *ᵥ vecJump (g uMinus) (g u0)))

theorem fvNCConvexCellRHS_def {n m : ℕ} (Δx α : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    fvNCConvexCellRHS Δx α fNum H HNum g = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
          HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
        ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
          H u0 *ᵥ vecJump (g uMinus) (g u0))) := rfl

@[simp, grind =]
theorem fvNCConvexCellRHS_apply {n m : ℕ} (Δx α : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCConvexCellRHS Δx α fNum H HNum g uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
          HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
        ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
          H u0 *ᵥ vecJump (g uMinus) (g u0))) := rfl

/-- At `α = 0`, `fvNCConvexCellRHS` reduces to the first nonconservative form `fvNCForm1CellRHS`. -/
theorem fvNCConvexCellRHS_zero {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCConvexCellRHS Δx 0 fNum H HNum g uMinus u0 uPlus =
      fvNCForm1CellRHS Δx fNum H g uMinus u0 uPlus := by
  simp only [fvNCConvexCellRHS_apply, fvNCForm1CellRHS_apply, zero_div, zero_smul, add_zero,
    sub_zero, one_div]

/-- At `α = 1`, `fvNCConvexCellRHS` reduces to the third nonconservative form `fvNCForm3CellRHS`. -/
theorem fvNCConvexCellRHS_one {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCConvexCellRHS Δx 1 fNum H HNum g uMinus u0 uPlus =
      fvNCForm3CellRHS Δx fNum HNum g uMinus u0 uPlus := by
  simp only [fvNCConvexCellRHS_apply, fvNCForm3CellRHS_apply, sub_self, zero_div, zero_smul,
    add_zero, one_div]

/-- Two-point entropy-stability condition for the `α`-linear-combination nonconservative scheme:
`⟦ω⟧ ⬝ᵥ fNum - α {{ω}} ⬝ᵥ (HNum *ᵥ ⟦g⟧) - (1 - α) {{ω · H}} ⬝ᵥ ⟦g⟧ ≤ ⟦ψ⟧` on `Y × Y`. -/
@[expose] def IsNCConvexEntropyStable {n m : ℕ} (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
    vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
      α * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
      (1 - α) * (vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
        vecJump (g uMinus) (g uPlus)) ≤
      scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus)

theorem isNCConvexEntropyStable_def {n m : ℕ} (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexEntropyStable Y α ω f F H g fNum HNum =
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          α * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ
            (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
          (1 - α) * (vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := rfl

@[simp, grind =]
theorem isNCConvexEntropyStable_iff {n m : ℕ} (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexEntropyStable Y α ω f F H g fNum HNum ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          α * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ
            (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
          (1 - α) * (vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := Iff.rfl

/-- Two-point entropy-conservation condition for the `α`-linear-combination nonconservative
scheme: `⟦ω⟧ ⬝ᵥ fNum - α {{ω}} ⬝ᵥ (HNum *ᵥ ⟦g⟧) - (1 - α) {{ω · H}} ⬝ᵥ ⟦g⟧ = ⟦ψ⟧` on `Y × Y`. -/
@[expose] def IsNCConvexEntropyConservative {n m : ℕ} (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
    vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
      α * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
      (1 - α) * (vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
        vecJump (g uMinus) (g uPlus)) =
      scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus)

theorem isNCConvexEntropyConservative_def {n m : ℕ} (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexEntropyConservative Y α ω f F H g fNum HNum =
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          α * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ
            (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
          (1 - α) * (vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := rfl

@[simp, grind =]
theorem isNCConvexEntropyConservative_iff {n m : ℕ} (Y : Set (Fin n → ℝ)) (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexEntropyConservative Y α ω f F H g fNum HNum ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          α * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ
            (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
          (1 - α) * (vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := Iff.rfl

/-- Every `IsNCConvexEntropyConservative` flux pair satisfies `IsNCConvexEntropyStable`. -/
theorem IsNCConvexEntropyConservative.isNCConvexEntropyStable {n m : ℕ}
    {Y : Set (Fin n → ℝ)} {α : ℝ}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hEC : IsNCConvexEntropyConservative Y α ω f F H g fNum HNum) :
    IsNCConvexEntropyStable Y α ω f F H g fNum HNum :=
  fun uMinus huM uPlus huP ↦ (hEC uMinus huM uPlus huP).le

/-- Numerical entropy flux uniquely associated with the `α`-linear-combination nonconservative
scheme. -/
@[expose] noncomputable def ncConvexNumericalEntropyFlux {n m : ℕ} (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uMinus uPlus : Fin n → ℝ) : ℝ :=
  scalarMean (F uMinus) (F uPlus) + vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
    scalarMean (ω uMinus ⬝ᵥ f uMinus) (ω uPlus ⬝ᵥ f uPlus) -
    (α / 4) * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ
      (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
    ((1 - α) / 4) * (vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
      vecJump (g uMinus) (g uPlus))

theorem ncConvexNumericalEntropyFlux_def {n m : ℕ} (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    ncConvexNumericalEntropyFlux α ω f F H g fNum HNum = fun uMinus uPlus ↦
      scalarMean (F uMinus) (F uPlus) + vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        scalarMean (ω uMinus ⬝ᵥ f uMinus) (ω uPlus ⬝ᵥ f uPlus) -
        (α / 4) * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ
          (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
        ((1 - α) / 4) * (vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
          vecJump (g uMinus) (g uPlus)) := rfl

@[simp, grind =]
theorem ncConvexNumericalEntropyFlux_apply {n m : ℕ} (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uMinus uPlus : Fin n → ℝ) :
    ncConvexNumericalEntropyFlux α ω f F H g fNum HNum uMinus uPlus =
      scalarMean (F uMinus) (F uPlus) + vecMean (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
        scalarMean (ω uMinus ⬝ᵥ f uMinus) (ω uPlus ⬝ᵥ f uPlus) -
        (α / 4) * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ
          (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) -
        ((1 - α) / 4) * (vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
          vecJump (g uMinus) (g uPlus)) := rfl

private noncomputable def convexReduction {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    FluctuationReduction Y ω f F
      (fun uM u0 uP ↦ fNum u0 uP - fNum uM u0 +
        (α / 2) • (HNum u0 uP *ᵥ vecJump (g u0) (g uP) + HNum uM u0 *ᵥ vecJump (g uM) (g u0)) +
        ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uP) + H u0 *ᵥ vecJump (g uM) (g u0)))
      (fun uM uP ↦ vecJump (ω uM) (ω uP) ⬝ᵥ fNum uM uP -
        α * (vecMean (ω uM) (ω uP) ⬝ᵥ (HNum uM uP *ᵥ vecJump (g uM) (g uP))) -
        (1 - α) * (vecMean ((H uM)ᵀ *ᵥ ω uM) ((H uP)ᵀ *ᵥ ω uP) ⬝ᵥ vecJump (g uM) (g uP)))
      (ncConvexNumericalEntropyFlux α ω f F H g fNum HNum) where
  DPlus uM uP := f uP - fNum uM uP +
    (α / 2) • (HNum uM uP *ᵥ vecJump (g uM) (g uP)) +
    ((1 - α) / 2) • (H uP *ᵥ vecJump (g uM) (g uP))
  DMinus uM uP := fNum uM uP - f uM +
    (α / 2) • (HNum uM uP *ᵥ vecJump (g uM) (g uP)) +
    ((1 - α) / 2) • (H uM *ᵥ vecJump (g uM) (g uP))
  dPlus_diag u hu := by simp [hf.apply hu]
  dMinus_diag u hu := by simp [hf.apply hu]
  cell_eq uM u0 uP := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  res_eq uM uP := by
    simp only [scalarJump_apply, fluxPotential_apply, vecJump_apply, dotProduct_add, dotProduct_sub,
      dotProduct_smul, sub_dotProduct, smul_eq_mul, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, Matrix.mulVec_sub, vecMean_apply, Matrix.add_vecMul,
      Matrix.smul_vecMul, smul_dotProduct, add_dotProduct]
    ring
  flux_eq uM uP := by
    simp only [fluctuationNumericalEntropyFlux_apply, ncConvexNumericalEntropyFlux_apply,
      vecMean_dotProduct, scalarMean_apply, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, vecJump_apply,
      Matrix.sub_vecMul, sub_dotProduct]
    ring

/-- Consistency of `ncConvexNumericalEntropyFlux` with `F` when `fNum` is consistent with `f`. -/
theorem isConsistentFlux_ncConvexNumericalEntropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    IsConsistentFlux Y F (ncConvexNumericalEntropyFlux α ω f F H g fNum HNum) :=
  (convexReduction α ω f F H g fNum HNum hf).isConsistentFlux

/-- Algebraic inequality characterization for the `α`-linear-combination nonconservative form. -/
theorem algebraic_lemma_nc_convex_ineq {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
              HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
            ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
              H u0 *ᵥ vecJump (g uMinus) (g u0)))) ↔
      IsNCConvexEntropyStable Y α ω f F H g fNum HNum :=
  (convexReduction α ω f F H g fNum HNum hf).ineq_iff

/-- Uniqueness of `ncConvexNumericalEntropyFlux` for the `α`-linear-combination scheme. -/
theorem algebraic_lemma_nc_convex_unique_entropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : IsConsistentFlux Y f fNum) (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
        (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
          HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
        ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
          H u0 *ᵥ vecJump (g uMinus) (g u0))) = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = ncConvexNumericalEntropyFlux α ω f F H g fNum HNum uMinus uPlus :=
  (convexReduction α ω f F H g fNum HNum hf).unique_entropyFlux hFcons heq

/-- Algebraic equality characterization for the `α`-linear-combination nonconservative form. -/
theorem algebraic_lemma_nc_convex_eq {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
              HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
            ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
              H u0 *ᵥ vecJump (g uMinus) (g u0))) = FNum u0 uPlus - FNum uMinus u0) ↔
      IsNCConvexEntropyConservative Y α ω f F H g fNum HNum :=
  (convexReduction α ω f F H g fNum HNum hf).eq_iff

/-- Necessary and sufficient characterization of finite-volume entropy stability for
`fvNCConvexCellRHS`. -/
theorem th_ec_linear_combination_es {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCConvexCellRHS Δx α fNum H HNum g) ↔
      IsNCConvexEntropyStable Y α ω f F H g fNum HNum := by
  simp_rw [fvNCConvexCellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_nc_convex_ineq α H g HNum hf]

/-- Necessary and sufficient characterization of finite-volume entropy conservation for
`fvNCConvexCellRHS`. -/
theorem th_ec_linear_combination_ec {n m : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCConvexCellRHS Δx α fNum H HNum g) ↔
      IsNCConvexEntropyConservative Y α ω f F H g fNum HNum := by
  simp_rw [fvNCConvexCellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_nc_convex_eq α H g HNum hf]

/-! #### Multi-Term Per-Parameter Linear Combination -/

/-- Multi-term three-point finite-volume cell operator assigning an independent parameter
`α k : ℝ` to each nonconservative term `Hk k : (Fin n → ℝ) → (Fin n → ℝ)` and scalar differential
`gk k : (Fin n → ℝ) → ℝ` for `k : Fin K`. -/
@[expose] noncomputable def fvNCMultiConvexCellRHS {n K : ℕ} (Δx : ℝ) (α : Fin K → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
    ∑ k : Fin K,
      ((α k / 2) • (scalarJump (gk k u0) (gk k uPlus) • HkNum k u0 uPlus +
          scalarJump (gk k uMinus) (gk k u0) • HkNum k uMinus u0) +
        ((1 - α k) / 2) • ((scalarJump (gk k u0) (gk k uPlus) +
          scalarJump (gk k uMinus) (gk k u0)) • Hk k u0)))

theorem fvNCMultiConvexCellRHS_def {n K : ℕ} (Δx : ℝ) (α : Fin K → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) :
    fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        ∑ k : Fin K,
          ((α k / 2) • (scalarJump (gk k u0) (gk k uPlus) • HkNum k u0 uPlus +
              scalarJump (gk k uMinus) (gk k u0) • HkNum k uMinus u0) +
            ((1 - α k) / 2) • ((scalarJump (gk k u0) (gk k uPlus) +
              scalarJump (gk k uMinus) (gk k u0)) • Hk k u0))) := rfl

@[simp, grind =]
theorem fvNCMultiConvexCellRHS_apply {n K : ℕ} (Δx : ℝ) (α : Fin K → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        ∑ k : Fin K,
          ((α k / 2) • (scalarJump (gk k u0) (gk k uPlus) • HkNum k u0 uPlus +
              scalarJump (gk k uMinus) (gk k u0) • HkNum k uMinus u0) +
            ((1 - α k) / 2) • ((scalarJump (gk k u0) (gk k uPlus) +
              scalarJump (gk k uMinus) (gk k u0)) • Hk k u0))) := rfl

/-- Two-point entropy-stability condition for the multi-term per-parameter nonconservative scheme:
`⟦ω⟧ ⬝ᵥ fNum - ∑ k, (α k * ({{ω}} ⬝ᵥ HkNum k) * ⟦gk k⟧ + (1 - α k) * {{ω ⬝ᵥ Hk k}} * ⟦gk k⟧) ≤
  ⟦ψ⟧` on `Y × Y`. -/
@[expose] def IsNCMultiConvexEntropyStable {n K : ℕ} (Y : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
    vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
      ∑ k : Fin K,
        (α k * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
            scalarJump (gk k uMinus) (gk k uPlus) +
          (1 - α k) * scalarMean (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
            scalarJump (gk k uMinus) (gk k uPlus)) ≤
      scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus)

theorem isNCMultiConvexEntropyStable_def {n K : ℕ} (Y : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexEntropyStable Y α ω f F Hk HkNum gk fNum =
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          ∑ k : Fin K,
            (α k * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus) +
              (1 - α k) * scalarMean (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := rfl

@[simp, grind =]
theorem isNCMultiConvexEntropyStable_iff {n K : ℕ} (Y : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexEntropyStable Y α ω f F Hk HkNum gk fNum ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          ∑ k : Fin K,
            (α k * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus) +
              (1 - α k) * scalarMean (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := Iff.rfl

/-- Two-point entropy-conservation condition for the multi-term per-parameter nonconservative
scheme:
`⟦ω⟧ ⬝ᵥ fNum - ∑ k, (α k * ({{ω}} ⬝ᵥ HkNum k) * ⟦gk k⟧ + (1 - α k) * {{ω ⬝ᵥ Hk k}} * ⟦gk k⟧) =
  ⟦ψ⟧` on `Y × Y`. -/
@[expose] def IsNCMultiConvexEntropyConservative {n K : ℕ} (Y : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
    vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
      ∑ k : Fin K,
        (α k * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
            scalarJump (gk k uMinus) (gk k uPlus) +
          (1 - α k) * scalarMean (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
            scalarJump (gk k uMinus) (gk k uPlus)) =
      scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus)

theorem isNCMultiConvexEntropyConservative_def {n K : ℕ} (Y : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexEntropyConservative Y α ω f F Hk HkNum gk fNum =
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          ∑ k : Fin K,
            (α k * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus) +
              (1 - α k) * scalarMean (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := rfl

@[simp, grind =]
theorem isNCMultiConvexEntropyConservative_iff {n K : ℕ} (Y : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexEntropyConservative Y α ω f F Hk HkNum gk fNum ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          ∑ k : Fin K,
            (α k * (vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus) +
              (1 - α k) * scalarMean (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
                scalarJump (gk k uMinus) (gk k uPlus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := Iff.rfl

/-- Every `IsNCMultiConvexEntropyConservative` configuration satisfies
`IsNCMultiConvexEntropyStable`. -/
theorem IsNCMultiConvexEntropyConservative.isNCMultiConvexEntropyStable {n K : ℕ}
    {Y : Set (Fin n → ℝ)} {α : Fin K → ℝ}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ)}
    {HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gk : Fin K → (Fin n → ℝ) → ℝ} {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hEC : IsNCMultiConvexEntropyConservative Y α ω f F Hk HkNum gk fNum) :
    IsNCMultiConvexEntropyStable Y α ω f F Hk HkNum gk fNum :=
  fun uMinus huM uPlus huP ↦ (hEC uMinus huM uPlus huP).le

/-- Unique numerical entropy flux associated with `fvNCMultiConvexCellRHS`. -/
@[expose] noncomputable def ncMultiConvexNumericalEntropyFlux {n K : ℕ} (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) : ℝ :=
  tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
    ∑ k : Fin K,
      ((α k / 4) * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
          scalarJump (gk k uMinus) (gk k uPlus) +
        ((1 - α k) / 4) * scalarJump (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
          scalarJump (gk k uMinus) (gk k uPlus))

theorem ncMultiConvexNumericalEntropyFlux_def {n K : ℕ} (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    ncMultiConvexNumericalEntropyFlux α ω f F Hk HkNum gk fNum = fun uMinus uPlus ↦
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        ∑ k : Fin K,
          ((α k / 4) * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
              scalarJump (gk k uMinus) (gk k uPlus) +
            ((1 - α k) / 4) * scalarJump (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
              scalarJump (gk k uMinus) (gk k uPlus)) := rfl

@[simp, grind =]
theorem ncMultiConvexNumericalEntropyFlux_apply {n K : ℕ} (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus uPlus : Fin n → ℝ) :
    ncMultiConvexNumericalEntropyFlux α ω f F Hk HkNum gk fNum uMinus uPlus =
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        ∑ k : Fin K,
          ((α k / 4) * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HkNum k uMinus uPlus) *
              scalarJump (gk k uMinus) (gk k uPlus) +
            ((1 - α k) / 4) * scalarJump (ω uMinus ⬝ᵥ Hk k uMinus) (ω uPlus ⬝ᵥ Hk k uPlus) *
              scalarJump (gk k uMinus) (gk k uPlus)) := rfl

private noncomputable def multiConvexReduction {n K : ℕ} {Y : Set (Fin n → ℝ)} (α : Fin K → ℝ)
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hf : IsConsistentFlux Y f fNum) :
    FluctuationReduction Y ω f F
      (fun uM u0 uP ↦ fNum u0 uP - fNum uM u0 +
        ∑ k : Fin K,
          ((α k / 2) • (scalarJump (gk k u0) (gk k uP) • HkNum k u0 uP +
              scalarJump (gk k uM) (gk k u0) • HkNum k uM u0) +
            ((1 - α k) / 2) • ((scalarJump (gk k u0) (gk k uP) +
              scalarJump (gk k uM) (gk k u0)) • Hk k u0)))
      (fun uM uP ↦ vecJump (ω uM) (ω uP) ⬝ᵥ fNum uM uP -
        ∑ k : Fin K,
          (α k * (vecMean (ω uM) (ω uP) ⬝ᵥ HkNum k uM uP) * scalarJump (gk k uM) (gk k uP) +
            (1 - α k) * scalarMean (ω uM ⬝ᵥ Hk k uM) (ω uP ⬝ᵥ Hk k uP) *
              scalarJump (gk k uM) (gk k uP)))
      (ncMultiConvexNumericalEntropyFlux α ω f F Hk HkNum gk fNum) where
  DPlus uM uP := f uP - fNum uM uP +
    ∑ k : Fin K,
      ((α k / 2) • (scalarJump (gk k uM) (gk k uP) • HkNum k uM uP) +
        ((1 - α k) / 2) • (scalarJump (gk k uM) (gk k uP) • Hk k uP))
  DMinus uM uP := fNum uM uP - f uM +
    ∑ k : Fin K,
      ((α k / 2) • (scalarJump (gk k uM) (gk k uP) • HkNum k uM uP) +
        ((1 - α k) / 2) • (scalarJump (gk k uM) (gk k uP) • Hk k uM))
  dPlus_diag u hu := by simp [hf.apply hu]
  dMinus_diag u hu := by simp [hf.apply hu]
  cell_eq uM u0 uP := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum :
        (∑ x : Fin K,
            (α x / 2 * (scalarJump (gk x uM) (gk x u0) * HkNum x uM u0 i) +
              (1 - α x) / 2 * (scalarJump (gk x uM) (gk x u0) * Hk x u0 i))) +
          ∑ x : Fin K,
            (α x / 2 * (scalarJump (gk x u0) (gk x uP) * HkNum x u0 uP i) +
              (1 - α x) / 2 * (scalarJump (gk x u0) (gk x uP) * Hk x u0 i)) =
        ∑ x : Fin K,
          (α x / 2 * (scalarJump (gk x u0) (gk x uP) * HkNum x u0 uP i +
              scalarJump (gk x uM) (gk x u0) * HkNum x uM u0 i) +
            (1 - α x) / 2 * ((scalarJump (gk x u0) (gk x uP) +
              scalarJump (gk x uM) (gk x u0)) * Hk x u0 i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  res_eq uM uP := by
    simp only [scalarJump_apply, fluxPotential_apply, vecJump_apply, vecMean_dotProduct,
      scalarMean_apply, dotProduct_add, dotProduct_sub, dotProduct_sum, dotProduct_smul,
      sub_dotProduct, smul_eq_mul]
    have hsum :
        (∑ x : Fin K,
            (α x / 2 * ((gk x uP - gk x uM) * (ω uP ⬝ᵥ HkNum x uM uP)) +
              (1 - α x) / 2 * ((gk x uP - gk x uM) * (ω uP ⬝ᵥ Hk x uP)))) +
          ∑ x : Fin K,
            (α x / 2 * ((gk x uP - gk x uM) * (ω uM ⬝ᵥ HkNum x uM uP)) +
              (1 - α x) / 2 * ((gk x uP - gk x uM) * (ω uM ⬝ᵥ Hk x uM))) =
        ∑ x : Fin K,
          (α x * ((ω uP ⬝ᵥ HkNum x uM uP + ω uM ⬝ᵥ HkNum x uM uP) / 2) * (gk x uP - gk x uM) +
            (1 - α x) * ((ω uP ⬝ᵥ Hk x uP + ω uM ⬝ᵥ Hk x uM) / 2) * (gk x uP - gk x uM)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  flux_eq uM uP := by
    simp only [fluctuationNumericalEntropyFlux_apply, ncMultiConvexNumericalEntropyFlux_apply,
      tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, vecJump_dotProduct, scalarMean_apply,
      scalarJump_apply, dotProduct_add, dotProduct_sub, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    have hsum :
        2⁻¹ * ∑ x : Fin K,
            (α x / 2 * ((gk x uP - gk x uM) * (ω uM ⬝ᵥ HkNum x uM uP)) +
              (1 - α x) / 2 * ((gk x uP - gk x uM) * (ω uM ⬝ᵥ Hk x uM))) -
          2⁻¹ * ∑ x : Fin K,
            (α x / 2 * ((gk x uP - gk x uM) * (ω uP ⬝ᵥ HkNum x uM uP)) +
              (1 - α x) / 2 * ((gk x uP - gk x uM) * (ω uP ⬝ᵥ Hk x uP))) =
        -∑ x : Fin K,
          (α x / 4 * (ω uP ⬝ᵥ HkNum x uM uP - ω uM ⬝ᵥ HkNum x uM uP) * (gk x uP - gk x uM) +
            (1 - α x) / 4 * (ω uP ⬝ᵥ Hk x uP - ω uM ⬝ᵥ Hk x uM) * (gk x uP - gk x uM)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- Consistency of `ncMultiConvexNumericalEntropyFlux` with `F` when `fNum` is consistent. -/
theorem isConsistentFlux_ncMultiConvexNumericalEntropyFlux {n K : ℕ} {Y : Set (Fin n → ℝ)}
    (α : Fin K → ℝ) {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) :
    IsConsistentFlux Y F (ncMultiConvexNumericalEntropyFlux α ω f F Hk HkNum gk fNum) :=
  (multiConvexReduction α ω f F Hk HkNum gk fNum hf).isConsistentFlux

/-- Necessary and sufficient characterization of finite-volume entropy stability for
`fvNCMultiConvexCellRHS`. -/
theorem fvNCMultiConvex_isFVEntropyStable_iff {n K : ℕ} {Y : Set (Fin n → ℝ)} (α : Fin K → ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk) ↔
      IsNCMultiConvexEntropyStable Y α ω f F Hk HkNum gk fNum := by
  simp_rw [fvNCMultiConvexCellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff]
  exact (multiConvexReduction α ω f F Hk HkNum gk fNum hf).ineq_iff

/-- Necessary and sufficient characterization of finite-volume entropy conservation for
`fvNCMultiConvexCellRHS`. -/
theorem fvNCMultiConvex_isFVEntropyConservative_iff {n K : ℕ} {Y : Set (Fin n → ℝ)}
    (α : Fin K → ℝ) {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk) ↔
      IsNCMultiConvexEntropyConservative Y α ω f F Hk HkNum gk fNum := by
  simp_rw [fvNCMultiConvexCellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff]
  exact (multiConvexReduction α ω f F Hk HkNum gk fNum hf).eq_iff

/-- Uniqueness of `ncMultiConvexNumericalEntropyFlux` for the multi-term scheme. -/
theorem algebraic_lemma_nc_multi_convex_unique_entropyFlux {n K : ℕ} {Y : Set (Fin n → ℝ)}
    (α : Fin K → ℝ) {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ)}
    {HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gk : Fin K → (Fin n → ℝ) → ℝ} {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : IsConsistentFlux Y f fNum) (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
        ∑ k : Fin K,
          ((α k / 2) • (scalarJump (gk k u0) (gk k uPlus) • HkNum k u0 uPlus +
              scalarJump (gk k uMinus) (gk k u0) • HkNum k uMinus u0) +
            ((1 - α k) / 2) • ((scalarJump (gk k u0) (gk k uPlus) +
              scalarJump (gk k uMinus) (gk k u0)) • Hk k u0))) =
        FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus =
        ncMultiConvexNumericalEntropyFlux α ω f F Hk HkNum gk fNum uMinus uPlus :=
  (multiConvexReduction α ω f F Hk HkNum gk fNum hf).unique_entropyFlux hFcons heq

end GeneralizedLinearCombination

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- Positive intended-domain non-vacuity check on `Fin 2 → ℝ`: the coupled Burgers nonconservative
system (`∂_t u + u ∂_x(u + v) = 0`, `∂_t v + v ∂_x(u + v) = 0`) with entropy `U = (u + v)² / 2`,
entropy flux `F = (u + v)³ / 3`, arithmetic-mean matrix flux `arithmeticMeanFlux H`, and split
parameter `α = 2 / 3` satisfies `IsNCConvexEntropyConservative` on `Set.univ`. -/
theorem coupledBurgers_isNCConvexEntropyConservative :
    IsNCConvexEntropyConservative (Set.univ : Set (Fin 2 → ℝ)) (2 / 3)
      (fun u _ ↦ u 0 + u 1) (fun _ ↦ 0) (fun u ↦ (u 0 + u 1) ^ 3 / 3)
      (fun u ↦ Matrix.diagonal u) (fun u _ ↦ u 0 + u 1) (fun _ _ ↦ 0)
      (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) := by
  rw [isNCConvexEntropyConservative_iff]
  intro uMinus _ uPlus _
  simp only [vecJump_apply, vecMean_apply, arithmeticMeanFlux_apply, scalarJump_apply,
    fluxPotential_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.diagonal_transpose,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    one_ne_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue, Pi.zero_apply]
  ring

/-- Consequently, the three-point finite-volume scheme `fvNCConvexCellRHS` for the coupled Burgers
system with `α = 2 / 3` and arithmetic-mean matrix flux is genuinely entropy-conservative on
`Set.univ`. -/
theorem coupledBurgers_fvNCConvex_isFVEntropyConservative :
    IsFVEntropyConservative (Set.univ : Set (Fin 2 → ℝ))
      (fun u _ ↦ u 0 + u 1) (fun u ↦ (u 0 + u 1) ^ 3 / 3)
      (fun Δx ↦ fvNCConvexCellRHS Δx (2 / 3) (fun _ _ ↦ 0) (fun u ↦ Matrix.diagonal u)
        (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) (fun u _ ↦ u 0 + u 1)) := by
  have hcons : IsConsistentFlux (Set.univ : Set (Fin 2 → ℝ))
      (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (fun _ _ ↦ (0 : Fin 2 → ℝ)) := by
    rw [isConsistentFlux_iff]
    intro _ _
    rfl
  rw [th_ec_linear_combination_ec (2 / 3) (fun u ↦ Matrix.diagonal u)
    (fun u _ ↦ u 0 + u 1) (arithmeticMeanFlux fun u ↦ Matrix.diagonal u) hcons]
  exact coupledBurgers_isNCConvexEntropyConservative

/-- Sharpness witness for the linear-combination entropy condition: for the scalar nonconservative
monomial equation `∂_t u + u² ∂_x(u²) = 0` (`f = 0`, `H(u) = u²`, `g(u) = u²`, `ω(u) = u`,
`F(u) = (2 / 5) u⁵`), no parameter `α ∈ ℝ` and two-point matrix flux `HNum` can satisfy
`IsNCConvexEntropyConservative` on `Set.univ`, as witnessed by `uMinus = -1` and `uPlus = 1`. -/
theorem not_exists_alpha_hNum_even_monomial_u2_dx_u2 :
    ¬ ∃ (α : ℝ) (HNum : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ),
        IsNCConvexEntropyConservative (Set.univ : Set (Fin 1 → ℝ)) α
          id (fun _ ↦ 0) (fun u ↦ (2 / 5 : ℝ) * (u 0) ^ 5)
          (fun u ↦ Matrix.of fun _ _ ↦ (u 0) ^ 2) (fun u _ ↦ (u 0) ^ 2) (fun _ _ ↦ 0) HNum := by
  rintro ⟨α, HNum, hEC⟩
  have h := hEC (fun _ ↦ -1) trivial (fun _ ↦ 1) trivial
  simp only [vecJump_apply, vecMean_apply, scalarJump_apply, fluxPotential_apply, id_eq,
    Fin.sum_univ_one, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue] at h
  norm_num at h

end NonVacuityAndSharpness

end Papers.arxiv_2603_18978
