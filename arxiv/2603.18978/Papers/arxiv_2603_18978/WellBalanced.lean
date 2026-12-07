module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_18978.ShallowWaterAndMHD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steady States and Well-Balanced Finite-Volume Schemes

Formalization of the continuous steady-state definition, finite-volume well-balancedness,
algebraic two-point characterization, and Table 3 equivalences in Section 6.1 of
Artiano–Ranocha (`arXiv:2603.18978v3`) under standard Lean axioms. The curvilinear SBP
well-balancedness theorems (Theorem 6.6) and curved 2D GLL witnesses reside in
`Papers.arxiv_2603_18978.WellBalancedCurvilinear`.

## Main declarations

* **Continuous steady states and finite-volume well-balancedness**:
  `IsSteadyStateNC`, `IsSteadyStateNC1D`, `isSteadyStateNC1D_const`,
  `isSteadyStateNC1D_sw_lakeAtRest`, `IsFVWellBalanced`, `isFVWellBalanced_neg_inv_smul_iff`.
* **Algebraic two-point well-balanced characterization**:
  `IsNCConvexWellBalancedRight`, `IsNCConvexWellBalancedLeft`, `IsNCConvexWellBalanced`,
  `IsNCConvexWellBalancedRight.isNCConvexWellBalancedLeft_of_symm`, `algebraic_wb`,
  `well_balanced_fluxes`.
* **Table 3 characterizations and Form 2 analysis**:
  `fvNCForm1_isFVWellBalanced_iff`, `fvNCForm1_isFVWellBalanced_iff_right_of_symm`,
  `fvNCForm2_isFVWellBalanced_iff`, `fvNCForm2_isFVWellBalanced_iff_right_of_symm`,
  `not_table_wb_form2_printed_of_mulVec_ne_zero`, `table_wb_form2_printed_condition_false_sw`,
  `fvNCForm3_isFVWellBalanced_iff`, `fvNCForm3_isFVWellBalanced_iff_right_of_symm`,
  `fvNCForm4_isFVWellBalanced_iff`, `fvNCForm4_isFVWellBalanced_iff_right_of_symm`,
  `fvFluctuation_isFVWellBalanced_iff`, `fvFluctuation_isFVWellBalanced_iff_right_of_antisymm`.

## Source correspondence

* `6_sbp_curvilinear.tex`:
  - Definition 6.2 (`steady_state_definition`, lines 149–154):
    `IsSteadyStateNC`, `IsSteadyStateNC1D`, `isSteadyStateNC1D_const`,
    `isSteadyStateNC1D_sw_lakeAtRest`.
  - Definition 6.3 (`finite_volume_wb`, lines 162–165):
    `IsFVWellBalanced`, `isFVWellBalanced_neg_inv_smul_iff`.
  - Lemma 6.4 and Eq. (240) (lines 168–212):
    `IsNCConvexWellBalancedRight`, `IsNCConvexWellBalancedLeft`, `IsNCConvexWellBalanced`,
    `algebraic_wb`.
  - Theorem 6.5 (lines 214–229): `well_balanced_fluxes`.
  - Table 3 (lines 263–293):
    `fvNCForm1_isFVWellBalanced_iff`, `fvNCForm2_isFVWellBalanced_iff`,
    `not_table_wb_form2_printed_of_mulVec_ne_zero`, `table_wb_form2_printed_condition_false_sw`,
    `fvNCForm3_isFVWellBalanced_iff`, `fvNCForm4_isFVWellBalanced_iff`,
    `fvFluctuation_isFVWellBalanced_iff`.

## Formalization Notes

1. **Table 3, Row 2 (Form 2 condition, `6_sbp_curvilinear.tex:282-283`)**: In `arXiv:2603.18978v3`,
   the right-interface well-balanced condition for Form 2 is printed as
   `f^{num}(u_i, u_{i+1}) + H(u_i) g^{num}(u_i, u_{i+1}) = f(u_i)`, omitting `-H(u_i) g(u_i)`.
   Theorem `not_table_wb_form2_printed_of_mulVec_ne_zero` shows that no consistent flux pair
   `(f^{num}, g^{num})` can satisfy the printed condition whenever `H(u) g(u) ≠ 0`, and
   `table_wb_form2_printed_condition_false_sw` gives a lake-at-rest shallow-water counterexample.
   Theorem `fvNCForm2_isFVWellBalanced_iff` proves the sharp repaired equivalence with
   right-interface condition `f^{num}(u_-, u_+) + H(u_-) (g^{num}(u_-, u_+) - g(u_-)) = f(u_-)`.

2. **Table 3, Row 5 (fluctuation superscript convention, `6_sbp_curvilinear.tex:290` vs
   `1_introduction.tex:43-48`)**: Eq. (4) and Section 3 write the fluctuation form as
   `(D^+(u_{i-1}, u_i) + D^-(u_i, u_{i+1})) / Δx_i`, placing `D^-` on the right interface, whereas
   Table 3 Row 5 swaps the superscripts to `(D^-(u_{i-1}, u_i) + D^+(u_i, u_{i+1})) / Δx_i` with
   right-interface condition `D^+(u_i, u_{i+1}) = 0`. Theorems `fvFluctuation_isFVWellBalanced_iff`
   and `fvFluctuation_isFVWellBalanced_iff_right_of_antisymm` follow Eq. (4) (`DPlus` left,
   `DMinus` right), so the right-interface condition is `DMinus uMinus uPlus = 0`.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Continuous Steady States and Finite-Volume Well-Balancedness -/

section SteadyStatesAndFV

variable {d n m : ℕ}

/-- Continuous steady state of a `d`-dimensional nonconservative hyperbolic system on
`ℝ^d × (0, ∞)` taking values in `Y`: `u(x, ·)` is differentiable in `t` with `∂_t u = 0`, each
`y ↦ f_j(u(y, t))` and `y ↦ g_j(u(y, t))` is Fréchet differentiable at `x`, and
`∑ j, (∂_{x_j} f_j(u) + H_j(u) ∂_{x_j} g_j(u)) = 0`. -/
@[expose] def IsSteadyStateNC (Y : Set (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : (Fin d → ℝ) → ℝ → Fin n → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (t : ℝ), 0 < t →
    u x t ∈ Y ∧
      HasDerivAt (fun τ ↦ u x τ) 0 t ∧
      (∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ f j (u y t)) x) ∧
      (∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ g j (u y t)) x) ∧
      ∑ j : Fin d, (fderiv ℝ (fun y ↦ f j (u y t)) x (Pi.single j 1) +
        H j (u x t) *ᵥ fderiv ℝ (fun y ↦ g j (u y t)) x (Pi.single j 1)) = 0

theorem isSteadyStateNC_def (Y : Set (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : (Fin d → ℝ) → ℝ → Fin n → ℝ) :
    IsSteadyStateNC Y f H g u =
      ∀ (x : Fin d → ℝ) (t : ℝ), 0 < t →
        u x t ∈ Y ∧
          HasDerivAt (fun τ ↦ u x τ) 0 t ∧
          (∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ f j (u y t)) x) ∧
          (∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ g j (u y t)) x) ∧
          ∑ j : Fin d, (fderiv ℝ (fun y ↦ f j (u y t)) x (Pi.single j 1) +
            H j (u x t) *ᵥ fderiv ℝ (fun y ↦ g j (u y t)) x (Pi.single j 1)) = 0 := rfl

@[simp, grind =]
theorem isSteadyStateNC_iff (Y : Set (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (u : (Fin d → ℝ) → ℝ → Fin n → ℝ) :
    IsSteadyStateNC Y f H g u ↔
      ∀ (x : Fin d → ℝ) (t : ℝ), 0 < t →
        u x t ∈ Y ∧
          HasDerivAt (fun τ ↦ u x τ) 0 t ∧
          (∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ f j (u y t)) x) ∧
          (∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ g j (u y t)) x) ∧
          ∑ j : Fin d, (fderiv ℝ (fun y ↦ f j (u y t)) x (Pi.single j 1) +
            H j (u x t) *ᵥ fderiv ℝ (fun y ↦ g j (u y t)) x (Pi.single j 1)) = 0 := Iff.rfl

/-- Every spatially and temporally constant state in `Y` satisfies `IsSteadyStateNC`. -/
theorem isSteadyStateNC_const {Y : Set (Fin n → ℝ)}
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    {u₀ : Fin n → ℝ} (hu₀ : u₀ ∈ Y) :
    IsSteadyStateNC Y f H g (fun _ _ ↦ u₀) := by
  intro x t _
  refine ⟨hu₀, hasDerivAt_const t u₀, fun j ↦ differentiableAt_const (f j u₀),
    fun j ↦ differentiableAt_const (g j u₀), ?_⟩
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [fderiv_const_apply (f j u₀), fderiv_const_apply (g j u₀)]
  simp

/-- One-dimensional continuous steady state of `∂_t u + ∂_x f(u) + H(u) ∂_x g(u) = 0` on
`ℝ × (0, ∞)` taking values in `Y`, with explicit temporal and spatial differentiability. -/
@[expose] def IsSteadyStateNC1D (Y : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (u : ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ (x t : ℝ), 0 < t →
    u x t ∈ Y ∧
      HasDerivAt (fun τ ↦ u x τ) 0 t ∧
      DifferentiableAt ℝ (fun ξ ↦ f (u ξ t)) x ∧
      DifferentiableAt ℝ (fun ξ ↦ g (u ξ t)) x ∧
      deriv (fun ξ ↦ f (u ξ t)) x + H (u x t) *ᵥ deriv (fun ξ ↦ g (u ξ t)) x = 0

theorem isSteadyStateNC1D_def (Y : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (u : ℝ → ℝ → Fin n → ℝ) :
    IsSteadyStateNC1D Y f H g u =
      ∀ (x t : ℝ), 0 < t →
        u x t ∈ Y ∧
          HasDerivAt (fun τ ↦ u x τ) 0 t ∧
          DifferentiableAt ℝ (fun ξ ↦ f (u ξ t)) x ∧
          DifferentiableAt ℝ (fun ξ ↦ g (u ξ t)) x ∧
          deriv (fun ξ ↦ f (u ξ t)) x + H (u x t) *ᵥ deriv (fun ξ ↦ g (u ξ t)) x = 0 := rfl

@[simp, grind =]
theorem isSteadyStateNC1D_iff (Y : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (u : ℝ → ℝ → Fin n → ℝ) :
    IsSteadyStateNC1D Y f H g u ↔
      ∀ (x t : ℝ), 0 < t →
        u x t ∈ Y ∧
          HasDerivAt (fun τ ↦ u x τ) 0 t ∧
          DifferentiableAt ℝ (fun ξ ↦ f (u ξ t)) x ∧
          DifferentiableAt ℝ (fun ξ ↦ g (u ξ t)) x ∧
          deriv (fun ξ ↦ f (u ξ t)) x + H (u x t) *ᵥ deriv (fun ξ ↦ g (u ξ t)) x = 0 := Iff.rfl

/-- Every spatially and temporally constant state in `Y` satisfies `IsSteadyStateNC1D`. -/
theorem isSteadyStateNC1D_const {Y : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {u₀ : Fin n → ℝ} (hu₀ : u₀ ∈ Y) :
    IsSteadyStateNC1D Y f H g (fun _ _ ↦ u₀) := by
  intro x t _
  refine ⟨hu₀, hasDerivAt_const t u₀, differentiableAt_const (f u₀),
    differentiableAt_const (g u₀), ?_⟩
  rw [deriv_const x (f u₀), deriv_const x (g u₀), Matrix.mulVec_zero, add_zero]

/-- Intended-domain continuous steady-state witness: every differentiable 1D lake-at-rest profile
`u(x, t) = (H₀ - b(x), 0, b(x))` with `b(x) < H₀` satisfies `IsSteadyStateNC1D` for the 1D
shallow-water equations. -/
theorem isSteadyStateNC1D_sw_lakeAtRest (g_grav H₀ : ℝ) {b : ℝ → ℝ}
    (hb : Differentiable ℝ b) (hpos : ∀ x : ℝ, b x < H₀) :
    IsSteadyStateNC1D swDomain (swFlux g_grav) (swNCMat g_grav) swNCVar
      (fun x _ ↦ ![H₀ - b x, 0, b x]) := by
  intro x t _
  have hdiff : HasDerivAt (fun ξ ↦ H₀ - b ξ) (-deriv b x) x :=
    (hb x).hasDerivAt.const_sub H₀
  have hsq : HasDerivAt (fun ξ ↦ (1 / 2) * g_grav * (H₀ - b ξ) ^ 2)
      (-g_grav * (H₀ - b x) * deriv b x) x := by
    have hpow := (hdiff.pow 2).const_mul ((1 / 2 : ℝ) * g_grav)
    convert hpow using 1; ring
  have hfx : HasDerivAt (fun ξ ↦ swFlux g_grav ![H₀ - b ξ, 0, b ξ])
      ![0, -g_grav * (H₀ - b x) * deriv b x, 0] x := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [swFlux_apply] using hasDerivAt_const x (0 : ℝ)
    · simpa [swFlux_apply, swVel_apply] using hsq
    · simpa [swFlux_apply] using hasDerivAt_const x (0 : ℝ)
  have hgx : HasDerivAt (fun ξ ↦ swNCVar ![H₀ - b ξ, 0, b ξ]) ![deriv b x] x := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    simpa [swNCVar_apply] using (hb x).hasDerivAt
  refine ⟨by simp [mem_swDomain, sub_pos.mpr (hpos x)], hasDerivAt_const t _,
    hfx.differentiableAt, hgx.differentiableAt, ?_⟩
  rw [hfx.deriv, hgx.deriv]
  ext i; fin_cases i <;>
    simp only [Pi.add_apply, Pi.zero_apply, swNCMat_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- A three-point finite-volume semi-discretization `cellRHS` is well-balanced on a set of steady-
state values `S` if `cellRHS Δx uMinus u0 uPlus = 0` for every `Δx > 0` and all
`uMinus, u0, uPlus ∈ S`. -/
@[expose] def IsFVWellBalanced (S : Set (Fin n → ℝ))
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ Δx > 0, ∀ uMinus ∈ S, ∀ u0 ∈ S, ∀ uPlus ∈ S, cellRHS Δx uMinus u0 uPlus = 0

theorem isFVWellBalanced_def (S : Set (Fin n → ℝ))
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsFVWellBalanced S cellRHS =
      ∀ Δx > 0, ∀ uMinus ∈ S, ∀ u0 ∈ S, ∀ uPlus ∈ S, cellRHS Δx uMinus u0 uPlus = 0 := rfl

@[simp, grind =]
theorem isFVWellBalanced_iff (S : Set (Fin n → ℝ))
    (cellRHS : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsFVWellBalanced S cellRHS ↔
      ∀ Δx > 0, ∀ uMinus ∈ S, ∀ u0 ∈ S, ∀ uPlus ∈ S, cellRHS Δx uMinus u0 uPlus = 0 := Iff.rfl

/-- Scaling reduction of `IsFVWellBalanced` for any three-point operator of the form
`-(Δx⁻¹) • cellDiff uMinus u0 uPlus`, eliminating the positive cell width `Δx > 0`. -/
theorem isFVWellBalanced_neg_inv_smul_iff (S : Set (Fin n → ℝ))
    (cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) :
    IsFVWellBalanced S (fun Δx uMinus u0 uPlus ↦ -(Δx⁻¹) • cellDiff uMinus u0 uPlus) ↔
      ∀ uMinus ∈ S, ∀ u0 ∈ S, ∀ uPlus ∈ S, cellDiff uMinus u0 uPlus = 0 := by
  rw [isFVWellBalanced_iff]
  refine ⟨fun h uMinus huM u0 hu0 uPlus huP ↦ ?_, fun h Δx _ uMinus huM u0 hu0 uPlus huP ↦ ?_⟩
  · have h1 := h 1 zero_lt_one uMinus huM u0 hu0 uPlus huP
    simpa [inv_one] using h1
  · rw [h uMinus huM u0 hu0 uPlus huP, smul_zero]

end SteadyStatesAndFV

/-! ### 2. Algebraic Well-Balanced Characterization -/

section AlgebraicWellBalanced

variable {n m : ℕ}

/-- Right-interface two-point well-balanced condition for the `α`-linear-combination scheme on `S`:
`fNum(u_-, u_+) + (α / 2) HNum(u_-, u_+) ⟦g⟧ + ((1 - α) / 2) H(u_-) ⟦g⟧ = f(u_-)`. -/
@[expose] def IsNCConvexWellBalancedRight (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ uMinus ∈ S, ∀ uPlus ∈ S,
    fNum uMinus uPlus +
        (α / 2) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) +
        ((1 - α) / 2) • (H uMinus *ᵥ vecJump (g uMinus) (g uPlus)) =
      f uMinus

theorem isNCConvexWellBalancedRight_def (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexWellBalancedRight S α f H g fNum HNum =
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus +
            (α / 2) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) +
            ((1 - α) / 2) • (H uMinus *ᵥ vecJump (g uMinus) (g uPlus)) =
          f uMinus := rfl

@[simp, grind =]
theorem isNCConvexWellBalancedRight_iff (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexWellBalancedRight S α f H g fNum HNum ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus +
            (α / 2) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) +
            ((1 - α) / 2) • (H uMinus *ᵥ vecJump (g uMinus) (g uPlus)) =
          f uMinus := Iff.rfl

/-- Left-interface two-point well-balanced condition for the `α`-linear-combination scheme on `S`:
`-fNum(u_-, u_+) + (α / 2) HNum(u_-, u_+) ⟦g⟧ + ((1 - α) / 2) H(u_+) ⟦g⟧ = -f(u_+)`. -/
@[expose] def IsNCConvexWellBalancedLeft (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ uMinus ∈ S, ∀ uPlus ∈ S,
    -fNum uMinus uPlus +
        (α / 2) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) +
        ((1 - α) / 2) • (H uPlus *ᵥ vecJump (g uMinus) (g uPlus)) =
      -f uPlus

theorem isNCConvexWellBalancedLeft_def (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexWellBalancedLeft S α f H g fNum HNum =
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        -fNum uMinus uPlus +
            (α / 2) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) +
            ((1 - α) / 2) • (H uPlus *ᵥ vecJump (g uMinus) (g uPlus)) =
          -f uPlus := rfl

@[simp, grind =]
theorem isNCConvexWellBalancedLeft_iff (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexWellBalancedLeft S α f H g fNum HNum ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        -fNum uMinus uPlus +
            (α / 2) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) +
            ((1 - α) / 2) • (H uPlus *ᵥ vecJump (g uMinus) (g uPlus)) =
          -f uPlus := Iff.rfl

/-- Combined right- and left-interface two-point well-balanced condition for the `α`-linear-
combination scheme on `S`. -/
@[expose] def IsNCConvexWellBalanced (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsNCConvexWellBalancedRight S α f H g fNum HNum ∧
    IsNCConvexWellBalancedLeft S α f H g fNum HNum

theorem isNCConvexWellBalanced_def (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexWellBalanced S α f H g fNum HNum =
      (IsNCConvexWellBalancedRight S α f H g fNum HNum ∧
        IsNCConvexWellBalancedLeft S α f H g fNum HNum) := rfl

@[simp, grind =]
theorem isNCConvexWellBalanced_iff (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsNCConvexWellBalanced S α f H g fNum HNum ↔
      IsNCConvexWellBalancedRight S α f H g fNum HNum ∧
        IsNCConvexWellBalancedLeft S α f H g fNum HNum := Iff.rfl

/-- Symmetry reduction: whenever `fNum` and `HNum` are symmetric on `S`, the right-interface
well-balanced condition implies the left-interface well-balanced condition. -/
theorem IsNCConvexWellBalancedRight.isNCConvexWellBalancedLeft_of_symm
    {S : Set (Fin n → ℝ)} {α : ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hR : IsNCConvexWellBalancedRight S α f H g fNum HNum)
    (hfsym : IsSymmetricFlux S fNum) (hHsym : IsSymmetricFlux S HNum) :
    IsNCConvexWellBalancedLeft S α f H g fNum HNum := by
  intro uMinus huM uPlus huP
  have hswap := hR uPlus huP uMinus huM
  rw [hfsym.apply huP huM, hHsym.apply huP huM, vecJump_swap, Matrix.mulVec_neg,
    Matrix.mulVec_neg] at hswap
  ext c
  have hc := congr_fun hswap c
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hc ⊢
  linarith

/-- Algebraic well-balanced characterization: for any flux `fNum` consistent with `f` on `S`, the
three-point `α`-linear-combination spatial residual vanishes identically on `S³` if and only if
both two-point well-balanced interface conditions hold on `S²`. -/
theorem algebraic_wb {S : Set (Fin n → ℝ)} (α : ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hfcons : IsConsistentFlux S f fNum) :
    (∀ uMinus ∈ S, ∀ u0 ∈ S, ∀ uPlus ∈ S,
        fNum u0 uPlus - fNum uMinus u0 +
            (α / 2) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
              HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)) +
            ((1 - α) / 2) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
              H u0 *ᵥ vecJump (g uMinus) (g u0)) = 0) ↔
      IsNCConvexWellBalanced S α f H g fNum HNum := by
  rw [isNCConvexWellBalanced_iff]
  constructor
  · intro h
    refine ⟨fun uMinus huM uPlus huP ↦ ?_, fun uMinus huM uPlus huP ↦ ?_⟩
    · have hM := h uMinus huM uMinus huM uPlus huP
      rw [hfcons.apply huM, vecJump_self, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero,
        add_zero] at hM
      ext c
      have hc := congr_fun hM c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc ⊢
      linarith
    · have hP := h uMinus huM uPlus huP uPlus huP
      rw [hfcons.apply huP, vecJump_self, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add,
        zero_add] at hP
      ext c
      have hc := congr_fun hP c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
        smul_eq_mul] at hc ⊢
      linarith
  · rintro ⟨hR, hL⟩ uMinus huM u0 hu0 uPlus huP
    have h1 := hR u0 hu0 uPlus huP
    have h2 := hL uMinus huM u0 hu0
    ext c
    have hc1 := congr_fun h1 c
    have hc2 := congr_fun h2 c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul] at hc1 hc2 ⊢
    linear_combination hc1 + hc2

/-- Finite-volume well-balanced characterization: the `α`-linear-combination scheme
`fvNCConvexCellRHS` is well-balanced on `S` if and only if
`IsNCConvexWellBalanced S α f H g fNum HNum`. -/
theorem well_balanced_fluxes {S : Set (Fin n → ℝ)} (α : ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hfcons : IsConsistentFlux S f fNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCConvexCellRHS Δx α fNum H HNum g) ↔
      IsNCConvexWellBalanced S α f H g fNum HNum := by
  simp_rw [fvNCConvexCellRHS_def]
  rw [isFVWellBalanced_neg_inv_smul_iff]
  exact algebraic_wb α H g HNum hfcons

end AlgebraicWellBalanced

/-! ### 3. Well-Balanced Characterizations for Forms 1–4 and Fluctuation Form -/

section TableWB

variable {n m : ℕ}

/-- Form 1 finite-volume well-balanced characterization for `fvNCForm1CellRHS`. -/
theorem fvNCForm1_isFVWellBalanced_iff {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm1CellRHS Δx fNum H g) ↔
      (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          fNum uMinus uPlus + (2⁻¹ : ℝ) • (H uMinus *ᵥ vecJump (g uMinus) (g uPlus)) = f uMinus) ∧
        (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          -fNum uMinus uPlus + (2⁻¹ : ℝ) • (H uPlus *ᵥ vecJump (g uMinus) (g uPlus)) =
            -f uPlus) := by
  have h0 : (fun Δx ↦ fvNCForm1CellRHS Δx fNum H g) =
      (fun Δx ↦ fvNCConvexCellRHS Δx 0 fNum H (fun _ _ ↦ 0) g) := by
    funext Δx uM u0 uP; exact (fvNCConvexCellRHS_zero Δx fNum H (fun _ _ ↦ 0) g uM u0 uP).symm
  rw [h0, well_balanced_fluxes 0 H g (fun _ _ ↦ 0) hfcons]
  simp [isNCConvexWellBalanced_iff, isNCConvexWellBalancedRight_iff,
    isNCConvexWellBalancedLeft_iff, one_div]

/-- Symmetric-flux Form 1 well-balanced characterization: when `fNum` is symmetric on `S`, the
right-interface condition alone is necessary and sufficient. -/
theorem fvNCForm1_isFVWellBalanced_iff_right_of_symm {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) (hfsym : IsSymmetricFlux S fNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm1CellRHS Δx fNum H g) ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus + (2⁻¹ : ℝ) • (H uMinus *ᵥ vecJump (g uMinus) (g uPlus)) = f uMinus := by
  rw [fvNCForm1_isFVWellBalanced_iff H g hfcons]
  refine ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun uMinus huM uPlus huP ↦ ?_⟩⟩
  have hswap := hR uPlus huP uMinus huM
  rw [hfsym.apply huP huM, vecJump_swap, Matrix.mulVec_neg] at hswap
  ext c
  have hc := congr_fun hswap c
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hc ⊢
  linarith

/-- Form 2 finite-volume well-balanced characterization (sharp repaired form): for consistent `fNum`
and `gNum`, `fvNCForm2CellRHS` is well-balanced on `S` if and only if
`fNum(u_-, u_+) + H(u_-) (gNum(u_-, u_+) - g(u_-)) = f(u_-)` and
`-fNum(u_-, u_+) - H(u_+) (gNum(u_-, u_+) - g(u_+)) = -f(u_+)` on `S²`. -/
theorem fvNCForm2_isFVWellBalanced_iff {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) (hgcons : IsConsistentFlux S g gNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm2CellRHS Δx fNum H gNum) ↔
      (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          fNum uMinus uPlus + H uMinus *ᵥ (gNum uMinus uPlus - g uMinus) = f uMinus) ∧
        (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          -fNum uMinus uPlus - H uPlus *ᵥ (gNum uMinus uPlus - g uPlus) = -f uPlus) := by
  rw [show (fun Δx ↦ fvNCForm2CellRHS Δx fNum H gNum) =
      fun Δx uM u0 uP ↦ -(Δx⁻¹) • (fNum u0 uP - fNum uM u0 +
        (H u0 *ᵥ gNum u0 uP - H u0 *ᵥ gNum uM u0)) by rfl,
    isFVWellBalanced_neg_inv_smul_iff]
  constructor
  · intro h
    refine ⟨fun uMinus huM uPlus huP ↦ ?_, fun uMinus huM uPlus huP ↦ ?_⟩
    · have hM := h uMinus huM uMinus huM uPlus huP
      rw [hfcons.apply huM, hgcons.apply huM, ← Matrix.mulVec_sub] at hM
      ext c
      have hc := congr_fun hM c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hc ⊢
      linarith
    · have hP := h uMinus huM uPlus huP uPlus huP
      rw [hfcons.apply huP, hgcons.apply huP] at hP
      ext c
      have hc := congr_fun hP c
      rw [Matrix.mulVec_sub]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hc ⊢
      linarith
  · rintro ⟨hR, hL⟩ uMinus huM u0 hu0 uPlus huP
    have h1 := hR u0 hu0 uPlus huP
    have h2 := hL uMinus huM u0 hu0
    rw [Matrix.mulVec_sub] at h1 h2
    ext c
    have hc1 := congr_fun h1 c
    have hc2 := congr_fun h2 c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hc1 hc2 ⊢
    linear_combination hc1 + hc2

/-- Symmetric-flux Form 2 well-balanced characterization (sharp repair): when `fNum` and `gNum` are
symmetric on `S`, the repaired right-interface condition alone is necessary and sufficient. -/
theorem fvNCForm2_isFVWellBalanced_iff_right_of_symm {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) (hgcons : IsConsistentFlux S g gNum)
    (hfsym : IsSymmetricFlux S fNum) (hgsym : IsSymmetricFlux S gNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm2CellRHS Δx fNum H gNum) ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus + H uMinus *ᵥ (gNum uMinus uPlus - g uMinus) = f uMinus := by
  rw [fvNCForm2_isFVWellBalanced_iff H hfcons hgcons]
  refine ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun uMinus huM uPlus huP ↦ ?_⟩⟩
  have hswap := hR uPlus huP uMinus huM
  rw [hfsym.apply huP huM, hgsym.apply huP huM] at hswap
  ext c
  have hc := congr_fun hswap c
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hc ⊢
  linarith

/-- General obstruction for the printed Form 2 well-balanced condition
`fNum(u_-, u_+) + H(u_-) gNum(u_-, u_+) = f(u_-)`: whenever `fNum` and `gNum` are consistent on `S`
and some `u ∈ S` satisfies `H(u) *ᵥ g(u) ≠ 0`, the printed condition fails on `(u, u)`. -/
theorem not_table_wb_form2_printed_of_mulVec_ne_zero {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) (hgcons : IsConsistentFlux S g gNum)
    {u : Fin n → ℝ} (hu : u ∈ S) (hHg : H u *ᵥ g u ≠ 0) :
    ¬ (∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus + H uMinus *ᵥ gNum uMinus uPlus = f uMinus) := by
  intro hprinted
  have hdiag := hprinted u hu u hu
  rw [hfcons.apply hu, hgcons.apply hu] at hdiag
  apply hHg
  ext c
  have hc := congr_fun hdiag c
  simp only [Pi.add_apply, Pi.zero_apply] at hc ⊢
  linarith

/-- Concrete shallow-water lake-at-rest counterexample to the printed Form 2 well-balanced
condition: on the lake-at-rest steady-state set `S = {u | IsLakeAtRestSW 2 u}` with `g_grav = 1`,
`fNum = swNumFlux 1 0`, and `gNum = arithmeticMeanFlux swNCVar`, the Form 2 finite-volume scheme
is well-balanced on `S` (with consistent, symmetric, entropy-conservative fluxes on `swDomain`),
yet the printed Form 2 condition fails at `u = ![1, 0, 1] ∈ S`. -/
theorem table_wb_form2_printed_condition_false_sw :
    let S : Set (Fin 3 → ℝ) := {u | IsLakeAtRestSW 2 u}
    IsFVWellBalanced S
        (fun Δx ↦ fvNCForm2CellRHS Δx (swNumFlux 1 0) (swNCMat 1) (arithmeticMeanFlux swNCVar)) ∧
      ¬ (∀ uMinus ∈ S, ∀ uPlus ∈ S,
        swNumFlux 1 0 uMinus uPlus +
          swNCMat 1 uMinus *ᵥ arithmeticMeanFlux swNCVar uMinus uPlus = swFlux 1 uMinus) := by
  dsimp only
  have hsub : {u : Fin 3 → ℝ | IsLakeAtRestSW 2 u} ⊆ swDomain := fun _ hu ↦ hu.1
  constructor
  · intro Δx _ uMinus huM u0 hu0 uPlus huP
    dsimp only
    rw [fvNCForm2CellRHS_arithmeticMeanFlux_eq_form1,
      ← fvNCConvexCellRHS_zero Δx (swNumFlux 1 0) (swNCMat 1) (swNCNumMat 1) swNCVar]
    exact sw_fvNCConvex_wellBalanced Δx 1 0 2 huM hu0 huP
  · refine not_table_wb_form2_printed_of_mulVec_ne_zero
      ((isConsistentFlux_swNumFlux 1 0).mono hsub)
      (isConsistentFlux_arithmeticMeanFlux {u | IsLakeAtRestSW 2 u} swNCVar)
      (u := ![1, 0, 1]) (by simp [isLakeAtRestSW_iff]; norm_num) ?_
    intro hzero
    have h1 := congr_fun hzero 1
    simp [swNCMat_apply, swNCVar_apply, Matrix.mulVec, dotProduct] at h1

/-- Form 3 finite-volume well-balanced characterization for `fvNCForm3CellRHS`. -/
theorem fvNCForm3_isFVWellBalanced_iff {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hfcons : IsConsistentFlux S f fNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) ↔
      (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          fNum uMinus uPlus +
              (2⁻¹ : ℝ) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) = f uMinus) ∧
        (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          -fNum uMinus uPlus +
              (2⁻¹ : ℝ) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) = -f uPlus) := by
  have h1 : (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) =
      (fun Δx ↦ fvNCConvexCellRHS Δx 1 fNum (fun _ ↦ 0) HNum g) := by
    funext Δx uM u0 uP; exact (fvNCConvexCellRHS_one Δx fNum (fun _ ↦ 0) HNum g uM u0 uP).symm
  rw [h1, well_balanced_fluxes 1 (fun _ ↦ 0) g HNum hfcons]
  simp [isNCConvexWellBalanced_iff, isNCConvexWellBalancedRight_iff,
    isNCConvexWellBalancedLeft_iff, one_div]

/-- Symmetric-flux Form 3 well-balanced characterization: when `fNum` and `HNum` are symmetric on
`S`, the right-interface condition alone is necessary and sufficient. -/
theorem fvNCForm3_isFVWellBalanced_iff_right_of_symm {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : IsConsistentFlux S f fNum)
    (hfsym : IsSymmetricFlux S fNum) (hHsym : IsSymmetricFlux S HNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus +
          (2⁻¹ : ℝ) • (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) = f uMinus := by
  rw [fvNCForm3_isFVWellBalanced_iff g HNum hfcons]
  refine ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun uMinus huM uPlus huP ↦ ?_⟩⟩
  have hswap := hR uPlus huP uMinus huM
  rw [hfsym.apply huP huM, hHsym.apply huP huM, vecJump_swap, Matrix.mulVec_neg] at hswap
  ext c
  have hc := congr_fun hswap c
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hc ⊢
  linarith

/-- Form 4 finite-volume well-balanced characterization for `fvNCForm4CellRHS`. -/
theorem fvNCForm4_isFVWellBalanced_iff {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) (hHcons : IsConsistentFlux S H HNum)
    (hHgcons : IsConsistentFlux S (fun u ↦ H u *ᵥ g u) HgNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm4CellRHS Δx fNum HNum HgNum g) ↔
      (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          fNum uMinus uPlus + HgNum uMinus uPlus - HNum uMinus uPlus *ᵥ g uMinus = f uMinus) ∧
        (∀ uMinus ∈ S, ∀ uPlus ∈ S,
          -fNum uMinus uPlus - HgNum uMinus uPlus + HNum uMinus uPlus *ᵥ g uPlus = -f uPlus) := by
  rw [show (fun Δx ↦ fvNCForm4CellRHS Δx fNum HNum HgNum g) =
      fun Δx uM u0 uP ↦ -(Δx⁻¹) • (fNum u0 uP - fNum uM u0 + (HgNum u0 uP - HgNum uM u0) -
        (HNum u0 uP *ᵥ g u0 - HNum uM u0 *ᵥ g u0)) by rfl,
    isFVWellBalanced_neg_inv_smul_iff]
  constructor
  · intro h
    refine ⟨fun uMinus huM uPlus huP ↦ ?_, fun uMinus huM uPlus huP ↦ ?_⟩
    · have hM := h uMinus huM uMinus huM uPlus huP
      rw [hfcons.apply huM, hHcons.apply huM, hHgcons.apply huM] at hM
      ext c
      have hc := congr_fun hM c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hc ⊢
      linarith
    · have hP := h uMinus huM uPlus huP uPlus huP
      rw [hfcons.apply huP, hHcons.apply huP, hHgcons.apply huP] at hP
      ext c
      have hc := congr_fun hP c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hc ⊢
      linarith
  · rintro ⟨hR, hL⟩ uMinus huM u0 hu0 uPlus huP
    have h1 := hR u0 hu0 uPlus huP
    have h2 := hL uMinus huM u0 hu0
    ext c
    have hc1 := congr_fun h1 c
    have hc2 := congr_fun h2 c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hc1 hc2 ⊢
    linear_combination hc1 + hc2

/-- Symmetric-flux Form 4 well-balanced characterization: when `fNum`, `HNum`, and `HgNum` are
symmetric on `S`, the right-interface condition alone is necessary and sufficient. -/
theorem fvNCForm4_isFVWellBalanced_iff_right_of_symm {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) (hHcons : IsConsistentFlux S H HNum)
    (hHgcons : IsConsistentFlux S (fun u ↦ H u *ᵥ g u) HgNum)
    (hfsym : IsSymmetricFlux S fNum) (hHsym : IsSymmetricFlux S HNum)
    (hHgsym : IsSymmetricFlux S HgNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCForm4CellRHS Δx fNum HNum HgNum g) ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus + HgNum uMinus uPlus - HNum uMinus uPlus *ᵥ g uMinus = f uMinus := by
  rw [fvNCForm4_isFVWellBalanced_iff g hfcons hHcons hHgcons]
  refine ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun uMinus huM uPlus huP ↦ ?_⟩⟩
  have hswap := hR uPlus huP uMinus huM
  rw [hfsym.apply huP huM, hHsym.apply huP huM, hHgsym.apply huP huM] at hswap
  ext c
  have hc := congr_fun hswap c
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hc ⊢
  linarith

/-- Fluctuation-form finite-volume well-balanced characterization for
`fvFluctuationCellRHS Δx DPlus DMinus` under diagonal consistency `DPlus u u = 0` and
`DMinus u u = 0` on `S`. -/
theorem fvFluctuation_isFVWellBalanced_iff {S : Set (Fin n → ℝ)}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ S, DPlus u u = 0) (hDMinus : ∀ u ∈ S, DMinus u u = 0) :
    IsFVWellBalanced S (fun Δx ↦ fvFluctuationCellRHS Δx DPlus DMinus) ↔
      (∀ uMinus ∈ S, ∀ uPlus ∈ S, DMinus uMinus uPlus = 0) ∧
        (∀ uMinus ∈ S, ∀ uPlus ∈ S, DPlus uMinus uPlus = 0) := by
  rw [show (fun Δx ↦ fvFluctuationCellRHS Δx DPlus DMinus) =
      fun Δx uM u0 uP ↦ -(Δx⁻¹) • (DPlus uM u0 + DMinus u0 uP) by rfl,
    isFVWellBalanced_neg_inv_smul_iff]
  constructor
  · intro h
    refine ⟨fun uMinus huM uPlus huP ↦ ?_, fun uMinus huM uPlus huP ↦ ?_⟩
    · have hM := h uMinus huM uMinus huM uPlus huP
      rw [hDPlus uMinus huM, zero_add] at hM; exact hM
    · have hP := h uMinus huM uPlus huP uPlus huP
      rw [hDMinus uPlus huP, add_zero] at hP; exact hP
  · rintro ⟨hM, hP⟩ uMinus huM u0 hu0 uPlus huP
    rw [hP uMinus huM u0 hu0, hM u0 hu0 uPlus huP, add_zero]

/-- Antisymmetric-fluctuation well-balanced characterization: whenever
`DPlus uMinus uPlus = -DMinus uPlus uMinus` on `S²`, vanishing of the right-interface fluctuation
`DMinus` alone is necessary and sufficient for well-balancedness. -/
theorem fvFluctuation_isFVWellBalanced_iff_right_of_antisymm {S : Set (Fin n → ℝ)}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ S, DPlus u u = 0) (hDMinus : ∀ u ∈ S, DMinus u u = 0)
    (hanti : ∀ uMinus ∈ S, ∀ uPlus ∈ S, DPlus uMinus uPlus = -DMinus uPlus uMinus) :
    IsFVWellBalanced S (fun Δx ↦ fvFluctuationCellRHS Δx DPlus DMinus) ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S, DMinus uMinus uPlus = 0 := by
  rw [fvFluctuation_isFVWellBalanced_iff hDPlus hDMinus]
  refine ⟨fun h ↦ h.1, fun hR ↦ ⟨hR, fun uMinus huM uPlus huP ↦ ?_⟩⟩
  rw [hanti uMinus huM uPlus huP, hR uPlus huP uMinus huM, neg_zero]

end TableWB

end Papers.arxiv_2603_18978
