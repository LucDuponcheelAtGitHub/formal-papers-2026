module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.Equations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Lie Symmetry Determining Equations, Prolongation, and Kernel Symmetries

This module formalizes the Lie point symmetry determining equations, second-prolongation
derivation of the corrected mixed-derivative coefficient, coordinate-dependency reductions, and
kernel symmetries from Section 2 of Manjit Singh and Radhika (`arXiv:2607.02534`).

## Main declarations

* `Papers.arxiv_2607_02534.pdZ`, `pdT`, `pdU`, `pdW`: coordinate partial-derivative helpers.
* `Papers.arxiv_2607_02534.SolvesDeterminingEqs`, `solvesDeterminingEqs_def`,
  `solvesDeterminingEqs_iff`: full system of determining equations with the true
  second-prolongation coefficient `-η_z E'(u)`.
* `Papers.arxiv_2607_02534.de8Printed`, `de8TrueExpr`, `de8PrintedExpr`, `pr2SecondEq`,
  `pr2SecondEq_on_manifold`, `pr2SecondEq_wz_coeff_ne_de8Printed`: exact second-prolongation
  analysis of the `w_z`-coefficient of the elastic wave equation.
* `Papers.arxiv_2607_02534.det01_03_reduced_form`, `de6_de7_phi_reduced`,
  `de6_de7_phi_reduced_4d`, `de12_branch_condition`, `de1_linear_eta`, `de2_divided`,
  `de_Kclass`, `de_Eclass`, `de5_reduced_radial`: coordinate-dependency reductions, constitutive
  branching condition, and reduced classifying equations.
* `Papers.arxiv_2607_02534.kernel_infinitesimals_on_pos`,
  `Papers.arxiv_2607_02534.kernel_infinitesimals_classification`: generic constitutive kernel
  classification (`η = 0`, `τ = c₁`, `φ = c₂`, `ξ = ξ₀` with `ν * ξ₀ = 0`).
* `Papers.arxiv_2607_02534.vecT_solvesDeterminingEqs`, `vecW_solvesDeterminingEqs`,
  `vecZ_solvesDeterminingEqs_nu_zero`, `vecTW_solvesDeterminingEqs_gamma_zero`,
  `vecZW_solvesDeterminingEqs`: kernel and constant-elasticity determining-equation solutions.
* `Papers.arxiv_2607_02534.deriv_scaled_t`, `Papers.arxiv_2607_02534.deriv_scaled_z`,
  `Papers.arxiv_2607_02534.deriv_scaled_tt`, `Papers.arxiv_2607_02534.deriv_scaled_zz`:
  unconditional first- and second-order scaling derivative identities used across Lie group
  invariance proofs.
* `Papers.arxiv_2607_02534.vecT_preserves_solvesThermoelastic`,
  `vecW_preserves_solvesThermoelastic`, `vecZ_preserves_solvesThermoelastic_nu_zero`: finite
  1-parameter Lie group invariance for kernel translations.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 2):
  - Eq. (5a)–(5o): `SolvesDeterminingEqs`, `de8Printed`.
  - Eq. (6)–(23):
    `det01_03_reduced_form`, `de6_de7_phi_reduced`, `de12_branch_condition`, `de1_linear_eta`,
    `de2_divided`, `de_Kclass`, `de_Eclass`, `de5_reduced_radial`.
  - Eq. (32)–(33) and `vecZW`:
    `kernel_infinitesimals_on_pos`, `kernel_infinitesimals_classification`,
    `vecT_solvesDeterminingEqs`, `vecW_solvesDeterminingEqs`, `vecZ_solvesDeterminingEqs_nu_zero`,
    `vecZW_solvesDeterminingEqs`.

## Formalization Notes

* In Eq. (5k) (`arXiv:2607.02534`, Section 2), the coefficient of `w_z` in the second
  prolongation of the elastic wave equation is printed with `-η_u E_u` instead of `-η_z E_u`.
* In Case 2 (Eq. (55), Eq. (56)),
  the constant-elasticity displacement generator `z ∂_w` is omitted from `g_2^{(1)}` and
  `g_2^{(2)}` (proved in `vecZW_solvesDeterminingEqs`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Determining Equations and Second Prolongation -/
section DeterminingEquations

/-- Partial derivative with respect to the first coordinate `z` of a 4-variable function. -/
@[expose] def pdZ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : ℝ :=
  deriv (fun z' ↦ f z' t u w) z

/-- Partial derivative with respect to the second coordinate `t` of a 4-variable function. -/
@[expose] def pdT (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : ℝ :=
  deriv (fun t' ↦ f z t' u w) t

/-- Partial derivative with respect to the third coordinate `u` of a 4-variable function. -/
@[expose] def pdU (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : ℝ :=
  deriv (fun u' ↦ f z t u' w) u

/-- Partial derivative with respect to the fourth coordinate `w` of a 4-variable function. -/
@[expose] def pdW (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : ℝ :=
  deriv (fun w' ↦ f z t u w') w

@[simp] theorem pdZ_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    pdZ f z t u w = deriv (fun z' ↦ f z' t u w) z := rfl

@[simp] theorem pdT_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    pdT f z t u w = deriv (fun t' ↦ f z t' u w) t := rfl

@[simp] theorem pdU_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    pdU f z t u w = deriv (fun u' ↦ f z t u' w) u := rfl

@[simp] theorem pdW_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    pdW f z t u w = deriv (fun w' ↦ f z t u w') w := rfl

/-- The exact determining equations Eq. (5a)–(5o) at `(z, t, u, w)`
for point-symmetry infinitesimals `(ξ, τ, η, φ)` of `(z, t, u, w)`, constitutive functions
`(C, K, E)`, and parameters `(ν, γ, ρ, β)`. Equation `(de8)` uses the true second-prolongation
coefficient `-pdZ η * deriv E u` of `w_z`. -/
def SolvesDeterminingEqs (C K E : ℝ → ℝ) (ν γ ρ β : ℝ)
    (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : Prop :=
  (pdT ξ z t u w = 0 ∧ pdU ξ z t u w = 0 ∧ pdW ξ z t u w = 0) ∧
  (pdU τ z t u w = 0 ∧ pdW τ z t u w = 0 ∧ pdZ τ z t u w = 0) ∧
  (pdW η z t u w = 0 ∧ pdU φ z t u w = 0) ∧
  (η z t u w * deriv C u / C u - pdW φ z t u w + pdU η z t u w = 0) ∧
  (K u * η z t u w * deriv C u / C u + 2 * K u * pdZ ξ z t u w -
    pdT τ z t u w * K u - η z t u w * deriv K u = 0) ∧
  (pdT η z t u w * C u - pdZ η z t u w * ν * K u / z - pdT φ z t u w * γ -
    pdZ (pdZ η) z t u w * K u = 0) ∧
  (η z t u w * deriv C u * deriv K u / C u - deriv K u * pdU η z t u w +
    2 * deriv K u * pdZ ξ z t u w - pdT τ z t u w * deriv K u -
    pdU (pdU η) z t u w * K u - η z t u w * deriv (deriv K) u = 0) ∧
  (K u * pdZ ξ z t u w * ν / z + ξ z t u w * ν * K u / z ^ 2 -
    K u * pdT τ z t u w * ν / z - η z t u w * deriv K u * ν / z -
    2 * K u * pdZ (pdU η) z t u w + K u * pdZ (pdZ ξ) z t u w -
    2 * pdZ η z t u w * deriv K u + K u * η z t u w * deriv C u * ν / (z * C u) = 0) ∧
  (pdW (pdW φ) z t u w = 0) ∧
  (2 * pdW (pdT φ) z t u w - pdT (pdT τ) z t u w = 0) ∧
  (E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
    pdZ η z t u w * deriv E u = 0) ∧
  (2 * E u * pdZ ξ z t u w - 2 * E u * pdT τ z t u w - η z t u w * deriv E u = 0) ∧
  (pdT (pdT φ) z t u w * ρ - pdZ (pdZ φ) z t u w * E u - pdZ η z t u w * β = 0) ∧
  (2 * deriv E u * pdZ ξ z t u w - η z t u w * deriv (deriv E) u -
    pdU η z t u w * deriv E u - 2 * deriv E u * pdT τ z t u w = 0) ∧
  (pdZ ξ z t u w * β - pdU η z t u w * β - pdZ φ z t u w * deriv E u -
    2 * pdT τ z t u w * β + pdW φ z t u w * β = 0)

theorem solvesDeterminingEqs_def (C K E : ℝ → ℝ) (ν γ ρ β : ℝ)
    (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w ↔
      ((pdT ξ z t u w = 0 ∧ pdU ξ z t u w = 0 ∧ pdW ξ z t u w = 0) ∧
      (pdU τ z t u w = 0 ∧ pdW τ z t u w = 0 ∧ pdZ τ z t u w = 0) ∧
      (pdW η z t u w = 0 ∧ pdU φ z t u w = 0) ∧
      (η z t u w * deriv C u / C u - pdW φ z t u w + pdU η z t u w = 0) ∧
      (K u * η z t u w * deriv C u / C u + 2 * K u * pdZ ξ z t u w -
        pdT τ z t u w * K u - η z t u w * deriv K u = 0) ∧
      (pdT η z t u w * C u - pdZ η z t u w * ν * K u / z - pdT φ z t u w * γ -
        pdZ (pdZ η) z t u w * K u = 0) ∧
      (η z t u w * deriv C u * deriv K u / C u - deriv K u * pdU η z t u w +
        2 * deriv K u * pdZ ξ z t u w - pdT τ z t u w * deriv K u -
        pdU (pdU η) z t u w * K u - η z t u w * deriv (deriv K) u = 0) ∧
      (K u * pdZ ξ z t u w * ν / z + ξ z t u w * ν * K u / z ^ 2 -
        K u * pdT τ z t u w * ν / z - η z t u w * deriv K u * ν / z -
        2 * K u * pdZ (pdU η) z t u w + K u * pdZ (pdZ ξ) z t u w -
        2 * pdZ η z t u w * deriv K u + K u * η z t u w * deriv C u * ν / (z * C u) = 0) ∧
      (pdW (pdW φ) z t u w = 0) ∧
      (2 * pdW (pdT φ) z t u w - pdT (pdT τ) z t u w = 0) ∧
      (E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
        pdZ η z t u w * deriv E u = 0) ∧
      (2 * E u * pdZ ξ z t u w - 2 * E u * pdT τ z t u w - η z t u w * deriv E u = 0) ∧
      (pdT (pdT φ) z t u w * ρ - pdZ (pdZ φ) z t u w * E u - pdZ η z t u w * β = 0) ∧
      (2 * deriv E u * pdZ ξ z t u w - η z t u w * deriv (deriv E) u -
        pdU η z t u w * deriv E u - 2 * deriv E u * pdT τ z t u w = 0) ∧
      (pdZ ξ z t u w * β - pdU η z t u w * β - pdZ φ z t u w * deriv E u -
        2 * pdT τ z t u w * β + pdW φ z t u w * β = 0)) :=
  Iff.rfl

theorem solvesDeterminingEqs_iff (C K E : ℝ → ℝ) (ν γ ρ β : ℝ)
    (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w ↔
      ((pdT ξ z t u w = 0 ∧ pdU ξ z t u w = 0 ∧ pdW ξ z t u w = 0) ∧
      (pdU τ z t u w = 0 ∧ pdW τ z t u w = 0 ∧ pdZ τ z t u w = 0) ∧
      (pdW η z t u w = 0 ∧ pdU φ z t u w = 0) ∧
      (η z t u w * deriv C u / C u - pdW φ z t u w + pdU η z t u w = 0) ∧
      (K u * η z t u w * deriv C u / C u + 2 * K u * pdZ ξ z t u w -
        pdT τ z t u w * K u - η z t u w * deriv K u = 0) ∧
      (pdT η z t u w * C u - pdZ η z t u w * ν * K u / z - pdT φ z t u w * γ -
        pdZ (pdZ η) z t u w * K u = 0) ∧
      (η z t u w * deriv C u * deriv K u / C u - deriv K u * pdU η z t u w +
        2 * deriv K u * pdZ ξ z t u w - pdT τ z t u w * deriv K u -
        pdU (pdU η) z t u w * K u - η z t u w * deriv (deriv K) u = 0) ∧
      (K u * pdZ ξ z t u w * ν / z + ξ z t u w * ν * K u / z ^ 2 -
        K u * pdT τ z t u w * ν / z - η z t u w * deriv K u * ν / z -
        2 * K u * pdZ (pdU η) z t u w + K u * pdZ (pdZ ξ) z t u w -
        2 * pdZ η z t u w * deriv K u + K u * η z t u w * deriv C u * ν / (z * C u) = 0) ∧
      (pdW (pdW φ) z t u w = 0) ∧
      (2 * pdW (pdT φ) z t u w - pdT (pdT τ) z t u w = 0) ∧
      (E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
        pdZ η z t u w * deriv E u = 0) ∧
      (2 * E u * pdZ ξ z t u w - 2 * E u * pdT τ z t u w - η z t u w * deriv E u = 0) ∧
      (pdT (pdT φ) z t u w * ρ - pdZ (pdZ φ) z t u w * E u - pdZ η z t u w * β = 0) ∧
      (2 * deriv E u * pdZ ξ z t u w - η z t u w * deriv (deriv E) u -
        pdU η z t u w * deriv E u - 2 * deriv E u * pdT τ z t u w = 0) ∧
      (pdZ ξ z t u w * β - pdU η z t u w * β - pdZ φ z t u w * deriv E u -
        2 * pdT τ z t u w * β + pdW φ z t u w * β = 0)) :=
  Iff.rfl

/-- Printed version of Eq. (5k) in the source paper, containing `-pdU η * deriv E u`
instead of the true `-pdZ η * deriv E u`. -/
def de8Printed (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : Prop :=
  E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
    pdU η z t u w * deriv E u = 0

theorem de8Printed_def (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    de8Printed E ξ η φ z t u w ↔
      (E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
        pdU η z t u w * deriv E u = 0) :=
  Iff.rfl

theorem de8Printed_iff (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    de8Printed E ξ η φ z t u w ↔
      (E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
        pdU η z t u w * deriv E u = 0) :=
  Iff.rfl

/-- True `w_z`-coefficient expression in the second prolongation of the elastic wave equation:
`E(u) ξ_{zz} - 2 E(u) φ_{zw} - η_z E'(u)`. -/
@[expose] def de8TrueExpr (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : ℝ :=
  E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
    pdZ η z t u w * deriv E u

/-- Printed `de8` left-hand side `E(u) ξ_{zz} - 2 E(u) φ_{zw} - η_u E'(u)` as a real scalar. -/
@[expose] def de8PrintedExpr (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) : ℝ :=
  E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
    pdU η z t u w * deriv E u

@[simp] theorem de8TrueExpr_apply (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    de8TrueExpr E ξ η φ z t u w =
      E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
        pdZ η z t u w * deriv E u := rfl

@[simp] theorem de8PrintedExpr_apply (E : ℝ → ℝ) (ξ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ) :
    de8PrintedExpr E ξ η φ z t u w =
      E u * pdZ (pdZ ξ) z t u w - 2 * E u * pdZ (pdW φ) z t u w -
        pdU η z t u w * deriv E u := rfl

/-- Second-prolongation action `pr^(2) X (ρ w_tt - E(u) w_zz - E'(u) u_z w_z - β u_z)` on
jet coordinates `(z, t, u, w, u_z, u_t, w_z, w_t, u_zz, w_zz, w_tt)` under reduced point
dependencies `ξ = ξ(z)`, `τ = τ(t)`, `η = η(z, t, u)`, `φ = φ(z, t, w)`. -/
def pr2SecondEq (E : ℝ → ℝ) (ρ β : ℝ) (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z t u w uz _ut wz wt _uzz wzz wtt : ℝ) : ℝ :=
  let ξ_z := pdZ ξ z t u w
  let ξ_zz := pdZ (pdZ ξ) z t u w
  let τ_t := pdT τ z t u w
  let τ_tt := pdT (pdT τ) z t u w
  let η_z := pdZ η z t u w
  let η_u := pdU η z t u w
  let φ_z := pdZ φ z t u w
  let φ_w := pdW φ z t u w
  let φ_zz := pdZ (pdZ φ) z t u w
  let φ_zw := pdZ (pdW φ) z t u w
  let φ_ww := pdW (pdW φ) z t u w
  let φ_tt := pdT (pdT φ) z t u w
  let φ_tw := pdT (pdW φ) z t u w
  let ηz := η_z + η_u * uz - ξ_z * uz
  let φz := φ_z + φ_w * wz - ξ_z * wz
  let φzz := φ_zz + 2 * φ_zw * wz + φ_ww * wz ^ 2 + φ_w * wzz - 2 * ξ_z * wzz - ξ_zz * wz
  let φtt := φ_tt + 2 * φ_tw * wt + φ_ww * wt ^ 2 + φ_w * wtt - 2 * τ_t * wtt - τ_tt * wt
  ρ * φtt - E u * φzz - deriv E u * (uz * φz + wz * ηz) - β * ηz -
    η z t u w * deriv E u * wzz - η z t u w * deriv (deriv E) u * uz * wz

theorem pr2SecondEq_expanded (E : ℝ → ℝ) (ρ β : ℝ) (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z t u w uz ut wz wt uzz wzz wtt : ℝ) :
    pr2SecondEq E ρ β ξ τ η φ z t u w uz ut wz wt uzz wzz wtt =
      (ρ * (pdT (pdT φ) z t u w + 2 * pdT (pdW φ) z t u w * wt +
        pdW (pdW φ) z t u w * wt ^ 2 + pdW φ z t u w * wtt - 2 * pdT τ z t u w * wtt -
        pdT (pdT τ) z t u w * wt) -
      E u * (pdZ (pdZ φ) z t u w + 2 * pdZ (pdW φ) z t u w * wz +
        pdW (pdW φ) z t u w * wz ^ 2 + pdW φ z t u w * wzz - 2 * pdZ ξ z t u w * wzz -
        pdZ (pdZ ξ) z t u w * wz) -
      deriv E u * (uz * (pdZ φ z t u w + pdW φ z t u w * wz - pdZ ξ z t u w * wz) +
        wz * (pdZ η z t u w + pdU η z t u w * uz - pdZ ξ z t u w * uz)) -
      β * (pdZ η z t u w + pdU η z t u w * uz - pdZ ξ z t u w * uz) -
      η z t u w * deriv E u * wzz - η z t u w * deriv (deriv E) u * uz * wz) := by rfl

/-- On the solution manifold `ρ * wtt = E(u) * wzz + E'(u) * uz * wz + β * uz`, the exact
second prolongation `pr2SecondEq` splits by jet monomials. The coefficient of `w_z` is
`de8TrueExpr E ξ η φ z t u w = E(u) * ξ_{zz} - 2 * E(u) * φ_{zw} - η_z * E'(u)`. -/
theorem pr2SecondEq_on_manifold (E : ℝ → ℝ) (ρ β : ℝ) (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z t u w uz ut wz wt uzz wzz wtt : ℝ)
    (hmf : ρ * wtt = E u * wzz + deriv E u * uz * wz + β * uz)
    (hcross : pdT (pdW φ) z t u w = pdW (pdT φ) z t u w) :
    pr2SecondEq E ρ β ξ τ η φ z t u w uz ut wz wt uzz wzz wtt =
      (pdW φ z t u w - 2 * pdT τ z t u w) * (E u * wzz + deriv E u * uz * wz + β * uz) -
      (E u * (pdW φ z t u w - 2 * pdZ ξ z t u w) + η z t u w * deriv E u) * wzz +
      de8TrueExpr E ξ η φ z t u w * wz +
      (2 * deriv E u * pdZ ξ z t u w - η z t u w * deriv (deriv E) u -
        pdU η z t u w * deriv E u - deriv E u * pdW φ z t u w) * uz * wz +
      (pdZ ξ z t u w * β - pdU η z t u w * β - pdZ φ z t u w * deriv E u) * uz +
      (2 * pdW (pdT φ) z t u w - pdT (pdT τ) z t u w) * ρ * wt +
      (ρ * pdW (pdW φ) z t u w) * wt ^ 2 -
      (E u * pdW (pdW φ) z t u w) * wz ^ 2 +
      (pdT (pdT φ) z t u w * ρ - pdZ (pdZ φ) z t u w * E u - pdZ η z t u w * β) := by
  rw [pr2SecondEq_expanded, de8TrueExpr_apply]
  have hsplit : ρ * (pdT (pdT φ) z t u w + 2 * pdT (pdW φ) z t u w * wt +
      pdW (pdW φ) z t u w * wt ^ 2 + pdW φ z t u w * wtt - 2 * pdT τ z t u w * wtt -
      pdT (pdT τ) z t u w * wt) =
    (pdW φ z t u w - 2 * pdT τ z t u w) * (ρ * wtt) +
      ρ * (pdT (pdT φ) z t u w + 2 * pdT (pdW φ) z t u w * wt +
      pdW (pdW φ) z t u w * wt ^ 2 - pdT (pdT τ) z t u w * wt) := by ring
  rw [hsplit, hmf, hcross]
  ring

/-- Extracting the `w_z` coefficient from `pr2SecondEq_on_manifold` (using `φ_{ww} = 0`) proves
that the `w_z`-coefficient equals `de8TrueExpr` and differs from `de8PrintedExpr` whenever
`E'(u) ≠ 0` and `η_z ≠ η_u`. -/
theorem pr2SecondEq_wz_coeff_ne_de8Printed (E : ℝ → ℝ) (ρ β : ℝ)
    (ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ) (z t u w : ℝ)
    (hde6 : pdW (pdW φ) z t u w = 0)
    (hcross : pdT (pdW φ) z t u w = pdW (pdT φ) z t u w)
    (hEu : deriv E u ≠ 0) (hη : pdZ η z t u w ≠ pdU η z t u w) :
    pr2SecondEq E ρ β ξ τ η φ z t u w 0 0 1 0 0 0 0 -
      pr2SecondEq E ρ β ξ τ η φ z t u w 0 0 0 0 0 0 0 = de8TrueExpr E ξ η φ z t u w ∧
    de8TrueExpr E ξ η φ z t u w ≠ de8PrintedExpr E ξ η φ z t u w := by
  have h0 := pr2SecondEq_on_manifold E ρ β ξ τ η φ z t u w 0 0 0 0 0 0 0 (by simp) hcross
  have h1 := pr2SecondEq_on_manifold E ρ β ξ τ η φ z t u w 0 0 1 0 0 0 0 (by simp) hcross
  refine ⟨?_, ?_⟩
  · rw [h1, h0, hde6]
    ring
  · intro heq
    rw [de8TrueExpr_apply, de8PrintedExpr_apply] at heq
    have hmul : (pdZ η z t u w - pdU η z t u w) * deriv E u = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hdiff | hzero
    · exact hη (sub_eq_zero.mp hdiff)
    · exact hEu hzero

end DeterminingEquations

/-! ### 2. General Algebraic Reductions and Kernel Symmetries -/
section ReductionsAndKernel

/-- From Eq. (5a)–(5c), smooth solutions of `SolvesDeterminingEqs`
reduce to the coordinate dependencies `ξ = ξ(z)`, `τ = τ(t)`, `η = η(z, t, u)`, `φ = φ(z, t, w)`
(Eq. (6)). -/
theorem det01_03_reduced_form {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hdet : ∀ z t u w, SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w)
    (hξ_t : ∀ z u w, Differentiable ℝ (fun t' ↦ ξ z t' u w))
    (hξ_u : ∀ z t w, Differentiable ℝ (fun u' ↦ ξ z t u' w))
    (hξ_w : ∀ z t u, Differentiable ℝ (fun w' ↦ ξ z t u w'))
    (hτ_z : ∀ t u w, Differentiable ℝ (fun z' ↦ τ z' t u w))
    (hτ_u : ∀ z t w, Differentiable ℝ (fun u' ↦ τ z t u' w))
    (hτ_w : ∀ z t u, Differentiable ℝ (fun w' ↦ τ z t u w'))
    (hη_w : ∀ z t u, Differentiable ℝ (fun w' ↦ η z t u w'))
    (hφ_u : ∀ z t w, Differentiable ℝ (fun u' ↦ φ z t u' w)) :
    (∀ z t₁ t₂ u₁ u₂ w₁ w₂, ξ z t₁ u₁ w₁ = ξ z t₂ u₂ w₂) ∧
    (∀ z₁ z₂ t u₁ u₂ w₁ w₂, τ z₁ t u₁ w₁ = τ z₂ t u₂ w₂) ∧
    (∀ z t u w₁ w₂, η z t u w₁ = η z t u w₂) ∧
    (∀ z t u₁ u₂ w, φ z t u₁ w = φ z t u₂ w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z t₁ t₂ u₁ u₂ w₁ w₂
    have ht := is_const_of_deriv_eq_zero (hξ_t z u₁ w₁) (fun t' ↦ (hdet z t' u₁ w₁).1.1) t₁ t₂
    have hu := is_const_of_deriv_eq_zero (hξ_u z t₂ w₁) (fun u' ↦ (hdet z t₂ u' w₁).1.2.1) u₁ u₂
    have hw := is_const_of_deriv_eq_zero (hξ_w z t₂ u₂) (fun w' ↦ (hdet z t₂ u₂ w').1.2.2) w₁ w₂
    exact ht.trans (hu.trans hw)
  · intro z₁ z₂ t u₁ u₂ w₁ w₂
    have hz := is_const_of_deriv_eq_zero (hτ_z t u₁ w₁) (fun z' ↦ (hdet z' t u₁ w₁).2.1.2.2) z₁ z₂
    have hu := is_const_of_deriv_eq_zero (hτ_u z₂ t w₁) (fun u' ↦ (hdet z₂ t u' w₁).2.1.1) u₁ u₂
    have hw := is_const_of_deriv_eq_zero (hτ_w z₂ t u₂) (fun w' ↦ (hdet z₂ t u₂ w').2.1.2.1) w₁ w₂
    exact hz.trans (hu.trans hw)
  · intro z t u w₁ w₂
    exact is_const_of_deriv_eq_zero (hη_w z t u) (fun w' ↦ (hdet z t u w').2.2.1.1) w₁ w₂
  · intro z t u₁ u₂ w
    exact is_const_of_deriv_eq_zero (hφ_u z t w) (fun u' ↦ (hdet z t u' w).2.2.1.2) u₁ u₂

/-- From Eq. (5i) (`φ_{ww} = 0`) and Eq. (5j) (`2 φ_{tw} - τ_{tt} = 0`),
the displacement infinitesimal takes the form
`φ(w) = (1/2 * τ' + a) * w + B` (Eq. (10)). -/
theorem de6_de7_phi_reduced {φ : ℝ → ℝ} {τ' a B : ℝ}
    (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ))
    (hde6 : ∀ w, deriv (deriv φ) w = 0)
    (ha : deriv φ 0 = 1 / 2 * τ' + a)
    (hB : φ 0 = B) :
    ∀ w, φ w = (1 / 2 * τ' + a) * w + B := by
  have hconst_d : ∀ w, deriv φ w = deriv φ 0 :=
    fun w ↦ is_const_of_deriv_eq_zero hφ' hde6 w 0
  have hdiff : Differentiable ℝ (fun w ↦ φ w - (1 / 2 * τ' + a) * w) :=
    hφ.sub (differentiable_id.const_mul _)
  have hzero : ∀ w, deriv (fun y ↦ φ y - (1 / 2 * τ' + a) * y) w = 0 := by
    intro w
    have h1 : HasDerivAt φ (deriv φ 0) w := by
      rw [← hconst_d w]; exact (hφ w).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 * τ' + a) * y) (1 / 2 * τ' + a) w := by
      simpa using (hasDerivAt_id w).const_mul (1 / 2 * τ' + a)
    have hsub : deriv (fun y ↦ φ y - (1 / 2 * τ' + a) * y) w = deriv φ 0 - (1 / 2 * τ' + a) :=
      (h1.sub h2).deriv
    rw [hsub, ha, sub_self]
  intro w
  have hc := is_const_of_deriv_eq_zero hdiff hzero w 0
  simp only [mul_zero, sub_zero, hB] at hc
  linarith

/-- Full 4D version of Eq. (10): integrating Eq. (5i) in `w` and
Eq. (5j) in `t` gives
`φ(z, t, u, w) = (1/2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1/2 * pdT τ z 0 u 0)) * w + φ z t u 0`.
-/
theorem de6_de7_phi_reduced_4d {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hdet : ∀ z t u w, SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w)
    (hφ_w : ∀ z t u, Differentiable ℝ (fun w' ↦ φ z t u w'))
    (hφ_ww : ∀ z t u, Differentiable ℝ (fun w' ↦ pdW φ z t u w'))
    (hφ_t : ∀ z u, Differentiable ℝ (fun t' ↦ pdW φ z t' u 0))
    (hτ_tt : ∀ z u, Differentiable ℝ (fun t' ↦ pdT τ z t' u 0))
    (hcross : ∀ z t u, pdW (pdT φ) z t u 0 = pdT (pdW φ) z t u 0) :
    ∀ z t u w, φ z t u w =
      (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) * w + φ z t u 0 := by
  intro z t u w
  have hde6 : ∀ w', deriv (deriv (fun y ↦ φ z t u y)) w' = 0 := fun w' ↦ by
    simpa [pdW_apply] using (hdet z t u w').2.2.2.2.2.2.2.2.1
  have hconst_w : ∀ w', pdW φ z t u w' = pdW φ z t u 0 :=
    fun w' ↦ is_const_of_deriv_eq_zero (hφ_ww z t u) hde6 w' 0
  have ht_eq : ∀ t', deriv (fun s ↦ pdW φ z s u 0 - 1 / 2 * pdT τ z s u 0) t' = 0 := by
    intro t'
    have h1 : DifferentiableAt ℝ (fun s ↦ pdW φ z s u 0) t' := hφ_t z u t'
    have h2 : DifferentiableAt ℝ (fun s ↦ 1 / 2 * pdT τ z s u 0) t' :=
      (hτ_tt z u t').const_mul (1 / 2)
    have hsub := h1.hasDerivAt.sub h2.hasDerivAt
    have hde7 := (hdet z t' u 0).2.2.2.2.2.2.2.2.2.1
    rw [hcross z t' u] at hde7
    have hm : deriv (fun s ↦ 1 / 2 * pdT τ z s u 0) t' =
        1 / 2 * deriv (fun s ↦ pdT τ z s u 0) t' := deriv_const_mul_field (1 / 2)
    have hderiv_sub : deriv (fun s ↦ pdW φ z s u 0 - 1 / 2 * pdT τ z s u 0) t' =
        deriv (fun s ↦ pdW φ z s u 0) t' - 1 / 2 * deriv (fun s ↦ pdT τ z s u 0) t' := by
      have hs := (h1.hasDerivAt.sub ((hτ_tt z u t').hasDerivAt.const_mul (1 / 2))).deriv
      exact hs
    have hde7' : 2 * deriv (fun s ↦ pdW φ z s u 0) t' -
        deriv (fun s ↦ pdT τ z s u 0) t' = 0 := hde7
    rw [hderiv_sub]
    linarith
  have hdiff_t : Differentiable ℝ (fun s ↦ pdW φ z s u 0 - 1 / 2 * pdT τ z s u 0) :=
    (hφ_t z u).sub ((hτ_tt z u).const_mul (1 / 2))
  have ha : pdW φ z t u 0 =
      1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0) := by
    have ht0 := is_const_of_deriv_eq_zero hdiff_t ht_eq t 0
    linarith
  have hφ_sub : Differentiable ℝ
      (fun w' ↦ φ z t u w' -
        (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) * w') :=
    (hφ_w z t u).sub (differentiable_id.const_mul _)
  have hφ_sub_zero : ∀ w',
      deriv (fun y ↦ φ z t u y -
        (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) * y) w' = 0 := by
    intro w'
    have h1 : HasDerivAt (fun y ↦ φ z t u y) (pdW φ z t u 0) w' := by
      rw [← hconst_w w']; exact ((hφ_w z t u) w').hasDerivAt
    have h2 : HasDerivAt
        (fun y : ℝ ↦ (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) * y)
        (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) w' := by
      simpa using (hasDerivAt_id w').const_mul
        (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0))
    have hsub : deriv (fun y ↦ φ z t u y -
        (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) * y) w' =
        pdW φ z t u 0 - (1 / 2 * pdT τ z t u 0 + (pdW φ z 0 u 0 - 1 / 2 * pdT τ z 0 u 0)) :=
      (h1.sub h2).deriv
    rw [hsub, ha, sub_self]
  have hcw := is_const_of_deriv_eq_zero hφ_sub hφ_sub_zero w 0
  simp only [mul_zero, sub_zero] at hcw
  linarith

/-- Branching condition Eq. (20): substituting
`φ(z, t, u, w) = (1/2 * τ'(t) + a(z)) * w + B(z, t)` into Eq. (5o) yields
`a'(z) * E'(u) = 0`, so either `E'(u) = 0` or `a'(z) = 0`. -/
theorem de12_branch_condition {C K E : ℝ → ℝ} {ν γ ρ β : ℝ}
    {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ} {a B : ℝ → ℝ → ℝ}
    (hdet : ∀ z t u w, SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w)
    (hφ_form : ∀ z t u w, φ z t u w = (1 / 2 * pdT τ z t u w + a z t) * w + B z t)
    (hτ_z : ∀ z t u w, pdZ (pdT τ) z t u w = 0)
    (ha_diff : ∀ z t, DifferentiableAt ℝ (fun z' ↦ a z' t) z)
    (hB_diff : ∀ z t, DifferentiableAt ℝ (fun z' ↦ B z' t) z)
    (hτ_diff : ∀ z t u w, DifferentiableAt ℝ (fun z' ↦ pdT τ z' t u w) z)
    (hξ_w : ∀ z t u, pdZ ξ z t u 1 = pdZ ξ z t u 0)
    (hτ_w : ∀ z t u, pdT τ z t u 1 = pdT τ z t u 0)
    (hη_w : ∀ z t u, pdU η z t u 1 = pdU η z t u 0)
    (ha_w : ∀ z t u, pdW φ z t u 1 = pdW φ z t u 0) :
    ∀ z t u, deriv (fun z' ↦ a z' t) z * deriv E u = 0 := by
  intro z t u
  have hdiff_w : ∀ w, pdZ φ z t u w =
      deriv (fun z' ↦ a z' t) z * w + deriv (fun z' ↦ B z' t) z := by
    intro w
    rw [pdZ_apply]
    have hfun : (fun z' ↦ φ z' t u w) =
        fun z' ↦ (1 / 2 * pdT τ z' t u w + a z' t) * w + B z' t := by
      ext z'; exact hφ_form z' t u w
    rw [hfun]
    have hτ' : HasDerivAt (fun z' ↦ pdT τ z' t u w) 0 z := by
      rw [← hτ_z z t u w]; exact (hτ_diff z t u w).hasDerivAt
    have hcomb : HasDerivAt
        (fun z' ↦ (1 / 2 * pdT τ z' t u w + a z' t) * w + B z' t)
        ((1 / 2 * 0 + deriv (fun z' ↦ a z' t) z) * w + deriv (fun z' ↦ B z' t) z) z :=
      (((hτ'.const_mul (1 / 2)).add (ha_diff z t).hasDerivAt).mul_const w).add
        (hB_diff z t).hasDerivAt
    rw [hcomb.deriv]; ring
  have h0 := (hdet z t u 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 := (hdet z t u 1).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hdiff_w 0] at h0
  rw [hdiff_w 1, hξ_w z t u, hτ_w z t u, hη_w z t u, ha_w z t u] at h1
  linarith

/-- Reduced determining equation Eq. (12): substituting
`φ_w = 1/2 * τ_t + a` into `(de1)` gives `η_u + (C'(u) / C(u)) * η = 1/2 * τ_t + a`. -/
theorem de1_linear_eta {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ} {z t u w a : ℝ}
    (hdet : SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w)
    (hφw : pdW φ z t u w = 1 / 2 * pdT τ z t u w + a) :
    pdU η z t u w + deriv C u / C u * η z t u w = 1 / 2 * pdT τ z t u w + a := by
  have hde1 := hdet.2.2.2.1; rw [hφw] at hde1
  linarith [show η z t u w * deriv C u / C u = deriv C u / C u * η z t u w by ring]

/-- Divided determining equation Eq. (15): for `K(u) ≠ 0`, dividing `(de2)`
by `K(u)` yields `η * (C'(u) / C(u)) + 2 * ξ_z - τ_t - η * (K'(u) / K(u)) = 0`. -/
theorem de2_divided {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ} {z t u w : ℝ}
    (hdet : SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w) (hK : K u ≠ 0) :
    η z t u w * (deriv C u / C u) + 2 * pdZ ξ z t u w - pdT τ z t u w -
      η z t u w * (deriv K u / K u) = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left hK
  calc K u * (η z t u w * (deriv C u / C u) + 2 * pdZ ξ z t u w - pdT τ z t u w -
          η z t u w * (deriv K u / K u))
    _ = K u * η z t u w * deriv C u / C u + 2 * K u * pdZ ξ z t u w -
          pdT τ z t u w * K u - η z t u w * (K u * (deriv K u / K u)) := by ring
    _ = 0 := by rw [mul_div_cancel₀ _ hK]; exact hdet.2.2.2.2.1

/-- First main classifying equation Eq. (16) (`K`-class): eliminating `C'(u)/C(u)`
between `(de1)` and `(de2)` with `φ_w = 1/2 * τ_t + a` and `K(u) ≠ 0` gives
`η * (K'(u) / K(u)) = a + 2 * ξ_z - 1/2 * τ_t - η_u`. -/
theorem de_Kclass {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ} {z t u w a : ℝ}
    (hdet : SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w)
    (hK : K u ≠ 0) (hφw : pdW φ z t u w = 1 / 2 * pdT τ z t u w + a) :
    η z t u w * (deriv K u / K u) =
      a + 2 * pdZ ξ z t u w - 1 / 2 * pdT τ z t u w - pdU η z t u w := by
  have h1 := de1_linear_eta hdet hφw; have h2 := de2_divided hdet hK
  linarith [show η z t u w * (deriv C u / C u) = deriv C u / C u * η z t u w by ring]

/-- Second main classifying equation Eq. (17) (`E`-class): for `E(u) ≠ 0`,
dividing `(de9)` by `E(u)` gives `η * (E'(u) / E(u)) = 2 * ξ_z - 2 * τ_t`. -/
theorem de_Eclass {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ} {z t u w : ℝ}
    (hdet : SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w) (hE : E u ≠ 0) :
    η z t u w * (deriv E u / E u) = 2 * pdZ ξ z t u w - 2 * pdT τ z t u w := by
  refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hE)
  calc E u * (η z t u w * (deriv E u / E u) - (2 * pdZ ξ z t u w - 2 * pdT τ z t u w))
    _ = η z t u w * (E u * (deriv E u / E u)) -
          (2 * E u * pdZ ξ z t u w - 2 * E u * pdT τ z t u w) := by ring
    _ = 0 := by rw [mul_div_cancel₀ _ hE]; linarith [hdet.2.2.2.2.2.2.2.2.2.2.2.1]

/-- Reduced radial determining equation Eq. (23): eliminating the `(ν / z)` bracket in
`(de5)` via `(de2)` when `K(u) ≠ 0` and `z ≠ 0` gives
`ξ_{zz} - 2 * η_{zu} - 2 * η_z * (K'(u) / K(u)) + ν * (ξ - z * ξ_z) / z^2 = 0`. -/
theorem de5_reduced_radial {C K E : ℝ → ℝ} {ν γ ρ β : ℝ} {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    {z t u w : ℝ} (hdet : SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w)
    (hK : K u ≠ 0) (hz : z ≠ 0) :
    pdZ (pdZ ξ) z t u w - 2 * pdZ (pdU η) z t u w - 2 * pdZ η z t u w * (deriv K u / K u) +
      ν * (ξ z t u w - z * pdZ ξ z t u w) / z ^ 2 = 0 := by
  have hde2 := hdet.2.2.2.2.1; have hde5 := hdet.2.2.2.2.2.2.2.1
  refine (mul_eq_zero.mp ?_).resolve_left hK
  have hz' : K u * (ν * (ξ z t u w - z * pdZ ξ z t u w) / z ^ 2) =
      ξ z t u w * ν * K u / z ^ 2 - K u * pdZ ξ z t u w * ν / z := by field_simp [hz]
  have hC' : (K u * η z t u w * deriv C u / C u) * (ν / z) =
      K u * η z t u w * deriv C u * ν / (z * C u) := by rw [div_mul_div_comm, mul_comm (C u) z]
  have hm := congrArg (fun x ↦ x * (ν / z)) hde2; simp only [zero_mul] at hm
  calc K u * (pdZ (pdZ ξ) z t u w - 2 * pdZ (pdU η) z t u w -
          2 * pdZ η z t u w * (deriv K u / K u) + ν * (ξ z t u w - z * pdZ ξ z t u w) / z ^ 2)
    _ = K u * pdZ (pdZ ξ) z t u w - 2 * K u * pdZ (pdU η) z t u w -
          2 * pdZ η z t u w * (K u * (deriv K u / K u)) +
          K u * (ν * (ξ z t u w - z * pdZ ξ z t u w) / z ^ 2) := by ring
    _ = 0 := by
      rw [mul_div_cancel₀ _ hK, hz']
      linarith [show (K u * η z t u w * deriv C u / C u + 2 * K u * pdZ ξ z t u w -
          pdT τ z t u w * K u - η z t u w * deriv K u) * (ν / z) =
          (K u * η z t u w * deriv C u / C u) * (ν / z) + 2 * (K u * pdZ ξ z t u w * ν / z) -
          K u * pdT τ z t u w * ν / z - η z t u w * deriv K u * ν / z by ring]

/-- A globally differentiable function `f : ℝ → ℝ` whose derivative vanishes at all `z ≠ 0`
is constant across all of `ℝ` (including across `0`). -/
theorem eq_const_of_deriv_eq_zero_ne_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : ∀ z, z ≠ 0 → deriv f z = 0) (z : ℝ) : f z = f 0 := by
  have hpos : Set.EqOn f (fun _ ↦ f 1) (Set.Ioi 0) := fun x hx ↦
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hf.differentiableOn
      (fun y hy ↦ hderiv y hy.ne') hx zero_lt_one
  have hpos0 : f 0 = f 1 := by
    have hcl := hpos.closure hf.continuous continuous_const
    rw [closure_Ioi] at hcl; exact hcl (le_refl (0 : ℝ))
  have hneg : Set.EqOn f (fun _ ↦ f (-1)) (Set.Iio 0) := fun x hx ↦
    IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio hf.differentiableOn
      (fun y hy ↦ hderiv y hy.ne) hx (by norm_num)
  have hneg0 : f 0 = f (-1) := by
    have hcl := hneg.closure hf.continuous continuous_const
    rw [closure_Iio] at hcl; exact hcl (le_refl (0 : ℝ))
  rcases lt_trichotomy z 0 with hz | rfl | hz; · exact (hneg hz).trans hneg0.symm
  · rfl
  · exact (hpos hz).trans hpos0.symm

/-- Coordinate-wise global differentiability of `f : ℝ → ℝ → ℝ → ℝ → ℝ` in `(z, t, u, w)`. -/
@[expose] def CoordDiff4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t u w, Differentiable ℝ fun z' ↦ f z' t u w) ∧
  (∀ z u w, Differentiable ℝ fun t' ↦ f z t' u w) ∧
  (∀ z t w, Differentiable ℝ fun u' ↦ f z t u' w) ∧ (∀ z t u, Differentiable ℝ fun w' ↦ f z t u w')

theorem coordDiff4_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) : CoordDiff4 f ↔
    ((∀ t u w, Differentiable ℝ fun z' ↦ f z' t u w) ∧
    (∀ z u w, Differentiable ℝ fun t' ↦ f z t' u w) ∧
    (∀ z t w, Differentiable ℝ fun u' ↦ f z t u' w) ∧
    (∀ z t u, Differentiable ℝ fun w' ↦ f z t u w')) := Iff.rfl

theorem coordDiff4_iff (f : ℝ → ℝ → ℝ → ℝ → ℝ) : CoordDiff4 f ↔
    ((∀ t u w, Differentiable ℝ fun z' ↦ f z' t u w) ∧
    (∀ z u w, Differentiable ℝ fun t' ↦ f z t' u w) ∧
    (∀ z t w, Differentiable ℝ fun u' ↦ f z t u' w) ∧
    (∀ z t u, Differentiable ℝ fun w' ↦ f z t u w')) := Iff.rfl

private lemma kernel_pointwise_vanishing {Ωz : Set ℝ} (hΩz : IsOpen Ωz)
    (hΩz_ne : ∀ z ∈ Ωz, z ≠ 0) {ν γ ρ β : ℝ} (hγ : γ ≠ 0) {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hdet : ∀ C K E : ℝ → ℝ, ContDiff ℝ ⊤ C → ContDiff ℝ ⊤ K → ContDiff ℝ ⊤ E →
      (∀ u, 0 < C u ∧ 0 < K u ∧ 0 < E u) →
      ∀ z ∈ Ωz, ∀ t u w, SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w) :
    (∀ z ∈ Ωz, ∀ t u w, η z t u w = 0) ∧
    (∀ z ∈ Ωz, ∀ t u w, pdZ ξ z t u w = 0 ∧ pdT ξ z t u w = 0 ∧
      pdU ξ z t u w = 0 ∧ pdW ξ z t u w = 0) ∧
    (∀ z ∈ Ωz, ∀ t u w, pdZ τ z t u w = 0 ∧ pdT τ z t u w = 0 ∧
      pdU τ z t u w = 0 ∧ pdW τ z t u w = 0) ∧
    (∀ z ∈ Ωz, ∀ t u w, pdZ φ z t u w = 0 ∧ pdT φ z t u w = 0 ∧
      pdU φ z t u w = 0 ∧ pdW φ z t u w = 0) ∧
    (∀ z ∈ Ωz, ∀ t u w, ν * ξ z t u w = 0) := by
  have h000 : ∀ {z}, z ∈ Ωz → ∀ t u w, SolvesDeterminingEqs
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) ν γ ρ β ξ τ η φ z t u w :=
    fun hz t u w ↦ hdet _ _ _ contDiff_const contDiff_const contDiff_const
      (fun _ ↦ ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩) _ hz t u w
  have h001 : ∀ {z}, z ∈ Ωz → ∀ t u w, SolvesDeterminingEqs
      (fun _ ↦ 1) (fun _ ↦ 1) Real.exp ν γ ρ β ξ τ η φ z t u w :=
    fun hz t u w ↦ hdet _ _ _ contDiff_const contDiff_const Real.contDiff_exp
      (fun u ↦ ⟨zero_lt_one, zero_lt_one, Real.exp_pos u⟩) _ hz t u w
  have hξ_eq_τ : ∀ {z}, z ∈ Ωz → ∀ t u w, pdZ ξ z t u w = pdT τ z t u w := fun hz t u w ↦ by
    have hde9 := (h000 hz t u w).2.2.2.2.2.2.2.2.2.2.2.1
    simp only [deriv_const', mul_zero] at hde9; linarith
  have hη : ∀ z ∈ Ωz, ∀ t u w, η z t u w = 0 := fun z hz t u w ↦ by
    have hde9 := (h001 hz t u w).2.2.2.2.2.2.2.2.2.2.2.1
    rw [Real.deriv_exp, hξ_eq_τ hz t u w] at hde9
    exact (mul_eq_zero.mp (by linarith : η z t u w * Real.exp u = 0)).resolve_right
      (Real.exp_ne_zero u)
  have hη_u : ∀ {z}, z ∈ Ωz → ∀ t u w, pdU η z t u w = 0 := fun {z} hz t u w ↦ by
    rw [pdU_apply, show (fun u' ↦ η z t u' w) = fun _ ↦ 0 from funext fun u' ↦ hη z hz t u' w,
      deriv_const']
  have hη_t : ∀ {z}, z ∈ Ωz → ∀ t u w, pdT η z t u w = 0 := fun {z} hz t u w ↦ by
    rw [pdT_apply, show (fun t' ↦ η z t' u w) = fun _ ↦ 0 from funext fun t' ↦ hη z hz t' u w,
      deriv_const']
  have hη_z : ∀ {z}, z ∈ Ωz → ∀ t u w, pdZ η z t u w = 0 := fun {z} hz t u w ↦ by
    rw [pdZ_apply, (Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz)
      fun z' hz' ↦ hη z' hz' t u w).deriv_eq, deriv_const']
  have hη_zz : ∀ {z}, z ∈ Ωz → ∀ t u w, pdZ (pdZ η) z t u w = 0 := fun {z} hz t u w ↦ by
    rw [pdZ_apply, (Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz)
      fun z' hz' ↦ hη_z hz' t u w).deriv_eq, deriv_const']
  have hη_zu : ∀ {z}, z ∈ Ωz → ∀ t u w, pdZ (pdU η) z t u w = 0 := fun {z} hz t u w ↦ by
    rw [pdZ_apply, (Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz)
      fun z' hz' ↦ hη_u hz' t u w).deriv_eq, deriv_const']
  have hφ_w : ∀ {z}, z ∈ Ωz → ∀ t u w, pdW φ z t u w = 0 := fun {z} hz t u w ↦ by
    have hde1 := (h000 hz t u w).2.2.2.1
    rw [hη z hz t u w, hη_u hz t u w] at hde1; simp only [zero_mul, zero_div] at hde1; linarith
  have hξ_z : ∀ {z}, z ∈ Ωz → ∀ t u w, pdZ ξ z t u w = 0 := fun {z} hz t u w ↦ by
    have hde2 := (h000 hz t u w).2.2.2.2.1
    rw [hη z hz t u w, ← hξ_eq_τ hz t u w] at hde2
    simp only [deriv_const', zero_mul] at hde2; linarith
  have hτ_t : ∀ {z}, z ∈ Ωz → ∀ t u w, pdT τ z t u w = 0 :=
    fun hz t u w ↦ (hξ_eq_τ hz t u w).symm.trans (hξ_z hz t u w)
  have hφ_z : ∀ {z}, z ∈ Ωz → ∀ t u w, pdZ φ z t u w = 0 := fun {z} hz t u w ↦ by
    have hde12 := (h001 hz t u w).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hξ_z hz t u w, hη_u hz t u w, hτ_t hz t u w, hφ_w hz t u w, Real.deriv_exp] at hde12
    exact (mul_eq_zero.mp (by linarith : pdZ φ z t u w * Real.exp u = 0)).resolve_right
      (Real.exp_ne_zero u)
  have hφ_t : ∀ {z}, z ∈ Ωz → ∀ t u w, pdT φ z t u w = 0 := fun {z} hz t u w ↦ by
    have hde3 := (h000 hz t u w).2.2.2.2.2.1
    rw [hη_t hz t u w, hη_z hz t u w, hη_zz hz t u w] at hde3
    simp only [zero_mul, zero_div, sub_zero] at hde3
    exact (mul_eq_zero.mp (by linarith : pdT φ z t u w * γ = 0)).resolve_right hγ
  refine ⟨hη, fun z hz t u w ↦ ⟨hξ_z hz t u w, (h000 hz t u w).1.1, (h000 hz t u w).1.2.1,
      (h000 hz t u w).1.2.2⟩,
    fun z hz t u w ↦ ⟨(h000 hz t u w).2.1.2.2, hτ_t hz t u w, (h000 hz t u w).2.1.1,
      (h000 hz t u w).2.1.2.1⟩,
    fun z hz t u w ↦ ⟨hφ_z hz t u w, hφ_t hz t u w, (h000 hz t u w).2.2.1.2, hφ_w hz t u w⟩,
    fun z hz t u w ↦ ?_⟩
  have hξ_zz : pdZ (pdZ ξ) z t u w = 0 := by
    rw [pdZ_apply, (Filter.eventuallyEq_of_mem (hΩz.mem_nhds hz)
      fun z' hz' ↦ hξ_z hz' t u w).deriv_eq, deriv_const']
  have hde5 := (h000 hz t u w).2.2.2.2.2.2.2.1
  rw [hξ_z hz t u w, hτ_t hz t u w, hη z hz t u w, hη_zu hz t u w, hξ_zz, hη_z hz t u w] at hde5
  simp only [mul_one, zero_mul, mul_zero, zero_div, sub_zero, add_zero, zero_add] at hde5
  have hm : ξ z t u w * ν = 0 :=
    (div_eq_zero_iff.mp hde5).resolve_right (pow_ne_zero 2 (hΩz_ne z hz))
  linarith

/-- Generic constitutive kernel classification on `0 < z` (Eq. (32)):
if `γ ≠ 0` and coordinate-differentiable infinitesimals `(ξ, τ, η, φ)` satisfy
`SolvesDeterminingEqs` on `0 < z` for all smooth positive constitutive triples `(C, K, E)`, then
on `0 < z` one has `η = 0`, `τ = c₁`, `φ = c₂`, and `ξ = ξ₀` with `ν * ξ₀ = 0`. -/
theorem kernel_infinitesimals_on_pos {ν γ ρ β : ℝ} (hγ : γ ≠ 0) {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hξ : CoordDiff4 ξ) (hτ : CoordDiff4 τ) (hφ : CoordDiff4 φ)
    (hdet : ∀ C K E : ℝ → ℝ, ContDiff ℝ ⊤ C → ContDiff ℝ ⊤ K → ContDiff ℝ ⊤ E →
      (∀ u, 0 < C u ∧ 0 < K u ∧ 0 < E u) →
      ∀ z t u w, 0 < z → SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w) :
    (∀ z t u w, 0 < z → η z t u w = 0) ∧ (∃ c₁, ∀ z t u w, 0 < z → τ z t u w = c₁) ∧
    (∃ c₂, ∀ z t u w, 0 < z → φ z t u w = c₂) ∧
    (∃ ξ₀, (∀ z t u w, 0 < z → ξ z t u w = ξ₀) ∧ ν * ξ₀ = 0) := by
  obtain ⟨hη, hdξ, hdτ, hdφ, hνξ⟩ := kernel_pointwise_vanishing isOpen_Ioi (fun _ hz ↦ hz.ne') hγ
    (fun C K E hC hK hE hpos z hz t u w ↦ hdet C K E hC hK hE hpos z t u w hz)
  have hc : ∀ (f : ℝ → ℝ → ℝ → ℝ → ℝ), CoordDiff4 f →
      (∀ z ∈ Set.Ioi (0 : ℝ), ∀ t u w, pdZ f z t u w = 0 ∧ pdT f z t u w = 0 ∧
        pdU f z t u w = 0 ∧ pdW f z t u w = 0) →
      ∀ z t u w, 0 < z → f z t u w = f 1 0 0 0 := fun f hf hdf z t u w hz ↦
    (IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi (hf.1 t u w).differentiableOn
      (fun z' hz' ↦ (hdf z' hz' t u w).1) hz zero_lt_one).trans <|
    (is_const_of_deriv_eq_zero (hf.2.1 1 u w)
      (fun t' ↦ (hdf 1 zero_lt_one t' u w).2.1) t 0).trans <|
    (is_const_of_deriv_eq_zero (hf.2.2.1 1 0 w)
      (fun u' ↦ (hdf 1 zero_lt_one 0 u' w).2.2.1) u 0).trans <|
    is_const_of_deriv_eq_zero (hf.2.2.2 1 0 0) (fun w' ↦ (hdf 1 zero_lt_one 0 0 w').2.2.2) w 0
  exact ⟨fun z t u w hz ↦ hη z hz t u w, ⟨τ 1 0 0 0, hc τ hτ hdτ⟩, ⟨φ 1 0 0 0, hc φ hφ hdφ⟩,
    ⟨ξ 1 0 0 0, hc ξ hξ hdξ, hνξ 1 zero_lt_one 0 0 0⟩⟩

/-- Generic constitutive kernel classification (Eq. (32)):
if `γ ≠ 0` and coordinate-differentiable infinitesimals `(ξ, τ, η, φ)` satisfy
`SolvesDeterminingEqs` on `z ≠ 0` for all smooth positive constitutive triples `(C, K, E)`, then
globally on `ℝ⁴` one has `η = 0`, `τ = c₁`, `φ = c₂`, and `ξ = ξ₀` with `ν * ξ₀ = 0`. -/
theorem kernel_infinitesimals_classification {ν γ ρ β : ℝ} (hγ : γ ≠ 0)
    {ξ τ η φ : ℝ → ℝ → ℝ → ℝ → ℝ} (hξ : CoordDiff4 ξ) (hτ : CoordDiff4 τ)
    (hη_z : ∀ t u w, Continuous fun z' ↦ η z' t u w) (hφ : CoordDiff4 φ)
    (hdet : ∀ C K E : ℝ → ℝ, ContDiff ℝ ⊤ C → ContDiff ℝ ⊤ K → ContDiff ℝ ⊤ E →
      (∀ u, 0 < C u ∧ 0 < K u ∧ 0 < E u) →
      ∀ z t u w, z ≠ 0 → SolvesDeterminingEqs C K E ν γ ρ β ξ τ η φ z t u w) :
    (∀ z t u w, η z t u w = 0) ∧ (∃ c₁, ∀ z t u w, τ z t u w = c₁) ∧
    (∃ c₂, ∀ z t u w, φ z t u w = c₂) ∧ (∃ ξ₀, (∀ z t u w, ξ z t u w = ξ₀) ∧ ν * ξ₀ = 0) := by
  obtain ⟨hη, hdξ, hdτ, hdφ, _⟩ := kernel_pointwise_vanishing isOpen_ne (fun _ hz ↦ hz) hγ
    (fun C K E hC hK hE hpos z hz t u w ↦ hdet C K E hC hK hE hpos z t u w hz)
  obtain ⟨_, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨ξ₀, hξ₀, hνξ₀⟩⟩ := kernel_infinitesimals_on_pos hγ hξ hτ hφ
    fun C K E hC hK hE hpos z t u w hz ↦ hdet C K E hC hK hE hpos z t u w hz.ne'
  have hext : ∀ {f : ℝ → ℝ → ℝ → ℝ → ℝ} {c : ℝ}, CoordDiff4 f →
      (∀ z ∈ ({z : ℝ | z ≠ 0} : Set ℝ), ∀ t u w, pdZ f z t u w = 0 ∧ pdT f z t u w = 0 ∧
        pdU f z t u w = 0 ∧ pdW f z t u w = 0) →
      (∀ z t u w, 0 < z → f z t u w = c) → ∀ z t u w, f z t u w = c := fun hf hdf hpos z t u w ↦ by
    have hz0 := eq_const_of_deriv_eq_zero_ne_zero (hf.1 t u w) (fun y hy ↦ (hdf y hy t u w).1)
    exact (hz0 z).trans ((hz0 1).symm.trans (hpos 1 t u w zero_lt_one))
  refine ⟨fun z t u w ↦ ?_, ⟨c₁, hext hτ hdτ hc₁⟩, ⟨c₂, hext hφ hdφ hc₂⟩,
    ⟨ξ₀, hext hξ hdξ hξ₀, hνξ₀⟩⟩
  by_cases hz : z = 0
  · subst hz
    have hcl := Set.EqOn.closure (fun z' (hz' : z' ∈ Set.Ioi 0) ↦ hη z' hz'.ne' t u w)
      (hη_z t u w) continuous_const
    rw [closure_Ioi] at hcl; exact hcl (le_refl (0 : ℝ))
  · exact hη z hz t u w

/-- Time translation `vecT` (`∂_t`) satisfies `SolvesDeterminingEqs` for arbitrary constitutive
functions `(C, K, E)` and parameters `(ν, γ, ρ, β)`. -/
theorem vecT_solvesDeterminingEqs (C K E : ℝ → ℝ) (ν γ ρ β z t u w : ℝ) :
    SolvesDeterminingEqs C K E ν γ ρ β
      (fun z' t' u' w' ↦ vecT ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecT ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecT ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecT ![z', t', u', w'] 3) z t u w := by
  rw [solvesDeterminingEqs_iff]
  simp only [vecT_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp [pdZ_apply, pdT_apply, pdU_apply, pdW_apply]

/-- Displacement translation `vecW` (`∂_w`) satisfies `SolvesDeterminingEqs` for arbitrary
constitutive functions `(C, K, E)` and parameters `(ν, γ, ρ, β)`. -/
theorem vecW_solvesDeterminingEqs (C K E : ℝ → ℝ) (ν γ ρ β z t u w : ℝ) :
    SolvesDeterminingEqs C K E ν γ ρ β
      (fun z' t' u' w' ↦ vecW ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecW ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecW ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecW ![z', t', u', w'] 3) z t u w := by
  rw [solvesDeterminingEqs_iff]
  simp only [vecW_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp [pdZ_apply, pdT_apply, pdU_apply, pdW_apply]

/-- Space translation `vecZ` (`∂_z`) satisfies `SolvesDeterminingEqs` in the planar geometry
`ν = 0` for arbitrary `(C, K, E)` and `(γ, ρ, β)`. -/
theorem vecZ_solvesDeterminingEqs_nu_zero (C K E : ℝ → ℝ) (γ ρ β z t u w : ℝ) :
    SolvesDeterminingEqs C K E 0 γ ρ β
      (fun z' t' u' w' ↦ vecZ ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecZ ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecZ ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecZ ![z', t', u', w'] 3) z t u w := by
  rw [solvesDeterminingEqs_iff]
  simp only [vecZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp [pdZ_apply, pdT_apply, pdU_apply, pdW_apply]

/-- When `γ = 0`, the uncoupled displacement boost `t ∂_w` also satisfies `SolvesDeterminingEqs`
for arbitrary `(C, K, E)` and `(ν, ρ, β)`. -/
theorem vecTW_solvesDeterminingEqs_gamma_zero (C K E : ℝ → ℝ) (ν ρ β z t u w : ℝ) :
    SolvesDeterminingEqs C K E ν 0 ρ β
      (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ t' _ _ ↦ t') z t u w := by
  rw [solvesDeterminingEqs_iff]
  simp [pdZ_apply, pdT_apply, pdU_apply, pdW_apply]

/-- Linear-displacement symmetry `vecZW` (`z ∂_w`) satisfies `SolvesDeterminingEqs` for any
constant elasticity `E(u) = E₀`, arbitrary `C, K`, and arbitrary `(ν, γ, ρ, β)`. -/
theorem vecZW_solvesDeterminingEqs (C K : ℝ → ℝ) (E₀ ν γ ρ β z t u w : ℝ) :
    SolvesDeterminingEqs C K (fun _ ↦ E₀) ν γ ρ β
      (fun z' t' u' w' ↦ vecZW ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecZW ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecZW ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecZW ![z', t', u', w'] 3) z t u w := by
  rw [solvesDeterminingEqs_iff]
  simp only [vecZW_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp [pdZ_apply, pdT_apply, pdU_apply, pdW_apply]

end ReductionsAndKernel

/-! ### 3. Shared Partial-Derivative and Scaled-Derivative Helpers -/
section ScalingHelpers

lemma deriv_const_mul_uncond (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x :=
  deriv_const_mul_field c

lemma deriv_second_comp_const_mul_uncond (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ deriv (fun y' ↦ f (c * y')) y) x = c ^ 2 * deriv (deriv f) (c * x) := by
  have heq : (fun y ↦ deriv (fun y' ↦ f (c * y')) y) = fun y ↦ c * deriv f (c * y) := by
    ext y; exact deriv_comp_mul_left c f y
  rw [heq, deriv_const_mul_field, deriv_comp_mul_left]
  ring

lemma deriv_add_const_uncond (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ f y + a) x = deriv f x :=
  deriv_add_const a

lemma pdZ_linear_z (c : ℝ) (z t u w : ℝ) :
    pdZ (fun s _ _ _ ↦ c * s) z t u w = c := by
  rw [pdZ_apply]; exact deriv_const_mul_id c

lemma pdZZ_linear_z (c : ℝ) (z t u w : ℝ) :
    pdZ (pdZ (fun s _ _ _ ↦ c * s)) z t u w = 0 := by
  rw [pdZ_apply]
  have heq : (fun z' ↦ pdZ (fun s _ _ _ ↦ c * s) z' t u w) = fun _ ↦ c :=
    funext fun z' ↦ pdZ_linear_z c z' t u w
  rw [heq, deriv_const']

lemma pdT_linear_t (c : ℝ) (z t u w : ℝ) :
    pdT (fun _ s _ _ ↦ c * s) z t u w = c := by
  rw [pdT_apply]; exact deriv_const_mul_id c

lemma pdTT_linear_t (c : ℝ) (z t u w : ℝ) :
    pdT (pdT (fun _ s _ _ ↦ c * s)) z t u w = 0 := by
  rw [pdT_apply]
  have heq : (fun t' ↦ pdT (fun _ s _ _ ↦ c * s) z t' u w) = fun _ ↦ c :=
    funext fun t' ↦ pdT_linear_t c z t' u w
  rw [heq, deriv_const']

lemma pdW_linear_w (c : ℝ) (z t u w : ℝ) :
    pdW (fun _ _ _ s ↦ c * s) z t u w = c := by
  rw [pdW_apply]; exact deriv_const_mul_id c

lemma pdWW_linear_w (c : ℝ) (z t u w : ℝ) :
    pdW (pdW (fun _ _ _ s ↦ c * s)) z t u w = 0 := by
  rw [pdW_apply]
  have heq : (fun w' ↦ pdW (fun _ _ _ s ↦ c * s) z t u w') = fun _ ↦ c :=
    funext fun w' ↦ pdW_linear_w c z t u w'
  rw [heq, deriv_const']

lemma pdWT_linear_w (c : ℝ) (z t u w : ℝ) :
    pdW (pdT (fun _ _ _ s ↦ c * s)) z t u w = 0 := by
  rw [pdW_apply]
  have heq : (fun w' ↦ pdT (fun _ _ _ s ↦ c * s) z t u w') = fun _ ↦ 0 := by
    ext w'; simp [pdT_apply]
  rw [heq, deriv_const']

lemma pdZW_linear_w (c : ℝ) (z t u w : ℝ) :
    pdZ (pdW (fun _ _ _ s ↦ c * s)) z t u w = 0 := by
  rw [pdZ_apply]
  have heq : (fun z' ↦ pdW (fun _ _ _ s ↦ c * s) z' t u w) = fun _ ↦ c :=
    funext fun z' ↦ pdW_linear_w c z' t u w
  rw [heq, deriv_const']

lemma pdTT_const_w (f : ℝ → ℝ) (z t u w : ℝ) :
    pdT (pdT (fun _ _ _ w' ↦ f w')) z t u w = 0 := by
  rw [pdT_apply]
  have : (fun t' ↦ pdT (fun _ _ _ w' ↦ f w') z t' u w) = fun _ ↦ 0 := by
    ext; simp [pdT_apply]
  rw [this, deriv_const']

lemma pdZZ_const_w (f : ℝ → ℝ) (z t u w : ℝ) :
    pdZ (pdZ (fun _ _ _ w' ↦ f w')) z t u w = 0 := by
  rw [pdZ_apply]
  have : (fun z' ↦ pdZ (fun _ _ _ w' ↦ f w') z' t u w) = fun _ ↦ 0 := by
    ext; simp [pdZ_apply]
  rw [this, deriv_const']

lemma pdZU_const_u (f : ℝ → ℝ) (z t u w : ℝ) :
    pdZ (pdU (fun _ _ u' _ ↦ f u')) z t u w = 0 := by
  rw [pdZ_apply]
  have : (fun z' ↦ pdU (fun _ _ u' _ ↦ f u') z' t u w) = fun _ ↦ deriv f u := by
    ext; simp [pdU_apply]
  rw [this, deriv_const']

lemma pdUU_linear_u (q n z t u w : ℝ) :
    pdU (pdU (fun _ _ u' _ ↦ q * u' + n)) z t u w = 0 := by
  rw [pdU_apply]
  have heq : (fun u' ↦ pdU (fun _ _ x _ ↦ q * x + n) z t u' w) = fun _ ↦ q := by
    ext u'
    rw [pdU_apply]
    have h1 := ((hasDerivAt_id u').const_mul q).add (hasDerivAt_const u' n)
    exact (h1.congr_deriv (by ring)).deriv
  rw [heq, deriv_const']

lemma deriv_u_mul_const_shift (q n u : ℝ) :
    deriv (fun u' ↦ q * u' + n) u = q := by
  have h1 := ((hasDerivAt_id u).const_mul q).add (hasDerivAt_const u n)
  exact (h1.congr_deriv (by ring)).deriv

lemma deriv_scaled_t (a az bt z t : ℝ) (f : ℝ → ℝ → ℝ) :
    deriv (fun t' ↦ a * f (az * z) (bt * t')) t =
      a * bt * deriv (fun s ↦ f (az * z) s) (bt * t) := by
  rw [deriv_const_mul_uncond, deriv_comp_mul_left]; ring

lemma deriv_scaled_z (a az bt z t : ℝ) (f : ℝ → ℝ → ℝ) :
    deriv (fun z' ↦ a * f (az * z') (bt * t)) z =
      a * az * deriv (fun s ↦ f s (bt * t)) (az * z) := by
  rw [deriv_const_mul_uncond, deriv_comp_mul_left az (fun s ↦ f s (bt * t)) z]; ring

lemma deriv_scaled_tt (a az bt z t : ℝ) (f : ℝ → ℝ → ℝ) :
    deriv (fun t' ↦ deriv (fun t'' ↦ a * f (az * z) (bt * t'')) t') t =
      a * bt ^ 2 * deriv (fun t' ↦ deriv (fun t'' ↦ f (az * z) t'') t') (bt * t) := by
  have heq : (fun t' ↦ deriv (fun t'' ↦ a * f (az * z) (bt * t'')) t') =
      fun t' ↦ a * deriv (fun t'' ↦ f (az * z) (bt * t'')) t' := by
    ext t'; exact deriv_const_mul_uncond a _ t'
  rw [heq, deriv_const_mul_uncond, deriv_second_comp_const_mul_uncond]; ring

lemma deriv_scaled_zz (a az bt z t : ℝ) (f : ℝ → ℝ → ℝ) :
    deriv (fun z' ↦ deriv (fun z'' ↦ a * f (az * z'') (bt * t)) z') z =
      a * az ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ f z'' (bt * t)) z') (az * z) := by
  have heq : (fun z' ↦ deriv (fun z'' ↦ a * f (az * z'') (bt * t)) z') =
      fun z' ↦ a * deriv (fun z'' ↦ f (az * z'') (bt * t)) z' := by
    ext z'; exact deriv_const_mul_uncond a _ z'
  rw [heq, deriv_const_mul_uncond,
    deriv_second_comp_const_mul_uncond az (fun z'' ↦ f z'' (bt * t)) z]; ring

end ScalingHelpers

/-! ### 4. Kernel Lie Group Invariances -/
section KernelGroupInvariance

/-- Time translation invariance: `u_ε(z, t) = u(z, t - ε)`, `w_ε(z, t) = w(z, t - ε)` preserves
`SolvesThermoelastic` for arbitrary constitutive functions and parameters. -/
theorem vecT_preserves_solvesThermoelastic (C K E : ℝ → ℝ) (ν γ ρ β ε z t : ℝ)
    (u w : ℝ → ℝ → ℝ)
    (hsol : SolvesThermoelastic C K E ν γ ρ β u w z (t - ε)) :
    SolvesThermoelastic C K E ν γ ρ β
      (fun z' t' ↦ u z' (t' - ε)) (fun z' t' ↦ w z' (t' - ε)) z t := by
  rw [solvesThermoelastic_iff] at hsol ⊢
  have hdt : ∀ f : ℝ → ℝ, deriv (fun t' ↦ f (t' - ε)) t = deriv f (t - ε) := fun f ↦
    deriv_comp_sub_const f ε t
  have hdtt : ∀ f : ℝ → ℝ,
      deriv (fun t' ↦ deriv (fun t'' ↦ f (t'' - ε)) t') t =
        deriv (fun t' ↦ deriv f t') (t - ε) := by
    intro f
    have heq : (fun t' ↦ deriv (fun t'' ↦ f (t'' - ε)) t') = fun t' ↦ deriv f (t' - ε) := by
      ext t'; exact deriv_comp_sub_const f ε t'
    rw [heq, deriv_comp_sub_const]
  rw [hdt (u z), hdt (w z), hdtt (w z)]
  exact hsol

/-- Displacement translation invariance: `w_ε(z, t) = w(z, t) + ε` preserves `SolvesThermoelastic`
for arbitrary constitutive functions and parameters. -/
theorem vecW_preserves_solvesThermoelastic (C K E : ℝ → ℝ) (ν γ ρ β ε z t : ℝ)
    (u w : ℝ → ℝ → ℝ)
    (hsol : SolvesThermoelastic C K E ν γ ρ β u w z t) :
    SolvesThermoelastic C K E ν γ ρ β u (fun z' t' ↦ w z' t' + ε) z t := by
  rw [solvesThermoelastic_iff] at hsol ⊢
  have hwt : deriv (fun t' ↦ w z t' + ε) t = deriv (fun t' ↦ w z t') t :=
    deriv_add_const_uncond ε (fun t' ↦ w z t') t
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ w z t'' + ε) t') t =
      deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t := by
    have heq : (fun t' ↦ deriv (fun t'' ↦ w z t'' + ε) t') =
        fun t' ↦ deriv (fun t'' ↦ w z t'') t' := by
      ext t'; exact deriv_add_const_uncond ε (fun t'' ↦ w z t'') t'
    rw [heq]
  have hwz : deriv (fun z' ↦ w z' t + ε) z = deriv (fun z' ↦ w z' t) z :=
    deriv_add_const_uncond ε (fun z' ↦ w z' t) z
  have hwzz : deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t + ε) z') z =
      deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ w z'' t + ε) z') =
        fun z' ↦ deriv (fun z'' ↦ w z'' t) z' := by
      ext z'; exact deriv_add_const_uncond ε (fun z'' ↦ w z'' t) z'
    rw [heq]
  rw [hwt, hwtt, hwz, hwzz]
  exact hsol

/-- Space translation invariance in planar geometry (`ν = 0`): `u_ε(z, t) = u(z - ε, t)`,
`w_ε(z, t) = w(z - ε, t)` preserves `SolvesThermoelastic C K E 0 γ ρ β`. -/
theorem vecZ_preserves_solvesThermoelastic_nu_zero (C K E : ℝ → ℝ) (γ ρ β ε z t : ℝ)
    (u w : ℝ → ℝ → ℝ)
    (hsol : SolvesThermoelastic C K E 0 γ ρ β u w (z - ε) t) :
    SolvesThermoelastic C K E 0 γ ρ β
      (fun z' t' ↦ u (z' - ε) t') (fun z' t' ↦ w (z' - ε) t') z t := by
  rw [solvesThermoelastic_iff] at hsol ⊢
  have hdz : ∀ f : ℝ → ℝ, deriv (fun z' ↦ f (z' - ε)) z = deriv f (z - ε) := fun f ↦
    deriv_comp_sub_const f ε z
  have hdzz : ∀ f : ℝ → ℝ,
      deriv (fun z' ↦ deriv (fun z'' ↦ f (z'' - ε)) z') z =
        deriv (fun z' ↦ deriv f z') (z - ε) := by
    intro f
    have heq : (fun z' ↦ deriv (fun z'' ↦ f (z'' - ε)) z') = fun z' ↦ deriv f (z' - ε) := by
      ext z'; exact deriv_comp_sub_const f ε z'
    rw [heq, deriv_comp_sub_const]
  rw [hdz (fun s ↦ u s t), hdz (fun s ↦ w s t), hdzz (fun s ↦ u s t), hdzz (fun s ↦ w s t)]
  simpa only [zero_div, zero_mul] using hsol

/-- Exact finite 1-parameter Lie group invariance for the omitted generator `vecZW` (`z ∂_w`) under
arbitrary constant elasticity `E(u) = E₀`: `w_ε(z, t) = w(z, t) + ε z` preserves
`SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β` on any neighborhood where `w(·, t)` is
differentiable. -/
theorem vecZW_preserves_solvesThermoelastic (C K : ℝ → ℝ) (E₀ ν γ ρ β ε z t : ℝ)
    (u w : ℝ → ℝ → ℝ)
    (hw_diff : ∀ᶠ z' in nhds z, DifferentiableAt ℝ (fun z'' ↦ w z'' t) z')
    (hsol : SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β u w z t) :
    SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β u (fun z' t' ↦ w z' t' + ε * z') z t := by
  rw [solvesThermoelastic_iff] at hsol ⊢
  rcases hsol with ⟨h1, h2⟩
  have hwt : deriv (fun t' ↦ w z t' + ε * z) t = deriv (fun t' ↦ w z t') t :=
    deriv_add_const_uncond (ε * z) (fun t' ↦ w z t') t
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ w z t'' + ε * z) t') t =
      deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t := by
    have heq : (fun t' ↦ deriv (fun t'' ↦ w z t'' + ε * z) t') =
        fun t' ↦ deriv (fun t'' ↦ w z t'') t' := by
      ext t'; exact deriv_add_const_uncond (ε * z) (fun t'' ↦ w z t'') t'
    rw [heq]
  have hwzz : deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t + ε * z'') z') z =
      deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ w z'' t + ε * z'') z') =ᶠ[nhds z]
        fun z' ↦ deriv (fun z'' ↦ w z'' t) z' + ε := by
      filter_upwards [hw_diff] with z' hd
      have hlin : HasDerivAt (fun z'' : ℝ ↦ ε * z'') ε z' := by
        simpa using (hasDerivAt_id z').const_mul ε
      exact (hd.hasDerivAt.add hlin).deriv
    rw [heq.deriv_eq, deriv_add_const_uncond]
  have hE : deriv (fun _ : ℝ ↦ E₀) (u z t) = 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [hwt]; exact h1
  · rw [hwtt, hwzz, hE]
    simpa [hE] using h2

/-- Exact finite 1-parameter Lie group invariance for the uncoupled displacement boost `t ∂_w`
when `γ = 0`: `w_ε(z, t) = w(z, t) + ε t` preserves `SolvesThermoelastic C K E ν 0 ρ β` on any
neighborhood where `w(z, ·)` is differentiable. -/
theorem vecTW_preserves_solvesThermoelastic_gamma_zero (C K E : ℝ → ℝ) (ν ρ β ε z t : ℝ)
    (u w : ℝ → ℝ → ℝ)
    (hw_diff : ∀ᶠ t' in nhds t, DifferentiableAt ℝ (fun t'' ↦ w z t'') t')
    (hsol : SolvesThermoelastic C K E ν 0 ρ β u w z t) :
    SolvesThermoelastic C K E ν 0 ρ β u (fun z' t' ↦ w z' t' + ε * t') z t := by
  rw [solvesThermoelastic_iff] at hsol ⊢
  rcases hsol with ⟨h1, h2⟩
  have hwz : deriv (fun z' ↦ w z' t + ε * t) z = deriv (fun z' ↦ w z' t) z :=
    deriv_add_const_uncond (ε * t) (fun z' ↦ w z' t) z
  have hwzz : deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t + ε * t) z') z =
      deriv (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ w z'' t + ε * t) z') =
        fun z' ↦ deriv (fun z'' ↦ w z'' t) z' := by
      ext z'; exact deriv_add_const_uncond (ε * t) (fun z'' ↦ w z'' t) z'
    rw [heq]
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ w z t'' + ε * t'') t') t =
      deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t := by
    have heq : (fun t' ↦ deriv (fun t'' ↦ w z t'' + ε * t'') t') =ᶠ[nhds t]
        fun t' ↦ deriv (fun t'' ↦ w z t'') t' + ε := by
      filter_upwards [hw_diff] with t' hd
      have hlin : HasDerivAt (fun t'' : ℝ ↦ ε * t'') ε t' := by
        simpa using (hasDerivAt_id t').const_mul ε
      exact (hd.hasDerivAt.add hlin).deriv
    rw [heq.deriv_eq, deriv_add_const_uncond]
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul] using h1
  · rw [hwtt, hwzz, hwz]; exact h2

end KernelGroupInvariance

end Papers.arxiv_2607_02534
