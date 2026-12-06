module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Binghang Lu, Zhaopeng Hao, Christian Moya, and Guang Lin, "fPINN-DeepONet: A Physics-Informed
Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations",
arXiv:2605.16594 (v1), https://arxiv.org/abs/2605.16594. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme
public import PaperLib.NumericalAnalysis.CaputoDifference.L2Scheme
public import PaperLib.NumericalAnalysis.CaputoDifference.NumerovCompact

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# Multi-term Time-Fractional Mixed Diffusion-Wave Equations and Compact Scheme

Formalizes Sections 1 and 2 of `arXiv:2605.16594v1` (Lu–Hao–Moya–Lin) inside
`Papers.arxiv_2605_16594`, building on the $L_1$, modified $L_2$, and Numerov compact
discretization infrastructure in
`PaperLib.NumericalAnalysis.CaputoDifference.{L1Scheme, L2Scheme, NumerovCompact}`:

1. **Multi-term TFMDWE operator (Section 1)**: the piecewise Caputo time derivative
   `mixedCaputoTimeDeriv` for subdiffusive ($\alpha < 1$), classical first-order ($\alpha = 1$),
   superdiffusive ($1 < \alpha < 2$), and classical second-order ($\alpha = 2$) orders, the
   Euclidean spatial Laplacian `euclideanLaplacian` on `EuclideanSpace ℝ (Fin d)`, the residual
   `multiTermTFMDWEResidual`, the solution predicate `IsMultiTermTFMDWESolution`, parameter-regime
   consistency, and exact specialization at $(s, d) = (2, 1)$ to the 1D two-term problem.
2. **One-dimensional two-term IBVP (Section 2)**: the PDE residual `twoTermTFMDWE1DResidual`
   and full initial-boundary value problem predicate `IsTwoTermTFMDWE1DSolution`.
3. **Temporal discretization decompositions (Section 2.1)**: paper-aligned statements of the
   $L_1$ $\mathcal{O}(\tau^{2 - \alpha})$ decomposition (`caputoL1Scheme_decomposition`) and
   modified $L_2$ $\mathcal{O}(\tau)$ decomposition (`caputoL2Scheme_decomposition`).
4. **Compact finite difference scheme (Section 2.2 & Remark 2.3)**: semi-discrete and
   fourth-order Numerov compact truncation decompositions (`twoTermSemiDiscrete_eq`,
   `twoTermCompact_eq`), uniform step-independent $\mathcal{O}(\tau + h^4)$ truncation error
   bounds (`abs_twoTermCompactResidual_le_of_bounds`, `abs_twoTermCompactResidual_le`),
   unique single-step and multi-step solvability (`existsUnique_twoTermCompactStep`,
   `existsUnique_twoTermCompactSolution`), and exact integer-order reduction at
   $(\alpha, \beta) = (1, 2)$ (`twoTermCompactEq_integerLimit_ge_two`,
   `twoTermCompactEq_integerLimit_one`).

## Main declarations

- `Papers.arxiv_2605_16594.mixedCaputoTimeDeriv`, `Papers.arxiv_2605_16594.euclideanLaplacian`,
  `Papers.arxiv_2605_16594.multiTermTFMDWEResidual`,
  `Papers.arxiv_2605_16594.IsMultiTermTFMDWESolution`:
  continuous multi-term time-fractional mixed diffusion-wave operator on Euclidean domains.
- `Papers.arxiv_2605_16594.twoTermTFMDWE1DResidual`,
  `Papers.arxiv_2605_16594.IsTwoTermTFMDWE1DSolution`:
  one-dimensional two-term initial-boundary value problem.
- `Papers.arxiv_2605_16594.caputoL1Scheme_decomposition`,
  `Papers.arxiv_2605_16594.caputoL2Scheme_decomposition`:
  $L_1$ and modified $L_2$ Caputo difference decompositions with explicit error bounds.
- `Papers.arxiv_2605_16594.twoTermSemiDiscreteResidual`,
  `Papers.arxiv_2605_16594.twoTermCompactResidual`,
  `Papers.arxiv_2605_16594.twoTermCompactErrorConst`,
  `Papers.arxiv_2605_16594.abs_twoTermCompactResidual_le`: semi-discrete and compact space-time
  truncation residuals and uniform $\mathcal{O}(\tau + h^4)$ error bound.
- `Papers.arxiv_2605_16594.twoTermCompactEq`,
  `Papers.arxiv_2605_16594.IsTwoTermCompactSolution`,
  `Papers.arxiv_2605_16594.existsUnique_twoTermCompactStep`,
  `Papers.arxiv_2605_16594.existsUnique_twoTermCompactSolution`: compact finite-difference scheme
  and unique solvability at all time levels.
- `Papers.arxiv_2605_16594.twoTermCompactEq_integerLimit_ge_two`,
  `Papers.arxiv_2605_16594.twoTermCompactEq_integerLimit_one`: exact reduction at
  $(\alpha, \beta) = (1, 2)$ to the classical three-level backward difference scheme.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2605.16594v1`):
  - Section 1: `mixedCaputoTimeDeriv`, `euclideanLaplacian`,
    `multiTermTFMDWEResidual`, `IsMultiTermTFMDWESolution`, `exists_mixedTFMDWEParameters`,
    `twoTerm_mixedOrder_regime`, `multiTermTFMDWEResidual_two_finOne`,
    `isMultiTermTFMDWESolution_two_finOne_iff`.
  - Section 2 (Eqs. (1)–(3)): `twoTermTFMDWE1DResidual`,
    `IsTwoTermTFMDWE1DSolution`, `isTwoTermTFMDWE1DSolution_initialVelocity_eq_deriv`.
  - Section 2.1:
    `caputoL1Scheme_decomposition`, `caputoL2Scheme_decomposition`.
  - Section 2.2 (Eqs. (15)–(23)):
    `twoTermSemiDiscreteResidual`, `twoTermSemiDiscrete_eq`,
    `twoTermCompactResidual`, `twoTermCompact_eq`, `twoTermCompactErrorConst`,
    `abs_twoTermCompactResidual_le_of_bounds`, `abs_twoTermCompactResidual_le`,
    `twoTermCompactEq`, `IsTwoTermCompactSolution`, `existsUnique_twoTermCompactStep`,
    `existsUnique_twoTermCompactSolution`.
  - Remark 2.3 (Section 2 Eqs. (24)–(27)): `twoTermCompactEq_integerLimit_ge_two`,
    `twoTermCompactEq_integerLimit_one`, `isTwoTermCompactSolution_integerLimit_iff`.

## Formalization Notes

See `README.md#formalization-notes` for the sign correction `-(K₁ R₁ + K₂ R₂)` on the temporal
truncation remainders in Section 2, Eqs. (16)–(17) and for minor typographical index notation
adjustments in Section 2 Eqs. (20), (21), and (25) handled consistently here
using $\varphi_0(t_n)$, $\varphi_1(t_n)$, $\phi_1(x_i)$, and time level $n = 1$.
-/

public section

open MeasureTheory NumericalAnalysis Set
open scoped ContDiff Topology

namespace Papers.arxiv_2605_16594

/-! ### Section 1: Multi-term Time-Fractional Mixed Diffusion-Wave Equation -/

section MultiTermTFMDWE

/-- Multi-term Caputo time derivative anchored at $0$: uses `MeasureTheory.caputoDeriv` (order
ceiling $1$) for $\alpha < 1$, classical `deriv` at $\alpha = 1$, `iteratedDeriv 2` at
$\alpha = 2$, and `MeasureTheory.caputoDerivOrder 2` for $1 < \alpha < 2$. -/
@[expose] noncomputable def mixedCaputoTimeDeriv (α : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α < 1 then MeasureTheory.caputoDeriv α 0 v t
  else if α = 1 then deriv v t
  else if α = 2 then iteratedDeriv 2 v t
  else MeasureTheory.caputoDerivOrder 2 α 0 v t

/-- Definitional unfolding of `mixedCaputoTimeDeriv`. -/
lemma mixedCaputoTimeDeriv_def (α : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv α v t =
      if α < 1 then MeasureTheory.caputoDeriv α 0 v t
      else if α = 1 then deriv v t
      else if α = 2 then iteratedDeriv 2 v t
      else MeasureTheory.caputoDerivOrder 2 α 0 v t := rfl

/-- Evaluation of `mixedCaputoTimeDeriv` in the subdiffusive regime $\alpha < 1$. -/
@[simp, grind =] theorem mixedCaputoTimeDeriv_of_lt_one {α : ℝ} (hα : α < 1)
    (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv α v t = MeasureTheory.caputoDeriv α 0 v t := by
  rw [mixedCaputoTimeDeriv_def, ite_eq_left hα]

/-- Evaluation of `mixedCaputoTimeDeriv` at the integer order $\alpha = 1$ via `deriv`. -/
@[simp, grind =] theorem mixedCaputoTimeDeriv_one (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv 1 v t = deriv v t := by
  simp [mixedCaputoTimeDeriv_def]

/-- Evaluation of `mixedCaputoTimeDeriv` in the closed subdiffusive regime $\alpha \le 1$. -/
@[grind =] theorem mixedCaputoTimeDeriv_of_le_one {α : ℝ} (hα : α ≤ 1)
    (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv α v t =
      if α = 1 then deriv v t else MeasureTheory.caputoDeriv α 0 v t := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · simp
  · simp [hlt, hlt.ne]

/-- Evaluation of `mixedCaputoTimeDeriv` in the superdiffusive regime $1 < \alpha < 2$. -/
@[simp, grind =] theorem mixedCaputoTimeDeriv_of_one_lt_lt_two {α : ℝ} (hα1 : 1 < α)
    (hα2 : α < 2) (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv α v t = MeasureTheory.caputoDerivOrder 2 α 0 v t := by
  rw [mixedCaputoTimeDeriv_def, ite_eq_right (not_lt.mpr hα1.le), ite_eq_right hα1.ne',
    ite_eq_right hα2.ne]

/-- Evaluation of `mixedCaputoTimeDeriv` at the integer order $\alpha = 2$ via `iteratedDeriv 2`. -/
@[simp, grind =] theorem mixedCaputoTimeDeriv_two (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv 2 v t = iteratedDeriv 2 v t := by
  rw [mixedCaputoTimeDeriv_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left rfl]

/-- Evaluation of `mixedCaputoTimeDeriv` in the superdiffusive regime $1 < \alpha$. -/
@[grind =] theorem mixedCaputoTimeDeriv_of_one_lt {α : ℝ} (hα : 1 < α)
    (v : ℝ → ℝ) (t : ℝ) :
    mixedCaputoTimeDeriv α v t =
      if α = 2 then iteratedDeriv 2 v t else MeasureTheory.caputoDerivOrder 2 α 0 v t := by
  rw [mixedCaputoTimeDeriv_def, ite_eq_right (not_lt.mpr hα.le), ite_eq_right hα.ne']

/-- `mixedCaputoTimeDeriv` annihilates constant functions for every real order $\alpha$. -/
@[simp] theorem mixedCaputoTimeDeriv_const (α c t : ℝ) :
    mixedCaputoTimeDeriv α (fun _ ↦ c) t = 0 := by
  rw [mixedCaputoTimeDeriv_def]
  split_ifs
  · exact MeasureTheory.caputoDeriv_const α 0 c t
  · simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  · exact MeasureTheory.caputoDerivOrder_const (by omega) α 0 c t

/-- Euclidean spatial Laplace operator $\Delta w(\mathbf{x}) = \sum_{j = 1}^d \partial_{x_j}^2
w(\mathbf{x})$ on `EuclideanSpace ℝ (Fin d)` computed via directional second derivatives along the
canonical orthonormal basis vectors. -/
@[expose] noncomputable def euclideanLaplacian {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, iteratedDeriv 2 (fun ξ : ℝ ↦ w (x + ξ • EuclideanSpace.single j 1)) 0

/-- Definitional unfolding of `euclideanLaplacian`. -/
lemma euclideanLaplacian_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian w x =
      ∑ j : Fin d, iteratedDeriv 2 (fun ξ : ℝ ↦ w (x + ξ • EuclideanSpace.single j 1)) 0 := rfl

/-- In spatial dimension $d = 1$, `euclideanLaplacian` of a lifted 1D profile `fun y ↦ w (y 0)`
equals the ordinary second derivative `iteratedDeriv 2 w (x 0)`. -/
theorem euclideanLaplacian_fin_one (w : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanLaplacian (fun y ↦ w (y 0)) x = iteratedDeriv 2 w (x 0) := by
  rw [euclideanLaplacian_def, Fin.sum_univ_one]
  have hcoord :
      (fun ξ : ℝ ↦ w ((x + ξ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)) =
        fun ξ : ℝ ↦ w (x 0 + ξ) := by
    ext ξ; simp [EuclideanSpace.single]
  rw [hcoord]
  simpa [add_zero] using congrFun (iteratedDeriv_comp_const_add 2 w (x 0)) 0

/-- Pointwise PDE residual of the multi-term time-fractional mixed diffusion-wave equation:
$\sum_{i = 1}^s K_i \, {}_0^C D_t^{\alpha_i} u(\mathbf{x}, t) - \Delta u(\mathbf{x}, t) -
f(\mathbf{x}, t)$. -/
@[expose] noncomputable def multiTermTFMDWEResidual {d s : ℕ} (K α : Fin s → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (∑ i : Fin s, K i * mixedCaputoTimeDeriv (α i) (fun τ ↦ u x τ) t) -
    euclideanLaplacian (fun y ↦ u y t) x - f x t

/-- Definitional unfolding of `multiTermTFMDWEResidual`. -/
lemma multiTermTFMDWEResidual_def {d s : ℕ} (K α : Fin s → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    multiTermTFMDWEResidual K α f u x t =
      (∑ i : Fin s, K i * mixedCaputoTimeDeriv (α i) (fun τ ↦ u x τ) t) -
        euclideanLaplacian (fun y ↦ u y t) x - f x t := rfl

/-- Solution predicate for the multi-term time-fractional mixed diffusion-wave equation on
$\Omega \times (0, T]$:
$\sum_{i = 1}^s K_i \, {}_0^C D_t^{\alpha_i} u(\mathbf{x}, t) = \Delta u(\mathbf{x}, t) +
f(\mathbf{x}, t)$ for all $\mathbf{x} \in \Omega$ and $t \in (0, T]$.
In the standard mixed regime, the orders satisfy $0 < \alpha_0 < \dots \le 1 < \dots <
\alpha_{s - 1} < 2$ and the weights satisfy $K_i > 0$. -/
def IsMultiTermTFMDWESolution {d s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (K α : Fin s → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
    ∑ i : Fin s, K i * mixedCaputoTimeDeriv (α i) (fun τ ↦ u x τ) t =
      euclideanLaplacian (fun y ↦ u y t) x + f x t

/-- Characterization of `IsMultiTermTFMDWESolution`. -/
@[simp, grind =] theorem isMultiTermTFMDWESolution_iff {d s : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (K α : Fin s → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsMultiTermTFMDWESolution Ω T K α f u ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T,
        ∑ i : Fin s, K i * mixedCaputoTimeDeriv (α i) (fun τ ↦ u x τ) t =
          euclideanLaplacian (fun y ↦ u y t) x + f x t := Iff.rfl

/-- `IsMultiTermTFMDWESolution` is equivalent to vanishing of `multiTermTFMDWEResidual` on
$\Omega \times (0, T]$. -/
theorem isMultiTermTFMDWESolution_iff_residual_eq_zero {d s : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (K α : Fin s → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsMultiTermTFMDWESolution Ω T K α f u ↔
      ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, multiTermTFMDWEResidual K α f u x t = 0 := by
  simp only [isMultiTermTFMDWESolution_iff, multiTermTFMDWEResidual_def, sub_sub, sub_eq_zero]

/-- Consistency of the standing multi-term mixed diffusion-wave parameter regime: for every
$s \ge 2$, there exist strictly increasing fractional orders $0 < \alpha_0 < \dots <
\alpha_{s - 1} < 2$ straddling $1$ and positive coefficients $K_i > 0$. -/
theorem exists_mixedTFMDWEParameters (s : ℕ) (hs : 2 ≤ s) :
    ∃ K α : Fin s → ℝ,
      StrictMono α ∧ (∀ i, 0 < α i ∧ α i < 2) ∧ (∃ i, α i ≤ 1) ∧ (∃ i, 1 < α i) ∧
        (∀ i, 0 < K i) := by
  let α : Fin s → ℝ := fun i ↦ if i.1 = 0 then 1 / 2 else 1 + (i.1 : ℝ) / (s : ℝ)
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  refine ⟨fun _ ↦ 1, α, ?_, ?_, ⟨⟨0, by omega⟩, ?_⟩, ⟨⟨1, by omega⟩, ?_⟩, fun _ ↦ one_pos⟩
  · intro i j hij
    dsimp only [α]
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := by omega
      simp only [hi, ↓reduceIte, hj]
      have hj_pos : (0 : ℝ) < (j.1 : ℝ) / (s : ℝ) :=
        div_pos (by exact_mod_cast (by omega : 0 < j.1)) hs0
      linarith
    · have hj : j.1 ≠ 0 := by omega
      simp only [hi, ↓reduceIte, hj]
      have hij' : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
      gcongr
  · intro i
    dsimp only [α]
    split_ifs with hi
    · norm_num
    · have hi1 : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast (by omega : 0 < i.1)
      have his : (i.1 : ℝ) < (s : ℝ) := by exact_mod_cast i.2
      refine ⟨by positivity, ?_⟩
      linarith [(div_lt_one hs0).mpr his]
  · simp only [α, ↓reduceIte]; norm_num
  · have hs_gt : (1 : ℕ) ≠ 0 := one_ne_zero
    simp only [α, hs_gt, ↓reduceIte, Nat.cast_one]
    linarith [div_pos one_pos hs0]

/-- Two-term specialization of the standing mixed diffusion-wave parameter regime: for
$K_1, K_2 > 0$ and $0 < \alpha < 1 < \beta < 2$, the pair `![α, β]` is strictly increasing in
$(0, 2)$ and straddles $1$, while `![K₁, K₂]` is strictly positive. -/
theorem twoTerm_mixedOrder_regime {K₁ K₂ α β : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hβ2 : β < 2) :
    StrictMono ![α, β] ∧ (∀ i, 0 < ![α, β] i ∧ ![α, β] i < 2) ∧
      ![α, β] 0 ≤ 1 ∧ 1 < ![α, β] 1 ∧ (∀ i, 0 < ![K₁, K₂] i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; linarith
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · simpa using hα1.le
  · simpa using hβ1
  · intro i
    fin_cases i <;> simp [hK₁, hK₂]

end MultiTermTFMDWE

/-! ### Section 2: One-Dimensional Two-Term TFMDWE Initial-Boundary Value Problem -/

section TwoTermIBVP

/-- Pointwise PDE residual of the one-dimensional two-term time-fractional mixed diffusion-wave
equation:
$K_1 \, {}_0^C D_t^\alpha u(x, t) + K_2 \, {}_0^C D_t^\beta u(x, t) -
\partial_x^2 u(x, t) - f(x, t)$. -/
@[expose] noncomputable def twoTermTFMDWE1DResidual (K₁ K₂ α β : ℝ)
    (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
    K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) t -
    iteratedDeriv 2 (fun ξ ↦ u ξ t) x - f x t

/-- Definitional unfolding of `twoTermTFMDWE1DResidual`. -/
lemma twoTermTFMDWE1DResidual_def (K₁ K₂ α β : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    twoTermTFMDWE1DResidual K₁ K₂ α β f u x t =
      K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
        K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) t -
        iteratedDeriv 2 (fun ξ ↦ u ξ t) x - f x t := rfl

/-- Specialization of `multiTermTFMDWEResidual` at $s = 2$ and $d = 1$ with orders
`![α, β]` ($\alpha < 1 < \beta < 2$) and coefficients `![K₁, K₂]` recovers
`twoTermTFMDWE1DResidual`. -/
theorem multiTermTFMDWEResidual_two_finOne {K₁ K₂ α β : ℝ} (hα : α < 1)
    (hβ1 : 1 < β) (hβ2 : β < 2) (f u : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    multiTermTFMDWEResidual ![K₁, K₂] ![α, β] (fun y τ ↦ f (y 0) τ) (fun y τ ↦ u (y 0) τ) x t =
      twoTermTFMDWE1DResidual K₁ K₂ α β f u (x 0) t := by
  rw [multiTermTFMDWEResidual_def, twoTermTFMDWE1DResidual_def, Fin.sum_univ_two,
    euclideanLaplacian_fin_one (fun ξ ↦ u ξ t) x]
  simp [hα, hβ1, hβ2]

/-- Solution predicate for the one-dimensional two-term TFMDWE initial-boundary value problem on
$(0, L) \times (0, T]$:
- governing PDE on $(0, L) \times (0, T]$;
- initial position $u(x, 0) = \phi_0(x)$ and right-sided initial velocity
  $u_t(x, 0^+) = \phi_1(x)$ on $[0, L]$;
- Dirichlet boundary values $u(0, t) = \varphi_0(t)$ and $u(L, t) = \varphi_1(t)$ on $(0, T]$. -/
def IsTwoTermTFMDWE1DSolution (L T K₁ K₂ α β : ℝ) (f : ℝ → ℝ → ℝ)
    (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
    K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
      K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) t =
      iteratedDeriv 2 (fun ξ ↦ u ξ t) x + f x t) ∧
  (∀ x ∈ Set.Icc 0 L,
    u x 0 = φ₀ x ∧ derivWithin (fun s ↦ u x s) (Set.Ici 0) 0 = φ₁ x) ∧
  (∀ t ∈ Set.Ioc 0 T, u 0 t = varphi₀ t ∧ u L t = varphi₁ t)

/-- Definitional unfolding of `IsTwoTermTFMDWE1DSolution`. -/
lemma isTwoTermTFMDWE1DSolution_def (L T K₁ K₂ α β : ℝ) (f : ℝ → ℝ → ℝ)
    (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTwoTermTFMDWE1DSolution L T K₁ K₂ α β f φ₀ φ₁ varphi₀ varphi₁ u ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
        K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
          K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) t =
          iteratedDeriv 2 (fun ξ ↦ u ξ t) x + f x t) ∧
      (∀ x ∈ Set.Icc 0 L,
        u x 0 = φ₀ x ∧ derivWithin (fun s ↦ u x s) (Set.Ici 0) 0 = φ₁ x) ∧
      (∀ t ∈ Set.Ioc 0 T, u 0 t = varphi₀ t ∧ u L t = varphi₁ t) := Iff.rfl

/-- Characterization of `IsTwoTermTFMDWE1DSolution`. -/
@[simp, grind =] theorem isTwoTermTFMDWE1DSolution_iff (L T K₁ K₂ α β : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTwoTermTFMDWE1DSolution L T K₁ K₂ α β f φ₀ φ₁ varphi₀ varphi₁ u ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
        K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
          K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) t =
          iteratedDeriv 2 (fun ξ ↦ u ξ t) x + f x t) ∧
      (∀ x ∈ Set.Icc 0 L,
        u x 0 = φ₀ x ∧ derivWithin (fun s ↦ u x s) (Set.Ici 0) 0 = φ₁ x) ∧
      (∀ t ∈ Set.Ioc 0 T, u 0 t = varphi₀ t ∧ u L t = varphi₁ t) := Iff.rfl

/-- Residual-vanishing reformulation of `IsTwoTermTFMDWE1DSolution`. -/
theorem isTwoTermTFMDWE1DSolution_iff_residual_eq_zero (L T K₁ K₂ α β : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTwoTermTFMDWE1DSolution L T K₁ K₂ α β f φ₀ φ₁ varphi₀ varphi₁ u ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
        twoTermTFMDWE1DResidual K₁ K₂ α β f u x t = 0) ∧
      (∀ x ∈ Set.Icc 0 L,
        u x 0 = φ₀ x ∧ derivWithin (fun s ↦ u x s) (Set.Ici 0) 0 = φ₁ x) ∧
      (∀ t ∈ Set.Ioc 0 T, u 0 t = varphi₀ t ∧ u L t = varphi₁ t) := by
  simp only [isTwoTermTFMDWE1DSolution_iff, twoTermTFMDWE1DResidual_def, sub_sub, sub_eq_zero]

/-- Specialization of `IsMultiTermTFMDWESolution` at $s = 2$ and $d = 1$ with
$\alpha < 1 < \beta < 2$ recovers the governing PDE of the 1D two-term TFMDWE on
$(0, L) \times (0, T]$. -/
theorem isMultiTermTFMDWESolution_two_finOne_iff {L T K₁ K₂ α β : ℝ}
    (hα : α < 1) (hβ1 : 1 < β) (hβ2 : β < 2) (f u : ℝ → ℝ → ℝ) :
    IsMultiTermTFMDWESolution {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 L} T
        ![K₁, K₂] ![α, β] (fun y τ ↦ f (y 0) τ) (fun y τ ↦ u (y 0) τ) ↔
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioc 0 T,
        K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) t +
          K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) t =
          iteratedDeriv 2 (fun ξ ↦ u ξ t) x + f x t := by
  rw [isMultiTermTFMDWESolution_iff_residual_eq_zero]
  simp only [multiTermTFMDWEResidual_two_finOne hα hβ1 hβ2, twoTermTFMDWE1DResidual_def, sub_sub,
    sub_eq_zero]
  constructor
  · intro h x hx t ht
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 x
    have hy0 : y 0 = x := by simp [y, EuclideanSpace.single]
    have hy_mem : y ∈ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Ioo 0 L} := by
      simpa [hy0] using hx
    simpa [hy0] using h y hy_mem t ht
  · intro h y hy t ht
    exact h (y 0) hy t ht

/-- Whenever `fun s ↦ u x s` is differentiable at $0$, the right-sided initial velocity condition
in `IsTwoTermTFMDWE1DSolution` coincides with the full derivative `deriv (fun s ↦ u x s) 0`. -/
theorem isTwoTermTFMDWE1DSolution_initialVelocity_eq_deriv {L T K₁ K₂ α β : ℝ}
    {f : ℝ → ℝ → ℝ} {φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTwoTermTFMDWE1DSolution L T K₁ K₂ α β f φ₀ φ₁ varphi₀ varphi₁ u)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) (hdiff : DifferentiableAt ℝ (fun s ↦ u x s) 0) :
    deriv (fun s ↦ u x s) 0 = φ₁ x := by
  rw [← hdiff.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
  exact (hu.2.1 x hx).2

end TwoTermIBVP

/-! ### Section 2.1: $L_1$ and Modified $L_2$ Caputo Discretization Lemmas -/

section TemporalSchemes

/-- **Subdiffusive $L_1$ Caputo decomposition and $\mathcal{O}(\tau^{2 - \alpha})$ truncation
error**: for $0 < \alpha < 1$, $\tau > 0$, $n \ge 1$, and $v \in C^2([0, n\tau])$,
$${}_0^C D_t^\alpha v(t_n) = \delta_t^\alpha v^n + R_1[v(t_n)], \qquad
|R_1[v(t_n)]| \le c_\alpha \Bigl(\sup_{t \in [0, n\tau]} |v''(t)|\Bigr)\tau^{2 - \alpha},$$
where $c_\alpha = \mathrm{caputoL1ErrorConst}\;\alpha > 0$ depends only on $\alpha$. -/
theorem caputoL1Scheme_decomposition {α τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 ((n : ℝ) * τ))) :
    MeasureTheory.caputoDeriv α 0 v ((n : ℝ) * τ) =
        caputoL1Diff α τ (fun k ↦ v ((k : ℝ) * τ)) n + caputoL1Residual α τ v n ∧
      0 < caputoL1ErrorConst α ∧
      |caputoL1Residual α τ v n| ≤
        caputoL1ErrorConst α *
          sSup ((fun t ↦ |iteratedDerivWithin 2 v (Set.Icc 0 ((n : ℝ) * τ)) t|) ''
            Set.Icc 0 ((n : ℝ) * τ)) * τ ^ (2 - α) :=
  ⟨caputoDeriv_eq_caputoL1Diff_add_residual α τ v n,
   caputoL1ErrorConst_pos hα1,
   abs_caputoL1Residual_le_sSup hα0 hα1 hτ hn hv⟩

/-- **Superdiffusive modified $L_2$ Caputo decomposition and first-order truncation error**: for
$\beta < 2$ (in particular $1 < \beta < 2$), $\tau > 0$, $n \ge 1$,
$v \in C^2([0, n\tau]) \cap C^3((0, n\tau])$, and $|v'''| \in L^1(0, n\tau)$,
$${}_0^C D_t^{2, \beta} v(t_n) = \Delta_t^\beta v^n - \frac{2 b_{n - 1}^{(\beta)}}{\tau^{\beta - 1}}
v'_+(0) + R_2[v(t_n)],$$
with $|R_2[v(t_n)]| \le \frac{9 (n\tau)^{2 - \beta}}{\Gamma(3 - \beta)}
\max_{0 \le k \le n - 1} \int_0^1 |v'''(k\tau + \theta\tau)|\,\mathrm{d}\theta \cdot \tau$. -/
theorem caputoL2Scheme_decomposition {β τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hβ : β < 2) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hv2 : ContDiffOn ℝ 2 v (Set.Icc 0 ((n : ℝ) * τ)))
    (hv3 : ContDiffOn ℝ 3 v (Set.Ioc 0 ((n : ℝ) * τ)))
    (hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 v t|) (Set.Ioo 0 ((n : ℝ) * τ))) :
    MeasureTheory.caputoDerivOrder 2 β 0 v ((n : ℝ) * τ) =
        caputoL2Diff β τ (fun k ↦ v ((k : ℝ) * τ)) n -
          2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * derivWithin v (Set.Ici 0) 0 +
          caputoL2Residual β τ v n ∧
      |caputoL2Residual β τ v n| ≤
        9 * ((n : ℝ) * τ) ^ (2 - β) / Real.Gamma (3 - β) *
          (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
            (fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|) * τ :=
  ⟨caputoDerivOrder_eq_caputoL2Diff_add_residual β τ v n,
   abs_caputoL2Residual_le hβ hτ hn hv2 hv3 hint⟩

end TemporalSchemes

/-! ### Section 2.2: Semi-Discrete and Compact Space-Time Residuals -/

section CompactResiduals

private lemma iteratedDerivWithin_eq_of_subset {f : ℝ → ℝ} {S₁ S₂ : Set ℝ} {n : ℕ}
    (hsub : S₁ ⊆ S₂) (hU₁ : UniqueDiffOn ℝ S₁) (hU₂ : UniqueDiffOn ℝ S₂)
    (hf : ContDiffOn ℝ n f S₂) :
    EqOn (iteratedDerivWithin n f S₁) (iteratedDerivWithin n f S₂) S₁ := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k f S₂) S₂ x :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) hU₂ x (hsub hx)
    have ih' : EqOn (iteratedDerivWithin k f S₁) (iteratedDerivWithin k f S₂) S₁ :=
      ih (hf.of_le (by exact_mod_cast Nat.le_succ k))
    rw [derivWithin_congr ih' (ih' hx)]
    exact (hdiff.hasDerivWithinAt.mono hsub).derivWithin (hU₁ x hx)

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (x : ℝ) (hx : x ∈ Set.Ioo a b) :
    iteratedDerivWithin n f (Set.Icc a b) x = iteratedDeriv n f x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hnhds : Set.Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have heq : iteratedDerivWithin k f (Set.Icc a b) =ᶠ[𝓝 x] iteratedDeriv k f :=
      Filter.eventuallyEq_of_mem hnhds fun y hy ↦ ih y hy
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact heq.deriv_eq

/-- Semi-discrete temporal truncation residual
$-(K_1 R_1[u(x, t_n)] + K_2 R_2[u(x, t_n)])$ arising when replacing the continuous Caputo
derivatives in Section 2 Eq. (15) by the $L_1$ and modified $L_2$ operators in Eq. (16). -/
@[expose] noncomputable def twoTermSemiDiscreteResidual (K₁ K₂ α β τ : ℝ)
    (u : ℝ → ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  -(K₁ * caputoL1Residual α τ (fun s ↦ u x s) n +
      K₂ * caputoL2Residual β τ (fun s ↦ u x s) n)

/-- Definitional unfolding of `twoTermSemiDiscreteResidual`. -/
lemma twoTermSemiDiscreteResidual_def (K₁ K₂ α β τ : ℝ)
    (u : ℝ → ℝ → ℝ) (x : ℝ) (n : ℕ) :
    twoTermSemiDiscreteResidual K₁ K₂ α β τ u x n =
      -(K₁ * caputoL1Residual α τ (fun s ↦ u x s) n +
          K₂ * caputoL2Residual β τ (fun s ↦ u x s) n) := rfl

/-- Exact semi-discrete decomposition at $(x, t_n)$: whenever `u` satisfies the collocated PDE
at $(x, n\tau)$ on $[0, L]$,
$K_1 \delta_t^\alpha U^n(x) + K_2 \Delta_t^\beta U^n(x) = \partial_x^2 u(x, t_n) + f(x, t_n) +
\frac{2 K_2 b_{n - 1}^{(\beta)}}{\tau^{\beta - 1}} u_t(x, 0^+) + R_{\mathrm{semi}}^n(x)$. -/
theorem twoTermSemiDiscrete_eq {L K₁ K₂ α β τ : ℝ} {f u : ℝ → ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hPDE :
      K₁ * MeasureTheory.caputoDeriv α 0 (fun s ↦ u x s) ((n : ℝ) * τ) +
        K₂ * MeasureTheory.caputoDerivOrder 2 β 0 (fun s ↦ u x s) ((n : ℝ) * τ) =
        iteratedDerivWithin 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) (Set.Icc 0 L) x +
          f x ((n : ℝ) * τ)) :
    K₁ * caputoL1Diff α τ (fun k ↦ u x ((k : ℝ) * τ)) n +
        K₂ * caputoL2Diff β τ (fun k ↦ u x ((k : ℝ) * τ)) n =
      iteratedDerivWithin 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) (Set.Icc 0 L) x +
        f x ((n : ℝ) * τ) +
        2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
          derivWithin (fun s ↦ u x s) (Set.Ici 0) 0 +
        twoTermSemiDiscreteResidual K₁ K₂ α β τ u x n := by
  rw [caputoDeriv_eq_caputoL1Diff_add_residual, caputoDerivOrder_eq_caputoL2Diff_add_residual]
    at hPDE
  rw [twoTermSemiDiscreteResidual_def]
  linear_combination hPDE

/-- Interior specialization of `twoTermSemiDiscrete_eq` using `twoTermTFMDWE1DResidual = 0` and
`iteratedDeriv 2` for $x \in (0, L)$. -/
theorem twoTermSemiDiscrete_eq_of_interior {L K₁ K₂ α β τ : ℝ} {f u : ℝ → ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Set.Ioo 0 L) {n : ℕ}
    (hres : twoTermTFMDWE1DResidual K₁ K₂ α β f u x ((n : ℝ) * τ) = 0) :
    K₁ * caputoL1Diff α τ (fun k ↦ u x ((k : ℝ) * τ)) n +
        K₂ * caputoL2Diff β τ (fun k ↦ u x ((k : ℝ) * τ)) n =
      iteratedDeriv 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) x + f x ((n : ℝ) * τ) +
        2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
          derivWithin (fun s ↦ u x s) (Set.Ici 0) 0 +
        twoTermSemiDiscreteResidual K₁ K₂ α β τ u x n := by
  have hinterior :
      iteratedDerivWithin 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) (Set.Icc 0 L) x =
        iteratedDeriv 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) x :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv x hx
  rw [twoTermTFMDWE1DResidual_def, sub_sub, sub_eq_zero, ← hinterior] at hres
  simpa only [hinterior] using twoTermSemiDiscrete_eq (L := L) hres

/-- Full space-time compact truncation residual at interior node $(x_i, t_n)$:
$$R_i^n = -K_1 \mathcal{A}_x R_1[u(x_i, t_n)] - K_2 \mathcal{A}_x R_2[u(x_i, t_n)] +
R_x^3[u(x_i, t_n)].$$ -/
@[expose] noncomputable def twoTermCompactResidual (M : ℕ) (K₁ K₂ α β h τ : ℝ)
    (u : ℝ → ℝ → ℝ) (i n : ℕ) : ℝ :=
  -K₁ * numerovAvg M (fun j ↦ caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n) i -
    K₂ * numerovAvg M (fun j ↦ caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n) i +
    numerovSpatialResidual M h (fun ξ ↦ u ξ ((n : ℝ) * τ)) i

/-- Definitional unfolding of `twoTermCompactResidual`. -/
lemma twoTermCompactResidual_def (M : ℕ) (K₁ K₂ α β h τ : ℝ)
    (u : ℝ → ℝ → ℝ) (i n : ℕ) :
    twoTermCompactResidual M K₁ K₂ α β h τ u i n =
      -K₁ * numerovAvg M (fun j ↦ caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n) i -
        K₂ * numerovAvg M (fun j ↦ caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n) i +
        numerovSpatialResidual M h (fun ξ ↦ u ξ ((n : ℝ) * τ)) i := rfl

/-- Relationship between `twoTermCompactResidual` and the Numerov spatial average of
`twoTermSemiDiscreteResidual` plus `numerovSpatialResidual`. -/
theorem twoTermCompactResidual_eq_numerovAvg (M : ℕ) (K₁ K₂ α β h τ : ℝ)
    (u : ℝ → ℝ → ℝ) (i n : ℕ) :
    twoTermCompactResidual M K₁ K₂ α β h τ u i n =
      numerovAvg M (fun j ↦ twoTermSemiDiscreteResidual K₁ K₂ α β τ u ((j : ℝ) * h) n) i +
        numerovSpatialResidual M h (fun ξ ↦ u ξ ((n : ℝ) * τ)) i := by
  have havg :
      numerovAvg M (fun j ↦ twoTermSemiDiscreteResidual K₁ K₂ α β τ u ((j : ℝ) * h) n) i =
        -K₁ * numerovAvg M (fun j ↦ caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n) i -
          K₂ * numerovAvg M (fun j ↦ caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n) i := by
    have hfun :
        (fun j : ℕ ↦ twoTermSemiDiscreteResidual K₁ K₂ α β τ u ((j : ℝ) * h) n) =
          fun j : ℕ ↦ (-K₁) * caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n +
            (-K₂) * caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n := by
      ext j
      rw [twoTermSemiDiscreteResidual_def]
      ring
    change numerovAvg M (fun j ↦ twoTermSemiDiscreteResidual K₁ K₂ α β τ u ((j : ℝ) * h) n) i = _
    rw [hfun, numerovAvg_add, numerovAvg_const_mul, numerovAvg_const_mul]
    ring
  rw [twoTermCompactResidual_def, havg]

/-- Exact compact space-time discretization decomposition at interior node $1 \le i \le M - 1$
and time level $n$ with spatial step $h = L / M$:
$$K_1 \mathcal{A}_x \delta_t^\alpha U_i^n + K_2 \mathcal{A}_x \Delta_t^\beta U_i^n =
\delta_x^2 U_i^n + \mathcal{A}_x F_i^n + \frac{2 K_2 b_{n - 1}^{(\beta)}}{\tau^{\beta - 1}}
\mathcal{A}_x (U_t)_i^0 + R_i^n.$$ -/
theorem twoTermCompact_eq {L K₁ K₂ α β τ : ℝ} {f u : ℝ → ℝ → ℝ} {M i n : ℕ}
    (hL : 0 < L) (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M)
    (hw : ContDiffOn ℝ 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) (Set.Icc 0 L))
    (hPDE : ∀ j, i - 1 ≤ j → j ≤ i + 1 →
      K₁ * MeasureTheory.caputoDeriv α 0
          (fun s ↦ u ((j : ℝ) * (L / (M : ℝ))) s) ((n : ℝ) * τ) +
        K₂ * MeasureTheory.caputoDerivOrder 2 β 0
          (fun s ↦ u ((j : ℝ) * (L / (M : ℝ))) s) ((n : ℝ) * τ) =
        iteratedDerivWithin 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) (Set.Icc 0 L)
            ((j : ℝ) * (L / (M : ℝ))) +
          f ((j : ℝ) * (L / (M : ℝ))) ((n : ℝ) * τ)) :
    let h := L / (M : ℝ)
    K₁ * numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n) i +
        K₂ * numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n) i =
      spatialSecondDiff h (fun j ↦ u ((j : ℝ) * h) ((n : ℝ) * τ)) i +
        numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i +
        2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
          numerovAvg M (fun j ↦ derivWithin (fun s ↦ u ((j : ℝ) * h) s) (Set.Ici 0) 0) i +
        twoTermCompactResidual M K₁ K₂ α β h τ u i n := by
  intro h
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hh : 0 < h := div_pos hL hM_pos
  let S := Set.Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)
  have hsub : S ⊆ Set.Icc 0 L := by
    refine Set.Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hh.le) ?_
    have hiM' : ((i + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hiM
    calc ((i + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hiM' hh.le
      _ = L := by dsimp [h]; field_simp [hM_pos.ne']
  have hab : ((i - 1 : ℕ) : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h :=
    mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : i - 1 < i + 1)) hh
  have heqOn := iteratedDerivWithin_eq_of_subset hsub (uniqueDiffOn_Icc hab)
    (uniqueDiffOn_Icc hL) hw
  have hL_avg :
      K₁ * numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n) i +
        K₂ * numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n) i =
      numerovAvg M (fun j ↦
        K₁ * caputoL1Diff α τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n +
          K₂ * caputoL2Diff β τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n) i := by
    rw [← numerovAvg_const_mul, ← numerovAvg_const_mul, ← numerovAvg_add]
  have hsemi_pt : ∀ j, i - 1 ≤ j → j ≤ i + 1 →
      K₁ * caputoL1Diff α τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n +
          K₂ * caputoL2Diff β τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n =
        iteratedDerivWithin 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) S ((j : ℝ) * h) +
          f ((j : ℝ) * h) ((n : ℝ) * τ) +
          2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
            derivWithin (fun s ↦ u ((j : ℝ) * h) s) (Set.Ici 0) 0 +
          twoTermSemiDiscreteResidual K₁ K₂ α β τ u ((j : ℝ) * h) n := by
    intro j hj1 hj2
    have hmem : (j : ℝ) * h ∈ S :=
      ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) hh.le,
       mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) hh.le⟩
    rw [heqOn hmem]
    exact twoTermSemiDiscrete_eq (hPDE j hj1 hj2)
  have havg_congr :
      numerovAvg M (fun j ↦
        K₁ * caputoL1Diff α τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n +
          K₂ * caputoL2Diff β τ (fun k ↦ u ((j : ℝ) * h) ((k : ℝ) * τ)) n) i =
      numerovAvg M (fun j ↦
        iteratedDerivWithin 2 (fun ξ ↦ u ξ ((n : ℝ) * τ)) S ((j : ℝ) * h) +
          f ((j : ℝ) * h) ((n : ℝ) * τ) +
          2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
            derivWithin (fun s ↦ u ((j : ℝ) * h) s) (Set.Ici 0) 0 +
          twoTermSemiDiscreteResidual K₁ K₂ α β τ u ((j : ℝ) * h) n) i := by
    rw [numerovAvg_of_interior hi1 hiM, numerovAvg_of_interior hi1 hiM]
    rw [hsemi_pt (i - 1) le_rfl (by omega), hsemi_pt i (by omega) (by omega),
      hsemi_pt (i + 1) (by omega) le_rfl]
  rw [hL_avg, havg_congr, numerovAvg_add, numerovAvg_add, numerovAvg_add, numerovAvg_const_mul,
    twoTermCompactResidual_eq_numerovAvg, numerovSpatialResidual_def]
  change _ = _
  ring

/-- Explicit step-independent $\mathcal{O}(\tau + h^4)$ truncation error constant
$$C_u = K_1 c_\alpha M_{t, 2} T^{1 - \alpha} +
K_2 \frac{9 T^{2 - \beta}}{\Gamma(3 - \beta)} M_{t, 3} + \frac{M_{x, 6}}{240}$$
for the compact finite-difference scheme. -/
@[expose] noncomputable def twoTermCompactErrorConst (T K₁ K₂ α β M_t2 M_t3 M_x6 : ℝ) : ℝ :=
  K₁ * caputoL1ErrorConst α * M_t2 * T ^ (1 - α) +
    K₂ * (9 * T ^ (2 - β) / Real.Gamma (3 - β)) * M_t3 + M_x6 / 240

/-- Definitional unfolding of `twoTermCompactErrorConst`. -/
lemma twoTermCompactErrorConst_def (T K₁ K₂ α β M_t2 M_t3 M_x6 : ℝ) :
    twoTermCompactErrorConst T K₁ K₂ α β M_t2 M_t3 M_x6 =
      K₁ * caputoL1ErrorConst α * M_t2 * T ^ (1 - α) +
        K₂ * (9 * T ^ (2 - β) / Real.Gamma (3 - β)) * M_t3 + M_x6 / 240 := rfl

/-- Nonnegativity of `twoTermCompactErrorConst` under standing positivity assumptions. -/
theorem twoTermCompactErrorConst_nonneg {T K₁ K₂ α β M_t2 M_t3 M_x6 : ℝ}
    (hT : 0 ≤ T) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα1 : α < 1) (hβ2 : β < 2)
    (hM_t2 : 0 ≤ M_t2) (hM_t3 : 0 ≤ M_t3) (hM_x6 : 0 ≤ M_x6) :
    0 ≤ twoTermCompactErrorConst T K₁ K₂ α β M_t2 M_t3 M_x6 := by
  rw [twoTermCompactErrorConst_def]
  have hcα : 0 < caputoL1ErrorConst α := caputoL1ErrorConst_pos hα1
  have hG : 0 < Real.Gamma (3 - β) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma integrableOn_abs_iteratedDeriv_three {v : ℝ → ℝ} {T M : ℝ}
    (hv3 : ContDiffOn ℝ 3 v (Set.Ioc 0 T))
    (hM : ∀ t ∈ Set.Ioo 0 T, |iteratedDeriv 3 v t| ≤ M) :
    IntegrableOn (fun t ↦ |iteratedDeriv 3 v t|) (Set.Ioo 0 T) := by
  have hv3_oo : ContDiffOn ℝ 3 v (Set.Ioo 0 T) := hv3.mono Ioo_subset_Ioc_self
  have hcont_within : ContinuousOn (iteratedDerivWithin 3 v (Set.Ioo 0 T)) (Set.Ioo 0 T) :=
    hv3_oo.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
  have hcont : ContinuousOn (fun t ↦ |iteratedDeriv 3 v t|) (Set.Ioo 0 T) := by
    refine (hcont_within.congr fun t ht ↦ ?_).abs
    exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hv3_oo.contDiffAt (Ioo_mem_nhds ht.1 ht.2)) ht).symm
  have hmeas : AEStronglyMeasurable (fun t ↦ |iteratedDeriv 3 v t|)
      (volume.restrict (Set.Ioo 0 T)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioo 0 T) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_abs]
  exact hM t ht

/-- Explicit $\mathcal{O}(\tau + h^4)$ truncation error bound for `twoTermCompactResidual` with
step-independent constant `twoTermCompactErrorConst T K₁ K₂ α β M_t2 M_t3 M_x6`. -/
theorem abs_twoTermCompactResidual_le_of_bounds {L T K₁ K₂ α β M_t2 M_t3 M_x6 : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ2 : β < 2)
    (hu_t2 : ∀ x ∈ Set.Icc 0 L, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T))
    (hM_t2 : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t| ≤ M_t2)
    (hu_t3 : ∀ x ∈ Set.Icc 0 L, ContDiffOn ℝ 3 (fun t ↦ u x t) (Set.Ioc 0 T))
    (hM_t3 : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ioo 0 T,
      |iteratedDeriv 3 (fun s ↦ u x s) t| ≤ M_t3)
    (hu_x6 : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 6 (fun x ↦ u x t) (Set.Icc 0 L))
    (hM_x6 : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L,
      |iteratedDerivWithin 6 (fun ξ ↦ u ξ t) (Set.Icc 0 L) x| ≤ M_x6)
    {M N i n : ℕ} (hi1 : 1 ≤ i) (hiM : i + 1 ≤ M) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |twoTermCompactResidual M K₁ K₂ α β (L / (M : ℝ)) (T / (N : ℝ)) u i n| ≤
      twoTermCompactErrorConst T K₁ K₂ α β M_t2 M_t3 M_x6 *
        (T / (N : ℝ) + (L / (M : ℝ)) ^ 4) := by
  let h : ℝ := L / (M : ℝ)
  let τ : ℝ := T / (N : ℝ)
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh : 0 < h := div_pos hL hM_pos
  have hτ : 0 < τ := div_pos hT hN_pos
  have hτ_le_T : τ ≤ T := div_le_self hT.le (by exact_mod_cast (by omega : 1 ≤ N))
  have hnτ_pos : 0 < (n : ℝ) * τ := mul_pos (by exact_mod_cast hn1) hτ
  have hnτ_le_T : (n : ℝ) * τ ≤ T := by
    have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    calc (n : ℝ) * τ ≤ (N : ℝ) * τ := mul_le_mul_of_nonneg_right hnN' hτ.le
      _ = T := by dsimp [τ]; field_simp [hN_pos.ne']
  have hM_t2_nn : 0 ≤ M_t2 := (abs_nonneg _).trans (hM_t2 0 ⟨le_rfl, hL.le⟩ 0 ⟨le_rfl, hT.le⟩)
  have hM_t3_nn : 0 ≤ M_t3 :=
    (abs_nonneg _).trans (hM_t3 0 ⟨le_rfl, hL.le⟩ (T / 2) ⟨by linarith, by linarith⟩)
  have hM_x6_nn : 0 ≤ M_x6 := (abs_nonneg _).trans (hM_x6 0 ⟨le_rfl, hT.le⟩ 0 ⟨le_rfl, hL.le⟩)
  have hx_mem : ∀ j, j ≤ M → (j : ℝ) * h ∈ Set.Icc 0 L := fun j hj ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh.le, ?_⟩
    have hj' : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    calc (j : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hj' hh.le
      _ = L := by dsimp [h]; field_simp [hM_pos.ne']
  have hL1_pt : ∀ j, j ≤ M →
      |caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n| ≤
        caputoL1ErrorConst α * M_t2 * T ^ (1 - α) * τ := by
    intro j hj
    have hxj := hx_mem j hj
    have hsub_t : Set.Icc 0 ((n : ℝ) * τ) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hnτ_le_T
    have hv2 := (hu_t2 _ hxj).mono hsub_t
    have heqOn := iteratedDerivWithin_eq_of_subset hsub_t (uniqueDiffOn_Icc hnτ_pos)
      (uniqueDiffOn_Icc hT) (hu_t2 _ hxj)
    have hbound1 := abs_caputoL1Residual_le_of_iteratedDerivWithin_bound hα0 hα1 hτ hn1 hv2
      fun t ht ↦ by rw [heqOn ht]; exact hM_t2 _ hxj t (hsub_t ht)
    have hrpow_tau : τ ^ (2 - α) = τ ^ (1 - α) * τ := by
      calc τ ^ (2 - α) = τ ^ ((1 - α) + 1) := by ring_nf
        _ = τ ^ (1 - α) * τ ^ (1 : ℝ) := Real.rpow_add hτ (1 - α) 1
        _ = τ ^ (1 - α) * τ := by rw [Real.rpow_one]
    have hrpow_le : τ ^ (1 - α) ≤ T ^ (1 - α) :=
      Real.rpow_le_rpow hτ.le hτ_le_T (by linarith)
    have hcα : 0 < caputoL1ErrorConst α := caputoL1ErrorConst_pos hα1
    calc |caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n|
        ≤ caputoL1ErrorConst α * M_t2 * τ ^ (2 - α) := hbound1
      _ = caputoL1ErrorConst α * M_t2 * (τ ^ (1 - α) * τ) := by rw [hrpow_tau]
      _ ≤ caputoL1ErrorConst α * M_t2 * (T ^ (1 - α) * τ) := by
          gcongr
      _ = caputoL1ErrorConst α * M_t2 * T ^ (1 - α) * τ := by ring
  have hL2_pt : ∀ j, j ≤ M →
      |caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n| ≤
        9 * T ^ (2 - β) / Real.Gamma (3 - β) * M_t3 * τ := by
    intro j hj
    have hxj := hx_mem j hj
    have hv2 := (hu_t2 _ hxj).mono (Set.Icc_subset_Icc_right hnτ_le_T)
    have hv3 := (hu_t3 _ hxj).mono (Set.Ioc_subset_Ioc_right hnτ_le_T)
    have hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) t|)
        (Set.Ioo 0 ((n : ℝ) * τ)) :=
      (integrableOn_abs_iteratedDeriv_three (hu_t3 _ hxj) (hM_t3 _ hxj)).mono_set
        (Set.Ioo_subset_Ioo_right hnτ_le_T)
    have hbound2 := abs_caputoL2Residual_le hβ2 hτ hn1 hv2 hv3 hint
    have hsup_le :
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ∫ θ in (0 : ℝ)..1,
            |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|) ≤ M_t3 := by
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hmap : MapsTo (fun θ : ℝ ↦ (k : ℝ) * τ + θ * τ) (Set.Ioo 0 1) (Set.Ioo 0 T) := by
        intro θ hθ
        have hθ0 : 0 < θ := hθ.1
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt
        have hlt_n : (k : ℝ) * τ + θ * τ < (n : ℝ) * τ := by
          calc (k : ℝ) * τ + θ * τ < (k : ℝ) * τ + 1 * τ := by nlinarith [hθ.2]
            _ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
            _ ≤ (n : ℝ) * τ := mul_le_mul_of_nonneg_right hk1 hτ.le
        exact ⟨by positivity, lt_of_lt_of_le hlt_n hnτ_le_T⟩
      have hcont_cell : ContinuousOn
          (fun θ : ℝ ↦ |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|)
          (Set.Ioo 0 1) := by
        have hv3_oo : ContDiffOn ℝ 3 (fun s ↦ u ((j : ℝ) * h) s) (Set.Ioo 0 T) :=
          (hu_t3 _ hxj).mono Ioo_subset_Ioc_self
        have hc3 : ContinuousOn
            (iteratedDerivWithin 3 (fun s ↦ u ((j : ℝ) * h) s) (Set.Ioo 0 T)) (Set.Ioo 0 T) :=
          hv3_oo.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
        have haff : ContinuousOn (fun θ : ℝ ↦ (k : ℝ) * τ + θ * τ) (Set.Ioo 0 1) :=
          continuousOn_const.add (continuousOn_id.mul continuousOn_const)
        have hcomp : ContinuousOn
            ((iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s)) ∘ (fun θ : ℝ ↦ (k : ℝ) * τ + θ * τ))
            (Set.Ioo 0 1) :=
          (hc3.congr fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
            (hv3_oo.contDiffAt (Ioo_mem_nhds ht.1 ht.2)) ht).symm).comp haff hmap
        exact hcomp.abs
      have hint_lhs : IntervalIntegrable
          (fun θ : ℝ ↦ |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|)
          volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have hdom : IntegrableOn (fun _ : ℝ ↦ M_t3) (Set.Ioo 0 1) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        refine hdom.mono' (hcont_cell.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        rw [Real.norm_eq_abs, abs_abs]
        exact hM_t3 _ hxj _ (hmap hθ)
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      calc ∫ θ in Set.Ioo 0 1,
              |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|
          ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, M_t3 :=
            setIntegral_mono_on
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_lhs)
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
              fun θ hθ ↦ hM_t3 _ hxj _ (hmap hθ)
        _ = M_t3 := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_const, smul_eq_mul]; ring
    have hsup_nn :
        0 ≤ (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ∫ θ in (0 : ℝ)..1,
            |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|) :=
      le_trans
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
        (Finset.le_sup'
          (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..1,
            |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|)
          (Finset.mem_range.mpr hn1))
    have hG3 : 0 < Real.Gamma (3 - β) := Real.Gamma_pos_of_pos (by linarith)
    have hrpow_T : ((n : ℝ) * τ) ^ (2 - β) ≤ T ^ (2 - β) :=
      Real.rpow_le_rpow hnτ_pos.le hnτ_le_T (by linarith)
    calc |caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n|
        ≤ 9 * ((n : ℝ) * τ) ^ (2 - β) / Real.Gamma (3 - β) *
            (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
              (fun k ↦ ∫ θ in (0 : ℝ)..1,
                |iteratedDeriv 3 (fun s ↦ u ((j : ℝ) * h) s) ((k : ℝ) * τ + θ * τ)|) * τ :=
          hbound2
      _ ≤ 9 * T ^ (2 - β) / Real.Gamma (3 - β) * M_t3 * τ := by gcongr
  have havg1 :
      |numerovAvg M (fun j ↦ caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n) i| ≤
        caputoL1ErrorConst α * M_t2 * T ^ (1 - α) * τ :=
    abs_numerovAvg_le hi1 hiM _ (hL1_pt (i - 1) (by omega)) (hL1_pt i (by omega))
      (hL1_pt (i + 1) hiM)
  have havg2 :
      |numerovAvg M (fun j ↦ caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n) i| ≤
        9 * T ^ (2 - β) / Real.Gamma (3 - β) * M_t3 * τ :=
    abs_numerovAvg_le hi1 hiM _ (hL2_pt (i - 1) (by omega)) (hL2_pt i (by omega))
      (hL2_pt (i + 1) hiM)
  have hx3 :
      |numerovSpatialResidual M h (fun ξ ↦ u ξ ((n : ℝ) * τ)) i| ≤ M_x6 / 240 * h ^ 4 := by
    let Sx := Set.Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)
    have hsub_x : Sx ⊆ Set.Icc 0 L :=
      Set.Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hh.le) (hx_mem (i + 1) hiM).2
    have hab_x : ((i - 1 : ℕ) : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : i - 1 < i + 1)) hh
    have hnt_mem : (n : ℝ) * τ ∈ Set.Icc 0 T := ⟨hnτ_pos.le, hnτ_le_T⟩
    have heqOn_x := iteratedDerivWithin_eq_of_subset hsub_x (uniqueDiffOn_Icc hab_x)
      (uniqueDiffOn_Icc hL) (hu_x6 _ hnt_mem)
    exact abs_numerovSpatialResidual_le hi1 hiM hh ((hu_x6 _ hnt_mem).mono hsub_x)
      fun x hx ↦ by rw [heqOn_x hx]; exact hM_x6 _ hnt_mem x (hsub_x hx)
  have htri : |twoTermCompactResidual M K₁ K₂ α β h τ u i n| ≤
      K₁ * |numerovAvg M (fun j ↦ caputoL1Residual α τ (fun s ↦ u ((j : ℝ) * h) s) n) i| +
        K₂ * |numerovAvg M (fun j ↦ caputoL2Residual β τ (fun s ↦ u ((j : ℝ) * h) s) n) i| +
        |numerovSpatialResidual M h (fun ξ ↦ u ξ ((n : ℝ) * τ)) i| := by
    rw [twoTermCompactResidual_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg hK₁]
    · rw [abs_mul, abs_of_nonneg hK₂]
  have hcα : 0 < caputoL1ErrorConst α := caputoL1ErrorConst_pos hα1
  have hG3 : 0 < Real.Gamma (3 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hc1_nn : 0 ≤ K₁ * caputoL1ErrorConst α * M_t2 * T ^ (1 - α) := by positivity
  have hc2_nn : 0 ≤ K₂ * (9 * T ^ (2 - β) / Real.Gamma (3 - β)) * M_t3 := by positivity
  have hc3_nn : 0 ≤ M_x6 / 240 := by positivity
  calc |twoTermCompactResidual M K₁ K₂ α β h τ u i n|
      ≤ K₁ * (caputoL1ErrorConst α * M_t2 * T ^ (1 - α) * τ) +
          K₂ * (9 * T ^ (2 - β) / Real.Gamma (3 - β) * M_t3 * τ) + M_x6 / 240 * h ^ 4 :=
        htri.trans (by gcongr)
    _ = (K₁ * caputoL1ErrorConst α * M_t2 * T ^ (1 - α) +
          K₂ * (9 * T ^ (2 - β) / Real.Gamma (3 - β)) * M_t3) * τ + M_x6 / 240 * h ^ 4 := by ring
    _ ≤ twoTermCompactErrorConst T K₁ K₂ α β M_t2 M_t3 M_x6 * (τ + h ^ 4) := by
        rw [twoTermCompactErrorConst_def]; nlinarith [hτ, pow_nonneg hh.le 4]

private lemma norm_iteratedFDerivWithin_const_add_clm_le {a b : ℝ} (hab : a < b)
    (c : ℝ × ℝ) (L_m : ℝ →L[ℝ] ℝ × ℝ) (hL_m : ‖L_m‖ ≤ 1) {i : ℕ} (hi : 1 ≤ i)
    {z : ℝ} (hz : z ∈ Set.Icc a b) :
    ‖iteratedFDerivWithin ℝ i (fun s ↦ c + L_m s) (Set.Icc a b) z‖ ≤ 1 := by
  have hf : ContDiff ℝ ⊤ (fun s ↦ c + L_m s) := contDiff_const.add L_m.contDiff
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) (hf.contDiffAt.of_le le_top) hz]
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hd : HasFDerivAt (fun s ↦ c + L_m s) L_m z :=
      (hasFDerivAt_const c z).add L_m.hasFDerivAt |>.congr_fderiv (by simp)
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
    rw [iteratedFDeriv_one_apply, hd.fderiv, Fin.prod_univ_one, one_mul]
    exact (L_m.le_opNorm (m 0)).trans
      (by simpa using mul_le_mul_of_nonneg_right hL_m (norm_nonneg (m 0)))
  · have hfd1 : iteratedFDeriv ℝ 1 (fun s ↦ c + L_m s) =
        fun _ ↦ iteratedFDeriv ℝ 1 (fun s ↦ c + L_m s) 0 := by
      funext w; apply ContinuousMultilinearMap.ext; intro m
      have hd : ∀ u, HasFDerivAt (fun s ↦ c + L_m s) L_m u := fun u ↦
        (hasFDerivAt_const c u).add L_m.hasFDerivAt |>.congr_fderiv (by simp)
      simp [iteratedFDeriv_one_apply, (hd w).fderiv, (hd 0).fderiv]
    have hfd2 : ∀ n, 2 ≤ n → iteratedFDeriv ℝ n (fun s ↦ c + L_m s) = 0 := by
      intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      induction k with
      | zero =>
        funext w; rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd1]
        simp only [fderiv_const_apply]; exact map_zero _
      | succ k ih =>
        funext w; rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih (by omega)]; simp
    rw [hfd2 i hi2]; simp

private lemma abs_iteratedDerivWithin_aff_comp_le {a b : ℝ} (hab : a < b)
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {u2 : ℝ × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 6 u2 S) (c : ℝ × ℝ) (L_m : ℝ →L[ℝ] ℝ × ℝ) (hL_m : ‖L_m‖ ≤ 1)
    (hmaps : MapsTo (fun s ↦ c + L_m s) (Set.Icc a b) S)
    {C : ℝ} (hC : ∀ m ≤ 6, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ m u2 S p‖ ≤ C)
    (k : ℕ) (hk : k ≤ 6) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    |iteratedDerivWithin k (fun s ↦ u2 (c + L_m s)) (Set.Icc a b) z| ≤
      (k.factorial : ℝ) * C := by
  let g : ℝ → ℝ × ℝ := fun s ↦ c + L_m s
  change |iteratedDerivWithin k (u2 ∘ g) (Set.Icc a b) z| ≤ _
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
  have hg_cd : ContDiffOn ℝ 6 g (Set.Icc a b) := (contDiff_const.add L_m.contDiff).contDiffOn
  have hcomp := norm_iteratedFDerivWithin_comp_le (D := 1) hu2 hg_cd (by exact_mod_cast hk) hS
    (uniqueDiffOn_Icc hab) hmaps hz (fun i hi ↦ hC i (hi.trans hk) (g z) (hmaps hz))
    fun i hi _ ↦ by
      rw [one_pow]; exact norm_iteratedFDerivWithin_const_add_clm_le hab c L_m hL_m hi hz
  calc ‖(iteratedFDerivWithin ℝ k (u2 ∘ g) (Set.Icc a b) z) fun _ ↦ 1‖
      ≤ ‖iteratedFDerivWithin ℝ k (u2 ∘ g) (Set.Icc a b) z‖ * ∏ _ : Fin k, ‖(1 : ℝ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (k.factorial : ℝ) * C := by simpa using hcomp

/-- **Combined $\mathcal{O}(\tau + h^4)$ truncation error bound**: for any solution $u$ of class
$C^6$ on $[0, L] \times [0, T]$, there exists a nonnegative constant $C_u$ independent of the mesh
parameters $M, N, h = L/M, \tau = T/N$ such that $|R_i^n| \le C_u (\tau + h^4)$ for all
$1 \le i \le M - 1$ and $1 \le n \le N$. -/
theorem abs_twoTermCompactResidual_le {L T K₁ K₂ α β : ℝ} {u : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ2 : β < 2)
    (hu : ContDiffOn ℝ 6 (Function.uncurry u) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ∃ C ≥ 0, ∀ (M N i n : ℕ), 1 ≤ i → i + 1 ≤ M → 1 ≤ n → n ≤ N →
      |twoTermCompactResidual M K₁ K₂ α β (L / (M : ℝ)) (T / (N : ℝ)) u i n| ≤
        C * (T / (N : ℝ) + (L / (M : ℝ)) ^ 4) := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hL).prod (uniqueDiffOn_Icc hT)
  have hbound : ∀ m ≤ 6, ∃ C_m ≥ 0, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ m (Function.uncurry u) S p‖ ≤ C_m := fun m hm ↦ by
    obtain ⟨C_m, hC_m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hS_ud)
    exact ⟨max C_m 0, le_max_right _ _, fun p hp ↦ (hC_m p hp).trans (le_max_left _ _)⟩
  choose C_fun hC_nn hC_le using fun (m : Fin 7) ↦ hbound m.1 (by omega)
  let B : ℝ := (Finset.univ : Finset (Fin 7)).sup' Finset.univ_nonempty C_fun
  have hB_nn : 0 ≤ B := (hC_nn ⟨0, by omega⟩).trans (Finset.le_sup' C_fun (Finset.mem_univ _))
  have hB_all : ∀ m ≤ 6, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ m (Function.uncurry u) S p‖ ≤ B :=
    fun m hm p hp ↦ (hC_le ⟨m, by omega⟩ p hp).trans (Finset.le_sup' C_fun (Finset.mem_univ _))
  have hinr_le : ‖ContinuousLinearMap.inr ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by simp [Prod.norm_def]
  have hinl_le : ‖ContinuousLinearMap.inl ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by simp [Prod.norm_def]
  have hu_t : ∀ x ∈ Set.Icc 0 L, ContDiffOn ℝ 6 (fun t ↦ u x t) (Set.Icc 0 T) := fun x hx ↦
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht ↦ ⟨hx, ht⟩
  have hu_x : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 6 (fun x ↦ u x t) (Set.Icc 0 L) := fun t ht ↦
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx ↦ ⟨hx, ht⟩
  have hM_t2 : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t| ≤ 2 * B := fun x hx t ht ↦ by
    simpa [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] using
      abs_iteratedDerivWithin_aff_comp_le hT hS_ud hu (x, 0) (ContinuousLinearMap.inr ℝ ℝ ℝ)
        hinr_le (fun s hs ↦ ⟨by simpa using hx, by simpa using hs⟩) hB_all 2 (by omega) ht
  have hM_t3 : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Ioo 0 T,
      |iteratedDeriv 3 (fun s ↦ u x s) t| ≤ 6 * B := fun x hx t ht ↦ by
    rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv t ht]
    simpa [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] using
      abs_iteratedDerivWithin_aff_comp_le hT hS_ud hu (x, 0) (ContinuousLinearMap.inr ℝ ℝ ℝ)
        hinr_le (fun s hs ↦ ⟨by simpa using hx, by simpa using hs⟩) hB_all 3 (by omega)
        (Ioo_subset_Icc_self ht)
  have hM_x6 : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L,
      |iteratedDerivWithin 6 (fun ξ ↦ u ξ t) (Set.Icc 0 L) x| ≤ 720 * B := fun t ht x hx ↦ by
    simpa [show ((6 : ℕ).factorial : ℝ) = 720 by norm_num] using
      abs_iteratedDerivWithin_aff_comp_le hL hS_ud hu (0, t) (ContinuousLinearMap.inl ℝ ℝ ℝ)
        hinl_le (fun ξ hξ ↦ ⟨by simpa using hξ, by simpa using ht⟩) hB_all 6 le_rfl hx
  refine ⟨twoTermCompactErrorConst T K₁ K₂ α β (2 * B) (6 * B) (720 * B),
    twoTermCompactErrorConst_nonneg hT.le hK₁ hK₂ hα1 hβ2 (by positivity) (by positivity)
      (by positivity), fun M N i n hi1 hiM hn1 hnN ↦ ?_⟩
  exact abs_twoTermCompactResidual_le_of_bounds hL hT hK₁ hK₂ hα0 hα1 hβ2
    (fun x hx ↦ (hu_t x hx).of_le (by norm_num)) hM_t2
    (fun x hx ↦ ((hu_t x hx).mono Ioc_subset_Icc_self).of_le (by norm_num)) hM_t3
    hu_x hM_x6 hi1 hiM hn1 hnN

end CompactResiduals

/-! ### Section 2.2 (continued): Compact Scheme and Unique Solvability -/

section CompactSchemeSolvability

/-- Interior compact finite-difference equation at time level $n$ and spatial node $i$:
$$K_1 \mathcal{A}_x \delta_t^\alpha u_i^n + K_2 \mathcal{A}_x \Delta_t^\beta u_i^n =
\delta_x^2 u_i^n + \mathcal{A}_x F_i^n + \frac{2 K_2 b_{n - 1}^{(\beta)}}{\tau^{\beta - 1}}
\mathcal{A}_x \phi_1(x_i).$$ -/
noncomputable def twoTermCompactEq (M : ℕ) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) (n i : ℕ) : Prop :=
  K₁ * numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ uGrid k j) n) i +
    K₂ * numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ uGrid k j) n) i =
    spatialSecondDiff h (uGrid n) i +
      numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i +
      2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
        numerovAvg M (fun j ↦ φ₁ ((j : ℝ) * h)) i

/-- Definitional unfolding of `twoTermCompactEq`. -/
lemma twoTermCompactEq_def (M : ℕ) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) (n i : ℕ) :
    twoTermCompactEq M K₁ K₂ α β h τ f φ₁ uGrid n i ↔
      K₁ * numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ uGrid k j) n) i +
        K₂ * numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ uGrid k j) n) i =
        spatialSecondDiff h (uGrid n) i +
          numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i +
          2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
            numerovAvg M (fun j ↦ φ₁ ((j : ℝ) * h)) i := Iff.rfl

/-- Characterization of `twoTermCompactEq`. -/
@[simp, grind =] theorem twoTermCompactEq_iff (M : ℕ) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) (n i : ℕ) :
    twoTermCompactEq M K₁ K₂ α β h τ f φ₁ uGrid n i ↔
      K₁ * numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ uGrid k j) n) i +
        K₂ * numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ uGrid k j) n) i =
        spatialSecondDiff h (uGrid n) i +
          numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i +
          2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
            numerovAvg M (fun j ↦ φ₁ ((j : ℝ) * h)) i := Iff.rfl

/-- Full grid solution predicate for the compact finite-difference scheme on
$\{0, \dots, N\} \times \{0, \dots, M\}$ with zero exterior support outside $n \le N$ and
$i \le M$. -/
def IsTwoTermCompactSolution (M N : ℕ) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ N → ∀ i, 1 ≤ i → i + 1 ≤ M →
    twoTermCompactEq M K₁ K₂ α β h τ f φ₁ uGrid n i) ∧
  (∀ i, i ≤ M → uGrid 0 i = φ₀ ((i : ℝ) * h)) ∧
  (∀ n, 1 ≤ n → n ≤ N →
    uGrid n 0 = varphi₀ ((n : ℝ) * τ) ∧ uGrid n M = varphi₁ ((n : ℝ) * τ)) ∧
  (∀ n i, N < n ∨ M < i → uGrid n i = 0)

/-- Definitional unfolding of `IsTwoTermCompactSolution`. -/
lemma isTwoTermCompactSolution_def (M N : ℕ) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) :
    IsTwoTermCompactSolution M N K₁ K₂ α β h τ f φ₀ φ₁ varphi₀ varphi₁ uGrid ↔
      (∀ n, 1 ≤ n → n ≤ N → ∀ i, 1 ≤ i → i + 1 ≤ M →
        twoTermCompactEq M K₁ K₂ α β h τ f φ₁ uGrid n i) ∧
      (∀ i, i ≤ M → uGrid 0 i = φ₀ ((i : ℝ) * h)) ∧
      (∀ n, 1 ≤ n → n ≤ N →
        uGrid n 0 = varphi₀ ((n : ℝ) * τ) ∧ uGrid n M = varphi₁ ((n : ℝ) * τ)) ∧
      (∀ n i, N < n ∨ M < i → uGrid n i = 0) := Iff.rfl

/-- Characterization of `IsTwoTermCompactSolution`. -/
@[simp, grind =] theorem isTwoTermCompactSolution_iff (M N : ℕ) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) :
    IsTwoTermCompactSolution M N K₁ K₂ α β h τ f φ₀ φ₁ varphi₀ varphi₁ uGrid ↔
      (∀ n, 1 ≤ n → n ≤ N → ∀ i, 1 ≤ i → i + 1 ≤ M →
        twoTermCompactEq M K₁ K₂ α β h τ f φ₁ uGrid n i) ∧
      (∀ i, i ≤ M → uGrid 0 i = φ₀ ((i : ℝ) * h)) ∧
      (∀ n, 1 ≤ n → n ≤ N →
        uGrid n 0 = varphi₀ ((n : ℝ) * τ) ∧ uGrid n M = varphi₁ ((n : ℝ) * τ)) ∧
      (∀ n i, N < n ∨ M < i → uGrid n i = 0) := Iff.rfl

/-- Implicit Helmholtz coefficient multiplying $\mathcal{A}_x u^n$ at time level $n \ge 1$:
$K_1 a_0^{(\alpha)} \tau^{-\alpha} + 2 K_2 b_0^{(\beta)} \tau^{-\beta}$ at $n = 1$, and
$K_1 a_0^{(\alpha)} \tau^{-\alpha} + K_2 b_0^{(\beta)} \tau^{-\beta}$ at $n \ge 2$. -/
@[expose] noncomputable def twoTermCompactLeadingCoeff (K₁ K₂ α β τ : ℝ) (n : ℕ) : ℝ :=
  K₁ * caputoL1Weight α 0 / τ ^ α +
    (if n = 1 then 2 else 1) * K₂ * caputoL2Weight β 0 / τ ^ β

/-- Definitional unfolding of `twoTermCompactLeadingCoeff`. -/
lemma twoTermCompactLeadingCoeff_def (K₁ K₂ α β τ : ℝ) (n : ℕ) :
    twoTermCompactLeadingCoeff K₁ K₂ α β τ n =
      K₁ * caputoL1Weight α 0 / τ ^ α +
        (if n = 1 then 2 else 1) * K₂ * caputoL2Weight β 0 / τ ^ β := rfl

/-- Strict positivity of `twoTermCompactLeadingCoeff` for $K_1, K_2 > 0$, $\tau > 0$,
$\alpha < 2$, and $\beta < 3$. -/
theorem twoTermCompactLeadingCoeff_pos {K₁ K₂ α β τ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hα : α < 2) (hβ : β < 3) (hτ : 0 < τ) (n : ℕ) :
    0 < twoTermCompactLeadingCoeff K₁ K₂ α β τ n := by
  rw [twoTermCompactLeadingCoeff_def, caputoL1Weight_zero, caputoL2Weight_zero]
  have hGα : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hGβ : 0 < Real.Gamma (3 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hc : (0 : ℝ) < if n = 1 then 2 else 1 := by split_ifs <;> norm_num
  positivity

private lemma caputoL1Diff_congr_le (α τ : ℝ) {u v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, u k = v k) : caputoL1Diff α τ u n = caputoL1Diff α τ v n := by
  rw [caputoL1Diff_def, caputoL1Diff_def, h n le_rfl, h 0 (Nat.zero_le n)]
  have hsum :
      ∑ k ∈ Finset.Ico 1 n, (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * u k =
        ∑ k ∈ Finset.Ico 1 n, (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * v k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_Ico.mp hk).2.le]
  rw [hsum]

private lemma caputoL2Diff_congr_le (β τ : ℝ) {u v : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ k ≤ n, u k = v k) : caputoL2Diff β τ u n = caputoL2Diff β τ v n := by
  rw [caputoL2Diff_def, caputoL2Diff_def, h 1 hn, h 0 (Nat.zero_le n)]
  congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [h k hkn, h (k - 1) (by omega), h (k - 2) (by omega)]

private lemma caputoL1Diff_step_decomp (α τ : ℝ) (uStep : ℕ → ℝ) (uHist : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    caputoL1Diff α τ (fun k ↦ if k = n then uStep j else uHist k j) n =
      caputoL1Weight α 0 / τ ^ α * uStep j +
        caputoL1Diff α τ (fun k ↦ if k < n then uHist k j else 0) n := by
  let e : ℕ → ℝ := fun k ↦ if k = n then uStep j else 0
  let p : ℕ → ℝ := fun k ↦ if k < n then uHist k j else 0
  have hcongr : ∀ k ≤ n, (if k = n then uStep j else uHist k j) = e k + p k := fun k hk ↦ by
    by_cases hkn : k = n
    · simp [e, p, hkn]
    · simp [e, p, hkn, lt_of_le_of_ne hk hkn]
  have he : caputoL1Diff α τ e n = caputoL1Weight α 0 / τ ^ α * uStep j := by
    rw [caputoL1Diff_def]
    have hn0 : (0 : ℕ) ≠ n := by omega
    have hsum : ∑ k ∈ Finset.Ico 1 n,
        (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * e k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [e, (Finset.mem_Ico.mp hk).2.ne]
    simp only [e, ↓reduceIte, hn0, hsum, sub_zero, mul_zero]; ring
  rw [caputoL1Diff_congr_le α τ hcongr, caputoL1Diff_add, he]

private lemma caputoL2Diff_step_decomp (β τ : ℝ) (uStep : ℕ → ℝ) (uHist : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    caputoL2Diff β τ (fun k ↦ if k = n then uStep j else uHist k j) n =
      (if n = 1 then 2 else 1) * caputoL2Weight β 0 / τ ^ β * uStep j +
        caputoL2Diff β τ (fun k ↦ if k < n then uHist k j else 0) n := by
  let e : ℕ → ℝ := fun k ↦ if k = n then uStep j else 0
  let p : ℕ → ℝ := fun k ↦ if k < n then uHist k j else 0
  have hcongr : ∀ k ≤ n, (if k = n then uStep j else uHist k j) = e k + p k := fun k hk ↦ by
    by_cases hkn : k = n
    · simp [e, p, hkn]
    · simp [e, p, hkn, lt_of_le_of_ne hk hkn]
  have he : caputoL2Diff β τ e n =
      (if n = 1 then 2 else 1) * caputoL2Weight β 0 / τ ^ β * uStep j := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [caputoL2Diff_one]; simp only [e, ↓reduceIte, zero_ne_one, sub_zero]; ring
    · have hn_ne : n ≠ 1 := by omega
      have hn0 : (0 : ℕ) ≠ n := by omega
      rw [caputoL2Diff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_ne]
      have hsum : ∑ k ∈ Finset.Icc 2 n,
            caputoL2Weight β (n - k) * (e k - 2 * e (k - 1) + e (k - 2)) =
            caputoL2Weight β 0 * uStep j := by
        rw [Finset.sum_eq_single n]
        · have h1 : n - 1 ≠ n := by omega
          have h2 : n - 2 ≠ n := by omega
          simp [e, h1, h2]
        · intro k hk hkn
          have hk_lt : k < n := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
          have h1 : k - 1 ≠ n := by omega
          have h2 : k - 2 ≠ n := by omega
          simp [e, hkn, h1, h2]
        · exact fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem
      simp only [e, hn_ne.symm, hn0, ↓reduceIte, hsum, sub_self, mul_zero, add_zero]; ring
  have he_add : caputoL2Diff β τ (fun k ↦ e k + p k) n =
      caputoL2Diff β τ e n + caputoL2Diff β τ p n := caputoL2Diff_add β τ e p n
  rw [caputoL2Diff_congr_le β τ hn hcongr, he_add, he]

private lemma twoTermCompactEq_step_iff {M n : ℕ} (hn : 1 ≤ n) (K₁ K₂ α β h τ : ℝ)
    (f : ℝ → ℝ → ℝ) (φ₁ : ℝ → ℝ) (uStep : ℕ → ℝ) (uHist : ℕ → ℕ → ℝ) (i : ℕ) :
    twoTermCompactEq M K₁ K₂ α β h τ f φ₁ (fun k ↦ if k = n then uStep else uHist k) n i ↔
      twoTermCompactLeadingCoeff K₁ K₂ α β τ n * numerovAvg M uStep i -
          spatialSecondDiff h uStep i =
        numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i +
          2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
            numerovAvg M (fun j ↦ φ₁ ((j : ℝ) * h)) i -
          (K₁ * numerovAvg M (fun j ↦
              caputoL1Diff α τ (fun k ↦ if k < n then uHist k j else 0) n) i +
            K₂ * numerovAvg M (fun j ↦
              caputoL2Diff β τ (fun k ↦ if k < n then uHist k j else 0) n) i) := by
  rw [twoTermCompactEq_iff]; simp only [↓reduceIte]
  have h1_ite : (fun j ↦ caputoL1Diff α τ (fun k ↦ (if k = n then uStep else uHist k) j) n) =
      fun j ↦ caputoL1Diff α τ (fun k ↦ if k = n then uStep j else uHist k j) n := by
    ext j; congr 1; ext k; split_ifs <;> rfl
  have h2_ite : (fun j ↦ caputoL2Diff β τ (fun k ↦ (if k = n then uStep else uHist k) j) n) =
      fun j ↦ caputoL2Diff β τ (fun k ↦ if k = n then uStep j else uHist k j) n := by
    ext j; congr 1; ext k; split_ifs <;> rfl
  have h1 :
      numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ if k = n then uStep j else uHist k j) n) i =
        caputoL1Weight α 0 / τ ^ α * numerovAvg M uStep i +
          numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ if k < n then uHist k j else 0) n) i := by
    rw [show (fun j ↦ caputoL1Diff α τ (fun k ↦ if k = n then uStep j else uHist k j) n) =
        fun j ↦ caputoL1Weight α 0 / τ ^ α * uStep j +
          caputoL1Diff α τ (fun k ↦ if k < n then uHist k j else 0) n from
        funext fun j ↦ caputoL1Diff_step_decomp α τ uStep uHist hn j,
      numerovAvg_add, numerovAvg_const_mul]
  have h2 :
      numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ if k = n then uStep j else uHist k j) n) i =
        (if n = 1 then 2 else 1) * caputoL2Weight β 0 / τ ^ β * numerovAvg M uStep i +
          numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ if k < n then uHist k j else 0) n) i := by
    rw [show (fun j ↦ caputoL2Diff β τ (fun k ↦ if k = n then uStep j else uHist k j) n) =
        fun j ↦ (if n = 1 then 2 else 1) * caputoL2Weight β 0 / τ ^ β * uStep j +
          caputoL2Diff β τ (fun k ↦ if k < n then uHist k j else 0) n from
        funext fun j ↦ caputoL2Diff_step_decomp β τ uStep uHist hn j,
      numerovAvg_add, numerovAvg_const_mul]
  rw [h1_ite, h2_ite, h1, h2, twoTermCompactLeadingCoeff_def]
  constructor <;> intro heq <;> linear_combination heq

/-- **Single-step unique solvability** of the compact finite-difference scheme at time level
$n \ge 1$ given the previous time levels `uHist`: for $M \ge 1$, $h, \tau > 0$, $K_1, K_2 > 0$,
$\alpha < 2$, and $\beta < 3$, there exists a unique grid profile `uStep : ℕ → ℝ` supported on
$\{0, \dots, M\}$ satisfying the Dirichlet boundary conditions and Section 2
Eq. (21) at level $n$. -/
theorem existsUnique_twoTermCompactStep {M n : ℕ} {K₁ K₂ α β h τ : ℝ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hh : 0 < h) (hτ : 0 < τ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hα : α < 2) (hβ : β < 3)
    (f : ℝ → ℝ → ℝ) (φ₁ varphi₀ varphi₁ : ℝ → ℝ) (uHist : ℕ → ℕ → ℝ) :
    ∃! uStep : ℕ → ℝ,
      uStep 0 = varphi₀ ((n : ℝ) * τ) ∧
      uStep M = varphi₁ ((n : ℝ) * τ) ∧
      (∀ i, M < i → uStep i = 0) ∧
      ∀ i, 1 ≤ i → i + 1 ≤ M →
        twoTermCompactEq M K₁ K₂ α β h τ f φ₁ (fun k ↦ if k = n then uStep else uHist k) n i := by
  let μ := twoTermCompactLeadingCoeff K₁ K₂ α β τ n
  have hμ : 0 < μ := twoTermCompactLeadingCoeff_pos hK₁ hK₂ hα hβ hτ n
  let r : ℕ → ℝ := fun i ↦
    numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i +
      2 * K₂ * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
        numerovAvg M (fun j ↦ φ₁ ((j : ℝ) * h)) i -
      (K₁ * numerovAvg M (fun j ↦ caputoL1Diff α τ (fun k ↦ if k < n then uHist k j else 0) n) i +
        K₂ * numerovAvg M (fun j ↦ caputoL2Diff β τ (fun k ↦ if k < n then uHist k j else 0) n) i)
  have huniq := existsUnique_numerovHelmholtz_dirichlet hM hh hμ
    (varphi₀ ((n : ℝ) * τ)) (varphi₁ ((n : ℝ) * τ)) r
  simpa only [twoTermCompactEq_step_iff hn K₁ K₂ α β h τ f φ₁ _ uHist] using huniq

private lemma twoTermCompactEq_congr_history {M : ℕ} {K₁ K₂ α β h τ : ℝ}
    {f : ℝ → ℝ → ℝ} {φ₁ : ℝ → ℝ} {u₁ u₂ : ℕ → ℕ → ℝ} {n i : ℕ}
    (hn : 1 ≤ n) (hcongr : ∀ k ≤ n, u₁ k = u₂ k) :
    twoTermCompactEq M K₁ K₂ α β h τ f φ₁ u₁ n i ↔
      twoTermCompactEq M K₁ K₂ α β h τ f φ₁ u₂ n i := by
  rw [twoTermCompactEq_iff, twoTermCompactEq_iff, hcongr n le_rfl]
  have h1 :
      (fun j ↦ caputoL1Diff α τ (fun k ↦ u₁ k j) n) =
        fun j ↦ caputoL1Diff α τ (fun k ↦ u₂ k j) n := by
    ext j
    exact caputoL1Diff_congr_le α τ fun k hk ↦ congrFun (hcongr k hk) j
  have h2 :
      (fun j ↦ caputoL2Diff β τ (fun k ↦ u₁ k j) n) =
        fun j ↦ caputoL2Diff β τ (fun k ↦ u₂ k j) n := by
    ext j
    exact caputoL2Diff_congr_le β τ hn fun k hk ↦ congrFun (hcongr k hk) j
  rw [h1, h2]

/-- **Global unique solvability** of the two-term compact finite-difference scheme
Section 2 Eqs. (21)–(23) across all time levels $0 \le n \le N$: for $M \ge 1$, $h, \tau > 0$,
$K_1, K_2 > 0$, $\alpha < 2$, and $\beta < 3$ (covering both the mixed regime
$0 < \alpha < 1 < \beta < 2$ and the integer limit $(\alpha, \beta) = (1, 2)$), there exists a
unique grid solution `uGrid : ℕ → ℕ → ℝ` supported on $\{0, \dots, N\} \times \{0, \dots, M\}$. -/
theorem existsUnique_twoTermCompactSolution {M : ℕ} (N : ℕ) {K₁ K₂ α β h τ : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hτ : 0 < τ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hα : α < 2) (hβ : β < 3)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) :
    ∃! uGrid : ℕ → ℕ → ℝ,
      IsTwoTermCompactSolution M N K₁ K₂ α β h τ f φ₀ φ₁ varphi₀ varphi₁ uGrid := by
  induction N with
  | zero =>
    refine ⟨fun n i ↦ if n = 0 ∧ i ≤ M then φ₀ ((i : ℝ) * h) else 0, ?_, ?_⟩
    · dsimp only; rw [isTwoTermCompactSolution_iff]
      refine ⟨fun n hn1 hn0 ↦ by omega, fun i hi ↦ by simp [hi], fun n hn1 hn0 ↦ by omega,
        fun n i hni ↦ ite_eq_right (fun h ↦ absurd h (by omega))⟩
    · intro u' hu'; rw [isTwoTermCompactSolution_iff] at hu'
      ext n i; split_ifs with hcond
      · rcases hcond with ⟨rfl, hi⟩; exact hu'.2.1 i hi
      · exact hu'.2.2.2 n i (by omega)
  | succ K ih =>
    obtain ⟨uPrev, huPrev, huPrev_uniq⟩ := ih
    have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
    obtain ⟨uStep, huStep, huStep_uniq⟩ := existsUnique_twoTermCompactStep
      hM hK1 hh hτ hK₁ hK₂ hα hβ f φ₁ varphi₀ varphi₁ uPrev
    let uNext : ℕ → ℕ → ℝ := fun n ↦ if n = K + 1 then uStep else uPrev n
    refine ⟨uNext, ?_, ?_⟩
    · dsimp only at huPrev ⊢; rw [isTwoTermCompactSolution_iff] at huPrev ⊢
      rcases huPrev with ⟨hp_eq, hp_0, hp_bdy, hp_ext⟩
      rcases huStep with ⟨hs_0, hs_M, hs_ext, hs_eq⟩
      refine ⟨fun n hn1 hnK i hi1 hiM ↦ ?_, fun i hi ↦ by simp [uNext, hp_0 i hi],
        fun n hn1 hnK ↦ ?_, fun n i hni ↦ ?_⟩
      · rcases eq_or_lt_of_le hnK with rfl | hn_lt
        · rw [twoTermCompactEq_congr_history hK1 (fun k _ ↦ rfl)]; exact hs_eq i hi1 hiM
        · have hcongr : ∀ k ≤ n, uNext k = uPrev k := fun k hk ↦ by
            dsimp only [uNext]; exact ite_eq_right (by omega)
          rw [twoTermCompactEq_congr_history hn1 hcongr]
          exact hp_eq n hn1 (by omega) i hi1 hiM
      · rcases eq_or_lt_of_le hnK with rfl | hn_lt
        · simp [uNext, hs_0, hs_M]
        · dsimp only [uNext]; rw [ite_eq_right (by omega)]; exact hp_bdy n hn1 (by omega)
      · rcases hni with hn | hi
        · dsimp only [uNext]; rw [ite_eq_right (by omega)]; exact hp_ext n i (Or.inl (by omega))
        · dsimp only [uNext]; split_ifs
          · exact hs_ext i hi
          · exact hp_ext n i (Or.inr hi)
    · intro u' hu'; rw [isTwoTermCompactSolution_iff] at hu'
      rcases hu' with ⟨hu'_eq, hu'_0, hu'_bdy, hu'_ext⟩
      let u'Trunc : ℕ → ℕ → ℝ := fun n i ↦ if n ≤ K then u' n i else 0
      have hu'Trunc_sol :
          IsTwoTermCompactSolution M K K₁ K₂ α β h τ f φ₀ φ₁ varphi₀ varphi₁ u'Trunc := by
        rw [isTwoTermCompactSolution_iff]
        refine ⟨fun n hn1 hnK i hi1 hiM ↦ ?_, fun i hi ↦ by simp [u'Trunc, hu'_0 i hi],
          fun n hn1 hnK ↦ by simpa [u'Trunc, hnK] using hu'_bdy n hn1 (by omega),
          fun n i hni ↦ ?_⟩
        · have hcongr : ∀ k ≤ n, u'Trunc k = u' k := fun k hk ↦ by
            ext j; simp [u'Trunc, (by omega : k ≤ K)]
          rw [twoTermCompactEq_congr_history hn1 hcongr]; exact hu'_eq n hn1 (by omega) i hi1 hiM
        · rcases hni with hn | hi
          · simp [u'Trunc, hn]
          · dsimp only [u'Trunc]; split_ifs; exacts [hu'_ext n i (Or.inr hi), rfl]
      have hu'_lt : ∀ k ≤ K, u' k = uPrev k := fun k hk ↦ by
        simpa [u'Trunc, hk] using congrFun (huPrev_uniq u'Trunc hu'Trunc_sol) k
      have hu'_step : u' (K + 1) = uStep := by
        refine huStep_uniq (u' (K + 1)) ⟨(hu'_bdy (K + 1) hK1 le_rfl).1,
          (hu'_bdy (K + 1) hK1 le_rfl).2, fun i hi ↦ hu'_ext (K + 1) i (Or.inr hi),
          fun i hi1 hiM ↦ ?_⟩
        have hcongr : ∀ k ≤ K + 1,
            (if k = K + 1 then u' (K + 1) else uPrev k) = u' k := fun k hk ↦ by
          by_cases hk_top : k = K + 1
          · subst hk_top; simp
          · simp [hk_top, hu'_lt k (by omega)]
        rw [twoTermCompactEq_congr_history hK1 hcongr]
        exact hu'_eq (K + 1) hK1 le_rfl i hi1 hiM
      ext n i; dsimp only [uNext]
      rcases lt_trichotomy n (K + 1) with hn_lt | rfl | hn_gt
      · rw [ite_eq_right hn_lt.ne, hu'_lt n (by omega)]
      · simp [hu'_step]
      · rw [ite_eq_right hn_gt.ne', hu'_ext n i (Or.inl hn_gt)]
        rw [isTwoTermCompactSolution_iff] at huPrev
        exact (huPrev.2.2.2 n i (Or.inl (by omega))).symm

end CompactSchemeSolvability

/-! ### Remark 2.3: Integer-Order Limit $(\alpha, \beta) = (1, 2)$ -/

section IntegerLimit

/-- At the integer-order limit $(\alpha, \beta) = (1, 2)$ and time levels $n \ge 2$, the compact
finite-difference equation `twoTermCompactEq` reduces identically to the classical three-level
backward difference scheme (Section 2 Eq. (24)):
$$K_1 \mathcal{A}_x \left(\frac{u_i^n - u_i^{n - 1}}{\tau}\right) +
K_2 \mathcal{A}_x \left(\frac{u_i^n - 2 u_i^{n - 1} + u_i^{n - 2}}{\tau^2}\right) =
\delta_x^2 u_i^n + \mathcal{A}_x F_i^n.$$ -/
theorem twoTermCompactEq_integerLimit_ge_two {M n : ℕ} (hn : 2 ≤ n)
    (K₁ K₂ h τ : ℝ) (f : ℝ → ℝ → ℝ) (φ₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) (i : ℕ) :
    twoTermCompactEq M K₁ K₂ 1 2 h τ f φ₁ uGrid n i ↔
      K₁ * numerovAvg M (fun j ↦ (uGrid n j - uGrid (n - 1) j) / τ) i +
        K₂ * numerovAvg M (fun j ↦ (uGrid n j - 2 * uGrid (n - 1) j + uGrid (n - 2) j) / τ ^ 2) i =
        spatialSecondDiff h (uGrid n) i +
          numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i := by
  rw [twoTermCompactEq_iff]
  have h1 :
      (fun j ↦ caputoL1Diff 1 τ (fun k ↦ uGrid k j) n) =
        fun j ↦ (uGrid n j - uGrid (n - 1) j) / τ := by
    ext j
    exact caputoL1Diff_one τ (fun k ↦ uGrid k j) (by omega)
  have h2 :
      (fun j ↦ caputoL2Diff 2 τ (fun k ↦ uGrid k j) n) =
        fun j ↦ (uGrid n j - 2 * uGrid (n - 1) j + uGrid (n - 2) j) / τ ^ 2 := by
    ext j
    exact caputoL2Diff_two_of_two_le hn (fun k ↦ uGrid k j)
  have hb : caputoL2Weight 2 (n - 1) = 0 := by
    rw [show n - 1 = (n - 2) + 1 by omega, caputoL2Weight_two_succ]
  rw [h1, h2, hb]
  simp only [mul_zero, zero_div, zero_mul, add_zero]

/-- At the integer-order limit $(\alpha, \beta) = (1, 2)$ and the first time level $n = 1$ with
$\tau > 0$, the compact finite-difference equation `twoTermCompactEq` reduces identically to the
initial-velocity scheme (Section 2 Eq. (25)):
$$K_1 \mathcal{A}_x \left(\frac{u_i^1 - u_i^0}{\tau}\right) +
2 K_2 \mathcal{A}_x \left(\frac{u_i^1 - u_i^0 - \tau \phi_1(x_i)}{\tau^2}\right) =
\delta_x^2 u_i^1 + \mathcal{A}_x F_i^1.$$ -/
theorem twoTermCompactEq_integerLimit_one {M : ℕ}
    (K₁ K₂ h τ : ℝ) (hτ : 0 < τ) (f : ℝ → ℝ → ℝ) (φ₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) (i : ℕ) :
    twoTermCompactEq M K₁ K₂ 1 2 h τ f φ₁ uGrid 1 i ↔
      K₁ * numerovAvg M (fun j ↦ (uGrid 1 j - uGrid 0 j) / τ) i +
        2 * K₂ * numerovAvg M (fun j ↦ (uGrid 1 j - uGrid 0 j - τ * φ₁ ((j : ℝ) * h)) / τ ^ 2) i =
        spatialSecondDiff h (uGrid 1) i +
          numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((1 : ℕ) * τ)) i := by
  rw [twoTermCompactEq_iff]
  have h1 :
      (fun j ↦ caputoL1Diff 1 τ (fun k ↦ uGrid k j) 1) =
        fun j ↦ (uGrid 1 j - uGrid 0 j) / τ := by
    ext j
    exact caputoL1Diff_one τ (fun k ↦ uGrid k j) le_rfl
  have h2 :
      (fun j ↦ caputoL2Diff 2 τ (fun k ↦ uGrid k j) 1) =
        fun j ↦ 2 * (uGrid 1 j - uGrid 0 j) / τ ^ 2 := by
    ext j
    rw [caputoL2Diff_one, caputoL2Weight_two_zero, Real.rpow_two]
    ring
  have hdiff :
      K₂ * numerovAvg M (fun j ↦ 2 * (uGrid 1 j - uGrid 0 j) / τ ^ 2) i -
          2 * K₂ * caputoL2Weight 2 (1 - 1) / τ ^ ((2 : ℝ) - 1) *
            numerovAvg M (fun j ↦ φ₁ ((j : ℝ) * h)) i =
        2 * K₂ * numerovAvg M
          (fun j ↦ (uGrid 1 j - uGrid 0 j - τ * φ₁ ((j : ℝ) * h)) / τ ^ 2) i := by
    rw [Nat.sub_self, caputoL2Weight_two_zero, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    have hsplit :
        (fun j ↦ (uGrid 1 j - uGrid 0 j - τ * φ₁ ((j : ℝ) * h)) / τ ^ 2) =
          fun j ↦ (uGrid 1 j - uGrid 0 j) / τ ^ 2 - (1 / τ) * φ₁ ((j : ℝ) * h) := by
      ext j
      field_simp [hτ.ne']
    rw [hsplit, numerovAvg_sub, numerovAvg_const_mul]
    have hlin :
        (fun j ↦ 2 * (uGrid 1 j - uGrid 0 j) / τ ^ 2) =
          fun j ↦ 2 * ((uGrid 1 j - uGrid 0 j) / τ ^ 2) := by
      ext j; ring
    rw [hlin, numerovAvg_const_mul]
    ring
  rw [h1, h2]
  constructor <;> intro heq <;> linarith

/-- Full-scheme characterization of `IsTwoTermCompactSolution` at the integer-order limit
$(\alpha, \beta) = (1, 2)$ for $\tau > 0$ (Section 2 Eqs. (24)–(27)). -/
theorem isTwoTermCompactSolution_integerLimit_iff {M N : ℕ} (K₁ K₂ h τ : ℝ) (hτ : 0 < τ)
    (f : ℝ → ℝ → ℝ) (φ₀ φ₁ varphi₀ varphi₁ : ℝ → ℝ) (uGrid : ℕ → ℕ → ℝ) :
    IsTwoTermCompactSolution M N K₁ K₂ 1 2 h τ f φ₀ φ₁ varphi₀ varphi₁ uGrid ↔
      (1 ≤ N → ∀ i, 1 ≤ i → i + 1 ≤ M →
        K₁ * numerovAvg M (fun j ↦ (uGrid 1 j - uGrid 0 j) / τ) i +
          2 * K₂ * numerovAvg M
            (fun j ↦ (uGrid 1 j - uGrid 0 j - τ * φ₁ ((j : ℝ) * h)) / τ ^ 2) i =
          spatialSecondDiff h (uGrid 1) i +
            numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((1 : ℕ) * τ)) i) ∧
      (∀ n, 2 ≤ n → n ≤ N → ∀ i, 1 ≤ i → i + 1 ≤ M →
        K₁ * numerovAvg M (fun j ↦ (uGrid n j - uGrid (n - 1) j) / τ) i +
          K₂ * numerovAvg M
            (fun j ↦ (uGrid n j - 2 * uGrid (n - 1) j + uGrid (n - 2) j) / τ ^ 2) i =
          spatialSecondDiff h (uGrid n) i +
            numerovAvg M (fun j ↦ f ((j : ℝ) * h) ((n : ℝ) * τ)) i) ∧
      (∀ i, i ≤ M → uGrid 0 i = φ₀ ((i : ℝ) * h)) ∧
      (∀ n, 1 ≤ n → n ≤ N →
        uGrid n 0 = varphi₀ ((n : ℝ) * τ) ∧ uGrid n M = varphi₁ ((n : ℝ) * τ)) ∧
      (∀ n i, N < n ∨ M < i → uGrid n i = 0) := by
  rw [isTwoTermCompactSolution_iff]
  refine ⟨fun ⟨heq, h0, hbdy, hext⟩ ↦ ⟨fun hN i hi1 hiM ↦ ?_, fun n hn2 hnN i hi1 hiM ↦ ?_,
      h0, hbdy, hext⟩,
    fun ⟨heq1, heq2, h0, hbdy, hext⟩ ↦ ⟨fun n hn1 hnN i hi1 hiM ↦ ?_, h0, hbdy, hext⟩⟩
  · exact (twoTermCompactEq_integerLimit_one K₁ K₂ h τ hτ f φ₁ uGrid i).mp
      (heq 1 le_rfl hN i hi1 hiM)
  · exact (twoTermCompactEq_integerLimit_ge_two hn2 K₁ K₂ h τ f φ₁ uGrid i).mp
      (heq n (by omega) hnN i hi1 hiM)
  · rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact (twoTermCompactEq_integerLimit_one K₁ K₂ h τ hτ f φ₁ uGrid i).mpr
        (heq1 hnN i hi1 hiM)
    · exact (twoTermCompactEq_integerLimit_ge_two hn2 K₁ K₂ h τ f φ₁ uGrid i).mpr
        (heq2 n hn2 hnN i hi1 hiM)

end IntegerLimit

attribute [nolint defsWithUnderscore]
  mixedCaputoTimeDeriv euclideanLaplacian multiTermTFMDWEResidual IsMultiTermTFMDWESolution
  twoTermTFMDWE1DResidual IsTwoTermTFMDWE1DSolution twoTermSemiDiscreteResidual
  twoTermCompactResidual twoTermCompactErrorConst twoTermCompactEq IsTwoTermCompactSolution
  twoTermCompactLeadingCoeff

end Papers.arxiv_2605_16594
