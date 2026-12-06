module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Xu, Jie Ren, Xingye Yue, "A
   Non-compact Positivity-Preserving Scheme for Parabolic PDE via Conditional Expectation",
   arXiv:2601.10977 (v1), https://arxiv.org/abs/2601.10977. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2601_10977.SpaceTimeCalculus

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Boundary Scheme and First-Order Global Convergence

This module formalizes the modular-wrapping periodic expectation scheme for two-dimensional
backward parabolic PDEs with spatially doubly periodic data (`arXiv:2601.10977v1`, Section 2.3):

1. **Periodic wrapping and spatial periodicity**: `wrapCoord`, `wrapPoint`, `IsPeriodicXY`,
   closed-domain wrapping containment `wrapPoint_mem_closedOmega`, and periodic translation
   regularity and derivative bounds (`isPeriodicXY_contDiffAt`,
   `isPeriodicXY_iteratedFDeriv_eq_wrapCoord`, `isPeriodicXY_norm_iteratedFDeriv_le`).
2. **Algorithm 4 (`periodicStep`, `periodicScheme`)**: proposed branch coordinates
   `periodicProposedX`/`periodicProposedY`, wrapped endpoints `periodicBranchX`/`periodicBranchY`,
   full-grid update `periodicStep`, multi-step backward recursion `periodicScheme`, positivity
   preservation (`periodicScheme_nonneg`), and unconditional `L^∞` stability
   (`periodicScheme_sup_le`).
3. **First-order `O(Δt)` global convergence**: `periodicPointwiseQuadrature`, `O(Δt^2)` local
   quadrature consistency `periodicPointwiseQuadrature_sub_le` via periodic evaluation and
   antipodal third-order cancellation, one-step error recurrence `periodicStep_error_le`, and the
   mesh-independent `O(Δt)` convergence theorem `theorem4_periodic_convergence`.

## Main declarations

- `Papers.arxiv_2601_10977.wrapCoord`, `Papers.arxiv_2601_10977.wrapPoint`,
  `Papers.arxiv_2601_10977.IsPeriodicXY`,
  `Papers.arxiv_2601_10977.eq_of_isPeriodicXY_wrapPoint`.
- `Papers.arxiv_2601_10977.periodicProposedX`, `Papers.arxiv_2601_10977.periodicProposedY`,
  `Papers.arxiv_2601_10977.periodicBranchX`, `Papers.arxiv_2601_10977.periodicBranchY`,
  `Papers.arxiv_2601_10977.periodicStep`, `Papers.arxiv_2601_10977.periodicScheme`,
  `Papers.arxiv_2601_10977.periodicScheme_nonneg`,
  `Papers.arxiv_2601_10977.periodicScheme_sup_le`.
- `Papers.arxiv_2601_10977.periodicPointwiseQuadrature`,
  `Papers.arxiv_2601_10977.periodicPointwiseQuadrature_sub_le`,
  `Papers.arxiv_2601_10977.periodicStep_error_le`,
  `Papers.arxiv_2601_10977.periodicScheme_error_le`,
  `Papers.arxiv_2601_10977.theorem4_periodic_convergence`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.3, lines
  1067–1170): periodic wrapping `\eqref{wrap}`, periodic update `\eqref{eq:periodic-update}`,
  Algorithm 4, and Theorem `\ref{thm:periodic-convergence}` (note line 1158 prints "Algorithm 3"
  as an editorial typo for Algorithm 4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

/-! ### 1. Periodic Wrapping and Spatial Periodicity API -/

/-- One-dimensional modular coordinate wrapping onto `[a, b)`:
`a + Int.fract ((x - a) / (b - a)) * (b - a)`. -/
noncomputable def wrapCoord (a b x : ℝ) : ℝ :=
  a + Int.fract ((x - a) / (b - a)) * (b - a)

/-- Definitional expansion of `wrapCoord`. -/
theorem wrapCoord_def (a b x : ℝ) :
    wrapCoord a b x = a + Int.fract ((x - a) / (b - a)) * (b - a) := rfl

/-- When `a < b`, `wrapCoord a b x` lies in the half-open period interval `[a, b)`. -/
theorem wrapCoord_mem_Ico {a b : ℝ} (hab : a < b) (x : ℝ) : wrapCoord a b x ∈ Ico a b := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hmem := Int.fract_div_mul_self_mem_Ico (b - a) (x - a) hL
  rw [wrapCoord_def]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- When `a < b`, `wrapCoord a b x` lies in the closed period interval `[a, b]`. -/
theorem wrapCoord_mem_Icc {a b : ℝ} (hab : a < b) (x : ℝ) : wrapCoord a b x ∈ Icc a b :=
  Ico_subset_Icc_self (wrapCoord_mem_Ico hab x)

/-- Every real coordinate differs from its wrapped image in `[a, b)` by an integer multiple of
the period `b - a` when `a < b`. -/
theorem exists_int_sub_wrapCoord {a b : ℝ} (hab : a < b) (x : ℝ) :
    ∃ m : ℤ, x = wrapCoord a b x + (m : ℝ) * (b - a) := by
  have hL : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hid := Int.fract_div_mul_self_add_zsmul_eq (b - a) (x - a) hL
  refine ⟨⌊(x - a) / (b - a)⌋, ?_⟩
  rw [zsmul_eq_mul] at hid
  rw [wrapCoord_def]
  linarith

/-- Two-dimensional modular wrapping operator mapping `ℝ × ℝ` into `g.closedOmega`. -/
noncomputable def wrapPoint (g : SpaceTimeGrid) (x y : ℝ) : ℝ × ℝ :=
  (wrapCoord g.x₀ g.xₘ₁ x, wrapCoord g.y₀ g.yₘ₂ y)

/-- Definitional expansion of `wrapPoint`. -/
theorem wrapPoint_def (g : SpaceTimeGrid) (x y : ℝ) :
    wrapPoint g x y = (wrapCoord g.x₀ g.xₘ₁ x, wrapCoord g.y₀ g.yₘ₂ y) := rfl

/-- For every `(x, y) : ℝ × ℝ`, `wrapPoint g x y` lies in `g.closedOmega`. -/
theorem wrapPoint_mem_closedOmega (g : SpaceTimeGrid) (x y : ℝ) :
    wrapPoint g x y ∈ g.closedOmega :=
  ⟨wrapCoord_mem_Icc g.hx x, wrapCoord_mem_Icc g.hy y⟩

/-- Double spatial periodicity of a space-time function `f` with periods `Lx` and `Ly`. -/
def IsPeriodicXY (Lx Ly : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t (m n : ℤ), f (x + m * Lx) (y + n * Ly) t = f x y t

/-- Definitional expansion of `IsPeriodicXY`. -/
theorem isPeriodicXY_def (Lx Ly : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsPeriodicXY Lx Ly f ↔ ∀ x y t (m n : ℤ), f (x + m * Lx) (y + n * Ly) t = f x y t :=
  Iff.rfl

/-- Evaluating a doubly periodic function at `wrapPoint g x y` agrees with evaluating at
`(x, y)`. -/
theorem eq_of_isPeriodicXY_wrapPoint {g : SpaceTimeGrid} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsPeriodicXY g.Lx g.Ly f) (x y t : ℝ) :
    f (wrapPoint g x y).1 (wrapPoint g x y).2 t = f x y t := by
  obtain ⟨m, hm⟩ := exists_int_sub_wrapCoord g.hx x
  obtain ⟨n, hn⟩ := exists_int_sub_wrapCoord g.hy y
  have hx_eq : x = (wrapPoint g x y).1 + (m : ℝ) * g.Lx := by
    rw [wrapPoint_def, SpaceTimeGrid.Lx_def]; exact hm
  have hy_eq : y = (wrapPoint g x y).2 + (n : ℝ) * g.Ly := by
    rw [wrapPoint_def, SpaceTimeGrid.Ly_def]; exact hn
  conv_rhs => rw [hx_eq, hy_eq]
  exact (hf (wrapPoint g x y).1 (wrapPoint g x y).2 t m n).symm

private lemma periodic_shift_eq {x₀ xₘ₁ y₀ yₘ₂ : ℝ} (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂)
    {f : ℝ → ℝ → ℝ → ℝ} (hper : IsPeriodicXY (xₘ₁ - x₀) (yₘ₂ - y₀) f) (x y : ℝ) :
    ∃ a : ℝ × ℝ × ℝ,
      (fun q : ℝ × ℝ × ℝ ↦ f (q + a).1 (q + a).2.1 (q + a).2.2) =
        (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) ∧
      ∀ t : ℝ, (x, y, t) + a = (wrapCoord x₀ xₘ₁ x, wrapCoord y₀ yₘ₂ y, t) := by
  obtain ⟨m, hm⟩ := exists_int_sub_wrapCoord hx x
  obtain ⟨n, hn⟩ := exists_int_sub_wrapCoord hy y
  refine ⟨(-((m : ℝ) * (xₘ₁ - x₀)), -((n : ℝ) * (yₘ₂ - y₀)), 0), ?_, ?_⟩
  · ext q
    simp only [Prod.fst_add, Prod.snd_add]
    have hq := hper q.1 q.2.1 q.2.2 (-m) (-n)
    push_cast at hq
    simpa [sub_eq_add_neg] using hq
  · intro t; ext <;> simp <;> linarith

/-- Translates `C⁴` regularity on the closed period cell `[x₀, xₘ₁] × [y₀, yₘ₂] × [0, T]` to
every point of `ℝ × ℝ × [0, T]` for a doubly periodic function `f`. -/
theorem isPeriodicXY_contDiffAt {x₀ xₘ₁ y₀ yₘ₂ T : ℝ} (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂)
    {f : ℝ → ℝ → ℝ → ℝ} (hper : IsPeriodicXY (xₘ₁ - x₀) (yₘ₂ - y₀) f)
    (hf_smooth : ∀ p ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T),
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    {x y t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) := by
  obtain ⟨a, ha_eq, ha_pt⟩ := periodic_shift_eq hx hy hper x y
  have hw_mem : (wrapCoord x₀ xₘ₁ x, wrapCoord y₀ yₘ₂ y, t) ∈
      Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T :=
    ⟨wrapCoord_mem_Icc hx x, wrapCoord_mem_Icc hy y, ht⟩
  have hsm : ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) ((x, y, t) + a) := by
    rw [ha_pt t]; exact hf_smooth _ hw_mem
  have hcomp : ContDiffAt ℝ 4
      ((fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) ∘ fun q : ℝ × ℝ × ℝ ↦ q + a) (x, y, t) :=
    hsm.comp (x, y, t) (contDiffAt_id.add contDiffAt_const)
  change ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f (q + a).1 (q + a).2.1 (q + a).2.2) (x, y, t)
    at hcomp
  rwa [ha_eq] at hcomp

/-- Periodicity preserves all iterated Fréchet derivatives under wrapping to the fundamental cell
`[x₀, xₘ₁] × [y₀, yₘ₂]`. -/
theorem isPeriodicXY_iteratedFDeriv_eq_wrapCoord {x₀ xₘ₁ y₀ yₘ₂ : ℝ} (hx : x₀ < xₘ₁)
    (hy : y₀ < yₘ₂) {f : ℝ → ℝ → ℝ → ℝ} (hper : IsPeriodicXY (xₘ₁ - x₀) (yₘ₂ - y₀) f)
    (k : ℕ) (x y t : ℝ) :
    iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) =
      iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
        (wrapCoord x₀ xₘ₁ x, wrapCoord y₀ yₘ₂ y, t) := by
  obtain ⟨a, ha_eq, ha_pt⟩ := periodic_shift_eq hx hy hper x y
  have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) k a (x, y, t)
  change iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ ↦ f (q + a).1 (q + a).2.1 (q + a).2.2)
      (x, y, t) = _ at htr
  rw [ha_eq, ha_pt t] at htr
  exact htr

/-- Translates derivative norm bounds `‖D^k f‖ ≤ M` from `[x₀, xₘ₁] × [y₀, yₘ₂] × [0, T]` to all
of `ℝ × ℝ × [0, T]` for a doubly periodic function `f`. -/
theorem isPeriodicXY_norm_iteratedFDeriv_le {x₀ xₘ₁ y₀ yₘ₂ T : ℝ} (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂)
    {f : ℝ → ℝ → ℝ → ℝ} (hper : IsPeriodicXY (xₘ₁ - x₀) (yₘ₂ - y₀) f) {k : ℕ} {M : ℝ}
    (hb : ∀ p ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M)
    {x y t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t)‖ ≤ M := by
  rw [isPeriodicXY_iteratedFDeriv_eq_wrapCoord hx hy hper k x y t]
  exact hb _ ⟨wrapCoord_mem_Icc hx x, wrapCoord_mem_Icc hy y, ht⟩

/-! ### 2. Periodic Scheme, Positivity, and Unconditional `L^∞` Stability -/

/-- Proposed branch `x`-coordinate `(x_k^*)` over time step `g.dt` from `(x, y, t)`. -/
noncomputable def periodicProposedX (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) g.dt x k

/-- Definitional expansion of `periodicProposedX`. -/
theorem periodicProposedX_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ)
    (k : Fin 4) :
    periodicProposedX g L x y t k =
      branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) g.dt x k := rfl

/-- Proposed branch `y`-coordinate `(y_k^*)` over time step `g.dt` from `(x, y, t)`. -/
noncomputable def periodicProposedY (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) g.dt y k

/-- Definitional expansion of `periodicProposedY`. -/
theorem periodicProposedY_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ)
    (k : Fin 4) :
    periodicProposedY g L x y t k =
      branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) g.dt y k := rfl

/-- Periodically wrapped branch `x`-coordinate `X_k^h`. -/
noncomputable def periodicBranchX (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  wrapCoord g.x₀ g.xₘ₁ (periodicProposedX g L x y t k)

/-- Definitional expansion of `periodicBranchX`. -/
theorem periodicBranchX_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ)
    (k : Fin 4) :
    periodicBranchX g L x y t k = wrapCoord g.x₀ g.xₘ₁ (periodicProposedX g L x y t k) := rfl

/-- Periodically wrapped branch `y`-coordinate `Y_k^h`. -/
noncomputable def periodicBranchY (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  wrapCoord g.y₀ g.yₘ₂ (periodicProposedY g L x y t k)

/-- Definitional expansion of `periodicBranchY`. -/
theorem periodicBranchY_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ)
    (k : Fin 4) :
    periodicBranchY g L x y t k = wrapCoord g.y₀ g.yₘ₂ (periodicProposedY g L x y t k) := rfl

/-- Periodically wrapped branch endpoints unconditionally belong to `g.closedOmega`. -/
theorem periodicBranch_mem_closedOmega (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) :
    (periodicBranchX g L x y t k, periodicBranchY g L x y t k) ∈ g.closedOmega :=
  wrapPoint_mem_closedOmega g (periodicProposedX g L x y t k) (periodicProposedY g L x y t k)

/-- One backward step of the periodic scheme, updating every grid node `(i, j)` via bilinear
interpolation at the wrapped branch positions at time `t_{n+1}`. -/
noncomputable def periodicStep (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  let x := g.xNode i
  let y := g.yNode j
  let t := g.tNode n
  (4 * (1 + L.r x y t * g.dt))⁻¹ *
    ∑ k : Fin 4, bilinearInterp g uNext (periodicBranchX g L x y t k) (periodicBranchY g L x y t k)

/-- Definitional expansion of `periodicStep`. -/
theorem periodicStep_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    periodicStep g L uNext n i j =
      (4 * (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * g.dt))⁻¹ *
        ∑ k : Fin 4, bilinearInterp g uNext
          (periodicBranchX g L (g.xNode i) (g.yNode j) (g.tNode n) k)
          (periodicBranchY g L (g.xNode i) (g.yNode j) (g.tNode n) k) := rfl

/-- Backward recursion auxiliary for the periodic scheme, indexed by `k = g.N - n` steps from
terminal time `T`. -/
noncomputable def periodicSchemeRev (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) : ℕ → Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ
  | 0, i, j => phiInit (g.xNode i) (g.yNode j)
  | k + 1, i, j =>
      periodicStep g L (periodicSchemeRev g L phiInit k) (g.N - (k + 1)) i j

/-- Full multi-step explicit periodic scheme `f_h^n` (`n = N, ..., 0`). -/
noncomputable def periodicScheme (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  periodicSchemeRev g L phiInit (g.N - n) i j

/-- Definitional expansion of `periodicScheme`. -/
theorem periodicScheme_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    periodicScheme g L phiInit n i j = periodicSchemeRev g L phiInit (g.N - n) i j := rfl

/-- Terminal-time initialization `f_{h,i,j}^N = φ(x_i, y_j)`. -/
@[simp]
theorem periodicScheme_terminal (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    periodicScheme g L phiInit g.N i j = phiInit (g.xNode i) (g.yNode j) := by
  simp [periodicScheme, periodicSchemeRev]

/-- Single backward step relation for `periodicScheme` at `n < g.N`. -/
theorem periodicScheme_step (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) {n : ℕ} (hn : n < g.N) :
    periodicScheme g L phiInit n =
      periodicStep g L (periodicScheme g L phiInit (n + 1)) n := by
  ext i j
  have hsub : g.N - n = (g.N - (n + 1)) + 1 := by omega
  have hback : g.N - ((g.N - (n + 1)) + 1) = n := by omega
  simp only [periodicScheme, hsub, periodicSchemeRev, hback]; rfl

private lemma inv_four_one_add_r_dt_bounds_per {r dt : ℝ} (hr : 0 ≤ r) (hdt : 0 ≤ dt) :
    0 ≤ (4 * (1 + r * dt))⁻¹ ∧ (4 * (1 + r * dt))⁻¹ ≤ (1 / 4 : ℝ) := by
  have h1 : 1 ≤ 1 + r * dt := by nlinarith
  have h4 : (4 : ℝ) ≤ 4 * (1 + r * dt) := by linarith
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h4

/-- One-step positivity preservation for `periodicStep`. -/
theorem periodicStep_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox)
    {uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ} (hu : ∀ i j, 0 ≤ uNext i j)
    {n : ℕ} (hn : n ≤ g.N) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    0 ≤ periodicStep g L uNext n i j := by
  have hbox : (g.xNode i, g.yNode j, g.tNode n) ∈ g.spaceTimeBox :=
    ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
      g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt), g.tNode_mem_Icc hn⟩
  have hr : 0 ≤ L.r (g.xNode i) (g.yNode j) (g.tNode n) := (hL _ hbox).2.2.2
  have hc := (inv_four_one_add_r_dt_bounds_per hr g.dt_pos.le).1
  rw [periodicStep_def]
  exact mul_nonneg hc (Finset.sum_nonneg fun k _ ↦ bilinearInterp_nonneg g hu _ _)

/-- Global positivity preservation for `periodicScheme`. -/
theorem periodicScheme_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiInit : ℝ → ℝ → ℝ)
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → 0 ≤ phiInit x y) :
    ∀ n ≤ g.N, ∀ i j, 0 ≤ periodicScheme g L phiInit n i j := by
  have hrev : ∀ k ≤ g.N, ∀ i j, 0 ≤ periodicSchemeRev g L phiInit k i j := by
    intro k; induction k with
    | zero => exact fun _ i j ↦ hinit _ _ ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
        g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩
    | succ k ih => exact fun hk i j ↦
        periodicStep_nonneg g L hL (ih (by omega)) (by omega : g.N - (k + 1) ≤ g.N) i j
  exact fun n _ i j ↦ hrev (g.N - n) (Nat.sub_le _ _) i j

/-- One-step `L^∞` nonexpansivity for `periodicStep`: `‖u^n‖_∞ ≤ ‖u^{n+1}‖_∞`. -/
theorem periodicStep_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n ≤ g.N) :
    gridSupNorm g (periodicStep g L uNext n) ≤ gridSupNorm g uNext := by
  refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
  have hbox : (g.xNode i, g.yNode j, g.tNode n) ∈ g.spaceTimeBox :=
    ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
      g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt), g.tNode_mem_Icc hn⟩
  have hc := inv_four_one_add_r_dt_bounds_per (hL _ hbox).2.2.2 g.dt_pos.le
  rw [periodicStep_def, abs_mul, abs_of_nonneg hc.1]
  have hsum : |∑ k : Fin 4, bilinearInterp g uNext
      (periodicBranchX g L (g.xNode i) (g.yNode j) (g.tNode n) k)
      (periodicBranchY g L (g.xNode i) (g.yNode j) (g.tNode n) k)| ≤
      4 * gridSupNorm g uNext :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
      abs_bilinearInterp_le g uNext _ _).trans_eq (by simp))
  exact (mul_le_mul hc.2 hsum (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Unconditional global `L^∞` stability for `periodicScheme`:
`gridSupNorm g (periodicScheme g L phiInit n) ≤ B_term` for all `n ≤ g.N`. -/
theorem periodicScheme_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiInit : ℝ → ℝ → ℝ) {B_term : ℝ}
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → |phiInit x y| ≤ B_term) :
    ∀ n ≤ g.N, gridSupNorm g (periodicScheme g L phiInit n) ≤ B_term := by
  have hrev : ∀ k ≤ g.N, gridSupNorm g (periodicSchemeRev g L phiInit k) ≤ B_term := by
    intro k; induction k with
    | zero =>
      intro _; refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      change |phiInit (g.xNode i) (g.yNode j)| ≤ B_term
      exact hinit _ _ ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
        g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩
    | succ k ih =>
      exact fun hk ↦
        (periodicStep_sup_le g L hL _ (by omega : g.N - (k + 1) ≤ g.N)).trans (ih (by omega))
  exact fun n _ ↦ hrev (g.N - n) (Nat.sub_le _ _)

/-! ### 3. Pointwise Periodic Quadrature and `O(Δt^2)` Local Consistency -/

/-- Pointwise periodic quadrature operator evaluated directly on a space-time function `f` at
`(x, y, t)`. -/
noncomputable def periodicPointwiseQuadrature (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (4 * (1 + L.r x y t * g.dt))⁻¹ *
    ∑ k : Fin 4, f (periodicBranchX g L x y t k) (periodicBranchY g L x y t k) (t + g.dt)

/-- Definitional expansion of `periodicPointwiseQuadrature`. -/
theorem periodicPointwiseQuadrature_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    periodicPointwiseQuadrature g L f x y t =
      (4 * (1 + L.r x y t * g.dt))⁻¹ *
        ∑ k : Fin 4,
          f (periodicBranchX g L x y t k) (periodicBranchY g L x y t k) (t + g.dt) := rfl

/-- Explicit `O(Δt^2)` local periodic quadrature consistency constant depending only on
derivative bounds `M₂, M₃, M₄`, operator bounds `S₁, S₂, B₁, B₂`, and time horizon `T`. -/
noncomputable def periodicQuadConst (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) : ℝ :=
  let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
  let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
  let Cxy := max Cx Cy
  let Cbd := max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂
  M₂ * max B₁ B₂ + M₂ * ((B₁ + B₂) ^ 2 / 2) + M₃ / 2 * max B₁ B₂ * Cbd ^ 2 +
    (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4)

/-- Definitional expansion of `periodicQuadConst`. -/
theorem periodicQuadConst_def (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) :
    periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T =
      let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
      let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
      let Cxy := max Cx Cy
      let Cbd := max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂
      M₂ * max B₁ B₂ + M₂ * ((B₁ + B₂) ^ 2 / 2) + M₃ / 2 * max B₁ B₂ * Cbd ^ 2 +
        (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) := rfl

/-- Nonnegativity of `periodicQuadConst` when derivative and drift bounds are nonnegative. -/
theorem periodicQuadConst_nonneg {M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hB₁ : 0 ≤ B₁) :
    0 ≤ periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T := by
  rw [periodicQuadConst_def]
  positivity

private lemma periodicQuad_mainTerm_sum_eq_zero (L : ParabolicOperator) (f : ℝ → ℝ → ℝ → ℝ)
    {x y t dt : ℝ} (hdt : 0 ≤ dt) (hρ : L.ρ x y t ∈ Icc (-1 : ℝ) 1)
    (hpde : parabolicDifferentialOp L f x y t = 0) :
    ∑ k : Fin 4,
      (dt * partialT f x y t +
        (L.b₁ x y t * dt + branchDispX (L.σ₁ x y t) (L.ρ x y t) dt k) * partialX f x y t +
        (L.b₂ x y t * dt + branchDispY (L.σ₂ x y t) (L.ρ x y t) dt k) * partialY f x y t +
        branchDispX (L.σ₁ x y t) (L.ρ x y t) dt k ^ 2 / 2 * partialXX f x y t +
        branchDispX (L.σ₁ x y t) (L.ρ x y t) dt k *
          branchDispY (L.σ₂ x y t) (L.ρ x y t) dt k * partialXY f x y t +
        branchDispY (L.σ₂ x y t) (L.ρ x y t) dt k ^ 2 / 2 * partialYY f x y t -
        L.r x y t * dt * f x y t) = 0 := by
  set b₁ := L.b₁ x y t; set b₂ := L.b₂ x y t
  set σ₁ := L.σ₁ x y t; set σ₂ := L.σ₂ x y t
  set ρ := L.ρ x y t; set r := L.r x y t
  set dX : Fin 4 → ℝ := fun k ↦ branchDispX σ₁ ρ dt k
  set dY : Fin 4 → ℝ := fun k ↦ branchDispY σ₂ ρ dt k
  have hdx : ∑ k : Fin 4, (b₁ * dt + dX k) * partialX f x y t =
      4 * dt * (b₁ * partialX f x y t) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_branchDispX, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdy : ∑ k : Fin 4, (b₂ * dt + dY k) * partialY f x y t =
      4 * dt * (b₂ * partialY f x y t) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_branchDispY, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hxx : ∑ k : Fin 4, dX k ^ 2 / 2 * partialXX f x y t =
      4 * dt * (σ₁ ^ 2 / 2 * partialXX f x y t) := by
    rw [show (∑ k : Fin 4, dX k ^ 2 / 2 * partialXX f x y t) =
        (∑ k : Fin 4, dX k ^ 2) * (partialXX f x y t / 2) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [sum_branchDispX_sq σ₁ ρ hdt]; ring
  have hxy : ∑ k : Fin 4, dX k * dY k * partialXY f x y t =
      4 * dt * (ρ * σ₁ * σ₂ * partialXY f x y t) := by
    rw [← Finset.sum_mul, sum_branchDispX_mul_branchDispY σ₁ σ₂ hρ hdt]; ring
  have hyy : ∑ k : Fin 4, dY k ^ 2 / 2 * partialYY f x y t =
      4 * dt * (σ₂ ^ 2 / 2 * partialYY f x y t) := by
    rw [show (∑ k : Fin 4, dY k ^ 2 / 2 * partialYY f x y t) =
        (∑ k : Fin 4, dY k ^ 2) * (partialYY f x y t / 2) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [sum_branchDispY_sq σ₂ ρ hdt]; ring
  have ht : ∑ _k : Fin 4, dt * partialT f x y t = 4 * dt * partialT f x y t := by simp; ring
  have hr : ∑ _k : Fin 4, r * dt * f x y t = 4 * dt * (r * f x y t) := by simp; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht, hdx, hdy, hxx, hxy, hyy, hr, parabolicDifferentialOp_def] at *
  have hcomb : 4 * dt * partialT f x y t + 4 * dt * (b₁ * partialX f x y t) +
      4 * dt * (b₂ * partialY f x y t) + 4 * dt * (σ₁ ^ 2 / 2 * partialXX f x y t) +
      4 * dt * (ρ * σ₁ * σ₂ * partialXY f x y t) + 4 * dt * (σ₂ ^ 2 / 2 * partialYY f x y t) -
      4 * dt * (r * f x y t) = 4 * dt * (partialT f x y t + σ₁ ^ 2 / 2 * partialXX f x y t +
        ρ * σ₁ * σ₂ * partialXY f x y t + σ₂ ^ 2 / 2 * partialYY f x y t +
        b₁ * partialX f x y t + b₂ * partialY f x y t - r * f x y t) := by ring
  rw [hcomb, hpde, mul_zero]

private lemma periodicQuad_driftTime_sum_le (LT : ℝ × ℝ →L[ℝ] ℝ)
    {b₁ b₂ σ₁ σ₂ ρ dt M₂ B₁ B₂ : ℝ} (hdt : 0 ≤ dt)
    (hLT : ‖LT‖ ≤ M₂) (hb₁ : |b₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂) :
    |∑ k : Fin 4, dt * LT (b₁ * dt + branchDispX σ₁ ρ dt k,
        b₂ * dt + branchDispY σ₂ ρ dt k)| ≤ 4 * (M₂ * max B₁ B₂) * dt ^ 2 := by
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans hLT
  have hvec : (∑ k : Fin 4, (b₁ * dt + branchDispX σ₁ ρ dt k,
        b₂ * dt + branchDispY σ₂ ρ dt k)) = (4 * (b₁ * dt), 4 * (b₂ * dt)) := by
    ext
    · rw [Prod.fst_sum, Finset.sum_add_distrib, sum_branchDispX, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · rw [Prod.snd_sum, Finset.sum_add_distrib, sum_branchDispY, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_eq : ∑ k : Fin 4, dt * LT (b₁ * dt + branchDispX σ₁ ρ dt k,
      b₂ * dt + branchDispY σ₂ ρ dt k) = dt * LT (4 * (b₁ * dt), 4 * (b₂ * dt)) := by
    rw [← Finset.mul_sum, ← map_sum, hvec]
  have hv_norm : ‖(4 * (b₁ * dt), 4 * (b₂ * dt))‖ ≤ 4 * max B₁ B₂ * dt := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_ <;>
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hdt]
        nlinarith [hb₁.trans (le_max_left _ B₂), hb₂.trans (le_max_right B₁ _)]
  rw [hsum_eq, abs_mul, abs_of_nonneg hdt]
  have hop : |LT (4 * (b₁ * dt), 4 * (b₂ * dt))| ≤ M₂ * (4 * max B₁ B₂ * dt) :=
    (LT.le_opNorm _).trans (mul_le_mul hLT hv_norm (norm_nonneg _) hM₂)
  exact (mul_le_mul_of_nonneg_left hop hdt).trans_eq (by ring)

private lemma periodicQuad_driftQuad_sum_le
    {b₁ b₂ σ₁ σ₂ ρ dt fxx fxy fyy M₂ B₁ B₂ : ℝ}
    (hfxx : |fxx| ≤ M₂) (hfxy : |fxy| ≤ M₂) (hfyy : |fyy| ≤ M₂)
    (hb₁ : |b₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂) :
    |∑ k : Fin 4,
      (((b₁ * dt + branchDispX σ₁ ρ dt k) ^ 2 - branchDispX σ₁ ρ dt k ^ 2) / 2 * fxx +
        ((b₁ * dt + branchDispX σ₁ ρ dt k) * (b₂ * dt + branchDispY σ₂ ρ dt k) -
          branchDispX σ₁ ρ dt k * branchDispY σ₂ ρ dt k) * fxy +
        ((b₂ * dt + branchDispY σ₂ ρ dt k) ^ 2 - branchDispY σ₂ ρ dt k ^ 2) / 2 * fyy)| ≤
      4 * (M₂ * ((B₁ + B₂) ^ 2 / 2)) * dt ^ 2 := by
  have hsxx : ∑ k : Fin 4, ((b₁ * dt + branchDispX σ₁ ρ dt k) ^ 2 -
      branchDispX σ₁ ρ dt k ^ 2) / 2 = 2 * b₁ ^ 2 * dt ^ 2 := by
    simp_rw [show ∀ k, ((b₁ * dt + branchDispX σ₁ ρ dt k) ^ 2 - branchDispX σ₁ ρ dt k ^ 2) / 2 =
      b₁ * dt * branchDispX σ₁ ρ dt k + b₁ ^ 2 * dt ^ 2 / 2 from fun k ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_branchDispX, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsxy : ∑ k : Fin 4, ((b₁ * dt + branchDispX σ₁ ρ dt k) *
      (b₂ * dt + branchDispY σ₂ ρ dt k) -
      branchDispX σ₁ ρ dt k * branchDispY σ₂ ρ dt k) = 4 * b₁ * b₂ * dt ^ 2 := by
    simp_rw [show ∀ k, (b₁ * dt + branchDispX σ₁ ρ dt k) * (b₂ * dt + branchDispY σ₂ ρ dt k) -
      branchDispX σ₁ ρ dt k * branchDispY σ₂ ρ dt k = b₁ * dt * branchDispY σ₂ ρ dt k +
        b₂ * dt * branchDispX σ₁ ρ dt k + b₁ * b₂ * dt ^ 2 from fun k ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_branchDispX, sum_branchDispY, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsyy : ∑ k : Fin 4, ((b₂ * dt + branchDispY σ₂ ρ dt k) ^ 2 -
      branchDispY σ₂ ρ dt k ^ 2) / 2 = 2 * b₂ ^ 2 * dt ^ 2 := by
    simp_rw [show ∀ k, ((b₂ * dt + branchDispY σ₂ ρ dt k) ^ 2 - branchDispY σ₂ ρ dt k ^ 2) / 2 =
      b₂ * dt * branchDispY σ₂ ρ dt k + b₂ ^ 2 * dt ^ 2 / 2 from fun k ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_branchDispY, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_eq : ∑ k : Fin 4,
        (((b₁ * dt + branchDispX σ₁ ρ dt k) ^ 2 - branchDispX σ₁ ρ dt k ^ 2) / 2 * fxx +
          ((b₁ * dt + branchDispX σ₁ ρ dt k) * (b₂ * dt + branchDispY σ₂ ρ dt k) -
            branchDispX σ₁ ρ dt k * branchDispY σ₂ ρ dt k) * fxy +
          ((b₂ * dt + branchDispY σ₂ ρ dt k) ^ 2 - branchDispY σ₂ ρ dt k ^ 2) / 2 * fyy) =
      4 * dt ^ 2 * (b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsxx, hsxy, hsyy]; ring
  rw [hsum_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg dt)]
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans hb₂
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans hfxx
  have h0 : |b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy| ≤
      |b₁| ^ 2 / 2 * |fxx| + |b₁| * |b₂| * |fxy| + |b₂| ^ 2 / 2 * |fyy| := by
    have htri := (abs_add_le (b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy) (b₂ ^ 2 / 2 * fyy)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    simpa only [abs_mul, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using htri
  have htri : |b₁ ^ 2 / 2 * fxx + b₁ * b₂ * fxy + b₂ ^ 2 / 2 * fyy| ≤
      M₂ * ((B₁ + B₂) ^ 2 / 2) := by
    have h1 : |b₁| ^ 2 / 2 * |fxx| ≤ B₁ ^ 2 / 2 * M₂ := by gcongr
    have h2 : |b₁| * |b₂| * |fxy| ≤ B₁ * B₂ * M₂ :=
      mul_le_mul (mul_le_mul hb₁ hb₂ (abs_nonneg _) hB₁) hfxy (abs_nonneg _) (mul_nonneg hB₁ hB₂)
    have h3 : |b₂| ^ 2 / 2 * |fyy| ≤ B₂ ^ 2 / 2 * M₂ := by gcongr
    linarith
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)

private lemma abs_drift_add_disp_le {b B σ S dt T disp : ℝ} (hdt : 0 ≤ dt)
    (hdt_sqrt : dt ≤ Real.sqrt T * Real.sqrt dt) (hσ0 : 0 ≤ σ) (hσS : σ ≤ S)
    (hb : |b| ≤ B) (hdisp : |disp| ≤ Real.sqrt 2 * |σ| * Real.sqrt dt) :
    |b * dt + disp| ≤ (B * Real.sqrt T + Real.sqrt 2 * S) * Real.sqrt dt := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have h1 : |b * dt| ≤ B * Real.sqrt T * Real.sqrt dt := by
    rw [abs_mul, abs_of_nonneg hdt]
    exact (mul_le_mul hb le_rfl hdt hB).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdt_sqrt hB)
  rw [abs_of_nonneg hσ0] at hdisp
  have h2 : |disp| ≤ Real.sqrt 2 * S * Real.sqrt dt := hdisp.trans (by gcongr)
  linarith [abs_add_le (b * dt) disp]

private lemma periodicQuad_cubic_sum_le
    (T3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ)
    {b₁ b₂ σ₁ σ₂ ρ dt T M₃ S₁ S₂ B₁ B₂ : ℝ}
    (hdt_pos : 0 < dt) (hdt_sqrt : dt ≤ Real.sqrt T * Real.sqrt dt)
    (hT3 : ‖T3‖ ≤ M₃) (hσ₁0 : 0 ≤ σ₁) (hσ₁S : σ₁ ≤ S₁) (hσ₂0 : 0 ≤ σ₂) (hσ₂S : σ₂ ≤ S₂)
    (hb₁ : |b₁| ≤ B₁) (hb₂ : |b₂| ≤ B₂) :
    |∑ k : Fin 4, (1 / 6 : ℝ) * T3 (fun _ ↦
        (b₁ * dt + branchDispX σ₁ ρ dt k, b₂ * dt + branchDispY σ₂ ρ dt k))| ≤
      4 * (M₃ / 2 * max B₁ B₂ *
        (max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂) ^ 2) * dt ^ 2 := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁
  have hS₁ : 0 ≤ S₁ := hσ₁0.trans hσ₁S; have hS₂ : 0 ≤ S₂ := hσ₂0.trans hσ₂S
  set Cbd := max B₁ B₂ * Real.sqrt T + Real.sqrt 2 * max S₁ S₂
  let b : ℝ × ℝ := (b₁ * dt, b₂ * dt)
  let d : Fin 4 → ℝ × ℝ := fun k ↦ (branchDispX σ₁ ρ dt k, branchDispY σ₂ ρ dt k)
  have hkd : ∀ k, (b₁ * dt + branchDispX σ₁ ρ dt k, b₂ * dt + branchDispY σ₂ ρ dt k) =
      b + d k := fun k ↦ by ext <;> rfl
  have hd02 : d 2 = -d 0 :=
    Prod.ext (branchDispX_antipodal_zero_two σ₁ ρ dt) (branchDispY_antipodal_zero_two σ₂ ρ dt)
  have hd13 : d 3 = -d 1 :=
    Prod.ext (branchDispX_antipodal_one_three σ₁ ρ dt) (branchDispY_antipodal_one_three σ₂ ρ dt)
  have hT3_sum0 : ∑ k : Fin 4, T3 (fun _ ↦ d k) = 0 := by
    rw [Fin.sum_univ_four, hd02, hd13, trilinear_map_neg T3 (d 0), trilinear_map_neg T3 (d 1)]
    ring
  have hsum_diff : (∑ k : Fin 4, (1 / 6 : ℝ) * T3 (fun _ ↦
      (b₁ * dt + branchDispX σ₁ ρ dt k, b₂ * dt + branchDispY σ₂ ρ dt k))) =
      (1 / 6 : ℝ) * ∑ k : Fin 4, (T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)) := by
    simp only [← Finset.mul_sum, hkd, Finset.sum_sub_distrib, hT3_sum0, sub_zero]
  have hb_norm_dt : ‖b‖ ≤ max B₁ B₂ * dt := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_ <;> rw [abs_mul, abs_of_nonneg hdt_pos.le]
    · exact mul_le_mul (hb₁.trans (le_max_left _ _)) le_rfl hdt_pos.le (le_max_of_le_left hB₁)
    · exact mul_le_mul (hb₂.trans (le_max_right _ _)) le_rfl hdt_pos.le (le_max_of_le_left hB₁)
  have hb_norm_sqrt : ‖b‖ ≤ max B₁ B₂ * Real.sqrt T * Real.sqrt dt :=
    hb_norm_dt.trans ((mul_le_mul_of_nonneg_left hdt_sqrt (le_max_of_le_left hB₁)).trans_eq
      (by ring))
  have hd_norm_sqrt : ∀ k, ‖d k‖ ≤ Real.sqrt 2 * max S₁ S₂ * Real.sqrt dt := fun k ↦ by
    have hdx : |branchDispX σ₁ ρ dt k| ≤ Real.sqrt 2 * max S₁ S₂ * Real.sqrt dt := by
      have h := abs_branchDispX_le σ₁ ρ dt k; rw [abs_of_nonneg hσ₁0] at h
      exact h.trans (by gcongr; exact hσ₁S.trans (le_max_left _ _))
    have hdy : |branchDispY σ₂ ρ dt k| ≤ Real.sqrt 2 * max S₁ S₂ * Real.sqrt dt := by
      have h := abs_branchDispY_le σ₂ ρ dt k; rw [abs_of_nonneg hσ₂0] at h
      exact h.trans (by gcongr; exact hσ₂S.trans (le_max_right _ _))
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hdx hdy
  have hbd_sq : ∀ k, (‖b‖ + ‖d k‖) ^ 2 ≤ Cbd ^ 2 * dt := fun k ↦ by
    have h1 : ‖b‖ + ‖d k‖ ≤ Cbd * Real.sqrt dt := by
      linarith [hb_norm_sqrt, hd_norm_sqrt k, show Cbd * Real.sqrt dt =
        max B₁ B₂ * Real.sqrt T * Real.sqrt dt + Real.sqrt 2 * max S₁ S₂ * Real.sqrt dt by ring]
    have h0 : 0 ≤ ‖b‖ + ‖d k‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc (‖b‖ + ‖d k‖) ^ 2 ≤ (Cbd * Real.sqrt dt) ^ 2 := by nlinarith
      _ = Cbd ^ 2 * (Real.sqrt dt ^ 2) := by ring
      _ = Cbd ^ 2 * dt := by rw [Real.sq_sqrt hdt_pos.le]
  have hterm_diff : ∀ k : Fin 4, |T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)| ≤
      3 * M₃ * max B₁ B₂ * Cbd ^ 2 * dt ^ 2 := fun k ↦ by
    have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans hT3
    have h3Tb : 3 * ‖T3‖ * ‖b‖ ≤ 3 * M₃ * (max B₁ B₂ * dt) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hT3 (by norm_num)) hb_norm_dt (norm_nonneg _)
        (by positivity)
    exact (norm_trilinear_add_sub_le T3 b (d k)).trans
      ((mul_le_mul h3Tb (hbd_sq k) (sq_nonneg _) (by positivity)).trans_eq (by ring))
  rw [hsum_diff, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 6 : ℝ) * |∑ k : Fin 4, (T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k))|
      ≤ (1 / 6 : ℝ) * ∑ k : Fin 4, |T3 (fun _ ↦ b + d k) - T3 (fun _ ↦ d k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 6 : ℝ) * ∑ _k : Fin 4, (3 * M₃ * max B₁ B₂ * Cbd ^ 2 * dt ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_diff k) (by norm_num)
    _ = 4 * (M₃ / 2 * max B₁ B₂ * Cbd ^ 2) * dt ^ 2 := by simp; ring

/-- Local `O(Δt^2)` periodic quadrature consistency for a doubly periodic `C⁴` backward PDE
solution `f` at any point `(x, y) ∈ g.closedOmega` and time `t` with `0 ≤ t` and
`t + g.dt ≤ g.T`. -/
theorem periodicPointwiseQuadrature_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ M₄ S₁ S₂ B₁ B₂ : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_per : IsPeriodicXY g.Lx g.Ly f)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L Set.univ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hb₄ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₄)
    {x y t : ℝ} (hxy : (x, y) ∈ g.closedOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T) :
    |periodicPointwiseQuadrature g L f x y t - f x y t| ≤
      periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
  have hp0 : (x, y, t) ∈ g.spaceTimeBox := ⟨hxy.1, hxy.2, ⟨ht0, by linarith [g.dt_pos]⟩⟩
  obtain ⟨hσ₁0, hσ₂0, hρ, hr0⟩ := hL_adm _ hp0
  obtain ⟨hσ₁S, hσ₂S, hb₁B, hb₂B⟩ := hL_bnd _ hp0
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp0)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hb₃ _ hp0)
  have hM₄ : 0 ≤ M₄ := (norm_nonneg _).trans (hb₄ _ hp0)
  have hS₁ : 0 ≤ S₁ := hσ₁0.trans hσ₁S; have hS₂ : 0 ≤ S₂ := hσ₂0.trans hσ₂S
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hb₁B; have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans hb₂B
  have hdt_pos : 0 < g.dt := g.dt_pos
  have hdt_sqrt : g.dt ≤ Real.sqrt g.T * Real.sqrt g.dt :=
    ((Real.mul_self_sqrt hdt_pos.le).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt g.dt_le_T) (Real.sqrt_nonneg _)))
  have hc := inv_four_one_add_r_dt_bounds_per hr0 hdt_pos.le
  have hpde : parabolicDifferentialOp L f x y t = 0 := hf_pde x y t (mem_univ _) ⟨ht0, by linarith⟩
  set b₁ := L.b₁ x y t; set b₂ := L.b₂ x y t
  set σ₁ := L.σ₁ x y t; set σ₂ := L.σ₂ x y t
  set ρ := L.ρ x y t; set r := L.r x y t
  set dX : Fin 4 → ℝ := fun k ↦ branchDispX σ₁ ρ g.dt k
  set dY : Fin 4 → ℝ := fun k ↦ branchDispY σ₂ ρ g.dt k
  set dx : Fin 4 → ℝ := fun k ↦ b₁ * g.dt + dX k
  set dy : Fin 4 → ℝ := fun k ↦ b₂ * g.dt + dY k
  set Cx := B₁ * Real.sqrt g.T + Real.sqrt 2 * S₁
  set Cy := B₂ * Real.sqrt g.T + Real.sqrt 2 * S₂
  set Cxy := max Cx Cy
  have hdx_bnd : ∀ k, |dx k| ≤ Cx * Real.sqrt g.dt := fun k ↦
    abs_drift_add_disp_le hdt_pos.le hdt_sqrt hσ₁0 hσ₁S hb₁B (abs_branchDispX_le σ₁ ρ g.dt k)
  have hdy_bnd : ∀ k, |dy k| ≤ Cy * Real.sqrt g.dt := fun k ↦
    abs_drift_add_disp_le hdt_pos.le hdt_sqrt hσ₂0 hσ₂S hb₂B (abs_branchDispY_le σ₂ ρ g.dt k)
  have hmax_xy : ∀ k, max |dx k| |dy k| ≤ Cxy * Real.sqrt g.dt := fun k ↦
    max_le ((hdx_bnd k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
      ((hdy_bnd k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  have hCxy_nn : 0 ≤ Cxy := by positivity
  have hxy_2 : ∀ k, (max |dx k| |dy k|) ^ 2 ≤ Cxy ^ 2 * g.dt := fun k ↦
    ((pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (hmax_xy k) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hdt_pos.le]))
  have hxy_4 : ∀ k, (max |dx k| |dy k|) ^ 4 ≤ Cxy ^ 4 * g.dt ^ 2 := fun k ↦ by
    have h2 := hxy_2 k; have h0 : 0 ≤ (max |dx k| |dy k|) ^ 2 := sq_nonneg _; nlinarith
  have hbranch_per : ∀ k,
      f (periodicBranchX g L x y t k) (periodicBranchY g L x y t k) (t + g.dt) =
        f (x + dx k) (y + dy k) (t + g.dt) := fun k ↦ by
    rw [show x + dx k = periodicProposedX g L x y t k by
          rw [periodicProposedX_def, branchX_def]; ring,
      show y + dy k = periodicProposedY g L x y t k by
          rw [periodicProposedY_def, branchY_def]; ring]
    exact eq_of_isPeriodicXY_wrapPoint hf_per _ _ _
  let g2 : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 t
  let gT : ℝ × ℝ → ℝ := fun q ↦ partialT f q.1 q.2 t
  let LT := fderiv ℝ gT (x, y); let T3 := iteratedFDeriv ℝ 3 g2 (x, y)
  let fk : Fin 4 → ℝ := fun k ↦ f (x + dx k) (y + dy k) (t + g.dt)
  let mainTerm : Fin 4 → ℝ := fun k ↦
    g.dt * partialT f x y t + dx k * partialX f x y t + dy k * partialY f x y t +
      dX k ^ 2 / 2 * partialXX f x y t + dX k * dY k * partialXY f x y t +
      dY k ^ 2 / 2 * partialYY f x y t - r * g.dt * f x y t
  let driftTimeTerm : Fin 4 → ℝ := fun k ↦ g.dt * LT (dx k, dy k)
  let driftQuadTerm : Fin 4 → ℝ := fun k ↦
    (dx k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t +
      (dx k * dy k - dX k * dY k) * partialXY f x y t +
      (dy k ^ 2 - dY k ^ 2) / 2 * partialYY f x y t
  let cubicTerm : Fin 4 → ℝ := fun k ↦ (1 / 6 : ℝ) * T3 (fun _ ↦ (dx k, dy k))
  let remTaylor : Fin 4 → ℝ := fun k ↦
    fk k - (f x y t + g.dt * partialT f x y t + g.dt * LT (dx k, dy k) +
      dx k * partialX f x y t + dy k * partialY f x y t +
      dx k ^ 2 / 2 * partialXX f x y t + dx k * dy k * partialXY f x y t +
      dy k ^ 2 / 2 * partialYY f x y t + (1 / 6 : ℝ) * T3 (fun _ ↦ (dx k, dy k)))
  have hsum_main : ∑ k : Fin 4, mainTerm k = 0 :=
    periodicQuad_mainTerm_sum_eq_zero L f hdt_pos.le hρ hpde
  have hLT_norm : ‖LT‖ ≤ M₂ := by
    change ‖fderiv ℝ gT (x, y)‖ ≤ M₂; rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact norm_iteratedFDeriv_partialT_sliceXY_le (k := 1)
      ((hf_smooth _ hp0).of_le (by norm_num)) (hb₂ _ hp0)
  have hsum_driftTime : |∑ k : Fin 4, driftTimeTerm k| ≤ 4 * (M₂ * max B₁ B₂) * g.dt ^ 2 :=
    periodicQuad_driftTime_sum_le LT hdt_pos.le hLT_norm hb₁B hb₂B
  have hsmooth_0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, t) :=
    (hf_smooth _ hp0).of_le (by norm_num)
  have hsum_driftQuad :
      |∑ k : Fin 4, driftQuadTerm k| ≤ 4 * (M₂ * ((B₁ + B₂) ^ 2 / 2)) * g.dt ^ 2 :=
    periodicQuad_driftQuad_sum_le (abs_partialXX_le hsmooth_0 (hb₂ _ hp0))
      (abs_partialXY_le hsmooth_0 (hb₂ _ hp0)) (abs_partialYY_le hsmooth_0 (hb₂ _ hp0)) hb₁B hb₂B
  have hT3_norm : ‖T3‖ ≤ M₃ :=
    norm_iteratedFDeriv_sliceXY_le ((hf_smooth _ hp0).of_le (by norm_num)) (hb₃ _ hp0)
  have hsum_cubic : |∑ k : Fin 4, cubicTerm k| ≤ 4 * (M₃ / 2 * max B₁ B₂ *
        (max B₁ B₂ * Real.sqrt g.T + Real.sqrt 2 * max S₁ S₂) ^ 2) * g.dt ^ 2 :=
    periodicQuad_cubic_sum_le T3 hdt_pos hdt_sqrt hT3_norm hσ₁0 hσ₁S hσ₂0 hσ₂S hb₁B hb₂B
  have ht_seg : ∀ st ∈ Icc (0 : ℝ) 1, t + st * g.dt ∈ Icc (0 : ℝ) g.T := fun st hst ↦
    ⟨by nlinarith [hst.1, hdt_pos], by nlinarith [hst.2, hdt_pos, ht1]⟩
  have hrem_bnd : ∀ k : Fin 4, |remTaylor k| ≤
      (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2 := fun k ↦ by
    have hT := spacetime_taylor_order3_bound (f := f) (x := x) (y := y) (t := t)
      (dx := dx k) (dy := dy k) (dt := g.dt) (M₂ := M₂) (M₃ := M₃) (M₄ := M₄)
      (fun _ _ st hst ↦ isPeriodicXY_contDiffAt g.hx g.hy hf_per hf_smooth (ht_seg st hst))
      (fun s hs ↦ isPeriodicXY_norm_iteratedFDeriv_le g.hx g.hy hf_per hb₂ (ht_seg s hs))
      (fun _ _ ↦ norm_iteratedFDeriv_partialT_sliceXY_le (k := 2)
        ((isPeriodicXY_contDiffAt g.hx g.hy hf_per hf_smooth ⟨ht0, by linarith⟩).of_le
          (by norm_num))
        (isPeriodicXY_norm_iteratedFDeriv_le g.hx g.hy hf_per hb₃ ⟨ht0, by linarith⟩))
      (fun _ _ ↦ norm_iteratedFDeriv_sliceXY_le
        (isPeriodicXY_contDiffAt g.hx g.hy hf_per hf_smooth ⟨ht0, by linarith⟩)
        (isPeriodicXY_norm_iteratedFDeriv_le g.hx g.hy hf_per hb₄ ⟨ht0, by linarith⟩))
    change |remTaylor k| ≤ _ at hT
    have h2 : M₃ / 2 * |g.dt| * (max |dx k| |dy k|) ^ 2 ≤ M₃ / 2 * Cxy ^ 2 * g.dt ^ 2 := by
      rw [abs_of_nonneg hdt_pos.le]
      calc M₃ / 2 * g.dt * (max |dx k| |dy k|) ^ 2 ≤ M₃ / 2 * g.dt * (Cxy ^ 2 * g.dt) := by
            gcongr; exact hxy_2 k
        _ = M₃ / 2 * Cxy ^ 2 * g.dt ^ 2 := by ring
    have h4 : M₄ / 24 * (max |dx k| |dy k|) ^ 4 ≤ M₄ / 24 * (Cxy ^ 4 * g.dt ^ 2) := by
      gcongr; exact hxy_4 k
    linarith
  have hsum_rem : |∑ k : Fin 4, remTaylor k| ≤
      4 * (M₂ / 2 + M₃ / 2 * Cxy ^ 2 + M₄ / 24 * Cxy ^ 4) * g.dt ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hrem_bnd k).trans_eq (by simp; ring))
  have hsplit_eq : periodicPointwiseQuadrature g L f x y t - f x y t =
      (4 * (1 + r * g.dt))⁻¹ *
        (∑ k : Fin 4, mainTerm k + ∑ k : Fin 4, driftTimeTerm k +
          ∑ k : Fin 4, driftQuadTerm k + ∑ k : Fin 4, cubicTerm k +
          ∑ k : Fin 4, remTaylor k) := by
    have hfk_split : ∀ k : Fin 4, fk k - f x y t - r * g.dt * f x y t =
        mainTerm k + driftTimeTerm k + driftQuadTerm k + cubicTerm k + remTaylor k := fun k ↦ by
      simp only [mainTerm, driftTimeTerm, driftQuadTerm, cubicTerm, remTaylor]; ring
    have hden : 0 < 1 + r * g.dt := by linarith [mul_nonneg hr0 hdt_pos.le]
    have hquad_eq : periodicPointwiseQuadrature g L f x y t - f x y t =
        (4 * (1 + r * g.dt))⁻¹ * ∑ k : Fin 4, (fk k - f x y t - r * g.dt * f x y t) := by
      rw [periodicPointwiseQuadrature_def]
      have hsum_f : (∑ k : Fin 4, f (periodicBranchX g L x y t k)
          (periodicBranchY g L x y t k) (t + g.dt)) = ∑ k : Fin 4, fk k :=
        Finset.sum_congr rfl fun k _ ↦ hbranch_per k
      change (4 * (1 + r * g.dt))⁻¹ * _ - f x y t = _
      rw [hsum_f, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hden.ne']; ring
    rw [hquad_eq]; simp_rw [hfk_split, Finset.sum_add_distrib]
  rw [hsplit_eq, hsum_main, zero_add, abs_mul, abs_of_nonneg hc.1]
  have hsum_abs :
      |∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k +
          ∑ k : Fin 4, cubicTerm k + ∑ k : Fin 4, remTaylor k| ≤
        4 * periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
    rw [periodicQuadConst_def]
    linarith [hsum_driftTime, hsum_driftQuad, hsum_cubic, hsum_rem,
      abs_add_le (∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k +
        ∑ k : Fin 4, cubicTerm k) (∑ k : Fin 4, remTaylor k),
      abs_add_le (∑ k : Fin 4, driftTimeTerm k + ∑ k : Fin 4, driftQuadTerm k)
        (∑ k : Fin 4, cubicTerm k),
      abs_add_le (∑ k : Fin 4, driftTimeTerm k) (∑ k : Fin 4, driftQuadTerm k)]
  exact (mul_le_mul hc.2 hsum_abs (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-! ### 4. One-Step Error Recurrence and Global `O(Δt)` Convergence -/

/-- One-step error constant combining `O(Δt^2)` periodic quadrature consistency and bilinear
interpolation error under `Δt = h₁ = h₂`. -/
noncomputable def periodicStepConst (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) : ℝ :=
  periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T + M₂ / 4

/-- Definitional expansion of `periodicStepConst`. -/
theorem periodicStepConst_def (M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ) :
    periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T =
      periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T + M₂ / 4 := rfl

/-- Nonnegativity of `periodicStepConst` when derivative and drift bounds are nonnegative. -/
theorem periodicStepConst_nonneg {M₂ M₃ M₄ S₁ S₂ B₁ B₂ T : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hB₁ : 0 ≤ B₁) :
    0 ≤ periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T := by
  rw [periodicStepConst_def]
  have hq := periodicQuadConst_nonneg (S₁ := S₁) (S₂ := S₂) (B₂ := B₂) (T := T)
    hM₂ hM₃ hM₄ hB₁
  positivity

/-- Single-step `L^∞` error recurrence for `periodicStep` under `g.dt = g.h₁ = g.h₂`:
`‖e^n‖_∞ ≤ ‖e^{n+1}‖_∞ + C_step * Δt^2`. -/
theorem periodicStep_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ M₄ S₁ S₂ B₁ B₂ : ℝ}
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_per : IsPeriodicXY g.Lx g.Ly f)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L Set.univ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hb₄ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₄)
    {n : ℕ} (hn : n < g.N) :
    let eCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ periodicStep g L uNext n i j - f (g.xNode i) (g.yNode j) (g.tNode n)
    let eNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ uNext i j - f (g.xNode i) (g.yNode j) (g.tNode (n + 1))
    gridSupNorm g eCurr ≤
      gridSupNorm g eNext + periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 := by
  intro eCurr eNext
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox :=
    ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp_base)
  have ht_icc : g.tNode n ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn.le
  have ht1_icc : g.tNode (n + 1) ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn
  have ht_add : g.tNode n + g.dt ≤ g.T := g.tNode_add_dt_le hn
  have hf_x : ∀ y' ∈ Icc g.y₀ g.yₘ₂, ∀ x' ∈ Icc g.x₀ g.xₘ₁,
      ContDiffAt ℝ 2 (fun u ↦ f u y' (g.tNode (n + 1))) x' := fun y' hy' x' hx' ↦
    ((hf_smooth _ ⟨hx', hy', ht1_icc⟩).of_le (by norm_num)).comp x'
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hf_y : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Icc g.y₀ g.yₘ₂,
      ContDiffAt ℝ 2 (fun v ↦ f x' v (g.tNode (n + 1))) y' := fun x' hx' y' hy' ↦
    ((hf_smooth _ ⟨hx', hy', ht1_icc⟩).of_le (by norm_num)).comp y'
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hb_xx : ∀ y' ∈ Icc g.y₀ g.yₘ₂, ∀ x' ∈ Ioo g.x₀ g.xₘ₁,
      |iteratedDeriv 2 (fun u ↦ f u y' (g.tNode (n + 1))) x'| ≤ M₂ := fun y' hy' x' hx' ↦ by
    rw [iteratedDeriv_two_sliceX]
    have hps : (x', y', g.tNode (n + 1)) ∈ g.spaceTimeBox :=
      ⟨Ioo_subset_Icc_self hx', hy', ht1_icc⟩
    exact abs_partialXX_le ((hf_smooth _ hps).of_le (by norm_num)) (hb₂ _ hps)
  have hb_yy : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Ioo g.y₀ g.yₘ₂,
      |iteratedDeriv 2 (fun v ↦ f x' v (g.tNode (n + 1))) y'| ≤ M₂ := fun x' hx' y' hy' ↦ by
    rw [iteratedDeriv_two_sliceY]
    have hps : (x', y', g.tNode (n + 1)) ∈ g.spaceTimeBox :=
      ⟨hx', Ioo_subset_Icc_self hy', ht1_icc⟩
    exact abs_partialYY_le ((hf_smooth _ hps).of_le (by norm_num)) (hb₂ _ hps)
  refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
  set x := g.xNode i
  set y := g.yNode j
  set t := g.tNode n
  have hxy_cl : (x, y) ∈ g.closedOmega :=
    ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt), g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩
  have hp_box : (x, y, t) ∈ g.spaceTimeBox := ⟨hxy_cl.1, hxy_cl.2, ht_icc⟩
  have hc := inv_four_one_add_r_dt_bounds_per (hL_adm _ hp_box).2.2.2 g.dt_pos.le
  let fNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
    fun i' j' ↦ f (g.xNode i') (g.yNode j') (g.tNode (n + 1))
  let bx : Fin 4 → ℝ := fun k ↦ periodicBranchX g L x y t k
  let by_ : Fin 4 → ℝ := fun k ↦ periodicBranchY g L x y t k
  let I1 : ℝ := periodicPointwiseQuadrature g L f x y t - f x y t
  let I2 : ℝ := (4 * (1 + L.r x y t * g.dt))⁻¹ * ∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)
  let I3 : ℝ := (4 * (1 + L.r x y t * g.dt))⁻¹ *
    ∑ k : Fin 4, (bilinearInterp g fNext (bx k) (by_ k) - f (bx k) (by_ k) (g.tNode (n + 1)))
  have hdecomp : eCurr i j = I1 + I2 + I3 := by
    have hsum_split : ∑ k : Fin 4, bilinearInterp g uNext (bx k) (by_ k) =
        (∑ k : Fin 4, f (bx k) (by_ k) (t + g.dt)) +
        (∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)) +
        (∑ k : Fin 4, (bilinearInterp g fNext (bx k) (by_ k) -
          f (bx k) (by_ k) (g.tNode (n + 1)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he := (bilinearInterp_sub g uNext fNext (bx k) (by_ k)).symm
      rw [← g.tNode_succ n]; linarith
    change periodicStep g L uNext n i j - f x y t = I1 + I2 + I3
    rw [periodicStep_def]
    change (4 * (1 + L.r x y t * g.dt))⁻¹ * ∑ k : Fin 4, bilinearInterp g uNext (bx k) (by_ k) -
      f x y t = I1 + I2 + I3
    rw [hsum_split]; simp only [I1, I2, I3, periodicPointwiseQuadrature]; ring
  have hI1 : |I1| ≤ periodicQuadConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2 :=
    periodicPointwiseQuadrature_sub_le g L hL_adm hL_bnd hf_per hf_smooth hf_pde hb₂ hb₃ hb₄
      hxy_cl ht_icc.1 ht_add
  have hI2 : |I2| ≤ gridSupNorm g eNext := by
    simp only [I2, abs_mul, abs_of_nonneg hc.1]
    have hsum : |∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)| ≤ 4 * gridSupNorm g eNext :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        abs_bilinearInterp_le g eNext _ _).trans_eq (by simp))
    exact (mul_le_mul hc.2 hsum (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hI3 : |I3| ≤ M₂ / 4 * g.dt ^ 2 := by
    simp only [I3, abs_mul, abs_of_nonneg hc.1]
    have hbr_err : ∀ k : Fin 4, |bilinearInterp g fNext (bx k) (by_ k) -
        f (bx k) (by_ k) (g.tNode (n + 1))| ≤ M₂ / 4 * g.dt ^ 2 := fun k ↦ by
      have hbr := periodicBranch_mem_closedOmega g L x y t k
      refine (abs_bilinearInterp_sub_le_of_bounds g hM₂ hM₂ hf_x hf_y hb_xx hb_yy
        hbr.1 hbr.2).trans ?_
      rw [← hgrid₁, ← hgrid₂]; linarith
    have hsum : |∑ k : Fin 4, (bilinearInterp g fNext (bx k) (by_ k) -
        f (bx k) (by_ k) (g.tNode (n + 1)))| ≤ 4 * (M₂ / 4 * g.dt ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hbr_err k).trans_eq (by simp))
    exact (mul_le_mul hc.2 hsum (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [hdecomp]
  have htri := (abs_add_le (I1 + I2) I3).trans (add_le_add (abs_add_le I1 I2) le_rfl)
  rw [periodicStepConst_def]; linarith

/-- Explicit global `O(Δt)` error bound for `periodicScheme` across all time levels `n ≤ g.N`
under `g.dt = g.h₁ = g.h₂`: `‖e^n‖_∞ ≤ g.T * C_step * g.dt`. -/
theorem periodicScheme_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ M₄ S₁ S₂ B₁ B₂ : ℝ}
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_per : IsPeriodicXY g.Lx g.Ly f)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L Set.univ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hb₄ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₄)
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → phiInit x y = f x y g.T) :
    ∀ n ≤ g.N,
      gridSupNorm g (fun i j ↦ periodicScheme g L phiInit n i j -
          f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
        g.T * periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt := by
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox :=
    ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hCstep_nn : 0 ≤ periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T :=
    periodicStepConst_nonneg ((norm_nonneg _).trans (hb₂ _ hp_base))
      ((norm_nonneg _).trans (hb₃ _ hp_base)) ((norm_nonneg _).trans (hb₄ _ hp_base))
      ((abs_nonneg _).trans (hL_bnd _ hp_base).2.2.1)
  have hrev : ∀ k ≤ g.N,
      gridSupNorm g (fun i j ↦ periodicSchemeRev g L phiInit k i j -
          f (g.xNode i) (g.yNode j) (g.tNode (g.N - k))) ≤
        (k : ℝ) * (periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, g.tNode_N]
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      change |phiInit (g.xNode i) (g.yNode j) - f (g.xNode i) (g.yNode j) g.T| ≤ 0
      rw [hinit (g.xNode i) (g.yNode j) ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
          g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩, sub_self, abs_zero]
    | succ k ih =>
      intro hk
      have hlt : g.N - (k + 1) < g.N := by omega
      have hsucc : g.N - (k + 1) + 1 = g.N - k := by omega
      have hrec := periodicStep_error_le g L (periodicSchemeRev g L phiInit k) hgrid₁ hgrid₂
        hL_adm hL_bnd hf_per hf_smooth hf_pde hb₂ hb₃ hb₄ hlt
      simp only [hsucc] at hrec
      have hprev := ih (Nat.le_of_succ_le hk)
      change gridSupNorm g (fun i j ↦
          periodicStep g L (periodicSchemeRev g L phiInit k) (g.N - (k + 1)) i j -
            f (g.xNode i) (g.yNode j) (g.tNode (g.N - (k + 1)))) ≤ _
      exact (by linarith : _ ≤ (k : ℝ) * (periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T *
        g.dt ^ 2) + periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2).trans_eq
          (by push_cast; ring)
  intro n hn
  have hle : g.N - n ≤ g.N := Nat.sub_le _ _
  have hsub : g.N - (g.N - n) = n := by omega
  have hbnd := hrev (g.N - n) hle; rw [hsub] at hbnd
  have hm_dt : ((g.N - n : ℕ) : ℝ) * g.dt ≤ g.T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) g.dt_pos.le).trans_eq g.tNode_N
  have hnn : 0 ≤ periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt :=
    mul_nonneg hCstep_nn g.dt_pos.le
  refine hbnd.trans ?_
  calc ((g.N - n : ℕ) : ℝ) * (periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt ^ 2)
      = (((g.N - n : ℕ) : ℝ) * g.dt) * (periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt) :=
          by ring
    _ ≤ g.T * (periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt) :=
          mul_le_mul_of_nonneg_right hm_dt hnn
    _ = g.T * periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ g.T * g.dt := by ring

/-- Mesh-independent global `O(Δt)` convergence of the explicit periodic scheme on a fixed
rectangular space-time domain `(x₀, xₘ₁) × (y₀, yₘ₂) × [0, T]` for a doubly periodic `C⁴`
backward PDE solution `f` and continuous admissible coefficients under `Δt = h₁ = h₂`. -/
theorem theorem4_periodic_convergence {x₀ xₘ₁ y₀ yₘ₂ T : ℝ}
    (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂) (hT : 0 < T)
    (L : ParabolicOperator) (phiInit : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (hL_adm : L.AdmissibleOn (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hL_cont :
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.σ₁ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.σ₂ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.b₁ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.b₂ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hf_per : IsPeriodicXY (xₘ₁ - x₀) (yₘ₂ - y₀) f)
    (hf_smooth : ∀ p ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T),
      ContDiffAt ℝ 4 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L Set.univ T f)
    (hinit : ∀ x y, (x, y) ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) → phiInit x y = f x y T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SpaceTimeGrid),
      g.x₀ = x₀ → g.xₘ₁ = xₘ₁ → g.y₀ = y₀ → g.yₘ₂ = yₘ₂ → g.T = T →
      g.dt = g.h₁ → g.dt = g.h₂ →
      ∀ n : Fin (g.N + 1),
        gridSupNorm g (fun i j ↦ periodicScheme g L phiInit n i j -
            f (g.xNode i) (g.yNode j) (g.tNode n)) ≤ C * g.dt := by
  set box : Set (ℝ × ℝ × ℝ) := Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T
  have hbox_cmp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let u3 : ℝ × ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
  have hcont_f2 : ContinuousOn (iteratedFDeriv ℝ 2 u3) box := fun p hp ↦
    ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have hcont_f3 : ContinuousOn (iteratedFDeriv ℝ 3 u3) box := fun p hp ↦
    ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have hcont_f4 : ContinuousOn (iteratedFDeriv ℝ 4 u3) box := fun p hp ↦
    ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f2
  obtain ⟨M₃, hM₃⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f3
  obtain ⟨M₄, hM₄⟩ := hbox_cmp.exists_bound_of_continuousOn hcont_f4
  obtain ⟨S₁, hS₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.1
  obtain ⟨S₂, hS₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.1
  obtain ⟨B₁, hB₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.1
  obtain ⟨B₂, hB₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.2
  have hp_base : (x₀, y₀, (0 : ℝ)) ∈ box := ⟨⟨le_rfl, hx.le⟩, ⟨le_rfl, hy.le⟩, ⟨le_rfl, hT.le⟩⟩
  have hCstep_nn : 0 ≤ periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T :=
    periodicStepConst_nonneg ((norm_nonneg _).trans (hM₂ _ hp_base))
      ((norm_nonneg _).trans (hM₃ _ hp_base)) ((norm_nonneg _).trans (hM₄ _ hp_base))
      ((norm_nonneg _).trans (hB₁ _ hp_base))
  set C := T * periodicStepConst M₂ M₃ M₄ S₁ S₂ B₁ B₂ T + 1
  refine ⟨C, by positivity, ?_⟩
  intro g hg_x₀ hg_xₘ₁ hg_y₀ hg_yₘ₂ hg_T hgrid₁ hgrid₂ n
  have hbox_eq : g.spaceTimeBox = box := by
    rw [SpaceTimeGrid.spaceTimeBox_def]; simp only [box, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂, hg_T]
  have hclosed_eq : g.closedOmega = (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) := by
    rw [SpaceTimeGrid.closedOmega_def]; simp only [hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  have hper_g : IsPeriodicXY g.Lx g.Ly f := by
    rw [SpaceTimeGrid.Lx_def, SpaceTimeGrid.Ly_def, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
    exact hf_per
  have hL_bnd_g : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ := fun p hp ↦ by
    rw [hbox_eq] at hp
    exact ⟨(le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₁ p hp),
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₂ p hp),
      by simpa [Real.norm_eq_abs] using hB₁ p hp,
      by simpa [Real.norm_eq_abs] using hB₂ p hp⟩
  have hmain := periodicScheme_error_le g L phiInit hgrid₁ hgrid₂
    (by rwa [hbox_eq]) hL_bnd_g hper_g (by simpa [hbox_eq] using hf_smooth)
    (by simpa [hg_T] using hf_pde)
    (fun p hp ↦ hM₂ p (hbox_eq ▸ hp)) (fun p hp ↦ hM₃ p (hbox_eq ▸ hp))
    (fun p hp ↦ hM₄ p (hbox_eq ▸ hp)) (by simpa [hclosed_eq, hg_T] using hinit)
    n (Nat.lt_succ_iff.mp n.isLt)
  rw [hg_T] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) g.dt_pos.le)

end Papers.arxiv_2601_10977
