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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2601_10977.SpaceTimeCalculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflective Boundary Scheme for Homogeneous Neumann Problems

This module formalizes the explicit specular-reflection expectation scheme for two-dimensional
backward parabolic PDEs with homogeneous Neumann boundary conditions (`arXiv:2601.10977v1`,
Section 2.2, Algorithm 3):

1. **Specular reflection and branch containment**: `reflectCoord`, `neumannProposedX`,
   `neumannProposedY`, `neumannBranchX`, `neumannBranchY`, and closed-domain enclosure
   `neumannBranch_mem_closedOmega` for sufficiently small `Δt`.
2. **Algorithm 3 (explicit reflective scheme)**: `clampInteriorIdx`, `neumannInteriorEval`,
   `neumannStep`, edge boundary-copy equations extending consistently to all corners when
   `2 ≤ M₁, M₂`, `neumannScheme`, positivity preservation (`neumannScheme_nonneg`), and
   unconditional $L^\infty$ stability (`neumannScheme_sup_le`).
3. **Homogeneous Neumann consistency and convergence**: `IsHomogeneousNeumannBC`, the
   $O(\Delta t^{3/2})$ interior quadrature bound `neumannQuadrature_sub_le` accounting for all
   single- and corner-reflected branches, one-step error recurrence `neumannStep_error_le`, and the
   mesh-independent global $O(\Delta t^{1/2})$ convergence result `theorem3_neumann_convergence`
   under $\Delta t = h_1 = h_2$.

## Main declarations

- `Papers.arxiv_2601_10977.reflectCoord`,
  `Papers.arxiv_2601_10977.neumannProposedX`, `Papers.arxiv_2601_10977.neumannProposedY`,
  `Papers.arxiv_2601_10977.neumannBranchX`, `Papers.arxiv_2601_10977.neumannBranchY`,
  `Papers.arxiv_2601_10977.neumannBranch_mem_closedOmega`.
- `Papers.arxiv_2601_10977.clampInteriorIdx`,
  `Papers.arxiv_2601_10977.neumannInteriorEval`,
  `Papers.arxiv_2601_10977.neumannStep`, `Papers.arxiv_2601_10977.neumannScheme`,
  `Papers.arxiv_2601_10977.neumannScheme_nonneg`,
  `Papers.arxiv_2601_10977.neumannScheme_sup_le`.
- `Papers.arxiv_2601_10977.IsHomogeneousNeumannBC`,
  `Papers.arxiv_2601_10977.neumannQuadrature_sub_le`,
  `Papers.arxiv_2601_10977.neumannStep_error_le`,
  `Papers.arxiv_2601_10977.theorem3_neumann_convergence`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.2, Algorithm 3,
  Theorem `pw2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

/-! ### 1. Specular Reflection and Branch Containment -/

/-- One-dimensional specular reflection across the endpoints of `[a, b]`. -/
noncomputable def reflectCoord (a b x : ℝ) : ℝ :=
  if x < a then 2 * a - x else if b < x then 2 * b - x else x

/-- Definitional expansion of `reflectCoord`. -/
theorem reflectCoord_def (a b x : ℝ) :
    reflectCoord a b x = if x < a then 2 * a - x else if b < x then 2 * b - x else x :=
  rfl

/-- `reflectCoord` fixes points in `[a, b]`. -/
theorem reflectCoord_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : reflectCoord a b x = x := by
  simp [reflectCoord, not_lt_of_ge hx.1, not_lt_of_ge hx.2]

/-- Specular reflection maps `[2a - b, 2b - a]` into `[a, b]`. -/
theorem reflectCoord_mem_Icc {a b x : ℝ} (hx : x ∈ Icc (2 * a - b) (2 * b - a)) :
    reflectCoord a b x ∈ Icc a b := by
  simp only [reflectCoord]
  split_ifs with h1 h2
  · exact ⟨by linarith, by linarith [hx.1]⟩
  · exact ⟨by linarith [hx.2], by linarith⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

/-- Reflection does not increase distance to any point `y ∈ [a, b]`. -/
theorem abs_reflectCoord_sub_le {a b x y : ℝ} (hy : y ∈ Icc a b) :
    |reflectCoord a b x - y| ≤ |x - y| := by
  simp only [reflectCoord]
  split_ifs with h1 h2
  · rw [show |x - y| = y - x from (abs_of_neg (by linarith [h1, hy.1])).trans (by ring)]
    exact abs_le.mpr ⟨by linarith, by linarith [hy.1]⟩
  · rw [show |x - y| = x - y from abs_of_pos (by linarith [h2, hy.2])]
    exact abs_le.mpr ⟨by linarith [hy.2], by linarith⟩
  · exact le_rfl

/-- Proposed branch `x`-coordinate `(x_k^*)` over step `g.dt` from `(x, y, t)`. -/
noncomputable def neumannProposedX (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) g.dt x k

/-- Definitional expansion of `neumannProposedX`. -/
theorem neumannProposedX_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    neumannProposedX g L x y t k =
      branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) g.dt x k :=
  rfl

/-- Proposed branch `y`-coordinate `(y_k^*)` over step `g.dt` from `(x, y, t)`. -/
noncomputable def neumannProposedY (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) g.dt y k

/-- Definitional expansion of `neumannProposedY`. -/
theorem neumannProposedY_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    neumannProposedY g L x y t k =
      branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) g.dt y k :=
  rfl

/-- Specularly reflected branch `x`-coordinate `X_k^h`. -/
noncomputable def neumannBranchX (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  reflectCoord g.x₀ g.xₘ₁ (neumannProposedX g L x y t k)

/-- Definitional expansion of `neumannBranchX`. -/
theorem neumannBranchX_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    neumannBranchX g L x y t k =
      reflectCoord g.x₀ g.xₘ₁ (neumannProposedX g L x y t k) :=
  rfl

/-- Specularly reflected branch `y`-coordinate `Y_k^h`. -/
noncomputable def neumannBranchY (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  reflectCoord g.y₀ g.yₘ₂ (neumannProposedY g L x y t k)

/-- Definitional expansion of `neumannBranchY`. -/
theorem neumannBranchY_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    neumannBranchY g L x y t k =
      reflectCoord g.y₀ g.yₘ₂ (neumannProposedY g L x y t k) :=
  rfl

private lemma abs_neumannProposedX_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y t B₁ S₁ : ℝ} (hσ₁ : 0 ≤ L.σ₁ x y t) (hσ₁_le : L.σ₁ x y t ≤ S₁)
    (hb₁ : |L.b₁ x y t| ≤ B₁) (k : Fin 4) :
    |neumannProposedX g L x y t k - x| ≤ B₁ * g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt := by
  rw [neumannProposedX_def, branchX_def, show x + L.b₁ x y t * g.dt +
    branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k - x =
    L.b₁ x y t * g.dt + branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k by ring]
  have hd := abs_branchDispX_le (L.σ₁ x y t) (L.ρ x y t) g.dt k
  rw [abs_of_nonneg hσ₁] at hd
  have hdt := g.dt_pos.le; have hsq := Real.sqrt_nonneg g.dt
  exact (abs_add_le _ _).trans (add_le_add ((by rw [abs_mul, abs_of_nonneg hdt]; gcongr))
    (hd.trans (by gcongr)))

private lemma abs_neumannProposedY_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y t B₂ S₂ : ℝ} (hσ₂ : 0 ≤ L.σ₂ x y t) (hσ₂_le : L.σ₂ x y t ≤ S₂)
    (hb₂ : |L.b₂ x y t| ≤ B₂) (k : Fin 4) :
    |neumannProposedY g L x y t k - y| ≤ B₂ * g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt := by
  rw [neumannProposedY_def, branchY_def, show y + L.b₂ x y t * g.dt +
    branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k - y =
    L.b₂ x y t * g.dt + branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k by ring]
  have hd := abs_branchDispY_le (L.σ₂ x y t) (L.ρ x y t) g.dt k
  rw [abs_of_nonneg hσ₂] at hd
  have hdt := g.dt_pos.le; have hsq := Real.sqrt_nonneg g.dt
  exact (abs_add_le _ _).trans (add_le_add ((by rw [abs_mul, abs_of_nonneg hdt]; gcongr))
    (hd.trans (by gcongr)))

/-- Under the step-size restriction `B₁ Δt + √2 S₁ √Δt ≤ L_x` and `B₂ Δt + √2 S₂ √Δt ≤ L_y`,
each specularly reflected branch endpoint `(X_k^h, Y_k^h)` remains inside `g.closedOmega`. -/
theorem neumannBranch_mem_closedOmega (g : SpaceTimeGrid) (L : ParabolicOperator)
    {S₁ S₂ B₁ B₂ : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    {x y t : ℝ} (hxy : (x, y) ∈ g.closedOmega) (ht : t ∈ Icc (0 : ℝ) g.T)
    (hsmall₁ : B₁ * g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt ≤ g.Lx)
    (hsmall₂ : B₂ * g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt ≤ g.Ly) (k : Fin 4) :
    (neumannBranchX g L x y t k, neumannBranchY g L x y t k) ∈ g.closedOmega := by
  have hp : (x, y, t) ∈ g.spaceTimeBox := ⟨hxy.1, hxy.2, ht⟩
  have hadm := hL_adm (x, y, t) hp; have hbnd := hL_bnd (x, y, t) hp
  have hx_abs := abs_le.mp ((abs_neumannProposedX_sub_le g L hadm.1 hbnd.1 hbnd.2.2.1 k).trans
    hsmall₁)
  have hy_abs := abs_le.mp ((abs_neumannProposedY_sub_le g L hadm.2.1 hbnd.2.1 hbnd.2.2.2 k).trans
    hsmall₂)
  rw [SpaceTimeGrid.Lx_def] at hx_abs; rw [SpaceTimeGrid.Ly_def] at hy_abs
  exact ⟨reflectCoord_mem_Icc ⟨by linarith [hxy.1.1, hx_abs.1], by linarith [hxy.1.2, hx_abs.2]⟩,
    reflectCoord_mem_Icc ⟨by linarith [hxy.2.1, hy_abs.1], by linarith [hxy.2.2, hy_abs.2]⟩⟩

/-! ### 2. Algorithm 3: Reflective Scheme, Positivity, and `L^∞` Stability -/

/-- Clamps boundary indices `0 ↦ 1` and `M ↦ M - 1` into `{1, ..., M - 1}` when `2 ≤ M`. -/
def clampInteriorIdx (M : ℕ) (i : Fin (M + 1)) : Fin (M + 1) :=
  if (i : ℕ) = 0 then ⟨min 1 M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  else if (i : ℕ) = M then ⟨M - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  else i

/-- Definitional expansion of `clampInteriorIdx`. -/
theorem clampInteriorIdx_def (M : ℕ) (i : Fin (M + 1)) :
    clampInteriorIdx M i =
      if (i : ℕ) = 0 then ⟨min 1 M, Nat.lt_succ_of_le (min_le_right _ _)⟩
      else if (i : ℕ) = M then ⟨M - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
      else i :=
  rfl

/-- For `2 ≤ M`, the clamped index satisfies `1 ≤ clampInteriorIdx M i`. -/
theorem clampInteriorIdx_val_ge_one {M : ℕ} (hM : 2 ≤ M) (i : Fin (M + 1)) :
    1 ≤ (clampInteriorIdx M i : ℕ) := by
  by_cases h0 : (i : ℕ) = 0
  · simp [clampInteriorIdx, h0, min_eq_left (by omega : 1 ≤ M)]
  · by_cases hm : (i : ℕ) = M
    · have hM0 : (M = 0) = False := eq_false (by omega)
      simp [clampInteriorIdx, hm, hM0]; omega
    · simp [clampInteriorIdx, h0, hm]; omega

/-- For `2 ≤ M`, the clamped index satisfies `clampInteriorIdx M i < M`. -/
theorem clampInteriorIdx_val_lt {M : ℕ} (hM : 2 ≤ M) (i : Fin (M + 1)) :
    (clampInteriorIdx M i : ℕ) < M := by
  by_cases h0 : (i : ℕ) = 0
  · simp [clampInteriorIdx, h0, min_eq_left (by omega : 1 ≤ M)]; omega
  · by_cases hm : (i : ℕ) = M
    · have hM0 : (M = 0) = False := eq_false (by omega)
      simp [clampInteriorIdx, hm, hM0]; omega
    · simp [clampInteriorIdx, h0, hm]; have := i.isLt; omega

/-- On interior indices `1 ≤ i < M`, `clampInteriorIdx` acts as the identity. -/
theorem clampInteriorIdx_of_interior {M : ℕ} {i : Fin (M + 1)}
    (hi0 : 1 ≤ (i : ℕ)) (hi1 : (i : ℕ) < M) :
    clampInteriorIdx M i = i := by
  have h0 : ((i : ℕ) = 0) = False := eq_false (by omega)
  have h1 : ((i : ℕ) = M) = False := eq_false (by omega)
  simp only [clampInteriorIdx, h0, h1, ite_false]

/-- For `2 ≤ M`, `clampInteriorIdx M 0 = clampInteriorIdx M 1`. -/
theorem clampInteriorIdx_zero_eq_one {M : ℕ} (hM : 2 ≤ M) :
    clampInteriorIdx M 0 = clampInteriorIdx M 1 := by
  have h1val : ((1 : Fin (M + 1)) : ℕ) = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < M + 1)]
  rw [clampInteriorIdx_of_interior (M := M) (i := 1) (by omega) (by omega)]
  ext
  simp [clampInteriorIdx, min_eq_left (by omega : 1 ≤ M), Nat.mod_eq_of_lt (by omega : 1 < M + 1)]

/-- For `2 ≤ M`, `clampInteriorIdx M ⟨M, _⟩ = clampInteriorIdx M ⟨M - 1, _⟩`. -/
theorem clampInteriorIdx_top_eq_pred {M : ℕ} (hM : 2 ≤ M) :
    clampInteriorIdx M ⟨M, Nat.lt_succ_self M⟩ =
      clampInteriorIdx M ⟨M - 1, by omega⟩ := by
  rw [clampInteriorIdx_of_interior (M := M) (i := ⟨M - 1, by omega⟩)
    (by simp; omega) (by simp; omega)]
  ext
  have hM0 : (M = 0) = False := eq_false (by omega)
  simp [clampInteriorIdx, hM0]

/-- Four-branch reflective interior update evaluation at grid index `(i, j)`. -/
noncomputable def neumannInteriorEval (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  let x := g.xNode i
  let y := g.yNode j
  let t := g.tNode n
  (4 * (1 + L.r x y t * g.dt))⁻¹ *
    ∑ k : Fin 4, bilinearInterp g uNext (neumannBranchX g L x y t k) (neumannBranchY g L x y t k)

/-- Definitional expansion of `neumannInteriorEval`. -/
theorem neumannInteriorEval_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    neumannInteriorEval g L uNext n i j =
      (4 * (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * g.dt))⁻¹ *
        ∑ k : Fin 4, bilinearInterp g uNext
          (neumannBranchX g L (g.xNode i) (g.yNode j) (g.tNode n) k)
          (neumannBranchY g L (g.xNode i) (g.yNode j) (g.tNode n) k) :=
  rfl

/-- One backward step of the reflective Neumann scheme: evaluates `neumannInteriorEval` at clamped
interior coordinates `(clampInteriorIdx g.M₁ i, clampInteriorIdx g.M₂ j)` so all interior updates
and all four boundary-copy conditions (including corners) hold when `2 ≤ g.M₁, g.M₂`. -/
noncomputable def neumannStep (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  neumannInteriorEval g L uNext n (clampInteriorIdx g.M₁ i) (clampInteriorIdx g.M₂ j)

/-- Definitional expansion of `neumannStep`. -/
theorem neumannStep_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    neumannStep g L uNext n i j =
      neumannInteriorEval g L uNext n (clampInteriorIdx g.M₁ i) (clampInteriorIdx g.M₂ j) :=
  rfl

/-- Exact interior four-branch reflective update formula for `neumannStep`. -/
theorem neumannStep_interior (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    {i : Fin (g.M₁ + 1)} {j : Fin (g.M₂ + 1)}
    (hi0 : 1 ≤ (i : ℕ)) (hi1 : (i : ℕ) < g.M₁) (hj0 : 1 ≤ (j : ℕ)) (hj1 : (j : ℕ) < g.M₂) :
    neumannStep g L uNext n i j =
      (4 * (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * g.dt))⁻¹ *
        ∑ k : Fin 4, bilinearInterp g uNext
          (neumannBranchX g L (g.xNode i) (g.yNode j) (g.tNode n) k)
          (neumannBranchY g L (g.xNode i) (g.yNode j) (g.tNode n) k) := by
  rw [neumannStep_def, clampInteriorIdx_of_interior hi0 hi1,
    clampInteriorIdx_of_interior hj0 hj1, neumannInteriorEval_def]

/-- Left boundary copy `u 0 j = u 1 j` for all `j : Fin (g.M₂ + 1)` when `2 ≤ g.M₁`. -/
theorem neumannStep_left_edge (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ) (hM₁ : 2 ≤ g.M₁)
    (j : Fin (g.M₂ + 1)) :
    neumannStep g L uNext n 0 j = neumannStep g L uNext n 1 j := by
  simp only [neumannStep, clampInteriorIdx_zero_eq_one hM₁]

/-- Right boundary copy `u M₁ j = u (M₁ - 1) j` for all `j : Fin (g.M₂ + 1)` when `2 ≤ g.M₁`. -/
theorem neumannStep_right_edge (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ) (hM₁ : 2 ≤ g.M₁)
    (j : Fin (g.M₂ + 1)) :
    neumannStep g L uNext n ⟨g.M₁, Nat.lt_succ_self g.M₁⟩ j =
      neumannStep g L uNext n ⟨g.M₁ - 1, by omega⟩ j := by
  simp only [neumannStep, clampInteriorIdx_top_eq_pred hM₁]

/-- Bottom boundary copy `u i 0 = u i 1` for all `i : Fin (g.M₁ + 1)` when `2 ≤ g.M₂`. -/
theorem neumannStep_bottom_edge (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ) (hM₂ : 2 ≤ g.M₂)
    (i : Fin (g.M₁ + 1)) :
    neumannStep g L uNext n i 0 = neumannStep g L uNext n i 1 := by
  simp only [neumannStep, clampInteriorIdx_zero_eq_one hM₂]

/-- Top boundary copy `u i M₂ = u i (M₂ - 1)` for all `i : Fin (g.M₁ + 1)` when `2 ≤ g.M₂`. -/
theorem neumannStep_top_edge (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ) (hM₂ : 2 ≤ g.M₂)
    (i : Fin (g.M₁ + 1)) :
    neumannStep g L uNext n i ⟨g.M₂, Nat.lt_succ_self g.M₂⟩ =
      neumannStep g L uNext n i ⟨g.M₂ - 1, by omega⟩ := by
  simp only [neumannStep, clampInteriorIdx_top_eq_pred hM₂]

/-- Backward recursion auxiliary for the reflective Neumann scheme, indexed by `k = g.N - n`. -/
noncomputable def neumannSchemeRev (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) : ℕ → Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ
  | 0, i, j => phiInit (g.xNode i) (g.yNode j)
  | k + 1, i, j =>
      neumannStep g L (neumannSchemeRev g L phiInit k) (g.N - (k + 1)) i j

/-- Full multi-step reflective Neumann scheme `f_h^n` (`n = N, ..., 0`). -/
noncomputable def neumannScheme (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  neumannSchemeRev g L phiInit (g.N - n) i j

/-- Definitional expansion of `neumannScheme`. -/
theorem neumannScheme_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    neumannScheme g L phiInit n i j = neumannSchemeRev g L phiInit (g.N - n) i j :=
  rfl

/-- Terminal-time initialization `f_{h,i,j}^N = φ(x_i, y_j)`. -/
@[simp]
theorem neumannScheme_terminal (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    neumannScheme g L phiInit g.N i j = phiInit (g.xNode i) (g.yNode j) := by
  simp [neumannScheme, neumannSchemeRev]

/-- Single backward step relation for `neumannScheme` at `n < g.N`. -/
theorem neumannScheme_step (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) {n : ℕ} (hn : n < g.N) :
    neumannScheme g L phiInit n =
      neumannStep g L (neumannScheme g L phiInit (n + 1)) n := by
  ext i j
  have hsub : g.N - n = (g.N - (n + 1)) + 1 := by omega
  have hback : g.N - ((g.N - (n + 1)) + 1) = n := by omega
  simp only [neumannScheme, hsub, neumannSchemeRev, hback]; rfl

private lemma inv_four_one_add_r_dt_bounds {r dt : ℝ} (hr : 0 ≤ r) (hdt : 0 ≤ dt) :
    0 ≤ (4 * (1 + r * dt))⁻¹ ∧ (4 * (1 + r * dt))⁻¹ ≤ (1 / 4 : ℝ) := by
  have h1 : 1 ≤ 1 + r * dt := by nlinarith
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (by linarith)

/-- One-step positivity preservation for `neumannStep`. -/
theorem neumannStep_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox)
    {uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ} (hu : ∀ i j, 0 ≤ uNext i j)
    {n : ℕ} (hn : n ≤ g.N) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    0 ≤ neumannStep g L uNext n i j := by
  set ic := clampInteriorIdx g.M₁ i; set jc := clampInteriorIdx g.M₂ j
  have hbox : (g.xNode ic, g.yNode jc, g.tNode n) ∈ g.spaceTimeBox :=
    ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp ic.isLt),
      g.yNode_mem_Icc (Nat.lt_succ_iff.mp jc.isLt), g.tNode_mem_Icc hn⟩
  rw [neumannStep_def, neumannInteriorEval_def]
  exact mul_nonneg (inv_four_one_add_r_dt_bounds (hL _ hbox).2.2.2 g.dt_pos.le).1
    (Finset.sum_nonneg fun k _ ↦ bilinearInterp_nonneg g hu _ _)

/-- Global positivity preservation for `neumannScheme`. -/
theorem neumannScheme_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiInit : ℝ → ℝ → ℝ)
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → 0 ≤ phiInit x y) :
    ∀ n ≤ g.N, ∀ i j, 0 ≤ neumannScheme g L phiInit n i j := by
  have hrev : ∀ k ≤ g.N, ∀ i j, 0 ≤ neumannSchemeRev g L phiInit k i j := by
    intro k; induction k with
    | zero => exact fun _ i j ↦ hinit _ _ ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
        g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩
    | succ k ih => exact fun hk i j ↦
        neumannStep_nonneg g L hL (ih (by omega)) (by omega : g.N - (k + 1) ≤ g.N) i j
  exact fun n _ i j ↦ hrev (g.N - n) (Nat.sub_le _ _) i j

/-- One-step `L^∞` nonexpansivity for `neumannStep`: `‖u^n‖_∞ ≤ ‖u^{n+1}‖_∞`. -/
theorem neumannStep_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n ≤ g.N) :
    gridSupNorm g (neumannStep g L uNext n) ≤ gridSupNorm g uNext := by
  refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
  set ic := clampInteriorIdx g.M₁ i; set jc := clampInteriorIdx g.M₂ j
  have hbox : (g.xNode ic, g.yNode jc, g.tNode n) ∈ g.spaceTimeBox :=
    ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp ic.isLt),
      g.yNode_mem_Icc (Nat.lt_succ_iff.mp jc.isLt), g.tNode_mem_Icc hn⟩
  have hc := inv_four_one_add_r_dt_bounds (hL _ hbox).2.2.2 g.dt_pos.le
  rw [neumannStep_def, neumannInteriorEval_def, abs_mul, abs_of_nonneg hc.1]
  have hsum : |∑ k : Fin 4, bilinearInterp g uNext
      (neumannBranchX g L (g.xNode ic) (g.yNode jc) (g.tNode n) k)
      (neumannBranchY g L (g.xNode ic) (g.yNode jc) (g.tNode n) k)| ≤
      4 * gridSupNorm g uNext :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
      abs_bilinearInterp_le g uNext _ _).trans_eq (by simp))
  exact (mul_le_mul hc.2 hsum (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Unconditional global `L^∞` stability for `neumannScheme`:
`gridSupNorm g (neumannScheme g L phiInit n) ≤ B_term` for all `n ≤ g.N`. -/
theorem neumannScheme_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiInit : ℝ → ℝ → ℝ) {B_term : ℝ}
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → |phiInit x y| ≤ B_term) :
    ∀ n ≤ g.N, gridSupNorm g (neumannScheme g L phiInit n) ≤ B_term := by
  have hrev : ∀ k ≤ g.N, gridSupNorm g (neumannSchemeRev g L phiInit k) ≤ B_term := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦ gridSupNorm_le_of_forall g _ fun i j ↦ hinit _ _
        ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
          g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩
    | succ k ih =>
      exact fun hk ↦
        (neumannStep_sup_le g L hL _ (by omega : g.N - (k + 1) ≤ g.N)).trans (ih (by omega))
  exact fun n _ ↦ hrev (g.N - n) (Nat.sub_le _ _)

/-! ### 3. Homogeneous Neumann BC and Local Consistency (`O(Δt^{3/2})`) -/

/-- Homogeneous Neumann boundary condition `∂f / ∂n = 0` on `∂Ω × [0, T]`:
`∂_x f = 0` on `{x₀, xₘ₁} × [y₀, yₘ₂] × [0, T]` and
`∂_y f = 0` on `[x₀, xₘ₁] × {y₀, yₘ₂} × [0, T]`. -/
def IsHomogeneousNeumannBC (x₀ xₘ₁ y₀ yₘ₂ T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T,
    (∀ y ∈ Icc y₀ yₘ₂, partialX f x₀ y t = 0 ∧ partialX f xₘ₁ y t = 0) ∧
    (∀ x ∈ Icc x₀ xₘ₁, partialY f x y₀ t = 0 ∧ partialY f x yₘ₂ t = 0)

/-- Definitional expansion of `IsHomogeneousNeumannBC`. -/
theorem isHomogeneousNeumannBC_def (x₀ xₘ₁ y₀ yₘ₂ T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsHomogeneousNeumannBC x₀ xₘ₁ y₀ yₘ₂ T f ↔
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ y ∈ Icc y₀ yₘ₂, partialX f x₀ y t = 0 ∧ partialX f xₘ₁ y t = 0) ∧
        (∀ x ∈ Icc x₀ xₘ₁, partialY f x y₀ t = 0 ∧ partialY f x yₘ₂ t = 0) :=
  Iff.rfl

private lemma partialXY_left_eq_zero {x₀ xₘ₁ y₀ yₘ₂ T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf_bc : IsHomogeneousNeumannBC x₀ xₘ₁ y₀ yₘ₂ T f)
    {y t : ℝ} (hy : y ∈ Ioo y₀ yₘ₂) (ht : t ∈ Icc (0 : ℝ) T)
    (hf : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x₀, y, t)) :
    partialXY f x₀ y t = 0 := by
  rw [partialXY_eq_deriv_partialX (hf.of_le (by norm_num))]
  have hev : (fun v ↦ partialX f x₀ v t) =ᶠ[nhds y] 0 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun v hv ↦
      ((hf_bc t ht).1 v (Ioo_subset_Icc_self hv)).1
  rw [hev.deriv_eq]; simp

private lemma partialXY_right_eq_zero {x₀ xₘ₁ y₀ yₘ₂ T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf_bc : IsHomogeneousNeumannBC x₀ xₘ₁ y₀ yₘ₂ T f)
    {y t : ℝ} (hy : y ∈ Ioo y₀ yₘ₂) (ht : t ∈ Icc (0 : ℝ) T)
    (hf : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (xₘ₁, y, t)) :
    partialXY f xₘ₁ y t = 0 := by
  rw [partialXY_eq_deriv_partialX (hf.of_le (by norm_num))]
  have hev : (fun v ↦ partialX f xₘ₁ v t) =ᶠ[nhds y] 0 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun v hv ↦
      ((hf_bc t ht).1 v (Ioo_subset_Icc_self hv)).2
  rw [hev.deriv_eq]; simp

private lemma partialXY_bottom_eq_zero {x₀ xₘ₁ y₀ yₘ₂ T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf_bc : IsHomogeneousNeumannBC x₀ xₘ₁ y₀ yₘ₂ T f)
    {x t : ℝ} (hx : x ∈ Ioo x₀ xₘ₁) (ht : t ∈ Icc (0 : ℝ) T) :
    partialXY f x y₀ t = 0 := by
  rw [partialXY_def]
  have hev : (fun u ↦ partialY f u y₀ t) =ᶠ[nhds x] 0 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun u hu ↦
      ((hf_bc t ht).2 u (Ioo_subset_Icc_self hu)).1
  rw [hev.deriv_eq]; simp

private lemma partialXY_top_eq_zero {x₀ xₘ₁ y₀ yₘ₂ T : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf_bc : IsHomogeneousNeumannBC x₀ xₘ₁ y₀ yₘ₂ T f)
    {x t : ℝ} (hx : x ∈ Ioo x₀ xₘ₁) (ht : t ∈ Icc (0 : ℝ) T) :
    partialXY f x yₘ₂ t = 0 := by
  rw [partialXY_def]
  have hev : (fun u ↦ partialY f u yₘ₂ t) =ᶠ[nhds x] 0 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun u hu ↦
      ((hf_bc t ht).2 u (Ioo_subset_Icc_self hu)).2
  rw [hev.deriv_eq]; simp

private lemma abs_quadPolyX_boundary_sub_le (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ → ℝ} {M₃ Cx Cy : ℝ}
    (hM₃ : 0 ≤ M₃) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {x y t xb xStar v : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht : t ∈ Icc (0 : ℝ) g.T)
    (hxb : xb ∈ Icc g.x₀ g.xₘ₁) (hpx : partialX f xb y t = 0) (hpxy : partialXY f xb y t = 0)
    (hdx_b : |x - xb| ≤ Cx * Real.sqrt g.dt) (hxStar_b : |xb - xStar| ≤ Cx * Real.sqrt g.dt)
    (hv : |v| ≤ Cy * Real.sqrt g.dt) :
    |(2 * (xb - xStar)) *
        (partialX f x y t + (xb - x) * partialXX f x y t + v * partialXY f x y t)| ≤
      (2 * Cx * (M₃ / 2 * Cx ^ 2 + M₃ * Cx * Cy)) * (g.dt * Real.sqrt g.dt) := by
  have hsq_sq : Real.sqrt g.dt ^ 2 = g.dt := Real.sq_sqrt g.dt_pos.le
  have hsq_nn : 0 ≤ Real.sqrt g.dt := Real.sqrt_nonneg _
  have hy_icc : y ∈ Icc g.y₀ g.yₘ₂ := Ioo_subset_Icc_self hxy.2
  have hx_icc : x ∈ Icc g.x₀ g.xₘ₁ := Ioo_subset_Icc_self hxy.1
  have hlin := abs_partialX_sub_linear_le (f := f) (x₁ := x) (x₂ := xb) (y := y) (t := t)
    (fun s hs ↦ hf_smooth _ ⟨uIcc_subset_Icc hx_icc hxb hs, hy_icc, ht⟩)
    (fun s hs ↦ hb₃ _ ⟨uIcc_subset_Icc hx_icc hxb hs, hy_icc, ht⟩)
  rw [hpx, show 0 - (partialX f x y t + partialXX f x y t * (xb - x)) =
    -(partialX f x y t + (xb - x) * partialXX f x y t) by ring, abs_neg] at hlin
  have hsq_le : (xb - x) ^ 2 ≤ Cx ^ 2 * g.dt :=
    ((show (xb - x) ^ 2 = |x - xb| ^ 2 by rw [sq_abs]; ring).trans_le
      (pow_le_pow_left₀ (abs_nonneg _) hdx_b 2)).trans_eq (by rw [mul_pow, hsq_sq])
  have hpx_bnd : |partialX f x y t + (xb - x) * partialXX f x y t| ≤ M₃ / 2 * Cx ^ 2 * g.dt :=
    (hlin.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))).trans_eq (by ring)
  have hpb : (xb, y, t) ∈ g.spaceTimeBox := ⟨hxb, hy_icc, ht⟩
  have hp : (x, y, t) ∈ g.spaceTimeBox := ⟨hx_icc, hy_icc, ht⟩
  have hmv := abs_partialXY_sub_le_of_convex (convex_spaceTimeBox g) hf_smooth hb₃ hpb hp
  have hnorm : ‖(x, y, t) - (xb, y, t)‖ = |x - xb| := by
    rw [show (x, y, t) - (xb, y, t) = (x - xb, (0 : ℝ), (0 : ℝ)) by ext <;> simp, Prod.norm_def]
    simp
  rw [hpxy, sub_zero, hnorm] at hmv
  have hpxy_bnd : |v * partialXY f x y t| ≤ M₃ * Cx * Cy * g.dt := by
    rw [abs_mul]
    exact ((mul_le_mul hv (hmv.trans (by gcongr)) (abs_nonneg _) (by positivity)).trans_eq
      (show Cy * Real.sqrt g.dt * (M₃ * (Cx * Real.sqrt g.dt)) =
        M₃ * Cx * Cy * Real.sqrt g.dt ^ 2 by ring)).trans_eq (by rw [hsq_sq])
  have hsum : |partialX f x y t + (xb - x) * partialXX f x y t + v * partialXY f x y t| ≤
      (M₃ / 2 * Cx ^ 2 + M₃ * Cx * Cy) * g.dt :=
    (abs_add_le _ _).trans ((add_le_add hpx_bnd hpxy_bnd).trans_eq (by ring))
  have hdiff_bnd : |2 * (xb - xStar)| ≤ 2 * Cx * Real.sqrt g.dt := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  rw [abs_mul]
  exact (mul_le_mul hdiff_bnd hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_quadPolyX_sub_le (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ → ℝ} {M₃ Cx Cy : ℝ}
    (hM₃ : 0 ≤ M₃) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_bc : IsHomogeneousNeumannBC g.x₀ g.xₘ₁ g.y₀ g.yₘ₂ g.T f)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {x y t xStar v : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht : t ∈ Icc (0 : ℝ) g.T)
    (hxStar : |xStar - x| ≤ Cx * Real.sqrt g.dt) (hv : |v| ≤ Cy * Real.sqrt g.dt) :
    |(reflectCoord g.x₀ g.xₘ₁ xStar - x - (xStar - x)) *
        (partialX f x y t +
          ((reflectCoord g.x₀ g.xₘ₁ xStar - x + (xStar - x)) / 2) * partialXX f x y t +
          v * partialXY f x y t)| ≤
      (2 * Cx * (M₃ / 2 * Cx ^ 2 + M₃ * Cx * Cy)) * (g.dt * Real.sqrt g.dt) := by
  have hy_icc : y ∈ Icc g.y₀ g.yₘ₂ := Ioo_subset_Icc_self hxy.2
  have hxStar_abs := abs_le.mp hxStar
  by_cases hlt : xStar < g.x₀
  · have href : reflectCoord g.x₀ g.xₘ₁ xStar = 2 * g.x₀ - xStar := by simp [reflectCoord, hlt]
    rw [show reflectCoord g.x₀ g.xₘ₁ xStar - x - (xStar - x) = 2 * (g.x₀ - xStar) by
        rw [href]; ring,
      show (reflectCoord g.x₀ g.xₘ₁ xStar - x + (xStar - x)) / 2 = g.x₀ - x by rw [href]; ring]
    exact abs_quadPolyX_boundary_sub_le g hM₃ hCx hCy hf_smooth hb₃ hxy ht ⟨le_rfl, g.hx.le⟩
      ((hf_bc t ht).1 y hy_icc).1
      (partialXY_left_eq_zero hf_bc hxy.2 ht (hf_smooth _ ⟨⟨le_rfl, g.hx.le⟩, hy_icc, ht⟩))
      (by rw [abs_of_pos (sub_pos.mpr hxy.1.1)]; linarith)
      (by rw [abs_of_pos (sub_pos.mpr hlt)]; linarith [hxy.1.1]) hv
  · by_cases hgt : g.xₘ₁ < xStar
    · have href : reflectCoord g.x₀ g.xₘ₁ xStar = 2 * g.xₘ₁ - xStar := by
        simp [reflectCoord, hlt, hgt]
      rw [show reflectCoord g.x₀ g.xₘ₁ xStar - x - (xStar - x) = 2 * (g.xₘ₁ - xStar) by
          rw [href]; ring,
        show (reflectCoord g.x₀ g.xₘ₁ xStar - x + (xStar - x)) / 2 = g.xₘ₁ - x by
          rw [href]; ring]
      exact abs_quadPolyX_boundary_sub_le g hM₃ hCx hCy hf_smooth hb₃ hxy ht ⟨g.hx.le, le_rfl⟩
        ((hf_bc t ht).1 y hy_icc).2
        (partialXY_right_eq_zero hf_bc hxy.2 ht (hf_smooth _ ⟨⟨g.hx.le, le_rfl⟩, hy_icc, ht⟩))
        (by rw [abs_of_neg (sub_neg.mpr hxy.1.2)]; linarith)
        (by rw [abs_of_neg (sub_neg.mpr hgt)]; linarith [hxy.1.2]) hv
    · rw [reflectCoord_eq_self ⟨not_lt.mp hlt, not_lt.mp hgt⟩, sub_self, zero_mul, abs_zero]
      have hdt_nn : 0 ≤ g.dt := g.dt_pos.le; positivity

private lemma abs_quadPolyY_boundary_sub_le (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ → ℝ} {M₃ Cx Cy : ℝ}
    (hM₃ : 0 ≤ M₃) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {x y t yb yStar u : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht : t ∈ Icc (0 : ℝ) g.T)
    (hyb : yb ∈ Icc g.y₀ g.yₘ₂) (hpy : partialY f x yb t = 0) (hpxy : partialXY f x yb t = 0)
    (hdy_b : |y - yb| ≤ Cy * Real.sqrt g.dt) (hyStar_b : |yb - yStar| ≤ Cy * Real.sqrt g.dt)
    (hu : |u| ≤ Cx * Real.sqrt g.dt) :
    |(2 * (yb - yStar)) *
        (partialY f x y t + (yb - y) * partialYY f x y t + u * partialXY f x y t)| ≤
      (2 * Cy * (M₃ / 2 * Cy ^ 2 + M₃ * Cx * Cy)) * (g.dt * Real.sqrt g.dt) := by
  have hsq_sq : Real.sqrt g.dt ^ 2 = g.dt := Real.sq_sqrt g.dt_pos.le
  have hsq_nn : 0 ≤ Real.sqrt g.dt := Real.sqrt_nonneg _
  have hy_icc : y ∈ Icc g.y₀ g.yₘ₂ := Ioo_subset_Icc_self hxy.2
  have hx_icc : x ∈ Icc g.x₀ g.xₘ₁ := Ioo_subset_Icc_self hxy.1
  have hlin := abs_partialY_sub_linear_le (f := f) (x := x) (y₁ := y) (y₂ := yb) (t := t)
    (fun s hs ↦ hf_smooth _ ⟨hx_icc, uIcc_subset_Icc hy_icc hyb hs, ht⟩)
    (fun s hs ↦ hb₃ _ ⟨hx_icc, uIcc_subset_Icc hy_icc hyb hs, ht⟩)
  rw [hpy, show 0 - (partialY f x y t + partialYY f x y t * (yb - y)) =
    -(partialY f x y t + (yb - y) * partialYY f x y t) by ring, abs_neg] at hlin
  have hsq_le : (yb - y) ^ 2 ≤ Cy ^ 2 * g.dt :=
    ((show (yb - y) ^ 2 = |y - yb| ^ 2 by rw [sq_abs]; ring).trans_le
      (pow_le_pow_left₀ (abs_nonneg _) hdy_b 2)).trans_eq (by rw [mul_pow, hsq_sq])
  have hpy_bnd : |partialY f x y t + (yb - y) * partialYY f x y t| ≤ M₃ / 2 * Cy ^ 2 * g.dt :=
    (hlin.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))).trans_eq (by ring)
  have hpb : (x, yb, t) ∈ g.spaceTimeBox := ⟨hx_icc, hyb, ht⟩
  have hp : (x, y, t) ∈ g.spaceTimeBox := ⟨hx_icc, hy_icc, ht⟩
  have hmv := abs_partialXY_sub_le_of_convex (convex_spaceTimeBox g) hf_smooth hb₃ hpb hp
  have hnorm : ‖(x, y, t) - (x, yb, t)‖ = |y - yb| := by
    rw [show (x, y, t) - (x, yb, t) = ((0 : ℝ), y - yb, (0 : ℝ)) by ext <;> simp, Prod.norm_def]
    simp
  rw [hpxy, sub_zero, hnorm] at hmv
  have hpxy_bnd : |u * partialXY f x y t| ≤ M₃ * Cx * Cy * g.dt := by
    rw [abs_mul]
    exact ((mul_le_mul hu (hmv.trans (by gcongr)) (abs_nonneg _) (by positivity)).trans_eq
      (show Cx * Real.sqrt g.dt * (M₃ * (Cy * Real.sqrt g.dt)) =
        M₃ * Cx * Cy * Real.sqrt g.dt ^ 2 by ring)).trans_eq (by rw [hsq_sq])
  have hsum : |partialY f x y t + (yb - y) * partialYY f x y t + u * partialXY f x y t| ≤
      (M₃ / 2 * Cy ^ 2 + M₃ * Cx * Cy) * g.dt :=
    (abs_add_le _ _).trans ((add_le_add hpy_bnd hpxy_bnd).trans_eq (by ring))
  have hdiff_bnd : |2 * (yb - yStar)| ≤ 2 * Cy * Real.sqrt g.dt := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  rw [abs_mul]; exact (mul_le_mul hdiff_bnd hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_quadPolyY_sub_le (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ → ℝ} {M₃ Cx Cy : ℝ}
    (hM₃ : 0 ≤ M₃) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_bc : IsHomogeneousNeumannBC g.x₀ g.xₘ₁ g.y₀ g.yₘ₂ g.T f)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    {x y t yStar u : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht : t ∈ Icc (0 : ℝ) g.T)
    (hyStar : |yStar - y| ≤ Cy * Real.sqrt g.dt) (hu : |u| ≤ Cx * Real.sqrt g.dt) :
    |(reflectCoord g.y₀ g.yₘ₂ yStar - y - (yStar - y)) *
        (partialY f x y t +
          ((reflectCoord g.y₀ g.yₘ₂ yStar - y + (yStar - y)) / 2) * partialYY f x y t +
          u * partialXY f x y t)| ≤
      (2 * Cy * (M₃ / 2 * Cy ^ 2 + M₃ * Cx * Cy)) * (g.dt * Real.sqrt g.dt) := by
  have hx_icc : x ∈ Icc g.x₀ g.xₘ₁ := Ioo_subset_Icc_self hxy.1
  have hyStar_abs := abs_le.mp hyStar
  by_cases hlt : yStar < g.y₀
  · have href : reflectCoord g.y₀ g.yₘ₂ yStar = 2 * g.y₀ - yStar := by simp [reflectCoord, hlt]
    rw [show reflectCoord g.y₀ g.yₘ₂ yStar - y - (yStar - y) = 2 * (g.y₀ - yStar) by
        rw [href]; ring,
      show (reflectCoord g.y₀ g.yₘ₂ yStar - y + (yStar - y)) / 2 = g.y₀ - y by rw [href]; ring]
    exact abs_quadPolyY_boundary_sub_le g hM₃ hCx hCy hf_smooth hb₃ hxy ht ⟨le_rfl, g.hy.le⟩
      ((hf_bc t ht).2 x hx_icc).1 (partialXY_bottom_eq_zero hf_bc hxy.1 ht)
      (by rw [abs_of_pos (sub_pos.mpr hxy.2.1)]; linarith)
      (by rw [abs_of_pos (sub_pos.mpr hlt)]; linarith [hxy.2.1]) hu
  · by_cases hgt : g.yₘ₂ < yStar
    · have href : reflectCoord g.y₀ g.yₘ₂ yStar = 2 * g.yₘ₂ - yStar := by
        simp [reflectCoord, hlt, hgt]
      rw [show reflectCoord g.y₀ g.yₘ₂ yStar - y - (yStar - y) = 2 * (g.yₘ₂ - yStar) by
          rw [href]; ring,
        show (reflectCoord g.y₀ g.yₘ₂ yStar - y + (yStar - y)) / 2 = g.yₘ₂ - y by
          rw [href]; ring]
      exact abs_quadPolyY_boundary_sub_le g hM₃ hCx hCy hf_smooth hb₃ hxy ht ⟨g.hy.le, le_rfl⟩
        ((hf_bc t ht).2 x hx_icc).2 (partialXY_top_eq_zero hf_bc hxy.1 ht)
        (by rw [abs_of_neg (sub_neg.mpr hxy.2.2)]; linarith)
        (by rw [abs_of_neg (sub_neg.mpr hgt)]; linarith [hxy.2.2]) hu
    · rw [reflectCoord_eq_self ⟨not_lt.mp hlt, not_lt.mp hgt⟩, sub_self, zero_mul, abs_zero]
      have hdt_nn : 0 ≤ g.dt := g.dt_pos.le; positivity

/-- Pointwise reflective quadrature operator `I₁ + f(x, y, t)` evaluated on `f`. -/
noncomputable def neumannPointwiseQuadrature (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (4 * (1 + L.r x y t * g.dt))⁻¹ *
    ∑ k : Fin 4, f (neumannBranchX g L x y t k) (neumannBranchY g L x y t k) (t + g.dt)

/-- Definitional expansion of `neumannPointwiseQuadrature`. -/
theorem neumannPointwiseQuadrature_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    neumannPointwiseQuadrature g L f x y t =
      (4 * (1 + L.r x y t * g.dt))⁻¹ *
        ∑ k : Fin 4, f (neumannBranchX g L x y t k) (neumannBranchY g L x y t k) (t + g.dt) :=
  rfl

/-- Explicit constant in the `O(Δt^{3/2})` local reflective quadrature estimate. -/
noncomputable def neumannQuadConst (M₂ M₃ S₁ S₂ B₁ B₂ T : ℝ) : ℝ :=
  let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
  let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
  let Cmax := max (max Cx Cy) (Real.sqrt T)
  2 * Cx * (M₃ / 2 * Cx ^ 2 + M₃ * Cx * Cy) +
    2 * Cy * (M₃ / 2 * Cy ^ 2 + M₃ * Cx * Cy) +
    M₂ * ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt T / 2) +
      (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt T) +
      (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt T / 2)) +
    (M₂ * (Real.sqrt T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3)

/-- Definitional expansion of `neumannQuadConst`. -/
theorem neumannQuadConst_def (M₂ M₃ S₁ S₂ B₁ B₂ T : ℝ) :
    neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ T =
      let Cx := B₁ * Real.sqrt T + Real.sqrt 2 * S₁
      let Cy := B₂ * Real.sqrt T + Real.sqrt 2 * S₂
      let Cmax := max (max Cx Cy) (Real.sqrt T)
      2 * Cx * (M₃ / 2 * Cx ^ 2 + M₃ * Cx * Cy) +
        2 * Cy * (M₃ / 2 * Cy ^ 2 + M₃ * Cx * Cy) +
        M₂ * ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt T / 2) +
          (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt T) +
          (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt T / 2)) +
        (M₂ * (Real.sqrt T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3) :=
  rfl

private lemma neumannQuadConst_nonneg {M₂ M₃ S₁ S₂ B₁ B₂ T : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    0 ≤ neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ T := by
  rw [neumannQuadConst_def]; dsimp only
  have hsqT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  positivity

private lemma neumann_mainTerm_sum_eq_zero (g : SpaceTimeGrid) (L : ParabolicOperator)
    {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ} (hρ : L.ρ x y t ∈ Icc (-1 : ℝ) 1)
    (hpde : parabolicDifferentialOp L f x y t = 0) :
    ∑ k : Fin 4, (g.dt * partialT f x y t +
        (L.b₁ x y t * g.dt + branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k) * partialX f x y t +
        (L.b₂ x y t * g.dt + branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k) * partialY f x y t +
        branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k ^ 2 / 2 * partialXX f x y t +
        branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k *
          branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k * partialXY f x y t +
        branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k ^ 2 / 2 * partialYY f x y t -
        L.r x y t * g.dt * f x y t) = 0 := by
  have hdt := g.dt_pos.le
  have hx : ∑ k : Fin 4, (L.b₁ x y t * g.dt +
      branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k) * partialX f x y t =
      4 * g.dt * L.b₁ x y t * partialX f x y t := by
    simp_rw [show ∀ k, (L.b₁ x y t * g.dt + branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k) *
      partialX f x y t = L.b₁ x y t * g.dt * partialX f x y t +
      branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k * partialX f x y t from fun k ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_branchDispX, zero_mul, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hy : ∑ k : Fin 4, (L.b₂ x y t * g.dt +
      branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k) * partialY f x y t =
      4 * g.dt * L.b₂ x y t * partialY f x y t := by
    simp_rw [show ∀ k, (L.b₂ x y t * g.dt + branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k) *
      partialY f x y t = L.b₂ x y t * g.dt * partialY f x y t +
      branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k * partialY f x y t from fun k ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_branchDispY, zero_mul, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hxx : ∑ k : Fin 4, branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k ^ 2 / 2 *
      partialXX f x y t = 4 * g.dt * (L.σ₁ x y t ^ 2 / 2 * partialXX f x y t) := by
    simp_rw [show ∀ k, branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k ^ 2 / 2 * partialXX f x y t =
      branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k ^ 2 * (partialXX f x y t / 2) from
        fun k ↦ by ring,
      ← Finset.sum_mul, sum_branchDispX_sq (L.σ₁ x y t) (L.ρ x y t) hdt]; ring
  have hxy : ∑ k : Fin 4, branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k *
      branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k * partialXY f x y t =
      4 * g.dt * (L.ρ x y t * L.σ₁ x y t * L.σ₂ x y t * partialXY f x y t) := by
    rw [← Finset.sum_mul, sum_branchDispX_mul_branchDispY _ _ hρ hdt]; ring
  have hyy : ∑ k : Fin 4, branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k ^ 2 / 2 *
      partialYY f x y t = 4 * g.dt * (L.σ₂ x y t ^ 2 / 2 * partialYY f x y t) := by
    simp_rw [show ∀ k, branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k ^ 2 / 2 * partialYY f x y t =
      branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k ^ 2 * (partialYY f x y t / 2) from
        fun k ↦ by ring,
      ← Finset.sum_mul, sum_branchDispY_sq (L.σ₂ x y t) (L.ρ x y t) hdt]; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hx, hy, hxx, hxy, hyy]
  rw [parabolicDifferentialOp_def] at hpde
  exact (show _ = 4 * g.dt * (partialT f x y t + L.σ₁ x y t ^ 2 / 2 * partialXX f x y t +
    L.ρ x y t * L.σ₁ x y t * L.σ₂ x y t * partialXY f x y t +
    L.σ₂ x y t ^ 2 / 2 * partialYY f x y t + L.b₁ x y t * partialX f x y t +
    L.b₂ x y t * partialY f x y t - L.r x y t * f x y t) by ring).trans (by rw [hpde, mul_zero])

/-- Local `O(Δt^{3/2})` quadrature consistency estimate (`|I₁| ≤ C Δt^{3/2}`) at any interior
point `(x, y) ∈ g.rectOmega` and time `t ≥ 0` with `t + g.dt ≤ g.T`, accounting for unreflected,
single-reflection, and corner-reflection branch configurations. -/
theorem neumannQuadrature_sub_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ S₁ S₂ B₁ B₂ : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hf_bc : IsHomogeneousNeumannBC g.x₀ g.xₘ₁ g.y₀ g.yₘ₂ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hsmall₁ : B₁ * g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt ≤ g.Lx)
    (hsmall₂ : B₂ * g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt ≤ g.Ly)
    {x y t : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T) :
    |neumannPointwiseQuadrature g L f x y t - f x y t| ≤
      neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * g.dt ^ ((3 : ℝ) / 2) := by
  have hdt_pos : 0 < g.dt := g.dt_pos
  have hdt_sqrt : g.dt ≤ Real.sqrt g.T * Real.sqrt g.dt :=
    ((Real.mul_self_sqrt hdt_pos.le).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt g.dt_le_T) (Real.sqrt_nonneg _)))
  have hdt2_32 : g.dt ^ 2 ≤ Real.sqrt g.T * (g.dt * Real.sqrt g.dt) :=
    ((show g.dt ^ 2 = g.dt * g.dt by ring).trans_le
      (mul_le_mul_of_nonneg_left hdt_sqrt hdt_pos.le)).trans_eq (by ring)
  have hxy_cl : (x, y) ∈ g.closedOmega := g.rectOmega_subset_closedOmega hxy
  have ht_icc : t ∈ Icc (0 : ℝ) g.T := ⟨ht0, by linarith⟩
  have hp0 : (x, y, t) ∈ g.spaceTimeBox := ⟨hxy_cl.1, hxy_cl.2, ht_icc⟩
  have hadm := hL_adm (x, y, t) hp0; have hbnd := hL_bnd (x, y, t) hp0
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp0)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hb₃ _ hp0)
  have hS₁ : 0 ≤ S₁ := hadm.1.trans hbnd.1; have hS₂ : 0 ≤ S₂ := hadm.2.1.trans hbnd.2.1
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hbnd.2.2.1
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans hbnd.2.2.2
  set Cx := B₁ * Real.sqrt g.T + Real.sqrt 2 * S₁
  set Cy := B₂ * Real.sqrt g.T + Real.sqrt 2 * S₂
  set Cmax := max (max Cx Cy) (Real.sqrt g.T)
  have hCx : 0 ≤ Cx := by positivity
  have hCy : 0 ≤ Cy := by positivity
  set dX := fun k ↦ branchDispX (L.σ₁ x y t) (L.ρ x y t) g.dt k
  set dY := fun k ↦ branchDispY (L.σ₂ x y t) (L.ρ x y t) g.dt k
  set dxStar := fun k ↦ neumannProposedX g L x y t k - x
  set dyStar := fun k ↦ neumannProposedY g L x y t k - y
  set dxRef := fun k ↦ neumannBranchX g L x y t k - x
  set dyRef := fun k ↦ neumannBranchY g L x y t k - y
  have hdxStar_eq : ∀ k, dxStar k = L.b₁ x y t * g.dt + dX k := fun k ↦ by
    simp [dxStar, neumannProposedX, branchX_def, dX]; ring
  have hdyStar_eq : ∀ k, dyStar k = L.b₂ x y t * g.dt + dY k := fun k ↦ by
    simp [dyStar, neumannProposedY, branchY_def, dY]; ring
  have hdX_bnd : ∀ k, |dX k| ≤ Real.sqrt 2 * S₁ * Real.sqrt g.dt := fun k ↦ by
    have h := abs_branchDispX_le (L.σ₁ x y t) (L.ρ x y t) g.dt k
    rw [abs_of_nonneg hadm.1] at h; exact h.trans (by gcongr; exact hbnd.1)
  have hdY_bnd : ∀ k, |dY k| ≤ Real.sqrt 2 * S₂ * Real.sqrt g.dt := fun k ↦ by
    have h := abs_branchDispY_le (L.σ₂ x y t) (L.ρ x y t) g.dt k
    rw [abs_of_nonneg hadm.2.1] at h; exact h.trans (by gcongr; exact hbnd.2.1)
  have hdxStar_bnd : ∀ k, |dxStar k| ≤ Cx * Real.sqrt g.dt := fun k ↦ by
    rw [hdxStar_eq k]
    have h1 : |L.b₁ x y t * g.dt| ≤ B₁ * (Real.sqrt g.T * Real.sqrt g.dt) := by
      rw [abs_mul, abs_of_nonneg hdt_pos.le]; exact mul_le_mul hbnd.2.2.1 hdt_sqrt hdt_pos.le hB₁
    exact ((abs_add_le _ _).trans (add_le_add h1 (hdX_bnd k))).trans_eq (by simp only [Cx]; ring)
  have hdyStar_bnd : ∀ k, |dyStar k| ≤ Cy * Real.sqrt g.dt := fun k ↦ by
    rw [hdyStar_eq k]
    have h1 : |L.b₂ x y t * g.dt| ≤ B₂ * (Real.sqrt g.T * Real.sqrt g.dt) := by
      rw [abs_mul, abs_of_nonneg hdt_pos.le]; exact mul_le_mul hbnd.2.2.2 hdt_sqrt hdt_pos.le hB₂
    exact ((abs_add_le _ _).trans (add_le_add h1 (hdY_bnd k))).trans_eq (by simp only [Cy]; ring)
  have hdxRef_bnd : ∀ k, |dxRef k| ≤ Cx * Real.sqrt g.dt := fun k ↦
    (abs_reflectCoord_sub_le hxy_cl.1).trans (hdxStar_bnd k)
  have hdyRef_bnd : ∀ k, |dyRef k| ≤ Cy * Real.sqrt g.dt := fun k ↦
    (abs_reflectCoord_sub_le hxy_cl.2).trans (hdyStar_bnd k)
  let P : ℝ → ℝ → ℝ := fun u v ↦
    f x y t + g.dt * partialT f x y t + u * partialX f x y t + v * partialY f x y t +
      u ^ 2 / 2 * partialXX f x y t + u * v * partialXY f x y t +
      v ^ 2 / 2 * partialYY f x y t
  let fk : Fin 4 → ℝ := fun k ↦
    f (neumannBranchX g L x y t k) (neumannBranchY g L x y t k) (t + g.dt)
  let remTaylor : Fin 4 → ℝ := fun k ↦ fk k - P (dxRef k) (dyRef k)
  let refX : Fin 4 → ℝ := fun k ↦ P (dxRef k) (dyRef k) - P (dxStar k) (dyRef k)
  let refY : Fin 4 → ℝ := fun k ↦ P (dxStar k) (dyRef k) - P (dxStar k) (dyStar k)
  let extraTerm : Fin 4 → ℝ := fun k ↦
    ((dxStar k ^ 2 - dX k ^ 2) / 2) * partialXX f x y t +
      (dxStar k * dyStar k - dX k * dY k) * partialXY f x y t +
      ((dyStar k ^ 2 - dY k ^ 2) / 2) * partialYY f x y t
  let mainTerm : Fin 4 → ℝ := fun k ↦
    g.dt * partialT f x y t + (L.b₁ x y t * g.dt + dX k) * partialX f x y t +
      (L.b₂ x y t * g.dt + dY k) * partialY f x y t + dX k ^ 2 / 2 * partialXX f x y t +
      dX k * dY k * partialXY f x y t + dY k ^ 2 / 2 * partialYY f x y t -
      L.r x y t * g.dt * f x y t
  have hsum_main : ∑ k : Fin 4, mainTerm k = 0 :=
    neumann_mainTerm_sum_eq_zero g L hadm.2.2.1 (hf_pde x y t hxy ⟨ht0, by linarith⟩)
  have hf_p_xx : |partialXX f x y t| ≤ M₂ :=
    abs_partialXX_le ((hf_smooth _ hp0).of_le (by norm_num)) (hb₂ _ hp0)
  have hf_p_xy : |partialXY f x y t| ≤ M₂ :=
    abs_partialXY_le ((hf_smooth _ hp0).of_le (by norm_num)) (hb₂ _ hp0)
  have hf_p_yy : |partialYY f x y t| ≤ M₂ :=
    abs_partialYY_le ((hf_smooth _ hp0).of_le (by norm_num)) (hb₂ _ hp0)
  have hrefX_bnd : ∀ k, |refX k| ≤
      2 * Cx * (M₃ / 2 * Cx ^ 2 + M₃ * Cx * Cy) * (g.dt * Real.sqrt g.dt) := fun k ↦ by
    rw [show refX k = (dxRef k - dxStar k) * (partialX f x y t +
        ((dxRef k + dxStar k) / 2) * partialXX f x y t + dyRef k * partialXY f x y t) by
      simp only [refX, P]; ring]
    exact abs_quadPolyX_sub_le g hM₃ hCx hCy hf_smooth hf_bc hb₃ hxy ht_icc
      (hdxStar_bnd k) (hdyRef_bnd k)
  have hrefY_bnd : ∀ k, |refY k| ≤
      2 * Cy * (M₃ / 2 * Cy ^ 2 + M₃ * Cx * Cy) * (g.dt * Real.sqrt g.dt) := fun k ↦ by
    rw [show refY k = (dyRef k - dyStar k) * (partialY f x y t +
        ((dyRef k + dyStar k) / 2) * partialYY f x y t + dxStar k * partialXY f x y t) by
      simp only [refY, P]; ring]
    exact abs_quadPolyY_sub_le g hM₃ hCx hCy hf_smooth hf_bc hb₃ hxy ht_icc
      (hdyStar_bnd k) (hdxStar_bnd k)
  have hextra_bnd : ∀ k, |extraTerm k| ≤
      M₂ * ((B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) +
            (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) +
            (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2)) * (g.dt * Real.sqrt g.dt) := by
    intro k
    have hτdX : g.dt * |dX k| ≤ Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt) :=
      (mul_le_mul_of_nonneg_left (hdX_bnd k) hdt_pos.le).trans_eq (by ring)
    have hτdY : g.dt * |dY k| ≤ Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt) :=
      (mul_le_mul_of_nonneg_left (hdY_bnd k) hdt_pos.le).trans_eq (by ring)
    have h2pos : (0 : ℝ) ≤ 2 := by norm_num
    have h1 : |(dxStar k ^ 2 - dX k ^ 2) / 2| ≤
        (B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) := by
      rw [show (dxStar k ^ 2 - dX k ^ 2) / 2 =
        L.b₁ x y t * g.dt * dX k + L.b₁ x y t ^ 2 * g.dt ^ 2 / 2 by rw [hdxStar_eq k]; ring]
      have h := abs_add_le (L.b₁ x y t * g.dt * dX k) (L.b₁ x y t ^ 2 * g.dt ^ 2 / 2)
      simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg hdt_pos.le, abs_of_nonneg h2pos,
        abs_of_nonneg (sq_nonneg g.dt)] at h
      calc _ ≤ |L.b₁ x y t| * (g.dt * |dX k|) + |L.b₁ x y t| ^ 2 * g.dt ^ 2 / 2 := by linarith [h]
        _ ≤ B₁ * (Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt)) +
              B₁ ^ 2 * (Real.sqrt g.T * (g.dt * Real.sqrt g.dt)) / 2 := by
            gcongr <;> exact hbnd.2.2.1
        _ = _ := by ring
    have h2 : |dxStar k * dyStar k - dX k * dY k| ≤
        (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) *
          (g.dt * Real.sqrt g.dt) := by
      rw [show dxStar k * dyStar k - dX k * dY k =
        L.b₁ x y t * g.dt * dY k + L.b₂ x y t * g.dt * dX k +
          L.b₁ x y t * L.b₂ x y t * g.dt ^ 2 by rw [hdxStar_eq k, hdyStar_eq k]; ring]
      have h := (abs_add_le (L.b₁ x y t * g.dt * dY k + L.b₂ x y t * g.dt * dX k)
        (L.b₁ x y t * L.b₂ x y t * g.dt ^ 2)).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_of_nonneg hdt_pos.le, abs_of_nonneg (sq_nonneg g.dt)] at h
      calc _ ≤ |L.b₁ x y t| * (g.dt * |dY k|) + |L.b₂ x y t| * (g.dt * |dX k|) +
            |L.b₁ x y t| * (|L.b₂ x y t| * g.dt ^ 2) := by linarith [h]
        _ ≤ B₁ * (Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt)) +
              B₂ * (Real.sqrt 2 * S₁ * (g.dt * Real.sqrt g.dt)) +
              B₁ * (B₂ * (Real.sqrt g.T * (g.dt * Real.sqrt g.dt))) := by
            gcongr <;> first | exact hbnd.2.2.1 | exact hbnd.2.2.2
        _ = _ := by ring
    have h3 : |(dyStar k ^ 2 - dY k ^ 2) / 2| ≤
        (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) := by
      rw [show (dyStar k ^ 2 - dY k ^ 2) / 2 =
        L.b₂ x y t * g.dt * dY k + L.b₂ x y t ^ 2 * g.dt ^ 2 / 2 by rw [hdyStar_eq k]; ring]
      have h := abs_add_le (L.b₂ x y t * g.dt * dY k) (L.b₂ x y t ^ 2 * g.dt ^ 2 / 2)
      simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg hdt_pos.le, abs_of_nonneg h2pos,
        abs_of_nonneg (sq_nonneg g.dt)] at h
      calc _ ≤ |L.b₂ x y t| * (g.dt * |dY k|) + |L.b₂ x y t| ^ 2 * g.dt ^ 2 / 2 := by linarith [h]
        _ ≤ B₂ * (Real.sqrt 2 * S₂ * (g.dt * Real.sqrt g.dt)) +
              B₂ ^ 2 * (Real.sqrt g.T * (g.dt * Real.sqrt g.dt)) / 2 := by
            gcongr <;> exact hbnd.2.2.2
        _ = _ := by ring
    have h := (abs_add_le ((dxStar k ^ 2 - dX k ^ 2) / 2 * partialXX f x y t +
      (dxStar k * dyStar k - dX k * dY k) * partialXY f x y t)
      ((dyStar k ^ 2 - dY k ^ 2) / 2 * partialYY f x y t)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul] at h
    calc |extraTerm k| ≤ |(dxStar k ^ 2 - dX k ^ 2) / 2| * |partialXX f x y t| +
          |dxStar k * dyStar k - dX k * dY k| * |partialXY f x y t| +
          |(dyStar k ^ 2 - dY k ^ 2) / 2| * |partialYY f x y t| := h
      _ ≤ (B₁ * Real.sqrt 2 * S₁ + B₁ ^ 2 * Real.sqrt g.T / 2) * (g.dt * Real.sqrt g.dt) * M₂ +
            (B₁ * Real.sqrt 2 * S₂ + B₂ * Real.sqrt 2 * S₁ + B₁ * B₂ * Real.sqrt g.T) *
              (g.dt * Real.sqrt g.dt) * M₂ +
            (B₂ * Real.sqrt 2 * S₂ + B₂ ^ 2 * Real.sqrt g.T / 2) *
              (g.dt * Real.sqrt g.dt) * M₂ := by
          gcongr
      _ = _ := by ring
  have hrem_bnd : ∀ k, |remTaylor k| ≤
      (M₂ * (Real.sqrt g.T / 2 + Cx + Cy) + M₃ / 6 * Cmax ^ 3) * (g.dt * Real.sqrt g.dt) := by
    intro k
    have hend : (x + dxRef k, y + dyRef k, t + g.dt) ∈ g.spaceTimeBox := by
      have hbr := neumannBranch_mem_closedOmega g L hL_adm hL_bnd hxy_cl ht_icc hsmall₁ hsmall₂ k
      rw [show x + dxRef k = neumannBranchX g L x y t k by simp [dxRef],
        show y + dyRef k = neumannBranchY g L x y t k by simp [dyRef]]
      exact ⟨hbr.1, hbr.2, ⟨by linarith, ht1⟩⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        (x + s * dxRef k, y + s * dyRef k, t + s * g.dt) ∈ g.spaceTimeBox := fun s hs ↦ by
      have hcvx := (convex_spaceTimeBox g).add_smul_sub_mem hp0 hend hs
      rwa [show (x, y, t) + s • ((x + dxRef k, y + dyRef k, t + g.dt) - (x, y, t)) =
        (x + s * dxRef k, y + s * dyRef k, t + s * g.dt) by ext <;> simp] at hcvx
    have hT := spacetime_taylor_order2_bound (f := f) (x := x) (y := y) (t := t)
      (dx := dxRef k) (dy := dyRef k) (dt := g.dt) (M₂ := M₂) (M₃ := M₃)
      (fun s hs ↦ hf_smooth _ (hseg s hs)) (hb₂ _ hp0) (fun s hs ↦ hb₃ _ (hseg s hs))
    rw [show f (x + dxRef k) (y + dyRef k) (t + g.dt) = fk k by simp [fk, dxRef, dyRef]] at hT
    have h1 : g.dt ^ 2 / 2 ≤ Real.sqrt g.T / 2 * (g.dt * Real.sqrt g.dt) := by linarith
    have h2 : |dxRef k| * |g.dt| ≤ Cx * (g.dt * Real.sqrt g.dt) := by
      rw [abs_of_nonneg hdt_pos.le]
      exact (mul_le_mul_of_nonneg_right (hdxRef_bnd k) hdt_pos.le).trans_eq (by ring)
    have h3 : |dyRef k| * |g.dt| ≤ Cy * (g.dt * Real.sqrt g.dt) := by
      rw [abs_of_nonneg hdt_pos.le]
      exact (mul_le_mul_of_nonneg_right (hdyRef_bnd k) hdt_pos.le).trans_eq (by ring)
    have hmax : max (max |dxRef k| |dyRef k|) |g.dt| ≤ Cmax * Real.sqrt g.dt := by
      rw [abs_of_nonneg hdt_pos.le]
      have hCx_le : Cx ≤ Cmax := (le_max_left Cx Cy).trans (le_max_left _ _)
      have hCy_le : Cy ≤ Cmax := (le_max_right Cx Cy).trans (le_max_left _ _)
      exact max_le (max_le ((hdxRef_bnd k).trans (by gcongr)) ((hdyRef_bnd k).trans
        (by gcongr))) (hdt_sqrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.sqrt_nonneg _)))
    have h4 : (max (max |dxRef k| |dyRef k|) |g.dt|) ^ 3 ≤
        Cmax ^ 3 * (g.dt * Real.sqrt g.dt) :=
      ((pow_le_pow_left₀ (le_max_of_le_right (abs_nonneg _)) hmax 3).trans_eq
        (mul_pow Cmax (Real.sqrt g.dt) 3)).trans_eq (by
        rw [show Real.sqrt g.dt ^ 3 = g.dt * Real.sqrt g.dt by
          rw [show Real.sqrt g.dt ^ 3 = Real.sqrt g.dt * Real.sqrt g.dt * Real.sqrt g.dt by ring,
            Real.mul_self_sqrt hdt_pos.le]])
    calc |remTaylor k| ≤ M₂ * (g.dt ^ 2 / 2 + |dxRef k| * |g.dt| + |dyRef k| * |g.dt|) +
          M₃ / 6 * (max (max |dxRef k| |dyRef k|) |g.dt|) ^ 3 := hT
      _ ≤ M₂ * (Real.sqrt g.T / 2 * (g.dt * Real.sqrt g.dt) + Cx * (g.dt * Real.sqrt g.dt) +
            Cy * (g.dt * Real.sqrt g.dt)) + M₃ / 6 * (Cmax ^ 3 * (g.dt * Real.sqrt g.dt)) := by
          gcongr
      _ = _ := by ring
  have hc := inv_four_one_add_r_dt_bounds hadm.2.2.2 hdt_pos.le
  have hquad_eq : neumannPointwiseQuadrature g L f x y t - f x y t =
      (4 * (1 + L.r x y t * g.dt))⁻¹ *
        ∑ k : Fin 4, (extraTerm k + refX k + refY k + remTaylor k) := by
    have hsplit_k : ∀ k, fk k - (1 + L.r x y t * g.dt) * f x y t =
        mainTerm k + (extraTerm k + refX k + refY k + remTaylor k) := fun k ↦ by
      simp only [mainTerm, extraTerm, refX, refY, remTaylor, P, hdxStar_eq k, hdyStar_eq k]; ring
    have hsum_all : ∑ k : Fin 4, (fk k - (1 + L.r x y t * g.dt) * f x y t) =
        ∑ k : Fin 4, (extraTerm k + refX k + refY k + remTaylor k) := by
      simp_rw [hsplit_k, Finset.sum_add_distrib, hsum_main, zero_add]
    have h4 : (4 * (1 + L.r x y t * g.dt))⁻¹ * (4 * (1 + L.r x y t * g.dt)) = 1 :=
      inv_mul_cancel₀ (by linarith [mul_nonneg hadm.2.2.2 hdt_pos.le])
    rw [neumannPointwiseQuadrature_def, ← hsum_all, Finset.sum_sub_distrib, mul_sub,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show ((4 : ℝ) * (1 + L.r x y t * g.dt))⁻¹ * (4 * ((1 + L.r x y t * g.dt) * f x y t)) =
      ((4 * (1 + L.r x y t * g.dt))⁻¹ * (4 * (1 + L.r x y t * g.dt))) * f x y t by ring,
      h4, one_mul]
  have hterm : ∀ k : Fin 4, |extraTerm k + refX k + refY k + remTaylor k| ≤
      neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * (g.dt * Real.sqrt g.dt) := fun k ↦ by
    have htri := (abs_add_le (extraTerm k + refX k + refY k) (remTaylor k)).trans
      (add_le_add ((abs_add_le (extraTerm k + refX k) (refY k)).trans
        (add_le_add (abs_add_le (extraTerm k) (refX k)) le_rfl)) le_rfl)
    rw [neumannQuadConst_def]; dsimp only
    linarith [htri, hextra_bnd k, hrefX_bnd k, hrefY_bnd k, hrem_bnd k]
  rw [hquad_eq, abs_mul, abs_of_nonneg hc.1, rpow_three_halves_eq hdt_pos]
  calc (4 * (1 + L.r x y t * g.dt))⁻¹ *
        |∑ k : Fin 4, (extraTerm k + refX k + refY k + remTaylor k)|
      ≤ (1 / 4 : ℝ) * ∑ k : Fin 4, |extraTerm k + refX k + refY k + remTaylor k| :=
        mul_le_mul hc.2 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * ∑ _k : Fin 4,
          neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * (g.dt * Real.sqrt g.dt) := by
        gcongr with k; exact hterm k
    _ = _ := by simp [Finset.sum_const, Fintype.card_fin]

/-! ### 4. Boundary-Copy Error, One-Step Recurrence, and Global Convergence -/

private lemma abs_f_clamp_sub_le (g : SpaceTimeGrid) {f : ℝ → ℝ → ℝ → ℝ} {M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₁ : 2 ≤ g.M₁) (hM₂_grid : 2 ≤ g.M₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_bc : IsHomogeneousNeumannBC g.x₀ g.xₘ₁ g.y₀ g.yₘ₂ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    {n : ℕ} (hn : n ≤ g.N) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    |f (g.xNode (clampInteriorIdx g.M₁ i)) (g.yNode (clampInteriorIdx g.M₂ j)) (g.tNode n) -
        f (g.xNode i) (g.yNode j) (g.tNode n)| ≤
      M₂ / 2 * g.h₁ ^ 2 + M₂ / 2 * g.h₂ ^ 2 := by
  set ic := clampInteriorIdx g.M₁ i; set jc := clampInteriorIdx g.M₂ j; set t := g.tNode n
  have ht : t ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn
  have hy_jc : g.yNode jc ∈ Icc g.y₀ g.yₘ₂ := g.yNode_mem_Icc (Nat.lt_succ_iff.mp jc.isLt)
  have hx_i : g.xNode i ∈ Icc g.x₀ g.xₘ₁ := g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt)
  have hx_side : ∀ {xb : ℝ}, xb ∈ Icc g.x₀ g.xₘ₁ → partialX f xb (g.yNode jc) t = 0 →
      (g.xNode ic - xb) ^ 2 = g.h₁ ^ 2 →
      |f (g.xNode ic) (g.yNode jc) t - f xb (g.yNode jc) t| ≤ M₂ / 2 * g.h₁ ^ 2 := by
    intro xb hxb hder hsq
    have hm1 := g.xNode_mem_Icc (Nat.lt_succ_iff.mp ic.isLt)
    have hT := abs_sub_linear_taylor_le (ψ := fun u ↦ f u (g.yNode jc) t)
      (fun s hs ↦ ((hf_smooth _ ⟨uIcc_subset_Icc hxb hm1 hs, hy_jc, ht⟩).of_le
        (by norm_num)).comp s (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)))
      (fun s hs ↦ by
        rw [iteratedDeriv_two_sliceX]
        have hps : (s, g.yNode jc, t) ∈ g.spaceTimeBox :=
          ⟨Ioo_subset_Icc_self (uIoo_subset_Ioo hxb hm1 hs), hy_jc, ht⟩
        exact abs_partialXX_le ((hf_smooth _ hps).of_le (by norm_num)) (hb₂ _ hps))
    rwa [show deriv (fun u ↦ f u (g.yNode jc) t) xb = 0 from by rw [← partialX_def]; exact hder,
      zero_mul, add_zero, hsq] at hT
  have hx_part : |f (g.xNode ic) (g.yNode jc) t - f (g.xNode i) (g.yNode jc) t| ≤
      M₂ / 2 * g.h₁ ^ 2 := by
    by_cases hi0 : (i : ℕ) = 0
    · have hic : (ic : ℕ) = 1 := by
        simp [ic, clampInteriorIdx, hi0, min_eq_left (by omega : 1 ≤ g.M₁)]
      rw [show g.xNode i = g.x₀ by rw [SpaceTimeGrid.xNode_def, hi0]; simp]
      exact hx_side ⟨le_rfl, g.hx.le⟩ ((hf_bc t ht).1 _ hy_jc).1
        (by rw [SpaceTimeGrid.xNode_def, hic]; simp)
    · by_cases him : (i : ℕ) = g.M₁
      · have hic : (ic : ℕ) = g.M₁ - 1 := by
          have hM0 : (g.M₁ = 0) = False := eq_false (by omega)
          simp [ic, clampInteriorIdx, him, hM0]
        rw [show g.xNode i = g.xₘ₁ by
          rw [SpaceTimeGrid.xNode_def, him, ← SpaceTimeGrid.xNode_def, g.xNode_M₁]]
        have hsq : (g.xNode ic - g.xₘ₁) ^ 2 = g.h₁ ^ 2 := by
          have hm := g.xNode_M₁; rw [SpaceTimeGrid.xNode_def] at hm ⊢
          have hcast : ((g.M₁ - 1 : ℕ) : ℝ) = (g.M₁ : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ g.M₁)
          rw [hic, hcast, show g.x₀ + ((g.M₁ : ℝ) - 1) * g.h₁ - g.xₘ₁ = -g.h₁ by linarith]; ring
        exact hx_side ⟨g.hx.le, le_rfl⟩ ((hf_bc t ht).1 _ hy_jc).2 hsq
      · rw [show ic = i from clampInteriorIdx_of_interior (by omega) (by have := i.isLt; omega),
          sub_self, abs_zero]; positivity
  have hy_side : ∀ {yb : ℝ}, yb ∈ Icc g.y₀ g.yₘ₂ → partialY f (g.xNode i) yb t = 0 →
      (g.yNode jc - yb) ^ 2 = g.h₂ ^ 2 →
      |f (g.xNode i) (g.yNode jc) t - f (g.xNode i) yb t| ≤ M₂ / 2 * g.h₂ ^ 2 := by
    intro yb hyb hder hsq
    have hm1 := g.yNode_mem_Icc (Nat.lt_succ_iff.mp jc.isLt)
    have hT := abs_sub_linear_taylor_le (ψ := fun v ↦ f (g.xNode i) v t)
      (fun s hs ↦ ((hf_smooth _ ⟨hx_i, uIcc_subset_Icc hyb hm1 hs, ht⟩).of_le
        (by norm_num)).comp s (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
      (fun s hs ↦ by
        rw [iteratedDeriv_two_sliceY]
        have hps : (g.xNode i, s, t) ∈ g.spaceTimeBox :=
          ⟨hx_i, Ioo_subset_Icc_self (uIoo_subset_Ioo hyb hm1 hs), ht⟩
        exact abs_partialYY_le ((hf_smooth _ hps).of_le (by norm_num)) (hb₂ _ hps))
    rwa [show deriv (fun v ↦ f (g.xNode i) v t) yb = 0 from by rw [← partialY_def]; exact hder,
      zero_mul, add_zero, hsq] at hT
  have hy_part : |f (g.xNode i) (g.yNode jc) t - f (g.xNode i) (g.yNode j) t| ≤
      M₂ / 2 * g.h₂ ^ 2 := by
    by_cases hj0 : (j : ℕ) = 0
    · have hjc : (jc : ℕ) = 1 := by
        simp [jc, clampInteriorIdx, hj0, min_eq_left (by omega : 1 ≤ g.M₂)]
      rw [show g.yNode j = g.y₀ by rw [SpaceTimeGrid.yNode_def, hj0]; simp]
      exact hy_side ⟨le_rfl, g.hy.le⟩ ((hf_bc t ht).2 _ hx_i).1
        (by rw [SpaceTimeGrid.yNode_def, hjc]; simp)
    · by_cases hjm : (j : ℕ) = g.M₂
      · have hjc : (jc : ℕ) = g.M₂ - 1 := by
          have hM0 : (g.M₂ = 0) = False := eq_false (by omega)
          simp [jc, clampInteriorIdx, hjm, hM0]
        rw [show g.yNode j = g.yₘ₂ by
          rw [SpaceTimeGrid.yNode_def, hjm, ← SpaceTimeGrid.yNode_def, g.yNode_M₂]]
        have hsq : (g.yNode jc - g.yₘ₂) ^ 2 = g.h₂ ^ 2 := by
          have hm := g.yNode_M₂; rw [SpaceTimeGrid.yNode_def] at hm ⊢
          have hcast : ((g.M₂ - 1 : ℕ) : ℝ) = (g.M₂ : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ g.M₂)
          rw [hjc, hcast, show g.y₀ + ((g.M₂ : ℝ) - 1) * g.h₂ - g.yₘ₂ = -g.h₂ by linarith]; ring
        exact hy_side ⟨g.hy.le, le_rfl⟩ ((hf_bc t ht).2 _ hx_i).2 hsq
      · rw [show jc = j from clampInteriorIdx_of_interior (by omega) (by have := j.isLt; omega),
          sub_self, abs_zero]; positivity
  rw [show f (g.xNode ic) (g.yNode jc) t - f (g.xNode i) (g.yNode j) t =
    (f (g.xNode ic) (g.yNode jc) t - f (g.xNode i) (g.yNode jc) t) +
    (f (g.xNode i) (g.yNode jc) t - f (g.xNode i) (g.yNode j) t) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx_part hy_part)

/-- Explicit one-step error constant combining local quadrature, bilinear interpolation, and
boundary-copy error under `Δt = h₁ = h₂`. -/
noncomputable def neumannStepConst (M₂ M₃ S₁ S₂ B₁ B₂ T : ℝ) : ℝ :=
  neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ T + (5 / 4 : ℝ) * M₂ * Real.sqrt T

/-- Definitional expansion of `neumannStepConst`. -/
theorem neumannStepConst_def (M₂ M₃ S₁ S₂ B₁ B₂ T : ℝ) :
    neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ T =
      neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ T + (5 / 4 : ℝ) * M₂ * Real.sqrt T :=
  rfl

/-- Single-step error recurrence for `neumannStep` under `g.dt = g.h₁ = g.h₂`, `2 ≤ g.M₁, g.M₂`,
and the small-`Δt` branch-enclosure condition. -/
theorem neumannStep_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ S₁ S₂ B₁ B₂ : ℝ}
    (hM₁ : 2 ≤ g.M₁) (hM₂_grid : 2 ≤ g.M₂)
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hf_bc : IsHomogeneousNeumannBC g.x₀ g.xₘ₁ g.y₀ g.yₘ₂ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hsmall₁ : B₁ * g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt ≤ g.Lx)
    (hsmall₂ : B₂ * g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt ≤ g.Ly)
    {n : ℕ} (hn : n < g.N) :
    let eNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
      fun i j ↦ uNext i j - f (g.xNode i) (g.yNode j) (g.tNode (n + 1))
    gridSupNorm g (fun i j ↦ neumannStep g L uNext n i j -
        f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
      neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * g.dt ^ ((3 : ℝ) / 2) +
        gridSupNorm g eNext := by
  intro eNext
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox :=
    ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp_base)
  have ht_icc : g.tNode n ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn.le
  have ht1_icc : g.tNode (n + 1) ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn
  have ht_add : g.tNode n + g.dt ≤ g.T := g.tNode_add_dt_le hn
  have hdt_sqrt : g.dt ≤ Real.sqrt g.T * Real.sqrt g.dt :=
    ((Real.mul_self_sqrt g.dt_pos.le).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt g.dt_le_T) (Real.sqrt_nonneg _)))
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
    have hps : (x', y', g.tNode (n + 1)) ∈ g.spaceTimeBox := ⟨Ioo_subset_Icc_self hx', hy', ht1_icc⟩
    exact abs_partialXX_le ((hf_smooth _ hps).of_le (by norm_num)) (hb₂ _ hps)
  have hb_yy : ∀ x' ∈ Icc g.x₀ g.xₘ₁, ∀ y' ∈ Ioo g.y₀ g.yₘ₂,
      |iteratedDeriv 2 (fun v ↦ f x' v (g.tNode (n + 1))) y'| ≤ M₂ := fun x' hx' y' hy' ↦ by
    rw [iteratedDeriv_two_sliceY]
    have hps : (x', y', g.tNode (n + 1)) ∈ g.spaceTimeBox := ⟨hx', Ioo_subset_Icc_self hy', ht1_icc⟩
    exact abs_partialYY_le ((hf_smooth _ hps).of_le (by norm_num)) (hb₂ _ hps)
  refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
  set ic := clampInteriorIdx g.M₁ i; set jc := clampInteriorIdx g.M₂ j
  set x := g.xNode ic; set y := g.yNode jc; set t := g.tNode n
  have hxy_rect : (x, y) ∈ g.rectOmega :=
    ⟨g.xNode_mem_Ioo (clampInteriorIdx_val_ge_one hM₁ i) (clampInteriorIdx_val_lt hM₁ i),
      g.yNode_mem_Ioo (clampInteriorIdx_val_ge_one hM₂_grid j) (clampInteriorIdx_val_lt hM₂_grid j)⟩
  have hxy_cl : (x, y) ∈ g.closedOmega := g.rectOmega_subset_closedOmega hxy_rect
  have hp_box : (x, y, t) ∈ g.spaceTimeBox := ⟨hxy_cl.1, hxy_cl.2, ht_icc⟩
  have hc := inv_four_one_add_r_dt_bounds (hL_adm _ hp_box).2.2.2 g.dt_pos.le
  let fNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
    fun i' j' ↦ f (g.xNode i') (g.yNode j') (g.tNode (n + 1))
  let bx : Fin 4 → ℝ := fun k ↦ neumannBranchX g L x y t k
  let by_ : Fin 4 → ℝ := fun k ↦ neumannBranchY g L x y t k
  let I1 := neumannPointwiseQuadrature g L f x y t - f x y t
  let I2 := (4 * (1 + L.r x y t * g.dt))⁻¹ * ∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)
  let I3 := (4 * (1 + L.r x y t * g.dt))⁻¹ *
    ∑ k : Fin 4, (bilinearInterp g fNext (bx k) (by_ k) - f (bx k) (by_ k) (g.tNode (n + 1)))
  let Tbdy := f x y t - f (g.xNode i) (g.yNode j) t
  have hdecomp :
      neumannStep g L uNext n i j - f (g.xNode i) (g.yNode j) t = I1 + I2 + I3 + Tbdy := by
    have hsum_split : ∑ k : Fin 4, bilinearInterp g uNext (bx k) (by_ k) =
        (∑ k : Fin 4, f (bx k) (by_ k) (t + g.dt)) +
        (∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)) +
        (∑ k : Fin 4, (bilinearInterp g fNext (bx k) (by_ k) -
          f (bx k) (by_ k) (g.tNode (n + 1)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he := (bilinearInterp_sub g uNext fNext (bx k) (by_ k)).symm
      rw [← g.tNode_succ n]; linarith
    rw [neumannStep_def, neumannInteriorEval_def]
    change (4 * (1 + L.r x y t * g.dt))⁻¹ * ∑ k : Fin 4, bilinearInterp g uNext (bx k) (by_ k) -
      f (g.xNode i) (g.yNode j) t = I1 + I2 + I3 + Tbdy
    rw [hsum_split]; simp only [I1, I2, I3, Tbdy, neumannPointwiseQuadrature]; ring
  have hI1 : |I1| ≤ neumannQuadConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * g.dt ^ ((3 : ℝ) / 2) :=
    neumannQuadrature_sub_le g L hL_adm hL_bnd hf_smooth hf_pde hf_bc hb₂ hb₃
      hsmall₁ hsmall₂ hxy_rect ht_icc.1 ht_add
  have hI2 : |I2| ≤ gridSupNorm g eNext := by
    rw [show |I2| = (4 * (1 + L.r x y t * g.dt))⁻¹ *
        |∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)| by simp only [I2, abs_mul,
          abs_of_nonneg hc.1]]
    have hsum : |∑ k : Fin 4, bilinearInterp g eNext (bx k) (by_ k)| ≤ 4 * gridSupNorm g eNext :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        abs_bilinearInterp_le g eNext _ _).trans_eq (by simp))
    exact (mul_le_mul hc.2 hsum (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hI3 : |I3| ≤ (M₂ / 4 * Real.sqrt g.T) * g.dt ^ ((3 : ℝ) / 2) := by
    rw [show |I3| = (4 * (1 + L.r x y t * g.dt))⁻¹ * |∑ k : Fin 4,
        (bilinearInterp g fNext (bx k) (by_ k) - f (bx k) (by_ k) (g.tNode (n + 1)))| by
      simp only [I3, abs_mul, abs_of_nonneg hc.1]]
    have hbr_err : ∀ k : Fin 4, |bilinearInterp g fNext (bx k) (by_ k) -
        f (bx k) (by_ k) (g.tNode (n + 1))| ≤ (M₂ / 4 * Real.sqrt g.T) * g.dt ^ ((3 : ℝ) / 2) :=
      fun k ↦ by
        have hbr := neumannBranch_mem_closedOmega g L hL_adm hL_bnd hxy_cl ht_icc hsmall₁ hsmall₂ k
        have hbi := abs_bilinearInterp_sub_le_of_bounds g hM₂ hM₂ hf_x hf_y hb_xx hb_yy hbr.1 hbr.2
        rw [← hgrid₁, ← hgrid₂] at hbi
        rw [rpow_three_halves_eq g.dt_pos]
        calc _ ≤ M₂ / 8 * g.dt ^ 2 + M₂ / 8 * g.dt ^ 2 := hbi
          _ = M₂ / 4 * (g.dt * g.dt) := by ring
          _ ≤ M₂ / 4 * (g.dt * (Real.sqrt g.T * Real.sqrt g.dt)) := by
              have hdt_nn := g.dt_pos.le; gcongr
          _ = _ := by ring
    have hsum : |∑ k : Fin 4, (bilinearInterp g fNext (bx k) (by_ k) -
        f (bx k) (by_ k) (g.tNode (n + 1)))| ≤
        4 * ((M₂ / 4 * Real.sqrt g.T) * g.dt ^ ((3 : ℝ) / 2)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hbr_err k).trans_eq (by simp))
    exact (mul_le_mul hc.2 hsum (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hTbdy : |Tbdy| ≤ (M₂ * Real.sqrt g.T) * g.dt ^ ((3 : ℝ) / 2) := by
    have hcl := abs_f_clamp_sub_le g hM₂ hM₁ hM₂_grid hf_smooth hf_bc hb₂ hn.le i j
    rw [← hgrid₁, ← hgrid₂] at hcl
    rw [rpow_three_halves_eq g.dt_pos]
    calc |Tbdy| ≤ M₂ / 2 * g.dt ^ 2 + M₂ / 2 * g.dt ^ 2 := hcl
      _ = M₂ * (g.dt * g.dt) := by ring
      _ ≤ M₂ * (g.dt * (Real.sqrt g.T * Real.sqrt g.dt)) := by have hdt_nn := g.dt_pos.le; gcongr
      _ = _ := by ring
  rw [hdecomp]
  have htri := (abs_add_le (I1 + I2 + I3) Tbdy).trans (add_le_add
    ((abs_add_le (I1 + I2) I3).trans (add_le_add (abs_add_le I1 I2) le_rfl)) le_rfl)
  rw [neumannStepConst_def]; linarith [htri, hI1, hI2, hI3, hTbdy]

private theorem neumannScheme_small_dt_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) {f : ℝ → ℝ → ℝ → ℝ} {M₂ M₃ S₁ S₂ B₁ B₂ : ℝ}
    (hM₁ : 2 ≤ g.M₁) (hM₂_grid : 2 ≤ g.M₂)
    (hgrid₁ : g.dt = g.h₁) (hgrid₂ : g.dt = g.h₂)
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hf_bc : IsHomogeneousNeumannBC g.x₀ g.xₘ₁ g.y₀ g.yₘ₂ g.T f)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hsmall₁ : B₁ * g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt ≤ g.Lx)
    (hsmall₂ : B₂ * g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt ≤ g.Ly)
    (hterm : ∀ x y, (x, y) ∈ g.closedOmega → phiTerm x y = f x y g.T) :
    ∀ n : Fin (g.N + 1),
      gridSupNorm g (fun i j ↦ neumannScheme g L phiTerm n i j -
          f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
        (g.T * neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T) * Real.sqrt g.dt := by
  have hstep_ind : ∀ m : ℕ, m ≤ g.N →
      gridSupNorm g (fun i j ↦ neumannSchemeRev g L phiTerm m i j -
          f (g.xNode i) (g.yNode j) (g.tNode (g.N - m))) ≤
        (m : ℝ) * (neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * g.dt ^ ((3 : ℝ) / 2)) := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, neumannSchemeRev, g.tNode_N]
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      rw [hterm (g.xNode i) (g.yNode j) ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
        g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)⟩, sub_self, abs_zero]
    | succ m ih =>
      intro hm
      have hrec := neumannStep_error_le g L (neumannSchemeRev g L phiTerm m)
        hM₁ hM₂_grid hgrid₁ hgrid₂ hL_adm hL_bnd hf_smooth hf_pde hf_bc hb₂ hb₃
        hsmall₁ hsmall₂ (by omega : g.N - (m + 1) < g.N)
      rw [show g.N - (m + 1) + 1 = g.N - m by omega] at hrec
      have hih := ih (Nat.le_of_succ_le hm)
      change gridSupNorm g (fun i j ↦
          neumannStep g L (neumannSchemeRev g L phiTerm m) (g.N - (m + 1)) i j -
            f (g.xNode i) (g.yNode j) (g.tNode (g.N - (m + 1)))) ≤ _
      exact (hrec.trans (add_le_add le_rfl hih)).trans_eq (by push_cast; ring)
  intro n
  have hle : g.N - (n : ℕ) ≤ g.N := Nat.sub_le _ _
  have hn_bound := hstep_ind (g.N - n) hle
  rw [show g.N - (g.N - (n : ℕ)) = (n : ℕ) by omega] at hn_bound
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox :=
    ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hadm := hL_adm _ hp_base; have hbnd := hL_bnd _ hp_base
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp_base)
  have hCq := neumannQuadConst_nonneg hM₂ ((norm_nonneg _).trans (hb₃ _ hp_base))
    (hadm.1.trans hbnd.1) (hadm.2.1.trans hbnd.2.1)
    ((abs_nonneg _).trans hbnd.2.2.1) ((abs_nonneg _).trans hbnd.2.2.2) (T := g.T)
  have hCstep_nn : 0 ≤ neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T := by
    rw [neumannStepConst_def]; positivity
  have hm_dt : ((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt ≤ g.T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) g.dt_pos.le).trans_eq g.tNode_N
  rw [rpow_three_halves_eq g.dt_pos] at hn_bound
  calc _ ≤ ((g.N - (n : ℕ) : ℕ) : ℝ) *
          (neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * (g.dt * Real.sqrt g.dt)) := hn_bound
    _ = (((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt) *
          neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * Real.sqrt g.dt := by ring
    _ ≤ g.T * neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ g.T * Real.sqrt g.dt := by gcongr

/-- Mesh-independent global `O(Δt^{1/2})` convergence for the reflective Neumann scheme on a
fixed rectangular space-time domain `(x₀, xₘ₁) × (y₀, yₘ₂) × [0, T]`: for a `C³` backward PDE
solution `f` satisfying homogeneous Neumann boundary conditions and continuous admissible
coefficients, there exists `C > 0` independent of grid refinement `g` (satisfying
`2 ≤ g.M₁, 2 ≤ g.M₂`, `Δt = h₁ = h₂`) such that `‖e^n‖_∞ ≤ C √Δt` at every time level `n`. -/
theorem theorem3_neumann_convergence {x₀ xₘ₁ y₀ yₘ₂ T : ℝ}
    (hx : x₀ < xₘ₁) (hy : y₀ < yₘ₂) (hT : 0 < T)
    (L : ParabolicOperator) (phiTerm : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (hL_adm : L.AdmissibleOn (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hL_cont :
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.σ₁ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.σ₂ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.b₁ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.b₂ p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ L.r p.1 p.2.1 p.2.2)
        (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T))
    (hf_smooth : ∀ p ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) T f)
    (hf_bc : IsHomogeneousNeumannBC x₀ xₘ₁ y₀ yₘ₂ T f)
    (hterm : ∀ x y, (x, y) ∈ (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) → phiTerm x y = f x y T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SpaceTimeGrid),
      g.x₀ = x₀ → g.xₘ₁ = xₘ₁ → g.y₀ = y₀ → g.yₘ₂ = yₘ₂ → g.T = T →
      2 ≤ g.M₁ → 2 ≤ g.M₂ → g.dt = g.h₁ → g.dt = g.h₂ →
      ∀ n : Fin (g.N + 1),
        gridSupNorm g (fun i j ↦ neumannScheme g L phiTerm n i j -
            f (g.xNode i) (g.yNode j) (g.tNode n)) ≤ C * Real.sqrt g.dt := by
  set box : Set (ℝ × ℝ × ℝ) := Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ ×ˢ Icc 0 T
  have hbox_cmp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₀, hM₀⟩ := hbox_cmp.exists_bound_of_continuousOn
    (fun p hp ↦ (hf_smooth p hp).continuousAt.continuousWithinAt)
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) box :=
    fun p hp ↦ ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have hcont3 : ContinuousOn (iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)) box :=
    fun p hp ↦ ((hf_smooth p hp).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hbox_cmp.exists_bound_of_continuousOn hcont2
  obtain ⟨M₃, hM₃⟩ := hbox_cmp.exists_bound_of_continuousOn hcont3
  obtain ⟨S₁, hS₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.1
  obtain ⟨S₂, hS₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.1
  obtain ⟨B₁, hB₁⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.1
  obtain ⟨B₂, hB₂⟩ := hbox_cmp.exists_bound_of_continuousOn hL_cont.2.2.2.1
  have hp_base : (x₀, y₀, (0 : ℝ)) ∈ box := ⟨⟨le_rfl, hx.le⟩, ⟨le_rfl, hy.le⟩, ⟨le_rfl, hT.le⟩⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ _ hp_base)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ hp_base)
  have hS₁_nn : 0 ≤ S₁ := (norm_nonneg _).trans (hS₁ _ hp_base)
  have hS₂_nn : 0 ≤ S₂ := (norm_nonneg _).trans (hS₂ _ hp_base)
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ _ hp_base)
  have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ _ hp_base)
  set K₁ := B₁ * Real.sqrt T + Real.sqrt 2 * S₁ + 1
  set K₂ := B₂ * Real.sqrt T + Real.sqrt 2 * S₂ + 1
  set r₀ := min ((xₘ₁ - x₀) / K₁) ((yₘ₂ - y₀) / K₂)
  have hr₀_pos : 0 < r₀ := lt_min (div_pos (sub_pos.mpr hx) (by positivity))
    (div_pos (sub_pos.mpr hy) (by positivity))
  set C := max (T * neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ T) (2 * M₀ / r₀) + 1
  have hCq := neumannQuadConst_nonneg hM₂_nn ((norm_nonneg _).trans (hM₃ _ hp_base))
    hS₁_nn hS₂_nn hB₁_nn hB₂_nn (T := T)
  have hCstep_nn : 0 ≤ neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ T := by
    rw [neumannStepConst_def]; positivity
  refine ⟨C, by positivity, fun g hg_x₀ hg_xₘ₁ hg_y₀ hg_yₘ₂ hg_T hM₁ hM₂_grid hgrid₁ hgrid₂ n ↦ ?_⟩
  have hbox_eq : g.spaceTimeBox = box := by
    simp only [SpaceTimeGrid.spaceTimeBox_def, box, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂, hg_T]
  have hrect_eq : g.rectOmega = (Ioo x₀ xₘ₁ ×ˢ Ioo y₀ yₘ₂) := by
    simp only [SpaceTimeGrid.rectOmega_def, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  have hclosed_eq : g.closedOmega = (Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂) := by
    simp only [SpaceTimeGrid.closedOmega_def, hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂]
  by_cases hdt_le : Real.sqrt g.dt ≤ r₀
  · have hdt_sqrt : g.dt ≤ Real.sqrt T * Real.sqrt g.dt := by
      rw [← hg_T]
      exact (Real.mul_self_sqrt g.dt_pos.le).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt g.dt_le_T) (Real.sqrt_nonneg _))
    have hsmall : ∀ {L_len B S : ℝ}, 0 ≤ B → 0 ≤ S →
        Real.sqrt g.dt ≤ L_len / (B * Real.sqrt T + Real.sqrt 2 * S + 1) →
        B * g.dt + Real.sqrt 2 * S * Real.sqrt g.dt ≤ L_len := fun {L_len B S} hB hS hle ↦ by
      set K := B * Real.sqrt T + Real.sqrt 2 * S + 1; have hK_pos : 0 < K := by positivity
      calc B * g.dt + Real.sqrt 2 * S * Real.sqrt g.dt
          ≤ B * (Real.sqrt T * Real.sqrt g.dt) + Real.sqrt 2 * S * Real.sqrt g.dt := by gcongr
        _ ≤ K * Real.sqrt g.dt := by simp only [K]; nlinarith [Real.sqrt_nonneg g.dt]
        _ ≤ K * (L_len / K) := by gcongr
        _ = L_len := by field_simp [hK_pos.ne']
    have hL_bnd_g : ∀ p ∈ g.spaceTimeBox, L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧
        L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧ |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧
        |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ := fun p hp ↦ by
      rw [hbox_eq] at hp
      exact ⟨(le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₁ p hp),
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hS₂ p hp),
        by simpa [Real.norm_eq_abs] using hB₁ p hp, by simpa [Real.norm_eq_abs] using hB₂ p hp⟩
    have hsmall₁ : B₁ * g.dt + Real.sqrt 2 * S₁ * Real.sqrt g.dt ≤ g.Lx := by
      rw [SpaceTimeGrid.Lx_def, hg_x₀, hg_xₘ₁]
      exact hsmall hB₁_nn hS₁_nn (hdt_le.trans (min_le_left _ _))
    have hsmall₂ : B₂ * g.dt + Real.sqrt 2 * S₂ * Real.sqrt g.dt ≤ g.Ly := by
      rw [SpaceTimeGrid.Ly_def, hg_y₀, hg_yₘ₂]
      exact hsmall hB₂_nn hS₂_nn (hdt_le.trans (min_le_right _ _))
    have hmain := neumannScheme_small_dt_error_le g L phiTerm hM₁ hM₂_grid hgrid₁ hgrid₂
      (by rwa [hbox_eq]) hL_bnd_g (by simpa [hbox_eq] using hf_smooth)
      (by simpa [hrect_eq, hg_T] using hf_pde)
      (by simpa [hg_x₀, hg_xₘ₁, hg_y₀, hg_yₘ₂, hg_T] using hf_bc)
      (fun p hp ↦ hM₂ p (hbox_eq ▸ hp)) (fun p hp ↦ hM₃ p (hbox_eq ▸ hp))
      hsmall₁ hsmall₂ (by simpa [hclosed_eq, hg_T] using hterm) n
    rw [hg_T] at hmain
    have hle_C : T * neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ T ≤ C := by
      simp only [C]; linarith [le_max_left (T * neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ T) (2 * M₀ / r₀)]
    exact hmain.trans (mul_le_mul_of_nonneg_right hle_C (Real.sqrt_nonneg _))
  · push Not at hdt_le
    have hsup := neumannScheme_sup_le g L (by rwa [hbox_eq]) phiTerm (fun x y hxy ↦ by
      have hxy' : (x, y) ∈ Icc x₀ xₘ₁ ×ˢ Icc y₀ yₘ₂ := hclosed_eq ▸ hxy
      rw [hterm x y hxy']
      simpa [Real.norm_eq_abs] using hM₀ (x, y, T) ⟨hxy'.1, hxy'.2, hT.le, le_rfl⟩)
      n (Nat.lt_succ_iff.mp n.isLt)
    have herr_2M : gridSupNorm g (fun i j ↦ neumannScheme g L phiTerm n i j -
        f (g.xNode i) (g.yNode j) (g.tNode n)) ≤ 2 * M₀ := by
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      have h1 := (abs_apply_le_gridSupNorm g _ i j).trans hsup
      have hpn : (g.xNode i, g.yNode j, g.tNode n) ∈ box := by
        rw [← hbox_eq]
        exact ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt),
          g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt),
          g.tNode_mem_Icc (Nat.lt_succ_iff.mp n.isLt)⟩
      have h2 : |f (g.xNode i) (g.yNode j) (g.tNode n)| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ _ hpn
      exact (abs_sub _ _).trans (by linarith)
    have hle_C : 2 * M₀ / r₀ ≤ C := by
      simp only [C]
      linarith [le_max_right (T * neumannStepConst M₂ M₃ S₁ S₂ B₁ B₂ T) (2 * M₀ / r₀)]
    calc gridSupNorm g (fun i j ↦ neumannScheme g L phiTerm n i j -
          f (g.xNode i) (g.yNode j) (g.tNode n)) ≤ 2 * M₀ := herr_2M
      _ = (2 * M₀ / r₀) * r₀ := by field_simp [hr₀_pos.ne']
      _ ≤ (2 * M₀ / r₀) * Real.sqrt g.dt := by gcongr
      _ ≤ C * Real.sqrt g.dt := by gcongr

end Papers.arxiv_2601_10977
