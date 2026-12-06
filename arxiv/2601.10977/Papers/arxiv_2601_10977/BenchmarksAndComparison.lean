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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2601_10977.DirichletNonUniformConv
public import Papers.arxiv_2601_10977.DirichletUniformConv
public import Papers.arxiv_2601_10977.NeumannReflective
public import Papers.arxiv_2601_10977.PeriodicScheme

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Step Error Bound, Semi-Lagrangian Comparison, and Exact PDE Benchmarks

This module formalizes the general-step global error bound, the Linear Interpolation
Semi-Lagrangian (LISL) CFL comparison, and the exact PDE benchmark models of Xu, Ren, and Yue
(`arXiv:2601.10977v1`, Remark 2, Section 3, and Section 4):

1. **General-step global error bound (`nonUniformScheme_general_mesh_error_le`)**: global `L^∞`
   error estimate `O(Δt^{1/2} + (h₁² + h₂²) / Δt)` on a uniform rectangular grid with independent
   step sizes `(h₁, h₂, Δt)` without assuming `Δt = h₁ = h₂`.
2. **Linear Interpolation Semi-Lagrangian (LISL) discretization and CFL stability (Section 3)**:
   `lislSpatialOp`, `lislExplicitStep`, `SatisfiesLISLCFL`, and `lislExplicitStep_nonneg`,
   formalizing the conditional CFL constraint `(1 - θ) Δt (P / k² + r) ≤ 1` required by explicit
   LISL schemes for positivity preservation.
3. **Exact anisotropic mixed-derivative PDE models (Section 4)**: concrete constructions of the
   Dirichlet (`dirichletTestOp`, `dirichletTestSol`), Neumann (`neumannTestOp`, `neumannTestSol`),
   and periodic (`periodicTestOp`, `periodicTestSol`) PDE test problems, proving coefficient
   admissibility, non-diagonal dominance of the covariance matrix `A Aᵀ`, boundary/periodicity
   conditions, and exact PDE satisfaction.

## Main declarations

- `Papers.arxiv_2601_10977.nonUniformScheme_general_mesh_error_le`.
- `Papers.arxiv_2601_10977.lislSpatialOp`, `Papers.arxiv_2601_10977.lislExplicitStep`,
  `Papers.arxiv_2601_10977.SatisfiesLISLCFL`, `Papers.arxiv_2601_10977.lislExplicitStep_nonneg`.
- `Papers.arxiv_2601_10977.dirichletTestOp`, `Papers.arxiv_2601_10977.dirichletTestSol`,
  `Papers.arxiv_2601_10977.dirichletTestSol_isSolution`,
  `Papers.arxiv_2601_10977.dirichletTest_not_diagDominant`.
- `Papers.arxiv_2601_10977.neumannTestOp`, `Papers.arxiv_2601_10977.neumannTestSol`,
  `Papers.arxiv_2601_10977.neumannTestSol_isSolution`,
  `Papers.arxiv_2601_10977.neumannTestSol_isHomogeneousNeumannBC`.
- `Papers.arxiv_2601_10977.periodicTestOp`, `Papers.arxiv_2601_10977.periodicTestSol`,
  `Papers.arxiv_2601_10977.periodicTestSol_isSolution`,
  `Papers.arxiv_2601_10977.periodicTestSol_isPeriodicXY`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Remark 2 lines 548–570,
  Section 3 lines 1171–1233, Section 4 lines 1259–1536).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

/-! ### 1. General-Step Global Error Estimate -/

/-- Global `L^∞` error estimate for the non-uniform stopping-time Dirichlet scheme on a uniform
rectangular grid with independent step sizes `(h₁, h₂, Δt)` without assuming `Δt = h₁ = h₂`:
`‖e^n‖_∞ ≤ T * C_quad * Δt^{1/2} + T * (M₂ / 8) * (h₁² + h₂²) / Δt`. -/
theorem nonUniformScheme_general_mesh_error_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    {f : ℝ → ℝ → ℝ → ℝ} {M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R : ℝ}
    (hL_adm : L.AdmissibleOn g.spaceTimeBox)
    (hL_bnd : ∀ p ∈ g.spaceTimeBox,
      L.σ₁ p.1 p.2.1 p.2.2 ≤ S₁ ∧ L.σ₂ p.1 p.2.1 p.2.2 ≤ S₂ ∧
      |L.b₁ p.1 p.2.1 p.2.2| ≤ B₁ ∧ |L.b₂ p.1 p.2.1 p.2.2| ≤ B₂ ∧
      L.r p.1 p.2.1 p.2.2 ≤ R)
    (hf_smooth : ∀ p ∈ g.spaceTimeBox,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p)
    (hf_pde : IsBackwardPDESolution L g.rectOmega g.T f)
    (hb₀ : ∀ p ∈ g.spaceTimeBox, |f p.1 p.2.1 p.2.2| ≤ M₀)
    (hb₁ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₁)
    (hb₂ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₂)
    (hb₃ : ∀ p ∈ g.spaceTimeBox,
      ‖iteratedFDeriv ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p‖ ≤ M₃)
    (hterm : ∀ x y, (x, y) ∈ g.closedOmega → phiTerm x y = f x y g.T)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      phiBdy x y t = f x y t) :
    ∀ n : Fin (g.N + 1),
      gridSupNorm g (fun i j ↦ nonUniformScheme g L phiTerm phiBdy n i j -
          f (g.xNode i) (g.yNode j) (g.tNode n)) ≤
        g.T * nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt +
          g.T * (M₂ / 8) * ((g.h₁ ^ 2 + g.h₂ ^ 2) / g.dt) := by
  have hp_base : (g.x₀, g.y₀, (0 : ℝ)) ∈ g.spaceTimeBox :=
    ⟨⟨le_rfl, g.hx.le⟩, ⟨le_rfl, g.hy.le⟩, ⟨le_rfl, g.hT.le⟩⟩
  have hadm := hL_adm _ hp_base
  have hbnd := hL_bnd _ hp_base
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hb₂ _ hp_base)
  have hCq_nn : 0 ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T :=
    nonUniformQuadConst_nonneg ((abs_nonneg _).trans (hb₀ _ hp_base))
      ((norm_nonneg _).trans (hb₁ _ hp_base)) hM₂ ((norm_nonneg _).trans (hb₃ _ hp_base))
      (hadm.1.trans hbnd.1) (hadm.2.1.trans hbnd.2.1)
      ((abs_nonneg _).trans hbnd.2.2.1) ((abs_nonneg _).trans hbnd.2.2.2.1)
      (hadm.2.2.2.trans hbnd.2.2.2.2)
  set E1 := nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * g.dt ^ ((3 : ℝ) / 2) +
    M₂ / 8 * (g.h₁ ^ 2 + g.h₂ ^ 2)
  have hstep_ind : ∀ m : ℕ, m ≤ g.N →
      gridSupNorm g (fun i j ↦
          nonUniformSchemeAux g L phiTerm phiBdy m i j -
            f (g.xNode i) (g.yNode j) (g.tNode (g.N - m))) ≤ (m : ℝ) * E1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, g.tNode_N]
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      rw [nonUniformSchemeAux_zero]
      have hx := g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt)
      have hy := g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)
      rw [hterm (g.xNode i) (g.yNode j) ⟨hx, hy⟩, sub_self, abs_zero]
    | succ m ih =>
      intro hm
      have hm0 : m ≤ g.N := Nat.le_of_succ_le hm
      have hn : g.N - (m + 1) < g.N := by omega
      have hsucc_idx : g.N - (m + 1) + 1 = g.N - m := by omega
      have hrec := nonUniformStep_error_general_le g L phiBdy
        (nonUniformSchemeAux g L phiTerm phiBdy m) hL_adm hL_bnd hf_smooth hf_pde
        hb₀ hb₁ hb₂ hb₃ hbdy hn
      simp only [hsucc_idx] at hrec
      rw [nonUniformSchemeAux_succ]
      have hih := ih hm0
      calc
        gridSupNorm g (fun i j ↦
            nonUniformStep g L phiBdy (nonUniformSchemeAux g L phiTerm phiBdy m)
              (g.N - (m + 1)) i j -
              f (g.xNode i) (g.yNode j) (g.tNode (g.N - (m + 1))))
            ≤ E1 + (m : ℝ) * E1 := hrec.trans (add_le_add_right hih E1)
        _ = ((m + 1 : ℕ) : ℝ) * E1 := by push_cast; ring
  intro n
  have hle : g.N - (n : ℕ) ≤ g.N := Nat.sub_le _ _
  have hsub : g.N - (g.N - (n : ℕ)) = (n : ℕ) := by omega
  have hn_bound := hstep_ind (g.N - n) hle
  rw [hsub] at hn_bound
  have hm_dt : ((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt ≤ g.T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) g.dt_pos.le).trans_eq g.tNode_N
  have hdt_ne : g.dt ≠ 0 := g.dt_pos.ne'
  have hsplit : ((g.N - (n : ℕ) : ℕ) : ℝ) * E1 =
      (((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt) *
        (nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt +
          (M₂ / 8) * ((g.h₁ ^ 2 + g.h₂ ^ 2) / g.dt)) := by
    simp only [E1]
    rw [rpow_three_halves_eq g.dt_pos]
    field_simp [hdt_ne]
  rw [nonUniformScheme_def]
  refine hn_bound.trans ?_
  rw [hsplit]
  have hfac_nn : 0 ≤ nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt +
      (M₂ / 8) * ((g.h₁ ^ 2 + g.h₂ ^ 2) / g.dt) := by
    have hdt_nn := g.dt_pos.le
    positivity
  calc
    (((g.N - (n : ℕ) : ℕ) : ℝ) * g.dt) *
        (nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt +
          (M₂ / 8) * ((g.h₁ ^ 2 + g.h₂ ^ 2) / g.dt))
        ≤ g.T * (nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt +
            (M₂ / 8) * ((g.h₁ ^ 2 + g.h₂ ^ 2) / g.dt)) := by gcongr
    _ = g.T * nonUniformQuadConst M₀ M₁ M₂ M₃ S₁ S₂ B₁ B₂ R g.T * Real.sqrt g.dt +
          g.T * (M₂ / 8) * ((g.h₁ ^ 2 + g.h₂ ^ 2) / g.dt) := by ring

/-! ### 2. Linear Interpolation Semi-Lagrangian (LISL) Discretization & CFL Stability -/

/-- Directional semi-Lagrangian second-order difference operator `L_k[φ](x, y)` with `P`
directions `A : Fin P → ℝ × ℝ`, drift `(b₁, b₂)`, and directional step `k > 0`. -/
noncomputable def lislSpatialOp {P : ℕ} (A : Fin P → ℝ × ℝ) (b₁ b₂ k : ℝ)
    (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ p : Fin P,
    let dx := if (p : ℕ) + 1 = P then k ^ 2 * b₁ else 0
    let dy := if (p : ℕ) + 1 = P then k ^ 2 * b₂ else 0
    (φ (x + k * (A p).1 + dx) (y + k * (A p).2 + dy) - 2 * φ x y +
      φ (x - k * (A p).1 + dx) (y - k * (A p).2 + dy)) / (2 * k ^ 2)

/-- Definitional expansion of `lislSpatialOp`. -/
theorem lislSpatialOp_def {P : ℕ} (A : Fin P → ℝ × ℝ) (b₁ b₂ k : ℝ)
    (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    lislSpatialOp A b₁ b₂ k φ x y =
      ∑ p : Fin P,
        let dx := if (p : ℕ) + 1 = P then k ^ 2 * b₁ else 0
        let dy := if (p : ℕ) + 1 = P then k ^ 2 * b₂ else 0
        (φ (x + k * (A p).1 + dx) (y + k * (A p).2 + dy) - 2 * φ x y +
          φ (x - k * (A p).1 + dx) (y - k * (A p).2 + dy)) / (2 * k ^ 2) := rfl

/-- Explicit (`θ = 0`) Linear Interpolation Semi-Lagrangian backward update at grid node `(i, j)`
using spatial bilinear interpolation `bilinearInterp` on `uNext`. -/
noncomputable def lislExplicitStep (g : SpaceTimeGrid) {P : ℕ}
    (A : ℝ → ℝ → ℝ → Fin P → ℝ × ℝ) (L : ParabolicOperator) (k : ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  let x := g.xNode i
  let y := g.yNode j
  let t := g.tNode (n + 1)
  uNext i j +
    g.dt * (lislSpatialOp (A x y t) (L.b₁ x y t) (L.b₂ x y t) k (bilinearInterp g uNext) x y -
      L.r x y t * uNext i j)

/-- Definitional expansion of `lislExplicitStep`. -/
theorem lislExplicitStep_def (g : SpaceTimeGrid) {P : ℕ}
    (A : ℝ → ℝ → ℝ → Fin P → ℝ × ℝ) (L : ParabolicOperator) (k : ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    lislExplicitStep g A L k uNext n i j =
      uNext i j +
        g.dt * (lislSpatialOp (A (g.xNode i) (g.yNode j) (g.tNode (n + 1)))
          (L.b₁ (g.xNode i) (g.yNode j) (g.tNode (n + 1)))
          (L.b₂ (g.xNode i) (g.yNode j) (g.tNode (n + 1))) k
          (bilinearInterp g uNext) (g.xNode i) (g.yNode j) -
          L.r (g.xNode i) (g.yNode j) (g.tNode (n + 1)) * uNext i j) := rfl

/-- Conditional CFL stability condition `(1 - θ) Δt (P / k² + r) ≤ 1` for the `θ`-method Linear
Interpolation Semi-Lagrangian scheme. -/
def SatisfiesLISLCFL (P : ℕ) (θ dt k r : ℝ) : Prop :=
  (1 - θ) * dt * ((P : ℝ) / k ^ 2 + r) ≤ 1

/-- Definitional expansion of `SatisfiesLISLCFL`. -/
theorem satisfiesLISLCFL_def (P : ℕ) (θ dt k r : ℝ) :
    SatisfiesLISLCFL P θ dt k r ↔ (1 - θ) * dt * ((P : ℝ) / k ^ 2 + r) ≤ 1 := Iff.rfl

private lemma interp1D_node (x₀ h : ℝ) (hh : 0 < h) (M : ℕ) (hM : 1 ≤ M)
    (i : Fin (M + 1)) (v : Fin (M + 1) → ℝ) :
    let c := cellIdx x₀ h M (x₀ + (i : ℕ) * h)
    let w := cellWeight x₀ h M (x₀ + (i : ℕ) * h)
    let i0 : Fin (M + 1) := ⟨c, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
    let i1 : Fin (M + 1) := ⟨c + 1, Nat.lt_succ_of_le (cellIdx_add_one_le hM x₀ h _)⟩
    (1 - w) * v i0 + w * v i1 = v i := by
  intro c w i0 i1
  have hi_le : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
  have hx_mem : x₀ + (i : ℕ) * h ∈ Icc x₀ (x₀ + M * h) :=
    ⟨by nlinarith [hh.le], by gcongr⟩
  have hconv := convex_node_cellIdx hh hM hx_mem
  change (1 - w) * (x₀ + (c : ℝ) * h) + w * (x₀ + ((c + 1 : ℕ) : ℝ) * h) =
    x₀ + (i : ℕ) * h at hconv
  have hcw : (c : ℝ) + w = (i : ℝ) := by
    have hmul : ((c : ℝ) + w - (i : ℝ)) * h = 0 := by
      push_cast at hconv; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hh.ne')
  have hw0 : 0 ≤ w := cellWeight_nonneg _ _ _ _
  have hw1 : w ≤ 1 := cellWeight_le_one _ _ _ _
  by_cases hw : w = 0
  · have hci : c = (i : ℕ) := Nat.cast_injective (by linarith : (c : ℝ) = (i : ℝ))
    have hi0 : i0 = i := Fin.ext hci
    rw [hw, hi0]; ring
  · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    have hlt : c < (i : ℕ) := Nat.cast_lt.mp (by linarith : (c : ℝ) < (i : ℝ))
    have hle : (i : ℕ) ≤ c + 1 := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
    have hci1 : c + 1 = (i : ℕ) := by omega
    have hw_eq1 : w = 1 := by
      have : ((c + 1 : ℕ) : ℝ) = (i : ℝ) := congrArg Nat.cast hci1
      push_cast at this; linarith
    have hi1 : i1 = i := Fin.ext hci1
    rw [hw_eq1, hi1]; ring

private lemma bilinearInterp_node_eq (g : SpaceTimeGrid)
    (u : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    bilinearInterp g u (g.xNode i) (g.yNode j) = u i j := by
  rw [bilinearInterp_def, SpaceTimeGrid.xNode_def, SpaceTimeGrid.yNode_def]
  set cx := cellIdx g.x₀ g.h₁ g.M₁ (g.x₀ + (i : ℕ) * g.h₁)
  set cy := cellIdx g.y₀ g.h₂ g.M₂ (g.y₀ + (j : ℕ) * g.h₂)
  set θx := cellWeight g.x₀ g.h₁ g.M₁ (g.x₀ + (i : ℕ) * g.h₁)
  set θy := cellWeight g.y₀ g.h₂ g.M₂ (g.y₀ + (j : ℕ) * g.h₂)
  set i0 : Fin (g.M₁ + 1) :=
    ⟨cx, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  set i1 : Fin (g.M₁ + 1) :=
    ⟨cx + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₁ g.x₀ g.h₁ _)⟩
  set j0 : Fin (g.M₂ + 1) :=
    ⟨cy, Nat.lt_succ_of_le (min_le_right _ _ |>.trans (Nat.sub_le _ _))⟩
  set j1 : Fin (g.M₂ + 1) :=
    ⟨cy + 1, Nat.lt_succ_of_le (cellIdx_add_one_le g.hM₂ g.y₀ g.h₂ _)⟩
  have hy0 := interp1D_node g.y₀ g.h₂ g.h₂_pos g.M₂ g.hM₂ j (fun b ↦ u i0 b)
  have hy1 := interp1D_node g.y₀ g.h₂ g.h₂_pos g.M₂ g.hM₂ j (fun b ↦ u i1 b)
  have hx := interp1D_node g.x₀ g.h₁ g.h₁_pos g.M₁ g.hM₁ i (fun a ↦ u a j)
  dsimp only at hy0 hy1 hx
  calc
    (1 - θx) * (1 - θy) * u i0 j0 + θx * (1 - θy) * u i1 j0 +
        (1 - θx) * θy * u i0 j1 + θx * θy * u i1 j1
        = (1 - θx) * ((1 - θy) * u i0 j0 + θy * u i0 j1) +
            θx * ((1 - θy) * u i1 j0 + θy * u i1 j1) := by ring
    _ = (1 - θx) * u i0 j + θx * u i1 j := by rw [hy0, hy1]
    _ = u i j := hx

/-- Under the explicit CFL condition `SatisfiesLISLCFL P 0 g.dt k r` (`k > 0`), `lislExplicitStep`
preserves nonnegativity whenever `uNext ≥ 0` on the grid. -/
theorem lislExplicitStep_nonneg (g : SpaceTimeGrid) {P : ℕ}
    (A : ℝ → ℝ → ℝ → Fin P → ℝ × ℝ) (L : ParabolicOperator) {k : ℝ} (hk : 0 < k)
    {uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ} (hu : ∀ i j, 0 ≤ uNext i j)
    {n : ℕ} (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1))
    (hcfl : SatisfiesLISLCFL P 0 g.dt k (L.r (g.xNode i) (g.yNode j) (g.tNode (n + 1)))) :
    0 ≤ lislExplicitStep g A L k uNext n i j := by
  set x := g.xNode i
  set y := g.yNode j
  set t := g.tNode (n + 1)
  set r := L.r x y t
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have h2k2 : 0 < 2 * k ^ 2 := by positivity
  have h0 : bilinearInterp g uNext x y = uNext i j := bilinearInterp_node_eq g uNext i j
  have hsum_ge : -(P : ℝ) / k ^ 2 * uNext i j ≤
      lislSpatialOp (A x y t) (L.b₁ x y t) (L.b₂ x y t) k (bilinearInterp g uNext) x y := by
    rw [lislSpatialOp_def]
    have hterm : ∀ p : Fin P, -uNext i j / k ^ 2 ≤
        (bilinearInterp g uNext
            (x + k * (A x y t p).1 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₁ x y t else 0)
            (y + k * (A x y t p).2 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₂ x y t else 0) -
          2 * bilinearInterp g uNext x y +
          bilinearInterp g uNext
            (x - k * (A x y t p).1 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₁ x y t else 0)
            (y - k * (A x y t p).2 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₂ x y t else 0)) /
          (2 * k ^ 2) := by
      intro p
      set xp := x + k * (A x y t p).1 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₁ x y t else 0
      set yp := y + k * (A x y t p).2 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₂ x y t else 0
      set xm := x - k * (A x y t p).1 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₁ x y t else 0
      set ym := y - k * (A x y t p).2 + if (p : ℕ) + 1 = P then k ^ 2 * L.b₂ x y t else 0
      have h1 : 0 ≤ bilinearInterp g uNext xp yp := bilinearInterp_nonneg g hu xp yp
      have h2 : 0 ≤ bilinearInterp g uNext xm ym := bilinearInterp_nonneg g hu xm ym
      rw [h0]
      rw [show -uNext i j / k ^ 2 = (-2 * uNext i j) / (2 * k ^ 2) by field_simp [hk.ne']]
      exact div_le_div_of_nonneg_right (by linarith) h2k2.le
    calc
      -(P : ℝ) / k ^ 2 * uNext i j = ∑ _p : Fin P, (-uNext i j / k ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun p _ ↦ hterm p
  rw [satisfiesLISLCFL_def, sub_zero, one_mul] at hcfl
  rw [lislExplicitStep_def]
  change uNext i j +
      g.dt * (lislSpatialOp (A x y t) (L.b₁ x y t) (L.b₂ x y t) k (bilinearInterp g uNext) x y -
        r * uNext i j) ≥ 0
  have h1 : uNext i j * (1 - g.dt * ((P : ℝ) / k ^ 2 + r)) ≤
      uNext i j + g.dt *
        (lislSpatialOp (A x y t) (L.b₁ x y t) (L.b₂ x y t) k (bilinearInterp g uNext) x y -
          r * uNext i j) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge g.dt_pos.le
    linarith [show uNext i j * (1 - g.dt * ((P : ℝ) / k ^ 2 + r)) =
      uNext i j + g.dt * (-(P : ℝ) / k ^ 2 * uNext i j - r * uNext i j) by ring]
  exact (mul_nonneg (hu i j) (sub_nonneg.mpr hcfl)).trans h1

/-! ### 3. Exact Anisotropic Mixed-Derivative PDE Models -/

/-- Exact backward parabolic operator for the anisotropic Dirichlet benchmark on `(0, 1)² × [0, 1)`:
`σ₁ = x y t`, `σ₂ = x y t + 1`, `ρ = 1`, `b₁ = b₂ = 0`,
`r = 1 + (1/2) x² y² t² + (1/2) (x y t + 1)² + x y t (x y t + 1)`. -/
noncomputable def dirichletTestOp : ParabolicOperator where
  σ₁ x y t := x * y * t
  σ₂ x y t := x * y * t + 1
  ρ _ _ _ := 1
  b₁ _ _ _ := 0
  b₂ _ _ _ := 0
  r x y t := 1 + (1 / 2 : ℝ) * x ^ 2 * y ^ 2 * t ^ 2 + (1 / 2 : ℝ) * (x * y * t + 1) ^ 2 +
    x * y * t * (x * y * t + 1)

/-- Exact analytical solution `f(x, y, t) = exp(t + x + y)` for `dirichletTestOp`. -/
noncomputable def dirichletTestSol (x y t : ℝ) : ℝ :=
  Real.exp (t + x + y)

/-- Coefficient admissibility of `dirichletTestOp` on `[0, 1] × [0, 1] × [0, 1]`. -/
theorem dirichletTestOp_admissible :
    dirichletTestOp.AdmissibleOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, y, t⟩ ⟨⟨hx0, _⟩, ⟨hy0, _⟩, ⟨ht0, _⟩⟩
  refine ⟨?_, ?_, ⟨by dsimp [dirichletTestOp]; norm_num, le_rfl⟩, ?_⟩
  · dsimp [dirichletTestOp]; positivity
  · dsimp [dirichletTestOp]; positivity
  · dsimp [dirichletTestOp]; positivity

/-- The covariance matrix `A Aᵀ` of `dirichletTestOp` at `(1, 1, 1)` is `[[1, 2], [2, 4]]`, which
fails diagonal dominance (`σ₁² = 1 < 2 = |ρ σ₁ σ₂|`). -/
theorem dirichletTest_not_diagDominant :
    dirichletTestOp.σ₁ 1 1 1 ^ 2 <
      |dirichletTestOp.ρ 1 1 1 * dirichletTestOp.σ₁ 1 1 1 * dirichletTestOp.σ₂ 1 1 1| := by
  dsimp [dirichletTestOp]; norm_num

private lemma deriv_exp_add_const (c : ℝ) (x : ℝ) :
    deriv (fun u : ℝ ↦ Real.exp (u + c)) x = Real.exp (x + c) := by
  simp

/-- Exact PDE satisfaction of `dirichletTestSol` for `dirichletTestOp` on `(0, 1)² × [0, 1)`. -/
theorem dirichletTestSol_isSolution :
    IsBackwardPDESolution dirichletTestOp (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) 1 dirichletTestSol := by
  intro x y t _ _
  have hpt : partialT dirichletTestSol x y t = Real.exp (t + x + y) := by
    rw [partialT_def]
    have heq : (fun s ↦ dirichletTestSol x y s) = fun s ↦ Real.exp (s + (x + y)) := by
      ext s; simp [dirichletTestSol]; ring_nf
    rw [heq, deriv_exp_add_const]; ring_nf
  have hpx : partialX dirichletTestSol x y t = Real.exp (t + x + y) := by
    rw [partialX_def]
    have heq : (fun u ↦ dirichletTestSol u y t) = fun u ↦ Real.exp (u + (t + y)) := by
      ext u; simp [dirichletTestSol]; ring_nf
    rw [heq, deriv_exp_add_const]; ring_nf
  have hpy : partialY dirichletTestSol x y t = Real.exp (t + x + y) := by
    rw [partialY_def]
    have heq : (fun v ↦ dirichletTestSol x v t) = fun v ↦ Real.exp (v + (t + x)) := by
      ext v; simp [dirichletTestSol]; ring_nf
    rw [heq, deriv_exp_add_const]; ring_nf
  have hpxx : partialXX dirichletTestSol x y t = Real.exp (t + x + y) := by
    rw [partialXX_def]
    have heq : (fun u ↦ partialX dirichletTestSol u y t) = fun u ↦ Real.exp (u + (t + y)) := by
      ext u
      have heq1 : (fun w ↦ dirichletTestSol w y t) = fun w ↦ Real.exp (w + (t + y)) := by
        ext w; simp [dirichletTestSol]; ring_nf
      rw [partialX_def, heq1, deriv_exp_add_const]
    rw [heq, deriv_exp_add_const]; ring_nf
  have hpyy : partialYY dirichletTestSol x y t = Real.exp (t + x + y) := by
    rw [partialYY_def]
    have heq : (fun v ↦ partialY dirichletTestSol x v t) = fun v ↦ Real.exp (v + (t + x)) := by
      ext v
      have heq1 : (fun w ↦ dirichletTestSol x w t) = fun w ↦ Real.exp (w + (t + x)) := by
        ext w; simp [dirichletTestSol]; ring_nf
      rw [partialY_def, heq1, deriv_exp_add_const]
    rw [heq, deriv_exp_add_const]; ring_nf
  have hpxy : partialXY dirichletTestSol x y t = Real.exp (t + x + y) := by
    rw [partialXY_def]
    have heq : (fun u ↦ partialY dirichletTestSol u y t) = fun u ↦ Real.exp (u + (t + y)) := by
      ext u
      have heq1 : (fun w ↦ dirichletTestSol u w t) = fun w ↦ Real.exp (w + (t + u)) := by
        ext w; simp [dirichletTestSol]; ring_nf
      rw [partialY_def, heq1, deriv_exp_add_const]; ring_nf
    rw [heq, deriv_exp_add_const]; ring_nf
  rw [parabolicDifferentialOp_def, hpt, hpx, hpy, hpxx, hpyy, hpxy]
  dsimp [dirichletTestOp, dirichletTestSol]
  ring

/-- Exact backward parabolic operator for the anisotropic homogeneous Neumann benchmark on
`(0, 1)² × [0, 1)`. -/
noncomputable def neumannTestOp : ParabolicOperator where
  σ₁ x _ _ := x / (2 * Real.pi)
  σ₂ x y _ := Real.sin (Real.pi * x - Real.pi / 2) ^ 2 *
    Real.sin (Real.pi * y - Real.pi / 2) ^ 2 / (2 * Real.pi)
  ρ _ _ _ := 1
  b₁ _ _ _ := 0
  b₂ _ _ _ := 0
  r x y _ := 1 - (1 / 8 : ℝ) * x ^ 2 -
    (1 / 8 : ℝ) * Real.sin (Real.pi * x - Real.pi / 2) ^ 4 *
      Real.sin (Real.pi * y - Real.pi / 2) ^ 4 +
    (1 / 4 : ℝ) * x * Real.sin (Real.pi * x - Real.pi / 2) *
      Real.sin (Real.pi * y - Real.pi / 2) *
      Real.cos (Real.pi * x - Real.pi / 2) * Real.cos (Real.pi * y - Real.pi / 2)

/-- Exact analytical solution `f(x, y, t) = exp(t) sin(π x - π/2) sin(π y - π/2)` for
`neumannTestOp`. -/
noncomputable def neumannTestSol (x y t : ℝ) : ℝ :=
  Real.exp t * Real.sin (Real.pi * x - Real.pi / 2) * Real.sin (Real.pi * y - Real.pi / 2)

/-- Coefficient admissibility of `neumannTestOp` on `[0, 1] × [0, 1] × [0, 1]`. -/
theorem neumannTestOp_admissible :
    neumannTestOp.AdmissibleOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, y, t⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, _⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ⟨by dsimp [neumannTestOp]; norm_num, le_rfl⟩, ?_⟩
  · dsimp [neumannTestOp]; positivity
  · dsimp [neumannTestOp]; positivity
  · dsimp [neumannTestOp]
    set sx := Real.sin (Real.pi * x - Real.pi / 2)
    set sy := Real.sin (Real.pi * y - Real.pi / 2)
    set cx := Real.cos (Real.pi * x - Real.pi / 2)
    set cy := Real.cos (Real.pi * y - Real.pi / 2)
    have hsx : |sx| ≤ 1 := Real.abs_sin_le_one _
    have hsy : |sy| ≤ 1 := Real.abs_sin_le_one _
    have hcx : |cx| ≤ 1 := Real.abs_cos_le_one _
    have hcy : |cy| ≤ 1 := Real.abs_cos_le_one _
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hsx4 : sx ^ 4 ≤ 1 := by
      have h1 : sx ^ 2 ≤ 1 := by nlinarith [abs_le.mp hsx]
      nlinarith [sq_nonneg sx]
    have hsy4 : sy ^ 4 ≤ 1 := by
      have h1 : sy ^ 2 ≤ 1 := by nlinarith [abs_le.mp hsy]
      nlinarith [sq_nonneg sy]
    have hprod_abs : |x * sx * sy * cx * cy| ≤ 1 := by
      simp only [abs_mul, abs_of_nonneg hx0]
      have h1 : x * |sx| ≤ 1 := by nlinarith [abs_nonneg sx]
      have h2 : |sy| * |cx| ≤ 1 := by nlinarith [abs_nonneg sy, abs_nonneg cx]
      have h3 : x * |sx| * |sy| * |cx| ≤ 1 := by
        calc x * |sx| * |sy| * |cx| = (x * |sx|) * (|sy| * |cx|) := by ring
          _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      calc x * |sx| * |sy| * |cx| * |cy| ≤ 1 * 1 := mul_le_mul h3 hcy (abs_nonneg cy) zero_le_one
        _ = 1 := one_mul 1
    have hprod_ge : -1 ≤ x * sx * sy * cx * cy := (abs_le.mp hprod_abs).1
    nlinarith [sq_nonneg (sx ^ 2), sq_nonneg (sy ^ 2)]

private lemma neumannTestSol_partialX (x y t : ℝ) :
    partialX neumannTestSol x y t =
      Real.pi * Real.exp t * Real.cos (Real.pi * x - Real.pi / 2) *
        Real.sin (Real.pi * y - Real.pi / 2) := by
  have hd : HasDerivAt (fun u : ℝ ↦ neumannTestSol u y t)
      (Real.exp t * (Real.cos (Real.pi * x - Real.pi / 2) * (Real.pi * 1)) *
        Real.sin (Real.pi * y - Real.pi / 2)) x := by
    have hlin := ((hasDerivAt_id x).const_mul Real.pi).sub_const (Real.pi / 2)
    exact (((Real.hasDerivAt_sin (Real.pi * x - Real.pi / 2)).comp x hlin).const_mul
      (Real.exp t)).mul_const _
  rw [partialX_def, hd.deriv]; ring

private lemma neumannTestSol_partialY (x y t : ℝ) :
    partialY neumannTestSol x y t =
      Real.pi * Real.exp t * Real.sin (Real.pi * x - Real.pi / 2) *
        Real.cos (Real.pi * y - Real.pi / 2) := by
  have hd : HasDerivAt (fun v : ℝ ↦ neumannTestSol x v t)
      (Real.exp t * Real.sin (Real.pi * x - Real.pi / 2) *
        (Real.cos (Real.pi * y - Real.pi / 2) * (Real.pi * 1))) y := by
    have hlin := ((hasDerivAt_id y).const_mul Real.pi).sub_const (Real.pi / 2)
    exact ((Real.hasDerivAt_sin (Real.pi * y - Real.pi / 2)).comp y hlin).const_mul
      (Real.exp t * Real.sin (Real.pi * x - Real.pi / 2))
  rw [partialY_def, hd.deriv]; ring

/-- Homogeneous Neumann boundary condition `∂f / ∂n = 0` on `∂((0, 1)²) × [0, 1]` for
`neumannTestSol`. -/
theorem neumannTestSol_isHomogeneousNeumannBC :
    IsHomogeneousNeumannBC 0 1 0 1 1 neumannTestSol := by
  intro t _
  refine ⟨fun y _ ↦ ⟨?_, ?_⟩, fun x _ ↦ ⟨?_, ?_⟩⟩
  · rw [neumannTestSol_partialX]; simp [Real.cos_neg]
  · rw [neumannTestSol_partialX, show Real.pi * 1 - Real.pi / 2 = Real.pi / 2 by ring]; simp
  · rw [neumannTestSol_partialY]; simp [Real.cos_neg]
  · rw [neumannTestSol_partialY, show Real.pi * 1 - Real.pi / 2 = Real.pi / 2 by ring]; simp

/-- Exact PDE satisfaction of `neumannTestSol` for `neumannTestOp` on `(0, 1)² × [0, 1)`. -/
theorem neumannTestSol_isSolution :
    IsBackwardPDESolution neumannTestOp (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) 1 neumannTestSol := by
  intro x y t _ _
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpt : partialT neumannTestSol x y t = neumannTestSol x y t := by
    have hd : HasDerivAt (fun s ↦ neumannTestSol x y s)
        (Real.exp t * Real.sin (Real.pi * x - Real.pi / 2) *
          Real.sin (Real.pi * y - Real.pi / 2)) t :=
      ((Real.hasDerivAt_exp t).mul_const _).mul_const _
    rw [partialT_def, hd.deriv]; rfl
  have hpxx : partialXX neumannTestSol x y t = -Real.pi ^ 2 * neumannTestSol x y t := by
    rw [partialXX_def]
    have hfn : (fun u ↦ partialX neumannTestSol u y t) = fun u ↦
        Real.pi * Real.exp t * Real.cos (Real.pi * u - Real.pi / 2) *
          Real.sin (Real.pi * y - Real.pi / 2) := by
      ext u; exact neumannTestSol_partialX u y t
    rw [hfn]
    have hd : HasDerivAt (fun u ↦ Real.pi * Real.exp t *
        Real.cos (Real.pi * u - Real.pi / 2) * Real.sin (Real.pi * y - Real.pi / 2))
        (Real.pi * Real.exp t * (-Real.sin (Real.pi * x - Real.pi / 2) * (Real.pi * 1)) *
          Real.sin (Real.pi * y - Real.pi / 2)) x := by
      have hlin := ((hasDerivAt_id x).const_mul Real.pi).sub_const (Real.pi / 2)
      exact (((Real.hasDerivAt_cos (Real.pi * x - Real.pi / 2)).comp x hlin).const_mul
        (Real.pi * Real.exp t)).mul_const _
    rw [hd.deriv]; dsimp [neumannTestSol]; ring
  have hpyy : partialYY neumannTestSol x y t = -Real.pi ^ 2 * neumannTestSol x y t := by
    rw [partialYY_def]
    have hfn : (fun v ↦ partialY neumannTestSol x v t) = fun v ↦
        Real.pi * Real.exp t * Real.sin (Real.pi * x - Real.pi / 2) *
          Real.cos (Real.pi * v - Real.pi / 2) := by
      ext v; exact neumannTestSol_partialY x v t
    rw [hfn]
    have hd : HasDerivAt (fun v ↦ Real.pi * Real.exp t *
        Real.sin (Real.pi * x - Real.pi / 2) * Real.cos (Real.pi * v - Real.pi / 2))
        (Real.pi * Real.exp t * Real.sin (Real.pi * x - Real.pi / 2) *
          (-Real.sin (Real.pi * y - Real.pi / 2) * (Real.pi * 1))) y := by
      have hlin := ((hasDerivAt_id y).const_mul Real.pi).sub_const (Real.pi / 2)
      exact ((Real.hasDerivAt_cos (Real.pi * y - Real.pi / 2)).comp y hlin).const_mul
        (Real.pi * Real.exp t * Real.sin (Real.pi * x - Real.pi / 2))
    rw [hd.deriv]; dsimp [neumannTestSol]; ring
  have hpxy : partialXY neumannTestSol x y t =
      Real.pi ^ 2 * Real.exp t * Real.cos (Real.pi * x - Real.pi / 2) *
        Real.cos (Real.pi * y - Real.pi / 2) := by
    rw [partialXY_def]
    have hfn : (fun u ↦ partialY neumannTestSol u y t) = fun u ↦
        Real.pi * Real.exp t * Real.sin (Real.pi * u - Real.pi / 2) *
          Real.cos (Real.pi * y - Real.pi / 2) := by
      ext u; exact neumannTestSol_partialY u y t
    rw [hfn]
    have hd : HasDerivAt (fun u ↦ Real.pi * Real.exp t *
        Real.sin (Real.pi * u - Real.pi / 2) * Real.cos (Real.pi * y - Real.pi / 2))
        (Real.pi * Real.exp t * (Real.cos (Real.pi * x - Real.pi / 2) * (Real.pi * 1)) *
          Real.cos (Real.pi * y - Real.pi / 2)) x := by
      have hlin := ((hasDerivAt_id x).const_mul Real.pi).sub_const (Real.pi / 2)
      exact (((Real.hasDerivAt_sin (Real.pi * x - Real.pi / 2)).comp x hlin).const_mul
        (Real.pi * Real.exp t)).mul_const _
    rw [hd.deriv]; ring
  rw [parabolicDifferentialOp_def, hpt, hpxx, hpyy, hpxy]
  dsimp [neumannTestOp, neumannTestSol]
  field_simp [hpi]
  ring

/-- Exact backward parabolic operator for the anisotropic doubly periodic benchmark on
`(0, 1)² × [0, 1)`. -/
noncomputable def periodicTestOp : ParabolicOperator where
  σ₁ x y _ := Real.cos (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 / (4 * Real.pi)
  σ₂ x y _ := Real.sin (2 * Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * y) ^ 2 / (4 * Real.pi)
  ρ _ _ _ := 1
  b₁ x y _ := Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) / (2 * Real.pi)
  b₂ x y _ := -(Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * x) / (2 * Real.pi))
  r x y _ := 1 - (1 / 8 : ℝ) * Real.cos (2 * Real.pi * x) ^ 4 * Real.cos (2 * Real.pi * y) ^ 4 -
    (1 / 8 : ℝ) * Real.sin (2 * Real.pi * x) ^ 4 * Real.sin (2 * Real.pi * y) ^ 4 +
    (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
      Real.cos (2 * Real.pi * x) ^ 3 * Real.cos (2 * Real.pi * y) ^ 3

/-- Exact analytical solution `f(x, y, t) = exp(t) sin(2π x) sin(2π y)` for `periodicTestOp`. -/
noncomputable def periodicTestSol (x y t : ℝ) : ℝ :=
  Real.exp t * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)

/-- Double spatial periodicity of `periodicTestSol` with periods `L_x = L_y = 1`. -/
theorem periodicTestSol_isPeriodicXY : IsPeriodicXY 1 1 periodicTestSol := by
  intro x y t m n
  dsimp [periodicTestSol]
  have hx : 2 * Real.pi * (x + (m : ℝ) * 1) = 2 * Real.pi * x + (m : ℤ) * (2 * Real.pi) := by ring
  have hy : 2 * Real.pi * (y + (n : ℝ) * 1) = 2 * Real.pi * y + (n : ℤ) * (2 * Real.pi) := by ring
  rw [hx, hy, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Coefficient admissibility of `periodicTestOp` on `[0, 1] × [0, 1] × [0, 1]`. -/
theorem periodicTestOp_admissible :
    periodicTestOp.AdmissibleOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, y, t⟩ _
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ⟨by dsimp [periodicTestOp]; norm_num, le_rfl⟩, ?_⟩
  · dsimp [periodicTestOp]; positivity
  · dsimp [periodicTestOp]; positivity
  · dsimp [periodicTestOp]
    set cx := Real.cos (2 * Real.pi * x)
    set cy := Real.cos (2 * Real.pi * y)
    set sx := Real.sin (2 * Real.pi * x)
    set sy := Real.sin (2 * Real.pi * y)
    have hcx2 : cx ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * x))]
    have hcy2 : cy ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * y))]
    have hsx2 : sx ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * x))]
    have hsy2 : sy ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * y))]
    have hcx4 : cx ^ 4 ≤ 1 := by nlinarith [sq_nonneg cx]
    have hcy4 : cy ^ 4 ≤ 1 := by nlinarith [sq_nonneg cy]
    have hsx4 : sx ^ 4 ≤ 1 := by nlinarith [sq_nonneg sx]
    have hsy4 : sy ^ 4 ≤ 1 := by nlinarith [sq_nonneg sy]
    have hprod_abs : |sx * sy * cx ^ 3 * cy ^ 3| ≤ 1 := by
      simp only [abs_mul, abs_pow]
      have h1 : |sx| * |sy| ≤ 1 := by
        nlinarith [Real.abs_sin_le_one (2 * Real.pi * x), Real.abs_sin_le_one (2 * Real.pi * y),
          abs_nonneg sx, abs_nonneg sy]
      have h2 : |cx| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg cx) (Real.abs_cos_le_one _)
      have h3 : |cy| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg cy) (Real.abs_cos_le_one _)
      have h12 : |sx| * |sy| * |cx| ^ 3 ≤ 1 :=
        (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h12 h3 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have hprod_ge : -1 ≤ sx * sy * cx ^ 3 * cy ^ 3 := (abs_le.mp hprod_abs).1
    nlinarith [sq_nonneg (cx ^ 2), sq_nonneg (cy ^ 2), sq_nonneg (sx ^ 2), sq_nonneg (sy ^ 2)]

private lemma periodicTestSol_partialX (x y t : ℝ) :
    partialX periodicTestSol x y t =
      2 * Real.pi * Real.exp t * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by
  have hd : HasDerivAt (fun w : ℝ ↦ periodicTestSol w y t)
      (Real.exp t * (Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1)) *
        Real.sin (2 * Real.pi * y)) x := by
    have hlin := (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin).const_mul
      (Real.exp t)).mul_const _
  rw [partialX_def, hd.deriv]; ring

private lemma periodicTestSol_partialY (x y t : ℝ) :
    partialY periodicTestSol x y t =
      2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) := by
  have hd : HasDerivAt (fun w : ℝ ↦ periodicTestSol x w t)
      (Real.exp t * Real.sin (2 * Real.pi * x) *
        (Real.cos (2 * Real.pi * y) * (2 * Real.pi * 1))) y := by
    have hlin := (hasDerivAt_id y).const_mul (2 * Real.pi)
    exact ((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y hlin).const_mul
      (Real.exp t * Real.sin (2 * Real.pi * x))
  rw [partialY_def, hd.deriv]; ring

/-- Exact PDE satisfaction of `periodicTestSol` for `periodicTestOp` on all of `ℝ² × [0, 1)`. -/
theorem periodicTestSol_isSolution :
    IsBackwardPDESolution periodicTestOp Set.univ 1 periodicTestSol := by
  intro x y t _ _
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpt : partialT periodicTestSol x y t = periodicTestSol x y t := by
    have hd : HasDerivAt (fun s ↦ periodicTestSol x y s)
        (Real.exp t * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)) t :=
      ((Real.hasDerivAt_exp t).mul_const _).mul_const _
    rw [partialT_def, hd.deriv]; rfl
  have hpx := periodicTestSol_partialX x y t
  have hpy := periodicTestSol_partialY x y t
  have hpxx : partialXX periodicTestSol x y t = -4 * Real.pi ^ 2 * periodicTestSol x y t := by
    rw [partialXX_def]
    have hfn : (fun u ↦ partialX periodicTestSol u y t) = fun u ↦
        2 * Real.pi * Real.exp t * Real.cos (2 * Real.pi * u) * Real.sin (2 * Real.pi * y) := by
      ext u; exact periodicTestSol_partialX u y t
    rw [hfn]
    have hd : HasDerivAt (fun u ↦ 2 * Real.pi * Real.exp t *
        Real.cos (2 * Real.pi * u) * Real.sin (2 * Real.pi * y))
        (2 * Real.pi * Real.exp t * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi * 1)) *
          Real.sin (2 * Real.pi * y)) x := by
      have hlin := (hasDerivAt_id x).const_mul (2 * Real.pi)
      exact (((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin).const_mul
        (2 * Real.pi * Real.exp t)).mul_const _
    rw [hd.deriv]; dsimp [periodicTestSol]; ring
  have hpyy : partialYY periodicTestSol x y t = -4 * Real.pi ^ 2 * periodicTestSol x y t := by
    rw [partialYY_def]
    have hfn : (fun v ↦ partialY periodicTestSol x v t) = fun v ↦
        2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * v) := by
      ext v; exact periodicTestSol_partialY x v t
    rw [hfn]
    have hd : HasDerivAt (fun v ↦ 2 * Real.pi * Real.exp t *
        Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * v))
        (2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * x) *
          (-Real.sin (2 * Real.pi * y) * (2 * Real.pi * 1))) y := by
      have hlin := (hasDerivAt_id y).const_mul (2 * Real.pi)
      exact ((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y hlin).const_mul
        (2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * x))
    rw [hd.deriv]; dsimp [periodicTestSol]; ring
  have hpxy : partialXY periodicTestSol x y t =
      4 * Real.pi ^ 2 * Real.exp t * Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) := by
    rw [partialXY_def]
    have hfn : (fun u ↦ partialY periodicTestSol u y t) = fun u ↦
        2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * u) * Real.cos (2 * Real.pi * y) := by
      ext u; exact periodicTestSol_partialY u y t
    rw [hfn]
    have hd : HasDerivAt (fun u ↦ 2 * Real.pi * Real.exp t *
        Real.sin (2 * Real.pi * u) * Real.cos (2 * Real.pi * y))
        (2 * Real.pi * Real.exp t * (Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1)) *
          Real.cos (2 * Real.pi * y)) x := by
      have hlin := (hasDerivAt_id x).const_mul (2 * Real.pi)
      exact (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin).const_mul
        (2 * Real.pi * Real.exp t)).mul_const _
    rw [hd.deriv]; ring
  rw [parabolicDifferentialOp_def, hpt, hpx, hpy, hpxx, hpyy, hpxy]
  dsimp [periodicTestOp, periodicTestSol]
  field_simp [hpi]
  ring

end Papers.arxiv_2601_10977
