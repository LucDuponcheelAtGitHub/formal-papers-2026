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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple
public import Papers.arxiv_2601_10977.InterpolationAndTaylor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Stopping-Time Dirichlet Scheme and M-Matrix Stability

This module formalizes the uniform stopping-time scheme and its linear-system stability properties
for two-dimensional backward parabolic equations with Dirichlet boundary conditions
(`arXiv:2601.10977v1`, Section 2.1):

1. **Uniform stopping time**: `uniformBranchExitInc`, `uniformStopInc`, positivity in `g.rectOmega`,
   closed-domain endpoint containment in `g.closedOmega`, and boundary-exit witness when
   `uniformStopInc < g.dt`.
2. **Implicit coupling system and M-matrix theory**: `uniformCouplingMatrix`, `uniformStopMatrix`,
   `uniformStopRHS`, `uniformTimeStepSystem`, strict row diagonal dominance with margin at least
   `1 / 4`, Varah's inverse `ℓ_∞` bound, Z-matrix, P-matrix, nonsingular M-matrix, and
   monotonicity properties.
3. **Uniform scheme, positivity, and unconditional `L^∞` stability**: `uniformStopStep`,
   `uniformStopScheme`, equivalence with the symmetric update equation, positivity preservation,
   and sharp `L^∞` nonexpansivity.

Local quadrature consistency and global `O(Δt)` convergence estimates for this scheme are proved in
`Papers.arxiv_2601_10977.DirichletUniformConv`.

## Main declarations

- `Papers.arxiv_2601_10977.uniformBranchExitInc`,
  `Papers.arxiv_2601_10977.uniformStopInc`,
  `Papers.arxiv_2601_10977.exists_branch_not_mem_rectOmega_of_uniformStopInc_lt`.
- `Papers.arxiv_2601_10977.uniformStopMatrix`,
  `Papers.arxiv_2601_10977.uniformTimeStepSystem`,
  `Papers.arxiv_2601_10977.uniformStopMatrix_isNonsingularMMatrix`,
  `Papers.arxiv_2601_10977.uniformStopMatrix_isMonotone`.
- `Papers.arxiv_2601_10977.uniformStopStep`,
  `Papers.arxiv_2601_10977.uniformStopScheme`,
  `Papers.arxiv_2601_10977.uniformStopScheme_nonneg`,
  `Papers.arxiv_2601_10977.uniformStopScheme_sup_le`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1,
  uniform stopping-time Dirichlet scheme, M-matrix structure, positivity, and `L^∞` stability).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open scoped Matrix
open Set

/-! ### 1. Interior Grid Predicates and Uniform Stopping Time -/

/-- Interior spatial grid-index predicate `(1 ≤ i < M₁) ∧ (1 ≤ j < M₂)`. -/
def uniformIsInteriorIdx (g : SpaceTimeGrid) (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) : Prop :=
  1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < g.M₁ ∧ 1 ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < g.M₂

/-- Definitional expansion of `uniformIsInteriorIdx`. -/
theorem uniformIsInteriorIdx_def (g : SpaceTimeGrid) (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    uniformIsInteriorIdx g p ↔
      1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < g.M₁ ∧ 1 ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < g.M₂ :=
  Iff.rfl

/-- A grid index `(i, j)` is interior iff `(g.xNode i, g.yNode j) ∈ g.rectOmega`. -/
theorem uniformIsInteriorIdx_iff_mem_rectOmega (g : SpaceTimeGrid)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    uniformIsInteriorIdx g p ↔ (g.xNode p.1, g.yNode p.2) ∈ g.rectOmega := by
  constructor
  · intro hp
    exact ⟨g.xNode_mem_Ioo hp.1 hp.2.1, g.yNode_mem_Ioo hp.2.2.1 hp.2.2.2⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [SpaceTimeGrid.xNode_def] at hx0 hx1
    rw [SpaceTimeGrid.yNode_def] at hy0 hy1
    have hx_pos : (0 : ℝ) < (p.1 : ℕ) := by
      nlinarith [g.h₁_pos]
    have hy_pos : (0 : ℝ) < (p.2 : ℕ) := by
      nlinarith [g.h₂_pos]
    have hx_lt : ((p.1 : ℕ) : ℝ) < g.M₁ := by
      have hm := g.xNode_M₁
      rw [SpaceTimeGrid.xNode_def] at hm
      have : ((p.1 : ℕ) : ℝ) * g.h₁ < (g.M₁ : ℝ) * g.h₁ := by linarith
      exact lt_of_mul_lt_mul_right this g.h₁_pos.le
    have hy_lt : ((p.2 : ℕ) : ℝ) < g.M₂ := by
      have hm := g.yNode_M₂
      rw [SpaceTimeGrid.yNode_def] at hm
      have : ((p.2 : ℕ) : ℝ) * g.h₂ < (g.M₂ : ℝ) * g.h₂ := by linarith
      exact lt_of_mul_lt_mul_right this g.h₂_pos.le
    exact ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hx_pos), Nat.cast_lt.mp hx_lt,
      Nat.succ_le_of_lt (Nat.cast_pos.mp hy_pos), Nat.cast_lt.mp hy_lt⟩

/-- Any grid node `(g.xNode p.1, g.yNode p.2)` lies in `g.closedOmega`. -/
theorem gridNode_mem_closedOmega (g : SpaceTimeGrid) (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    (g.xNode p.1, g.yNode p.2) ∈ g.closedOmega :=
  ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp p.1.isLt),
    g.yNode_mem_Icc (Nat.lt_succ_iff.mp p.2.isLt)⟩

/-- Branch `x`-coordinate propagated from `(x, y, t)` over stopping increment `ds`. -/
noncomputable def uniformBranchX (L : ParabolicOperator) (x y t ds : ℝ) (k : Fin 4) : ℝ :=
  branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) ds x k

/-- Definitional expansion of `uniformBranchX`. -/
theorem uniformBranchX_def (L : ParabolicOperator) (x y t ds : ℝ) (k : Fin 4) :
    uniformBranchX L x y t ds k = branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) ds x k :=
  rfl

/-- Branch `y`-coordinate propagated from `(x, y, t)` over stopping increment `ds`. -/
noncomputable def uniformBranchY (L : ParabolicOperator) (x y t ds : ℝ) (k : Fin 4) : ℝ :=
  branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) ds y k

/-- Definitional expansion of `uniformBranchY`. -/
theorem uniformBranchY_def (L : ParabolicOperator) (x y t ds : ℝ) (k : Fin 4) :
    uniformBranchY L x y t ds k = branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) ds y k :=
  rfl

private lemma uniformBranchX_zero (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    uniformBranchX L x y t 0 k = x := by
  rw [uniformBranchX_def, branchX_zero]

private lemma uniformBranchY_zero (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    uniformBranchY L x y t 0 k = y := by
  rw [uniformBranchY_def, branchY_zero]

private lemma continuous_uniformBranch (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    Continuous fun s : ℝ ↦ (uniformBranchX L x y t s k, uniformBranchY L x y t s k) := by
  have hx : Continuous fun s : ℝ ↦ uniformBranchX L x y t s k := by
    simpa only [uniformBranchX_def] using
      continuous_branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) x k
  have hy : Continuous fun s : ℝ ↦ uniformBranchY L x y t s k := by
    simpa only [uniformBranchY_def] using
      continuous_branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) y k
  exact hx.prodMk hy

/-- Set of candidate exit increments in `[0, Δt]` augmented with `{Δt}` for branch `k`. -/
noncomputable def uniformBranchExitSet (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : Set ℝ :=
  {g.dt} ∪ {s ∈ Icc (0 : ℝ) g.dt |
    (uniformBranchX L x y t s k, uniformBranchY L x y t s k) ∉ g.rectOmega}

/-- Definitional expansion of `uniformBranchExitSet`. -/
theorem uniformBranchExitSet_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) :
    uniformBranchExitSet g L x y t k =
      {g.dt} ∪ {s ∈ Icc (0 : ℝ) g.dt |
        (uniformBranchX L x y t s k, uniformBranchY L x y t s k) ∉ g.rectOmega} :=
  rfl

private lemma uniformBranchExitSet_nonempty (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : (uniformBranchExitSet g L x y t k).Nonempty :=
  ⟨g.dt, Or.inl rfl⟩

private lemma uniformBranchExitSet_bddBelow (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : BddBelow (uniformBranchExitSet g L x y t k) := by
  refine ⟨0, fun s hs ↦ ?_⟩
  rcases hs with rfl | ⟨hs, _⟩
  · exact g.dt_pos.le
  · exact hs.1

private lemma uniformBranchExitSet_isClosed (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : IsClosed (uniformBranchExitSet g L x y t k) := by
  have hopen : IsOpen g.rectOmega := isOpen_Ioo.prod isOpen_Ioo
  have hpre : IsClosed {s : ℝ |
      (uniformBranchX L x y t s k, uniformBranchY L x y t s k) ∉ g.rectOmega} :=
    (hopen.preimage (continuous_uniformBranch L x y t k)).isClosed_compl
  exact isClosed_singleton.union (isClosed_Icc.inter hpre)

/-- Per-branch exit time increment `τ̂_k = τ_k - t_n ∈ [0, Δt]`, defined as the infimum of
`{Δt}` and exit increments `s ∈ [0, Δt]` where branch `k` leaves `g.rectOmega`. -/
noncomputable def uniformBranchExitInc (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  sInf (uniformBranchExitSet g L x y t k)

/-- Definitional expansion of `uniformBranchExitInc`. -/
theorem uniformBranchExitInc_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) :
    uniformBranchExitInc g L x y t k =
      sInf ({g.dt} ∪ {s ∈ Icc (0 : ℝ) g.dt |
        (uniformBranchX L x y t s k, uniformBranchY L x y t s k) ∉ g.rectOmega}) :=
  rfl

theorem uniformBranchExitInc_mem (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) :
    uniformBranchExitInc g L x y t k ∈ uniformBranchExitSet g L x y t k :=
  (uniformBranchExitSet_isClosed g L x y t k).csInf_mem
    (uniformBranchExitSet_nonempty g L x y t k)
    (uniformBranchExitSet_bddBelow g L x y t k)

theorem uniformBranchExitInc_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : 0 ≤ uniformBranchExitInc g L x y t k :=
  le_csInf (uniformBranchExitSet_nonempty g L x y t k) fun s hs ↦ by
    rcases hs with rfl | ⟨hs, _⟩
    · exact g.dt_pos.le
    · exact hs.1

theorem uniformBranchExitInc_le_dt (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : uniformBranchExitInc g L x y t k ≤ g.dt :=
  csInf_le (uniformBranchExitSet_bddBelow g L x y t k) (Or.inl rfl)

theorem uniformBranchExitInc_pos (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4) :
    0 < uniformBranchExitInc g L x y t k := by
  have hopen : IsOpen g.rectOmega := isOpen_Ioo.prod isOpen_Ioo
  have hcont := continuous_uniformBranch L x y t k
  have h0 : (uniformBranchX L x y t 0 k, uniformBranchY L x y t 0 k) ∈ g.rectOmega := by
    simpa [uniformBranchX_zero, uniformBranchY_zero] using hxy
  have hpre : IsOpen {s : ℝ |
      (uniformBranchX L x y t s k, uniformBranchY L x y t s k) ∈ g.rectOmega} :=
    hopen.preimage hcont
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0
  let ε : ℝ := min (δ / 2) g.dt
  have hεpos : 0 < ε := lt_min (half_pos hδpos) g.dt_pos
  refine hεpos.trans_le (le_csInf (uniformBranchExitSet_nonempty g L x y t k) fun s hs ↦ ?_)
  rcases hs with rfl | ⟨hsIcc, hsOut⟩
  · exact min_le_right _ _
  · by_contra hlt
    push Not at hlt
    have hs_lt : s < δ := lt_of_lt_of_le hlt ((min_le_left _ _).trans (half_le_self hδpos.le))
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hsIcc.1]
      exact hs_lt
    exact hsOut (hball hs_ball)

theorem branch_mem_closedOmega_of_le_uniformBranchExitInc (g : SpaceTimeGrid)
    (L : ParabolicOperator) {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4)
    {s : ℝ} (hs0 : 0 ≤ s) (hsk : s ≤ uniformBranchExitInc g L x y t k) :
    (uniformBranchX L x y t s k, uniformBranchY L x y t s k) ∈ g.closedOmega := by
  have hsub : g.rectOmega ⊆ g.closedOmega := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨Ioo_subset_Icc_self ha, Ioo_subset_Icc_self hb⟩
  have hlt_mem : ∀ u : ℝ, 0 ≤ u → u < uniformBranchExitInc g L x y t k →
      (uniformBranchX L x y t u k, uniformBranchY L x y t u k) ∈ g.rectOmega := by
    intro u hu0 huk
    have hu_dt : u < g.dt := huk.trans_le (uniformBranchExitInc_le_dt g L x y t k)
    by_contra hout
    have hmem : u ∈ uniformBranchExitSet g L x y t k := Or.inr ⟨⟨hu0, hu_dt.le⟩, hout⟩
    exact huk.not_ge (csInf_le (uniformBranchExitSet_bddBelow g L x y t k) hmem)
  rcases lt_or_eq_of_le hsk with hlt | rfl
  · exact hsub (hlt_mem s hs0 hlt)
  · have hpos : 0 < uniformBranchExitInc g L x y t k := uniformBranchExitInc_pos g L hxy t k
    let u : ℕ → ℝ := fun m ↦
      uniformBranchExitInc g L x y t k * (1 - 1 / ((m : ℝ) + 2))
    have hu_tend : Filter.Tendsto u Filter.atTop
        (nhds (uniformBranchExitInc g L x y t k)) := by
      have hdiv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      have hfac : Filter.Tendsto (fun m : ℕ ↦ 1 - (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop
          (nhds (1 - 0)) := tendsto_const_nhds.sub hdiv
      simpa [u] using tendsto_const_nhds.mul hfac
    have hphi_tend : Filter.Tendsto
        (fun m : ℕ ↦ (uniformBranchX L x y t (u m) k, uniformBranchY L x y t (u m) k))
        Filter.atTop (nhds (uniformBranchX L x y t (uniformBranchExitInc g L x y t k) k,
          uniformBranchY L x y t (uniformBranchExitInc g L x y t k) k)) :=
      (continuous_uniformBranch L x y t k).continuousAt.tendsto.comp hu_tend
    have hclosed : IsClosed g.closedOmega := isClosed_Icc.prod isClosed_Icc
    refine hclosed.mem_of_tendsto hphi_tend (Filter.Eventually.of_forall fun m ↦ ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hm_le : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    have hm_pos' : 0 < 1 / ((m : ℝ) + 2) := one_div_pos.mpr hm_pos
    have hu0 : 0 ≤ u m := mul_nonneg hpos.le (by linarith)
    have huk : u m < uniformBranchExitInc g L x y t k := by
      calc
        uniformBranchExitInc g L x y t k * (1 - 1 / ((m : ℝ) + 2))
            < uniformBranchExitInc g L x y t k * 1 :=
          mul_lt_mul_of_pos_left (by linarith) hpos
        _ = uniformBranchExitInc g L x y t k := mul_one _
    exact hsub (hlt_mem (u m) hu0 huk)

theorem branch_not_mem_rectOmega_of_uniformBranchExitInc_lt (g : SpaceTimeGrid)
    (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4)
    (hlt : uniformBranchExitInc g L x y t k < g.dt) :
    (uniformBranchX L x y t (uniformBranchExitInc g L x y t k) k,
      uniformBranchY L x y t (uniformBranchExitInc g L x y t k) k) ∉ g.rectOmega := by
  have hmem := uniformBranchExitInc_mem g L x y t k
  rcases hmem with heq | ⟨_, hout⟩
  · exact absurd heq hlt.ne
  · exact hout

/-- Uniform stopping time increment `τ̂ = min_{k} (τ_k - t_n) ∈ [0, Δt]` shared by all four
branches in the uniform stopping-time scheme. -/
noncomputable def uniformStopInc (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin 4 ↦ uniformBranchExitInc g L x y t k

/-- Definitional expansion of `uniformStopInc`. -/
theorem uniformStopInc_def (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) :
    uniformStopInc g L x y t =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin 4 ↦ uniformBranchExitInc g L x y t k :=
  rfl

theorem uniformStopInc_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) :
    0 ≤ uniformStopInc g L x y t :=
  Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ uniformBranchExitInc_nonneg g L x y t k

theorem uniformStopInc_le_branch (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ)
    (k : Fin 4) : uniformStopInc g L x y t ≤ uniformBranchExitInc g L x y t k :=
  Finset.inf'_le _ (Finset.mem_univ k)

theorem uniformStopInc_le_dt (g : SpaceTimeGrid) (L : ParabolicOperator) (x y t : ℝ) :
    uniformStopInc g L x y t ≤ g.dt :=
  (uniformStopInc_le_branch g L x y t 0).trans (uniformBranchExitInc_le_dt g L x y t 0)

theorem uniformStopInc_pos (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) :
    0 < uniformStopInc g L x y t :=
  (Finset.lt_inf'_iff (H := Finset.univ_nonempty)).mpr fun k _ ↦
    uniformBranchExitInc_pos g L hxy t k

theorem branch_mem_closedOmega_at_uniformStopInc (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4) :
    (uniformBranchX L x y t (uniformStopInc g L x y t) k,
      uniformBranchY L x y t (uniformStopInc g L x y t) k) ∈ g.closedOmega :=
  branch_mem_closedOmega_of_le_uniformBranchExitInc g L hxy t k
    (uniformStopInc_nonneg g L x y t) (uniformStopInc_le_branch g L x y t k)

/-- If `uniformStopInc < Δt`, at least one branch `k₀` reaches the minimum stopping time and its
endpoint lies outside `g.rectOmega` (i.e., on `∂Ω`). -/
theorem exists_branch_not_mem_rectOmega_of_uniformStopInc_lt (g : SpaceTimeGrid)
    (L : ParabolicOperator) {x y t : ℝ} (hlt : uniformStopInc g L x y t < g.dt) :
    ∃ k₀ : Fin 4,
      (uniformBranchX L x y t (uniformStopInc g L x y t) k₀,
        uniformBranchY L x y t (uniformStopInc g L x y t) k₀) ∉ g.rectOmega := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin 4 ↦ uniformBranchExitInc g L x y t k)
  rw [← uniformStopInc_def] at hk₀
  refine ⟨k₀, ?_⟩
  rw [hk₀]
  exact branch_not_mem_rectOmega_of_uniformBranchExitInc_lt g L x y t k₀ (hk₀ ▸ hlt)

/-! ### 2. Implicit Linear System `T F = b`, M-Matrix, and Monotonicity -/

/-- Branch payoff evaluation `U(x, y, t_n + τ̂)` in the uniform stopping-time scheme: uses
space-time trilinear interpolation `ℒ^{st}` (reducing to `ℒ^{sp}` at `t_{n+1}` when `τ̂ = Δt`)
inside `g.rectOmega`, and Dirichlet boundary data `phiBdy` outside `g.rectOmega`. -/
noncomputable def uniformEvalU (g : SpaceTimeGrid) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uCurr uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (tn tauHat x y : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if (x, y) ∈ g.rectOmega then
    trilinearInterp g uCurr uNext ((g.dt - tauHat) / g.dt) x y
  else
    phiBdy x y (tn + tauHat)

/-- Definitional expansion of `uniformEvalU`. -/
theorem uniformEvalU_def (g : SpaceTimeGrid) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uCurr uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (tn tauHat x y : ℝ) :
    uniformEvalU g phiBdy uCurr uNext tn tauHat x y =
      let _ := Classical.propDecidable
      if (x, y) ∈ g.rectOmega then
        trilinearInterp g uCurr uNext ((g.dt - tauHat) / g.dt) x y
      else
        phiBdy x y (tn + tauHat) :=
  rfl

/-- Coupling matrix `P` collecting the implicit time-`t_n` interpolation weights from branches
lying inside `g.rectOmega` when `τ̂ < Δt`. -/
noncomputable def uniformCouplingMatrix (g : SpaceTimeGrid) (L : ParabolicOperator) (n : ℕ) :
    Matrix (Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) (Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun p q ↦
    if uniformIsInteriorIdx g p then
      let xp := g.xNode p.1
      let yp := g.yNode p.2
      let tn := g.tNode n
      let tauHat := uniformStopInc g L xp yp tn
      let alpha := (g.dt - tauHat) / g.dt
      let c := (4 * (1 + L.r xp yp tn * tauHat))⁻¹
      ∑ k : Fin 4,
        let xk := uniformBranchX L xp yp tn tauHat k
        let yk := uniformBranchY L xp yp tn tauHat k
        if (xk, yk) ∈ g.rectOmega then
          c * alpha * bilinearCoeff g xk yk q.1 q.2
        else 0
    else 0

/-- Definitional expansion of `uniformCouplingMatrix`. -/
theorem uniformCouplingMatrix_def (g : SpaceTimeGrid) (L : ParabolicOperator) (n : ℕ) :
    uniformCouplingMatrix g L n =
      let _ := Classical.propDecidable
      Matrix.of fun p q ↦
        if uniformIsInteriorIdx g p then
          let xp := g.xNode p.1
          let yp := g.yNode p.2
          let tn := g.tNode n
          let tauHat := uniformStopInc g L xp yp tn
          let alpha := (g.dt - tauHat) / g.dt
          let c := (4 * (1 + L.r xp yp tn * tauHat))⁻¹
          ∑ k : Fin 4,
            let xk := uniformBranchX L xp yp tn tauHat k
            let yk := uniformBranchY L xp yp tn tauHat k
            if (xk, yk) ∈ g.rectOmega then
              c * alpha * bilinearCoeff g xk yk q.1 q.2
            else 0
        else 0 :=
  rfl

/-- System matrix `T = I - P` for one backward step of the uniform stopping-time scheme. -/
noncomputable def uniformStopMatrix (g : SpaceTimeGrid) (L : ParabolicOperator) (n : ℕ) :
    Matrix (Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) (Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) ℝ :=
  1 - uniformCouplingMatrix g L n

/-- Definitional expansion of `uniformStopMatrix`. -/
theorem uniformStopMatrix_def (g : SpaceTimeGrid) (L : ParabolicOperator) (n : ℕ) :
    uniformStopMatrix g L n = 1 - uniformCouplingMatrix g L n :=
  rfl

/-- Right-hand side vector `b` collecting explicit `t_{n+1}` and Dirichlet boundary contributions
for the uniform stopping-time system `T *ᵥ F = b`. -/
noncomputable def uniformStopRHS (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ) :
    (Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) → ℝ :=
  let _ := Classical.propDecidable
  fun p ↦
    if uniformIsInteriorIdx g p then
      let xp := g.xNode p.1
      let yp := g.yNode p.2
      let tn := g.tNode n
      let tauHat := uniformStopInc g L xp yp tn
      let alpha := (g.dt - tauHat) / g.dt
      let c := (4 * (1 + L.r xp yp tn * tauHat))⁻¹
      ∑ k : Fin 4,
        let xk := uniformBranchX L xp yp tn tauHat k
        let yk := uniformBranchY L xp yp tn tauHat k
        if (xk, yk) ∈ g.rectOmega then
          c * (1 - alpha) * bilinearInterp g uNext xk yk
        else
          c * phiBdy xk yk (tn + tauHat)
    else
      phiBdy (g.xNode p.1) (g.yNode p.2) (g.tNode n)

/-- Definitional expansion of `uniformStopRHS`. -/
theorem uniformStopRHS_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) (n : ℕ) :
    uniformStopRHS g L phiBdy uNext n =
      let _ := Classical.propDecidable
      fun p ↦
        if uniformIsInteriorIdx g p then
          let xp := g.xNode p.1
          let yp := g.yNode p.2
          let tn := g.tNode n
          let tauHat := uniformStopInc g L xp yp tn
          let alpha := (g.dt - tauHat) / g.dt
          let c := (4 * (1 + L.r xp yp tn * tauHat))⁻¹
          ∑ k : Fin 4,
            let xk := uniformBranchX L xp yp tn tauHat k
            let yk := uniformBranchY L xp yp tn tauHat k
            if (xk, yk) ∈ g.rectOmega then
              c * (1 - alpha) * bilinearInterp g uNext xk yk
            else
              c * phiBdy xk yk (tn + tauHat)
        else
          phiBdy (g.xNode p.1) (g.yNode p.2) (g.tNode n) :=
  rfl

/-- The linear system `T *ᵥ F = b` for one backward step of the uniform stopping-time scheme. -/
def uniformTimeStepSystem (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (uCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) : Prop :=
  uniformStopMatrix g L n *ᵥ Function.uncurry uCurr = uniformStopRHS g L phiBdy uNext n

/-- Definitional expansion of `uniformTimeStepSystem`. -/
theorem uniformTimeStepSystem_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (uCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) :
    uniformTimeStepSystem g L phiBdy uNext n uCurr ↔
      uniformStopMatrix g L n *ᵥ Function.uncurry uCurr = uniformStopRHS g L phiBdy uNext n :=
  Iff.rfl

private lemma gridNode_spaceTime_mem_box (g : SpaceTimeGrid)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) {n : ℕ} (hn : n ≤ g.N) :
    (g.xNode p.1, g.yNode p.2, g.tNode n) ∈ g.spaceTimeBox :=
  ⟨g.xNode_mem_Icc (Nat.lt_succ_iff.mp p.1.isLt),
    g.yNode_mem_Icc (Nat.lt_succ_iff.mp p.2.isLt), g.tNode_mem_Icc hn⟩

private lemma uniformStopInc_alpha_mem_Icc (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) : (g.dt - uniformStopInc g L x y t) / g.dt ∈ Icc (0 : ℝ) 1 := by
  have h0 := uniformStopInc_nonneg g L x y t
  have hdt := uniformStopInc_le_dt g L x y t
  refine ⟨div_nonneg (sub_nonneg.mpr hdt) g.dt_pos.le, ?_⟩
  rw [div_le_one g.dt_pos]
  linarith

private lemma inv_four_one_add_r_nonneg_le {r tauHat : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ tauHat) :
    0 ≤ (4 * (1 + r * tauHat))⁻¹ ∧ (4 * (1 + r * tauHat))⁻¹ ≤ 1 / 4 := by
  have h1 : 1 ≤ 1 + r * tauHat := by nlinarith
  have h4 : (4 : ℝ) ≤ 4 * (1 + r * tauHat) := by linarith
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h4

theorem uniformCouplingMatrix_isEntrywiseNonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    (uniformCouplingMatrix g L n).IsEntrywiseNonneg := by
  classical
  intro p q
  rw [uniformCouplingMatrix_def]
  simp only [Matrix.of_apply]
  split_ifs with hp
  · have hbox := gridNode_spaceTime_mem_box g p hn
    have hr : 0 ≤ L.r (g.xNode p.1) (g.yNode p.2) (g.tNode n) := (hL _ hbox).2.2.2
    have htau := uniformStopInc_nonneg g L (g.xNode p.1) (g.yNode p.2) (g.tNode n)
    have halpha := (uniformStopInc_alpha_mem_Icc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n)).1
    have hc := (inv_four_one_add_r_nonneg_le hr htau).1
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg hc halpha) (bilinearCoeff_nonneg g _ _ q.1 q.2)
    · exact le_rfl
  · exact le_rfl

theorem sum_uniformCouplingMatrix_row_le_alpha (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1), uniformCouplingMatrix g L n p q ≤
      (3 / 4 : ℝ) * ((g.dt - uniformStopInc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n)) /
        g.dt) := by
  classical
  set xp := g.xNode p.1
  set yp := g.yNode p.2
  set tn := g.tNode n
  set tauHat := uniformStopInc g L xp yp tn
  set alpha := (g.dt - tauHat) / g.dt
  have halpha := uniformStopInc_alpha_mem_Icc g L xp yp tn
  by_cases hp : uniformIsInteriorIdx g p
  · have hbox := gridNode_spaceTime_mem_box g p hn
    have hr : 0 ≤ L.r xp yp tn := (hL _ hbox).2.2.2
    have htau0 : 0 ≤ tauHat := uniformStopInc_nonneg g L xp yp tn
    have hc := inv_four_one_add_r_nonneg_le hr htau0
    have hsum_eq :
        ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1), uniformCouplingMatrix g L n p q =
          ∑ k : Fin 4,
            if (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
              (4 * (1 + L.r xp yp tn * tauHat))⁻¹ * alpha
            else 0 := by
      simp only [uniformCouplingMatrix, Matrix.of_apply, hp, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · simp_rw [← Finset.mul_sum]
        rw [Fintype.sum_prod_type, sum_bilinearCoeff, mul_one]
      · simp
    rw [hsum_eq]
    by_cases hlt : tauHat < g.dt
    · obtain ⟨k₀, hk₀⟩ := exists_branch_not_mem_rectOmega_of_uniformStopInc_lt g L hlt
      let s : Finset (Fin 4) := Finset.univ.filter fun k : Fin 4 ↦
        (uniformBranchX L xp yp tn tauHat k, uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega
      have hk₀_not : k₀ ∉ s := fun hmem ↦ hk₀ (Finset.mem_filter.mp hmem).2
      have hcard : s.card ≤ 3 := by
        have hss : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hu ↦
          hk₀_not (hu ▸ Finset.mem_univ k₀)
        have hlt_card : s.card < (Finset.univ : Finset (Fin 4)).card := Finset.card_lt_card hss
        simp only [Finset.card_univ, Fintype.card_fin] at hlt_card
        omega
      have hsum_s :
          (∑ k : Fin 4,
            if (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
              (4 * (1 + L.r xp yp tn * tauHat))⁻¹ * alpha
            else 0) = (s.card : ℝ) * ((4 * (1 + L.r xp yp tn * tauHat))⁻¹ * alpha) := by
        rw [← Finset.sum_filter]
        simp [s, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_s]
      calc
        (s.card : ℝ) * ((4 * (1 + L.r xp yp tn * tauHat))⁻¹ * alpha)
            ≤ 3 * ((1 / 4 : ℝ) * alpha) := by
              have hsc : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
              have hc' : (4 * (1 + L.r xp yp tn * tauHat))⁻¹ * alpha ≤ (1 / 4 : ℝ) * alpha :=
                mul_le_mul_of_nonneg_right hc.2 halpha.1
              have hprod0 : 0 ≤ (4 * (1 + L.r xp yp tn * tauHat))⁻¹ * alpha :=
                mul_nonneg hc.1 halpha.1
              exact mul_le_mul hsc hc' hprod0 (by norm_num)
        _ = (3 / 4 : ℝ) * alpha := by ring
    · have heq : tauHat = g.dt := le_antisymm (uniformStopInc_le_dt g L xp yp tn) (le_of_not_gt hlt)
      have ha0 : alpha = 0 := by simp [alpha, heq]
      simp [ha0]
  · have hzero : ∀ q, uniformCouplingMatrix g L n p q = 0 := fun q ↦ by
      simp [uniformCouplingMatrix, hp]
    simp only [hzero, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) halpha.1

theorem sum_uniformCouplingMatrix_row_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1), uniformCouplingMatrix g L n p q ≤ 3 / 4 := by
  have h1 := sum_uniformCouplingMatrix_row_le_alpha g L hL hn p
  have hα := (uniformStopInc_alpha_mem_Icc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n)).2
  exact h1.trans (by nlinarith)

theorem uniformStopMatrix_isZMatrix (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    (uniformStopMatrix g L n).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro p q hpq
  rw [uniformStopMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hpq, zero_sub, neg_nonpos]
  exact uniformCouplingMatrix_isEntrywiseNonneg g L hL hn p q

theorem uniformStopMatrix_diag_ge_quarter (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    (1 / 4 : ℝ) ≤ uniformStopMatrix g L n p p := by
  have hnn := uniformCouplingMatrix_isEntrywiseNonneg g L hL hn
  have hle : uniformCouplingMatrix g L n p p ≤
      ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1), uniformCouplingMatrix g L n p q :=
    Finset.single_le_sum (fun q _ ↦ hnn p q) (Finset.mem_univ p)
  have hrow := sum_uniformCouplingMatrix_row_le g L hL hn p
  rw [uniformStopMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq]
  linarith

theorem uniformStopMatrix_rowDomMargin_ge_quarter (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    (1 / 4 : ℝ) ≤ (uniformStopMatrix g L n).rowDomMargin p := by
  have hnn := uniformCouplingMatrix_isEntrywiseNonneg g L hL hn
  have hdiag : 0 < uniformStopMatrix g L n p p :=
    lt_of_lt_of_le (by norm_num) (uniformStopMatrix_diag_ge_quarter g L hL hn p)
  have hoff : (uniformStopMatrix g L n).offDiagRowSum p =
      ∑ q ∈ Finset.univ.erase p, uniformCouplingMatrix g L n p q := by
    rw [Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    rw [uniformStopMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hpq, zero_sub,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (hnn p q)]
  have hsplit : uniformCouplingMatrix g L n p p +
      ∑ q ∈ Finset.univ.erase p, uniformCouplingMatrix g L n p q =
      ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1), uniformCouplingMatrix g L n p q :=
    Finset.add_sum_erase Finset.univ (fun q ↦ uniformCouplingMatrix g L n p q) (Finset.mem_univ p)
  have hrow := sum_uniformCouplingMatrix_row_le g L hL hn p
  rw [Matrix.rowDomMargin_def, Real.norm_eq_abs, abs_of_pos hdiag, hoff, uniformStopMatrix_def,
    Matrix.sub_apply, Matrix.one_apply_eq]
  linarith

theorem uniformStopMatrix_isStrictlyRowDiagDominant (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    (uniformStopMatrix g L n).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 1 / 4)
    (uniformStopMatrix_rowDomMargin_ge_quarter g L hL hn)

theorem uniformStopMatrix_isUnit (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    IsUnit (uniformStopMatrix g L n) :=
  Matrix.isUnit_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 1 / 4)
    (uniformStopMatrix_rowDomMargin_ge_quarter g L hL hn)

/-- Varah's `ℓ_∞` inverse bound for the uniform stopping-time matrix: `‖T⁻¹ *ᵥ b‖ ≤ 4 * ‖b‖`. -/
theorem uniformStopMatrix_varah_bound (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N)
    (b : (Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) → ℝ) :
    ‖(uniformStopMatrix g L n)⁻¹ *ᵥ b‖ ≤ 4 * ‖b‖ := by
  have h := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 1 / 4)
    (uniformStopMatrix_rowDomMargin_ge_quarter g L hL hn) b
  simpa using h

theorem uniformStopMatrix_isPMatrix (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    (uniformStopMatrix g L n).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
    (uniformStopMatrix_isStrictlyRowDiagDominant g L hL hn)
    fun p ↦ lt_of_lt_of_le (by norm_num) (uniformStopMatrix_diag_ge_quarter g L hL hn p)

/-- The system matrix `uniformStopMatrix g L n` is a nonsingular M-matrix. -/
theorem uniformStopMatrix_isNonsingularMMatrix (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    (uniformStopMatrix g L n).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨uniformStopMatrix_isZMatrix g L hL hn, uniformStopMatrix_isPMatrix g L hL hn⟩

/-- The system matrix `uniformStopMatrix g L n` is monotone (`IsUnit T` and `T⁻¹ ≥ 0`). -/
theorem uniformStopMatrix_isMonotone (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) {n : ℕ} (hn : n ≤ g.N) :
    (uniformStopMatrix g L n).IsMonotone :=
  (uniformStopMatrix_isNonsingularMMatrix g L hL hn).isMonotone

/-- Equivalence between the matrix system `T *ᵥ F = b` and the pointwise uniform stopping-time
update equation at interior nodes together with Dirichlet boundary values at boundary nodes. -/
theorem uniformTimeStepSystem_iff (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (uCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) :
    uniformTimeStepSystem g L phiBdy uNext n uCurr ↔
      (∀ i j, uniformIsInteriorIdx g (i, j) →
        let xp := g.xNode i
        let yp := g.yNode j
        let tn := g.tNode n
        let tauHat := uniformStopInc g L xp yp tn
        uCurr i j = (4 * (1 + L.r xp yp tn * tauHat))⁻¹ *
          ∑ k : Fin 4, uniformEvalU g phiBdy uCurr uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)) ∧
      (∀ i j, ¬ uniformIsInteriorIdx g (i, j) →
        uCurr i j = phiBdy (g.xNode i) (g.yNode j) (g.tNode n)) := by
  classical
  have hrow_eq : ∀ i j,
      (uniformStopMatrix g L n *ᵥ Function.uncurry uCurr) (i, j) =
        uCurr i j -
          ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
            uniformCouplingMatrix g L n (i, j) q * uCurr q.1 q.2 := by
    intro i j
    rw [uniformStopMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rfl
  have hinterior_eq : ∀ i j, uniformIsInteriorIdx g (i, j) →
      (∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
          uniformCouplingMatrix g L n (i, j) q * uCurr q.1 q.2) +
        uniformStopRHS g L phiBdy uNext n (i, j) =
      let xp := g.xNode i
      let yp := g.yNode j
      let tn := g.tNode n
      let tauHat := uniformStopInc g L xp yp tn
      (4 * (1 + L.r xp yp tn * tauHat))⁻¹ *
        ∑ k : Fin 4, uniformEvalU g phiBdy uCurr uNext tn tauHat
          (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k) := by
    intro i j hij
    set xp := g.xNode i
    set yp := g.yNode j
    set tn := g.tNode n
    set tauHat := uniformStopInc g L xp yp tn
    set alpha := (g.dt - tauHat) / g.dt
    set c := (4 * (1 + L.r xp yp tn * tauHat))⁻¹
    have hP : ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
        uniformCouplingMatrix g L n (i, j) q * uCurr q.1 q.2 =
        ∑ k : Fin 4,
          if (uniformBranchX L xp yp tn tauHat k,
              uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
            c * alpha * bilinearInterp g uCurr
              (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)
          else 0 := by
      simp only [uniformCouplingMatrix, Matrix.of_apply, hij, ite_true, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · have heq : ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
            c * alpha * bilinearCoeff g (uniformBranchX L xp yp tn tauHat k)
              (uniformBranchY L xp yp tn tauHat k) q.1 q.2 * uCurr q.1 q.2 =
            c * alpha * ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
              bilinearCoeff g (uniformBranchX L xp yp tn tauHat k)
                (uniformBranchY L xp yp tn tauHat k) q.1 q.2 * uCurr q.1 q.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [heq, Fintype.sum_prod_type, ← bilinearInterp_eq_sum]
      · simp
    have hb : uniformStopRHS g L phiBdy uNext n (i, j) =
        ∑ k : Fin 4,
          if (uniformBranchX L xp yp tn tauHat k,
              uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
            c * (1 - alpha) * bilinearInterp g uNext
              (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)
          else
            c * phiBdy (uniformBranchX L xp yp tn tauHat k)
              (uniformBranchY L xp yp tn tauHat k) (tn + tauHat) := by
      simp [uniformStopRHS, hij, xp, yp, tn, tauHat, alpha, c]
    rw [hP, hb, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [uniformEvalU, trilinearInterp_def]
    split_ifs with hk
    · change c * alpha * _ + c * (1 - alpha) * _ = c * (alpha * _ + (1 - alpha) * _)
      ring
    · ring
  constructor
  · intro hsys
    constructor
    · intro i j hij
      have hcon := congr_fun hsys (i, j)
      rw [hrow_eq i j] at hcon
      have h := hinterior_eq i j hij
      dsimp only at h
      linarith
    · intro i j hij
      have hcon := congr_fun hsys (i, j)
      rw [hrow_eq i j] at hcon
      have hP0 : ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
          uniformCouplingMatrix g L n (i, j) q * uCurr q.1 q.2 = 0 := by
        simp [uniformCouplingMatrix, hij]
      have hb0 : uniformStopRHS g L phiBdy uNext n (i, j) =
          phiBdy (g.xNode i) (g.yNode j) (g.tNode n) := by
        simp [uniformStopRHS, hij]
      linarith
  · rintro ⟨hint, hbdy⟩
    ext ⟨i, j⟩
    rw [hrow_eq i j]
    by_cases hij : uniformIsInteriorIdx g (i, j)
    · have hi := hint i j hij
      have h := hinterior_eq i j hij
      dsimp only at h hi
      linarith
    · have hP0 : ∑ q : Fin (g.M₁ + 1) × Fin (g.M₂ + 1),
          uniformCouplingMatrix g L n (i, j) q * uCurr q.1 q.2 = 0 := by
        simp [uniformCouplingMatrix, hij]
      have hb0 : uniformStopRHS g L phiBdy uNext n (i, j) =
          phiBdy (g.xNode i) (g.yNode j) (g.tNode n) := by
        simp [uniformStopRHS, hij]
      rw [hP0, hb0, sub_zero]
      exact hbdy i j hij

/-! ### 3. Algorithm 2 Step, Full Scheme, Positivity, and `L^∞` Stability -/

/-- One backward time step of the uniform stopping-time scheme (`T⁻¹ *ᵥ b`). -/
noncomputable def uniformStopStep (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  ((uniformStopMatrix g L n)⁻¹ *ᵥ uniformStopRHS g L phiBdy uNext n) (i, j)

/-- Definitional expansion of `uniformStopStep`. -/
theorem uniformStopStep_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    uniformStopStep g L phiBdy uNext n i j =
      ((uniformStopMatrix g L n)⁻¹ *ᵥ uniformStopRHS g L phiBdy uNext n) (i, j) :=
  rfl

theorem uniformStopStep_mulVec_eq (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n ≤ g.N) :
    uniformTimeStepSystem g L phiBdy uNext n (uniformStopStep g L phiBdy uNext n) := by
  have hunit := uniformStopMatrix_isUnit g L hL hn
  have hdet : IsUnit (uniformStopMatrix g L n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hfun : Function.uncurry (uniformStopStep g L phiBdy uNext n) =
      (uniformStopMatrix g L n)⁻¹ *ᵥ uniformStopRHS g L phiBdy uNext n := by
    ext ⟨i, j⟩
    rfl
  rw [uniformTimeStepSystem_def, hfun, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

theorem uniformStopStep_eq_iff (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n ≤ g.N)
    (uCurr : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) :
    uniformTimeStepSystem g L phiBdy uNext n uCurr ↔
      uCurr = uniformStopStep g L phiBdy uNext n := by
  have hmono := uniformStopMatrix_isMonotone g L hL hn
  constructor
  · intro hsys
    have heq := hsys.trans (uniformStopStep_mulVec_eq g L hL phiBdy uNext hn).symm
    have hinj := hmono.mulVec_injective heq
    ext i j
    exact congr_fun hinj (i, j)
  · rintro rfl
    exact uniformStopStep_mulVec_eq g L hL phiBdy uNext hn

/-- Pointwise fixed-point equation satisfied by `uniformStopStep`. -/
theorem uniformStopStep_eq_symmetric (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n ≤ g.N) :
    (∀ i j, uniformIsInteriorIdx g (i, j) →
      let xp := g.xNode i
      let yp := g.yNode j
      let tn := g.tNode n
      let tauHat := uniformStopInc g L xp yp tn
      uniformStopStep g L phiBdy uNext n i j =
        (4 * (1 + L.r xp yp tn * tauHat))⁻¹ *
          ∑ k : Fin 4, uniformEvalU g phiBdy
            (uniformStopStep g L phiBdy uNext n) uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)) ∧
    (∀ i j, ¬ uniformIsInteriorIdx g (i, j) →
      uniformStopStep g L phiBdy uNext n i j = phiBdy (g.xNode i) (g.yNode j) (g.tNode n)) :=
  (uniformTimeStepSystem_iff g L phiBdy uNext n _).mp
    (uniformStopStep_mulVec_eq g L hL phiBdy uNext hn)

theorem uniformStopRHS_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n < g.N)
    (hu : ∀ i j, 0 ≤ uNext i j)
    (hb : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega →
      t ∈ Icc (g.tNode n) (g.tNode (n + 1)) → 0 ≤ phiBdy x y t)
    (p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1)) :
    0 ≤ uniformStopRHS g L phiBdy uNext n p := by
  classical
  have htn_mem : g.tNode n ∈ Icc (g.tNode n) (g.tNode (n + 1)) :=
    ⟨le_rfl, by rw [g.tNode_succ]; linarith [g.dt_pos]⟩
  by_cases hp : uniformIsInteriorIdx g p
  · have hrect : (g.xNode p.1, g.yNode p.2) ∈ g.rectOmega :=
      (uniformIsInteriorIdx_iff_mem_rectOmega g p).mp hp
    have hbox := gridNode_spaceTime_mem_box g p hn.le
    have hr : 0 ≤ L.r (g.xNode p.1) (g.yNode p.2) (g.tNode n) := (hL _ hbox).2.2.2
    have htau0 : 0 ≤ uniformStopInc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n) :=
      uniformStopInc_nonneg g L _ _ _
    have htaudt : uniformStopInc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n) ≤ g.dt :=
      uniformStopInc_le_dt g L _ _ _
    have hc := (inv_four_one_add_r_nonneg_le hr htau0).1
    have h1α : 0 ≤ 1 - (g.dt - uniformStopInc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n)) /
        g.dt :=
      sub_nonneg.mpr (uniformStopInc_alpha_mem_Icc g L _ _ _).2
    have htau_mem : g.tNode n + uniformStopInc g L (g.xNode p.1) (g.yNode p.2) (g.tNode n) ∈
        Icc (g.tNode n) (g.tNode (n + 1)) :=
      ⟨by linarith, by rw [g.tNode_succ]; linarith⟩
    simp only [uniformStopRHS, hp, ite_true]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · exact mul_nonneg (mul_nonneg hc h1α) (bilinearInterp_nonneg g hu _ _)
    · have hcl := branch_mem_closedOmega_at_uniformStopInc g L hrect (g.tNode n) k
      exact mul_nonneg hc (hb _ _ _ ⟨hcl, hk⟩ htau_mem)
  · have hcl := gridNode_mem_closedOmega g p
    have hout : (g.xNode p.1, g.yNode p.2) ∉ g.rectOmega := fun h ↦
      hp ((uniformIsInteriorIdx_iff_mem_rectOmega g p).mpr h)
    simp only [uniformStopRHS, hp, ite_false]
    exact hb _ _ _ ⟨hcl, hout⟩ htn_mem

/-- Positivity preservation for one backward step of the uniform stopping-time scheme. -/
theorem uniformStopStep_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n < g.N)
    (hu : ∀ i j, 0 ≤ uNext i j)
    (hb : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega →
      t ∈ Icc (g.tNode n) (g.tNode (n + 1)) → 0 ≤ phiBdy x y t)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    0 ≤ uniformStopStep g L phiBdy uNext n i j := by
  have hmono := uniformStopMatrix_isMonotone g L hL hn.le
  have hsys := uniformStopStep_mulVec_eq g L hL phiBdy uNext hn.le
  rw [uniformTimeStepSystem_def] at hsys
  exact hmono.nonneg_of_mulVec_eq hsys (uniformStopRHS_nonneg g L hL phiBdy uNext hn hu hb) (i, j)

/-- Sharp `L^∞` nonexpansivity for one backward step of the uniform stopping-time scheme:
`‖uCurr‖_∞ ≤ max ‖uNext‖_∞ B_bdy` with no amplification factor. -/
theorem uniformStopStep_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ) {n : ℕ} (hn : n < g.N)
    {B_bdy : ℝ} (hB_bdy : 0 ≤ B_bdy)
    (hb : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega →
      t ∈ Icc (g.tNode n) (g.tNode (n + 1)) → |phiBdy x y t| ≤ B_bdy) :
    gridSupNorm g (uniformStopStep g L phiBdy uNext n) ≤ max (gridSupNorm g uNext) B_bdy := by
  classical
  set uCurr := uniformStopStep g L phiBdy uNext n
  set M : ℝ := max (gridSupNorm g uNext) B_bdy
  have hM_nn : 0 ≤ M := le_trans hB_bdy (le_max_right _ _)
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin (g.M₁ + 1) × Fin (g.M₂ + 1) ↦ |uCurr p.1 p.2|)
  rw [← gridSupNorm_def] at hp₀
  have htn_mem : g.tNode n ∈ Icc (g.tNode n) (g.tNode (n + 1)) :=
    ⟨le_rfl, by rw [g.tNode_succ]; linarith [g.dt_pos]⟩
  obtain ⟨hint, hbdy⟩ := uniformStopStep_eq_symmetric g L hL phiBdy uNext hn.le
  by_cases hInt : uniformIsInteriorIdx g p₀
  · have hrect : (g.xNode p₀.1, g.yNode p₀.2) ∈ g.rectOmega :=
      (uniformIsInteriorIdx_iff_mem_rectOmega g p₀).mp hInt
    have hbox := gridNode_spaceTime_mem_box g p₀ hn.le
    have hr : 0 ≤ L.r (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) := (hL _ hbox).2.2.2
    set xp := g.xNode p₀.1
    set yp := g.yNode p₀.2
    set tn := g.tNode n
    set tauHat := uniformStopInc g L xp yp tn
    set alpha := (g.dt - tauHat) / g.dt
    have htau0 : 0 ≤ tauHat := uniformStopInc_nonneg g L xp yp tn
    have htaudt : tauHat ≤ g.dt := uniformStopInc_le_dt g L xp yp tn
    have halpha : alpha ∈ Icc (0 : ℝ) 1 := uniformStopInc_alpha_mem_Icc g L xp yp tn
    have hc := inv_four_one_add_r_nonneg_le hr htau0
    have htau_mem : tn + tauHat ∈ Icc (g.tNode n) (g.tNode (n + 1)) :=
      ⟨by simp [tn, htau0], by simp only [tn]; rw [g.tNode_succ]; linarith⟩
    have heq := hint p₀.1 p₀.2 hInt
    change uCurr p₀.1 p₀.2 = (4 * (1 + L.r xp yp tn * tauHat))⁻¹ *
      ∑ k : Fin 4, uniformEvalU g phiBdy uCurr uNext tn tauHat
        (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k) at heq
    have hstep_abs : |uCurr p₀.1 p₀.2| ≤ (1 / 4 : ℝ) * ∑ k : Fin 4,
        |uniformEvalU g phiBdy uCurr uNext tn tauHat
          (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)| := by
      rw [heq, abs_mul, abs_of_nonneg hc.1]
      have htri := Finset.abs_sum_le_sum_abs (fun k : Fin 4 ↦
        uniformEvalU g phiBdy uCurr uNext tn tauHat
          (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)) Finset.univ
      exact mul_le_mul hc.2 htri (abs_nonneg _) (by norm_num)
    have heval_in : ∀ k : Fin 4,
        (uniformBranchX L xp yp tn tauHat k, uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega →
        |uniformEvalU g phiBdy uCurr uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)| ≤
          alpha * gridSupNorm g uCurr + (1 - alpha) * M := by
      intro k hk
      simp only [uniformEvalU, hk, ite_true]
      have htri := abs_trilinearInterp_le g uCurr uNext halpha
        (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)
      have h1α : 0 ≤ 1 - alpha := sub_nonneg.mpr halpha.2
      have hmax : gridSupNorm g uNext ≤ M := le_max_left _ _
      exact htri.trans (by gcongr)
    have heval_out : ∀ k : Fin 4,
        (uniformBranchX L xp yp tn tauHat k, uniformBranchY L xp yp tn tauHat k) ∉ g.rectOmega →
        |uniformEvalU g phiBdy uCurr uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)| ≤ M := by
      intro k hk
      simp only [uniformEvalU, hk, ite_false]
      have hcl := branch_mem_closedOmega_at_uniformStopInc g L hrect tn k
      exact (hb _ _ _ ⟨hcl, hk⟩ htau_mem).trans (le_max_right _ _)
    by_cases hlt : tauHat < g.dt
    · obtain ⟨k₀, hk₀⟩ := exists_branch_not_mem_rectOmega_of_uniformStopInc_lt g L hlt
      let s : Finset (Fin 4) := Finset.univ.filter fun k : Fin 4 ↦
        (uniformBranchX L xp yp tn tauHat k, uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega
      have hcard_le : s.card ≤ 3 := by
        have hss : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hu ↦ by
          have hk0_mem : k₀ ∈ s := by rw [hu]; exact Finset.mem_univ k₀
          exact hk₀ (Finset.mem_filter.mp hk0_mem).2
        have hlt_card := Finset.card_lt_card hss
        simp only [Finset.card_univ, Fintype.card_fin] at hlt_card
        omega
      have hsum_le : ∑ k : Fin 4,
          |uniformEvalU g phiBdy uCurr uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)| ≤
          ∑ k : Fin 4,
            if (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
              alpha * gridSupNorm g uCurr + (1 - alpha) * M
            else M := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hk
        · exact heval_in k hk
        · exact heval_out k hk
      have hsum_eval :
          (∑ k : Fin 4,
            if (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
              alpha * gridSupNorm g uCurr + (1 - alpha) * M
            else M) =
          (s.card : ℝ) * (alpha * gridSupNorm g uCurr + (1 - alpha) * M) +
            ((4 - s.card : ℕ) : ℝ) * M := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin 4 ↦ (uniformBranchX L xp yp tn tauHat k,
            uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega)]
        have hs_sum : (∑ k ∈ s,
            if (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
              alpha * gridSupNorm g uCurr + (1 - alpha) * M
            else M) = (s.card : ℝ) * (alpha * gridSupNorm g uCurr + (1 - alpha) * M) := by
          rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_filter.mp hk).2]
          rw [Finset.sum_const, nsmul_eq_mul]
        have hsc_sum : (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦
            ¬ ((uniformBranchX L xp yp tn tauHat k,
              uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega)),
            if (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega then
              alpha * gridSupNorm g uCurr + (1 - alpha) * M
            else M) = ((4 - s.card : ℕ) : ℝ) * M := by
          rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_filter.mp hk).2]
          have hcard_c : (Finset.univ.filter fun k : Fin 4 ↦
              ¬ ((uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega)).card = 4 - s.card := by
            have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun k : Fin 4 ↦ (uniformBranchX L xp yp tn tauHat k,
                uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega)
            simp only [Finset.card_univ, Fintype.card_fin] at hadd
            change s.card + _ = 4 at hadd
            omega
          rw [Finset.sum_const, hcard_c, nsmul_eq_mul]
        change ∑ k ∈ s, _ + ∑ k ∈ Finset.univ.filter _, _ = _
        rw [hs_sum, hsc_sum]
      have hcard_le' : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard_le
      have hcard_cast : ((4 - s.card : ℕ) : ℝ) = 4 - (s.card : ℝ) := by
        rw [Nat.cast_sub (by omega : s.card ≤ 4)]
        norm_num
      by_cases hcmp : gridSupNorm g uCurr ≤ M
      · exact hcmp
      · push Not at hcmp
        have hmono_card :
            (s.card : ℝ) * (alpha * gridSupNorm g uCurr + (1 - alpha) * M) +
              (4 - (s.card : ℝ)) * M ≤
            3 * (alpha * gridSupNorm g uCurr + (1 - alpha) * M) + (4 - 3) * M := by
          have hdiff : 0 ≤ alpha * gridSupNorm g uCurr + (1 - alpha) * M - M := by
            nlinarith [halpha.1, hcmp]
          have h1 : (s.card : ℝ) * (alpha * gridSupNorm g uCurr + (1 - alpha) * M - M) ≤
              3 * (alpha * gridSupNorm g uCurr + (1 - alpha) * M - M) :=
            mul_le_mul_of_nonneg_right hcard_le' hdiff
          linarith
        have hcombine : gridSupNorm g uCurr ≤
            (3 / 4 : ℝ) * alpha * gridSupNorm g uCurr + (1 - (3 / 4 : ℝ) * alpha) * M := by
          have h0 := hstep_abs.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
          rw [← hp₀, hsum_eval, hcard_cast] at h0
          linarith
        have hcoef_pos : (0 : ℝ) < 1 - (3 / 4 : ℝ) * alpha := by nlinarith [halpha.1, halpha.2]
        nlinarith
    · have heq : tauHat = g.dt := le_antisymm htaudt (le_of_not_gt hlt)
      have ha0 : alpha = 0 := by simp [alpha, heq]
      have hterm : ∀ k : Fin 4,
          |uniformEvalU g phiBdy uCurr uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)| ≤ M := by
        intro k
        by_cases hk : (uniformBranchX L xp yp tn tauHat k,
            uniformBranchY L xp yp tn tauHat k) ∈ g.rectOmega
        · have h1 := heval_in k hk
          simpa [ha0] using h1
        · exact heval_out k hk
      have hsum4 : ∑ k : Fin 4,
          |uniformEvalU g phiBdy uCurr uNext tn tauHat
            (uniformBranchX L xp yp tn tauHat k) (uniformBranchY L xp yp tn tauHat k)| ≤ 4 * M := by
        calc
          ∑ k : Fin 4, _ ≤ ∑ _k : Fin 4, M := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = 4 * M := by simp
      have h0 := hstep_abs.trans (mul_le_mul_of_nonneg_left hsum4 (by norm_num))
      linarith
  · have hcl := gridNode_mem_closedOmega g p₀
    have hout : (g.xNode p₀.1, g.yNode p₀.2) ∉ g.rectOmega := fun h ↦
      hInt ((uniformIsInteriorIdx_iff_mem_rectOmega g p₀).mpr h)
    have h0 := hbdy p₀.1 p₀.2 hInt
    change uCurr p₀.1 p₀.2 = phiBdy (g.xNode p₀.1) (g.yNode p₀.2) (g.tNode n) at h0
    rw [hp₀, h0]
    exact (hb _ _ _ ⟨hcl, hout⟩ htn_mem).trans (le_max_right _ _)

/-- Backward recursion auxiliary for `uniformStopScheme`, indexed by `k = g.N - n` steps from
terminal time `T`. -/
noncomputable def uniformStopSchemeRev (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ) :
    ℕ → Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ
  | 0, i, j => phiInit (g.xNode i) (g.yNode j)
  | k + 1, i, j =>
      uniformStopStep g L phiBdy (uniformStopSchemeRev g L phiInit phiBdy k) (g.N - (k + 1)) i j

/-- Full multi-step uniform stopping-time scheme (`f_h^n`), defined backward from `n = g.N`
down to `n = 0`. -/
noncomputable def uniformStopScheme (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  uniformStopSchemeRev g L phiInit phiBdy (g.N - n) i j

/-- Definitional expansion of `uniformStopScheme`. -/
theorem uniformStopScheme_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    uniformStopScheme g L phiInit phiBdy n i j =
      uniformStopSchemeRev g L phiInit phiBdy (g.N - n) i j :=
  rfl

@[simp]
theorem uniformStopScheme_terminal (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    uniformStopScheme g L phiInit phiBdy g.N i j = phiInit (g.xNode i) (g.yNode j) := by
  simp [uniformStopScheme, uniformStopSchemeRev]

theorem uniformStopScheme_step (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ) {n : ℕ} (hn : n < g.N) :
    uniformStopScheme g L phiInit phiBdy n =
      uniformStopStep g L phiBdy (uniformStopScheme g L phiInit phiBdy (n + 1)) n := by
  ext i j
  have hsub : g.N - n = (g.N - (n + 1)) + 1 := by omega
  have hback : g.N - ((g.N - (n + 1)) + 1) = n := by omega
  simp only [uniformStopScheme, hsub, uniformStopSchemeRev, hback]
  rfl

/-- Global positivity preservation for `uniformStopScheme` across all time levels `n ≤ g.N`. -/
theorem uniformStopScheme_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → 0 ≤ phiInit x y)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      0 ≤ phiBdy x y t) :
    ∀ n ≤ g.N, ∀ i j, 0 ≤ uniformStopScheme g L phiInit phiBdy n i j := by
  have hrev : ∀ k ≤ g.N, ∀ i j, 0 ≤ uniformStopSchemeRev g L phiInit phiBdy k i j := by
    intro k
    induction k with
    | zero =>
      intro _ i j
      exact hinit _ _ (gridNode_mem_closedOmega g (i, j))
    | succ k ih =>
      intro hk i j
      have hlt : g.N - (k + 1) < g.N := by omega
      have hk_le : k ≤ g.N := by omega
      refine uniformStopStep_nonneg g L hL phiBdy _ hlt (ih hk_le) ?_ i j
      intro x y t hxy ht
      have ht_box : t ∈ Icc (0 : ℝ) g.T :=
        ⟨(g.tNode_mem_Icc hlt.le).1.trans ht.1, ht.2.trans (g.tNode_mem_Icc (by omega)).2⟩
      exact hbdy x y t hxy ht_box
  intro n hn i j
  exact hrev (g.N - n) (Nat.sub_le _ _) i j

/-- Unconditional global `L^∞` stability for `uniformStopScheme`:
`gridSupNorm g (uniformStopScheme ... n) ≤ max B_init B_bdy`. -/
theorem uniformStopScheme_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (hL : L.AdmissibleOn g.spaceTimeBox) (phiInit : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    {B_init B_bdy : ℝ} (hB_bdy : 0 ≤ B_bdy)
    (hinit : ∀ x y, (x, y) ∈ g.closedOmega → |phiInit x y| ≤ B_init)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      |phiBdy x y t| ≤ B_bdy) :
    ∀ n ≤ g.N,
      gridSupNorm g (uniformStopScheme g L phiInit phiBdy n) ≤ max B_init B_bdy := by
  have hrev : ∀ k ≤ g.N,
      gridSupNorm g (uniformStopSchemeRev g L phiInit phiBdy k) ≤ max B_init B_bdy := by
    intro k
    induction k with
    | zero =>
      intro _
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      exact (hinit _ _ (gridNode_mem_closedOmega g (i, j))).trans (le_max_left _ _)
    | succ k ih =>
      intro hk
      have hlt : g.N - (k + 1) < g.N := by omega
      have hk_le : k ≤ g.N := by omega
      have hstep := uniformStopStep_sup_le g L hL phiBdy
        (uniformStopSchemeRev g L phiInit phiBdy k) hlt hB_bdy fun x y t hxy ht ↦
        hbdy x y t hxy
          ⟨(g.tNode_mem_Icc hlt.le).1.trans ht.1, ht.2.trans (g.tNode_mem_Icc (by omega)).2⟩
      have hprev := ih hk_le
      have hmax : max (gridSupNorm g (uniformStopSchemeRev g L phiInit phiBdy k)) B_bdy ≤
          max B_init B_bdy := max_le hprev (le_max_right _ _)
      exact hstep.trans hmax
  intro n hn
  exact hrev (g.N - n) (Nat.sub_le _ _)

end Papers.arxiv_2601_10977
