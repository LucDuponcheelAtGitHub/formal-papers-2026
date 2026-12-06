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

public import Papers.arxiv_2601_10977.InterpolationAndTaylor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Uniform Stopping-Time Scheme for Dirichlet Boundary Conditions

This module formalizes the explicit adaptive non-uniform stopping-time scheme for backward
parabolic PDEs with Dirichlet boundary conditions (`arXiv:2601.10977v1`, Section 2.1):

1. **First-exit stopping-time increments (`dirichletStopInc`)**: exact exit time on `[0, Δt]`
   for each discrete branch, positivity in the open domain `Ω`, enclosure in `Ω̄`, and boundary
   characterization when the branch exits before `Δt`.
2. **Adaptive branch probabilities (`nonUniformWeight`)**: nonnegativity, normalization to `1`,
   uniform and near-boundary formulas, and exact first- and second-moment matching identities.
3. **Explicit scheme (`nonUniformStep`, `nonUniformScheme`)**: backward time-marching update
   combining spatial bilinear interpolation `bilinearInterp` with Dirichlet boundary data,
   positivity preservation, unconditional $L^\infty$ stability, and the equal-weight remark.

Local consistency and global convergence estimates for this scheme are proved in
`Papers.arxiv_2601_10977.DirichletNonUniformConv`.

## Main declarations

- `Papers.arxiv_2601_10977.dirichletStopInc`,
  `Papers.arxiv_2601_10977.dirichletStopInc_pos`,
  `Papers.arxiv_2601_10977.dirichletStopInc_le_dt`,
  `Papers.arxiv_2601_10977.branchX_dirichletStopInc_mem`,
  `Papers.arxiv_2601_10977.branchY_dirichletStopInc_mem`,
  `Papers.arxiv_2601_10977.not_mem_rectOmega_of_dirichletStopInc_lt_dt`.
- `Papers.arxiv_2601_10977.nonUniformWeight`,
  `Papers.arxiv_2601_10977.sum_nonUniformWeight`,
  `Papers.arxiv_2601_10977.nonUniformWeight_tau_balance`.
- `Papers.arxiv_2601_10977.nonUniformNodeEval`,
  `Papers.arxiv_2601_10977.nonUniformStep`,
  `Papers.arxiv_2601_10977.nonUniformScheme`,
  `Papers.arxiv_2601_10977.nonUniformScheme_nonneg`,
  `Papers.arxiv_2601_10977.nonUniformScheme_sup_le`,
  `Papers.arxiv_2601_10977.naiveBranch_counterexample_coeff`,
  `Papers.arxiv_2601_10977.naiveScheme_order_half_remark`.

## Source correspondence

- `document.tex` (`arXiv:2601.10977v1`, Section 2.1,
  adaptive stopping-time Dirichlet scheme, positivity, stability, and boundary-degradation remark).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10977

open Set

/-! ### 1. Branch First-Exit Stopping-Time Increments -/

/-- Branch trajectory `(X_{t + s}^{h,k}, Y_{t + s}^{h,k})` as a function of increment `s`. -/
private noncomputable def branchPath (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) (s : ℝ) :
    ℝ × ℝ :=
  (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) s x k,
   branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) s y k)

/-- Candidate exit times in `[0, Δt]` augmented with `Δt`. -/
private noncomputable def dirichletExitSet (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : Set ℝ :=
  {g.dt} ∪ {s ∈ Icc (0 : ℝ) g.dt | branchPath L x y t k s ∉ g.rectOmega}

/-- Discrete branch stopping-time increment `τ̂_k = τ_k - t ∈ (0, Δt]` for branch `k` starting
at `(x, y)` at time `t`, defined as the first exit time from `g.rectOmega` capped at `g.dt`. -/
noncomputable def dirichletStopInc (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : ℝ :=
  sInf ({g.dt} ∪
    {s ∈ Icc (0 : ℝ) g.dt |
      (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) s x k,
       branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) s y k) ∉ g.rectOmega})

/-- Definitional expansion of `dirichletStopInc`. -/
theorem dirichletStopInc_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) :
    dirichletStopInc g L x y t k =
      sInf ({g.dt} ∪
        {s ∈ Icc (0 : ℝ) g.dt |
          (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) s x k,
           branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) s y k) ∉ g.rectOmega}) :=
  rfl

private lemma continuous_branchPath (L : ParabolicOperator) (x y t : ℝ) (k : Fin 4) :
    Continuous (branchPath L x y t k) :=
  (continuous_branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) x k).prodMk
    (continuous_branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) y k)

private lemma isOpen_rectOmega (g : SpaceTimeGrid) : IsOpen g.rectOmega :=
  isOpen_Ioo.prod isOpen_Ioo

private lemma isClosed_closedOmega (g : SpaceTimeGrid) : IsClosed g.closedOmega :=
  isClosed_Icc.prod isClosed_Icc

private lemma dirichletExitSet_nonempty (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : (dirichletExitSet g L x y t k).Nonempty :=
  ⟨g.dt, Or.inl rfl⟩

private lemma bddBelow_dirichletExitSet (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : BddBelow (dirichletExitSet g L x y t k) := by
  refine ⟨0, fun s hs ↦ ?_⟩
  rcases hs with rfl | hs
  · exact g.dt_pos.le
  · exact hs.1.1

private lemma isClosed_dirichletExitSet (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : IsClosed (dirichletExitSet g L x y t k) := by
  have h1 : IsClosed ({g.dt} : Set ℝ) := isClosed_singleton
  have h2 : IsClosed {s ∈ Icc (0 : ℝ) g.dt | branchPath L x y t k s ∉ g.rectOmega} :=
    isClosed_Icc.inter
      ((isOpen_rectOmega g).isClosed_compl.preimage (continuous_branchPath L x y t k))
  exact h1.union h2

private lemma dirichletStopInc_mem_exitSet (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) :
    dirichletStopInc g L x y t k ∈ dirichletExitSet g L x y t k :=
  (isClosed_dirichletExitSet g L x y t k).csInf_mem
    (dirichletExitSet_nonempty g L x y t k) (bddBelow_dirichletExitSet g L x y t k)

/-- The stopping-time increment `dirichletStopInc` is always nonnegative. -/
theorem dirichletStopInc_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : 0 ≤ dirichletStopInc g L x y t k := by
  refine le_csInf (dirichletExitSet_nonempty g L x y t k) fun s hs ↦ ?_
  rcases hs with rfl | hs
  · exact g.dt_pos.le
  · exact hs.1.1

/-- The stopping-time increment `dirichletStopInc` is at most `g.dt`. -/
theorem dirichletStopInc_le_dt (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) : dirichletStopInc g L x y t k ≤ g.dt :=
  csInf_le (bddBelow_dirichletExitSet g L x y t k) (Or.inl rfl)

/-- For any interior starting point `(x, y) ∈ g.rectOmega`, the stopping-time increment
`dirichletStopInc` is strictly positive. -/
theorem dirichletStopInc_pos (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4) :
    0 < dirichletStopInc g L x y t k := by
  have h0 : branchPath L x y t k 0 ∈ g.rectOmega := by
    simpa [branchPath, branchX_zero, branchY_zero] using hxy
  have hU : IsOpen ((branchPath L x y t k) ⁻¹' g.rectOmega) :=
    (isOpen_rectOmega g).preimage (continuous_branchPath L x y t k)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hU 0 h0
  set m : ℝ := min (δ / 2) g.dt
  have hm_pos : 0 < m := lt_min (by positivity) g.dt_pos
  have hm_le : m ≤ dirichletStopInc g L x y t k := by
    refine le_csInf (dirichletExitSet_nonempty g L x y t k) fun s hs ↦ ?_
    rcases hs with rfl | ⟨hsIcc, hsOut⟩
    · exact min_le_right _ _
    · by_contra hlt
      have hs_lt : s < δ := by
        have h1 : s < m := lt_of_not_ge hlt
        have h2 : m ≤ δ / 2 := min_le_left _ _
        linarith
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hsIcc.1]
        exact hs_lt
      exact hsOut (hδ hs_ball)
  exact lt_of_lt_of_le hm_pos hm_le

private lemma branchPath_mem_rectOmega_of_lt (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < dirichletStopInc g L x y t k) :
    branchPath L x y t k s ∈ g.rectOmega := by
  by_contra hnot
  have hs_dt : s ≤ g.dt := hs.le.trans (dirichletStopInc_le_dt g L x y t k)
  have hmem : s ∈ dirichletExitSet g L x y t k := Or.inr ⟨⟨hs0, hs_dt⟩, hnot⟩
  have hle : dirichletStopInc g L x y t k ≤ s :=
    csInf_le (bddBelow_dirichletExitSet g L x y t k) hmem
  linarith

/-- For `(x, y) ∈ g.rectOmega`, the stopped branch endpoint at `dirichletStopInc` stays in the
closed spatial domain `g.closedOmega`. -/
theorem branch_dirichletStopInc_mem_closedOmega (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4) :
    let τHat := dirichletStopInc g L x y t k
    (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) τHat x k,
     branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) τHat y k) ∈ g.closedOmega := by
  set τHat := dirichletStopInc g L x y t k
  have hτ_pos : 0 < τHat := dirichletStopInc_pos g L hxy t k
  let seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * τHat
  have hseq_tend : Filter.Tendsto (fun m : ℕ ↦ branchPath L x y t k (seq m))
      Filter.atTop (nhds (branchPath L x y t k τHat)) := by
    refine (continuous_branchPath L x y t k).continuousAt.tendsto.comp ?_
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hcoeff : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hinv
    simpa [seq] using hcoeff.mul_const τHat
  have hseq_mem : ∀ m : ℕ, branchPath L x y t k (seq m) ∈ g.closedOmega := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one hm_pos]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      rw [sub_lt_self_iff]
      exact div_pos one_pos hm_pos
    have hs0 : 0 ≤ seq m := mul_nonneg h1 hτ_pos.le
    have hs_lt : seq m < τHat := by simpa [seq] using mul_lt_mul_of_pos_right h2 hτ_pos
    have hrect := branchPath_mem_rectOmega_of_lt g L x y t k hs0 hs_lt
    exact ⟨Ioo_subset_Icc_self hrect.1, Ioo_subset_Icc_self hrect.2⟩
  exact (isClosed_closedOmega g).mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_mem)

/-- For `(x, y) ∈ g.rectOmega`, the stopped x-coordinate lies in `[g.x₀, g.xₘ₁]`. -/
theorem branchX_dirichletStopInc_mem (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4) :
    branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t)
      (dirichletStopInc g L x y t k) x k ∈ Icc g.x₀ g.xₘ₁ :=
  (branch_dirichletStopInc_mem_closedOmega g L hxy t k).1

/-- For `(x, y) ∈ g.rectOmega`, the stopped y-coordinate lies in `[g.y₀, g.yₘ₂]`. -/
theorem branchY_dirichletStopInc_mem (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y : ℝ} (hxy : (x, y) ∈ g.rectOmega) (t : ℝ) (k : Fin 4) :
    branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t)
      (dirichletStopInc g L x y t k) y k ∈ Icc g.y₀ g.yₘ₂ :=
  (branch_dirichletStopInc_mem_closedOmega g L hxy t k).2

/-- If `dirichletStopInc < g.dt`, then the branch endpoint has exited the open domain
`g.rectOmega` (and therefore lies on `∂Ω = g.closedOmega \ g.rectOmega`). -/
theorem not_mem_rectOmega_of_dirichletStopInc_lt_dt (g : SpaceTimeGrid) (L : ParabolicOperator)
    (x y t : ℝ) (k : Fin 4) (hlt : dirichletStopInc g L x y t k < g.dt) :
    let τHat := dirichletStopInc g L x y t k
    (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) τHat x k,
     branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) τHat y k) ∉ g.rectOmega := by
  rcases dirichletStopInc_mem_exitSet g L x y t k with heq | ⟨_, hout⟩
  · exact absurd heq hlt.ne
  · exact hout

/-- Along the straight segment from `(x, y, t)` to the stopped branch endpoint, every convex
combination lies in `g.spaceTimeBox` whenever `(x, y) ∈ g.rectOmega`, `0 ≤ t`, and
`t + g.dt ≤ g.T`. -/
theorem branch_segment_mem_spaceTimeBox (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y t : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T)
    (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let τHat := dirichletStopInc g L x y t k
    let dx := branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) τHat x k - x
    let dy := branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) τHat y k - y
    (x + s * dx, y + s * dy, t + s * τHat) ∈ g.spaceTimeBox := by
  have hx0 : x ∈ Icc g.x₀ g.xₘ₁ := Ioo_subset_Icc_self hxy.1
  have hy0 : y ∈ Icc g.y₀ g.yₘ₂ := Ioo_subset_Icc_self hxy.2
  have hx1 := branchX_dirichletStopInc_mem g L hxy t k
  have hy1 := branchY_dirichletStopInc_mem g L hxy t k
  have hτ0 := dirichletStopInc_nonneg g L x y t k
  have hτ1 := dirichletStopInc_le_dt g L x y t k
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [hs.1, h1s, hx0.1, hx1.1]
  · nlinarith [hs.1, h1s, hx0.2, hx1.2]
  · nlinarith [hs.1, h1s, hy0.1, hy1.1]
  · nlinarith [hs.1, h1s, hy0.2, hy1.2]
  · nlinarith [hs.1, hτ0, ht0]
  · nlinarith [hs.1, hs.2, hτ0, hτ1, ht1]

/-! ### 2. Adaptive Non-Uniform Branch Weights and Moment Identities -/

/-- Adaptive branch probability weight `ω_k` determined by the four stopping-time increments
`τHat : Fin 4 → ℝ`. -/
noncomputable def nonUniformWeight (τHat : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  let s02 := Real.sqrt (τHat 0) + Real.sqrt (τHat 2)
  let s13 := Real.sqrt (τHat 1) + Real.sqrt (τHat 3)
  let den := Real.sqrt (τHat 0 * τHat 2) + Real.sqrt (τHat 1 * τHat 3)
  match k with
  | 0 => Real.sqrt (τHat 1 * τHat 2 * τHat 3) / (s02 * den)
  | 1 => Real.sqrt (τHat 0 * τHat 2 * τHat 3) / (s13 * den)
  | 2 => Real.sqrt (τHat 0 * τHat 1 * τHat 3) / (s02 * den)
  | 3 => Real.sqrt (τHat 0 * τHat 1 * τHat 2) / (s13 * den)

/-- Definitional expansion of `nonUniformWeight`. -/
theorem nonUniformWeight_def (τHat : Fin 4 → ℝ) (k : Fin 4) :
    nonUniformWeight τHat k =
      let s02 := Real.sqrt (τHat 0) + Real.sqrt (τHat 2)
      let s13 := Real.sqrt (τHat 1) + Real.sqrt (τHat 3)
      let den := Real.sqrt (τHat 0 * τHat 2) + Real.sqrt (τHat 1 * τHat 3)
      match k with
      | 0 => Real.sqrt (τHat 1 * τHat 2 * τHat 3) / (s02 * den)
      | 1 => Real.sqrt (τHat 0 * τHat 2 * τHat 3) / (s13 * den)
      | 2 => Real.sqrt (τHat 0 * τHat 1 * τHat 3) / (s02 * den)
      | 3 => Real.sqrt (τHat 0 * τHat 1 * τHat 2) / (s13 * den) :=
  rfl

/-- Every adaptive branch weight is nonnegative. -/
theorem nonUniformWeight_nonneg (τHat : Fin 4 → ℝ) (k : Fin 4) :
    0 ≤ nonUniformWeight τHat k := by
  fin_cases k <;> simp only [nonUniformWeight] <;> positivity

private lemma nonUniformWeight_eq_sqrt (τHat : Fin 4 → ℝ) (hτ : ∀ k, 0 < τHat k) :
    let s := fun k ↦ Real.sqrt (τHat k)
    let den := s 0 * s 2 + s 1 * s 3
    nonUniformWeight τHat 0 = (s 1 * s 2 * s 3) / ((s 0 + s 2) * den) ∧
    nonUniformWeight τHat 1 = (s 0 * s 2 * s 3) / ((s 1 + s 3) * den) ∧
    nonUniformWeight τHat 2 = (s 0 * s 1 * s 3) / ((s 0 + s 2) * den) ∧
    nonUniformWeight τHat 3 = (s 0 * s 1 * s 2) / ((s 1 + s 3) * den) := by
  have h0 : 0 ≤ τHat 0 := (hτ 0).le
  have h1 : 0 ≤ τHat 1 := (hτ 1).le
  have h2 : 0 ≤ τHat 2 := (hτ 2).le
  have h3 : 0 ≤ τHat 3 := (hτ 3).le
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [nonUniformWeight, Real.sqrt_mul h0, Real.sqrt_mul h1,
      Real.sqrt_mul (mul_nonneg h0 h1), Real.sqrt_mul (mul_nonneg h0 h2),
      Real.sqrt_mul (mul_nonneg h1 h2)]

/-- For strictly positive branch stopping-time increments, the four adaptive weights sum to `1`. -/
theorem sum_nonUniformWeight {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    ∑ k : Fin 4, nonUniformWeight τHat k = 1 := by
  obtain ⟨w0, w1, w2, w3⟩ := nonUniformWeight_eq_sqrt τHat hτ
  set s := fun k ↦ Real.sqrt (τHat k)
  have hs0 : 0 < s 0 := Real.sqrt_pos.mpr (hτ 0)
  have hs1 : 0 < s 1 := Real.sqrt_pos.mpr (hτ 1)
  have hs2 : 0 < s 2 := Real.sqrt_pos.mpr (hτ 2)
  have hs3 : 0 < s 3 := Real.sqrt_pos.mpr (hτ 3)
  have hden : 0 < s 0 * s 2 + s 1 * s 3 := by positivity
  have h02 : 0 < s 0 + s 2 := by positivity
  have h13 : 0 < s 1 + s 3 := by positivity
  rw [Fin.sum_univ_four, w0, w1, w2, w3]
  field_simp [hden.ne', h02.ne', h13.ne']
  ring

/-- When all four stopping-time increments equal a positive `ds`, every weight is `1 / 4`. -/
theorem nonUniformWeight_const {ds : ℝ} (hds : 0 < ds) (k : Fin 4) :
    nonUniformWeight (fun _ ↦ ds) k = 1 / 4 := by
  obtain ⟨w0, w1, w2, w3⟩ := nonUniformWeight_eq_sqrt (fun _ ↦ ds) (fun _ ↦ hds)
  have hs : 0 < Real.sqrt ds := Real.sqrt_pos.mpr hds
  fin_cases k
  · change nonUniformWeight _ 0 = _; rw [w0]; field_simp [hs.ne']; ring
  · change nonUniformWeight _ 1 = _; rw [w1]; field_simp [hs.ne']; ring
  · change nonUniformWeight _ 2 = _; rw [w2]; field_simp [hs.ne']; ring
  · change nonUniformWeight _ 3 = _; rw [w3]; field_simp [hs.ne']; ring

/-- Near-boundary example: when `τHat = ![dt^2, dt, dt, dt]` with `0 < dt`, the weights evaluate
to `1 / (1 + √dt)^2`, `√dt / (2(1 + √dt))`, `√dt / (1 + √dt)^2`, `√dt / (2(1 + √dt))`. -/
theorem nonUniformWeight_boundary_example {dt : ℝ} (hdt : 0 < dt) :
    let τHat : Fin 4 → ℝ := ![dt ^ 2, dt, dt, dt]
    nonUniformWeight τHat 0 = 1 / (1 + Real.sqrt dt) ^ 2 ∧
    nonUniformWeight τHat 1 = Real.sqrt dt / (2 * (1 + Real.sqrt dt)) ∧
    nonUniformWeight τHat 2 = Real.sqrt dt / (1 + Real.sqrt dt) ^ 2 ∧
    nonUniformWeight τHat 3 = Real.sqrt dt / (2 * (1 + Real.sqrt dt)) := by
  intro τHat
  have hτ : ∀ k, 0 < τHat k := by
    intro k
    fin_cases k
    · exact sq_pos_of_pos hdt
    · exact hdt
    · exact hdt
    · exact hdt
  obtain ⟨w0, w1, w2, w3⟩ := nonUniformWeight_eq_sqrt τHat hτ
  have hτ0 : τHat 0 = dt ^ 2 := rfl
  have hτ1 : τHat 1 = dt := rfl
  have hτ2 : τHat 2 = dt := rfl
  have hτ3 : τHat 3 = dt := rfl
  have hs : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
  have h1s : 0 < 1 + Real.sqrt dt := by positivity
  have hs0 : Real.sqrt (dt ^ 2) = dt := Real.sqrt_sq hdt.le
  dsimp only at w0 w1 w2 w3
  rw [hτ0, hτ1, hτ2, hτ3, hs0] at w0 w1 w2 w3
  set s := Real.sqrt dt
  have hdt_sq : dt = s ^ 2 := (Real.sq_sqrt hdt.le).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w0, hdt_sq]; field_simp [hs.ne', h1s.ne']; ring
  · rw [w1, hdt_sq]; field_simp [hs.ne', h1s.ne']; ring
  · rw [w2, hdt_sq]; field_simp [hs.ne', h1s.ne']; ring
  · rw [w3, hdt_sq]; field_simp [hs.ne', h1s.ne']; ring

/-- Moment-matching cancellation of alternating time increments:
`ω₀ τ̂₀ - ω₁ τ̂₁ + ω₂ τ̂₂ - ω₃ τ̂₃ = 0`. -/
theorem nonUniformWeight_tau_balance {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    nonUniformWeight τHat 0 * τHat 0 - nonUniformWeight τHat 1 * τHat 1 +
      nonUniformWeight τHat 2 * τHat 2 - nonUniformWeight τHat 3 * τHat 3 = 0 := by
  obtain ⟨w0, w1, w2, w3⟩ := nonUniformWeight_eq_sqrt τHat hτ
  set s := fun k ↦ Real.sqrt (τHat k)
  have hs0 : 0 < s 0 := Real.sqrt_pos.mpr (hτ 0)
  have hs1 : 0 < s 1 := Real.sqrt_pos.mpr (hτ 1)
  have hs2 : 0 < s 2 := Real.sqrt_pos.mpr (hτ 2)
  have hs3 : 0 < s 3 := Real.sqrt_pos.mpr (hτ 3)
  have hden : 0 < s 0 * s 2 + s 1 * s 3 := by positivity
  have h02 : 0 < s 0 + s 2 := by positivity
  have h13 : 0 < s 1 + s 3 := by positivity
  have hsq : ∀ k, τHat k = s k ^ 2 := fun k ↦ (Real.sq_sqrt (hτ k).le).symm
  rw [w0, w1, w2, w3, hsq 0, hsq 1, hsq 2, hsq 3]
  field_simp [hden.ne', h02.ne', h13.ne']
  ring

/-- Pairwise diffusive cancellation on branches `0` and `2`: `ω₀ √τ̂₀ = ω₂ √τ̂₂`. -/
theorem nonUniformWeight_sqrt_zero_two {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    nonUniformWeight τHat 0 * Real.sqrt (τHat 0) =
      nonUniformWeight τHat 2 * Real.sqrt (τHat 2) := by
  obtain ⟨w0, _, w2, _⟩ := nonUniformWeight_eq_sqrt τHat hτ
  rw [w0, w2]
  ring

/-- Pairwise diffusive cancellation on branches `1` and `3`: `ω₁ √τ̂₁ = ω₃ √τ̂₃`. -/
theorem nonUniformWeight_sqrt_one_three {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    nonUniformWeight τHat 1 * Real.sqrt (τHat 1) =
      nonUniformWeight τHat 3 * Real.sqrt (τHat 3) := by
  obtain ⟨_, w1, _, w3⟩ := nonUniformWeight_eq_sqrt τHat hτ
  rw [w1, w3]
  ring

/-- Exact first-moment cancellation of diffusive x-displacements under `nonUniformWeight`. -/
theorem sum_nonUniformWeight_branchDispX_sqrt (σ₁ ρ : ℝ) {τHat : Fin 4 → ℝ}
    (hτ : ∀ k, 0 < τHat k) :
    ∑ k : Fin 4, nonUniformWeight τHat k * branchDispX σ₁ ρ (τHat k) k = 0 := by
  rw [Fin.sum_univ_four]
  have h02 := nonUniformWeight_sqrt_zero_two hτ
  have h13 := nonUniformWeight_sqrt_one_three hτ
  simp only [branchDispX_def]
  calc
    nonUniformWeight τHat 0 * (alphaCoeff ρ * σ₁ * Real.sqrt (τHat 0)) +
        nonUniformWeight τHat 1 * (-betaCoeff ρ * σ₁ * Real.sqrt (τHat 1)) +
        nonUniformWeight τHat 2 * (-alphaCoeff ρ * σ₁ * Real.sqrt (τHat 2)) +
        nonUniformWeight τHat 3 * (betaCoeff ρ * σ₁ * Real.sqrt (τHat 3))
        = alphaCoeff ρ * σ₁ *
            (nonUniformWeight τHat 0 * Real.sqrt (τHat 0) -
              nonUniformWeight τHat 2 * Real.sqrt (τHat 2)) -
          betaCoeff ρ * σ₁ *
            (nonUniformWeight τHat 1 * Real.sqrt (τHat 1) -
              nonUniformWeight τHat 3 * Real.sqrt (τHat 3)) := by ring
    _ = 0 := by rw [h02, h13]; ring

/-- Exact first-moment cancellation of diffusive y-displacements under `nonUniformWeight`. -/
theorem sum_nonUniformWeight_branchDispY_sqrt (σ₂ ρ : ℝ) {τHat : Fin 4 → ℝ}
    (hτ : ∀ k, 0 < τHat k) :
    ∑ k : Fin 4, nonUniformWeight τHat k * branchDispY σ₂ ρ (τHat k) k = 0 := by
  rw [Fin.sum_univ_four]
  have h02 := nonUniformWeight_sqrt_zero_two hτ
  have h13 := nonUniformWeight_sqrt_one_three hτ
  simp only [branchDispY_def]
  calc
    nonUniformWeight τHat 0 * (alphaCoeff ρ * σ₂ * Real.sqrt (τHat 0)) +
        nonUniformWeight τHat 1 * (betaCoeff ρ * σ₂ * Real.sqrt (τHat 1)) +
        nonUniformWeight τHat 2 * (-alphaCoeff ρ * σ₂ * Real.sqrt (τHat 2)) +
        nonUniformWeight τHat 3 * (-betaCoeff ρ * σ₂ * Real.sqrt (τHat 3))
        = alphaCoeff ρ * σ₂ *
            (nonUniformWeight τHat 0 * Real.sqrt (τHat 0) -
              nonUniformWeight τHat 2 * Real.sqrt (τHat 2)) +
          betaCoeff ρ * σ₂ *
            (nonUniformWeight τHat 1 * Real.sqrt (τHat 1) -
              nonUniformWeight τHat 3 * Real.sqrt (τHat 3)) := by ring
    _ = 0 := by rw [h02, h13]; ring

/-- Weighted mean stopping-time increment `A₁ = ∑ k, ω_k τ̂_k`. -/
noncomputable def nonUniformMeanTime (τHat : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4, nonUniformWeight τHat k * τHat k

/-- Definitional expansion of `nonUniformMeanTime`. -/
theorem nonUniformMeanTime_def (τHat : Fin 4 → ℝ) :
    nonUniformMeanTime τHat = ∑ k : Fin 4, nonUniformWeight τHat k * τHat k :=
  rfl

/-- Positivity of `nonUniformMeanTime` when all branch increments are positive. -/
theorem nonUniformMeanTime_pos {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    0 < nonUniformMeanTime τHat := by
  have hsum := sum_nonUniformWeight hτ
  set τmin := min (min (τHat 0) (τHat 1)) (min (τHat 2) (τHat 3))
  have hmin_pos : 0 < τmin := lt_min (lt_min (hτ 0) (hτ 1)) (lt_min (hτ 2) (hτ 3))
  have hle : ∀ k : Fin 4, τmin ≤ τHat k := fun k ↦ by
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hbound : τmin ≤ nonUniformMeanTime τHat := by
    calc
      τmin = (∑ k : Fin 4, nonUniformWeight τHat k) * τmin := by rw [hsum, one_mul]
      _ = ∑ k : Fin 4, nonUniformWeight τHat k * τmin := by rw [Finset.sum_mul]
      _ ≤ ∑ k : Fin 4, nonUniformWeight τHat k * τHat k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hle k) (nonUniformWeight_nonneg τHat k)
  exact lt_of_lt_of_le hmin_pos hbound

/-- Upper bound `nonUniformMeanTime τHat ≤ dt` when `0 < τHat k ≤ dt`. -/
theorem nonUniformMeanTime_le {τHat : Fin 4 → ℝ} {dt : ℝ} (hτ : ∀ k, 0 < τHat k)
    (hle : ∀ k, τHat k ≤ dt) :
    nonUniformMeanTime τHat ≤ dt := by
  calc
    nonUniformMeanTime τHat = ∑ k : Fin 4, nonUniformWeight τHat k * τHat k := rfl
    _ ≤ ∑ k : Fin 4, nonUniformWeight τHat k * dt := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hle k) (nonUniformWeight_nonneg τHat k)
    _ = (∑ k : Fin 4, nonUniformWeight τHat k) * dt := by rw [← Finset.sum_mul]
    _ = dt := by rw [sum_nonUniformWeight hτ, one_mul]

private lemma nonUniformMeanTime_split {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    nonUniformWeight τHat 0 * τHat 0 + nonUniformWeight τHat 2 * τHat 2 =
      nonUniformMeanTime τHat / 2 ∧
    nonUniformWeight τHat 1 * τHat 1 + nonUniformWeight τHat 3 * τHat 3 =
      nonUniformMeanTime τHat / 2 := by
  have hbal := nonUniformWeight_tau_balance hτ
  have hdef : nonUniformMeanTime τHat =
      nonUniformWeight τHat 0 * τHat 0 + nonUniformWeight τHat 1 * τHat 1 +
      nonUniformWeight τHat 2 * τHat 2 + nonUniformWeight τHat 3 * τHat 3 := by
    rw [nonUniformMeanTime_def, Fin.sum_univ_four]
  constructor <;> linarith

/-- Second-moment matching in `x`: `∑ ω_k (dX_k)^2 = A₁ σ₁²`. -/
theorem sum_nonUniformWeight_branchDispX_sq (σ₁ ρ : ℝ) {τHat : Fin 4 → ℝ}
    (hτ : ∀ k, 0 < τHat k) :
    ∑ k : Fin 4, nonUniformWeight τHat k * branchDispX σ₁ ρ (τHat k) k ^ 2 =
      nonUniformMeanTime τHat * σ₁ ^ 2 := by
  obtain ⟨h02, h13⟩ := nonUniformMeanTime_split hτ
  have hsq : ∀ k, Real.sqrt (τHat k) ^ 2 = τHat k := fun k ↦ Real.sq_sqrt (hτ k).le
  have hab := alphaCoeff_sq_add_betaCoeff_sq ρ
  rw [Fin.sum_univ_four]
  simp only [branchDispX_def]
  calc
    nonUniformWeight τHat 0 * (alphaCoeff ρ * σ₁ * Real.sqrt (τHat 0)) ^ 2 +
        nonUniformWeight τHat 1 * (-betaCoeff ρ * σ₁ * Real.sqrt (τHat 1)) ^ 2 +
        nonUniformWeight τHat 2 * (-alphaCoeff ρ * σ₁ * Real.sqrt (τHat 2)) ^ 2 +
        nonUniformWeight τHat 3 * (betaCoeff ρ * σ₁ * Real.sqrt (τHat 3)) ^ 2
        = (nonUniformWeight τHat 0 * Real.sqrt (τHat 0) ^ 2 +
            nonUniformWeight τHat 2 * Real.sqrt (τHat 2) ^ 2) * alphaCoeff ρ ^ 2 * σ₁ ^ 2 +
          (nonUniformWeight τHat 1 * Real.sqrt (τHat 1) ^ 2 +
            nonUniformWeight τHat 3 * Real.sqrt (τHat 3) ^ 2) * betaCoeff ρ ^ 2 * σ₁ ^ 2 := by
            ring
    _ = (nonUniformMeanTime τHat / 2) * (alphaCoeff ρ ^ 2 + betaCoeff ρ ^ 2) * σ₁ ^ 2 := by
          rw [hsq 0, hsq 1, hsq 2, hsq 3, h02, h13]; ring
    _ = nonUniformMeanTime τHat * σ₁ ^ 2 := by rw [hab]; ring

/-- Second-moment matching in `y`: `∑ ω_k (dY_k)^2 = A₁ σ₂²`. -/
theorem sum_nonUniformWeight_branchDispY_sq (σ₂ ρ : ℝ) {τHat : Fin 4 → ℝ}
    (hτ : ∀ k, 0 < τHat k) :
    ∑ k : Fin 4, nonUniformWeight τHat k * branchDispY σ₂ ρ (τHat k) k ^ 2 =
      nonUniformMeanTime τHat * σ₂ ^ 2 := by
  obtain ⟨h02, h13⟩ := nonUniformMeanTime_split hτ
  have hsq : ∀ k, Real.sqrt (τHat k) ^ 2 = τHat k := fun k ↦ Real.sq_sqrt (hτ k).le
  have hab := alphaCoeff_sq_add_betaCoeff_sq ρ
  rw [Fin.sum_univ_four]
  simp only [branchDispY_def]
  calc
    nonUniformWeight τHat 0 * (alphaCoeff ρ * σ₂ * Real.sqrt (τHat 0)) ^ 2 +
        nonUniformWeight τHat 1 * (betaCoeff ρ * σ₂ * Real.sqrt (τHat 1)) ^ 2 +
        nonUniformWeight τHat 2 * (-alphaCoeff ρ * σ₂ * Real.sqrt (τHat 2)) ^ 2 +
        nonUniformWeight τHat 3 * (-betaCoeff ρ * σ₂ * Real.sqrt (τHat 3)) ^ 2
        = (nonUniformWeight τHat 0 * Real.sqrt (τHat 0) ^ 2 +
            nonUniformWeight τHat 2 * Real.sqrt (τHat 2) ^ 2) * alphaCoeff ρ ^ 2 * σ₂ ^ 2 +
          (nonUniformWeight τHat 1 * Real.sqrt (τHat 1) ^ 2 +
            nonUniformWeight τHat 3 * Real.sqrt (τHat 3) ^ 2) * betaCoeff ρ ^ 2 * σ₂ ^ 2 := by
            ring
    _ = (nonUniformMeanTime τHat / 2) * (alphaCoeff ρ ^ 2 + betaCoeff ρ ^ 2) * σ₂ ^ 2 := by
          rw [hsq 0, hsq 1, hsq 2, hsq 3, h02, h13]; ring
    _ = nonUniformMeanTime τHat * σ₂ ^ 2 := by rw [hab]; ring

/-- Mixed second-moment matching: `∑ ω_k dX_k dY_k = A₁ ρ σ₁ σ₂`. -/
theorem sum_nonUniformWeight_branchDispX_mul_branchDispY (σ₁ σ₂ : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) {τHat : Fin 4 → ℝ} (hτ : ∀ k, 0 < τHat k) :
    ∑ k : Fin 4,
        nonUniformWeight τHat k *
          (branchDispX σ₁ ρ (τHat k) k * branchDispY σ₂ ρ (τHat k) k) =
      nonUniformMeanTime τHat * (ρ * σ₁ * σ₂) := by
  obtain ⟨h02, h13⟩ := nonUniformMeanTime_split hτ
  have hsq : ∀ k, Real.sqrt (τHat k) ^ 2 = τHat k := fun k ↦ Real.sq_sqrt (hτ k).le
  have hab := alphaCoeff_sq_sub_betaCoeff_sq hρ
  rw [Fin.sum_univ_four]
  simp only [branchDispX_def, branchDispY_def]
  calc
    nonUniformWeight τHat 0 *
          (alphaCoeff ρ * σ₁ * Real.sqrt (τHat 0) *
            (alphaCoeff ρ * σ₂ * Real.sqrt (τHat 0))) +
        nonUniformWeight τHat 1 *
          (-betaCoeff ρ * σ₁ * Real.sqrt (τHat 1) *
            (betaCoeff ρ * σ₂ * Real.sqrt (τHat 1))) +
        nonUniformWeight τHat 2 *
          (-alphaCoeff ρ * σ₁ * Real.sqrt (τHat 2) *
            (-alphaCoeff ρ * σ₂ * Real.sqrt (τHat 2))) +
        nonUniformWeight τHat 3 *
          (betaCoeff ρ * σ₁ * Real.sqrt (τHat 3) *
            (-betaCoeff ρ * σ₂ * Real.sqrt (τHat 3)))
        = (nonUniformWeight τHat 0 * Real.sqrt (τHat 0) ^ 2 +
            nonUniformWeight τHat 2 * Real.sqrt (τHat 2) ^ 2) *
            alphaCoeff ρ ^ 2 * σ₁ * σ₂ -
          (nonUniformWeight τHat 1 * Real.sqrt (τHat 1) ^ 2 +
            nonUniformWeight τHat 3 * Real.sqrt (τHat 3) ^ 2) *
            betaCoeff ρ ^ 2 * σ₁ * σ₂ := by ring
    _ = (nonUniformMeanTime τHat / 2) * (alphaCoeff ρ ^ 2 - betaCoeff ρ ^ 2) * σ₁ * σ₂ := by
          rw [hsq 0, hsq 1, hsq 2, hsq 3, h02, h13]; ring
    _ = nonUniformMeanTime τHat * (ρ * σ₁ * σ₂) := by rw [hab]; ring

/-! ### 3. Explicit Non-Uniform Stopping-Time Scheme -/

/-- Branch payoff evaluation `U(X_{τ_k}^{h,k}, Y_{τ_k}^{h,k}, τ_k)` for an interior point
`(x, y)` at time `t`: uses spatial bilinear interpolation `bilinearInterp` when `τ̂_k = Δt`
and the endpoint remains in `g.rectOmega`, and Dirichlet boundary data `phiBdy` otherwise. -/
noncomputable def nonUniformBranchPayoff (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (x y t : ℝ) (k : Fin 4) : ℝ := by
  classical
  exact
    let τHat := dirichletStopInc g L x y t k
    let xk := branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) τHat x k
    let yk := branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) τHat y k
    if τHat = g.dt ∧ (xk, yk) ∈ g.rectOmega then
      bilinearInterp g uNext xk yk
    else
      phiBdy xk yk (t + τHat)

/-- Branch payoff evaluates via `bilinearInterp` when `τ̂_k = g.dt` and the endpoint lies in
`g.rectOmega`. -/
theorem nonUniformBranchPayoff_of_interior (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (x y t : ℝ) (k : Fin 4)
    (h : dirichletStopInc g L x y t k = g.dt ∧
      (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k,
       branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k) ∈
        g.rectOmega) :
    nonUniformBranchPayoff g L phiBdy uNext x y t k =
      bilinearInterp g uNext
        (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k)
        (branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k) := by
  classical
  change (if _ then _ else _) = _
  rw [ite_eq_left_iff]
  intro hnot
  exact absurd h hnot

/-- Branch payoff evaluates via `phiBdy` when the branch stops early or lands outside
`g.rectOmega`. -/
theorem nonUniformBranchPayoff_of_not_interior (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (x y t : ℝ) (k : Fin 4)
    (h : ¬ (dirichletStopInc g L x y t k = g.dt ∧
      (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k,
       branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k) ∈
        g.rectOmega)) :
    nonUniformBranchPayoff g L phiBdy uNext x y t k =
      phiBdy
        (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k)
        (branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k)
        (t + dirichletStopInc g L x y t k) := by
  classical
  change (if _ then _ else _) = _
  rw [ite_eq_right_iff]
  intro hpos
  exact absurd hpos h

/-- Single-node update of the explicit non-uniform stopping-time scheme at time level `n`
and spatial index `(i, j)`. Interior nodes apply the weighted expectation update; boundary nodes
apply `phiBdy`. -/
noncomputable def nonUniformNodeEval (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) : ℝ :=
  let x := g.xNode i
  let y := g.yNode j
  let t := g.tNode n
  if 1 ≤ (i : ℕ) ∧ (i : ℕ) < g.M₁ ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) < g.M₂ then
    let τHat : Fin 4 → ℝ := fun k ↦ dirichletStopInc g L x y t k
    let ω : Fin 4 → ℝ := fun k ↦ nonUniformWeight τHat k
    let rNode := L.r x y t
    ∑ k : Fin 4,
      (ω k / (1 + rNode * τHat k)) *
        nonUniformBranchPayoff g L phiBdy uNext x y t k
  else
    phiBdy x y t

/-- Definitional expansion of `nonUniformNodeEval`. -/
theorem nonUniformNodeEval_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    nonUniformNodeEval g L phiBdy uNext n i j =
      if 1 ≤ (i : ℕ) ∧ (i : ℕ) < g.M₁ ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) < g.M₂ then
        ∑ k : Fin 4,
          (nonUniformWeight (fun m ↦ dirichletStopInc g L (g.xNode i) (g.yNode j) (g.tNode n) m)
              k /
            (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) *
              dirichletStopInc g L (g.xNode i) (g.yNode j) (g.tNode n) k)) *
            nonUniformBranchPayoff g L phiBdy uNext (g.xNode i) (g.yNode j) (g.tNode n) k
      else
        phiBdy (g.xNode i) (g.yNode j) (g.tNode n) :=
  rfl

/-- One backward time step from level `n + 1` (`uNext`) to level `n`. -/
noncomputable def nonUniformStep (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
  fun i j ↦ nonUniformNodeEval g L phiBdy uNext n i j

/-- Definitional expansion of `nonUniformStep`. -/
theorem nonUniformStep_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    (n : ℕ) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    nonUniformStep g L phiBdy uNext n i j = nonUniformNodeEval g L phiBdy uNext n i j :=
  rfl

/-- Auxiliary backward time-marching function indexed by remaining steps `m = g.N - n`. -/
noncomputable def nonUniformSchemeAux (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ) :
    ℕ → Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ
  | 0 => fun i j ↦ phiTerm (g.xNode i) (g.yNode j)
  | m + 1 => nonUniformStep g L phiBdy (nonUniformSchemeAux g L phiTerm phiBdy m) (g.N - (m + 1))

/-- Base case (`m = 0`) of `nonUniformSchemeAux` evaluating terminal data `phiTerm`. -/
@[simp]
theorem nonUniformSchemeAux_zero (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    nonUniformSchemeAux g L phiTerm phiBdy 0 i j = phiTerm (g.xNode i) (g.yNode j) :=
  rfl

/-- Recursive step (`m + 1`) of `nonUniformSchemeAux`. -/
theorem nonUniformSchemeAux_succ (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ) (m : ℕ) :
    nonUniformSchemeAux g L phiTerm phiBdy (m + 1) =
      nonUniformStep g L phiBdy (nonUniformSchemeAux g L phiTerm phiBdy m) (g.N - (m + 1)) :=
  rfl

/-- Full discrete solution produced by the explicit non-uniform stopping-time scheme across all
time levels `n ∈ Fin (g.N + 1)`, computed backward from terminal data `phiTerm` at `t_N = T`. -/
noncomputable def nonUniformScheme (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ) :
    Fin (g.N + 1) → Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ :=
  fun n ↦ nonUniformSchemeAux g L phiTerm phiBdy (g.N - n)

/-- Definitional expansion of `nonUniformScheme`. -/
theorem nonUniformScheme_def (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ) (n : Fin (g.N + 1)) :
    nonUniformScheme g L phiTerm phiBdy n =
      nonUniformSchemeAux g L phiTerm phiBdy (g.N - n) :=
  rfl

/-- At the terminal time level `n = g.N`, `nonUniformScheme` equals `phiTerm`. -/
@[simp]
theorem nonUniformScheme_last (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)) :
    nonUniformScheme g L phiTerm phiBdy (Fin.last g.N) i j =
      phiTerm (g.xNode i) (g.yNode j) := by
  rw [nonUniformScheme_def, Fin.val_last, Nat.sub_self, nonUniformSchemeAux_zero]

/-- Backward recurrence relation for `nonUniformScheme` at step `n < g.N`. -/
theorem nonUniformScheme_succ_eq (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    {n : ℕ} (hn : n < g.N) :
    nonUniformScheme g L phiTerm phiBdy ⟨n, Nat.lt_succ_of_lt hn⟩ =
      nonUniformStep g L phiBdy
        (nonUniformScheme g L phiTerm phiBdy ⟨n + 1, Nat.succ_lt_succ hn⟩) n := by
  have h1 : g.N - n = (g.N - (n + 1)) + 1 := by omega
  have h2 : g.N - ((g.N - (n + 1)) + 1) = n := by omega
  rw [nonUniformScheme_def, nonUniformScheme_def]
  dsimp only
  rw [h1, nonUniformSchemeAux_succ, h2]

/-- An interior grid index `(i, j)` maps to an interior spatial point `(x_i, y_j) ∈ g.rectOmega`. -/
theorem interior_node_mem_rectOmega (g : SpaceTimeGrid)
    {i : Fin (g.M₁ + 1)} {j : Fin (g.M₂ + 1)}
    (hint : 1 ≤ (i : ℕ) ∧ (i : ℕ) < g.M₁ ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) < g.M₂) :
    (g.xNode i, g.yNode j) ∈ g.rectOmega :=
  ⟨g.xNode_mem_Ioo hint.1 hint.2.1, g.yNode_mem_Ioo hint.2.2.1 hint.2.2.2⟩

/-- Any non-interior grid index `(i, j)` maps to a boundary point in `g.closedOmega \ g.rectOmega`.
-/
theorem boundary_node_mem_closed_diff_rect (g : SpaceTimeGrid)
    {i : Fin (g.M₁ + 1)} {j : Fin (g.M₂ + 1)}
    (hbdy : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < g.M₁ ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) < g.M₂)) :
    (g.xNode i, g.yNode j) ∈ g.closedOmega \ g.rectOmega := by
  have hi_le : (i : ℕ) ≤ g.M₁ := Nat.lt_succ_iff.mp i.isLt
  have hj_le : (j : ℕ) ≤ g.M₂ := Nat.lt_succ_iff.mp j.isLt
  refine ⟨⟨g.xNode_mem_Icc hi_le, g.yNode_mem_Icc hj_le⟩, fun hmem ↦ hbdy ?_⟩
  have hx := hmem.1
  have hy := hmem.2
  have hi0 : 1 ≤ (i : ℕ) := by
    by_contra h0
    have hiz : (i : ℕ) = 0 := by omega
    have hxeq : g.xNode i = g.x₀ := by
      rw [SpaceTimeGrid.xNode_def, hiz, Nat.cast_zero, zero_mul, add_zero]
    linarith [hx.1]
  have hi1 : (i : ℕ) < g.M₁ := by
    by_contra h1
    have him : (i : ℕ) = g.M₁ := by omega
    have hxeq : g.xNode i = g.xₘ₁ := by
      have hm := g.xNode_M₁
      rwa [← him] at hm
    linarith [hx.2]
  have hj0 : 1 ≤ (j : ℕ) := by
    by_contra h0
    have hjz : (j : ℕ) = 0 := by omega
    have hyeq : g.yNode j = g.y₀ := by
      rw [SpaceTimeGrid.yNode_def, hjz, Nat.cast_zero, zero_mul, add_zero]
    linarith [hy.1]
  have hj1 : (j : ℕ) < g.M₂ := by
    by_contra h1
    have hjm : (j : ℕ) = g.M₂ := by omega
    have hyeq : g.yNode j = g.yₘ₂ := by
      have hm := g.yNode_M₂
      rwa [← hjm] at hm
    linarith [hy.2]
  exact ⟨hi0, hi1, hj0, hj1⟩

/-- Any stopped branch endpoint that either stops early or lands outside `g.rectOmega` lies on
`∂Ω = g.closedOmega \ g.rectOmega`, and its stopping time lies in `[0, g.T]`. -/
theorem branch_bdy_mem (g : SpaceTimeGrid) (L : ParabolicOperator)
    {x y t : ℝ} (hxy : (x, y) ∈ g.rectOmega) (ht0 : 0 ≤ t) (ht1 : t + g.dt ≤ g.T) (k : Fin 4)
    (hnot : ¬ (dirichletStopInc g L x y t k = g.dt ∧
      (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k,
       branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k) ∈
        g.rectOmega)) :
    (branchX (L.b₁ x y t) (L.σ₁ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) x k,
     branchY (L.b₂ x y t) (L.σ₂ x y t) (L.ρ x y t) (dirichletStopInc g L x y t k) y k) ∈
      g.closedOmega \ g.rectOmega ∧
    t + dirichletStopInc g L x y t k ∈ Icc (0 : ℝ) g.T := by
  have hclosed := branch_dirichletStopInc_mem_closedOmega g L hxy t k
  have hτ0 := dirichletStopInc_nonneg g L x y t k
  have hτ1 := dirichletStopInc_le_dt g L x y t k
  refine ⟨⟨hclosed, fun hrect ↦ hnot ⟨?_, hrect⟩⟩, ⟨by linarith, by linarith⟩⟩
  by_contra hne
  have hlt : dirichletStopInc g L x y t k < g.dt := lt_of_le_of_ne hτ1 hne
  exact not_mem_rectOmega_of_dirichletStopInc_lt_dt g L x y t k hlt hrect

/-- Single-step positivity preservation: if `uNext ≥ 0` and boundary data `phiBdy ≥ 0` on
`∂Ω × [0, T]`, and `L.r ≥ 0` on `g.spaceTimeBox`, then `nonUniformStep` is nonnegative. -/
theorem nonUniformStep_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) {uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ}
    {n : ℕ} (hn : n < g.N) (hL : L.AdmissibleOn g.spaceTimeBox)
    (hu : ∀ i j, 0 ≤ uNext i j)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      0 ≤ phiBdy x y t) :
    ∀ i j, 0 ≤ nonUniformStep g L phiBdy uNext n i j := by
  intro i j
  rw [nonUniformStep_def, nonUniformNodeEval_def]
  split_ifs with hint
  · have hxy := interior_node_mem_rectOmega g hint
    have ht_icc : g.tNode n ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn.le
    have ht_add : g.tNode n + g.dt ≤ g.T := g.tNode_add_dt_le hn
    have hr : 0 ≤ L.r (g.xNode i) (g.yNode j) (g.tNode n) :=
      (hL (g.xNode i, g.yNode j, g.tNode n)
        ⟨Ioo_subset_Icc_self hxy.1, Ioo_subset_Icc_self hxy.2, ht_icc⟩).2.2.2
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
    · refine div_nonneg (nonUniformWeight_nonneg _ k) ?_
      have hτ0 := dirichletStopInc_nonneg g L (g.xNode i) (g.yNode j) (g.tNode n) k
      linarith [mul_nonneg hr hτ0]
    · by_cases hcase : dirichletStopInc g L (g.xNode i) (g.yNode j) (g.tNode n) k = g.dt ∧
          (branchX (L.b₁ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.σ₁ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.ρ (g.xNode i) (g.yNode j) (g.tNode n))
              (dirichletStopInc g L (g.xNode i) (g.yNode j) (g.tNode n) k) (g.xNode i) k,
           branchY (L.b₂ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.σ₂ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.ρ (g.xNode i) (g.yNode j) (g.tNode n))
              (dirichletStopInc g L (g.xNode i) (g.yNode j) (g.tNode n) k) (g.yNode j) k) ∈
            g.rectOmega
      · rw [nonUniformBranchPayoff_of_interior g L phiBdy uNext _ _ _ k hcase]
        exact bilinearInterp_nonneg g hu _ _
      · rw [nonUniformBranchPayoff_of_not_interior g L phiBdy uNext _ _ _ k hcase]
        have hmem := branch_bdy_mem g L hxy ht_icc.1 ht_add k hcase
        exact hbdy _ _ _ hmem.1 hmem.2
  · exact hbdy _ _ _ (boundary_node_mem_closed_diff_rect g hint) (g.tNode_mem_Icc hn.le)

/-- Global positivity preservation across all backward time steps of `nonUniformScheme`. -/
theorem nonUniformScheme_nonneg (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (hL : L.AdmissibleOn g.spaceTimeBox)
    (hterm : ∀ x y, (x, y) ∈ g.closedOmega → 0 ≤ phiTerm x y)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      0 ≤ phiBdy x y t) :
    ∀ (n : Fin (g.N + 1)) (i : Fin (g.M₁ + 1)) (j : Fin (g.M₂ + 1)),
      0 ≤ nonUniformScheme g L phiTerm phiBdy n i j := by
  have haux : ∀ m : ℕ, m ≤ g.N →
      ∀ i j, 0 ≤ nonUniformSchemeAux g L phiTerm phiBdy m i j := by
    intro m
    induction m with
    | zero =>
      intro _ i j
      rw [nonUniformSchemeAux_zero]
      have hx := g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt)
      have hy := g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)
      exact hterm _ _ ⟨hx, hy⟩
    | succ m ih =>
      intro hm i j
      have hm0 : m ≤ g.N := Nat.le_of_succ_le hm
      have hn : g.N - (m + 1) < g.N := by omega
      rw [nonUniformSchemeAux_succ]
      exact nonUniformStep_nonneg g L phiBdy hn hL (ih hm0) hbdy i j
  intro n i j
  rw [nonUniformScheme_def]
  exact haux (g.N - n) (Nat.sub_le _ _) i j

/-- Single-step `L^∞` stability: `‖nonUniformStep ...‖_∞ ≤ max ‖uNext‖_∞ B_bdy`. -/
theorem nonUniformStep_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiBdy : ℝ → ℝ → ℝ → ℝ) (uNext : Fin (g.M₁ + 1) → Fin (g.M₂ + 1) → ℝ)
    {n : ℕ} (hn : n < g.N) (hL : L.AdmissibleOn g.spaceTimeBox) {B_bdy : ℝ}
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      |phiBdy x y t| ≤ B_bdy) :
    gridSupNorm g (nonUniformStep g L phiBdy uNext n) ≤ max (gridSupNorm g uNext) B_bdy := by
  refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
  rw [nonUniformStep_def, nonUniformNodeEval_def]
  split_ifs with hint
  · have hxy := interior_node_mem_rectOmega g hint
    have ht_icc : g.tNode n ∈ Icc (0 : ℝ) g.T := g.tNode_mem_Icc hn.le
    have ht_add : g.tNode n + g.dt ≤ g.T := g.tNode_add_dt_le hn
    set τHat : Fin 4 → ℝ := fun k ↦ dirichletStopInc g L (g.xNode i) (g.yNode j) (g.tNode n) k
    have hτ_pos : ∀ k, 0 < τHat k := fun k ↦ dirichletStopInc_pos g L hxy (g.tNode n) k
    have hr : 0 ≤ L.r (g.xNode i) (g.yNode j) (g.tNode n) :=
      (hL (g.xNode i, g.yNode j, g.tNode n)
        ⟨Ioo_subset_Icc_self hxy.1, Ioo_subset_Icc_self hxy.2, ht_icc⟩).2.2.2
    set M := max (gridSupNorm g uNext) B_bdy
    have hM : 0 ≤ M := le_trans (gridSupNorm_nonneg g uNext) (le_max_left _ _)
    have hpay : ∀ k : Fin 4,
        |nonUniformBranchPayoff g L phiBdy uNext (g.xNode i) (g.yNode j) (g.tNode n) k| ≤ M := by
      intro k
      by_cases hcase : τHat k = g.dt ∧
          (branchX (L.b₁ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.σ₁ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.ρ (g.xNode i) (g.yNode j) (g.tNode n)) (τHat k) (g.xNode i) k,
           branchY (L.b₂ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.σ₂ (g.xNode i) (g.yNode j) (g.tNode n))
              (L.ρ (g.xNode i) (g.yNode j) (g.tNode n)) (τHat k) (g.yNode j) k) ∈
            g.rectOmega
      · rw [nonUniformBranchPayoff_of_interior g L phiBdy uNext _ _ _ k hcase]
        exact (abs_bilinearInterp_le g uNext _ _).trans (le_max_left _ _)
      · rw [nonUniformBranchPayoff_of_not_interior g L phiBdy uNext _ _ _ k hcase]
        have hmem := branch_bdy_mem g L hxy ht_icc.1 ht_add k hcase
        exact (hbdy _ _ _ hmem.1 hmem.2).trans (le_max_right _ _)
    have hw_bound : ∀ k : Fin 4,
        nonUniformWeight τHat k / (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k) ≤
          nonUniformWeight τHat k := by
      intro k
      have hden : 1 ≤ 1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k := by
        linarith [mul_nonneg hr (hτ_pos k).le]
      exact div_le_self (nonUniformWeight_nonneg τHat k) hden
    have hw_nonneg : ∀ k : Fin 4,
        0 ≤ nonUniformWeight τHat k /
          (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k) := fun k ↦ by
      have hden : 0 < 1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k := by
        linarith [mul_nonneg hr (hτ_pos k).le]
      exact div_nonneg (nonUniformWeight_nonneg τHat k) hden.le
    calc
      |∑ k : Fin 4,
          (nonUniformWeight τHat k / (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k)) *
            nonUniformBranchPayoff g L phiBdy uNext (g.xNode i) (g.yNode j) (g.tNode n) k|
          ≤ ∑ k : Fin 4,
              |(nonUniformWeight τHat k /
                  (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k)) *
                nonUniformBranchPayoff g L phiBdy uNext (g.xNode i) (g.yNode j) (g.tNode n) k| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 4,
            (nonUniformWeight τHat k / (1 + L.r (g.xNode i) (g.yNode j) (g.tNode n) * τHat k)) *
              |nonUniformBranchPayoff g L phiBdy uNext (g.xNode i) (g.yNode j) (g.tNode n) k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
      _ ≤ ∑ k : Fin 4, nonUniformWeight τHat k * M := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul (hw_bound k) (hpay k) (abs_nonneg _) (nonUniformWeight_nonneg τHat k)
      _ = (∑ k : Fin 4, nonUniformWeight τHat k) * M := by rw [← Finset.sum_mul]
      _ = M := by rw [sum_nonUniformWeight hτ_pos, one_mul]
  · exact (hbdy _ _ _ (boundary_node_mem_closed_diff_rect g hint)
      (g.tNode_mem_Icc hn.le)).trans (le_max_right _ _)

/-- Unconditional global `L^∞` stability across all backward time levels of `nonUniformScheme`. -/
theorem nonUniformScheme_sup_le (g : SpaceTimeGrid) (L : ParabolicOperator)
    (phiTerm : ℝ → ℝ → ℝ) (phiBdy : ℝ → ℝ → ℝ → ℝ)
    (hL : L.AdmissibleOn g.spaceTimeBox) {B_term B_bdy : ℝ}
    (hterm : ∀ x y, (x, y) ∈ g.closedOmega → |phiTerm x y| ≤ B_term)
    (hbdy : ∀ x y t, (x, y) ∈ g.closedOmega \ g.rectOmega → t ∈ Icc (0 : ℝ) g.T →
      |phiBdy x y t| ≤ B_bdy) :
    ∀ n : Fin (g.N + 1),
      gridSupNorm g (nonUniformScheme g L phiTerm phiBdy n) ≤ max B_term B_bdy := by
  have haux : ∀ m : ℕ, m ≤ g.N →
      gridSupNorm g (nonUniformSchemeAux g L phiTerm phiBdy m) ≤ max B_term B_bdy := by
    intro m
    induction m with
    | zero =>
      intro _
      refine gridSupNorm_le_of_forall g _ fun i j ↦ ?_
      rw [nonUniformSchemeAux_zero]
      have hx := g.xNode_mem_Icc (Nat.lt_succ_iff.mp i.isLt)
      have hy := g.yNode_mem_Icc (Nat.lt_succ_iff.mp j.isLt)
      exact (hterm _ _ ⟨hx, hy⟩).trans (le_max_left _ _)
    | succ m ih =>
      intro hm
      have hm0 : m ≤ g.N := Nat.le_of_succ_le hm
      have hn : g.N - (m + 1) < g.N := by omega
      rw [nonUniformSchemeAux_succ]
      have hstep := nonUniformStep_sup_le g L phiBdy
        (nonUniformSchemeAux g L phiTerm phiBdy m) hn hL hbdy
      exact hstep.trans (max_le (ih hm0) (le_max_right _ _))
  intro n
  rw [nonUniformScheme_def]
  exact haux (g.N - n) (Nat.sub_le _ _)

/-- For the model coefficients `b₁ = b₂ = 0`, `σ₁ = σ₂ = 1`, `ρ = 1` in the boundary-degradation
remark, we have `alphaCoeff 1 = √2` and `betaCoeff 1 = 0`, so branches `1` and `3` stay at
`(x, y)` while branches `0` and `2` displace diagonally by `±√(2 * τHat k)`. -/
theorem naiveBranch_counterexample_coeff (x y : ℝ) {τHat : Fin 4 → ℝ}
    (hτ : ∀ k, 0 ≤ τHat k) :
    alphaCoeff 1 = Real.sqrt 2 ∧
    betaCoeff 1 = 0 ∧
    (branchX 0 1 1 (τHat 0) x 0, branchY 0 1 1 (τHat 0) y 0) =
      (x + Real.sqrt (2 * τHat 0), y + Real.sqrt (2 * τHat 0)) ∧
    (branchX 0 1 1 (τHat 1) x 1, branchY 0 1 1 (τHat 1) y 1) = (x, y) ∧
    (branchX 0 1 1 (τHat 2) x 2, branchY 0 1 1 (τHat 2) y 2) =
      (x - Real.sqrt (2 * τHat 2), y - Real.sqrt (2 * τHat 2)) ∧
    (branchX 0 1 1 (τHat 3) x 3, branchY 0 1 1 (τHat 3) y 3) = (x, y) := by
  have hsum := alphaCoeff_sq_add_betaCoeff_sq 1
  have hdiff := alphaCoeff_sq_sub_betaCoeff_sq (ρ := 1) ⟨by norm_num, le_rfl⟩
  have hβ2 : betaCoeff 1 ^ 2 = 0 := by linarith
  have hβ : betaCoeff 1 = 0 := sq_eq_zero_iff.mp hβ2
  have hα2 : alphaCoeff 1 ^ 2 = 2 := by linarith
  have hα_nn : 0 ≤ alphaCoeff 1 := (alphaCoeff_mem_Icc 1).1
  have hα : alphaCoeff 1 = Real.sqrt 2 := by
    rw [← Real.sqrt_sq hα_nn, hα2]
  have hmul0 : Real.sqrt 2 * Real.sqrt (τHat 0) = Real.sqrt (2 * τHat 0) := by
    rw [mul_comm, ← Real.sqrt_mul (hτ 0) 2, mul_comm]
  have hmul2 : Real.sqrt 2 * Real.sqrt (τHat 2) = Real.sqrt (2 * τHat 2) := by
    rw [mul_comm, ← Real.sqrt_mul (hτ 2) 2, mul_comm]
  have hx0 : alphaCoeff 1 * 1 * Real.sqrt (τHat 0) = Real.sqrt (2 * τHat 0) := by
    rw [hα, mul_one, hmul0]
  have hx2 : -alphaCoeff 1 * 1 * Real.sqrt (τHat 2) = -Real.sqrt (2 * τHat 2) := by
    rw [hα]
    calc
      -(Real.sqrt 2) * 1 * Real.sqrt (τHat 2) = -(Real.sqrt 2 * Real.sqrt (τHat 2)) := by ring
      _ = -Real.sqrt (2 * τHat 2) := by rw [hmul2]
  refine ⟨hα, hβ, ?_, ?_, ?_, ?_⟩
  · rw [branchX_def, branchY_def, branchDispX_def, branchDispY_def]
    ext <;> dsimp only <;> rw [hx0] <;> ring
  · rw [branchX_def, branchY_def, branchDispX_def, branchDispY_def]
    ext <;> dsimp only <;> rw [hβ] <;> ring
  · rw [branchX_def, branchY_def, branchDispX_def, branchDispY_def]
    ext <;> dsimp only <;> rw [hx2] <;> ring
  · rw [branchX_def, branchY_def, branchDispX_def, branchDispY_def]
    ext <;> dsimp only <;> rw [hβ] <;> ring

/-- Counterexample for the naive equal-weight scheme (`1/4` per branch) in the boundary-degradation
remark: for `b₁ = b₂ = 0`, `σ₁ = σ₂ = 1`, `ρ = 1`, `r = 0`, `f(x, y, t) = x`, and stopping-time
increments `τHat = ![Δt^2, Δt, Δt, Δt]` (`0 ≤ Δt`), the equal-weight `(1/4) ∑ f` error equals
`(√2 / 4) * (Δt - √Δt)`, showing `O(√Δt)` accuracy degradation near the boundary. -/
theorem naiveScheme_order_half_remark (x y t : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    let τHat : Fin 4 → ℝ := ![Δt ^ 2, Δt, Δt, Δt]
    let f : ℝ → ℝ → ℝ → ℝ := fun u _ _ ↦ u
    (1 / 4 : ℝ) * (∑ k : Fin 4,
      f (branchX 0 1 1 (τHat k) x k) (branchY 0 1 1 (τHat k) y k) (t + τHat k)) -
      f x y t = (Real.sqrt 2 / 4) * (Δt - Real.sqrt Δt) := by
  intro τHat f
  have hτ : ∀ k : Fin 4, 0 ≤ τHat k := by
    intro k
    fin_cases k
    · exact sq_nonneg Δt
    · exact hΔt
    · exact hΔt
    · exact hΔt
  obtain ⟨_, _, hb0, hb1, hb2, hb3⟩ := naiveBranch_counterexample_coeff x y hτ
  have hτ0 : τHat 0 = Δt ^ 2 := rfl
  have hτ2 : τHat 2 = Δt := rfl
  have hx0 : branchX 0 1 1 (τHat 0) x 0 = x + Real.sqrt (2 * Δt ^ 2) := by
    have h := congrArg Prod.fst hb0
    rwa [hτ0] at h
  have hx1 : branchX 0 1 1 (τHat 1) x 1 = x := congrArg Prod.fst hb1
  have hx2 : branchX 0 1 1 (τHat 2) x 2 = x - Real.sqrt (2 * Δt) := by
    have h := congrArg Prod.fst hb2
    rwa [hτ2] at h
  have hx3 : branchX 0 1 1 (τHat 3) x 3 = x := congrArg Prod.fst hb3
  have hsq0 : Real.sqrt (2 * Δt ^ 2) = Real.sqrt 2 * Δt := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hΔt]
  have hsq2 : Real.sqrt (2 * Δt) = Real.sqrt 2 * Real.sqrt Δt :=
    Real.sqrt_mul (by norm_num) Δt
  rw [Fin.sum_univ_four]
  dsimp only [f]
  rw [hx0, hx1, hx2, hx3, hsq0, hsq2]
  ring

end Papers.arxiv_2601_10977
