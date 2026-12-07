module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Estrada, Sasha Glendinning, Andrew
   Nugent, "Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation",
   arXiv:2601.07619, https://arxiv.org/abs/2601.07619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Binary Opinion Dynamics, Influence Maximization, and Network Cooperation

Formalization of Sections 3.1–3.3 of Estrada, Glendinning, and Nugent (`arXiv:2601.07619`):

1. **Voter model**: row-stochastic transition matrix
   `Papers.arxiv_2601_07619.voterTransitionMatrix` (`p_{ij} = w_{ij} / ∑_k w_{ik}`), consensus
   fixed points, and complete-graph jump rates `Papers.arxiv_2601_07619.voterCompleteJumpRate`
   with absorbing consensus endpoints `n ∈ {0, N}`.
2. **Synchronous majority dynamics**: update rule `Papers.arxiv_2601_07619.majorityUpdate`
   (Eq. (28)), longest incoming path depth `maxInPathLen` and
   `longestPathLen`, the DAG convergence theorem `majorityUpdate_iterate_eq_of_isAcyclic`
   (Chistikov–Lisowski–Paterson–Turrini 2020), and the SCC condensation stabilization bridge.
3. **Influence maximization & dominating sets**: drift ODE `influenceMaxDrift`, shifted
   out-Laplacian steady-state equivalence, strict row diagonal dominance (`IsUnit`) and `[0, 1]`
   box bounds, concavity of `influenceMaxUtility` (Eq. (30))
   for general directed nonnegative weight matrices (`influenceMaxUtility_concaveOn`) with
   sharpness witnesses, structure-driven dominating sets (`IsStructureDrivenDominatingSet`, `P_3`
   vs `C_3` separation), population-sum preservation and simplex boundary nonnegativity for
   `stubbornAgentDrift` (Eq. (32)), and
   `stubbornAgentCost`.
4. **Dynamic network cooperation**: rewiring rates `coopMakeRate`, `coopBreakRate`
   (Eq. (33)), constant total rate `τ_g⁻¹`, nonnegativity, monotonicity,
   and stationary link probability `(s_i + s_j) / 2`.

## Main declarations

- `Papers.arxiv_2601_07619.voterTransitionMatrix`,
  `Papers.arxiv_2601_07619.voterTransitionMatrix_mem_rowStochastic`,
  `Papers.arxiv_2601_07619.voterTransitionMatrix_mulVec_const`,
  `Papers.arxiv_2601_07619.voterCompleteJumpRate`,
  `Papers.arxiv_2601_07619.voterCompleteJumpRate_eq_sum_up`,
  `Papers.arxiv_2601_07619.voterCompleteJumpRate_eq_sum_down`
- `Papers.arxiv_2601_07619.majorityUpdate`, `Papers.arxiv_2601_07619.maxInPathLen`,
  `Papers.arxiv_2601_07619.longestPathLen`,
  `Papers.arxiv_2601_07619.majorityUpdate_iterate_eq_maxInPathLen`,
  `Papers.arxiv_2601_07619.majorityUpdate_iterate_eq_of_isAcyclic`,
  `Papers.arxiv_2601_07619.reflTransGen_condensation_mk_iff`,
  `Papers.arxiv_2601_07619.majorityUpdate_condensation_iterate_eq`
- `Papers.arxiv_2601_07619.influenceMaxDrift`,
  `Papers.arxiv_2601_07619.influenceMaxDrift_eq_zero_iff_laplacian_eq`,
  `Papers.arxiv_2601_07619.influenceMaxMatrix_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2601_07619.influenceMaxMatrix_isUnit`,
  `Papers.arxiv_2601_07619.influenceMaxSteadyState_mem_Icc`,
  `Papers.arxiv_2601_07619.influenceMaxUtility`,
  `Papers.arxiv_2601_07619.one_sub_influenceMaxUtility`,
  `Papers.arxiv_2601_07619.influenceMaxUtility_concaveOn`,
  `Papers.arxiv_2601_07619.influenceMaxUtility_directed_twoByTwo_witness`,
  `Papers.arxiv_2601_07619.inLaplacianUtility_not_concave_directed`,
  `Papers.arxiv_2601_07619.influenceMaxUtility_not_concave_of_neg_w1`,
  `Papers.arxiv_2601_07619.not_isUnit_outLaplacian_add_zero`
- `Papers.arxiv_2601_07619.IsStructureDrivenDominatingSet`,
  `Papers.arxiv_2601_07619.IsStructureDrivenDominatingSet.isDominatingSet`,
  `Papers.arxiv_2601_07619.pathGraph3_mds_not_sdmds`,
  `Papers.arxiv_2601_07619.cycleGraph3_sdmds_singleton`
- `Papers.arxiv_2601_07619.stubbornAgentDrift`,
  `Papers.arxiv_2601_07619.sum_stubbornAgentDrift_eq_zero`,
  `Papers.arxiv_2601_07619.stubbornAgentCost`,
  `Papers.arxiv_2601_07619.stubbornAgentCost_nonneg`,
  `Papers.arxiv_2601_07619.zero_le_stubbornAgentDrift_of_eq_zero`
- `Papers.arxiv_2601_07619.coopMakeRate`, `Papers.arxiv_2601_07619.coopBreakRate`,
  `Papers.arxiv_2601_07619.coopMakeRate_add_coopBreakRate`,
  `Papers.arxiv_2601_07619.coopStationaryLinkProb_iff`

## Source correspondence

`Manuscript.tex` (Sections 3.1–3.3, lines 432–602).

## Formalization Notes

In `Manuscript.tex` lines 490 and 522–529 (Eq. (30)), the
passive controller weights `w₁` are written `w_{1i} ∈ ℝ^+` without specifying `∀ i, 0 < w₁ i` or
nonnegativity of `W` and `w₀`. Without `0 < w₁ i`, `W.outLaplacian` is singular at `w₀ = 0`
(`not_isUnit_outLaplacian_add_zero`), and negative `w₁` breaks concavity
(`influenceMaxUtility_not_concave_of_neg_w1`). Using the in-degree Laplacian
`diagonal W.inWeight - W` instead of `W.outLaplacian` also breaks concavity on directed graphs
(`inLaplacianUtility_not_concave_directed`). Under `W.outLaplacian` (`d_i = ∑_j w_{ij}`),
`W.IsNonnegWeightMatrix`, and `∀ i, 0 < w₁ i`, concavity holds for all directed nonnegative `W`
(`influenceMaxUtility_concaveOn`).
-/

public section

namespace Papers.arxiv_2601_07619

open scoped Matrix

/-! ### 1. Voter Model (Section 3.1) -/

section VoterModel

variable {V : Type*} [Fintype V]

/-- Discrete-time voter-model transition matrix `p_{ij} = w_{ij} / ∑_k w_{ik}`. -/
noncomputable def voterTransitionMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ W i j / W.outWeight i

lemma voterTransitionMatrix_def (W : Matrix V V ℝ) :
    voterTransitionMatrix W = Matrix.of fun i j ↦ W i j / W.outWeight i := by rfl

@[simp, grind =]
theorem voterTransitionMatrix_apply (W : Matrix V V ℝ) (i j : V) :
    voterTransitionMatrix W i j = W i j / ∑ k, W i k := by
  rw [voterTransitionMatrix_def, Matrix.of_apply, Matrix.outWeight_def]

/-- Every entry of `voterTransitionMatrix W` is nonnegative when `W` is nonnegative. -/
theorem voterTransitionMatrix_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (i j : V) :
    0 ≤ voterTransitionMatrix W i j :=
  div_nonneg (hW.apply_nonneg i j) (Matrix.outWeight_nonneg hW.apply_nonneg i)

/-- Every row of `voterTransitionMatrix W` sums to `1` when total outgoing weight is positive. -/
theorem sum_voterTransitionMatrix_eq_one {W : Matrix V V ℝ} (hpos : ∀ i, 0 < ∑ k, W i k)
    (i : V) : ∑ j, voterTransitionMatrix W i j = 1 := by
  simp only [voterTransitionMatrix_apply, ← Finset.sum_div]; exact div_self (hpos i).ne'

/-- When `W` is nonnegative and every row has positive total weight, `voterTransitionMatrix W` is
row-stochastic. -/
theorem voterTransitionMatrix_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : ∀ i, 0 < ∑ k, W i k) :
    voterTransitionMatrix W ∈ Matrix.rowStochastic ℝ V :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨voterTransitionMatrix_nonneg hW, sum_voterTransitionMatrix_eq_one hpos⟩

/-- Every consensus vector `fun _ ↦ c` is a fixed point of `voterTransitionMatrix W`. -/
theorem voterTransitionMatrix_mulVec_const {W : Matrix V V ℝ} (hpos : ∀ i, 0 < ∑ k, W i k)
    (c : ℝ) : voterTransitionMatrix W *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i; rw [Matrix.mulVec, dotProduct]
  simp_rw [← Finset.sum_mul, sum_voterTransitionMatrix_eq_one hpos i, one_mul]

/-- On a complete network with unit weights, every transition probability is `N⁻¹`. -/
theorem voterTransitionMatrix_complete {N : ℕ} (i j : Fin N) :
    voterTransitionMatrix (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) i j = (N : ℝ)⁻¹ := by
  simp [voterTransitionMatrix_apply, Finset.sum_const, one_div]

/-- Aggregate jump rate `r(n, n ± 1) = (N - n) n` in the complete-graph voter model. -/
def voterCompleteJumpRate (N : ℕ) (n : ℝ) : ℝ := ((N : ℝ) - n) * n

lemma voterCompleteJumpRate_def (N : ℕ) (n : ℝ) :
    voterCompleteJumpRate N n = ((N : ℝ) - n) * n := by rfl

/-- Upward jump rate identity `∑_{i, j} ((N - n)/N)(n/N) = (N - n)n` for `0 < N`. -/
theorem voterCompleteJumpRate_eq_sum_up {N : ℕ} (hN : 0 < N) (n : ℝ) :
    ∑ _i : Fin N, ∑ _j : Fin N, (((N : ℝ) - n) / (N : ℝ)) * (n / (N : ℝ)) =
      voterCompleteJumpRate N n := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, voterCompleteJumpRate_def]
  field_simp [hne]

/-- Downward jump rate identity `∑_{i, j} (n/N)((N - n)/N) = (N - n)n` for `0 < N`. -/
theorem voterCompleteJumpRate_eq_sum_down {N : ℕ} (hN : 0 < N) (n : ℝ) :
    ∑ _i : Fin N, ∑ _j : Fin N, (n / (N : ℝ)) * (((N : ℝ) - n) / (N : ℝ)) =
      voterCompleteJumpRate N n := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, voterCompleteJumpRate_def]
  field_simp [hne]

@[simp] theorem voterCompleteJumpRate_zero (N : ℕ) : voterCompleteJumpRate N 0 = 0 := by
  simp [voterCompleteJumpRate_def]

@[simp] theorem voterCompleteJumpRate_self (N : ℕ) : voterCompleteJumpRate N N = 0 := by
  simp [voterCompleteJumpRate_def]

theorem voterCompleteJumpRate_nonneg {N : ℕ} {n : ℝ} (hn0 : 0 ≤ n) (hnN : n ≤ N) :
    0 ≤ voterCompleteJumpRate N n := mul_nonneg (sub_nonneg.mpr hnN) hn0

/-- The complete-graph jump rate vanishes precisely at consensus `n = 0` and `n = N`. -/
theorem voterCompleteJumpRate_eq_zero_iff (N : ℕ) (n : ℝ) :
    voterCompleteJumpRate N n = 0 ↔ n = 0 ∨ n = N := by
  simp only [voterCompleteJumpRate_def, mul_eq_zero, sub_eq_zero, eq_comm (a := (N : ℝ)), or_comm]

end VoterModel

/-! ### 2. Synchronous Majority Dynamics and DAG Convergence (Section 3.1) -/

section MajorityDynamics

open Finset

/-- Synchronous majority update `\ell^+(i)` on a finite digraph `G`: node `i` flips to `!(ℓ i)`
iff strictly more incoming influencers `j` (`G.Adj j i`) disagree with `ℓ i` than agree. -/
def majorityUpdate {V : Type*} (G : Digraph V) [Fintype V] [DecidableRel G.Adj]
    (ℓ : V → Bool) (i : V) : Bool :=
  if #{j : V | G.Adj j i ∧ ℓ j = ℓ i} < #{j : V | G.Adj j i ∧ ℓ j ≠ ℓ i}
  then !(ℓ i) else ℓ i

lemma majorityUpdate_def {V : Type*} (G : Digraph V) [Fintype V] [DecidableRel G.Adj]
    (ℓ : V → Bool) (i : V) :
    majorityUpdate G ℓ i =
      if #{j : V | G.Adj j i ∧ ℓ j = ℓ i} < #{j : V | G.Adj j i ∧ ℓ j ≠ ℓ i}
      then !(ℓ i) else ℓ i := by rfl

/-- Any source vertex has no incoming influencers and thus preserves its opinion. -/
theorem majorityUpdate_of_isSource {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {ℓ : V → Bool} {i : V} (hi : G.IsSource i) : majorityUpdate G ℓ i = ℓ i := by
  have h0 : #{j : V | G.Adj j i ∧ ℓ j ≠ ℓ i} = 0 := Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ (G.isSource_iff.mp hi j) h.1)
  rw [majorityUpdate_def, h0]; simp

private lemma wellFounded_adj_of_isAcyclic {V : Type*} [Finite V] {G : Digraph V}
    (hacyc : G.IsAcyclic) : WellFounded G.Adj :=
  Subrelation.wf (fun h ↦ Relation.TransGen.single h)
    (@Finite.wellFounded_of_trans_of_irrefl V _ (Relation.TransGen G.Adj)
      ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩ ⟨hacyc.isStrictOrder_transGen.irrefl⟩)

/-- Length of the longest directed path ending at `v` in a finite acyclic digraph `G`. -/
noncomputable def maxInPathLen {V : Type*} [Fintype V] (G : Digraph V)
    (hacyc : G.IsAcyclic) (v : V) : ℕ :=
  @WellFounded.fix V (fun _ ↦ ℕ) G.Adj
    (Subrelation.wf (fun h ↦ Relation.TransGen.single h)
      (@Finite.wellFounded_of_trans_of_irrefl V _ (Relation.TransGen G.Adj)
        ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩ ⟨hacyc.isStrictOrder_transGen.irrefl⟩))
    (fun x rec ↦ by
      classical exact Finset.univ.sup fun j ↦ if h : G.Adj j x then rec j h + 1 else 0) v

private lemma maxInPathLen_eq_sup {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (v : V) :
    maxInPathLen G hacyc v =
      Finset.univ.sup fun j ↦ if G.Adj j v then maxInPathLen G hacyc j + 1 else 0 := by
  rw [maxInPathLen, WellFounded.fix_eq]; classical
  refine Finset.sup_congr rfl fun j _ ↦ ?_; split_ifs <;> rfl

/-- Every incoming arc `G.Adj j v` strictly increases `maxInPathLen`. -/
theorem maxInPathLen_add_one_le_of_adj {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : G.IsAcyclic) {j v : V} (hjv : G.Adj j v) :
    maxInPathLen G hacyc j + 1 ≤ maxInPathLen G hacyc v := by
  classical
  conv_rhs => rw [maxInPathLen_eq_sup]
  have hle := Finset.le_sup
    (f := fun k ↦ if G.Adj k v then maxInPathLen G hacyc k + 1 else 0) (Finset.mem_univ j)
  simpa [hjv] using hle

/-- `maxInPathLen G hacyc v = 0` iff `v` is a source of `G`. -/
theorem maxInPathLen_eq_zero_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : G.IsAcyclic) (v : V) : maxInPathLen G hacyc v = 0 ↔ G.IsSource v := by
  classical
  rw [maxInPathLen_eq_sup, G.isSource_iff]
  refine ⟨fun h j hjv ↦ ?_,
    fun h ↦ Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ by simp [h j])⟩
  have hle := Finset.le_sup
    (f := fun k ↦ if G.Adj k v then maxInPathLen G hacyc k + 1 else 0) (Finset.mem_univ j)
  simp [hjv, h] at hle

/-- Every directed walk ending at `v` in a finite acyclic digraph has length at most
`maxInPathLen G hacyc v`. -/
theorem arrowWalk_length_le_maxInPathLen {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : G.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk G.AdjHom u v) :
    p.length ≤ maxInPathLen G hacyc v := by
  induction p with
  | nil => exact Nat.zero_le _
  | @cons w z q e ih =>
    exact (Nat.succ_le_succ ih).trans (maxInPathLen_add_one_le_of_adj hacyc e.down)

/-- There exists a directed walk ending at `v` realizing `maxInPathLen G hacyc v`. -/
theorem exists_arrowWalk_length_eq_maxInPathLen {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : G.IsAcyclic) (v : V) :
    ∃ (u : V) (p : TauCeti.ArrowWalk G.AdjHom u v), p.length = maxInPathLen G hacyc v := by
  classical
  induction v using (wellFounded_adj_of_isAcyclic hacyc).induction with
  | h v ih =>
    by_cases hsrc : G.IsSource v
    · exact ⟨v, .nil v, by rw [(maxInPathLen_eq_zero_iff hacyc v).mpr hsrc]; rfl⟩
    · have hne : (Finset.univ.filter fun j ↦ G.Adj j v).Nonempty := by
        rw [G.isSource_iff] at hsrc; push Not at hsrc
        obtain ⟨j, hj⟩ := hsrc; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup
        (Finset.univ.filter fun j ↦ G.Adj j v) hne (fun k ↦ maxInPathLen G hacyc k + 1)
      have hjv : G.Adj j v := (Finset.mem_filter.mp hj).2
      obtain ⟨u, q, hq⟩ := ih j hjv; refine ⟨u, q.cons ⟨hjv⟩, ?_⟩
      change q.length + 1 = maxInPathLen G hacyc v
      rw [hq]; conv_rhs => rw [maxInPathLen_eq_sup (G := G) hacyc v]
      apply le_antisymm
      · simpa [hjv] using Finset.le_sup
          (f := fun k ↦ if G.Adj k v then maxInPathLen G hacyc k + 1 else 0) (Finset.mem_univ j)
      · refine Finset.sup_le fun k _ ↦ ?_
        by_cases hk : G.Adj k v
        · simp only [hk, ↓reduceIte]; rw [← hjmax]
          exact Finset.le_sup (f := fun r ↦ maxInPathLen G hacyc r + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
        · simp [hk]

/-- Length of the longest directed path in a finite acyclic digraph `G`. -/
noncomputable def longestPathLen {V : Type*} [Fintype V] (G : Digraph V)
    (hacyc : G.IsAcyclic) : ℕ := Finset.univ.sup (maxInPathLen G hacyc)

lemma longestPathLen_def {V : Type*} [Fintype V] (G : Digraph V) (hacyc : G.IsAcyclic) :
    longestPathLen G hacyc = Finset.univ.sup (maxInPathLen G hacyc) := by rfl

theorem maxInPathLen_le_longestPathLen {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : G.IsAcyclic) (v : V) : maxInPathLen G hacyc v ≤ longestPathLen G hacyc :=
  Finset.le_sup (Finset.mem_univ v)

theorem arrowWalk_length_le_longestPathLen {V : Type*} [Fintype V] {G : Digraph V}
    (hacyc : G.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk G.AdjHom u v) :
    p.length ≤ longestPathLen G hacyc :=
  (arrowWalk_length_le_maxInPathLen hacyc p).trans (maxInPathLen_le_longestPathLen hacyc v)

private lemma majorityUpdate_step_stable {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {ℓ : V → Bool} {v : V} {m : ℕ}
    (hm : ∀ j, G.Adj j v → ∀ k ≥ m, (majorityUpdate G)^[k] ℓ j = (majorityUpdate G)^[m] ℓ j) :
    ∀ t ≥ m + 1, (majorityUpdate G)^[t] ℓ v = (majorityUpdate G)^[m + 1] ℓ v := by
  let ℓm := (majorityUpdate G)^[m] ℓ
  let cT := #{j : V | G.Adj j v ∧ ℓm j = true}; let cF := #{j : V | G.Adj j v ∧ ℓm j = false}
  have hstep : ∀ k ≥ m, (majorityUpdate G)^[k + 1] ℓ v =
      if cT < cF then false else if cF < cT then true else (majorityUpdate G)^[k] ℓ v := by
    intro k hk; rw [Function.iterate_succ_apply', majorityUpdate_def]
    have hT : #{j : V | G.Adj j v ∧ (majorityUpdate G)^[k] ℓ j = true} = cT :=
      congrArg Finset.card (Finset.filter_congr fun j _ ↦
        and_congr_right fun hj ↦ by rw [hm j hj k hk])
    have hF : #{j : V | G.Adj j v ∧ (majorityUpdate G)^[k] ℓ j = false} = cF :=
      congrArg Finset.card (Finset.filter_congr fun j _ ↦
        and_congr_right fun hj ↦ by rw [hm j hj k hk])
    have hEq : ∀ b : Bool,
        #{j : V | G.Adj j v ∧ (majorityUpdate G)^[k] ℓ j = b} = if b then cT else cF := fun b ↦
      by cases b <;> simp [hT, hF]
    have hNe : ∀ b : Bool,
        #{j : V | G.Adj j v ∧ (majorityUpdate G)^[k] ℓ j ≠ b} = if b then cF else cT := fun b ↦
      by cases b; · simpa [ne_eq, Bool.not_eq_false] using hT
         · simpa [ne_eq, Bool.not_eq_true] using hF
    cases (majorityUpdate G)^[k] ℓ v
    · simp only [hEq false, hNe false, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      by_cases h1 : cF < cT
      · simp [h1, Nat.not_lt_of_ge h1.le]
      · by_cases h2 : cT < cF <;> simp [h1, h2]
    · simp only [hEq true, hNe true, ↓reduceIte, Bool.not_true]
      by_cases h1 : cT < cF
      · simp [h1]
      · by_cases h2 : cF < cT <;> simp [h1, h2]
  intro t ht; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := hstep (m + (r + 1)) (by omega); have h0 := hstep m le_rfl
    rw [show r + 1 + (m + 1) = m + (r + 1) + 1 by omega, h1]
    by_cases hTF : cT < cF
    · simp only [hTF, ↓reduceIte] at h0 ⊢; exact h0.symm
    · by_cases hFT : cF < cT
      · simp only [hTF, hFT, ↓reduceIte] at h0 ⊢; exact h0.symm
      · simp only [hTF, hFT, ↓reduceIte]; rw [show m + (r + 1) = r + (m + 1) by omega]
        exact ih (by omega)

/-- **Per-vertex DAG convergence**: on a finite acyclic digraph `G`, node `v` stabilizes by
step `maxInPathLen G hacyc v`. -/
theorem majorityUpdate_iterate_eq_maxInPathLen {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (ℓ : V → Bool) (v : V)
    {t : ℕ} (ht : maxInPathLen G hacyc v ≤ t) :
    (majorityUpdate G)^[t] ℓ v = (majorityUpdate G)^[maxInPathLen G hacyc v] ℓ v := by
  have hind : ∀ d : ℕ, ∀ w : V, maxInPathLen G hacyc w = d →
      ∀ s ≥ d, (majorityUpdate G)^[s] ℓ w = (majorityUpdate G)^[d] ℓ w := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hwd s hs; cases d with
      | zero =>
        have hsrc : G.IsSource w := (maxInPathLen_eq_zero_iff hacyc w).mp hwd
        clear hs hwd ih; induction s with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', majorityUpdate_of_isSource hsrc, ihk]
      | succ m =>
        refine majorityUpdate_step_stable (m := m) (fun j hj k hk ↦ ?_) s hs
        have hjm : maxInPathLen G hacyc j ≤ m :=
          Nat.lt_succ_iff.mp ((maxInPathLen_add_one_le_of_adj hacyc hj).trans_eq hwd)
        exact (ih (maxInPathLen G hacyc j) (by omega) j rfl k (hjm.trans hk)).trans
          (ih (maxInPathLen G hacyc j) (by omega) j rfl m hjm).symm
  exact hind (maxInPathLen G hacyc v) v rfl t ht

/-- **DAG Convergence Theorem**: on any finite acyclic digraph `G`, synchronous majority dynamics
stabilizes in at most `longestPathLen G hacyc` steps. -/
theorem majorityUpdate_iterate_eq_of_isAcyclic {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (ℓ : V → Bool)
    {t : ℕ} (ht : longestPathLen G hacyc ≤ t) :
    (majorityUpdate G)^[t] ℓ = (majorityUpdate G)^[longestPathLen G hacyc] ℓ := by
  ext v; have hle := maxInPathLen_le_longestPathLen hacyc v
  exact (majorityUpdate_iterate_eq_maxInPathLen G hacyc ℓ v (hle.trans ht)).trans
    (majorityUpdate_iterate_eq_maxInPathLen G hacyc ℓ v hle).symm

/-- Condensation preserves vertex-to-vertex reachability (`ReflTransGen`). -/
theorem reflTransGen_condensation_mk_iff {V : Type*} (G : Digraph V) (u v : V) :
    Relation.ReflTransGen G.condensation.Adj
        (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ u)
        (@Quiver.StronglyConnectedComponent.mk V ⟨G.AdjHom⟩ v) ↔
      Relation.ReflTransGen G.Adj u v :=
  (Digraph.reflTransGen_condensation_iff_le).trans Digraph.stronglyConnectedComponent_mk_le_mk_iff

/-- **Condensation stabilization bridge**: synchronous majority dynamics on `G.condensation`
stabilizes in at most `longestPathLen G.condensation _` steps. -/
theorem majorityUpdate_condensation_iterate_eq {V : Type*} (G : Digraph V)
    [Fintype (@Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩)]
    [DecidableRel G.condensation.Adj]
    (ℓ : @Quiver.StronglyConnectedComponent V ⟨G.AdjHom⟩ → Bool) {t : ℕ}
    (ht : longestPathLen G.condensation (Digraph.isAcyclic_condensation G) ≤ t) :
    (majorityUpdate G.condensation)^[t] ℓ =
      (majorityUpdate G.condensation)^[longestPathLen G.condensation
        (Digraph.isAcyclic_condensation G)] ℓ :=
  majorityUpdate_iterate_eq_of_isAcyclic G.condensation (Digraph.isAcyclic_condensation G) ℓ ht

end MajorityDynamics

/-! ### 3. Influence Maximization, SD-MDS, and Stubborn-Agent ODE (Section 3.2) -/

section InfluenceMaximization

variable {V : Type*} [Fintype V]

/-- Rate-ODE drift `\dot{p}_i` for continuous-time influence maximization with stubborn controllers
`w₀` (opinion `0`) and `w₁` (opinion `1`) and network weight matrix `W`. -/
noncomputable def influenceMaxDrift (W : Matrix V V ℝ) (w₀ w₁ p : V → ℝ) (i : V) : ℝ :=
  (1 - p i) * ((∑ j, W i j * p j + w₀ i) / (W.outWeight i + w₀ i + w₁ i)) -
    p i * ((∑ j, W i j * (1 - p j) + w₁ i) / (W.outWeight i + w₀ i + w₁ i))

lemma influenceMaxDrift_def (W : Matrix V V ℝ) (w₀ w₁ p : V → ℝ) (i : V) :
    influenceMaxDrift W w₀ w₁ p i =
      (1 - p i) * ((∑ j, W i j * p j + w₀ i) / (W.outWeight i + w₀ i + w₁ i)) -
        p i * ((∑ j, W i j * (1 - p j) + w₁ i) / (W.outWeight i + w₀ i + w₁ i)) := by rfl

/-- Clearing the denominator turns `influenceMaxDrift` into the shifted out-Laplacian residual
`w₀ i - ((W.outLaplacian + diagonal w₀ + diagonal w₁) *ᵥ p) i`. -/
theorem mul_influenceMaxDrift [DecidableEq V] (W : Matrix V V ℝ) (w₀ w₁ p : V → ℝ) {i : V}
    (hne : W.outWeight i + w₀ i + w₁ i ≠ 0) :
    (W.outWeight i + w₀ i + w₁ i) * influenceMaxDrift W w₀ w₁ p i =
      w₀ i - ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) *ᵥ p) i := by
  have hsum : ∑ j, W i j * (1 - p j) = W.outWeight i - ∑ j, W i j * p j := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, W.outWeight_def]
  have hmulVec : ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) *ᵥ p) i =
      W.outWeight i * p i - ∑ j, W i j * p j + w₀ i * p i + w₁ i * p i := by
    simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.outLaplacian_mulVec_apply,
      Matrix.mulVec_diagonal, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← W.outWeight_def]
  rw [influenceMaxDrift_def, hsum, hmulVec]; field_simp [hne]; ring

/-- **Steady-state equivalence**: when `W ≥ 0`, `0 ≤ w₀`, and `0 < w₁`, `p` is a steady state of
`influenceMaxDrift` iff `(W.outLaplacian + diagonal w₀ + diagonal w₁) *ᵥ p = w₀`. -/
theorem influenceMaxDrift_eq_zero_iff_laplacian_eq [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ p : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) :
    influenceMaxDrift W w₀ w₁ p = 0 ↔
      (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) *ᵥ p = w₀ := by
  have hpos : ∀ i, 0 < W.outWeight i + w₀ i + w₁ i := fun i ↦
    add_pos_of_nonneg_of_pos (add_nonneg (Matrix.outWeight_nonneg hW.apply_nonneg i) (hw₀ i))
      (hw₁ i)
  simp only [funext_iff, Pi.zero_apply]; refine forall_congr' fun i ↦ ?_
  have hmul := mul_influenceMaxDrift W w₀ w₁ p (hpos i).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mul_zero, eq_comm, sub_eq_zero] at hmul; exact hmul.symm
  · rw [h, sub_self, mul_eq_zero] at hmul; exact hmul.resolve_left (hpos i).ne'

private lemma influenceMaxMatrix_diag_pos [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) (i : V) :
    0 < (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) i i := by
  simp only [Matrix.add_apply, Matrix.outLaplacian_diag, Matrix.diagonal_apply_eq]
  have hle : W i i ≤ W.outWeight i := by
    rw [Matrix.outWeight_def]
    exact Finset.single_le_sum (fun j _ ↦ hW.apply_nonneg i j) (Finset.mem_univ i)
  linarith [hw₀ i, hw₁ i]

/-- Strict row diagonal dominance of `W.outLaplacian + diagonal w₀ + diagonal w₁`. -/
theorem influenceMaxMatrix_isStrictlyRowDiagDominant [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) :
    (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁).IsStrictlyRowDiagDominant := by
  set M := W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁
  rw [Matrix.isStrictlyRowDiagDominant_iff]; intro i
  have herase : ∑ j ∈ Finset.univ.erase i, W i j = W.outWeight i - W i i :=
    eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i))
  have hoff : M.offDiagRowSum i = W.outWeight i - W i i := by
    rw [Matrix.offDiagRowSum_def, ← herase]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [M, Matrix.add_apply, Matrix.outLaplacian_apply_of_ne W hij,
      Matrix.diagonal_apply_ne _ hij, add_zero, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (hW.apply_nonneg i j)]
  rw [Real.norm_of_nonneg (influenceMaxMatrix_diag_pos hW hw₀ hw₁ i).le, hoff]
  simp only [Matrix.add_apply, Matrix.outLaplacian_diag, Matrix.diagonal_apply_eq]
  linarith [hw₀ i, hw₁ i]

/-- Invertibility (`IsUnit`) of `W.outLaplacian + diagonal w₀ + diagonal w₁`. -/
theorem influenceMaxMatrix_isUnit [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) :
    IsUnit (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) :=
  (influenceMaxMatrix_isStrictlyRowDiagDominant hW hw₀ hw₁).isUnit

private lemma exists_min_le_mulVec_influenceMax [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (w₀ w₁ u : V → ℝ) (i : V) :
    ∃ i₀ : V, u i₀ ≤ u i ∧
      ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) *ᵥ u) i₀ ≤
        (w₀ i₀ + w₁ i₀) * u i₀ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ u ⟨i, Finset.mem_univ i⟩
  refine ⟨i₀, hi₀ i (Finset.mem_univ i), ?_⟩
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.outLaplacian_mulVec_apply,
    Matrix.mulVec_diagonal]
  have hsum_le : ∑ j, W i₀ j * (u i₀ - u j) ≤ 0 := Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hW.apply_nonneg i₀ j)
      (sub_nonpos.mpr (hi₀ j (Finset.mem_univ j)))
  linarith

private lemma mulVec_nonneg_of_influenceMax [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ u b : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) (hb : ∀ i, 0 ≤ b i)
    (hMu : (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) *ᵥ u = b) :
    ∀ i, 0 ≤ u i := fun i ↦ by
  obtain ⟨i₀, hle, hrow⟩ := exists_min_le_mulVec_influenceMax hW w₀ w₁ u i; rw [hMu] at hrow
  exact ((mul_nonneg_iff_of_pos_left (add_pos_of_nonneg_of_pos (hw₀ i₀) (hw₁ i₀))).mp
    ((hb i₀).trans hrow)).trans hle

private lemma mulVec_pos_of_influenceMax [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ u b : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) (hb : ∀ i, 0 < b i)
    (hMu : (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁) *ᵥ u = b) :
    ∀ i, 0 < u i := fun i ↦ by
  obtain ⟨i₀, hle, hrow⟩ := exists_min_le_mulVec_influenceMax hW w₀ w₁ u i; rw [hMu] at hrow
  exact ((mul_pos_iff_of_pos_left (add_pos_of_nonneg_of_pos (hw₀ i₀) (hw₁ i₀))).mp
    ((hb i₀).trans_le hrow)).trans_le hle

/-- Every entry of the steady-state opinion vector `p_* = (L + W₀ + W₁)⁻¹ w₀` lies in `[0, 1]`. -/
theorem influenceMaxSteadyState_mem_Icc [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ : V → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) (i : V) :
    ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)⁻¹ *ᵥ w₀) i ∈ Set.Icc (0 : ℝ) 1 := by
  set M := W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁; set p := M⁻¹ *ᵥ w₀
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (influenceMaxMatrix_isUnit hW hw₀ hw₁)
  have hMp : M *ᵥ p = w₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  refine ⟨mulVec_nonneg_of_influenceMax hW hw₀ hw₁ hw₀ hMp i, ?_⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_max_image Finset.univ p ⟨i, Finset.mem_univ i⟩
  have hrow := congrFun hMp i₁
  simp only [M, Matrix.add_mulVec, Pi.add_apply, Matrix.outLaplacian_mulVec_apply,
    Matrix.mulVec_diagonal] at hrow
  have hsum_nn : 0 ≤ ∑ j, W i₁ j * (p i₁ - p j) := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hW.apply_nonneg i₁ j) (sub_nonneg.mpr (hi₁ j (Finset.mem_univ j)))
  have hpos : 0 < w₀ i₁ + w₁ i₁ := add_pos_of_nonneg_of_pos (hw₀ i₁) (hw₁ i₁)
  exact (hi₁ i (Finset.mem_univ i)).trans ((mul_le_mul_iff_right₀ hpos).mp (by linarith [hw₁ i₁]))

/-- Influence-maximization utility
`\frac{1}{N} \mathbf{1}^T (\mathcal{L} + W_0 + W_1)^{-1} \mathbf{w}_0`. -/
noncomputable def influenceMaxUtility (N : ℕ) (W : Matrix (Fin N) (Fin N) ℝ)
    (w₁ w₀ : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * dotProduct (fun _ ↦ 1)
    ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)⁻¹ *ᵥ w₀)

lemma influenceMaxUtility_def (N : ℕ) (W : Matrix (Fin N) (Fin N) ℝ) (w₁ w₀ : Fin N → ℝ) :
    influenceMaxUtility N W w₁ w₀ =
      (N : ℝ)⁻¹ * dotProduct (fun _ ↦ 1)
        ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)⁻¹ *ᵥ w₀) := by rfl

/-- Complement identity `1 - influenceMaxUtility N W w₁ w₀ = N⁻¹ * 1 ⬝ᵥ M⁻¹ *ᵥ w₁`. -/
theorem one_sub_influenceMaxUtility {N : ℕ} [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₁ w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) :
    1 - influenceMaxUtility N W w₁ w₀ =
      (N : ℝ)⁻¹ * dotProduct (fun _ ↦ 1)
        ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)⁻¹ *ᵥ w₁) := by
  set M := W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (influenceMaxMatrix_isUnit hW hw₀ hw₁)
  have hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = w₀ + w₁ := by
    ext i; simp [M, Matrix.add_mulVec, Matrix.outLaplacian_mulVec_const, Matrix.mulVec_diagonal]
  have h1 : (fun _ : Fin N ↦ (1 : ℝ)) = M⁻¹ *ᵥ w₀ + M⁻¹ *ᵥ w₁ := by
    calc (fun _ : Fin N ↦ (1 : ℝ)) = (M⁻¹ * M) *ᵥ (fun _ ↦ 1) := by
          rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (w₀ + w₁) := by rw [← Matrix.mulVec_mulVec, hM1]
      _ = M⁻¹ *ᵥ w₀ + M⁻¹ *ᵥ w₁ := Matrix.mulVec_add _ _ _
  have hdot : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = (N : ℝ) := by
    simp [dotProduct, Finset.sum_const]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsplit : dotProduct (fun _ : Fin N ↦ (1 : ℝ)) (M⁻¹ *ᵥ w₀) +
      dotProduct (fun _ : Fin N ↦ 1) (M⁻¹ *ᵥ w₁) = N := by rw [← dotProduct_add, ← h1, hdot]
  rw [influenceMaxUtility_def]
  calc 1 - (N : ℝ)⁻¹ * dotProduct (fun _ ↦ 1) (M⁻¹ *ᵥ w₀)
      = (N : ℝ)⁻¹ * (N - dotProduct (fun _ ↦ 1) (M⁻¹ *ᵥ w₀)) := by
        rw [mul_sub, inv_mul_cancel₀ hN]
    _ = (N : ℝ)⁻¹ * dotProduct (fun _ ↦ 1) (M⁻¹ *ᵥ w₁) := by rw [← hsplit, add_sub_cancel_left]

private lemma continuousAt_matrix_inv_affine {N : ℕ} (M₀ D : Matrix (Fin N) (Fin N) ℝ)
    {t : ℝ} (ht : IsUnit (M₀ + t • D)) : ContinuousAt (fun s : ℝ ↦ (M₀ + s • D)⁻¹) t := by
  let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ M₀ + s • D
  have hM_cont : Continuous M := continuous_const.add (continuous_id.smul continuous_const)
  have hdet_t : (M t).det ≠ 0 := isUnit_iff_ne_zero.mp ((M t).isUnit_iff_isUnit_det.mp ht)
  refine ContinuousAt.comp (continuousAt_matrix_inv (M t) ?_) hM_cont.continuousAt
  have hinv_eq : Ring.inverse = (Inv.inv : ℝ → ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  rw [hinv_eq]; exact continuousAt_inv₀ hdet_t

private lemma hasDerivAt_matrix_inv_apply {N : ℕ} (M₀ D : Matrix (Fin N) (Fin N) ℝ)
    {t : ℝ} (ht : IsUnit (M₀ + t • D)) (i j : Fin N) :
    HasDerivAt (fun s : ℝ ↦ (M₀ + s • D)⁻¹ i j)
      (-(((M₀ + t • D)⁻¹ * D * (M₀ + t • D)⁻¹) i j)) t := by
  let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ M₀ + s • D
  have hM_cont : Continuous M := continuous_const.add (continuous_id.smul continuous_const)
  have hdet_t : (M t).det ≠ 0 := isUnit_iff_ne_zero.mp ((M t).isUnit_iff_isUnit_det.mp ht)
  have hdet_near : ∀ᶠ s in nhdsWithin t {t}ᶜ, (M s).det ≠ 0 :=
    (nhdsWithin_le_nhds : nhdsWithin t {t}ᶜ ≤ nhds t)
      (hM_cont.matrix_det.continuousAt.eventually_ne hdet_t)
  have hslope_eq : slope (fun s ↦ (M s)⁻¹ i j) t =ᶠ[nhdsWithin t {t}ᶜ]
      fun s ↦ -(((M s)⁻¹ * D * (M t)⁻¹) i j) := by
    filter_upwards [hdet_near, eventually_mem_nhdsWithin] with s hs_det hs_ne
    have hsub : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
    have hid : (M s)⁻¹ - (M t)⁻¹ = -(s - t) • ((M s)⁻¹ * D * (M t)⁻¹) := by
      have hMsub : M t - M s = -(s - t) • D := by ext a b; simp [M]; ring
      calc (M s)⁻¹ - (M t)⁻¹
          = (M s)⁻¹ * (M t * (M t)⁻¹) - ((M s)⁻¹ * M s) * (M t)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (M t) hdet_t.isUnit, Matrix.mul_one,
              Matrix.nonsing_inv_mul (M s) hs_det.isUnit, Matrix.one_mul]
        _ = (M s)⁻¹ * (M t - M s) * (M t)⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
        _ = -(s - t) • ((M s)⁻¹ * D * (M t)⁻¹) := by rw [hMsub, Matrix.mul_smul, Matrix.smul_mul]
    rw [slope_def_module, smul_eq_mul, ← Matrix.sub_apply, hid, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsub]
  have hct : ContinuousAt (fun A : Matrix (Fin N) (Fin N) ℝ ↦ -((A * D * (M t)⁻¹) i j))
      (M t)⁻¹ := by fun_prop
  exact hasDerivAt_iff_tendsto_slope.mpr
    (((hct.comp_of_eq (continuousAt_matrix_inv_affine M₀ D ht) rfl).tendsto.mono_left
      nhdsWithin_le_nhds).congr' hslope_eq.symm)

private lemma mul_diagonal_mul_apply {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (h : Fin N → ℝ) (i j : Fin N) :
    (A * Matrix.diagonal h * B) i j = ∑ k, A i k * h k * B k j := by
  rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_assoc]

private lemma influenceMax_quadForm_nonneg {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₀ w₁ : Fin N → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 < w₁ i) (h x : Fin N → ℝ)
    (hx_eq : (W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)ᵀ *ᵥ x = fun _ ↦ 1) :
    0 ≤ (fun i ↦ h i * x i) ⬝ᵥ
      ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)⁻¹ *ᵥ
        fun k ↦ h k * ((W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁)⁻¹ *ᵥ w₁) k) := by
  set M := W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁; set y := M⁻¹ *ᵥ w₁
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (influenceMaxMatrix_isUnit hW hw₀ hw₁)
  have hMy : M *ᵥ y = w₁ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hy_pos : ∀ i, 0 < y i := mulVec_pos_of_influenceMax hW hw₀ hw₁ hw₁ hMy
  have hx_nn : ∀ j, 0 ≤ x j := fun j ↦ by
    have hx_col : x = Mᵀ⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) := by
      calc x = (Mᵀ⁻¹ * Mᵀ) *ᵥ x := by
            rw [Matrix.nonsing_inv_mul Mᵀ (by simpa using hdet), Matrix.one_mulVec]
        _ = Mᵀ⁻¹ *ᵥ (fun _ ↦ 1) := by rw [← Matrix.mulVec_mulVec, hx_eq]
    rw [hx_col, Matrix.mulVec, dotProduct]; refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply, mul_one]
    have hb : ∀ k : Fin N, 0 ≤ (Pi.single j (1 : ℝ) : Fin N → ℝ) k := fun k ↦ by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    have hcol_nn := mulVec_nonneg_of_influenceMax hW hw₀ hw₁ hb (u := M⁻¹ *ᵥ Pi.single j 1)
      (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol_nn
    exact hcol_nn
  have hMoff : ∀ {i j : Fin N}, i ≠ j → M i j ≤ 0 := fun {i j} hij ↦ by
    simp only [M, Matrix.add_apply, Matrix.outLaplacian_apply_of_ne W hij,
      Matrix.diagonal_apply_ne _ hij, add_zero, neg_nonpos]; exact hW.apply_nonneg i j
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by
    have hMii := influenceMaxMatrix_diag_pos hW hw₀ hw₁ i; have hxrow := congrFun hx_eq i
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ Mᵀ i j * x j)
      (Finset.mem_univ i), Matrix.transpose_apply] at hxrow
    have hoff_nonpos : ∑ j ∈ Finset.univ.erase i, Mᵀ i j * x j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
        (hMoff (Finset.mem_erase.mp hj).1) (hx_nn j)
    exact (mul_pos_iff_of_pos_left hMii).mp (by linarith)
  let R : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal x * M * Matrix.diagonal y
  have hR_apply : ∀ i j, R i j = x i * M i j * y j := fun i j ↦ by simp [R, Matrix.mul_assoc]; ring
  have hR_off : ∀ {i j}, i ≠ j → R i j ≤ 0 := fun hij ↦ by
    rw [hR_apply]; exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hx_pos _).le (hMoff hij)) (hy_pos _).le
  have hR_row : ∀ i, ∑ j, R i j = x i * w₁ i := fun i ↦ by
    simp_rw [hR_apply, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, M i j * y j) = (M *ᵥ y) i from rfl, hMy]
  have hR_col : ∀ j, ∑ i, R i j = y j := fun j ↦ by
    simp_rw [hR_apply, ← Finset.sum_mul]
    rw [show (∑ i, x i * M i j) = (Mᵀ *ᵥ x) j from by
      simp [Matrix.mulVec, dotProduct, mul_comm], hx_eq]; simp
  let S : Matrix (Fin N) (Fin N) ℝ := R + Rᵀ
  have hS_herm : S.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr <| by ext i j; simp [S, add_comm]
  have hS_diag : ∀ i, 0 ≤ S i i := fun i ↦ by
    have hMii := (influenceMaxMatrix_diag_pos hW hw₀ hw₁ i).le
    simp only [S, Matrix.add_apply, Matrix.transpose_apply, hR_apply]
    positivity [hx_pos i, hy_pos i]
  have hS_dom : S.IsRowDiagDominant := fun i ↦ by
    have hER := eq_sub_of_add_eq'
      (Finset.add_sum_erase Finset.univ (fun j ↦ R i j) (Finset.mem_univ i))
    have hERt := eq_sub_of_add_eq'
      (Finset.add_sum_erase Finset.univ (fun j ↦ R j i) (Finset.mem_univ i))
    rw [Matrix.offDiagRowSum_def, Real.norm_of_nonneg (hS_diag i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, ‖S i j‖ =
        -(∑ j ∈ Finset.univ.erase i, R i j + ∑ j ∈ Finset.univ.erase i, R j i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm; dsimp only [S]
      rw [Matrix.add_apply, Matrix.transpose_apply, Real.norm_eq_abs,
        abs_of_nonpos (add_nonpos (hR_off hij) (hR_off hij.symm))]
    rw [hoff, hER, hERt, hR_row i, hR_col i]
    simp only [S, Matrix.add_apply, Matrix.transpose_apply]
    linarith [mul_pos (hx_pos i) (hw₁ i), hy_pos i]
  let v := M⁻¹ *ᵥ fun k ↦ h k * y k; let z : Fin N → ℝ := fun i ↦ (y i)⁻¹ * v i
  have hquad_S : 0 ≤ z ⬝ᵥ (S *ᵥ z) := by
    simpa using (hS_herm.posSemidef_of_isRowDiagDominant (fun i ↦ by simpa using hS_diag i)
      hS_dom).dotProduct_mulVec_nonneg z
  have hRz : R *ᵥ z = fun i ↦ x i * (h i * y i) := by
    have hyz : Matrix.diagonal y *ᵥ z = v := by
      ext k; simp [Matrix.mulVec_diagonal, z, (hy_pos k).ne']
    calc R *ᵥ z = (Matrix.diagonal x * M) *ᵥ (Matrix.diagonal y *ᵥ z) := by
          simp only [R, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Matrix.diagonal x *ᵥ (M *ᵥ v) := by rw [hyz, ← Matrix.mulVec_mulVec]
      _ = Matrix.diagonal x *ᵥ (fun k ↦ h k * y k) := by
          rw [show M *ᵥ v = fun k ↦ h k * y k from by
            dsimp only [v]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]]
      _ = fun i ↦ x i * (h i * y i) := by ext i; simp [Matrix.mulVec_diagonal]
  have hdot_Rz : z ⬝ᵥ (R *ᵥ z) = (fun i ↦ h i * x i) ⬝ᵥ v := by
    rw [hRz]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [z]; field_simp [(hy_pos i).ne']
  have htr : z ⬝ᵥ (Rᵀ *ᵥ z) = z ⬝ᵥ (R *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hS_eq : z ⬝ᵥ (S *ᵥ z) = 2 * ((fun i ↦ h i * x i) ⬝ᵥ v) := by
    rw [show S *ᵥ z = R *ᵥ z + Rᵀ *ᵥ z from Matrix.add_mulVec _ _ _, dotProduct_add, htr, hdot_Rz]
    ring
  linarith

private lemma hasDerivAt_inv_quadForm_first {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (h w₁ : Fin N → ℝ) {t : ℝ} (ht : IsUnit (M₀ + t • Matrix.diagonal h)) :
    HasDerivAt (fun s : ℝ ↦ dotProduct (fun _ ↦ 1) ((M₀ + s • Matrix.diagonal h)⁻¹ *ᵥ w₁))
      (-∑ k : Fin N, ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M₀ + t • Matrix.diagonal h)⁻¹) k * h k *
        ((M₀ + t • Matrix.diagonal h)⁻¹ *ᵥ w₁) k) t := by
  let D := Matrix.diagonal h; let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ M₀ + s • D
  have hd_e := hasDerivAt_matrix_inv_apply M₀ D ht
  have hg_d : HasDerivAt (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, (M s)⁻¹ i j * w₁ j)
      (∑ i : Fin N, ∑ j : Fin N, (-(((M t)⁻¹ * D * (M t)⁻¹) i j)) * w₁ j) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hd_e i j).mul_const (w₁ j)
  have hsum_eq : (∑ i : Fin N, ∑ j : Fin N, (-(((M t)⁻¹ * D * (M t)⁻¹) i j)) * w₁ j) =
      -∑ k : Fin N, ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) k * h k * ((M t)⁻¹ *ᵥ w₁) k := by
    simp_rw [D, mul_diagonal_mul_apply, neg_mul, Finset.sum_neg_distrib]
    simp only [neg_inj, Matrix.vecMul, dotProduct, Matrix.mulVec, one_mul]
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    calc ∑ i, ∑ j, ∑ k, (M t)⁻¹ i k * h k * (M t)⁻¹ k j * w₁ j
        = ∑ i, ∑ k, ∑ j, (M t)⁻¹ i k * h k * (M t)⁻¹ k j * w₁ j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (M t)⁻¹ i k * h k * ((M t)⁻¹ k j * w₁ j) :=
          Finset.sum_comm.trans <| Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
  exact (hg_d.congr_deriv hsum_eq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only [M, D]; simp [dotProduct, Matrix.mulVec])

private lemma hasDerivAt_inv_quadForm_second {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (h w₁ : Fin N → ℝ) {t : ℝ} (ht : IsUnit (M₀ + t • Matrix.diagonal h)) :
    HasDerivAt
      (fun s : ℝ ↦ -∑ k : Fin N,
        ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M₀ + s • Matrix.diagonal h)⁻¹) k * h k *
          ((M₀ + s • Matrix.diagonal h)⁻¹ *ᵥ w₁) k)
      (2 * (((fun i ↦ h i * ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M₀ + t • Matrix.diagonal h)⁻¹) i)) ⬝ᵥ
        ((M₀ + t • Matrix.diagonal h)⁻¹ *ᵥ fun k ↦
          h k * ((M₀ + t • Matrix.diagonal h)⁻¹ *ᵥ w₁) k))) t := by
  let D := Matrix.diagonal h; let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ M₀ + s • D
  have hd_e := hasDerivAt_matrix_inv_apply M₀ D ht
  have ha : ∀ k : Fin N, HasDerivAt (fun s ↦ ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M s)⁻¹) k)
      (-(((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* ((M t)⁻¹ * D * (M t)⁻¹)) k)) t := fun k ↦ by
    simpa [Matrix.vecMul, dotProduct, Finset.sum_neg_distrib] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hd_e i k
  have hb : ∀ k : Fin N, HasDerivAt (fun s ↦ ((M s)⁻¹ *ᵥ w₁) k)
      (-((((M t)⁻¹ * D * (M t)⁻¹) *ᵥ w₁) k)) t := fun k ↦ by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hd_e k j).mul_const (w₁ j)
  have hsum : HasDerivAt (fun s ↦ -∑ k : Fin N, ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M s)⁻¹) k * h k *
        ((M s)⁻¹ *ᵥ w₁) k)
      (-∑ k : Fin N,
        ((-(((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* ((M t)⁻¹ * D * (M t)⁻¹)) k)) * h k * ((M t)⁻¹ *ᵥ w₁) k +
          ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) k * h k *
            (-((((M t)⁻¹ * D * (M t)⁻¹) *ᵥ w₁) k)))) t :=
    (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      ((ha k).mul_const (h k)).fun_mul (hb k)).fun_neg
  have hR : (fun i ↦ h i * ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) i) ⬝ᵥ
      ((M t)⁻¹ *ᵥ fun k ↦ h k * ((M t)⁻¹ *ᵥ w₁) k) =
      ∑ j, ∑ i, ∑ k, ∑ l, (M t)⁻¹ i j * h j * (M t)⁻¹ j k * h k * ((M t)⁻¹ k l * w₁ l) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha_j : h j * ∑ i, (M t)⁻¹ i j = ∑ i, (M t)⁻¹ i j * h j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [ha_j, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : ∑ k : Fin N,
      (((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* ((M t)⁻¹ * D * (M t)⁻¹)) k) * h k * ((M t)⁻¹ *ᵥ w₁) k =
      (fun i ↦ h i * ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) i) ⬝ᵥ
        ((M t)⁻¹ *ᵥ fun k ↦ h k * ((M t)⁻¹ *ᵥ w₁) k) := by
    rw [hR]
    simp_rw [D, Matrix.vecMul, dotProduct, mul_diagonal_mul_apply, Matrix.mulVec, dotProduct,
      one_mul]
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    calc ∑ k, ∑ i, ∑ j, ∑ l, (M t)⁻¹ i j * h j * (M t)⁻¹ j k * h k * ((M t)⁻¹ k l * w₁ l)
        = ∑ k, ∑ j, ∑ i, ∑ l, (M t)⁻¹ i j * h j * (M t)⁻¹ j k * h k * ((M t)⁻¹ k l * w₁ l) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ∑ l, (M t)⁻¹ i j * h j * (M t)⁻¹ j k * h k * ((M t)⁻¹ k l * w₁ l) :=
          Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ k, ∑ l, (M t)⁻¹ i j * h j * (M t)⁻¹ j k * h k * ((M t)⁻¹ k l * w₁ l) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  have h2 : ∑ k : Fin N,
      ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) k * h k * (((M t)⁻¹ * D * (M t)⁻¹) *ᵥ w₁) k =
      (fun i ↦ h i * ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) i) ⬝ᵥ
        ((M t)⁻¹ *ᵥ fun k ↦ h k * ((M t)⁻¹ *ᵥ w₁) k) := by
    rw [hR]
    simp_rw [D, Matrix.mulVec, dotProduct, mul_diagonal_mul_apply, Matrix.vecMul, dotProduct,
      one_mul]
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hg''_eq : -∑ k : Fin N,
      ((-(((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* ((M t)⁻¹ * D * (M t)⁻¹)) k)) * h k * ((M t)⁻¹ *ᵥ w₁) k +
        ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) k * h k *
          (-((((M t)⁻¹ * D * (M t)⁻¹) *ᵥ w₁) k))) =
      2 * (((fun i ↦ h i * ((fun _ : Fin N ↦ (1 : ℝ)) ᵥ* (M t)⁻¹) i)) ⬝ᵥ
        ((M t)⁻¹ *ᵥ fun k ↦ h k * ((M t)⁻¹ *ᵥ w₁) k)) := by
    simp only [neg_mul, mul_neg, ← neg_add, Finset.sum_neg_distrib, neg_neg,
      Finset.sum_add_distrib, h1, h2]; ring
  exact hsum.congr_deriv hg''_eq

private lemma influenceMax_convexOn_aux {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₁ w₀ w₀' : Fin N → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hw₀' : ∀ i, 0 ≤ w₀' i) (hw₁ : ∀ i, 0 < w₁ i) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ dotProduct (fun _ ↦ (1 : ℝ))
      ((W.outLaplacian + Matrix.diagonal ((1 - t) • w₀ + t • w₀') + Matrix.diagonal w₁)⁻¹ *ᵥ
        w₁)) := by
  let h : Fin N → ℝ := w₀' - w₀
  let M₀ := W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁
  let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ M₀ + t • Matrix.diagonal h
  have hM_eq : ∀ t : ℝ,
      W.outLaplacian + Matrix.diagonal ((1 - t) • w₀ + t • w₀') + Matrix.diagonal w₁ = M t := by
    intro t; ext i j; by_cases hij : i = j <;> simp [M, M₀, h, hij]; ring
  simp_rw [hM_eq]
  have hwt_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ ((1 - t) • w₀ + t • w₀') i :=
    fun t ⟨ht0, ht1⟩ i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hw₀ i))
      (mul_nonneg ht0 (hw₀' i))
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t) := fun t ht ↦ by
    rw [← hM_eq t]; exact influenceMaxMatrix_isUnit hW (hwt_nn t ht) hw₁
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (fun t ht ↦ by
      have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ ↦
          dotProduct (fun _ ↦ 1) (A *ᵥ w₁)) := by
        simp_rw [dotProduct, Matrix.mulVec, dotProduct]; fun_prop
      exact (hct.continuousAt.comp_of_eq
        (continuousAt_matrix_inv_affine M₀ (Matrix.diagonal h) (hunit t ht))
        rfl).continuousWithinAt)
    (fun t ht ↦
      (hasDerivAt_inv_quadForm_first M₀ h w₁ (hunit t (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦
      (hasDerivAt_inv_quadForm_second M₀ h w₁ (hunit t (interior_subset ht))).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht_icc := interior_subset ht
      have hdet_t : IsUnit (M t).det := (M t).isUnit_iff_isUnit_det.mp (hunit t ht_icc)
      let x : Fin N → ℝ := (fun _ ↦ 1) ᵥ* (M t)⁻¹
      have hx_eq : (M t)ᵀ *ᵥ x = fun _ ↦ 1 := by
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]; simp only [x]
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul (M t) hdet_t, Matrix.vecMul_one]
      have hq := influenceMax_quadForm_nonneg hW (hwt_nn t ht_icc) hw₁ h x
        (by simpa [hM_eq t] using hx_eq)
      have hq' : 0 ≤ (fun i ↦ h i * x i) ⬝ᵥ
          ((M t)⁻¹ *ᵥ fun k ↦ h k * ((M t)⁻¹ *ᵥ w₁) k) := by simpa [hM_eq t] using hq
      exact mul_nonneg (by norm_num) hq')

/-- **General concavity of influence maximization utility**: for any nonnegative (possibly
directed / asymmetric) weight matrix `W` and positive passive controller weights `w₁ > 0`,
`influenceMaxUtility N W w₁` is concave on `{w₀ | ∀ i, 0 ≤ w₀ i}`. -/
theorem influenceMaxUtility_concaveOn {N : ℕ} [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsNonnegWeightMatrix) {w₁ : Fin N → ℝ} (hw₁ : ∀ i, 0 < w₁ i) :
    ConcaveOn ℝ {w₀ : Fin N → ℝ | ∀ i, 0 ≤ w₀ i} (influenceMaxUtility N W w₁) := by
  refine ⟨fun w₀ hw₀ w₀' hw₀' a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hw₀ i)) (mul_nonneg hb (hw₀' i)), ?_⟩
  intro w₀ hw₀ w₀' hw₀' a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hcvx := (influenceMax_convexOn_aux hW hw₀ hw₀' hw₁).2
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_zero, sub_self, zero_smul, one_smul,
    add_zero] at hcvx
  rw [show (1 - b) • w₀ + b • w₀' = a • w₀ + b • w₀' by rw [ha_eq]] at hcvx
  have hloss_0 := one_sub_influenceMaxUtility hW hw₀ hw₁
  have hloss_1 := one_sub_influenceMaxUtility hW hw₀' hw₁
  have hloss_m := one_sub_influenceMaxUtility hW (w₀ := a • w₀ + b • w₀')
    (fun i ↦ add_nonneg (mul_nonneg ha (hw₀ i)) (mul_nonneg hb (hw₀' i))) hw₁
  have hscaled := mul_le_mul_of_nonneg_left hcvx (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
  rw [← hloss_m, mul_add, ← mul_assoc, mul_comm (N : ℝ)⁻¹ a, mul_assoc a, ← hloss_0,
    ← mul_assoc, mul_comm (N : ℝ)⁻¹ b, mul_assoc b, ← hloss_1] at hscaled
  simp only [smul_eq_mul]; linarith

private lemma eval_twoByTwo_upper {a b c d e : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ((2 : ℕ) : ℝ)⁻¹ * dotProduct (fun _ ↦ 1) ((Matrix.of ![![a, b], ![0, c]])⁻¹ *ᵥ ![d, e]) =
      (2 : ℝ)⁻¹ * ((d / a - b * e / (a * c)) + e / c) := by
  have hinv : (Matrix.of ![![a, b], ![0, c]])⁻¹ =
      Matrix.of ![![a⁻¹, -b / (a * c)], ![0, c⁻¹]] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [ha, hc]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hc]
  rw [hinv]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Concrete `2 × 2` asymmetric witness (`W 0 1 = 4, W 1 0 = 0`) confirming that
`influenceMaxUtility` remains midpoint-concave at `w₁ = ![2, 1/5]`, `w₀ = ![1, 1/10]`,
`w₀' = ![0, 1/5]` (values `1/3`, `5/12`, midpoint `5/13 ≥ 3/8`). -/
theorem influenceMaxUtility_directed_twoByTwo_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![0, 0]]
    let w₁ : Fin 2 → ℝ := ![2, 1 / 5]; let w₀ : Fin 2 → ℝ := ![1, 1 / 10]
    let w₀' : Fin 2 → ℝ := ![0, 1 / 5]
    ¬ W.IsSymm ∧ influenceMaxUtility 2 W w₁ w₀ = 1 / 3 ∧
      influenceMaxUtility 2 W w₁ w₀' = 5 / 12 ∧
      influenceMaxUtility 2 W w₁ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') = 5 / 13 ∧
      (1 / 2 : ℝ) * influenceMaxUtility 2 W w₁ w₀ +
        (1 / 2 : ℝ) * influenceMaxUtility 2 W w₁ w₀' ≤
        influenceMaxUtility 2 W w₁ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') := by
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![0, 0]]
  set w₁ : Fin 2 → ℝ := ![2, 1 / 5]; set w₀ : Fin 2 → ℝ := ![1, 1 / 10]
  set w₀' : Fin 2 → ℝ := ![0, 1 / 5]
  have hnsym : ¬ W.IsSymm := fun h ↦ by have h01 := h.apply 0 1; norm_num [W] at h01
  have hL : W.outLaplacian = Matrix.of ![![(4 : ℝ), -4], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two]
  have hu0 : influenceMaxUtility 2 W w₁ w₀ = 1 / 3 := by
    rw [influenceMaxUtility_def, show W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁ =
      Matrix.of ![![(7 : ℝ), -4], ![0, 3 / 10]] by
        rw [hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [w₀, w₁] <;> norm_num]
    rw [show w₀ = ![1, 1 / 10] from rfl, eval_twoByTwo_upper (by norm_num) (by norm_num)]; norm_num
  have hu1 : influenceMaxUtility 2 W w₁ w₀' = 5 / 12 := by
    rw [influenceMaxUtility_def, show W.outLaplacian + Matrix.diagonal w₀' + Matrix.diagonal w₁ =
      Matrix.of ![![(6 : ℝ), -4], ![0, 2 / 5]] by
        rw [hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [w₀', w₁] <;> norm_num]
    rw [show w₀' = ![0, 1 / 5] from rfl, eval_twoByTwo_upper (by norm_num) (by norm_num)]; norm_num
  have hum : influenceMaxUtility 2 W w₁ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') = 5 / 13 := by
    rw [influenceMaxUtility_def, show W.outLaplacian +
      Matrix.diagonal ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') + Matrix.diagonal w₁ =
      Matrix.of ![![(13 / 2 : ℝ), -4], ![0, 7 / 20]] by
        rw [hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [w₀, w₀', w₁] <;> norm_num]
    rw [show (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀' = ![1 / 2, 3 / 20] by
      ext i; fin_cases i <;> norm_num [w₀, w₀'], eval_twoByTwo_upper (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hnsym, hu0, hu1, hum, by rw [hu0, hu1, hum]; norm_num⟩

/-- **Sharpness against the in-degree Laplacian**: on `W 0 1 = 4, W 1 0 = 0`, replacing
`W.outLaplacian` with `Matrix.diagonal W.inWeight - W` breaks midpoint concavity. -/
theorem inLaplacianUtility_not_concave_directed :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![0, 0]]
    let L_in := Matrix.diagonal W.inWeight - W
    let u := fun (w₀ : Fin 2 → ℝ) ↦
      (2 : ℝ)⁻¹ * dotProduct (fun _ ↦ 1)
        ((L_in + Matrix.diagonal w₀ + Matrix.diagonal ![2 / 5, 2 / 5])⁻¹ *ᵥ w₀)
    let w₀ : Fin 2 → ℝ := ![1 / 2, 1 / 5]; let w₀' : Fin 2 → ℝ := ![0, 1 / 2]
    u ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') < (1 / 2 : ℝ) * u w₀ + (1 / 2 : ℝ) * u w₀' := by
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4], ![0, 0]]
  set L_in := Matrix.diagonal W.inWeight - W; set w₁ : Fin 2 → ℝ := ![2 / 5, 2 / 5]
  set w₀ : Fin 2 → ℝ := ![1 / 2, 1 / 5]; set w₀' : Fin 2 → ℝ := ![0, 1 / 2]
  have hLin : L_in = Matrix.of ![![(0 : ℝ), -4], ![0, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L_in, W, Matrix.inWeight_def, Fin.sum_univ_two]
  dsimp only
  rw [show L_in + Matrix.diagonal w₀ + Matrix.diagonal w₁ =
      Matrix.of ![![(9 / 10 : ℝ), -4], ![0, 23 / 5]] by
        rw [hLin]; ext i j; fin_cases i <;> fin_cases j <;> simp [w₀, w₁] <;> norm_num,
    show L_in + Matrix.diagonal w₀' + Matrix.diagonal w₁ =
      Matrix.of ![![(2 / 5 : ℝ), -4], ![0, 49 / 10]] by
        rw [hLin]; ext i j; fin_cases i <;> fin_cases j <;> simp [w₀', w₁]; norm_num,
    show L_in + Matrix.diagonal ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') + Matrix.diagonal w₁ =
      Matrix.of ![![(13 / 20 : ℝ), -4], ![0, 19 / 4]] by
        rw [hLin]; ext i j; fin_cases i <;> fin_cases j <;> simp [w₀, w₀', w₁] <;> norm_num,
    show w₀ = ![1 / 2, 1 / 5] from rfl, show w₀' = ![0, 1 / 2] from rfl,
    show (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀' = ![1 / 4, 7 / 20] by
      ext i; fin_cases i <;> norm_num [w₀, w₀'],
    show (2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ from by norm_num,
    eval_twoByTwo_upper (by norm_num) (by norm_num),
    eval_twoByTwo_upper (by norm_num) (by norm_num),
    eval_twoByTwo_upper (by norm_num) (by norm_num)]
  norm_num

/-- **Sharpness of `0 < w₁ i`**: when `w₁ = ![-1, 1]` violates strict positivity,
`influenceMaxUtility` fails midpoint concavity on `W = 0`. -/
theorem influenceMaxUtility_not_concave_of_neg_w1 :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 0
    let w₁ : Fin 2 → ℝ := ![-1, 1]; let w₀ : Fin 2 → ℝ := ![2, 0]; let w₀' : Fin 2 → ℝ := ![4, 0]
    influenceMaxUtility 2 W w₁ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') <
      (1 / 2 : ℝ) * influenceMaxUtility 2 W w₁ w₀ +
        (1 / 2 : ℝ) * influenceMaxUtility 2 W w₁ w₀' := by
  set W : Matrix (Fin 2) (Fin 2) ℝ := 0; set w₁ : Fin 2 → ℝ := ![-1, 1]
  set w₀ : Fin 2 → ℝ := ![2, 0]; set w₀' : Fin 2 → ℝ := ![4, 0]
  simp only [influenceMaxUtility_def]
  rw [show W.outLaplacian + Matrix.diagonal w₀ + Matrix.diagonal w₁ =
      Matrix.of ![![(1 : ℝ), 0], ![0, 1]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W, w₀, w₁]; norm_num,
    show W.outLaplacian + Matrix.diagonal w₀' + Matrix.diagonal w₁ =
      Matrix.of ![![(3 : ℝ), 0], ![0, 1]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W, w₀', w₁]; norm_num,
    show W.outLaplacian + Matrix.diagonal ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀') +
      Matrix.diagonal w₁ = Matrix.of ![![(2 : ℝ), 0], ![0, 1]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W, w₀, w₀', w₁]; norm_num,
    show w₀ = ![2, 0] from rfl, show w₀' = ![4, 0] from rfl,
    show (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₀' = ![3, 0] by
      ext i; fin_cases i <;> norm_num [w₀, w₀'],
    eval_twoByTwo_upper (by norm_num) (by norm_num),
    eval_twoByTwo_upper (by norm_num) (by norm_num),
    eval_twoByTwo_upper (by norm_num) (by norm_num)]
  norm_num

/-- **Sharpness of `0 < w₁ i` for invertibility**: at `w₀ = 0` and `w₁ = 0`, `W.outLaplacian` is
singular for any `N ≥ 1`. -/
theorem not_isUnit_outLaplacian_add_zero (N : ℕ) [NeZero N] (W : Matrix (Fin N) (Fin N) ℝ) :
    ¬ IsUnit (W.outLaplacian + Matrix.diagonal (0 : Fin N → ℝ) +
      Matrix.diagonal (0 : Fin N → ℝ)) := by
  intro hu
  have h1 : (W.outLaplacian + Matrix.diagonal 0 + Matrix.diagonal 0) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    simp [Matrix.outLaplacian_mulVec_const]
  have h0 := (Matrix.mulVec_injective_iff_isUnit.mpr hu) (h1.trans (Matrix.mulVec_zero _).symm)
  exact one_ne_zero (congrFun h0 0)

/-! #### Minimum Dominating Sets and Structure-Driven Dominating Sets (lines 551–554) -/

/-- A vertex set `S` is a **structure-driven dominating set** (`SD-MDS`) of `G` if every `u ∉ S`
is joined to some driver `v ∈ S` by an edge lying on a cycle of `G`. -/
def IsStructureDrivenDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable u v

lemma isStructureDrivenDominatingSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsStructureDrivenDominatingSet G S =
      ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable u v := by rfl

@[simp, grind =]
theorem isStructureDrivenDominatingSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsStructureDrivenDominatingSet G S ↔
      ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable u v := .rfl

/-- Cycle characterization of `IsStructureDrivenDominatingSet`. -/
theorem isStructureDrivenDominatingSet_iff_exists_isCycle {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    IsStructureDrivenDominatingSet G S ↔
      ∀ u, u ∉ S → ∃ v ∈ S, ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ s(u, v) ∈ p.edges := by
  simp only [isStructureDrivenDominatingSet_iff,
    SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle]

/-- Every structure-driven dominating set is a dominating set (`G.IsDominatingSet S`). -/
theorem IsStructureDrivenDominatingSet.isDominatingSet {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : IsStructureDrivenDominatingSet G S) : G.IsDominatingSet S :=
  (G.isDominatingSet_iff S).mpr fun u hu ↦ let ⟨v, hv, hadj, _⟩ := hS u hu; ⟨v, hv, hadj⟩

/-- On an acyclic graph (forest / tree), the only structure-driven dominating set is `Set.univ`. -/
theorem isStructureDrivenDominatingSet_eq_univ_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {S : Set V} (hS : IsStructureDrivenDominatingSet G S) :
    S = Set.univ := by
  rw [isStructureDrivenDominatingSet_iff_exists_isCycle] at hS; ext u
  refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
  by_contra hu; obtain ⟨_, _, _, p, hp, _⟩ := hS u hu; exact hacyc p hp

/-- The 3-vertex path graph `P_3` (`0 - 1 - 2`) on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

@[simp]
theorem pathGraph3_adj (u v : Fin 3) :
    pathGraph3.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

private lemma pathGraph3_delete_isolated {a b c : Fin 3}
    (hno : ∀ x : Fin 3, ¬ (pathGraph3.deleteEdges {s(a, b)}).Adj c x)
    {u v : Fin 3} (hreach : (pathGraph3.deleteEdges {s(a, b)}).Reachable u v) :
    u = c → v = c := by
  obtain ⟨p⟩ := hreach; intro hu; cases p with
  | nil => exact hu
  | cons hadj _ => exact (hno _ (hu ▸ hadj)).elim

/-- Tree separation witness (`P_3`): `{1}` is a minimum dominating set (`dominationNumber = 1`),
yet `{1}` is not a structure-driven dominating set (every SD-MDS of `P_3` is `Set.univ`). -/
theorem pathGraph3_mds_not_sdmds :
    pathGraph3.IsDominatingSet ({1} : Set (Fin 3)) ∧ pathGraph3.dominationNumber = 1 ∧
      ¬ IsStructureDrivenDominatingSet pathGraph3 ({1} : Set (Fin 3)) ∧
      ∀ S : Set (Fin 3), IsStructureDrivenDominatingSet pathGraph3 S → S = Set.univ := by
  have hdom : pathGraph3.IsDominatingSet ({1} : Set (Fin 3)) :=
    (pathGraph3.isDominatingSet_iff _).mpr fun u hu ↦ by
      fin_cases u
      · exact ⟨1, Set.mem_singleton 1, by simp⟩
      · exact (hu (Set.mem_singleton 1)).elim
      · exact ⟨1, Set.mem_singleton 1, by simp⟩
  have hnum : pathGraph3.dominationNumber = 1 := le_antisymm
    (pathGraph3.dominationNumber_le_of_isDominatingSet (S := ({1} : Finset (Fin 3)))
      (by simpa using hdom)) pathGraph3.one_le_dominationNumber_of_nonempty
  have h0_iso : ∀ x : Fin 3, ¬ (pathGraph3.deleteEdges {s(0, 1)}).Adj 0 x := by
    rintro x ⟨hx, hne⟩; fin_cases x <;> simp_all [pathGraph3_adj]
  have h2_iso : ∀ x : Fin 3, ¬ (pathGraph3.deleteEdges {s(1, 2)}).Adj 2 x := by
    rintro x ⟨hx, hne⟩; fin_cases x <;> simp_all [pathGraph3_adj]
  have hall : ∀ S : Set (Fin 3), IsStructureDrivenDominatingSet pathGraph3 S → S = Set.univ := by
    intro S hS; ext u; refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
    by_contra hu; obtain ⟨v, _, hadj, hreach⟩ := hS u hu
    fin_cases u <;> fin_cases v <;> simp [pathGraph3_adj] at hadj
    · exact absurd (pathGraph3_delete_isolated h0_iso hreach rfl) (by decide)
    · rw [Sym2.eq_swap] at hreach
      exact absurd (pathGraph3_delete_isolated h0_iso hreach.symm rfl) (by decide)
    · exact absurd (pathGraph3_delete_isolated h2_iso hreach.symm rfl) (by decide)
    · rw [Sym2.eq_swap] at hreach
      exact absurd (pathGraph3_delete_isolated h2_iso hreach rfl) (by decide)
  have hnot_sd : ¬ IsStructureDrivenDominatingSet pathGraph3 ({1} : Set (Fin 3)) := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := (hall _ h).symm ▸ Set.mem_univ 0; simp at h0
  exact ⟨hdom, hnum, hnot_sd, hall⟩

/-- Positive SD-MDS witness on the 3-cycle `K_3 = (⊤ : SimpleGraph (Fin 3))`: `{0}` is a
structure-driven dominating set. -/
theorem cycleGraph3_sdmds_singleton :
    IsStructureDrivenDominatingSet (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) := by
  intro u hu; fin_cases u
  · exact (hu (Set.mem_singleton 0)).elim
  · refine ⟨0, Set.mem_singleton 0, by decide, ?_⟩
    have h12 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(1, 0)}).Adj 1 2 := by
      simp [SimpleGraph.deleteEdges_adj]
    have h20 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(1, 0)}).Adj 2 0 := by
      simp [SimpleGraph.deleteEdges_adj]
    exact h12.reachable.trans h20.reachable
  · refine ⟨0, Set.mem_singleton 0, by decide, ?_⟩
    have h21 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(2, 0)}).Adj 2 1 := by
      simp [SimpleGraph.deleteEdges_adj]
    have h10 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(2, 0)}).Adj 1 0 := by
      simp [SimpleGraph.deleteEdges_adj]
    exact h21.reachable.trans h10.reachable

/-! #### Stubborn-Agent Mean-Field ODE -/

/-- Mean-field ODE drift `\frac{dy_i}{dt}` for normal proportions `y` and stubborn proportions `u`
over finite label set `L`. -/
def stubbornAgentDrift {L : Type*} [Fintype L] (p pI : L → L → L → ℝ) (y u : L → ℝ)
    (i : L) : ℝ :=
  (∑ r : L, ∑ s : L, y r * (y s * p r s i + u s * pI r s i)) - y i

lemma stubbornAgentDrift_def {L : Type*} [Fintype L] (p pI : L → L → L → ℝ) (y u : L → ℝ)
    (i : L) :
    stubbornAgentDrift p pI y u i =
      (∑ r : L, ∑ s : L, y r * (y s * p r s i + u s * pI r s i)) - y i := by rfl

/-- Total population sum preservation: when `p r s` and `pI r s` sum to `1` and
`∑ s, (y s + u s) = 1`, `∑ i, stubbornAgentDrift p pI y u i = 0`. -/
theorem sum_stubbornAgentDrift_eq_zero {L : Type*} [Fintype L] {p pI : L → L → L → ℝ}
    {y u : L → ℝ} (hp : ∀ r s, ∑ i, p r s i = 1) (hpI : ∀ r s, ∑ i, pI r s i = 1)
    (htot : ∑ s, (y s + u s) = 1) :
    ∑ i, stubbornAgentDrift p pI y u i = 0 := by
  simp only [stubbornAgentDrift_def, Finset.sum_sub_distrib]
  have hsum : ∑ i, ∑ r : L, ∑ s : L, y r * (y s * p r s i + u s * pI r s i) = ∑ i, y i := by
    rw [Finset.sum_comm]
    calc ∑ r : L, ∑ i : L, ∑ s : L, y r * (y s * p r s i + u s * pI r s i)
        = ∑ r : L, ∑ s : L, ∑ i : L, (y r * y s * p r s i + y r * u s * pI r s i) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans <|
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ r : L, ∑ s : L, y r * (y s + u s) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp r s, hpI r s]; ring
      _ = (∑ r : L, y r) * (∑ s : L, (y s + u s)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ i, y i := by rw [htot, mul_one]
  rw [hsum, sub_self]

/-- Objective cost `C = K ∫_0^T ∑_i s_i y_i(t) dt + ∑_i s_i y_i(T)` for the stubborn-agent
optimal-control problem (Section 3.2). -/
noncomputable def stubbornAgentCost {L : Type*} [Fintype L] (K T : ℝ) (s : L → ℝ)
    (y : ℝ → L → ℝ) : ℝ :=
  K * (∫ t in (0 : ℝ)..T, ∑ i : L, s i * y t i) + ∑ i : L, s i * y T i

lemma stubbornAgentCost_def {L : Type*} [Fintype L] (K T : ℝ) (s : L → ℝ) (y : ℝ → L → ℝ) :
    stubbornAgentCost K T s y =
      K * (∫ t in (0 : ℝ)..T, ∑ i : L, s i * y t i) + ∑ i : L, s i * y T i := by rfl

/-- Nonnegativity of `stubbornAgentCost` when `K ≥ 0`, `T ≥ 0`, `s ≥ 0`, and `y(t) ≥ 0` on
`[0, T]`. -/
theorem stubbornAgentCost_nonneg {L : Type*} [Fintype L] {K T : ℝ} {s : L → ℝ} {y : ℝ → L → ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hs : ∀ i, 0 ≤ s i) (hy : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ y t i) :
    0 ≤ stubbornAgentCost K T s y := by
  rw [stubbornAgentCost_def]
  have hint : 0 ≤ ∫ t in (0 : ℝ)..T, ∑ i : L, s i * y t i :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i) (hy t ht i)
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := Set.right_mem_Icc.mpr hT
  have hterm : 0 ≤ ∑ i : L, s i * y T i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i) (hy T hT_mem i)
  exact add_nonneg (mul_nonneg hK hint) hterm

/-- Boundary nonnegativity for `stubbornAgentDrift`: when `y i = 0` and all transition weights and
population shares are nonnegative, `stubbornAgentDrift p pI y u i ≥ 0` (simplex invariance). -/
theorem zero_le_stubbornAgentDrift_of_eq_zero {L : Type*} [Fintype L] {p pI : L → L → L → ℝ}
    {y u : L → ℝ} (hp : ∀ r s i, 0 ≤ p r s i) (hpI : ∀ r s i, 0 ≤ pI r s i)
    (hy : ∀ r, 0 ≤ y r) (hu : ∀ s, 0 ≤ u s) {i : L} (hyi : y i = 0) :
    0 ≤ stubbornAgentDrift p pI y u i := by
  rw [stubbornAgentDrift_def, hyi, sub_zero]
  refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  exact mul_nonneg (hy r)
    (add_nonneg (mul_nonneg (hy s) (hp r s i)) (mul_nonneg (hu s) (hpI r s i)))

end InfluenceMaximization

/-! ### 4. Dynamic Network Cooperation (Section 3.3) -/

section DynamicNetworkCooperation

/-- Link-formation rate `g_{ij}(0, 1) = τ_g⁻¹ * ((s_i + s_j) / 2)`. -/
noncomputable def coopMakeRate (τ_g s_i s_j : ℝ) : ℝ := τ_g⁻¹ * ((s_i + s_j) / 2)

/-- Link-breaking rate `g_{ij}(1, 0) = τ_g⁻¹ * (1 - (s_i + s_j) / 2)`. -/
noncomputable def coopBreakRate (τ_g s_i s_j : ℝ) : ℝ := τ_g⁻¹ * (1 - (s_i + s_j) / 2)

lemma coopMakeRate_def (τ_g s_i s_j : ℝ) :
    coopMakeRate τ_g s_i s_j = τ_g⁻¹ * ((s_i + s_j) / 2) := by rfl

lemma coopBreakRate_def (τ_g s_i s_j : ℝ) :
    coopBreakRate τ_g s_i s_j = τ_g⁻¹ * (1 - (s_i + s_j) / 2) := by rfl

/-- Total link-rewiring rate identity `coopMakeRate + coopBreakRate = τ_g⁻¹`. -/
theorem coopMakeRate_add_coopBreakRate (τ_g s_i s_j : ℝ) :
    coopMakeRate τ_g s_i s_j + coopBreakRate τ_g s_i s_j = τ_g⁻¹ := by
  rw [coopMakeRate_def, coopBreakRate_def]; ring

theorem coopMakeRate_nonneg {τ_g s_i s_j : ℝ} (hτ : 0 < τ_g) (hi : 0 ≤ s_i) (hj : 0 ≤ s_j) :
    0 ≤ coopMakeRate τ_g s_i s_j := mul_nonneg (inv_nonneg.mpr hτ.le) (by linarith)

theorem coopBreakRate_nonneg {τ_g s_i s_j : ℝ} (hτ : 0 < τ_g) (hi : s_i ≤ 1) (hj : s_j ≤ 1) :
    0 ≤ coopBreakRate τ_g s_i s_j := mul_nonneg (inv_nonneg.mpr hτ.le) (by linarith)

theorem coopMakeRate_mono_left {τ_g s_i s_i' s_j : ℝ} (hτ : 0 < τ_g) (h : s_i ≤ s_i') :
    coopMakeRate τ_g s_i s_j ≤ coopMakeRate τ_g s_i' s_j :=
  mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hτ.le)

theorem coopMakeRate_mono_right {τ_g s_i s_j s_j' : ℝ} (hτ : 0 < τ_g) (h : s_j ≤ s_j') :
    coopMakeRate τ_g s_i s_j ≤ coopMakeRate τ_g s_i s_j' :=
  mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hτ.le)

theorem coopBreakRate_anti_left {τ_g s_i s_i' s_j : ℝ} (hτ : 0 < τ_g) (h : s_i ≤ s_i') :
    coopBreakRate τ_g s_i' s_j ≤ coopBreakRate τ_g s_i s_j :=
  mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hτ.le)

theorem coopBreakRate_anti_right {τ_g s_i s_j s_j' : ℝ} (hτ : 0 < τ_g) (h : s_j ≤ s_j') :
    coopBreakRate τ_g s_i s_j' ≤ coopBreakRate τ_g s_i s_j :=
  mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hτ.le)

/-- Stationary link probability in the two-state make-or-break Markov chain is `(s_i + s_j) / 2`.
-/
theorem coopStationaryLinkProb_iff {τ_g : ℝ} (hτ : 0 < τ_g) (s_i s_j q : ℝ) :
    (1 - q) * coopMakeRate τ_g s_i s_j - q * coopBreakRate τ_g s_i s_j = 0 ↔
      q = (s_i + s_j) / 2 := by
  rw [coopMakeRate_def, coopBreakRate_def]
  have hfac : (1 - q) * (τ_g⁻¹ * ((s_i + s_j) / 2)) - q * (τ_g⁻¹ * (1 - (s_i + s_j) / 2)) =
      τ_g⁻¹ * ((s_i + s_j) / 2 - q) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (inv_ne_zero hτ.ne'), sub_eq_zero, eq_comm]

end DynamicNetworkCooperation

end Papers.arxiv_2601_07619
