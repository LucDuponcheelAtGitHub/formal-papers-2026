module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kashif Rashid, "A Robust Binary Nonlinear Solver for Multi-stage Decisions", arXiv:2609.10145,
   https://arxiv.org/abs/2609.10145 (staged source Multistage_framework_v2.tex). Original paper
   copyright (c) 2026 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   penalty formulations, test-case properties, and algorithm semantics translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_10145.DecisionGraph

/-!
# Multi-Stage Penalty Formulation and Exact Constraint Equivalence

Lean 4 formalization of the penalized unconstrained binary reformulation, active component
indicators, structural and constraint penalty terms, `Evaluate Sample` conditional objective
evaluation, and exact penalty equivalence and threshold theorems from Kashif Rashid,
*A Robust Binary Nonlinear Solver for Multi-stage Decisions* (`arXiv:2609.10145`,
`Multistage_framework_v2.tex`).

## Main declarations

- **Multi-stage program record**: `Papers.arxiv_2609_10145.MultiStageProgram`.
- **Active component indicators**:
  `Papers.arxiv_2609_10145.MultiStageProgram.activeIndicator`,
  `Papers.arxiv_2609_10145.MultiStageProgram.isBinaryVec_activeIndicator`,
  `Papers.arxiv_2609_10145.MultiStageProgram.activeIndicator_eq_one_iff`,
  `Papers.arxiv_2609_10145.MultiStageProgram.activeIndicator_eq_zero_iff`,
  `Papers.arxiv_2609_10145.MultiStageProgram.activeIndicator_nonneg`,
  `Papers.arxiv_2609_10145.MultiStageProgram.sum_activeIndicator_le_one`,
  `Papers.arxiv_2609_10145.MultiStageProgram.sum_activeIndicator_eq_one_iff`.
- **Structural penalties and graph path feasibility**:
  `Papers.arxiv_2609_10145.MultiStageProgram.compPenalty`,
  `Papers.arxiv_2609_10145.MultiStageProgram.pathPenalty`,
  `Papers.arxiv_2609_10145.MultiStageProgram.HasExactCompPenalty`,
  `Papers.arxiv_2609_10145.MultiStageProgram.HasExactPathPenalty`,
  `Papers.arxiv_2609_10145.MultiStageProgram.IsGraphPathFeasible`,
  `Papers.arxiv_2609_10145.MultiStageProgram.compPenalty_nonneg`,
  `Papers.arxiv_2609_10145.MultiStageProgram.compPenalty_eq_zero_iff_inStageRange`,
  `Papers.arxiv_2609_10145.MultiStageProgram.pathPenalty_nonneg`,
  `Papers.arxiv_2609_10145.MultiStageProgram.pathPenalty_eq_zero_of_isFullyConnected`,
  `Papers.arxiv_2609_10145.MultiStageProgram.isGraphPathFeasible_iff_comp_path_zero`.
- **Local and global constraint penalties**:
  `Papers.arxiv_2609_10145.MultiStageProgram.localPenalty`,
  `Papers.arxiv_2609_10145.MultiStageProgram.globalPenalty`,
  `Papers.arxiv_2609_10145.MultiStageProgram.localPenalty_nonneg`,
  `Papers.arxiv_2609_10145.MultiStageProgram.globalPenalty_nonneg`,
  `Papers.arxiv_2609_10145.MultiStageProgram.localPenalty_eq_zero_iff`,
  `Papers.arxiv_2609_10145.MultiStageProgram.globalPenalty_eq_zero_iff`.
- **Composite objective, `Evaluate Sample`, and exact equivalence theorems**:
  `Papers.arxiv_2609_10145.MultiStageProgram.signedObj`,
  `Papers.arxiv_2609_10145.MultiStageProgram.compositeObj`,
  `Papers.arxiv_2609_10145.MultiStageProgram.evalSampleObj`,
  `Papers.arxiv_2609_10145.MultiStageProgram.IsFeasible`,
  `Papers.arxiv_2609_10145.MultiStageProgram.signedObj_le_compositeObj`,
  `Papers.arxiv_2609_10145.MultiStageProgram.compositeObj_eq_signedObj_of_isFeasible`,
  `Papers.arxiv_2609_10145.MultiStageProgram.compositeObj_eq_signedObj_iff_isFeasible`,
  `Papers.arxiv_2609_10145.MultiStageProgram.evalSampleObj_eq_compositeObj_of_isGraphPathFeasible`
  (conditional-to-composite objective identity),
  `Papers.arxiv_2609_10145.MultiStageProgram.evalSampleObj_eq_structural_of_infeasible`,
  `Papers.arxiv_2609_10145.MultiStageProgram.exists_min_compositeObj`,
  `Papers.arxiv_2609_10145.MultiStageProgram.isFeasible_of_compositeObj_le`,
  `Papers.arxiv_2609_10145.MultiStageProgram.evalSampleObj_lt_of_structural_infeasible`.
- **Six-stage benchmark program and witnesses**:
  `Papers.arxiv_2609_10145.sixStageSampleProgram`,
  `Papers.arxiv_2609_10145.sixStageSampleProgram_witness`,
  `Papers.arxiv_2609_10145.sixStageSampleProgram_evalSampleObj_skip_witness`.

## Source correspondence

Corresponds to `Multistage_framework_v2.tex`:

- Section *Multi-stage Decision Framework* (lines 148, 155, 159–193): active indicator $y_{jk}$,
  component penalty $P_1(Z)$, path penalty $P_2(Z)$ (vanishing identically on fully connected
  graphs), path feasibility equivalence $P_1 = 0 \land P_2 = 0$, local constraint penalty
  $P_L(Z)$, global constraint penalty $P_G(Z)$, and composite penalty objective $V(Z)$
  (`MultiStageProgram`, `activeIndicator`, `compPenalty`, `pathPenalty`,
  `pathPenalty_eq_zero_of_isFullyConnected`, `isGraphPathFeasible_iff_comp_path_zero`,
  `localPenalty`, `globalPenalty`, `compositeObj`).
- Section *Binary Nonlinear Solver* (lines 229–245): unconstrained binary minimization over
  $\mathbb{B}^n$ of size $s_{\mathrm{leng}}$ (`exists_min_compositeObj`,
  `isFeasible_of_compositeObj_le`).
- Section *Algorithm Details — Evaluate Sample* (lines 679–702): conditional objective evaluation
  evaluating `evaluate myfunc` (objective plus local/global constraint penalties under sign
  `f_max`) only when $P_1(Z) = 0 \land P_2(Z) = 0$, and returning $P_1(Z) + P_2(Z)$ otherwise
  (`signedObj`, `evalSampleObj`, `evalSampleObj_eq_compositeObj_of_isGraphPathFeasible`,
  `evalSampleObj_eq_structural_of_infeasible`, `evalSampleObj_lt_of_structural_infeasible`).
- Figures 1–2 (`Multistage_framework_v2.tex`, lines 199–216): synthetic illustrative
  instantiation on `sixStagePartialGraph` (`sixStageSampleProgram`,
  `sixStageSampleProgram_witness`, `sixStageSampleProgram_evalSampleObj_skip_witness`).

## Formalization Notes

Because `Multistage_framework_v2.tex` omits the underlying node and edge data tables of
Figures 1–2, `sixStageSampleProgram` is a synthetic non-vacuity witness matching the reported
`[4, 3, 3, 4, 2, 3]` stage dimensions.
-/

public section

namespace Papers.arxiv_2609_10145

open PaperLib

/-! ### Multi-stage penalty program record -/

/-- Multi-stage mixed-integer / binary optimization program formulated via structural graph
penalties and quadratic violation penalties over binary decision strings `Z`. -/
@[ext]
structure MultiStageProgram (N : ℕ) where
  /-- Underlying multi-stage decision graph specifying stage choices and feasible links. -/
  graph : MultiStageGraph N
  /-- Bit width allocated to encode the component choice at each stage `j : Fin N`. -/
  bitWidth : Fin N → ℕ
  /-- Sufficiency of the stage bit width to index all `graph.choices j` components. -/
  bitWidth_valid : ∀ j, graph.choices j ≤ 2 ^ bitWidth j
  /-- Number of appended binary bits representing continuous variables (`c_leng`). -/
  cLeng : ℕ
  /-- Raw objective function `F(Z)` evaluated on the full solver bit string `Z`. -/
  obj : (Fin (sLeng bitWidth cLeng) → Bool) → ℝ
  /-- Component-feasibility penalty cost `c_{jk}` for decoded choice `k` at stage `j`. -/
  compPenaltyCost : (j : Fin N) → Fin (2 ^ bitWidth j) → ℝ
  /-- Path-infeasibility penalty cost for transitioning from component `i` at stage `j` to `k`
  at stage `j + 1`. -/
  edgePenaltyCost : ∀ (j : Fin N) (hj : j.1 + 1 < N),
    Fin (graph.choices j) → Fin (graph.choices ⟨j.1 + 1, hj⟩) → ℝ
  /-- Number of local inequality constraints attached to component `k` at stage `j`. -/
  localCount : (j : Fin N) → Fin (graph.choices j) → ℕ
  /-- Local constraint residuals `g_{jk}^i(Z) ≤ 0` active when component `k` at stage `j` is
  selected. -/
  localCon : ∀ (j : Fin N) (k : Fin (graph.choices j)),
    Fin (localCount j k) → (Fin (sLeng bitWidth cLeng) → Bool) → ℝ
  /-- Number of global inequality constraints over the full decision horizon. -/
  globalCount : ℕ
  /-- Global constraint residuals `G^i(Z) ≤ 0` over the full decision vector `Z`. -/
  globalCon : Fin globalCount → (Fin (sLeng bitWidth cLeng) → Bool) → ℝ
  /-- Penalty multiplier `γ` scaling positive local and global constraint violations. -/
  gamma : ℝ
  /-- Maximization flag (`f_max`): when `true`, minimize `-F(Z)` instead of `F(Z)`. -/
  isMax : Bool

namespace MultiStageProgram

section ActiveIndicator

variable {N : ℕ}

/-- Active component indicator `y_{jk}(Z) ∈ {0, 1}`, equal to `1` when the decoded choice at
stage `j` equals `k` and `0` otherwise. -/
@[expose]
noncomputable def activeIndicator (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N)
    (k : Fin (P.graph.choices j)) : ℝ :=
  if decodeStageChoice P.bitWidth P.cLeng Z j = k.1 then 1 else 0

/-- Definitional unfolding of `MultiStageProgram.activeIndicator`. -/
lemma activeIndicator_def (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N) :
    P.activeIndicator Z j = fun k ↦
      if decodeStageChoice P.bitWidth P.cLeng Z j = k.1 then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `MultiStageProgram.activeIndicator`. -/
@[simp, grind =]
lemma activeIndicator_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N)
    (k : Fin (P.graph.choices j)) :
    P.activeIndicator Z j k =
      if decodeStageChoice P.bitWidth P.cLeng Z j = k.1 then 1 else 0 :=
  rfl

/-- At every stage `j`, the active component indicator vector `k ↦ P.activeIndicator Z j k` is
binary (`0` or `1` in every coordinate). -/
theorem isBinaryVec_activeIndicator (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N) :
    UnitCommitment.IsBinaryVec (P.activeIndicator Z j) := by
  rw [UnitCommitment.isBinaryVec_iff]
  intro k
  rw [P.activeIndicator_apply Z j k]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Every entry of `P.activeIndicator Z j` is nonnegative. -/
theorem activeIndicator_nonneg (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N)
    (k : Fin (P.graph.choices j)) :
    0 ≤ P.activeIndicator Z j k :=
  (P.isBinaryVec_activeIndicator Z j).nonneg k

/-- `P.activeIndicator Z j k = 1` if and only if stage `j` of `Z` decodes to `k.1`. -/
theorem activeIndicator_eq_one_iff (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N)
    (k : Fin (P.graph.choices j)) :
    P.activeIndicator Z j k = 1 ↔ decodeStageChoice P.bitWidth P.cLeng Z j = k.1 := by
  rw [P.activeIndicator_apply Z j k]
  split_ifs with h <;> simp [h]

/-- `P.activeIndicator Z j k = 0` if and only if stage `j` of `Z` does not decode to `k.1`. -/
theorem activeIndicator_eq_zero_iff (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N)
    (k : Fin (P.graph.choices j)) :
    P.activeIndicator Z j k = 0 ↔ decodeStageChoice P.bitWidth P.cLeng Z j ≠ k.1 := by
  rw [P.activeIndicator_apply Z j k]
  split_ifs with h <;> simp [h]

private lemma sum_activeIndicator_eq_ite (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N) :
    ∑ k : Fin (P.graph.choices j), P.activeIndicator Z j k =
      if decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j then 1 else 0 := by
  by_cases hlt : decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j
  · simp only [hlt, ↓reduceIte]
    let k₀ : Fin (P.graph.choices j) := ⟨decodeStageChoice P.bitWidth P.cLeng Z j, hlt⟩
    have hsum : ∑ k : Fin (P.graph.choices j), P.activeIndicator Z j k =
        ∑ k : Fin (P.graph.choices j), if k = k₀ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [activeIndicator_apply]
      have hiff : decodeStageChoice P.bitWidth P.cLeng Z j = k.1 ↔ k = k₀ :=
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp only [hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [activeIndicator_eq_zero_iff]
    intro heq
    exact hlt (heq ▸ k.2)

/-- At most one valid component indicator is active at any stage `j`. -/
theorem sum_activeIndicator_le_one (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N) :
    ∑ k : Fin (P.graph.choices j), P.activeIndicator Z j k ≤ 1 := by
  rw [P.sum_activeIndicator_eq_ite Z j]
  split_ifs <;> norm_num

/-- The stage-`j` component indicators sum to `1` if and only if the decoded stage choice lies in
`[0, P.graph.choices j)`. -/
theorem sum_activeIndicator_eq_one_iff (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N) :
    ∑ k : Fin (P.graph.choices j), P.activeIndicator Z j k = 1 ↔
      decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j := by
  rw [P.sum_activeIndicator_eq_ite Z j]
  split_ifs with h <;> simp [h]

end ActiveIndicator

/-! ### Structural penalties `P₁(Z)`, `P₂(Z)` and graph path feasibility -/

section StructuralPenalties

variable {N : ℕ}

/-- Component-selection penalty `P₁(Z)` summing `compPenaltyCost` over the decoded choice at
every stage `j`. -/
@[expose]
noncomputable def compPenalty (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  ∑ j : Fin N, P.compPenaltyCost j ⟨decodeStageChoice P.bitWidth P.cLeng Z j,
    decodeStageChoice_lt _ _ Z j⟩

/-- Definitional unfolding of `MultiStageProgram.compPenalty`. -/
lemma compPenalty_def (P : MultiStageProgram N) :
    P.compPenalty = fun Z ↦ ∑ j : Fin N,
      P.compPenaltyCost j ⟨decodeStageChoice P.bitWidth P.cLeng Z j,
        decodeStageChoice_lt _ _ Z j⟩ :=
  rfl

/-- Evaluation of `MultiStageProgram.compPenalty` at a binary vector `Z`. -/
@[simp, grind =]
lemma compPenalty_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.compPenalty Z = ∑ j : Fin N,
      P.compPenaltyCost j ⟨decodeStageChoice P.bitWidth P.cLeng Z j,
        decodeStageChoice_lt _ _ Z j⟩ :=
  rfl

/-- Path-connectivity penalty `P₂(Z)` summing `edgePenaltyCost` across all adjacent stage pairs
`(j, j + 1)` whose decoded choices both lie in valid component range. -/
@[expose]
noncomputable def pathPenalty (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  ∑ j : Fin N,
    if hj : j.1 + 1 < N then
      if h1 : decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j then
        if h2 : decodeStageChoice P.bitWidth P.cLeng Z ⟨j.1 + 1, hj⟩ <
            P.graph.choices ⟨j.1 + 1, hj⟩ then
          P.edgePenaltyCost j hj ⟨_, h1⟩ ⟨_, h2⟩
        else 0
      else 0
    else 0

/-- Definitional unfolding of `MultiStageProgram.pathPenalty`. -/
lemma pathPenalty_def (P : MultiStageProgram N) :
    P.pathPenalty = fun Z ↦ ∑ j : Fin N,
      if hj : j.1 + 1 < N then
        if h1 : decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j then
          if h2 : decodeStageChoice P.bitWidth P.cLeng Z ⟨j.1 + 1, hj⟩ <
              P.graph.choices ⟨j.1 + 1, hj⟩ then
            P.edgePenaltyCost j hj ⟨_, h1⟩ ⟨_, h2⟩
          else 0
        else 0
      else 0 :=
  rfl

/-- Evaluation of `MultiStageProgram.pathPenalty` at a binary vector `Z`. -/
@[simp, grind =]
lemma pathPenalty_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.pathPenalty Z = ∑ j : Fin N,
      if hj : j.1 + 1 < N then
        if h1 : decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j then
          if h2 : decodeStageChoice P.bitWidth P.cLeng Z ⟨j.1 + 1, hj⟩ <
              P.graph.choices ⟨j.1 + 1, hj⟩ then
            P.edgePenaltyCost j hj ⟨_, h1⟩ ⟨_, h2⟩
          else 0
        else 0
      else 0 :=
  rfl

/-- Exactness condition for component costs: valid component indices `< P.graph.choices j` carry
zero cost while dummy indices `≥ P.graph.choices j` carry strictly positive cost. -/
@[expose]
def HasExactCompPenalty (P : MultiStageProgram N) : Prop :=
  ∀ (j : Fin N) (y : Fin (2 ^ P.bitWidth j)),
    (y.1 < P.graph.choices j → P.compPenaltyCost j y = 0) ∧
      (P.graph.choices j ≤ y.1 → 0 < P.compPenaltyCost j y)

/-- Definitional equality for `MultiStageProgram.HasExactCompPenalty`. -/
lemma hasExactCompPenalty_def (P : MultiStageProgram N) :
    P.HasExactCompPenalty = (∀ (j : Fin N) (y : Fin (2 ^ P.bitWidth j)),
      (y.1 < P.graph.choices j → P.compPenaltyCost j y = 0) ∧
        (P.graph.choices j ≤ y.1 → 0 < P.compPenaltyCost j y)) :=
  rfl

/-- Characterization of `MultiStageProgram.HasExactCompPenalty`. -/
@[grind =]
lemma hasExactCompPenalty_iff (P : MultiStageProgram N) :
    P.HasExactCompPenalty ↔ ∀ (j : Fin N) (y : Fin (2 ^ P.bitWidth j)),
      (y.1 < P.graph.choices j → P.compPenaltyCost j y = 0) ∧
        (P.graph.choices j ≤ y.1 → 0 < P.compPenaltyCost j y) := by
  rw [P.hasExactCompPenalty_def]

/-- Exactness condition for edge costs: active links (`true`) carry zero cost while deactivated
links (`false`) carry strictly positive cost. -/
@[expose]
def HasExactPathPenalty (P : MultiStageProgram N) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (P.graph.choices j))
    (k : Fin (P.graph.choices ⟨j.1 + 1, hj⟩)),
    (P.graph.link j hj i k = true → P.edgePenaltyCost j hj i k = 0) ∧
      (P.graph.link j hj i k = false → 0 < P.edgePenaltyCost j hj i k)

/-- Definitional equality for `MultiStageProgram.HasExactPathPenalty`. -/
lemma hasExactPathPenalty_def (P : MultiStageProgram N) :
    P.HasExactPathPenalty = (∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (P.graph.choices j))
      (k : Fin (P.graph.choices ⟨j.1 + 1, hj⟩)),
      (P.graph.link j hj i k = true → P.edgePenaltyCost j hj i k = 0) ∧
        (P.graph.link j hj i k = false → 0 < P.edgePenaltyCost j hj i k)) :=
  rfl

/-- Characterization of `MultiStageProgram.HasExactPathPenalty`. -/
@[grind =]
lemma hasExactPathPenalty_iff (P : MultiStageProgram N) :
    P.HasExactPathPenalty ↔ ∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (P.graph.choices j))
      (k : Fin (P.graph.choices ⟨j.1 + 1, hj⟩)),
      (P.graph.link j hj i k = true → P.edgePenaltyCost j hj i k = 0) ∧
        (P.graph.link j hj i k = false → 0 < P.edgePenaltyCost j hj i k) := by
  rw [P.hasExactPathPenalty_def]

/-- Graph-path feasibility of `Z`: every stage decodes to a valid component index and adjacent
decoded components form a feasible path in `P.graph`. -/
@[expose]
def IsGraphPathFeasible (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : Prop :=
  ∃ h : InStageRange P.graph P.bitWidth P.cLeng Z,
    P.graph.IsFeasiblePath (fun j ↦ ⟨decodeStageChoice P.bitWidth P.cLeng Z j, h j⟩)

/-- Definitional equality for `MultiStageProgram.IsGraphPathFeasible`. -/
lemma isGraphPathFeasible_def (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.IsGraphPathFeasible Z = (∃ h : InStageRange P.graph P.bitWidth P.cLeng Z,
      P.graph.IsFeasiblePath (fun j ↦ ⟨decodeStageChoice P.bitWidth P.cLeng Z j, h j⟩)) :=
  rfl

/-- Characterization of `MultiStageProgram.IsGraphPathFeasible`. -/
@[grind =]
lemma isGraphPathFeasible_iff (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.IsGraphPathFeasible Z ↔ ∃ h : InStageRange P.graph P.bitWidth P.cLeng Z,
      P.graph.IsFeasiblePath (fun j ↦ ⟨decodeStageChoice P.bitWidth P.cLeng Z j, h j⟩) := by
  rw [P.isGraphPathFeasible_def Z]

private lemma compPenaltyCost_nonneg {P : MultiStageProgram N} (hP : P.HasExactCompPenalty)
    (j : Fin N) (y : Fin (2 ^ P.bitWidth j)) : 0 ≤ P.compPenaltyCost j y := by
  rcases lt_or_ge y.1 (P.graph.choices j) with hlt | hge
  · rw [((hasExactCompPenalty_iff P).mp hP j y).1 hlt]
  · exact (((hasExactCompPenalty_iff P).mp hP j y).2 hge).le

private lemma edgePenaltyCost_nonneg {P : MultiStageProgram N} (hP : P.HasExactPathPenalty)
    (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (P.graph.choices j))
    (k : Fin (P.graph.choices ⟨j.1 + 1, hj⟩)) : 0 ≤ P.edgePenaltyCost j hj i k := by
  cases hlink : P.graph.link j hj i k
  · exact (((hasExactPathPenalty_iff P).mp hP j hj i k).2 hlink).le
  · rw [((hasExactPathPenalty_iff P).mp hP j hj i k).1 hlink]

private lemma pathPenaltyTerm_nonneg {P : MultiStageProgram N} (hP : P.HasExactPathPenalty)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) (j : Fin N) :
    0 ≤ if hj : j.1 + 1 < N then
      if h1 : decodeStageChoice P.bitWidth P.cLeng Z j < P.graph.choices j then
        if h2 : decodeStageChoice P.bitWidth P.cLeng Z ⟨j.1 + 1, hj⟩ <
            P.graph.choices ⟨j.1 + 1, hj⟩ then
          P.edgePenaltyCost j hj ⟨_, h1⟩ ⟨_, h2⟩
        else 0
      else 0
    else 0 := by
  split_ifs
  · exact edgePenaltyCost_nonneg hP _ _ _ _
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- Under `HasExactCompPenalty`, the component penalty `P₁(Z)` is nonnegative. -/
theorem compPenalty_nonneg {P : MultiStageProgram N} (hP : P.HasExactCompPenalty)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    0 ≤ P.compPenalty Z := by
  rw [compPenalty_apply]
  exact Finset.sum_nonneg fun j _ ↦ compPenaltyCost_nonneg hP j _

/-- Under `HasExactCompPenalty`, `P₁(Z) = 0` if and only if all decoded stage choices fall within
valid component range (`InStageRange`). -/
theorem compPenalty_eq_zero_iff_inStageRange {P : MultiStageProgram N}
    (hP : P.HasExactCompPenalty) (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.compPenalty Z = 0 ↔ InStageRange P.graph P.bitWidth P.cLeng Z := by
  rw [compPenalty_apply, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ compPenaltyCost_nonneg hP j _,
    inStageRange_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ((hasExactCompPenalty_iff P).mp hP j _).1 (h j)⟩
  by_contra hnot
  have hge : P.graph.choices j ≤ decodeStageChoice P.bitWidth P.cLeng Z j := Nat.le_of_not_lt hnot
  have hpos := ((hasExactCompPenalty_iff P).mp hP j
    ⟨decodeStageChoice P.bitWidth P.cLeng Z j, decodeStageChoice_lt _ _ Z j⟩).2 hge
  exact hpos.ne' (h j (Finset.mem_univ j))

/-- Under `HasExactPathPenalty`, the path penalty `P₂(Z)` is nonnegative. -/
theorem pathPenalty_nonneg {P : MultiStageProgram N} (hP : P.HasExactPathPenalty)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    0 ≤ P.pathPenalty Z := by
  rw [pathPenalty_apply]
  exact Finset.sum_nonneg fun j _ ↦ pathPenaltyTerm_nonneg hP Z j

/-- When the underlying graph `P.graph` is fully connected and `HasExactPathPenalty` holds, the
path penalty `P₂(Z)` vanishes identically for every binary vector `Z`. -/
theorem pathPenalty_eq_zero_of_isFullyConnected {P : MultiStageProgram N}
    (hP : P.HasExactPathPenalty) (hconn : P.graph.IsFullyConnected)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.pathPenalty Z = 0 := by
  rw [pathPenalty_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj h1 h2
  · exact ((hasExactPathPenalty_iff P).mp hP j hj ⟨_, h1⟩ ⟨_, h2⟩).1
      ((MultiStageGraph.isFullyConnected_iff P.graph).mp hconn j hj ⟨_, h1⟩ ⟨_, h2⟩)
  · rfl
  · rfl
  · rfl

/-- A binary string `Z` encodes a feasible graph path if and only if both structural penalties
vanish (`P₁(Z) = 0 ∧ P₂(Z) = 0`). -/
theorem isGraphPathFeasible_iff_comp_path_zero {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.IsGraphPathFeasible Z ↔ P.compPenalty Z = 0 ∧ P.pathPenalty Z = 0 := by
  rw [isGraphPathFeasible_iff]
  constructor
  · rintro ⟨hin, hfeas⟩
    refine ⟨(compPenalty_eq_zero_iff_inStageRange hcomp Z).mpr hin, ?_⟩
    rw [pathPenalty_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj h1 h2
    · exact ((hasExactPathPenalty_iff P).mp hpath j hj ⟨_, h1⟩ ⟨_, h2⟩).1
        ((MultiStageGraph.isFeasiblePath_iff P.graph _).mp hfeas j hj)
    · rfl
    · rfl
    · rfl
  · rintro ⟨hc, hp⟩
    have hin : InStageRange P.graph P.bitWidth P.cLeng Z :=
      (compPenalty_eq_zero_iff_inStageRange hcomp Z).mp hc
    refine ⟨hin, (MultiStageGraph.isFeasiblePath_iff P.graph _).mpr fun j hj ↦ ?_⟩
    rw [pathPenalty_apply,
      Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ pathPenaltyTerm_nonneg hpath Z j'] at hp
    have hterm := hp j (Finset.mem_univ j)
    simp only [hj, hin j, hin ⟨j.1 + 1, hj⟩, ↓reduceDIte] at hterm
    cases hlink : P.graph.link j hj ⟨_, hin j⟩ ⟨_, hin ⟨j.1 + 1, hj⟩⟩
    · exact absurd hterm (((hasExactPathPenalty_iff P).mp hpath j hj _ _).2 hlink).ne'
    · rfl

end StructuralPenalties

/-! ### Local and global constraint penalties `P_L(Z)`, `P_G(Z)` -/

section ConstraintPenalties

variable {N : ℕ}

/-- Local constraint penalty `P_L(Z) = ∑_{j, k, i} γ y_{jk}(Z) max(0, g_{jk}^i(Z))^2`. -/
@[expose]
noncomputable def localPenalty (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin (P.graph.choices j), ∑ i : Fin (P.localCount j k),
    P.gamma * P.activeIndicator Z j k * (max 0 (P.localCon j k i Z)) ^ 2

/-- Definitional unfolding of `MultiStageProgram.localPenalty`. -/
lemma localPenalty_def (P : MultiStageProgram N) :
    P.localPenalty = fun Z ↦
      ∑ j : Fin N, ∑ k : Fin (P.graph.choices j), ∑ i : Fin (P.localCount j k),
        P.gamma * P.activeIndicator Z j k * (max 0 (P.localCon j k i Z)) ^ 2 :=
  rfl

/-- Evaluation of `MultiStageProgram.localPenalty` at `Z`. -/
@[simp, grind =]
lemma localPenalty_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.localPenalty Z =
      ∑ j : Fin N, ∑ k : Fin (P.graph.choices j), ∑ i : Fin (P.localCount j k),
        P.gamma * P.activeIndicator Z j k * (max 0 (P.localCon j k i Z)) ^ 2 :=
  rfl

/-- Global constraint penalty `P_G(Z) = ∑_i γ max(0, G^i(Z))^2`. -/
@[expose]
noncomputable def globalPenalty (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  ∑ i : Fin P.globalCount, P.gamma * (max 0 (P.globalCon i Z)) ^ 2

/-- Definitional unfolding of `MultiStageProgram.globalPenalty`. -/
lemma globalPenalty_def (P : MultiStageProgram N) :
    P.globalPenalty = fun Z ↦
      ∑ i : Fin P.globalCount, P.gamma * (max 0 (P.globalCon i Z)) ^ 2 :=
  rfl

/-- Evaluation of `MultiStageProgram.globalPenalty` at `Z`. -/
@[simp, grind =]
lemma globalPenalty_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.globalPenalty Z = ∑ i : Fin P.globalCount, P.gamma * (max 0 (P.globalCon i Z)) ^ 2 :=
  rfl

/-- Whenever `0 ≤ P.gamma`, the local constraint penalty `P_L(Z)` is nonnegative. -/
theorem localPenalty_nonneg {P : MultiStageProgram N} (hγ : 0 ≤ P.gamma)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    0 ≤ P.localPenalty Z := by
  rw [localPenalty_apply]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (mul_nonneg hγ (P.activeIndicator_nonneg Z j k)) (sq_nonneg _)

/-- Whenever `0 ≤ P.gamma`, the global constraint penalty `P_G(Z)` is nonnegative. -/
theorem globalPenalty_nonneg {P : MultiStageProgram N} (hγ : 0 ≤ P.gamma)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    0 ≤ P.globalPenalty Z := by
  rw [globalPenalty_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hγ (sq_nonneg _)

private lemma localPenalty_eq_zero_of_feasible (P : MultiStageProgram N)
    {Z : Fin (sLeng P.bitWidth P.cLeng) → Bool}
    (hZ : ∀ (j : Fin N) (k : Fin (P.graph.choices j)) (i : Fin (P.localCount j k)),
      P.activeIndicator Z j k = 1 → P.localCon j k i Z ≤ 0) :
    P.localPenalty Z = 0 := by
  rw [localPenalty_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun i _ ↦ ?_
  rcases (UnitCommitment.isBinaryVec_iff _).mp (P.isBinaryVec_activeIndicator Z j) k with
    h0 | h1
  · rw [h0, mul_zero, zero_mul]
  · have hle := hZ j k i h1
    rw [h1, mul_one, max_eq_left hle]
    ring

private lemma globalPenalty_eq_zero_of_feasible (P : MultiStageProgram N)
    {Z : Fin (sLeng P.bitWidth P.cLeng) → Bool}
    (hZ : ∀ i : Fin P.globalCount, P.globalCon i Z ≤ 0) :
    P.globalPenalty Z = 0 := by
  rw [globalPenalty_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [max_eq_left (hZ i)]

/-- For `0 < P.gamma`, `P_L(Z) = 0` if and only if every active component satisfies all of its
local constraints `g_{jk}^i(Z) ≤ 0`. -/
theorem localPenalty_eq_zero_iff {P : MultiStageProgram N} (hγ : 0 < P.gamma)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.localPenalty Z = 0 ↔
      ∀ (j : Fin N) (k : Fin (P.graph.choices j)) (i : Fin (P.localCount j k)),
        P.activeIndicator Z j k = 1 → P.localCon j k i Z ≤ 0 := by
  constructor
  · intro h j k i hact
    rw [localPenalty_apply] at h
    have hnonneg₁ : ∀ j' ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ∑ k' : Fin (P.graph.choices j'), ∑ i' : Fin (P.localCount j' k'),
          P.gamma * P.activeIndicator Z j' k' * (max 0 (P.localCon j' k' i' Z)) ^ 2 :=
      fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦
        mul_nonneg (mul_nonneg hγ.le (P.activeIndicator_nonneg Z j' k')) (sq_nonneg _)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg₁).mp h j (Finset.mem_univ j)
    have hnonneg₂ : ∀ k' ∈ (Finset.univ : Finset (Fin (P.graph.choices j))),
        0 ≤ ∑ i' : Fin (P.localCount j k'),
          P.gamma * P.activeIndicator Z j k' * (max 0 (P.localCon j k' i' Z)) ^ 2 :=
      fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦
        mul_nonneg (mul_nonneg hγ.le (P.activeIndicator_nonneg Z j k')) (sq_nonneg _)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg₂).mp hj0 k (Finset.mem_univ k)
    have hnonneg₃ : ∀ i' ∈ (Finset.univ : Finset (Fin (P.localCount j k))),
        0 ≤ P.gamma * P.activeIndicator Z j k * (max 0 (P.localCon j k i' Z)) ^ 2 :=
      fun i' _ ↦ mul_nonneg (mul_nonneg hγ.le (P.activeIndicator_nonneg Z j k)) (sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg₃).mp hk0 i (Finset.mem_univ i)
    rw [hact, mul_one, mul_eq_zero, sq_eq_zero_iff] at hi0
    rcases hi0 with hγ0 | hmax0
    · exact absurd hγ0 hγ.ne'
    · exact max_eq_left_iff.mp hmax0
  · exact localPenalty_eq_zero_of_feasible P

/-- For `0 < P.gamma`, `P_G(Z) = 0` if and only if every global constraint satisfies
`G^i(Z) ≤ 0`. -/
theorem globalPenalty_eq_zero_iff {P : MultiStageProgram N} (hγ : 0 < P.gamma)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.globalPenalty Z = 0 ↔ ∀ i : Fin P.globalCount, P.globalCon i Z ≤ 0 := by
  constructor
  · intro h i
    rw [globalPenalty_apply] at h
    have hnonneg : ∀ i' ∈ (Finset.univ : Finset (Fin P.globalCount)),
        0 ≤ P.gamma * (max 0 (P.globalCon i' Z)) ^ 2 :=
      fun i' _ ↦ mul_nonneg hγ.le (sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    rw [mul_eq_zero, sq_eq_zero_iff] at hi0
    rcases hi0 with hγ0 | hmax0
    · exact absurd hγ0 hγ.ne'
    · exact max_eq_left_iff.mp hmax0
  · exact globalPenalty_eq_zero_of_feasible P

end ConstraintPenalties

/-! ### Composite objective `V(Z)`, `Evaluate Sample`, and exact equivalence theorems -/

section CompositeObjective

variable {N : ℕ}

/-- Sign-adjusted objective function: `-P.obj Z` when `P.isMax = true`, and `P.obj Z`
otherwise. -/
@[expose]
noncomputable def signedObj (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  if P.isMax then -P.obj Z else P.obj Z

/-- Definitional unfolding of `MultiStageProgram.signedObj`. -/
lemma signedObj_def (P : MultiStageProgram N) :
    P.signedObj = fun Z ↦ if P.isMax then -P.obj Z else P.obj Z :=
  rfl

/-- Evaluation of `MultiStageProgram.signedObj` at `Z`. -/
@[simp, grind =]
lemma signedObj_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.signedObj Z = if P.isMax then -P.obj Z else P.obj Z :=
  rfl

/-- Composite penalized objective `V(Z) = F_signed(Z) + P₁(Z) + P₂(Z) + P_L(Z) + P_G(Z)`. -/
@[expose]
noncomputable def compositeObj (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  P.signedObj Z + P.compPenalty Z + P.pathPenalty Z + P.localPenalty Z + P.globalPenalty Z

/-- Definitional unfolding of `MultiStageProgram.compositeObj`. -/
lemma compositeObj_def (P : MultiStageProgram N) :
    P.compositeObj = fun Z ↦
      P.signedObj Z + P.compPenalty Z + P.pathPenalty Z + P.localPenalty Z + P.globalPenalty Z :=
  rfl

/-- Evaluation of `MultiStageProgram.compositeObj` at `Z`. -/
@[simp, grind =]
lemma compositeObj_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.compositeObj Z =
      P.signedObj Z + P.compPenalty Z + P.pathPenalty Z + P.localPenalty Z + P.globalPenalty Z :=
  rfl

/-- Conditional `Evaluate Sample` objective: evaluates `P.signedObj Z + P.localPenalty Z +
P.globalPenalty Z` (`evaluate myfunc` under sign `f_max`) only when `P₁(Z) = 0` and `P₂(Z) = 0`,
returning `P₁(Z) + P₂(Z)` on structurally invalid samples. -/
@[expose]
noncomputable def evalSampleObj (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : ℝ :=
  (by
    classical
    exact if P.compPenalty Z = 0 ∧ P.pathPenalty Z = 0 then
      P.signedObj Z + P.localPenalty Z + P.globalPenalty Z
    else 0) +
    P.compPenalty Z + P.pathPenalty Z

/-- Definitional unfolding of `MultiStageProgram.evalSampleObj`. -/
lemma evalSampleObj_def (P : MultiStageProgram N) :
    P.evalSampleObj = fun Z ↦
      (by
        classical
        exact if P.compPenalty Z = 0 ∧ P.pathPenalty Z = 0 then
          P.signedObj Z + P.localPenalty Z + P.globalPenalty Z
        else 0) +
        P.compPenalty Z + P.pathPenalty Z :=
  rfl

/-- Evaluation of `MultiStageProgram.evalSampleObj` at `Z`. -/
@[simp, grind =]
lemma evalSampleObj_apply (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.evalSampleObj Z =
      (by
        classical
        exact if P.compPenalty Z = 0 ∧ P.pathPenalty Z = 0 then
          P.signedObj Z + P.localPenalty Z + P.globalPenalty Z
        else 0) +
        P.compPenalty Z + P.pathPenalty Z :=
  rfl

/-- Full program feasibility of a binary vector `Z`: valid feasible graph path together with
satisfaction of all active local constraints and all global constraints. -/
@[expose]
def IsFeasible (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) : Prop :=
  P.IsGraphPathFeasible Z ∧
    (∀ (j : Fin N) (k : Fin (P.graph.choices j)) (i : Fin (P.localCount j k)),
      P.activeIndicator Z j k = 1 → P.localCon j k i Z ≤ 0) ∧
    (∀ i : Fin P.globalCount, P.globalCon i Z ≤ 0)

/-- Definitional equality for `MultiStageProgram.IsFeasible`. -/
lemma isFeasible_def (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.IsFeasible Z = (P.IsGraphPathFeasible Z ∧
      (∀ (j : Fin N) (k : Fin (P.graph.choices j)) (i : Fin (P.localCount j k)),
        P.activeIndicator Z j k = 1 → P.localCon j k i Z ≤ 0) ∧
      (∀ i : Fin P.globalCount, P.globalCon i Z ≤ 0)) :=
  rfl

/-- Characterization of `MultiStageProgram.IsFeasible`. -/
@[grind =]
lemma isFeasible_iff (P : MultiStageProgram N)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.IsFeasible Z ↔ P.IsGraphPathFeasible Z ∧
      (∀ (j : Fin N) (k : Fin (P.graph.choices j)) (i : Fin (P.localCount j k)),
        P.activeIndicator Z j k = 1 → P.localCon j k i Z ≤ 0) ∧
      (∀ i : Fin P.globalCount, P.globalCon i Z ≤ 0) := by
  rw [P.isFeasible_def Z]

/-- Under exact structural penalties and nonnegative `gamma`, the composite penalty function
`V(Z)` minorizes the sign-adjusted objective `P.signedObj Z`. -/
theorem signedObj_le_compositeObj {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty) (hγ : 0 ≤ P.gamma)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.signedObj Z ≤ P.compositeObj Z := by
  have hc := compPenalty_nonneg hcomp Z
  have hp := pathPenalty_nonneg hpath Z
  have hl := localPenalty_nonneg hγ Z
  have hg := globalPenalty_nonneg hγ Z
  rw [compositeObj_apply]
  linarith

/-- On every feasible binary vector `Z`, the composite penalty function `V(Z)` equals
`P.signedObj Z`. -/
theorem compositeObj_eq_signedObj_of_isFeasible {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty)
    {Z : Fin (sLeng P.bitWidth P.cLeng) → Bool} (hZ : P.IsFeasible Z) :
    P.compositeObj Z = P.signedObj Z := by
  rw [isFeasible_iff] at hZ
  have ⟨hc, hp⟩ := (isGraphPathFeasible_iff_comp_path_zero hcomp hpath Z).mp hZ.1
  have hl := localPenalty_eq_zero_of_feasible P hZ.2.1
  have hg := globalPenalty_eq_zero_of_feasible P hZ.2.2
  rw [compositeObj_apply, hc, hp, hl, hg]
  ring

/-- Under exact structural penalties and strictly positive `gamma`, `V(Z) = P.signedObj Z` if and
only if `Z` is feasible for `P`. -/
theorem compositeObj_eq_signedObj_iff_isFeasible {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty) (hγ : 0 < P.gamma)
    (Z : Fin (sLeng P.bitWidth P.cLeng) → Bool) :
    P.compositeObj Z = P.signedObj Z ↔ P.IsFeasible Z := by
  refine ⟨fun heq ↦ ?_, fun hZ ↦ compositeObj_eq_signedObj_of_isFeasible hcomp hpath hZ⟩
  rw [compositeObj_apply] at heq
  have hc0 := compPenalty_nonneg hcomp Z
  have hp0 := pathPenalty_nonneg hpath Z
  have hl0 := localPenalty_nonneg hγ.le Z
  have hg0 := globalPenalty_nonneg hγ.le Z
  have hc : P.compPenalty Z = 0 := by linarith
  have hp : P.pathPenalty Z = 0 := by linarith
  have hl : P.localPenalty Z = 0 := by linarith
  have hg : P.globalPenalty Z = 0 := by linarith
  rw [isFeasible_iff]
  exact ⟨(isGraphPathFeasible_iff_comp_path_zero hcomp hpath Z).mpr ⟨hc, hp⟩,
    (localPenalty_eq_zero_iff hγ Z).mp hl, (globalPenalty_eq_zero_iff hγ Z).mp hg⟩

/-- On any graph-path-feasible binary vector `Z`, `Evaluate Sample` matches `compositeObj`. -/
theorem evalSampleObj_eq_compositeObj_of_isGraphPathFeasible {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty)
    {Z : Fin (sLeng P.bitWidth P.cLeng) → Bool} (hZ : P.IsGraphPathFeasible Z) :
    P.evalSampleObj Z = P.compositeObj Z := by
  have hcp := (isGraphPathFeasible_iff_comp_path_zero hcomp hpath Z).mp hZ
  classical
  simp only [evalSampleObj_apply, compositeObj_apply, hcp, and_self, ↓reduceIte]
  ring

/-- On any structurally infeasible binary vector `Z` (`P₁(Z) ≠ 0 ∨ P₂(Z) ≠ 0`),
`Evaluate Sample` skips `evaluate myfunc` (both the objective and constraint penalties) and
returns `P₁(Z) + P₂(Z)`. -/
theorem evalSampleObj_eq_structural_of_infeasible {P : MultiStageProgram N}
    {Z : Fin (sLeng P.bitWidth P.cLeng) → Bool}
    (hinfeas : P.compPenalty Z ≠ 0 ∨ P.pathPenalty Z ≠ 0) :
    P.evalSampleObj Z = P.compPenalty Z + P.pathPenalty Z := by
  have hnot : ¬ (P.compPenalty Z = 0 ∧ P.pathPenalty Z = 0) := by
    rintro ⟨hc, hp⟩
    rcases hinfeas with hc' | hp'
    · exact hc' hc
    · exact hp' hp
  classical
  simp only [evalSampleObj_apply, hnot, ↓reduceIte, zero_add]

/-- Existence of a global minimizer of the composite penalty objective `V(Z)` over the finite
binary hypercube `Fin (sLeng P.bitWidth P.cLeng) → Bool`. -/
theorem exists_min_compositeObj (P : MultiStageProgram N) :
    ∃ ZStar : Fin (sLeng P.bitWidth P.cLeng) → Bool,
      ∀ Z : Fin (sLeng P.bitWidth P.cLeng) → Bool, P.compositeObj ZStar ≤ P.compositeObj Z := by
  obtain ⟨ZStar, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ P.compositeObj Finset.univ_nonempty
  exact ⟨ZStar, fun Z ↦ hmin Z (Finset.mem_univ Z)⟩

/-- **Exact Penalty Threshold Theorem**: given a feasible reference `ZStar`, a global lower bound
`F_min` on `P.signedObj`, and an infeasibility penalty threshold `δ > P.signedObj ZStar - F_min`
at `Z`, any binary vector `Z` with `P.compositeObj Z ≤ P.compositeObj ZStar` is itself feasible
and improves `P.signedObj` (`P.signedObj Z ≤ P.signedObj ZStar`). -/
theorem isFeasible_of_compositeObj_le {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty)
    {ZStar Z : Fin (sLeng P.bitWidth P.cLeng) → Bool} {F_min δ : ℝ}
    (hStar : P.IsFeasible ZStar)
    (hF_min : ∀ Z', F_min ≤ P.signedObj Z')
    (hgap : ¬ P.IsFeasible Z →
      δ ≤ P.compPenalty Z + P.pathPenalty Z + P.localPenalty Z + P.globalPenalty Z)
    (hδ : P.signedObj ZStar - F_min < δ)
    (hle : P.compositeObj Z ≤ P.compositeObj ZStar) :
    P.IsFeasible Z ∧ P.signedObj Z ≤ P.signedObj ZStar := by
  have hStar_eq : P.compositeObj ZStar = P.signedObj ZStar :=
    compositeObj_eq_signedObj_of_isFeasible hcomp hpath hStar
  have hfeas : P.IsFeasible Z := by
    by_contra hinfeas
    have hpen := hgap hinfeas
    have hlow := hF_min Z
    rw [compositeObj_apply] at hle
    linarith
  have hZ_eq : P.compositeObj Z = P.signedObj Z :=
    compositeObj_eq_signedObj_of_isFeasible hcomp hpath hfeas
  exact ⟨hfeas, by linarith⟩

/-- **Conditional-Evaluation Dominance (`Evaluate Sample`)**: when `Z` violates structural
feasibility (`P₁(Z) ≠ 0 ∨ P₂(Z) ≠ 0`) and `P.signedObj ZStar < P₁(Z) + P₂(Z)` for a feasible
reference `ZStar`, `Evaluate Sample` strictly prefers `ZStar` over `Z`. -/
theorem evalSampleObj_lt_of_structural_infeasible {P : MultiStageProgram N}
    (hcomp : P.HasExactCompPenalty) (hpath : P.HasExactPathPenalty)
    {ZStar Z : Fin (sLeng P.bitWidth P.cLeng) → Bool}
    (hStar : P.IsFeasible ZStar)
    (hinfeas : P.compPenalty Z ≠ 0 ∨ P.pathPenalty Z ≠ 0)
    (hlt : P.signedObj ZStar < P.compPenalty Z + P.pathPenalty Z) :
    P.evalSampleObj ZStar < P.evalSampleObj Z := by
  have hStar_eval : P.evalSampleObj ZStar = P.signedObj ZStar := by
    rw [evalSampleObj_eq_compositeObj_of_isGraphPathFeasible hcomp hpath
        ((isFeasible_iff P ZStar).mp hStar).1,
      compositeObj_eq_signedObj_of_isFeasible hcomp hpath hStar]
  have hZ_eval := evalSampleObj_eq_structural_of_infeasible hinfeas
  linarith

end CompositeObjective

end MultiStageProgram

/-! ### Non-degenerate six-stage concrete instantiation -/

section SixStageSampleProgram

private lemma multiStageGraph_link_congr {N : ℕ} {G₁ G₂ : MultiStageGraph N} (hG : G₁ = G₂)
    (j : Fin N) (hj : j.1 + 1 < N) (i₁ : Fin (G₁.choices j))
    (k₁ : Fin (G₁.choices ⟨j.1 + 1, hj⟩)) (i₂ : Fin (G₂.choices j))
    (k₂ : Fin (G₂.choices ⟨j.1 + 1, hj⟩)) (hi : i₁.1 = i₂.1) (hk : k₁.1 = k₂.1) :
    G₁.link j hj i₁ k₁ = G₂.link j hj i₂ k₂ := by
  subst hG
  obtain rfl : i₁ = i₂ := Fin.ext hi
  obtain rfl : k₁ = k₂ := Fin.ext hk
  rfl

private lemma sixStagePartialGraph_choices_eq (j : Fin 6) :
    sixStagePartialGraph.choices j = sixStageChoices j := by
  rw [sixStagePartialGraph_def, MultiStageGraph.setLink_choices, sixStageFullGraph_def,
    MultiStageGraph.full_choices]

private lemma sixStagePartialGraph_link_eq (j : Fin 6) (hj : j.1 + 1 < 6)
    (i : Fin (sixStagePartialGraph.choices j))
    (k : Fin (sixStagePartialGraph.choices ⟨j.1 + 1, hj⟩)) :
    sixStagePartialGraph.link j hj i k =
      if j = ⟨0, by decide⟩ ∧ i.1 = 0 ∧ k.1 = 0 then false else true := by
  have hi_full : i.1 < sixStageFullGraph.choices j := by
    rw [sixStageFullGraph_def, MultiStageGraph.full_choices, ← sixStagePartialGraph_choices_eq]
    exact i.2
  have hk_full : k.1 < sixStageFullGraph.choices ⟨j.1 + 1, hj⟩ := by
    rw [sixStageFullGraph_def, MultiStageGraph.full_choices, ← sixStagePartialGraph_choices_eq]
    exact k.2
  have h1 : sixStagePartialGraph.link j hj i k =
      (sixStageFullGraph.setLink ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
        false).link j hj ⟨i.1, hi_full⟩ ⟨k.1, hk_full⟩ :=
    multiStageGraph_link_congr sixStagePartialGraph_def j hj i k
      ⟨i.1, hi_full⟩ ⟨k.1, hk_full⟩ rfl rfl
  refine h1.trans (Eq.trans (MultiStageGraph.setLink_link sixStageFullGraph ⟨0, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ false j hj ⟨i.1, hi_full⟩ ⟨k.1, hk_full⟩) ?_)
  split_ifs with h
  · rfl
  · have hi_raw : i.1 < (MultiStageGraph.full sixStageChoices sixStageChoices_pos).choices j := by
      rw [← sixStageFullGraph_def]; exact hi_full
    have hk_raw : k.1 < (MultiStageGraph.full sixStageChoices sixStageChoices_pos).choices
        ⟨j.1 + 1, hj⟩ := by
      rw [← sixStageFullGraph_def]; exact hk_full
    have h2 : sixStageFullGraph.link j hj ⟨i.1, hi_full⟩ ⟨k.1, hk_full⟩ =
        (MultiStageGraph.full sixStageChoices sixStageChoices_pos).link j hj
          ⟨i.1, hi_raw⟩ ⟨k.1, hk_raw⟩ :=
      multiStageGraph_link_congr sixStageFullGraph_def j hj
        ⟨i.1, hi_full⟩ ⟨k.1, hk_full⟩ ⟨i.1, hi_raw⟩ ⟨k.1, hk_raw⟩ rfl rfl
    exact h2.trans (MultiStageGraph.full_link sixStageChoices sixStageChoices_pos j hj
      ⟨i.1, hi_raw⟩ ⟨k.1, hk_raw⟩)

/-- Synthetic non-degenerate `MultiStageProgram 6` instantiated on `sixStagePartialGraph`
(matching the `[4, 3, 3, 4, 2, 3]` dimensions of Figures 1–2 where the manuscript omits data
tables) with component penalty `10` on dummy indices, edge penalty `10` on deactivated links, an
active stage-0 coupling constraint at component `2`, and a global choice-sum capacity
constraint. -/
@[expose]
noncomputable def sixStageSampleProgram : MultiStageProgram 6 where
  graph := sixStagePartialGraph
  bitWidth := fun j ↦ minBitWidth (sixStageChoices j)
  bitWidth_valid j := by
    rw [sixStagePartialGraph_choices_eq]
    exact le_two_pow_minBitWidth (sixStageChoices j)
  cLeng := 0
  obj Z := ∑ j : Fin 6,
    (decodeStageChoice (fun j ↦ minBitWidth (sixStageChoices j)) 0 Z j : ℝ)
  compPenaltyCost j y := if y.1 < sixStagePartialGraph.choices j then 0 else 10
  edgePenaltyCost j hj i k := if sixStagePartialGraph.link j hj i k then 0 else 10
  localCount j k := if j.1 = 0 ∧ k.1 = 2 then 1 else 0
  localCon j k _ Z :=
    if j.1 = 0 ∧ k.1 = 2 then
      1 - (decodeStageChoice (fun j ↦ minBitWidth (sixStageChoices j)) 0 Z ⟨1, by decide⟩ : ℝ)
    else 0
  globalCount := 1
  globalCon _ Z :=
    (∑ j : Fin 6, (decodeStageChoice (fun j ↦ minBitWidth (sixStageChoices j)) 0 Z j : ℝ)) - 4
  gamma := 2
  isMax := false

private lemma sixStage_two_pow_bitWidth (j : Fin 6) :
    2 ^ sixStageSampleProgram.bitWidth j = ![4, 4, 4, 4, 2, 4] j := by
  change 2 ^ minBitWidth (sixStageChoices j) = _
  rw [minBitWidth_def, sixStageChoices_def]
  fin_cases j <;> decide

private lemma sixStage_decode_encode (y : Fin 6 → ℕ)
    (hy : ∀ j : Fin 6, y j < ![4, 4, 4, 4, 2, 4] j) (j : Fin 6) :
    decodeStageChoice sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      (encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng y) j =
      y j := by
  refine decodeStageChoice_encodeStageChoices _ _ y j ?_
  rw [sixStage_two_pow_bitWidth]
  exact hy j

private lemma sixStage_choices_val (j : Fin 6) :
    sixStageSampleProgram.graph.choices j = ![4, 3, 3, 4, 2, 3] j := by
  change sixStagePartialGraph.choices j = _
  rw [sixStagePartialGraph_choices_eq, sixStageChoices_def]

private lemma sixStage_link_eq (j : Fin 6) (hj : j.1 + 1 < 6)
    (i : Fin (sixStageSampleProgram.graph.choices j))
    (k : Fin (sixStageSampleProgram.graph.choices ⟨j.1 + 1, hj⟩)) :
    sixStageSampleProgram.graph.link j hj i k =
      if j = ⟨0, by decide⟩ ∧ i.1 = 0 ∧ k.1 = 0 then false else true := by
  have hi : i.1 < sixStagePartialGraph.choices j := i.2
  have hk : k.1 < sixStagePartialGraph.choices ⟨j.1 + 1, hj⟩ := k.2
  rw [multiStageGraph_link_congr (rfl : sixStageSampleProgram.graph = sixStagePartialGraph)
    j hj i k ⟨i.1, hi⟩ ⟨k.1, hk⟩ rfl rfl]
  exact sixStagePartialGraph_link_eq j hj ⟨i.1, hi⟩ ⟨k.1, hk⟩

private lemma sixStage_hasExactCompPenalty : sixStageSampleProgram.HasExactCompPenalty := by
  rw [MultiStageProgram.hasExactCompPenalty_iff]
  intro j y
  change (y.1 < sixStagePartialGraph.choices j →
      (if y.1 < sixStagePartialGraph.choices j then (0 : ℝ) else 10) = 0) ∧
    (sixStagePartialGraph.choices j ≤ y.1 →
      0 < if y.1 < sixStagePartialGraph.choices j then (0 : ℝ) else 10)
  constructor
  · intro hlt; simp [hlt]
  · intro hge; simp [Nat.not_lt.mpr hge]

private lemma sixStage_hasExactPathPenalty : sixStageSampleProgram.HasExactPathPenalty := by
  rw [MultiStageProgram.hasExactPathPenalty_iff]
  intro j hj i k
  change (sixStagePartialGraph.link j hj i k = true →
      (if sixStagePartialGraph.link j hj i k = true then (0 : ℝ) else 10) = 0) ∧
    (sixStagePartialGraph.link j hj i k = false →
      0 < if sixStagePartialGraph.link j hj i k = true then (0 : ℝ) else 10)
  constructor
  · intro htr; simp [htr]
  · intro hfl; simp [hfl]

private lemma sixStage_choices_le_bw (j : Fin 6) :
    ![4, 3, 3, 4, 2, 3] j ≤ ![4, 4, 4, 4, 2, 4] j := by
  fin_cases j <;> decide

private lemma sixStage_inStageRange_of_lt (y : Fin 6 → ℕ)
    (hy : ∀ j : Fin 6, y j < ![4, 3, 3, 4, 2, 3] j) :
    InStageRange sixStageSampleProgram.graph sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng
      (encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng y) := by
  have hy_bw : ∀ j : Fin 6, y j < ![4, 4, 4, 4, 2, 4] j :=
    fun j ↦ lt_of_lt_of_le (hy j) (sixStage_choices_le_bw j)
  rw [inStageRange_iff]
  intro j
  rw [sixStage_decode_encode y hy_bw, sixStage_choices_val]
  exact hy j

private lemma sixStage_isGraphPathFeasible_of_lt (y : Fin 6 → ℕ)
    (hy : ∀ j : Fin 6, y j < ![4, 3, 3, 4, 2, 3] j) (hne : ¬ (y 0 = 0 ∧ y 1 = 0)) :
    sixStageSampleProgram.IsGraphPathFeasible
      (encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng y) := by
  have hy_bw : ∀ j : Fin 6, y j < ![4, 4, 4, 4, 2, 4] j :=
    fun j ↦ lt_of_lt_of_le (hy j) (sixStage_choices_le_bw j)
  rw [MultiStageProgram.isGraphPathFeasible_iff]
  refine ⟨sixStage_inStageRange_of_lt y hy,
    (MultiStageGraph.isFeasiblePath_iff _ _).mpr fun j hj ↦ ?_⟩
  rw [sixStage_link_eq]
  split_ifs with hbad
  · rcases hbad with ⟨rfl, hi0, hk0⟩
    have h0 : y 0 = 0 := by simpa [sixStage_decode_encode y hy_bw] using hi0
    have h1 : y 1 = 0 := by simpa [sixStage_decode_encode y hy_bw] using hk0
    exact absurd ⟨h0, h1⟩ hne
  · rfl

private lemma sixStage_signedObj_encode (y : Fin 6 → ℕ)
    (hy : ∀ j : Fin 6, y j < ![4, 4, 4, 4, 2, 4] j) :
    sixStageSampleProgram.signedObj
      (encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng y) =
      (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 : ℝ) := by
  rw [MultiStageProgram.signedObj_apply]
  change (if false = true then _ else ∑ j : Fin 6,
    (decodeStageChoice sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      (encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng y) j : ℝ)) = _
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_six, sixStage_decode_encode y hy]

/-- `sixStageSampleProgram` satisfies exact structural penalties (`HasExactCompPenalty` and
`HasExactPathPenalty`), has strictly positive penalty multiplier `gamma = 2`, and cleanly
separates a feasible witness (`![1, 0, 0, 0, 0, 0]`) from four distinct infeasible witnesses
violating link connectivity (`![0, 0, 0, 0, 0, 0]`), component bounds (`![1, 3, 0, 0, 0, 0]`),
local constraints (`![2, 0, 0, 0, 0, 0]`), and the global constraint (`![3, 2, 0, 0, 0, 0]`). -/
theorem sixStageSampleProgram_witness :
    let Zfeas := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      ![1, 0, 0, 0, 0, 0]
    let ZbadLink := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      ![0, 0, 0, 0, 0, 0]
    let ZbadComp := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      ![1, 3, 0, 0, 0, 0]
    let ZbadLocal := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      ![2, 0, 0, 0, 0, 0]
    let ZbadGlobal := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      ![3, 2, 0, 0, 0, 0]
    sixStageSampleProgram.HasExactCompPenalty ∧
      sixStageSampleProgram.HasExactPathPenalty ∧
      0 < sixStageSampleProgram.gamma ∧
      (sixStageSampleProgram.IsFeasible Zfeas ∧
        sixStageSampleProgram.compositeObj Zfeas = 1 ∧
        sixStageSampleProgram.evalSampleObj Zfeas = 1) ∧
      (¬ sixStageSampleProgram.IsGraphPathFeasible ZbadLink ∧
        ¬ sixStageSampleProgram.IsFeasible ZbadLink ∧
        sixStageSampleProgram.compPenalty ZbadLink = 0 ∧
        sixStageSampleProgram.pathPenalty ZbadLink = 10 ∧
        sixStageSampleProgram.evalSampleObj Zfeas < sixStageSampleProgram.evalSampleObj ZbadLink) ∧
      (¬ sixStageSampleProgram.IsGraphPathFeasible ZbadComp ∧
        ¬ sixStageSampleProgram.IsFeasible ZbadComp ∧
        sixStageSampleProgram.compPenalty ZbadComp = 10 ∧
        sixStageSampleProgram.evalSampleObj Zfeas < sixStageSampleProgram.evalSampleObj ZbadComp) ∧
      (sixStageSampleProgram.IsGraphPathFeasible ZbadLocal ∧
        ¬ sixStageSampleProgram.IsFeasible ZbadLocal ∧
        sixStageSampleProgram.localPenalty ZbadLocal = 2 ∧
        sixStageSampleProgram.compositeObj Zfeas < sixStageSampleProgram.compositeObj ZbadLocal) ∧
      (sixStageSampleProgram.IsGraphPathFeasible ZbadGlobal ∧
        ¬ sixStageSampleProgram.IsFeasible ZbadGlobal ∧
        sixStageSampleProgram.globalPenalty ZbadGlobal = 2 ∧
        sixStageSampleProgram.compositeObj Zfeas <
          sixStageSampleProgram.compositeObj ZbadGlobal) := by
  dsimp only
  have hcomp := sixStage_hasExactCompPenalty
  have hpath := sixStage_hasExactPathPenalty
  have hγ : 0 < sixStageSampleProgram.gamma := by change (0 : ℝ) < 2; norm_num
  let yFeas : Fin 6 → ℕ := ![1, 0, 0, 0, 0, 0]
  let yLink : Fin 6 → ℕ := ![0, 0, 0, 0, 0, 0]
  let yComp : Fin 6 → ℕ := ![1, 3, 0, 0, 0, 0]
  let yLocal : Fin 6 → ℕ := ![2, 0, 0, 0, 0, 0]
  let yGlobal : Fin 6 → ℕ := ![3, 2, 0, 0, 0, 0]
  have hyFeas_lt : ∀ j, yFeas j < ![4, 3, 3, 4, 2, 3] j := fun j ↦ by fin_cases j <;> decide
  have hyLink_lt : ∀ j, yLink j < ![4, 3, 3, 4, 2, 3] j := fun j ↦ by fin_cases j <;> decide
  have hyLocal_lt : ∀ j, yLocal j < ![4, 3, 3, 4, 2, 3] j := fun j ↦ by fin_cases j <;> decide
  have hyGlobal_lt : ∀ j, yGlobal j < ![4, 3, 3, 4, 2, 3] j := fun j ↦ by fin_cases j <;> decide
  have hyFeas_bw : ∀ j, yFeas j < ![4, 4, 4, 4, 2, 4] j := fun j ↦ by fin_cases j <;> decide
  have hyLink_bw : ∀ j, yLink j < ![4, 4, 4, 4, 2, 4] j := fun j ↦ by fin_cases j <;> decide
  have hyComp_bw : ∀ j, yComp j < ![4, 4, 4, 4, 2, 4] j := fun j ↦ by fin_cases j <;> decide
  have hyLocal_bw : ∀ j, yLocal j < ![4, 4, 4, 4, 2, 4] j := fun j ↦ by fin_cases j <;> decide
  have hyGlobal_bw : ∀ j, yGlobal j < ![4, 4, 4, 4, 2, 4] j := fun j ↦ by fin_cases j <;> decide
  let Zfeas := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng yFeas
  let ZbadLink :=
    encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng yLink
  let ZbadComp :=
    encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng yComp
  let ZbadLocal :=
    encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng yLocal
  let ZbadGlobal :=
    encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng yGlobal
  have hdecFeas : ∀ j, decodeStageChoice sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng Zfeas j = yFeas j :=
    sixStage_decode_encode yFeas hyFeas_bw
  have hdecLink : ∀ j, decodeStageChoice sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng ZbadLink j = yLink j :=
    sixStage_decode_encode yLink hyLink_bw
  have hdecComp : ∀ j, decodeStageChoice sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng ZbadComp j = yComp j :=
    sixStage_decode_encode yComp hyComp_bw
  have hdecLocal : ∀ j, decodeStageChoice sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng ZbadLocal j = yLocal j :=
    sixStage_decode_encode yLocal hyLocal_bw
  have hdecGlobal : ∀ j, decodeStageChoice sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng ZbadGlobal j = yGlobal j :=
    sixStage_decode_encode yGlobal hyGlobal_bw
  have hZfeas_graph : sixStageSampleProgram.IsGraphPathFeasible Zfeas :=
    sixStage_isGraphPathFeasible_of_lt yFeas hyFeas_lt (by simp [yFeas])
  have hZfeas_feas : sixStageSampleProgram.IsFeasible Zfeas := by
    rw [MultiStageProgram.isFeasible_iff]
    refine ⟨hZfeas_graph, fun j k i hact ↦ ?_, fun i ↦ ?_⟩
    · rw [MultiStageProgram.activeIndicator_eq_one_iff, hdecFeas] at hact
      change (if j.1 = 0 ∧ k.1 = 2 then _ else (0 : ℝ)) ≤ 0
      split_ifs with h02
      · exfalso
        have hjz : j = 0 := Fin.ext h02.1
        subst hjz
        simp [yFeas] at hact
        omega
      · exact le_rfl
    · change (∑ j : Fin 6, (decodeStageChoice sixStageSampleProgram.bitWidth
        sixStageSampleProgram.cLeng Zfeas j : ℝ)) - 4 ≤ 0
      simp only [Fin.sum_univ_six, hdecFeas, yFeas, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  have hZfeas_obj : sixStageSampleProgram.signedObj Zfeas = 1 := by
    rw [sixStage_signedObj_encode yFeas hyFeas_bw]
    simp [yFeas]
  have hZfeas_comp : sixStageSampleProgram.compositeObj Zfeas = 1 := by
    rw [MultiStageProgram.compositeObj_eq_signedObj_of_isFeasible hcomp hpath hZfeas_feas,
      hZfeas_obj]
  have hZfeas_eval : sixStageSampleProgram.evalSampleObj Zfeas = 1 := by
    rw [MultiStageProgram.evalSampleObj_eq_compositeObj_of_isGraphPathFeasible hcomp hpath
        hZfeas_graph,
      hZfeas_comp]
  have hZbadLink_comp : sixStageSampleProgram.compPenalty ZbadLink = 0 :=
    (MultiStageProgram.compPenalty_eq_zero_iff_inStageRange hcomp ZbadLink).mpr
      (sixStage_inStageRange_of_lt yLink hyLink_lt)
  have hZbadLink_path : sixStageSampleProgram.pathPenalty ZbadLink = 10 := by
    rw [MultiStageProgram.pathPenalty_apply, Finset.sum_eq_single (0 : Fin 6)]
    · have h0 : (0 : Fin 6).1 + 1 < 6 := by decide
      have h0a : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng ZbadLink 0 < sixStageSampleProgram.graph.choices 0 := by
        rw [hdecLink, sixStage_choices_val]; norm_num [yLink]
      have h0b : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng ZbadLink ⟨(0 : Fin 6).1 + 1, h0⟩ <
            sixStageSampleProgram.graph.choices ⟨(0 : Fin 6).1 + 1, h0⟩ := by
        rw [hdecLink, sixStage_choices_val]; norm_num [yLink]
      simp only [h0, h0a, h0b, ↓reduceDIte]
      change (if sixStageSampleProgram.graph.link 0 h0 _ _ = true then (0 : ℝ) else 10) = 10
      rw [sixStage_link_eq]
      have h00 : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng ZbadLink 0 = 0 := by rw [hdecLink]; rfl
      have h10 : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng ZbadLink 1 = 0 := by rw [hdecLink]; rfl
      simp [h00, h10]
    · intro j _ hjne
      split_ifs with hj' h1' h2'
      · change (if sixStageSampleProgram.graph.link j hj' _ _ = true then (0 : ℝ) else 10) = 0
        rw [sixStage_link_eq]
        simp [hjne]
      · rfl
      · rfl
      · rfl
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 6)) hmem
  have hZbadLink_not_graph : ¬ sixStageSampleProgram.IsGraphPathFeasible ZbadLink := by
    rw [MultiStageProgram.isGraphPathFeasible_iff_comp_path_zero hcomp hpath]
    intro ⟨_, hp⟩
    linarith
  have hZbadLink_not_feas : ¬ sixStageSampleProgram.IsFeasible ZbadLink :=
    fun hf ↦ hZbadLink_not_graph ((MultiStageProgram.isFeasible_iff _ _).mp hf).1
  have hZbadLink_eval_lt :
      sixStageSampleProgram.evalSampleObj Zfeas < sixStageSampleProgram.evalSampleObj ZbadLink := by
    refine MultiStageProgram.evalSampleObj_lt_of_structural_infeasible hcomp hpath
      hZfeas_feas (Or.inr (by linarith)) ?_
    linarith
  have hZbadComp_val : sixStageSampleProgram.compPenalty ZbadComp = 10 := by
    rw [MultiStageProgram.compPenalty_apply, Fin.sum_univ_six]
    have hc_stage : ∀ j : Fin 6,
        sixStageSampleProgram.compPenaltyCost j
          ⟨decodeStageChoice sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
            ZbadComp j, decodeStageChoice_lt _ _ ZbadComp j⟩ =
          if j = 1 then (10 : ℝ) else 0 := by
      intro j
      change (if decodeStageChoice sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
          ZbadComp j < sixStageSampleProgram.graph.choices j then (0 : ℝ) else 10) = _
      rw [hdecComp, sixStage_choices_val]
      fin_cases j <;> norm_num [yComp]
    simp only [hc_stage]
    norm_num
  have hZbadComp_not_graph : ¬ sixStageSampleProgram.IsGraphPathFeasible ZbadComp := by
    rw [MultiStageProgram.isGraphPathFeasible_iff_comp_path_zero hcomp hpath]
    intro ⟨hc, _⟩
    linarith
  have hZbadComp_not_feas : ¬ sixStageSampleProgram.IsFeasible ZbadComp :=
    fun hf ↦ hZbadComp_not_graph ((MultiStageProgram.isFeasible_iff _ _).mp hf).1
  have hZbadComp_eval_lt :
      sixStageSampleProgram.evalSampleObj Zfeas < sixStageSampleProgram.evalSampleObj ZbadComp := by
    refine MultiStageProgram.evalSampleObj_lt_of_structural_infeasible hcomp hpath
      hZfeas_feas (Or.inl (by linarith)) ?_
    have hpath0 := MultiStageProgram.pathPenalty_nonneg hpath ZbadComp
    linarith
  have hZbadLocal_graph : sixStageSampleProgram.IsGraphPathFeasible ZbadLocal :=
    sixStage_isGraphPathFeasible_of_lt yLocal hyLocal_lt (by simp [yLocal])
  have hZbadLocal_pen : sixStageSampleProgram.localPenalty ZbadLocal = 2 := by
    rw [MultiStageProgram.localPenalty_apply, Fin.sum_univ_six]
    have hstage0 :
        (∑ k : Fin (sixStageSampleProgram.graph.choices 0),
          ∑ i : Fin (sixStageSampleProgram.localCount 0 k),
            sixStageSampleProgram.gamma * sixStageSampleProgram.activeIndicator ZbadLocal 0 k *
              (max 0 (sixStageSampleProgram.localCon 0 k i ZbadLocal)) ^ 2) = 2 := by
      have hsum : ∀ k : Fin (sixStageSampleProgram.graph.choices 0),
          (∑ i : Fin (sixStageSampleProgram.localCount 0 k),
            sixStageSampleProgram.gamma * sixStageSampleProgram.activeIndicator ZbadLocal 0 k *
              (max 0 (sixStageSampleProgram.localCon 0 k i ZbadLocal)) ^ 2) =
            if k.1 = 2 then (2 : ℝ) else 0 := by
        intro k
        by_cases hk2 : k.1 = 2
        · have hcnt : sixStageSampleProgram.localCount 0 k = 1 := by
            change (if (0 : Fin 6).1 = 0 ∧ k.1 = 2 then 1 else 0) = 1
            simp [hk2]
          have hact : sixStageSampleProgram.activeIndicator ZbadLocal 0 k = 1 := by
            rw [MultiStageProgram.activeIndicator_eq_one_iff, hdecLocal]
            simp [yLocal, hk2]
          have hcon : ∀ i : Fin (sixStageSampleProgram.localCount 0 k),
              sixStageSampleProgram.localCon 0 k i ZbadLocal = 1 := by
            intro i
            change (if (0 : Fin 6).1 = 0 ∧ k.1 = 2 then
              1 - (decodeStageChoice sixStageSampleProgram.bitWidth
                sixStageSampleProgram.cLeng ZbadLocal ⟨1, by decide⟩ : ℝ) else 0) = 1
            have hd1 : decodeStageChoice sixStageSampleProgram.bitWidth
                sixStageSampleProgram.cLeng ZbadLocal ⟨1, by decide⟩ = 0 := by
              rw [hdecLocal]; rfl
            split_ifs with h02
            · rw [hd1]; norm_num
            · exact absurd ⟨rfl, hk2⟩ h02
          simp only [hk2, ↓reduceIte]
          have hcard : (Finset.univ : Finset (Fin (sixStageSampleProgram.localCount 0 k))).card =
              1 := by
            rw [Finset.card_univ, Fintype.card_fin, hcnt]
          have hconst : ∀ i : Fin (sixStageSampleProgram.localCount 0 k),
              sixStageSampleProgram.gamma * sixStageSampleProgram.activeIndicator ZbadLocal 0 k *
                (max 0 (sixStageSampleProgram.localCon 0 k i ZbadLocal)) ^ 2 = 2 := by
            intro i
            rw [hact, hcon i]
            change (2 : ℝ) * 1 * (max 0 1) ^ 2 = 2
            norm_num
          rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, hcard, nsmul_eq_mul]
          norm_num
        · simp only [hk2, ↓reduceIte]
          have hcnt : sixStageSampleProgram.localCount 0 k = 0 := by
            change (if (0 : Fin 6).1 = 0 ∧ k.1 = 2 then 1 else 0) = 0
            simp [hk2]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          exact absurd i.2 (by omega)
      rw [Finset.sum_congr rfl fun k _ ↦ hsum k]
      have h2lt : 2 < sixStageSampleProgram.graph.choices 0 := by
        rw [sixStage_choices_val]; decide
      rw [Finset.sum_eq_single ⟨2, h2lt⟩]
      · simp
      · intro k _ hk_ne
        have hk2 : k.1 ≠ 2 := fun h ↦ hk_ne (Fin.ext h)
        simp [hk2]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨2, h2lt⟩ : Fin (sixStageSampleProgram.graph.choices 0)))
          hmem
    have hstage_pos : ∀ j : Fin 6, j ≠ 0 →
        (∑ k : Fin (sixStageSampleProgram.graph.choices j),
          ∑ i : Fin (sixStageSampleProgram.localCount j k),
            sixStageSampleProgram.gamma * sixStageSampleProgram.activeIndicator ZbadLocal j k *
              (max 0 (sixStageSampleProgram.localCon j k i ZbadLocal)) ^ 2) = 0 := by
      intro j hj0
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      have hj1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hcnt : sixStageSampleProgram.localCount j k = 0 := by
        change (if j.1 = 0 ∧ k.1 = 2 then 1 else 0) = 0
        simp [hj1]
      exact absurd i.2 (by omega)
    rw [hstage0, hstage_pos 1 (by decide), hstage_pos 2 (by decide), hstage_pos 3 (by decide),
      hstage_pos 4 (by decide), hstage_pos 5 (by decide)]
    norm_num
  have hZbadLocal_not_feas : ¬ sixStageSampleProgram.IsFeasible ZbadLocal := by
    intro hf
    have hl := (MultiStageProgram.localPenalty_eq_zero_iff hγ ZbadLocal).mpr
      ((MultiStageProgram.isFeasible_iff _ _).mp hf).2.1
    linarith
  have hZbadLocal_lt :
      sixStageSampleProgram.compositeObj Zfeas < sixStageSampleProgram.compositeObj ZbadLocal := by
    have hcp := (MultiStageProgram.isGraphPathFeasible_iff_comp_path_zero hcomp hpath ZbadLocal).mp
      hZbadLocal_graph
    have hobj : sixStageSampleProgram.signedObj ZbadLocal = 2 := by
      rw [sixStage_signedObj_encode yLocal hyLocal_bw]
      simp [yLocal]
    have hg0 := MultiStageProgram.globalPenalty_nonneg hγ.le ZbadLocal
    rw [hZfeas_comp, MultiStageProgram.compositeObj_apply, hcp.1, hcp.2, hZbadLocal_pen, hobj]
    linarith
  have hZbadGlobal_graph : sixStageSampleProgram.IsGraphPathFeasible ZbadGlobal :=
    sixStage_isGraphPathFeasible_of_lt yGlobal hyGlobal_lt (by simp [yGlobal])
  have hZbadGlobal_pen : sixStageSampleProgram.globalPenalty ZbadGlobal = 2 := by
    rw [MultiStageProgram.globalPenalty_apply]
    change (∑ i : Fin 1,
      sixStageSampleProgram.gamma * (max 0 (sixStageSampleProgram.globalCon i ZbadGlobal)) ^ 2) = 2
    rw [Fin.sum_univ_one]
    have hcon : sixStageSampleProgram.globalCon (0 : Fin 1) ZbadGlobal = 1 := by
      change (∑ j : Fin 6, (decodeStageChoice sixStageSampleProgram.bitWidth
        sixStageSampleProgram.cLeng ZbadGlobal j : ℝ)) - 4 = 1
      simp only [Fin.sum_univ_six, hdecGlobal, yGlobal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
    rw [hcon]
    change (2 : ℝ) * (max 0 1) ^ 2 = 2
    norm_num
  have hZbadGlobal_not_feas : ¬ sixStageSampleProgram.IsFeasible ZbadGlobal := by
    intro hf
    have hg := (MultiStageProgram.globalPenalty_eq_zero_iff hγ ZbadGlobal).mpr
      ((MultiStageProgram.isFeasible_iff _ _).mp hf).2.2
    linarith
  have hZbadGlobal_lt : sixStageSampleProgram.compositeObj Zfeas <
      sixStageSampleProgram.compositeObj ZbadGlobal := by
    have hcp := (MultiStageProgram.isGraphPathFeasible_iff_comp_path_zero hcomp hpath ZbadGlobal).mp
      hZbadGlobal_graph
    have hobj : sixStageSampleProgram.signedObj ZbadGlobal = 5 := by
      rw [sixStage_signedObj_encode yGlobal hyGlobal_bw]
      simp [yGlobal]
      norm_num
    have hl0 := MultiStageProgram.localPenalty_nonneg hγ.le ZbadGlobal
    rw [hZfeas_comp, MultiStageProgram.compositeObj_apply, hcp.1, hcp.2, hZbadGlobal_pen, hobj]
    linarith
  exact ⟨hcomp, hpath, hγ, ⟨hZfeas_feas, hZfeas_comp, hZfeas_eval⟩,
    ⟨hZbadLink_not_graph, hZbadLink_not_feas, hZbadLink_comp, hZbadLink_path, hZbadLink_eval_lt⟩,
    ⟨hZbadComp_not_graph, hZbadComp_not_feas, hZbadComp_val, hZbadComp_eval_lt⟩,
    ⟨hZbadLocal_graph, hZbadLocal_not_feas, hZbadLocal_pen, hZbadLocal_lt⟩,
    ⟨hZbadGlobal_graph, hZbadGlobal_not_feas, hZbadGlobal_pen, hZbadGlobal_lt⟩⟩

/-- On a sample `![0, 0, 2, 2, 1, 2]` violating both link connectivity (`P₂ = 10`) and the global
constraint (`P_G = 18 > 0`), `evalSampleObj` skips `evaluate myfunc` (`signedObj + P_L + P_G`) and
returns `P₁ + P₂ = 10`, strictly differing from `compositeObj`. -/
theorem sixStageSampleProgram_evalSampleObj_skip_witness :
    let Zbad := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng
      ![0, 0, 2, 2, 1, 2]
    sixStageSampleProgram.compPenalty Zbad = 0 ∧
      sixStageSampleProgram.pathPenalty Zbad = 10 ∧
      0 < sixStageSampleProgram.globalPenalty Zbad ∧
      sixStageSampleProgram.evalSampleObj Zbad = 10 ∧
      sixStageSampleProgram.evalSampleObj Zbad ≠ sixStageSampleProgram.compositeObj Zbad := by
  dsimp only
  let y : Fin 6 → ℕ := ![0, 0, 2, 2, 1, 2]
  have hy_lt : ∀ j, y j < ![4, 3, 3, 4, 2, 3] j := fun j ↦ by fin_cases j <;> decide
  have hy_bw : ∀ j, y j < ![4, 4, 4, 4, 2, 4] j := fun j ↦ by fin_cases j <;> decide
  let Zbad := encodeStageChoices sixStageSampleProgram.bitWidth sixStageSampleProgram.cLeng y
  have hdec : ∀ j, decodeStageChoice sixStageSampleProgram.bitWidth
      sixStageSampleProgram.cLeng Zbad j = y j :=
    sixStage_decode_encode y hy_bw
  have hcomp0 : sixStageSampleProgram.compPenalty Zbad = 0 :=
    (MultiStageProgram.compPenalty_eq_zero_iff_inStageRange sixStage_hasExactCompPenalty Zbad).mpr
      (sixStage_inStageRange_of_lt y hy_lt)
  have hpath10 : sixStageSampleProgram.pathPenalty Zbad = 10 := by
    rw [MultiStageProgram.pathPenalty_apply, Finset.sum_eq_single (0 : Fin 6)]
    · have h0 : (0 : Fin 6).1 + 1 < 6 := by decide
      have h0a : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng Zbad 0 < sixStageSampleProgram.graph.choices 0 := by
        rw [hdec, sixStage_choices_val]; norm_num [y]
      have h0b : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng Zbad ⟨(0 : Fin 6).1 + 1, h0⟩ <
            sixStageSampleProgram.graph.choices ⟨(0 : Fin 6).1 + 1, h0⟩ := by
        rw [hdec, sixStage_choices_val]; norm_num [y]
      simp only [h0, h0a, h0b, ↓reduceDIte]
      change (if sixStageSampleProgram.graph.link 0 h0 _ _ = true then (0 : ℝ) else 10) = 10
      rw [sixStage_link_eq]
      have h00 : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng Zbad 0 = 0 := by rw [hdec]; rfl
      have h10 : decodeStageChoice sixStageSampleProgram.bitWidth
          sixStageSampleProgram.cLeng Zbad 1 = 0 := by rw [hdec]; rfl
      simp [h00, h10]
    · intro j _ hjne
      split_ifs with hj' h1' h2'
      · change (if sixStageSampleProgram.graph.link j hj' _ _ = true then (0 : ℝ) else 10) = 0
        rw [sixStage_link_eq]
        simp [hjne]
      · rfl
      · rfl
      · rfl
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 6)) hmem
  have hglobal : 0 < sixStageSampleProgram.globalPenalty Zbad := by
    rw [MultiStageProgram.globalPenalty_apply]
    change 0 < ∑ i : Fin 1,
      sixStageSampleProgram.gamma * (max 0 (sixStageSampleProgram.globalCon i Zbad)) ^ 2
    rw [Fin.sum_univ_one]
    have hcon : sixStageSampleProgram.globalCon (0 : Fin 1) Zbad = 3 := by
      change (∑ j : Fin 6, (decodeStageChoice sixStageSampleProgram.bitWidth
        sixStageSampleProgram.cLeng Zbad j : ℝ)) - 4 = 3
      simp only [Fin.sum_univ_six, hdec, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
    rw [hcon]
    change (0 : ℝ) < 2 * (max 0 3) ^ 2
    norm_num
  have heval : sixStageSampleProgram.evalSampleObj Zbad = 10 := by
    rw [MultiStageProgram.evalSampleObj_eq_structural_of_infeasible (Or.inr (by linarith)),
      hcomp0, hpath10, zero_add]
  have hobj : sixStageSampleProgram.signedObj Zbad = 7 := by
    rw [sixStage_signedObj_encode y hy_bw]
    simp [y]
    norm_num
  have hloc : 0 ≤ sixStageSampleProgram.localPenalty Zbad :=
    MultiStageProgram.localPenalty_nonneg (by change (0 : ℝ) ≤ 2; norm_num) Zbad
  have hcomp_ne : sixStageSampleProgram.evalSampleObj Zbad ≠
      sixStageSampleProgram.compositeObj Zbad := by
    rw [MultiStageProgram.compositeObj_apply, hcomp0, hpath10, hobj, heval]
    linarith
  exact ⟨hcomp0, hpath10, hglobal, heval, hcomp_ne⟩

end SixStageSampleProgram

end Papers.arxiv_2609_10145
