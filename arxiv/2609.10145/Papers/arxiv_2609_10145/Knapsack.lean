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

public import Papers.arxiv_2609_10145.PenaltyFormulation

/-!
# 0–1 Knapsack Test Problem and `Evaluate MyFunc` Penalty Formulation

Lean 4 formalization of Test Case 1 (the 50-item 0–1 knapsack problem with capacity `850`) and the
`Evaluate MyFunc` quadratic-penalty evaluator from Kashif Rashid, *A Robust Binary Nonlinear Solver
for Multi-stage Decisions* (`arXiv:2609.10145`,
`Multistage_framework_v2.tex`).

## Main declarations

- **Binary multi-stage knapsack graph and 1-bit stage encoding**:
  - `Papers.arxiv_2609_10145.knapsackGraph`, `Papers.arxiv_2609_10145.knapsackGraph_def`,
    `Papers.arxiv_2609_10145.knapsackGraph_choices`,
    `Papers.arxiv_2609_10145.isFullyConnected_knapsackGraph`,
    `Papers.arxiv_2609_10145.totalChoices_knapsackGraph`,
    `Papers.arxiv_2609_10145.knapsackBitWidth`, `Papers.arxiv_2609_10145.knapsackBitWidth_def`,
    `Papers.arxiv_2609_10145.bLeng_knapsackBitWidth`,
    `Papers.arxiv_2609_10145.stageSlack_knapsackGraph`,
    `Papers.arxiv_2609_10145.inStageRange_knapsackGraph`,
    `Papers.arxiv_2609_10145.knapsackStageIdx`,
    `Papers.arxiv_2609_10145.decodeStageChoice_knapsackBitWidth`.
- **Knapsack utility, weight, and `Evaluate MyFunc` penalty objective**:
  - `Papers.arxiv_2609_10145.knapsackUtility`, `Papers.arxiv_2609_10145.knapsackUtility_def`,
    `Papers.arxiv_2609_10145.knapsackWeight`, `Papers.arxiv_2609_10145.knapsackWeight_def`,
    `Papers.arxiv_2609_10145.knapsackViolation`,
    `Papers.arxiv_2609_10145.knapsackViolation_def`,
    `Papers.arxiv_2609_10145.knapsackEvalMyFunc`,
    `Papers.arxiv_2609_10145.knapsackEvalMyFunc_def`,
    `Papers.arxiv_2609_10145.knapsackEvalMyFunc_le_utility`,
    `Papers.arxiv_2609_10145.knapsackEvalMyFunc_eq_utility_of_weight_le`,
    `Papers.arxiv_2609_10145.knapsackEvalMyFunc_eq_utility_iff`.
- **Equivalence with `MultiStageProgram` (`f_max = true`) and exact penalty**:
  - `Papers.arxiv_2609_10145.knapsackProgram`, `Papers.arxiv_2609_10145.knapsackProgram_def`,
    `Papers.arxiv_2609_10145.knapsackProgram_hasExactCompPenalty`,
    `Papers.arxiv_2609_10145.knapsackProgram_hasExactPathPenalty`,
    `Papers.arxiv_2609_10145.knapsackProgram_isGraphPathFeasible`,
    `Papers.arxiv_2609_10145.knapsackProgram_isFeasible_iff`,
    `Papers.arxiv_2609_10145.knapsackProgram_compositeObj_eq_neg_evalMyFunc`,
    `Papers.arxiv_2609_10145.knapsack_exact_penalty_of_nat`.
- **50-stage Test Case 1 search space and concrete witness**:
  - `Papers.arxiv_2609_10145.card_knapsack50SearchSpace`,
    `Papers.arxiv_2609_10145.two_pow_fifty_decimal_bounds`,
    `Papers.arxiv_2609_10145.knapsack50Weights`,
    `Papers.arxiv_2609_10145.knapsack50Utilities`,
    `Papers.arxiv_2609_10145.knapsack50OptimalSel`,
    `Papers.arxiv_2609_10145.knapsack50OverCapSel`,
    `Papers.arxiv_2609_10145.knapsack50Witness_properties`,
    `Papers.arxiv_2609_10145.knapsack50OptimalSel_isOptimal`,
    `Papers.arxiv_2609_10145.knapsack50OptimalSel_evalMyFunc_le`.

## Source correspondence

Corresponds to `Multistage_framework_v2.tex`:

- Section *Multi-stage Decision Framework* (line 140) and Subsection *Test Case 1* (lines
  297–317): $N$-stage binary decision formulation ($M = 2$ choices per stage, $2^N$ combinations;
  for $N = 50$, $2^{50} \in (1.1258 \times 10^{15}, 1.1259 \times 10^{15})$ as in Figure 3),
  capacity limit $850$, optimal utility $\hat{F} = 7534$, and minimization lower bound $-7534$
  (Figure 6).
- Section *Algorithm Details — Evaluate MyFunc* (lines 731–744): utility sum $u = B \cdot U$,
  weight sum $w = B \cdot W$, constraint violation $g = \max(0, w - C)$, and penalized objective
  $f = u - \gamma g^2$ maximized under $f_{\max} = \mathrm{true}$.

## Formalization Notes

Because `Multistage_framework_v2.tex` omits the 50-item weight and utility data table of Test
Case 1, `knapsack50Weights` and `knapsack50Utilities` form a synthetic witness matching the
reported dimensions ($N = 50$, $C = 850$, $\hat{F} = 7534$), and `knapsack50OptimalSel_isOptimal`
verifies global optimality of `knapsack50OptimalSel` on this synthetic instance.
-/

public section

namespace Papers.arxiv_2609_10145

/-! ### Binary multi-stage knapsack graph and 1-bit stage encoding -/

section KnapsackGraph

/-- Fully connected `N`-stage decision graph with `M = 2` choices (`0` = omit, `1` = select)
per stage. -/
@[expose]
def knapsackGraph (N : ℕ) : MultiStageGraph N :=
  MultiStageGraph.full (fun _ ↦ 2) (fun _ ↦ by norm_num)

/-- Definitional unfolding of `knapsackGraph`. -/
theorem knapsackGraph_def (N : ℕ) :
    knapsackGraph N = MultiStageGraph.full (fun _ ↦ 2) (fun _ ↦ by norm_num) := rfl

/-- Every stage of `knapsackGraph N` has `2` choices. -/
@[simp, grind =]
theorem knapsackGraph_choices (N : ℕ) (j : Fin N) : (knapsackGraph N).choices j = 2 := rfl

/-- `knapsackGraph N` is fully connected across all adjacent stages. -/
theorem isFullyConnected_knapsackGraph (N : ℕ) : (knapsackGraph N).IsFullyConnected :=
  MultiStageGraph.isFullyConnected_full _ _

/-- The total number of stage-choice combinations in `knapsackGraph N` is `2 ^ N`. -/
theorem totalChoices_knapsackGraph (N : ℕ) : (knapsackGraph N).totalChoices = 2 ^ N := by
  rw [MultiStageGraph.totalChoices_def]
  simp

/-- Uniform 1-bit stage bit-width profile `fun _ ↦ 1` across `N` stages. -/
@[expose]
def knapsackBitWidth (N : ℕ) : Fin N → ℕ := fun _ ↦ 1

/-- Definitional unfolding of `knapsackBitWidth`. -/
theorem knapsackBitWidth_def (N : ℕ) : knapsackBitWidth N = fun _ ↦ 1 := rfl

/-- Pointwise evaluation of `knapsackBitWidth`. -/
@[simp, grind =]
theorem knapsackBitWidth_apply (N : ℕ) (j : Fin N) : knapsackBitWidth N j = 1 := rfl

/-- The concatenated discrete binary length `bLeng (knapsackBitWidth N)` equals `N`. -/
theorem bLeng_knapsackBitWidth (N : ℕ) : bLeng (knapsackBitWidth N) = N := by
  rw [bLeng_def]
  simp

/-- Because `2 = 2 ^ 1`, every stage of `knapsackGraph N` has zero binary encoding slack. -/
@[simp, grind =]
theorem stageSlack_knapsackGraph (N : ℕ) (j : Fin N) :
    stageSlack (knapsackGraph N) (knapsackBitWidth N) j = 0 := by
  rw [stageSlack_def, knapsackBitWidth_apply, knapsackGraph_choices]
  norm_num

/-- Every `N`-bit vector `Z` decodes within `[0, 2)` at every stage of `knapsackGraph N`. -/
theorem inStageRange_knapsackGraph (N : ℕ)
    (Z : Fin (sLeng (knapsackBitWidth N) 0) → Bool) :
    InStageRange (knapsackGraph N) (knapsackBitWidth N) 0 Z := by
  rw [inStageRange_iff]
  intro j
  rw [knapsackGraph_choices]
  have hlt := decodeStageChoice_lt (knapsackBitWidth N) 0 Z j
  rw [knapsackBitWidth_apply] at hlt
  omega

/-- Canonical bit index in `Fin (sLeng (knapsackBitWidth N) 0)` corresponding to stage `j`. -/
@[expose]
def knapsackStageIdx (N : ℕ) (j : Fin N) : Fin (sLeng (knapsackBitWidth N) 0) :=
  ⟨j.1, by rw [sLeng_zero, bLeng_knapsackBitWidth]; exact j.2⟩

/-- At stage `j`, decoding the 1-bit block of `Z` yields `1` if `Z (knapsackStageIdx N j)` is
`true` and `0` otherwise. -/
theorem decodeStageChoice_knapsackBitWidth (N : ℕ)
    (Z : Fin (sLeng (knapsackBitWidth N) 0) → Bool) (j : Fin N) :
    decodeStageChoice (knapsackBitWidth N) 0 Z j =
      if Z (knapsackStageIdx N j) then 1 else 0 := by
  have hoff : stageOffset (knapsackBitWidth N) j = j.1 := by
    rw [stageOffset_def]
    have hsum : (∑ i : Fin N, if i < j then knapsackBitWidth N i else 0) =
        ∑ k ∈ Finset.range N, if k < j.1 then 1 else 0 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ if k < j.1 then 1 else 0) N
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range N).filter (fun k ↦ k < j.1) = Finset.range j.1 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range]
  rw [decodeStageChoice_def, decodeBits_def]
  have h1 : knapsackBitWidth N j = 1 := knapsackBitWidth_apply N j
  rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)]
  · simp only [extractStageBits_apply, add_zero, pow_zero]
    have hlt0 : stageOffset (knapsackBitWidth N) j + 0 < sLeng (knapsackBitWidth N) 0 :=
      stageOffset_add_lt_sLeng (knapsackBitWidth N) 0 j (by simp [knapsackBitWidth_apply])
    have hidx : (⟨stageOffset (knapsackBitWidth N) j, hlt0⟩ :
        Fin (sLeng (knapsackBitWidth N) 0)) = knapsackStageIdx N j := by
      ext
      exact hoff
    rw [hidx]
  · intro b _ hb
    have hb0 : b.1 = 0 := by have := b.2; omega
    exact absurd (Fin.ext hb0) hb

end KnapsackGraph

/-! ### Knapsack utility, weight, and `Evaluate MyFunc` penalty objective -/

section KnapsackObjective

/-- Total utility `u = B · U` of binary selection `B : Fin N → Bool`. -/
@[expose]
noncomputable def knapsackUtility {N : ℕ} (U : Fin N → ℝ) (B : Fin N → Bool) : ℝ :=
  ∑ j : Fin N, if B j then U j else 0

/-- Definitional unfolding of `knapsackUtility`. -/
lemma knapsackUtility_def {N : ℕ} (U : Fin N → ℝ) (B : Fin N → Bool) :
    knapsackUtility U B = ∑ j : Fin N, if B j then U j else 0 := rfl

/-- Total weight `w = B · W` of binary selection `B : Fin N → Bool`. -/
@[expose]
noncomputable def knapsackWeight {N : ℕ} (W : Fin N → ℝ) (B : Fin N → Bool) : ℝ :=
  ∑ j : Fin N, if B j then W j else 0

/-- Definitional unfolding of `knapsackWeight`. -/
lemma knapsackWeight_def {N : ℕ} (W : Fin N → ℝ) (B : Fin N → Bool) :
    knapsackWeight W B = ∑ j : Fin N, if B j then W j else 0 := rfl

/-- Capacity violation `g = max(0, w - C)` of binary selection `B`. -/
@[expose]
noncomputable def knapsackViolation {N : ℕ} (W : Fin N → ℝ) (C : ℝ) (B : Fin N → Bool) : ℝ :=
  max 0 (knapsackWeight W B - C)

/-- Definitional unfolding of `knapsackViolation`. -/
lemma knapsackViolation_def {N : ℕ} (W : Fin N → ℝ) (C : ℝ) (B : Fin N → Bool) :
    knapsackViolation W C B = max 0 (knapsackWeight W B - C) := rfl

/-- Penalized knapsack objective `f = u - γ g^2` from `Evaluate MyFunc` (to be maximized). -/
@[expose]
noncomputable def knapsackEvalMyFunc {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ)
    (B : Fin N → Bool) : ℝ :=
  knapsackUtility U B - γ * (knapsackViolation W C B) ^ 2

/-- Definitional unfolding of `knapsackEvalMyFunc`. -/
lemma knapsackEvalMyFunc_def {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ) (B : Fin N → Bool) :
    knapsackEvalMyFunc U W C γ B =
      knapsackUtility U B - γ * (knapsackViolation W C B) ^ 2 := rfl

/-- For nonnegative penalty multiplier `γ`, `knapsackEvalMyFunc` is bounded above by raw utility
`knapsackUtility U B`. -/
theorem knapsackEvalMyFunc_le_utility {N : ℕ} {U W : Fin N → ℝ} {C γ : ℝ} (hγ : 0 ≤ γ)
    (B : Fin N → Bool) :
    knapsackEvalMyFunc U W C γ B ≤ knapsackUtility U B := by
  rw [knapsackEvalMyFunc_def]
  have hpen : 0 ≤ γ * (knapsackViolation W C B) ^ 2 := mul_nonneg hγ (sq_nonneg _)
  linarith

/-- Whenever `B` satisfies the weight limit `knapsackWeight W B ≤ C`, `knapsackEvalMyFunc`
equals the exact utility `knapsackUtility U B`. -/
theorem knapsackEvalMyFunc_eq_utility_of_weight_le {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ)
    {B : Fin N → Bool} (hw : knapsackWeight W B ≤ C) :
    knapsackEvalMyFunc U W C γ B = knapsackUtility U B := by
  rw [knapsackEvalMyFunc_def, knapsackViolation_def, max_eq_left (sub_nonpos.mpr hw)]
  ring

/-- For `0 < γ`, `knapsackEvalMyFunc U W C γ B = knapsackUtility U B` holds if and only if
`knapsackWeight W B ≤ C`. -/
theorem knapsackEvalMyFunc_eq_utility_iff {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ) (hγ : 0 < γ)
    (B : Fin N → Bool) :
    knapsackEvalMyFunc U W C γ B = knapsackUtility U B ↔ knapsackWeight W B ≤ C := by
  refine ⟨fun heq ↦ ?_, knapsackEvalMyFunc_eq_utility_of_weight_le U W C γ⟩
  rw [knapsackEvalMyFunc_def, knapsackViolation_def] at heq
  have hmul : γ * (max 0 (knapsackWeight W B - C)) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hγ0 | hsq0
  · exact absurd hγ0 hγ.ne'
  · have hmax0 : max 0 (knapsackWeight W B - C) = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_nonpos.mp (max_eq_left_iff.mp hmax0)

end KnapsackObjective

/-! ### Equivalence with `MultiStageProgram` (`f_max = true`) and exact penalty -/

section KnapsackProgramEquiv

/-- `MultiStageProgram N` formulation of the 0–1 knapsack problem with `isMax = true` and a
single global capacity constraint `knapsackWeight W B - C ≤ 0`. -/
@[expose]
noncomputable def knapsackProgram {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ) :
    MultiStageProgram N where
  graph := knapsackGraph N
  bitWidth := knapsackBitWidth N
  bitWidth_valid _ := by norm_num
  cLeng := 0
  obj Z := knapsackUtility U (fun j ↦ Z (knapsackStageIdx N j))
  compPenaltyCost _ _ := 0
  edgePenaltyCost _ _ _ _ := 0
  localCount _ _ := 0
  localCon _ _ _ _ := 0
  globalCount := 1
  globalCon _ Z := knapsackWeight W (fun j ↦ Z (knapsackStageIdx N j)) - C
  gamma := γ
  isMax := true

/-- Definitional unfolding of `knapsackProgram`. -/
lemma knapsackProgram_def {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ) :
    knapsackProgram U W C γ =
      { graph := knapsackGraph N
        bitWidth := knapsackBitWidth N
        bitWidth_valid := fun _ ↦ by norm_num
        cLeng := 0
        obj := fun Z ↦ knapsackUtility U (fun j ↦ Z (knapsackStageIdx N j))
        compPenaltyCost := fun _ _ ↦ 0
        edgePenaltyCost := fun _ _ _ _ ↦ 0
        localCount := fun _ _ ↦ 0
        localCon := fun _ _ _ _ ↦ 0
        globalCount := 1
        globalCon := fun _ Z ↦ knapsackWeight W (fun j ↦ Z (knapsackStageIdx N j)) - C
        gamma := γ
        isMax := true } := rfl

/-- `knapsackProgram` has exact component penalties (all 2-bit states are valid components). -/
theorem knapsackProgram_hasExactCompPenalty {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ) :
    (knapsackProgram U W C γ).HasExactCompPenalty := by
  rw [MultiStageProgram.hasExactCompPenalty_iff]
  intro j y
  refine ⟨fun _ ↦ rfl, fun hge ↦ ?_⟩
  have hy : y.1 < 2 := y.2
  change 2 ≤ y.1 at hge
  omega

/-- `knapsackProgram` has exact path penalties (every adjacent-stage link is active). -/
theorem knapsackProgram_hasExactPathPenalty {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ) :
    (knapsackProgram U W C γ).HasExactPathPenalty := by
  rw [MultiStageProgram.hasExactPathPenalty_iff]
  intro j hj i k
  exact ⟨fun _ ↦ rfl, fun hfl ↦ by cases hfl⟩

/-- Every binary vector `Z` is graph-path-feasible for `knapsackProgram`. -/
theorem knapsackProgram_isGraphPathFeasible {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ)
    (Z : Fin (sLeng (knapsackProgram U W C γ).bitWidth (knapsackProgram U W C γ).cLeng) → Bool) :
    (knapsackProgram U W C γ).IsGraphPathFeasible Z := by
  rw [MultiStageProgram.isGraphPathFeasible_iff]
  exact ⟨inStageRange_knapsackGraph N Z,
    (isFullyConnected_knapsackGraph N).isFeasiblePath _⟩

/-- Feasibility of `Z` in `knapsackProgram U W C γ` is equivalent to the knapsack weight bound
`knapsackWeight W B ≤ C`. -/
theorem knapsackProgram_isFeasible_iff {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ)
    (Z : Fin (sLeng (knapsackProgram U W C γ).bitWidth (knapsackProgram U W C γ).cLeng) → Bool) :
    (knapsackProgram U W C γ).IsFeasible Z ↔
      knapsackWeight W (fun j ↦ Z (knapsackStageIdx N j)) ≤ C := by
  rw [MultiStageProgram.isFeasible_iff]
  refine ⟨fun ⟨_, _, hglob⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have h0 := hglob (0 : Fin 1)
    change knapsackWeight W (fun j ↦ Z (knapsackStageIdx N j)) - C ≤ 0 at h0
    linarith
  · refine ⟨knapsackProgram_isGraphPathFeasible U W C γ Z,
      fun j k i ↦ absurd i.2 (Nat.not_lt_zero _), ?_⟩
    intro i
    change knapsackWeight W (fun j ↦ Z (knapsackStageIdx N j)) - C ≤ 0
    linarith

/-- Under `f_max = true`, the composite penalty minimization objective `V(Z)` of
`knapsackProgram` equals `-knapsackEvalMyFunc U W C γ B`. -/
theorem knapsackProgram_compositeObj_eq_neg_evalMyFunc {N : ℕ} (U W : Fin N → ℝ) (C γ : ℝ)
    (Z : Fin (sLeng (knapsackProgram U W C γ).bitWidth (knapsackProgram U W C γ).cLeng) → Bool) :
    (knapsackProgram U W C γ).compositeObj Z =
      -knapsackEvalMyFunc U W C γ (fun j ↦ Z (knapsackStageIdx N j)) := by
  have hcp := (MultiStageProgram.isGraphPathFeasible_iff_comp_path_zero
    (knapsackProgram_hasExactCompPenalty U W C γ)
    (knapsackProgram_hasExactPathPenalty U W C γ) Z).mp
    (knapsackProgram_isGraphPathFeasible U W C γ Z)
  have hloc : (knapsackProgram U W C γ).localPenalty Z = 0 := by
    rw [MultiStageProgram.localPenalty_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    exact absurd i.2 (Nat.not_lt_zero _)
  have hglob : (knapsackProgram U W C γ).globalPenalty Z =
      γ * (knapsackViolation W C (fun j ↦ Z (knapsackStageIdx N j))) ^ 2 := by
    rw [MultiStageProgram.globalPenalty_apply]
    change (∑ i : Fin 1,
      γ * (max 0 (knapsackWeight W (fun j ↦ Z (knapsackStageIdx N j)) - C)) ^ 2) = _
    rw [Fin.sum_univ_one]
    rfl
  rw [MultiStageProgram.compositeObj_apply, hcp.1, hcp.2, hloc, hglob,
    MultiStageProgram.signedObj_apply, knapsackEvalMyFunc_def]
  change (if true = true then -knapsackUtility U _ else _) + 0 + 0 + 0 + _ = _
  simp only [↓reduceIte]
  ring

/-- **Exact Penalty Theorem for Integer-Valued Knapsack**: when utilities `uNat`, weights `wNat`,
and capacity `cNat` are natural numbers, `Bfeas` satisfies the weight limit, and
`γ > (∑ j, (uNat j : ℝ)) - knapsackUtility U Bfeas`, any binary selection `B` with
`knapsackEvalMyFunc U W C γ Bfeas ≤ knapsackEvalMyFunc U W C γ B` is weight-feasible and achieves
at least the utility of `Bfeas`. -/
theorem knapsack_exact_penalty_of_nat {N : ℕ} (uNat wNat : Fin N → ℕ) (cNat : ℕ) {γ : ℝ}
    {Bfeas B : Fin N → Bool}
    (hfeas : ∑ j : Fin N, (if Bfeas j then wNat j else 0) ≤ cNat)
    (hγ : (∑ j : Fin N, (uNat j : ℝ)) -
      knapsackUtility (fun j ↦ (uNat j : ℝ)) Bfeas < γ)
    (hge : knapsackEvalMyFunc (fun j ↦ (uNat j : ℝ)) (fun j ↦ (wNat j : ℝ)) (cNat : ℝ) γ Bfeas ≤
      knapsackEvalMyFunc (fun j ↦ (uNat j : ℝ)) (fun j ↦ (wNat j : ℝ)) (cNat : ℝ) γ B) :
    knapsackWeight (fun j ↦ (wNat j : ℝ)) B ≤ (cNat : ℝ) ∧
      knapsackUtility (fun j ↦ (uNat j : ℝ)) Bfeas ≤
        knapsackUtility (fun j ↦ (uNat j : ℝ)) B := by
  let U : Fin N → ℝ := fun j ↦ (uNat j : ℝ)
  let W : Fin N → ℝ := fun j ↦ (wNat j : ℝ)
  have hw_feas : knapsackWeight W Bfeas ≤ (cNat : ℝ) := by
    rw [knapsackWeight_def]
    have hcast : ((∑ j : Fin N, if Bfeas j then wNat j else 0 : ℕ) : ℝ) ≤ (cNat : ℝ) := by
      exact_mod_cast hfeas
    simpa [Nat.cast_sum, apply_ite] using hcast
  have heval_feas : knapsackEvalMyFunc U W (cNat : ℝ) γ Bfeas = knapsackUtility U Bfeas :=
    knapsackEvalMyFunc_eq_utility_of_weight_le U W (cNat : ℝ) γ hw_feas
  have hw_nat : ∑ j : Fin N, (if B j then wNat j else 0) ≤ cNat := by
    by_contra hnot
    have hgt : cNat + 1 ≤ ∑ j : Fin N, (if B j then wNat j else 0) := by omega
    have hw_gt : (cNat : ℝ) + 1 ≤ knapsackWeight W B := by
      rw [knapsackWeight_def]
      have hcast : ((cNat + 1 : ℕ) : ℝ) ≤
          ((∑ j : Fin N, if B j then wNat j else 0 : ℕ) : ℝ) := by
        exact_mod_cast hgt
      simpa [Nat.cast_sum, apply_ite] using hcast
    have hviol : 1 ≤ knapsackViolation W (cNat : ℝ) B := by
      rw [knapsackViolation_def]
      exact le_max_of_le_right (by linarith)
    have hsq : 1 ≤ (knapsackViolation W (cNat : ℝ) B) ^ 2 := by nlinarith
    have hu_le : knapsackUtility U B ≤ ∑ j : Fin N, (uNat j : ℝ) := by
      rw [knapsackUtility_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · positivity
    have hγ_pos : 0 < γ := by
      have hu_feas_le : knapsackUtility U Bfeas ≤ ∑ j : Fin N, (uNat j : ℝ) := by
        rw [knapsackUtility_def]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_rfl
        · positivity
      linarith
    have hpen : γ ≤ γ * (knapsackViolation W (cNat : ℝ) B) ^ 2 := by nlinarith
    rw [heval_feas, knapsackEvalMyFunc_def] at hge
    linarith
  have hw_B : knapsackWeight W B ≤ (cNat : ℝ) := by
    rw [knapsackWeight_def]
    have hcast : ((∑ j : Fin N, if B j then wNat j else 0 : ℕ) : ℝ) ≤ (cNat : ℝ) := by
      exact_mod_cast hw_nat
    simpa [Nat.cast_sum, apply_ite] using hcast
  have heval_B : knapsackEvalMyFunc U W (cNat : ℝ) γ B = knapsackUtility U B :=
    knapsackEvalMyFunc_eq_utility_of_weight_le U W (cNat : ℝ) γ hw_B
  rw [heval_feas, heval_B] at hge
  exact ⟨hw_B, hge⟩

end KnapsackProgramEquiv

/-! ### 50-stage Test Case 1 search space and concrete witness -/

section TestCaseOne

/-- For `N = 50` stages with `M = 2` choices per stage, the binary search space has exact
cardinality `2 ^ 50`. -/
theorem card_knapsack50SearchSpace :
    Fintype.card (Fin (bLeng (knapsackBitWidth 50)) → Bool) = 2 ^ 50 := by
  rw [binaryPathSpace_card, bLeng_knapsackBitWidth]

/-- Decimal 5-significant-figure bounds `1.1258e15 < 2 ^ 50 < 1.1259e15` matching Figure 3. -/
theorem two_pow_fifty_decimal_bounds :
    (1.1258e15 : ℝ) < (2 : ℝ) ^ 50 ∧ (2 : ℝ) ^ 50 < 1.1259e15 := by
  norm_num

/-- Synthetic 50-item weights matching Test Case 1 dimensions (`N = 50`, capacity `850`; the
manuscript omits the item table): items `0..24` have weight `34`, items `25..49` have weight
`40`. -/
@[expose]
def knapsack50Weights (j : Fin 50) : ℝ :=
  if j.1 < 25 then 34 else 40

/-- Synthetic 50-item utilities matching Test Case 1 dimensions and optimal value `7534` (the
manuscript omits the item table): item `0` has utility `310`, items `1..24` have utility `301`,
and items `25..49` have utility `300`. -/
@[expose]
def knapsack50Utilities (j : Fin 50) : ℝ :=
  if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300

/-- Feasible 25-item selection (`j < 25`) for the synthetic 50-item knapsack witness achieving
capacity `850` and global maximum utility `7534`. -/
@[expose]
def knapsack50OptimalSel (j : Fin 50) : Bool :=
  decide (j.1 < 25)

/-- Over-capacity 26-item selection (`j < 26`) violating the capacity limit `850`. -/
@[expose]
def knapsack50OverCapSel (j : Fin 50) : Bool :=
  decide (j.1 < 26)

/-- Concrete verification of the synthetic 50-item Test Case 1 witness (`N = 50`, `M = 2`,
capacity `850`, penalty `γ = 10`): `(knapsackGraph 50).totalChoices = 2 ^ 50`,
`knapsack50OptimalSel` uses exact weight `850 ≤ 850` with utility `7534` and composite minimization
objective `-7534`, whereas `knapsack50OverCapSel` exceeds capacity (`890 > 850`) and incurs
strictly worse penalized objective. -/
theorem knapsack50Witness_properties :
    (knapsackGraph 50).totalChoices = 2 ^ 50 ∧
      knapsackWeight knapsack50Weights knapsack50OptimalSel = 850 ∧
      knapsackUtility knapsack50Utilities knapsack50OptimalSel = 7534 ∧
      knapsackEvalMyFunc knapsack50Utilities knapsack50Weights 850 10 knapsack50OptimalSel =
        7534 ∧
      (knapsackProgram knapsack50Utilities knapsack50Weights 850 10).compositeObj
        (fun idx ↦ knapsack50OptimalSel ⟨idx.1, by
          have h := idx.2
          change idx.1 < sLeng (knapsackBitWidth 50) 0 at h
          rw [sLeng_zero, bLeng_knapsackBitWidth] at h
          exact h⟩) = -7534 ∧
      knapsackWeight knapsack50Weights knapsack50OverCapSel = 890 ∧
      knapsackEvalMyFunc knapsack50Utilities knapsack50Weights 850 10 knapsack50OverCapSel <
        knapsackEvalMyFunc knapsack50Utilities knapsack50Weights 850 10 knapsack50OptimalSel := by
  have hw_opt : knapsackWeight knapsack50Weights knapsack50OptimalSel = 850 := by
    rw [knapsackWeight_def]
    have hnat : (∑ j : Fin 50, if j.1 < 25 then (if j.1 < 25 then 34 else 40) else 0) = 850 := by
      decide
    have hcast : ((∑ j : Fin 50,
        if j.1 < 25 then (if j.1 < 25 then 34 else 40) else 0 : ℕ) : ℝ) = (850 : ℝ) := by
      exact_mod_cast hnat
    simpa only [knapsack50Weights, knapsack50OptimalSel, decide_eq_true_eq, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using hcast
  have hu_opt : knapsackUtility knapsack50Utilities knapsack50OptimalSel = 7534 := by
    rw [knapsackUtility_def]
    have hnat : (∑ j : Fin 50,
        if j.1 < 25 then (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300) else 0) =
          7534 := by
      decide
    have hcast : ((∑ j : Fin 50,
        if j.1 < 25 then (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300) else 0 : ℕ) :
        ℝ) = (7534 : ℝ) := by
      exact_mod_cast hnat
    simpa only [knapsack50Utilities, knapsack50OptimalSel, decide_eq_true_eq, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using hcast
  have heval_opt :
      knapsackEvalMyFunc knapsack50Utilities knapsack50Weights 850 10 knapsack50OptimalSel =
        7534 := by
    rw [knapsackEvalMyFunc_eq_utility_of_weight_le _ _ _ _ (by linarith), hu_opt]
  have hcomp_opt :
      (knapsackProgram knapsack50Utilities knapsack50Weights 850 10).compositeObj
        (fun idx ↦ knapsack50OptimalSel ⟨idx.1, by
          have h := idx.2
          change idx.1 < sLeng (knapsackBitWidth 50) 0 at h
          rw [sLeng_zero, bLeng_knapsackBitWidth] at h
          exact h⟩) = -7534 := by
    rw [knapsackProgram_compositeObj_eq_neg_evalMyFunc]
    have hsel : (fun j : Fin 50 ↦
        knapsack50OptimalSel ⟨(knapsackStageIdx 50 j).1, j.2⟩) = knapsack50OptimalSel := by
      funext j
      rfl
    rw [hsel, heval_opt]
  have hw_over : knapsackWeight knapsack50Weights knapsack50OverCapSel = 890 := by
    rw [knapsackWeight_def]
    have hnat : (∑ j : Fin 50, if j.1 < 26 then (if j.1 < 25 then 34 else 40) else 0) = 890 := by
      decide
    have hcast : ((∑ j : Fin 50,
        if j.1 < 26 then (if j.1 < 25 then 34 else 40) else 0 : ℕ) : ℝ) = (890 : ℝ) := by
      exact_mod_cast hnat
    simpa only [knapsack50Weights, knapsack50OverCapSel, decide_eq_true_eq, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using hcast
  have hu_over : knapsackUtility knapsack50Utilities knapsack50OverCapSel = 7834 := by
    rw [knapsackUtility_def]
    have hnat : (∑ j : Fin 50,
        if j.1 < 26 then (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300) else 0) =
          7834 := by
      decide
    have hcast : ((∑ j : Fin 50,
        if j.1 < 26 then (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300) else 0 : ℕ) :
        ℝ) = (7834 : ℝ) := by
      exact_mod_cast hnat
    simpa only [knapsack50Utilities, knapsack50OverCapSel, decide_eq_true_eq, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero] using hcast
  refine ⟨totalChoices_knapsackGraph 50, hw_opt, hu_opt, heval_opt, hcomp_opt, hw_over, ?_⟩
  rw [heval_opt, knapsackEvalMyFunc_def, knapsackViolation_def, hw_over, hu_over]
  norm_num

private lemma knapsack50_nat_bound (B : Fin 50 → Bool) :
    34 * (∑ j : Fin 50, if B j then
        (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300 : ℕ) else 0) ≤
      301 * (∑ j : Fin 50, if B j then (if j.1 < 25 then 34 else 40 : ℕ) else 0) + 306 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  have h0 : 306 = ∑ j : Fin 50, if j.1 = 0 then 306 else 0 := by
    rw [Finset.sum_eq_single (0 : Fin 50)]
    · simp
    · intro j _ hjne
      have hj1 : j.1 ≠ 0 := fun h ↦ hjne (Fin.ext h)
      simp [hj1]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 50)) hmem
  rw [h0, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  cases B j
  · simp
  · simp only [↓reduceIte]
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · by_cases hj25 : j.1 < 25
      · simp [hj0, hj25]
      · simp only [hj0, ↓reduceIte, hj25, add_zero]
        norm_num

private lemma knapsack50_weight_even (B : Fin 50 → Bool) :
    ∃ k : ℕ, knapsackWeight knapsack50Weights B = (2 * k : ℝ) := by
  refine ⟨∑ j : Fin 50, if B j then (if j.1 < 25 then 17 else 20 : ℕ) else 0, ?_⟩
  rw [knapsackWeight_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases B j <;> simp [knapsack50Weights]
  split_ifs <;> norm_num

private lemma knapsack50_bound_real (B : Fin 50 → Bool) :
    34 * knapsackUtility knapsack50Utilities B ≤
      301 * knapsackWeight knapsack50Weights B + 306 := by
  have hnat := knapsack50_nat_bound B
  have hcast : ((34 * (∑ j : Fin 50, if B j then
      (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300 : ℕ) else 0) : ℕ) : ℝ) ≤
      ((301 * (∑ j : Fin 50, if B j then (if j.1 < 25 then 34 else 40 : ℕ) else 0) +
        306 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hu : knapsackUtility knapsack50Utilities B =
      ((∑ j : Fin 50, if B j then
        (if j.1 = 0 then 310 else if j.1 < 25 then 301 else 300 : ℕ) else 0 : ℕ) : ℝ) := by
    rw [knapsackUtility_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases B j <;> simp [knapsack50Utilities]
  have hw : knapsackWeight knapsack50Weights B =
      ((∑ j : Fin 50, if B j then (if j.1 < 25 then 34 else 40 : ℕ) else 0 : ℕ) : ℝ) := by
    rw [knapsackWeight_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases B j <;> simp [knapsack50Weights]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
  rw [← hu, ← hw] at hcast
  exact hcast

/-- Global optimality of `knapsack50OptimalSel` for the synthetic 50-item knapsack instance: every
selection `B` with total weight `≤ 850` has utility at most `7534`. -/
theorem knapsack50OptimalSel_isOptimal (B : Fin 50 → Bool)
    (hw : knapsackWeight knapsack50Weights B ≤ 850) :
    knapsackUtility knapsack50Utilities B ≤ 7534 := by
  have hb := knapsack50_bound_real B
  linarith

/-- Unconditional global optimality of `knapsack50OptimalSel` for `Evaluate MyFunc` on the
synthetic 50-item knapsack instance with capacity `850` and penalty multiplier `γ = 10`: every
selection `B : Fin 50 → Bool` satisfies `knapsackEvalMyFunc ... B ≤ 7534`. -/
theorem knapsack50OptimalSel_evalMyFunc_le (B : Fin 50 → Bool) :
    knapsackEvalMyFunc knapsack50Utilities knapsack50Weights 850 10 B ≤ 7534 := by
  by_cases hw : knapsackWeight knapsack50Weights B ≤ 850
  · rw [knapsackEvalMyFunc_eq_utility_of_weight_le _ _ _ _ hw]
    exact knapsack50OptimalSel_isOptimal B hw
  · have hgt : 850 < knapsackWeight knapsack50Weights B := lt_of_not_ge hw
    obtain ⟨k, hk⟩ := knapsack50_weight_even B
    have hk_gt : 425 < k := by
      by_contra hle
      have hk_le : k ≤ 425 := Nat.le_of_not_lt hle
      have hcast : (2 * k : ℝ) ≤ 850 := by exact_mod_cast (by omega : 2 * k ≤ 850)
      linarith
    have hk_ge : 426 ≤ k := hk_gt
    have hge2 : (2 : ℝ) ≤ knapsackWeight knapsack50Weights B - 850 := by
      have hcast : (852 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (by omega : 852 ≤ 2 * k)
      linarith
    have hviol : knapsackViolation knapsack50Weights 850 B =
        knapsackWeight knapsack50Weights B - 850 := by
      rw [knapsackViolation_def, max_eq_right (by linarith)]
    have hb := knapsack50_bound_real B
    rw [knapsackEvalMyFunc_def, hviol]
    nlinarith

end TestCaseOne

end Papers.arxiv_2609_10145
