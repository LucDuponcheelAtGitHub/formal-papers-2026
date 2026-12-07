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
# N-Dimensional Rosenbrock Test Problem and 10-Bit Multi-Stage Discretization

Lean 4 formalization of Test Case 2 (the $n$-dimensional Rosenbrock benchmark problem and its
10-bit per stage multi-stage decision-graph discretization) from Kashif Rashid, *A Robust Binary
Nonlinear Solver for Multi-stage Decisions* (`arXiv:2609.10145`,
`Multistage_framework_v2.tex`), built on the multi-stage graph and
binary block-encoding API of `Papers.arxiv_2609_10145.DecisionGraph`.

The continuous Rosenbrock objective, its global minimum at $(1, \ldots, 1)$ on $[-2, 2]^n$ (and
uniqueness for $2 \le n$), the 10-bit uniform grid with step $4 / 1024 = 1 / 256$ (which contains
the continuous optimum $1$ exactly at grid index $768$), the induced $N$-stage fully connected
decision graph with $M = 1024$ choices per stage, and the exact graph sizes $N \times 1024$ and
binary search-space cardinalities $2^{10 N}$ (together with 5-significant-figure decimal interval
bounds) are formalized and proved under standard Lean axioms. Empirical stochastic-solver run
times (`Time`) and best-found sample values (`F_best`) reported in Table 1 are
experimental benchmark data and are not formalized as theorems.

## Main declarations

- **Continuous $n$-dimensional Rosenbrock objective**:
  - `Papers.arxiv_2609_10145.rosenbrock`, `Papers.arxiv_2609_10145.rosenbrock_def`,
    `Papers.arxiv_2609_10145.rosenbrock_zero`, `Papers.arxiv_2609_10145.rosenbrock_one`,
    `Papers.arxiv_2609_10145.rosenbrock_succ`, `Papers.arxiv_2609_10145.rosenbrock_two`,
    `Papers.arxiv_2609_10145.rosenbrock_nonneg`, `Papers.arxiv_2609_10145.rosenbrock_ones`,
    `Papers.arxiv_2609_10145.ones_mem_rosenbrockBox`,
    `Papers.arxiv_2609_10145.rosenbrock_ones_le`,
    `Papers.arxiv_2609_10145.rosenbrock_eq_zero_iff`,
    `Papers.arxiv_2609_10145.rosenbrock_one_zero_witness`.
- **10-bit uniform grid and multi-stage decision graph**:
  - `Papers.arxiv_2609_10145.rosenbrockStep`, `Papers.arxiv_2609_10145.rosenbrockStep_def`,
    `Papers.arxiv_2609_10145.rosenbrockStep_eq`,
    `Papers.arxiv_2609_10145.rosenbrockStep_approx`,
    `Papers.arxiv_2609_10145.rosenbrockGridPoint`,
    `Papers.arxiv_2609_10145.rosenbrockGridPoint_def`,
    `Papers.arxiv_2609_10145.rosenbrockGridPoint_apply`,
    `Papers.arxiv_2609_10145.rosenbrockGridPoint_mem_Icc`,
    `Papers.arxiv_2609_10145.rosenbrockGridPoint_768`,
    `Papers.arxiv_2609_10145.rosenbrockBitWidth`,
    `Papers.arxiv_2609_10145.rosenbrockBitWidth_def`,
    `Papers.arxiv_2609_10145.rosenbrockBitWidth_apply`,
    `Papers.arxiv_2609_10145.rosenbrockBitWidth_eq_minBitWidth`,
    `Papers.arxiv_2609_10145.bLeng_rosenbrockBitWidth`,
    `Papers.arxiv_2609_10145.rosenbrockGraph`,
    `Papers.arxiv_2609_10145.rosenbrockGraph_def`,
    `Papers.arxiv_2609_10145.rosenbrockGraph_choices`,
    `Papers.arxiv_2609_10145.isFullyConnected_rosenbrockGraph`,
    `Papers.arxiv_2609_10145.totalChoices_rosenbrockGraph`,
    `Papers.arxiv_2609_10145.stageSlack_rosenbrockGraph`,
    `Papers.arxiv_2609_10145.inStageRange_rosenbrockGraph`,
    `Papers.arxiv_2609_10145.rosenbrockDecodeVec`,
    `Papers.arxiv_2609_10145.rosenbrockDecodeVec_def`,
    `Papers.arxiv_2609_10145.rosenbrockDecodeVec_apply`,
    `Papers.arxiv_2609_10145.rosenbrockDecodeVec_mem_box`,
    `Papers.arxiv_2609_10145.rosenbrockDiscreteObj`,
    `Papers.arxiv_2609_10145.rosenbrockDiscreteObj_def`,
    `Papers.arxiv_2609_10145.rosenbrockDiscreteObj_nonneg`,
    `Papers.arxiv_2609_10145.exists_rosenbrockDiscreteObj_eq_zero`,
    `Papers.arxiv_2609_10145.rosenbrockDiscreteObj_eq_zero_iff`.
- **Benchmark graph-size and search-space complexities**:
  - `Papers.arxiv_2609_10145.rosenbrockGraphSize`,
    `Papers.arxiv_2609_10145.rosenbrockGraphSize_def`,
    `Papers.arxiv_2609_10145.rosenbrockGraphSize_eq`,
    `Papers.arxiv_2609_10145.card_rosenbrockSearchSpace`,
    `Papers.arxiv_2609_10145.totalChoices_rosenbrockGraph_eq_card_searchSpace`,
    `Papers.arxiv_2609_10145.rosenbrockTableOne_complexities`.

## Source correspondence

Corresponds to `Multistage_framework_v2.tex`:

- Subsection *Test Case 2* (lines 357–370): $n$-dimensional Rosenbrock problem
  $\min f(X) = \sum_{i=1}^{n-1} [100 (x_{i+1} - x_i^2)^2 + (x_i - 1)^2]$ on $[-2, 2]^n$ and its
  global minimizer $\hat{X} = [1, \ldots, 1]$ with $\hat{F} = 0$ (`rosenbrock`,
  `rosenbrock_nonneg`, `rosenbrock_ones`, `ones_mem_rosenbrockBox`, `rosenbrock_ones_le`,
  `rosenbrock_eq_zero_iff`).
- Subsection *Test Case 2* (lines 375–381): $N$-stage formulation with $M = 1024$ choices per
  stage, 10-bit stage encoding, and spatial step $4 / 1024 \approx 0.0039$ on $[-2, 2]$
  (`rosenbrockStep`, `rosenbrockStep_approx`, `rosenbrockGridPoint`,
  `rosenbrockGridPoint_mem_Icc`, `rosenbrockGridPoint_768`, `rosenbrockBitWidth`,
  `rosenbrockGraph`, `rosenbrockDecodeVec`, `rosenbrockDiscreteObj`,
  `exists_rosenbrockDiscreteObj_eq_zero`, `rosenbrockDiscreteObj_eq_zero_iff`).
- Table 1 (`Multistage_framework_v2.tex`, lines 385–402): exact graph sizes $N \times M$, binary
  model complexities $2^{10 N}$, and decimal search-space magnitudes for $N \in \{2, 5, 10, 25,
  50\}$ (`rosenbrockGraphSize`, `card_rosenbrockSearchSpace`, `rosenbrockTableOne_complexities`);
  empirical columns `F_best` and `Time` are experimental solver measurements not formalized as
  theorems.

## Formalization Notes

None. Note that in the degenerate one-variable case $n = 1$ the upper summation bound $n - 1 = 0$
yields the empty sum $f(x) = 0$ (`rosenbrock_one_zero_witness`), whereas for all benchmark
dimensions $2 \le n$ the global minimizer $(1, \ldots, 1)$ is unique (`rosenbrock_eq_zero_iff`).
-/

public section

namespace Papers.arxiv_2609_10145

/-! ### Continuous $n$-dimensional Rosenbrock function -/

section ContinuousRosenbrock

/-- The continuous `n`-dimensional Rosenbrock objective function
`∑ i : Fin (n - 1), (100 * (x (i + 1) - (x i) ^ 2) ^ 2 + (x i - 1) ^ 2)` on `ℝ ^ n`. -/
@[expose]
def rosenbrock (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  match n, x with
  | 0, _ => 0
  | m + 1, x => ∑ i : Fin m, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (x i.castSucc - 1) ^ 2)

/-- Definitional unfolding of `rosenbrock`. -/
theorem rosenbrock_def (n : ℕ) (x : Fin n → ℝ) :
    rosenbrock n x = match n, x with
      | 0, _ => 0
      | m + 1, x =>
        ∑ i : Fin m, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (x i.castSucc - 1) ^ 2) := rfl

/-- Over `0` variables, `rosenbrock 0 x` is `0`. -/
@[simp, grind =]
theorem rosenbrock_zero (x : Fin 0 → ℝ) : rosenbrock 0 x = 0 := rfl

/-- Over `1` variable, the `0`-term Rosenbrock sum `rosenbrock 1 x` is `0`. -/
@[simp, grind =]
theorem rosenbrock_one (x : Fin 1 → ℝ) : rosenbrock 1 x = 0 := by
  simp [rosenbrock_def]

/-- Summation formula for `rosenbrock (m + 1) x` over `Fin m`. -/
theorem rosenbrock_succ (m : ℕ) (x : Fin (m + 1) → ℝ) :
    rosenbrock (m + 1) x =
      ∑ i : Fin m, (100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (x i.castSucc - 1) ^ 2) := rfl

/-- Explicit two-variable formula `100 * (x 1 - (x 0) ^ 2) ^ 2 + (x 0 - 1) ^ 2` for the classical
two-dimensional Rosenbrock function. -/
theorem rosenbrock_two (x : Fin 2 → ℝ) :
    rosenbrock 2 x = 100 * (x 1 - (x 0) ^ 2) ^ 2 + (x 0 - 1) ^ 2 := by
  rw [rosenbrock_succ, Fin.sum_univ_one]
  rfl

/-- `rosenbrock n x` is nonnegative for every `n : ℕ` and `x : Fin n → ℝ`. -/
theorem rosenbrock_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ rosenbrock n x := by
  cases n with
  | zero => simp
  | succ m =>
    rw [rosenbrock_succ]
    exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- Evaluating `rosenbrock n` at the all-ones vector `(1, ..., 1)` yields `0`. -/
theorem rosenbrock_ones (n : ℕ) : rosenbrock n (fun _ ↦ 1) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [rosenbrock_succ]
    simp

/-- The all-ones vector `(1, ..., 1)` belongs to the feasible box `[-2, 2] ^ n`. -/
theorem ones_mem_rosenbrockBox (n : ℕ) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-2 : ℝ) 2) := by
  intro _ _
  rw [Set.mem_Icc]
  norm_num

/-- The all-ones vector `(1, ..., 1)` globally minimizes `rosenbrock n` over `ℝ ^ n`. -/
theorem rosenbrock_ones_le (n : ℕ) (x : Fin n → ℝ) :
    rosenbrock n (fun _ ↦ 1) ≤ rosenbrock n x := by
  rw [rosenbrock_ones]
  exact rosenbrock_nonneg n x

/-- When `n = 1`, the all-zeros vector also achieves `rosenbrock 1 (fun _ ↦ 0) = 0`, witnessing
that `2 ≤ n` is sharp for uniqueness of the minimizer `(1, ..., 1)`. -/
theorem rosenbrock_one_zero_witness : rosenbrock 1 (fun _ ↦ 0) = 0 :=
  rosenbrock_one _

/-- For `2 ≤ n`, `rosenbrock n x = 0` holds if and only if `x` is the all-ones vector
`(1, ..., 1)`. -/
theorem rosenbrock_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    rosenbrock n x = 0 ↔ x = fun _ ↦ 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    constructor
    · intro h
      rw [rosenbrock_succ] at h
      have hterm : ∀ i : Fin m,
          100 * (x i.succ - (x i.castSucc) ^ 2) ^ 2 + (x i.castSucc - 1) ^ 2 = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).mp h i
          (Finset.mem_univ i)
      have hx_cast : ∀ i : Fin m, x i.castSucc = 1 := by
        intro i
        have hi := hterm i
        have hsq1 : 0 ≤ (x i.succ - (x i.castSucc) ^ 2) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (x i.castSucc - 1) ^ 2 := sq_nonneg _
        have hzero : (x i.castSucc - 1) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hzero]
      funext j
      refine Fin.lastCases ?_ (fun i ↦ hx_cast i) j
      let ilast : Fin m := ⟨m - 1, by omega⟩
      have hi := hterm ilast
      have hlast_cast : x ilast.castSucc = 1 := hx_cast ilast
      have hsucc_eq : ilast.succ = Fin.last m := Fin.ext (Nat.sub_add_cancel hm)
      rw [hlast_cast] at hi
      rw [← hsucc_eq]
      have hsq : (x ilast.succ - 1 ^ 2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl
      exact rosenbrock_ones (m + 1)

end ContinuousRosenbrock

/-! ### 10-bit uniform grid and multi-stage decision graph -/

section TenBitDiscretization

/-- Uniform 10-bit grid step `4 / 1024` across the interval `[-2, 2]` of width `4`. -/
@[expose]
noncomputable def rosenbrockStep : ℝ := 4 / 1024

/-- Definitional unfolding of `rosenbrockStep`. -/
theorem rosenbrockStep_def : rosenbrockStep = 4 / 1024 := rfl

/-- Reduced fraction form `1 / 256` (`0.00390625`) of `rosenbrockStep`. -/
theorem rosenbrockStep_eq : rosenbrockStep = 1 / 256 := by
  rw [rosenbrockStep_def]
  norm_num

/-- `rosenbrockStep` approximates the rounded decimal `0.0039 = 39 / 10000` within `10 ^ (-5)`
(exact difference `6.25 × 10 ^ (-6)`). -/
theorem rosenbrockStep_approx : |rosenbrockStep - 39 / 10000| < 1 / 100000 := by
  rw [rosenbrockStep_def]
  norm_num

/-- Coordinate grid point `-2 + k * rosenbrockStep` associated with choice index `k : ℕ`. -/
@[expose]
noncomputable def rosenbrockGridPoint (k : ℕ) : ℝ := -2 + (k : ℝ) * rosenbrockStep

/-- Definitional unfolding of `rosenbrockGridPoint`. -/
theorem rosenbrockGridPoint_def :
    rosenbrockGridPoint = fun k : ℕ ↦ -2 + (k : ℝ) * rosenbrockStep := rfl

/-- Pointwise evaluation of `rosenbrockGridPoint`. -/
theorem rosenbrockGridPoint_apply (k : ℕ) :
    rosenbrockGridPoint k = -2 + (k : ℝ) * rosenbrockStep := rfl

/-- Every choice index `k < 1024` maps into the search interval `[-2, 2]`. -/
theorem rosenbrockGridPoint_mem_Icc {k : ℕ} (hk : k < 1024) :
    rosenbrockGridPoint k ∈ Set.Icc (-2 : ℝ) 2 := by
  rw [rosenbrockGridPoint_apply, rosenbrockStep_def, Set.mem_Icc]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) ≤ 1024 := by exact_mod_cast hk.le
  constructor <;> linarith

/-- Choice index `768` (`768 < 1024`) maps to the exact optimal coordinate `1`. -/
theorem rosenbrockGridPoint_768 : rosenbrockGridPoint 768 = 1 := by
  rw [rosenbrockGridPoint_apply, rosenbrockStep_def]
  norm_num

/-- Uniform 10-bit stage bit-width profile `fun _ ↦ 10` across `N` decision stages. -/
@[expose]
def rosenbrockBitWidth (N : ℕ) : Fin N → ℕ := fun _ ↦ 10

/-- Definitional unfolding of `rosenbrockBitWidth`. -/
theorem rosenbrockBitWidth_def (N : ℕ) : rosenbrockBitWidth N = fun _ ↦ 10 := rfl

/-- Pointwise evaluation of `rosenbrockBitWidth`. -/
@[simp, grind =]
theorem rosenbrockBitWidth_apply (N : ℕ) (j : Fin N) : rosenbrockBitWidth N j = 10 := rfl

/-- `rosenbrockBitWidth N` coincides with the minimal bit-width `minBitWidth 1024` at each stage. -/
theorem rosenbrockBitWidth_eq_minBitWidth (N : ℕ) :
    rosenbrockBitWidth N = fun _ ↦ minBitWidth 1024 := by
  funext j
  rw [rosenbrockBitWidth_apply]
  have hle : minBitWidth 1024 ≤ 10 := minBitWidth_le_iff.mpr (by norm_num)
  have hgt : ¬ minBitWidth 1024 ≤ 9 := by
    rw [minBitWidth_le_iff]
    norm_num
  omega

/-- The concatenated discrete binary length `bLeng (rosenbrockBitWidth N)` equals `10 * N`. -/
theorem bLeng_rosenbrockBitWidth (N : ℕ) : bLeng (rosenbrockBitWidth N) = 10 * N := by
  rw [bLeng_def]
  simp [Nat.mul_comm]

/-- Fully connected `N`-stage decision graph with `1024` component choices at every stage. -/
@[expose]
def rosenbrockGraph (N : ℕ) : MultiStageGraph N :=
  MultiStageGraph.full (fun _ ↦ 1024) (fun _ ↦ by norm_num)

/-- Definitional unfolding of `rosenbrockGraph`. -/
theorem rosenbrockGraph_def (N : ℕ) :
    rosenbrockGraph N = MultiStageGraph.full (fun _ ↦ 1024) (fun _ ↦ by norm_num) := rfl

/-- Every stage of `rosenbrockGraph N` has `1024` choices. -/
@[simp, grind =]
theorem rosenbrockGraph_choices (N : ℕ) (j : Fin N) : (rosenbrockGraph N).choices j = 1024 := by
  rw [rosenbrockGraph_def, MultiStageGraph.full_choices]

/-- `rosenbrockGraph N` is fully connected across all adjacent stages. -/
theorem isFullyConnected_rosenbrockGraph (N : ℕ) :
    (rosenbrockGraph N).IsFullyConnected := by
  rw [rosenbrockGraph_def]
  exact MultiStageGraph.isFullyConnected_full _ _

/-- The total number of stage-choice combinations in `rosenbrockGraph N` is `1024 ^ N`. -/
theorem totalChoices_rosenbrockGraph (N : ℕ) :
    (rosenbrockGraph N).totalChoices = 1024 ^ N := by
  rw [MultiStageGraph.totalChoices_def]
  simp

/-- Because `1024 = 2 ^ 10`, every stage of `rosenbrockGraph N` has zero binary encoding slack. -/
@[simp, grind =]
theorem stageSlack_rosenbrockGraph (N : ℕ) (j : Fin N) :
    stageSlack (rosenbrockGraph N) (rosenbrockBitWidth N) j = 0 := by
  rw [stageSlack_def, rosenbrockBitWidth_apply, rosenbrockGraph_choices]
  norm_num

/-- Every `10 * N`-bit vector `Z` decodes within the valid choice range `[0, 1024)` at every
stage of `rosenbrockGraph N`. -/
theorem inStageRange_rosenbrockGraph (N : ℕ)
    (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) :
    InStageRange (rosenbrockGraph N) (rosenbrockBitWidth N) 0 Z := by
  rw [inStageRange_iff]
  intro j
  rw [rosenbrockGraph_choices]
  have hlt := decodeStageChoice_lt (rosenbrockBitWidth N) 0 Z j
  rw [rosenbrockBitWidth_apply] at hlt
  norm_num at hlt
  exact hlt

/-- Decode a solver binary vector `Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool` into its
continuous vector in `ℝ ^ N` via `rosenbrockGridPoint` on each stage's decoded 10-bit choice. -/
@[expose]
noncomputable def rosenbrockDecodeVec (N : ℕ)
    (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) : Fin N → ℝ :=
  fun j ↦ rosenbrockGridPoint (decodeStageChoice (rosenbrockBitWidth N) 0 Z j)

/-- Definitional unfolding of `rosenbrockDecodeVec`. -/
theorem rosenbrockDecodeVec_def (N : ℕ) (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) :
    rosenbrockDecodeVec N Z =
      fun j ↦ rosenbrockGridPoint (decodeStageChoice (rosenbrockBitWidth N) 0 Z j) := rfl

/-- Pointwise evaluation of `rosenbrockDecodeVec`. -/
@[simp, grind =]
theorem rosenbrockDecodeVec_apply (N : ℕ) (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool)
    (j : Fin N) :
    rosenbrockDecodeVec N Z j =
      rosenbrockGridPoint (decodeStageChoice (rosenbrockBitWidth N) 0 Z j) := rfl

/-- Every decoded vector `rosenbrockDecodeVec N Z` belongs to the domain box `[-2, 2] ^ N`. -/
theorem rosenbrockDecodeVec_mem_box (N : ℕ)
    (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) :
    rosenbrockDecodeVec N Z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-2 : ℝ) 2) := by
  intro j _
  rw [rosenbrockDecodeVec_apply]
  apply rosenbrockGridPoint_mem_Icc
  have hlt := decodeStageChoice_lt (rosenbrockBitWidth N) 0 Z j
  rw [rosenbrockBitWidth_apply] at hlt
  norm_num at hlt
  exact hlt

/-- Discrete binary objective obtained by composing `rosenbrock N` with `rosenbrockDecodeVec N`. -/
@[expose]
noncomputable def rosenbrockDiscreteObj (N : ℕ)
    (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) : ℝ :=
  rosenbrock N (rosenbrockDecodeVec N Z)

/-- Definitional unfolding of `rosenbrockDiscreteObj`. -/
theorem rosenbrockDiscreteObj_def (N : ℕ) (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) :
    rosenbrockDiscreteObj N Z = rosenbrock N (rosenbrockDecodeVec N Z) := rfl

/-- `rosenbrockDiscreteObj N Z` is nonnegative for every binary vector `Z`. -/
theorem rosenbrockDiscreteObj_nonneg (N : ℕ)
    (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) :
    0 ≤ rosenbrockDiscreteObj N Z := by
  rw [rosenbrockDiscreteObj_def]
  exact rosenbrock_nonneg N (rosenbrockDecodeVec N Z)

/-- Encoding choice `768` at every stage yields a binary vector `Z` whose decoded vector is
`(1, ..., 1)` and whose discrete Rosenbrock objective equals the exact global minimum `0`. -/
theorem exists_rosenbrockDiscreteObj_eq_zero (N : ℕ) :
    ∃ Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool,
      rosenbrockDiscreteObj N Z = 0 ∧ rosenbrockDecodeVec N Z = fun _ ↦ 1 := by
  refine ⟨encodeStageChoices (rosenbrockBitWidth N) 0 (fun _ ↦ 768), ?_⟩
  have hdec : rosenbrockDecodeVec N
      (encodeStageChoices (rosenbrockBitWidth N) 0 (fun _ ↦ 768)) = fun _ ↦ 1 := by
    funext j
    rw [rosenbrockDecodeVec_apply,
      decodeStageChoice_encodeStageChoices (rosenbrockBitWidth N) 0 (fun _ ↦ 768) j
        (by rw [rosenbrockBitWidth_apply]; norm_num),
      rosenbrockGridPoint_768]
  exact ⟨by rw [rosenbrockDiscreteObj_def, hdec, rosenbrock_ones], hdec⟩

/-- For `2 ≤ N`, a binary vector `Z` achieves `rosenbrockDiscreteObj N Z = 0` if and only if
`rosenbrockDecodeVec N Z = fun _ ↦ 1`. -/
theorem rosenbrockDiscreteObj_eq_zero_iff {N : ℕ} (hN : 2 ≤ N)
    (Z : Fin (sLeng (rosenbrockBitWidth N) 0) → Bool) :
    rosenbrockDiscreteObj N Z = 0 ↔ rosenbrockDecodeVec N Z = fun _ ↦ 1 := by
  rw [rosenbrockDiscreteObj_def]
  exact rosenbrock_eq_zero_iff hN (rosenbrockDecodeVec N Z)

end TenBitDiscretization

/-! ### Benchmark graph-size and search-space complexities -/

section BenchmarkComplexities

/-- Total number of stage-component nodes `∑ j, (rosenbrockGraph N).choices j` across `N` stages. -/
@[expose]
def rosenbrockGraphSize (N : ℕ) : ℕ :=
  ∑ j : Fin N, (rosenbrockGraph N).choices j

/-- Definitional unfolding of `rosenbrockGraphSize`. -/
theorem rosenbrockGraphSize_def (N : ℕ) :
    rosenbrockGraphSize N = ∑ j : Fin N, (rosenbrockGraph N).choices j := rfl

/-- The graph size of the `N`-stage Rosenbrock graph is `N * 1024`. -/
theorem rosenbrockGraphSize_eq (N : ℕ) : rosenbrockGraphSize N = N * 1024 := by
  rw [rosenbrockGraphSize_def]
  simp

/-- The binary search space `Fin (bLeng (rosenbrockBitWidth N)) → Bool` has cardinality
`2 ^ (10 * N)`. -/
theorem card_rosenbrockSearchSpace (N : ℕ) :
    Fintype.card (Fin (bLeng (rosenbrockBitWidth N)) → Bool) = 2 ^ (10 * N) := by
  rw [binaryPathSpace_card, bLeng_rosenbrockBitWidth]

/-- Because `1024 = 2 ^ 10`, the total path count of `rosenbrockGraph N` equals the exact
cardinality of the `10 * N`-bit binary search space. -/
theorem totalChoices_rosenbrockGraph_eq_card_searchSpace (N : ℕ) :
    (rosenbrockGraph N).totalChoices =
      Fintype.card (Fin (bLeng (rosenbrockBitWidth N)) → Bool) := by
  rw [totalChoices_rosenbrockGraph, card_rosenbrockSearchSpace, Nat.pow_mul]

private theorem two_pow_fifty_tight_bounds :
    (11258999 / 10000000 : ℝ) * (10 : ℝ) ^ 15 < (2 : ℝ) ^ 50 ∧
      (2 : ℝ) ^ 50 < (112589991 / 100000000 : ℝ) * (10 : ℝ) ^ 15 := by
  norm_num

private theorem two_pow_hundred_bounds :
    (1.2676e30 : ℝ) < (2 : ℝ) ^ 100 ∧ (2 : ℝ) ^ 100 < 1.2677e30 := by
  obtain ⟨hlo, hhi⟩ := two_pow_fifty_tight_bounds
  have hpos_lo : (0 : ℝ) ≤ (11258999 / 10000000 : ℝ) * (10 : ℝ) ^ 15 := by positivity
  have hpos_2 : (0 : ℝ) ≤ (2 : ℝ) ^ 50 := by positivity
  have hsq_lo : ((11258999 / 10000000 : ℝ) * (10 : ℝ) ^ 15) ^ 2 < ((2 : ℝ) ^ 50) ^ 2 :=
    pow_lt_pow_left₀ hlo hpos_lo (by decide)
  have hsq_hi : ((2 : ℝ) ^ 50) ^ 2 < ((112589991 / 100000000 : ℝ) * (10 : ℝ) ^ 15) ^ 2 :=
    pow_lt_pow_left₀ hhi hpos_2 (by decide)
  have hpow2 : ((2 : ℝ) ^ 50) ^ 2 = (2 : ℝ) ^ 100 := by rw [← pow_mul]
  have hpow10 : ((10 : ℝ) ^ 15) ^ 2 = (10 : ℝ) ^ 4 * (10 : ℝ) ^ 26 := by rw [← pow_mul, ← pow_add]
  rw [mul_pow, hpow2, hpow10, ← mul_assoc] at hsq_lo hsq_hi
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  have hc_lo : (12676 : ℝ) < (11258999 / 10000000 : ℝ) ^ 2 * (10 : ℝ) ^ 4 := by norm_num
  have hc_hi : (112589991 / 100000000 : ℝ) ^ 2 * (10 : ℝ) ^ 4 < (12677 : ℝ) := by norm_num
  have h1 : (1.2676e30 : ℝ) = 12676 * (10 : ℝ) ^ 26 := by norm_num
  have h2 : (1.2677e30 : ℝ) = 12677 * (10 : ℝ) ^ 26 := by norm_num
  rw [h1, h2]
  exact ⟨lt_trans (mul_lt_mul_of_pos_right hc_lo h10_pos) hsq_lo,
    lt_trans hsq_hi (mul_lt_mul_of_pos_right hc_hi h10_pos)⟩

private theorem two_pow_two_fifty_tight_bounds :
    (180925 / 100000 : ℝ) * (10 : ℝ) ^ 75 < (2 : ℝ) ^ 250 ∧
      (2 : ℝ) ^ 250 < (1809252 / 1000000 : ℝ) * (10 : ℝ) ^ 75 := by
  obtain ⟨hlo, hhi⟩ := two_pow_fifty_tight_bounds
  have hpos_lo : (0 : ℝ) ≤ (11258999 / 10000000 : ℝ) * (10 : ℝ) ^ 15 := by positivity
  have hpos_2 : (0 : ℝ) ≤ (2 : ℝ) ^ 50 := by positivity
  have hp5_lo : ((11258999 / 10000000 : ℝ) * (10 : ℝ) ^ 15) ^ 5 < ((2 : ℝ) ^ 50) ^ 5 :=
    pow_lt_pow_left₀ hlo hpos_lo (by decide)
  have hp5_hi : ((2 : ℝ) ^ 50) ^ 5 < ((112589991 / 100000000 : ℝ) * (10 : ℝ) ^ 15) ^ 5 :=
    pow_lt_pow_left₀ hhi hpos_2 (by decide)
  have hpow2 : ((2 : ℝ) ^ 50) ^ 5 = (2 : ℝ) ^ 250 := by rw [← pow_mul]
  have hpow10 : ((10 : ℝ) ^ 15) ^ 5 = (10 : ℝ) ^ 75 := by rw [← pow_mul]
  rw [mul_pow, hpow2, hpow10] at hp5_lo hp5_hi
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 75 := by positivity
  have hc_lo : (180925 / 100000 : ℝ) < (11258999 / 10000000 : ℝ) ^ 5 := by norm_num
  have hc_hi : (112589991 / 100000000 : ℝ) ^ 5 < (1809252 / 1000000 : ℝ) := by norm_num
  exact ⟨lt_trans (mul_lt_mul_of_pos_right hc_lo h10_pos) hp5_lo,
    lt_trans hp5_hi (mul_lt_mul_of_pos_right hc_hi h10_pos)⟩

private theorem ofScientific_false_eq (m e : ℕ) :
    (OfScientific.ofScientific m false e : ℝ) = (m : ℝ) * (10 : ℝ) ^ e := by
  simp [OfScientific.ofScientific, Rat.ofScientific_def]

private theorem two_pow_two_fifty_bounds :
    (1.8092e75 : ℝ) < (2 : ℝ) ^ 250 ∧ (2 : ℝ) ^ 250 < 1.8093e75 := by
  obtain ⟨hlo, hhi⟩ := two_pow_two_fifty_tight_bounds
  have hsplit : (10 : ℝ) ^ 75 = (10 : ℝ) ^ 4 * (10 : ℝ) ^ 71 := by rw [← pow_add]
  rw [hsplit, ← mul_assoc] at hlo hhi
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 71 := by positivity
  have hc_lo : (18092 : ℝ) < (180925 / 100000 : ℝ) * (10 : ℝ) ^ 4 := by norm_num
  have hc_hi : (1809252 / 1000000 : ℝ) * (10 : ℝ) ^ 4 < (18093 : ℝ) := by norm_num
  change (OfScientific.ofScientific 18092 false 71 : ℝ) < (2 : ℝ) ^ 250 ∧
    (2 : ℝ) ^ 250 < (OfScientific.ofScientific 18093 false 71 : ℝ)
  rw [ofScientific_false_eq, ofScientific_false_eq]
  exact ⟨lt_trans (mul_lt_mul_of_pos_right hc_lo h10_pos) hlo,
    lt_trans hhi (mul_lt_mul_of_pos_right hc_hi h10_pos)⟩

private theorem two_pow_five_hundred_bounds :
    (3.2733e150 : ℝ) < (2 : ℝ) ^ 500 ∧ (2 : ℝ) ^ 500 < 3.2734e150 := by
  obtain ⟨hlo, hhi⟩ := two_pow_two_fifty_tight_bounds
  have hpos_lo : (0 : ℝ) ≤ (180925 / 100000 : ℝ) * (10 : ℝ) ^ 75 := by positivity
  have hpos_2 : (0 : ℝ) ≤ (2 : ℝ) ^ 250 := by positivity
  have hsq_lo : ((180925 / 100000 : ℝ) * (10 : ℝ) ^ 75) ^ 2 < ((2 : ℝ) ^ 250) ^ 2 :=
    pow_lt_pow_left₀ hlo hpos_lo (by decide)
  have hsq_hi : ((2 : ℝ) ^ 250) ^ 2 < ((1809252 / 1000000 : ℝ) * (10 : ℝ) ^ 75) ^ 2 :=
    pow_lt_pow_left₀ hhi hpos_2 (by decide)
  have hpow2 : ((2 : ℝ) ^ 250) ^ 2 = (2 : ℝ) ^ 500 := by rw [← pow_mul]
  have hpow10 : ((10 : ℝ) ^ 75) ^ 2 = (10 : ℝ) ^ 4 * (10 : ℝ) ^ 146 := by
    rw [← pow_mul, ← pow_add]
  rw [mul_pow, hpow2, hpow10, ← mul_assoc] at hsq_lo hsq_hi
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 146 := by positivity
  have hc_lo : (32733 : ℝ) < (180925 / 100000 : ℝ) ^ 2 * (10 : ℝ) ^ 4 := by norm_num
  have hc_hi : (1809252 / 1000000 : ℝ) ^ 2 * (10 : ℝ) ^ 4 < (32734 : ℝ) := by norm_num
  change (OfScientific.ofScientific 32733 false 146 : ℝ) < (2 : ℝ) ^ 500 ∧
    (2 : ℝ) ^ 500 < (OfScientific.ofScientific 32734 false 146 : ℝ)
  rw [ofScientific_false_eq, ofScientific_false_eq]
  exact ⟨lt_trans (mul_lt_mul_of_pos_right hc_lo h10_pos) hsq_lo,
    lt_trans hsq_hi (mul_lt_mul_of_pos_right hc_hi h10_pos)⟩

/-- Exact graph-size counts (`N * 1024`), binary search-space cardinalities (`2 ^ (10 * N)`), and
5-significant-figure decimal search-space bounds for `N ∈ {2, 5, 10, 25, 50}` stages with
`M = 1024` choices per stage. -/
theorem rosenbrockTableOne_complexities :
    rosenbrockGraphSize 2 = 2048 ∧
      rosenbrockGraphSize 5 = 5120 ∧
      rosenbrockGraphSize 10 = 10240 ∧
      rosenbrockGraphSize 25 = 25600 ∧
      rosenbrockGraphSize 50 = 51200 ∧
      Fintype.card (Fin (bLeng (rosenbrockBitWidth 2)) → Bool) = 2 ^ 20 ∧
      Fintype.card (Fin (bLeng (rosenbrockBitWidth 5)) → Bool) = 2 ^ 50 ∧
      Fintype.card (Fin (bLeng (rosenbrockBitWidth 10)) → Bool) = 2 ^ 100 ∧
      Fintype.card (Fin (bLeng (rosenbrockBitWidth 25)) → Bool) = 2 ^ 250 ∧
      Fintype.card (Fin (bLeng (rosenbrockBitWidth 50)) → Bool) = 2 ^ 500 ∧
      ((1.0485e6 : ℝ) < (2 : ℝ) ^ 20 ∧ (2 : ℝ) ^ 20 < 1.0486e6) ∧
      ((1.1258e15 : ℝ) < (2 : ℝ) ^ 50 ∧ (2 : ℝ) ^ 50 < 1.1259e15) ∧
      ((1.2676e30 : ℝ) < (2 : ℝ) ^ 100 ∧ (2 : ℝ) ^ 100 < 1.2677e30) ∧
      ((1.8092e75 : ℝ) < (2 : ℝ) ^ 250 ∧ (2 : ℝ) ^ 250 < 1.8093e75) ∧
      ((3.2733e150 : ℝ) < (2 : ℝ) ^ 500 ∧ (2 : ℝ) ^ 500 < 3.2734e150) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    two_pow_hundred_bounds, two_pow_two_fifty_bounds, two_pow_five_hundred_bounds⟩
  · rw [rosenbrockGraphSize_eq]
  · rw [rosenbrockGraphSize_eq]
  · rw [rosenbrockGraphSize_eq]
  · rw [rosenbrockGraphSize_eq]
  · rw [rosenbrockGraphSize_eq]
  · rw [card_rosenbrockSearchSpace]
  · rw [card_rosenbrockSearchSpace]
  · rw [card_rosenbrockSearchSpace]
  · rw [card_rosenbrockSearchSpace]
  · rw [card_rosenbrockSearchSpace]
  · norm_num
  · norm_num

end BenchmarkComplexities

end Papers.arxiv_2609_10145
