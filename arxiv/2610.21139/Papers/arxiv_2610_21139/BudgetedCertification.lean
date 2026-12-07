module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.BudgetedBlocks

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Budgeted Sparse Certification Meta-Algorithm (Algorithm 3 and Proposition 2)

Formalization of Algorithm 3 and Proposition 2
(Proposition 2) of Swati Gupta and Tianjiao Li, *When is a better LLM worth
paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

- **Oracle selection & algorithm state**: `selectBlockOracle`, `selectBlockOracle_mem`,
  `selectBlockOracle_le`, `BlockRecord`, `BudgetedState`, `budgetedStep`, `budgetedRun`.
- **Deterministic invariants & block structure**: `budgetedRun_update_of_le`,
  `budgetedRun_mem_blocks`, `budgetedRun_blocks_disjoint_and_nodup`,
  `budgetedRun_state_invariants`, `budgetedRun_terminates`, `budgetedRun_total_trials_le`.
- **High-probability event & Proposition 2**: `algMeasure`,
  `blockFalseElimEvent`, `noFalseEliminationEvent`, `mem_noFalseEliminationEvent_iff`,
  `not_isBlockAdmissible_of_failed_block`, `mem_pool_of_universal_blockAdmissible`,
  `measurableSet_noFalseEliminationEvent`, `noFalseEliminationEvent_compl_measureReal_le`,
  `noFalseEliminationEvent_measureReal_ge`, `budgetedRun_level_eq_of_avail`,
  `budgeted_correctness`, `budgeted_correctness_of_universal_oracle`.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

universe u

/-! ### 1. Budgeted certification meta-algorithm (Algorithm 3) -/

/-- Selects a stage-cost minimizing oracle `λ ∈ argmin_{ν ∈ pool} stageCost ν s` at the start of
a homogeneous block (`Eq. (5.5)`). -/
noncomputable def selectBlockOracle {ι : Type*} (pool : Finset ι) (stageCost : ι → ℕ → ℝ)
    (s : ℕ) (hne : pool.Nonempty) : ι :=
  (Finset.exists_min_image pool (fun ν ↦ stageCost ν s) hne).choose

/-- `selectBlockOracle` belongs to `pool`. -/
theorem selectBlockOracle_mem {ι : Type*} (pool : Finset ι) (stageCost : ι → ℕ → ℝ)
    (s : ℕ) (hne : pool.Nonempty) : selectBlockOracle pool stageCost s hne ∈ pool :=
  (Finset.exists_min_image pool (fun ν ↦ stageCost ν s) hne).choose_spec.1

/-- Stage-`s` cost optimality of `selectBlockOracle` over `pool`. -/
theorem selectBlockOracle_le {ι : Type*} (pool : Finset ι) (stageCost : ι → ℕ → ℝ)
    (s : ℕ) (hne : pool.Nonempty) {ν : ι} (hν : ν ∈ pool) :
    stageCost (selectBlockOracle pool stageCost s hne) s ≤ stageCost ν s :=
  (Finset.exists_min_image pool (fun ν ↦ stageCost ν s) hne).choose_spec.2 ν hν

/-- Execution record for a single homogeneous block of Algorithm 3. -/
structure BlockRecord (ι : Type*) where
  /-- Certified level at the start of the block (`s`). -/
  startLevel : ℕ
  /-- Planned target level of the block (`t`). -/
  endLevel : ℕ
  /-- Stochastic oracle retained throughout the homogeneous block (`λ`). -/
  oracle : ι
  /-- Active oracle pool at the start of the block (`P`). -/
  poolBefore : Finset ι
  /-- Number of sequential block trials and trusted-gradient queries used (`≤ Rrep`). -/
  trialsUsed : ℕ
  /-- `true` iff the block certified the full target level `endLevel`. -/
  succeeded : Bool
  /-- Planner stopping reason determining `endLevel`. -/
  stopReason : BlockStopReason

/-- State of Algorithm 3 between outer-loop homogeneous blocks. -/
structure BudgetedState (d : ℕ) (ι : Type*) where
  /-- Current certified level `s ≤ K`. -/
  level : ℕ
  /-- Current certified iterate `y^s ∈ X`. -/
  point : EuclideanSpace ℝ (Fin d)
  /-- Current pool `P ⊆ pool₀` of non-rejected oracles. -/
  pool : Finset ι
  /-- Chronological history of executed blocks. -/
  blocks : List (BlockRecord ι)

section BudgetedAlgorithm

variable {d : ℕ} {ι : Type*} [DecidableEq ι] {Ωs Ωp : Type u}
  (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (μ L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d))
  (pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d))
  (stageCost : ι → ℕ → ℝ) (B R₀ : ℝ) (K Rrep : ℕ)

/-- Executes one outer-loop iteration of Algorithm 3 given
`Rrep` independent block-trial seeds `ωb`. Acts as a no-op once `K ≤ state.level` or
`state.pool = ∅`. -/
noncomputable def budgetedStep (state : BudgetedState d ι)
    (ωb : Fin Rrep → BlockTrialSpace Ωs Ωp) : BudgetedState d ι :=
  if hact : state.level < K ∧ state.pool.Nonempty then
    let s := state.level
    let lam := selectBlockOracle state.pool stageCost s hact.2
    let t := planBlockEndpoint state.pool stageCost B K s lam
    let reason := planBlockStopReason state.pool stageCost B K s lam
    let out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam
      state.point Rrep ωb
    let br : BlockRecord ι := ⟨s, t, lam, state.pool, out.trialsUsed, out.succeeded, reason⟩
    if out.succeeded then ⟨t, out.bestPoint, state.pool, state.blocks ++ [br]⟩
    else ⟨out.bestLevel, out.bestPoint, state.pool.erase lam, state.blocks ++ [br]⟩
  else
    state

/-- Definitional unfolding of `budgetedStep`. -/
theorem budgetedStep_def (state : BudgetedState d ι)
    (ωb : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep state ωb =
      if hact : state.level < K ∧ state.pool.Nonempty then
        let s := state.level
        let lam := selectBlockOracle state.pool stageCost s hact.2
        let t := planBlockEndpoint state.pool stageCost B K s lam
        let reason := planBlockStopReason state.pool stageCost B K s lam
        let out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam
          state.point Rrep ωb
        let br : BlockRecord ι := ⟨s, t, lam, state.pool, out.trialsUsed, out.succeeded, reason⟩
        if out.succeeded then ⟨t, out.bestPoint, state.pool, state.blocks ++ [br]⟩
        else ⟨out.bestLevel, out.bestPoint, state.pool.erase lam, state.blocks ++ [br]⟩
      else state := by rfl

/-- Unfolding of `budgetedStep` on an active state (`state.level < K ∧ state.pool.Nonempty`). -/
theorem budgetedStep_of_active {state : BudgetedState d ι}
    (hact : state.level < K ∧ state.pool.Nonempty)
    (ωb : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep state ωb =
      let s := state.level
      let lam := selectBlockOracle state.pool stageCost s hact.2
      let t := planBlockEndpoint state.pool stageCost B K s lam
      let reason := planBlockStopReason state.pool stageCost B K s lam
      let out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam
        state.point Rrep ωb
      let br : BlockRecord ι := ⟨s, t, lam, state.pool, out.trialsUsed, out.succeeded, reason⟩
      if out.succeeded then ⟨t, out.bestPoint, state.pool, state.blocks ++ [br]⟩
      else ⟨out.bestLevel, out.bestPoint, state.pool.erase lam, state.blocks ++ [br]⟩ := by
  dsimp only [budgetedStep]; simp only [hact.1, hact.2, and_self, ↓reduceDIte]

/-- Unfolding of `budgetedStep` on a terminated state (`¬ (state.level < K ∧ state.pool.Nonempty)`).
-/
theorem budgetedStep_of_inactive {state : BudgetedState d ι}
    (hact : ¬ (state.level < K ∧ state.pool.Nonempty))
    (ωb : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep state ωb =
      state := by
  dsimp only [budgetedStep]; simp only [hact, ↓reduceDIte]

/-- Executes `m ≤ n` outer-loop steps of Algorithm 3 starting from `(0, y₀, pool₀, [])` on block
seeds `ω 0, ..., ω (m - 1)`. -/
noncomputable def budgetedRun (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) :
    (m : ℕ) → m ≤ n → BudgetedState d ι
  | 0, _ => ⟨0, y₀, pool₀, []⟩
  | m + 1, hm =>
      budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        (budgetedRun y₀ pool₀ ω m (Nat.le_of_succ_le hm)) (ω ⟨m, hm⟩)

/-- Base step unfolding for `budgetedRun`. -/
@[simp]
theorem budgetedRun_zero (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) (h0 : 0 ≤ n) :
    budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω 0 h0 = ⟨0, y₀, pool₀, []⟩ := by rfl

/-- Successor step unfolding for `budgetedRun`. -/
theorem budgetedRun_succ (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) (m : ℕ) (hm : m + 1 ≤ n) :
    budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω (m + 1) hm =
      budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m (Nat.le_of_succ_le hm)) (ω ⟨m, hm⟩) := by rfl

/-- Updating block coordinate `b` does not affect `budgetedRun` at any prefix `m ≤ b.1`. -/
theorem budgetedRun_update_of_le (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp)
    (b : Fin n) (ωb : Fin Rrep → BlockTrialSpace Ωs Ωp) :
    ∀ m (hm : m ≤ n), m ≤ b.1 →
      budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ (Function.update ω b ωb) m hm =
      budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm
  | 0, _, _ => rfl
  | m + 1, hm, hmb => by
      have hne : (⟨m, hm⟩ : Fin n) ≠ b := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [budgetedRun,
        budgetedRun_update_of_le y₀ pool₀ ω b ωb m (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmb),
        Function.update_of_ne hne]

/-- Every block recorded by `budgetedRun` satisfies planner validity, stagewise optimality, pool
monotonicity, no re-entry after elimination, `trialsUsed ≤ Rrep`, and pairwise ordering. -/
theorem budgetedRun_mem_blocks (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) :
    ∀ m (hm : m ≤ n),
      let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm
      (st.pool ⊆ pool₀) ∧
      (∀ br ∈ st.blocks,
        br.startLevel < br.endLevel ∧ br.endLevel ≤ K ∧
        br.oracle ∈ br.poolBefore ∧ br.poolBefore ⊆ pool₀ ∧
        st.pool ⊆ br.poolBefore ∧ br.startLevel ≤ st.level ∧
        (br.succeeded = true → br.endLevel ≤ st.level) ∧
        (br.succeeded = false → br.oracle ∉ st.pool) ∧
        br.endLevel = planBlockEndpoint br.poolBefore stageCost B K br.startLevel br.oracle ∧
        br.stopReason = planBlockStopReason br.poolBefore stageCost B K br.startLevel br.oracle ∧
        (∀ k ∈ Finset.Ico br.startLevel br.endLevel,
          ∀ ν ∈ br.poolBefore, stageCost br.oracle k ≤ stageCost ν k) ∧
        br.trialsUsed ≤ Rrep) ∧
      st.blocks.Pairwise (fun b₁ b₂ ↦
        b₂.poolBefore ⊆ b₁.poolBefore ∧ b₁.startLevel ≤ b₂.startLevel ∧
        (b₁.succeeded = true → b₁.endLevel ≤ b₂.startLevel) ∧
        (b₁.succeeded = false → b₁.oracle ∉ b₂.poolBefore))
  | 0, _ => ⟨Finset.Subset.rfl, (fun _ h ↦ by cases h), List.Pairwise.nil⟩
  | m + 1, hm => by
      obtain ⟨hsub₀, hmem, hpair⟩ := budgetedRun_mem_blocks y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      have hst_eq : budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m (Nat.le_of_succ_le hm) = st := by rfl
      dsimp only
      rw [budgetedRun_succ, hst_eq]
      by_cases hact : st.level < K ∧ st.pool.Nonempty
      · rw [budgetedStep_of_active X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep hact]
        dsimp only
        set lam := selectBlockOracle st.pool stageCost st.level hact.2
        set t := planBlockEndpoint st.pool stageCost B K st.level lam
        set out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t
          lam st.point Rrep (ω ⟨m, hm⟩)
        set br₀ : BlockRecord ι := ⟨st.level, t, lam, st.pool, out.trialsUsed, out.succeeded,
          planBlockStopReason st.pool stageCost B K st.level lam⟩
        have hst_lt := planBlockEndpoint_gt st.pool stageCost B hact.1 lam
        have ht_le := planBlockEndpoint_le st.pool stageCost B hact.1 lam
        have hlam_mem := selectBlockOracle_mem st.pool stageCost st.level hact.2
        have hopt := planBlock_stagewise_le st.pool stageCost B hact.1
          fun ν hν ↦ selectBlockOracle_le st.pool stageCost st.level hact.2 hν
        have hspec := seqBlockOutcome_spec X hXne hXclosed hXconv μ L f contract pgReduce R₀
          hst_lt lam st.point Rrep (ω ⟨m, hm⟩)
        have hpair' : (st.blocks ++ [br₀]).Pairwise (fun b₁ b₂ ↦
            b₂.poolBefore ⊆ b₁.poolBefore ∧ b₁.startLevel ≤ b₂.startLevel ∧
            (b₁.succeeded = true → b₁.endLevel ≤ b₂.startLevel) ∧
            (b₁.succeeded = false → b₁.oracle ∉ b₂.poolBefore)) :=
          List.pairwise_append.mpr ⟨hpair, List.pairwise_singleton _ _, fun b₁ hb₁ b₂ hb₂ ↦ by
            rw [List.mem_singleton.mp hb₂]
            have hb := hmem b₁ hb₁
            exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1⟩⟩
        split_ifs with hsucc
        · refine ⟨hsub₀, fun br hbr ↦ ?_, hpair'⟩
          rcases List.mem_append.mp hbr with hbr | hbr
          · have hb := hmem br hbr
            exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
              hb.2.2.2.2.2.1.trans hst_lt.le,
              fun hs ↦ (hb.2.2.2.2.2.2.1 hs).trans hst_lt.le,
              hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
              hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [List.mem_singleton.mp hbr]
            exact ⟨hst_lt, ht_le, hlam_mem, hsub₀, Finset.Subset.rfl, hst_lt.le,
              fun _ ↦ le_rfl, fun hf ↦ by simp [br₀, hsucc] at hf, rfl, rfl, hopt, hspec.2.2.1⟩
        · have hsucc_f := Bool.eq_false_iff.mpr hsucc
          refine ⟨(Finset.erase_subset lam st.pool).trans hsub₀, fun br hbr ↦ ?_, hpair'⟩
          rcases List.mem_append.mp hbr with hbr | hbr
          · have hb := hmem br hbr
            exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
              (Finset.erase_subset lam st.pool).trans hb.2.2.2.2.1,
              hb.2.2.2.2.2.1.trans hspec.1,
              fun hs ↦ (hb.2.2.2.2.2.2.1 hs).trans hspec.1,
              fun hf hmem_e ↦ hb.2.2.2.2.2.2.2.1 hf (Finset.erase_subset lam st.pool hmem_e),
              hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
              hb.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [List.mem_singleton.mp hbr]
            exact ⟨hst_lt, ht_le, hlam_mem, hsub₀, Finset.erase_subset lam st.pool, hspec.1,
              fun hs ↦ by simp [br₀, hsucc_f] at hs, fun _ ↦ Finset.notMem_erase lam st.pool,
              rfl, rfl, hopt, hspec.2.2.1⟩
      · rw [budgetedStep_of_inactive X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep hact]
        exact ⟨hsub₀, hmem, hpair⟩

/-- Pairwise disjointness of stage intervals `[br.startLevel, br.endLevel)` across all succeeded
blocks, and pairwise distinctness of eliminated oracles across all failed blocks. -/
theorem budgetedRun_blocks_disjoint_and_nodup (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι)
    {n : ℕ} (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) (m : ℕ) (hm : m ≤ n) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    (st.blocks.filter (·.succeeded)).Pairwise
        (fun b₁ b₂ ↦ Disjoint (Finset.Ico b₁.startLevel b₁.endLevel)
          (Finset.Ico b₂.startLevel b₂.endLevel)) ∧
      ((st.blocks.filter (!·.succeeded)).map (·.oracle)).Nodup := by
  obtain ⟨_, hmem, hpair⟩ := budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract
    pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω m hm
  refine ⟨(hpair.filter (·.succeeded)).imp_of_mem fun {b₁ b₂} hb₁ _ hrel ↦
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      have := hrel.2.2.1 (List.mem_filter.mp hb₁).2
      have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega, ?_⟩
  refine List.pairwise_map.mpr
    ((hpair.filter (!·.succeeded)).imp_of_mem fun {b₁ b₂} hb₁ hb₂ hrel heq ↦ ?_)
  have hf₁ : b₁.succeeded = false := by simpa using (List.mem_filter.mp hb₁).2
  exact hrel.2.2.2 hf₁ (heq ▸ (hmem b₂ (List.mem_filter.mp hb₂).1).2.2.1)

/-- Bad event at outer-loop block `b : Fin n`: block `b` is active, selects a block-admissible
oracle, and fails all `Rrep` certification trials. -/
def blockFalseElimEvent (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ} (b : Fin n) :
    Set (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) :=
  {ω | let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω b.1 b.2.le
       ∃ hact : st.level < K ∧ st.pool.Nonempty,
         let lam := selectBlockOracle st.pool stageCost st.level hact.2
         let t := planBlockEndpoint st.pool stageCost B K st.level lam
         IsBlockAdmissible admC admPG R₀ st.level t (bias lam) ∧
           seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t lam
             st.point Rrep (ω b)}

/-- Definitional unfolding of `blockFalseElimEvent`. -/
theorem blockFalseElimEvent_def (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ} (b : Fin n) :
    blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        bias admC admPG y₀ pool₀ b =
      {ω | let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost
            B R₀ K Rrep y₀ pool₀ ω b.1 b.2.le
           ∃ hact : st.level < K ∧ st.pool.Nonempty,
             let lam := selectBlockOracle st.pool stageCost st.level hact.2
             let t := planBlockEndpoint st.pool stageCost B K st.level lam
             IsBlockAdmissible admC admPG R₀ st.level t (bias lam) ∧
               seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t lam
                 st.point Rrep (ω b)} := by rfl

/-- High-probability good event `noFalseEliminationEvent`: across all `n` outer-loop steps, no
active block selecting a block-admissible oracle fails all `Rrep` trials. -/
def noFalseEliminationEvent (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) (n : ℕ) :
    Set (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) :=
  (⋃ b : Fin n, blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    B R₀ K Rrep bias admC admPG y₀ pool₀ b)ᶜ

/-- Definitional unfolding of `noFalseEliminationEvent`. -/
theorem noFalseEliminationEvent_def (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) (n : ℕ) :
    noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ n =
      (⋃ b : Fin n, blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ b)ᶜ := by rfl

/-- Pointwise characterization of `noFalseEliminationEvent`. -/
theorem mem_noFalseEliminationEvent_iff (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp} :
    ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ n ↔
      ∀ b : Fin n,
        let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω b.1 b.2.le
        ∀ hact : st.level < K ∧ st.pool.Nonempty,
          let lam := selectBlockOracle st.pool stageCost st.level hact.2
          let t := planBlockEndpoint st.pool stageCost B K st.level lam
          IsBlockAdmissible admC admPG R₀ st.level t (bias lam) →
            ¬ seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t lam
                st.point Rrep (ω b) := by
  simp only [noFalseEliminationEvent, blockFalseElimEvent, Set.mem_compl_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_exists, not_and]

/-- On `noFalseEliminationEvent`, every failed block recorded by `budgetedRun` was not
block-admissible. -/
theorem not_isBlockAdmissible_of_failed_block (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp}
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n) :
    ∀ m (hm : m ≤ n),
      ∀ br ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm).blocks,
        br.succeeded = false →
          ¬ IsBlockAdmissible admC admPG R₀ br.startLevel br.endLevel (bias br.oracle)
  | 0, _, _, hbr, _ => by cases hbr
  | m + 1, hm, br, hbr, hf => by
      set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      dsimp only [budgetedRun, budgetedStep] at hbr
      split_ifs at hbr with hact hsucc
      · rcases List.mem_append.mp hbr with hbr | hbr
        · exact not_isBlockAdmissible_of_failed_block bias admC admPG y₀ pool₀ hgood m
            (Nat.le_of_succ_le hm) br hbr hf
        · rw [List.mem_singleton.mp hbr] at hf; simp [hsucc] at hf
      · rcases List.mem_append.mp hbr with hbr | hbr
        · exact not_isBlockAdmissible_of_failed_block bias admC admPG y₀ pool₀ hgood m
            (Nat.le_of_succ_le hm) br hbr hf
        · rw [List.mem_singleton.mp hbr]
          intro hadm
          have hst_lt := planBlockEndpoint_gt st.pool stageCost B hact.1
            (selectBlockOracle st.pool stageCost st.level hact.2)
          have hfail := (seqBlockOutcome_succeeded_eq_false_iff X hXne hXclosed hXconv μ L f
            contract pgReduce R₀ hst_lt _ st.point Rrep (ω ⟨m, hm⟩)).mp
              (Bool.eq_false_iff.mpr hsucc)
          exact (mem_noFalseEliminationEvent_iff X hXne hXclosed hXconv μ L f contract pgReduce
            stageCost B R₀ K Rrep bias admC admPG y₀ pool₀).mp hgood ⟨m, hm⟩ hact hadm hfail
      · exact not_isBlockAdmissible_of_failed_block bias admC admPG y₀ pool₀ hgood m
          (Nat.le_of_succ_le hm) br hbr hf

/-- On `noFalseEliminationEvent`, any oracle `ν₀ ∈ pool₀` that is block-admissible for every block
`(s, t)` with `s < t ≤ K` is never eliminated from the pool. -/
theorem mem_pool_of_universal_blockAdmissible (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ}
    {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp}
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ n)
    {ν₀ : ι} (hν₀_mem : ν₀ ∈ pool₀)
    (hν₀_adm : ∀ s t, s < t → t ≤ K → IsBlockAdmissible admC admPG R₀ s t (bias ν₀)) :
    ∀ m (hm : m ≤ n),
      ν₀ ∈ (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm).pool
  | 0, _ => hν₀_mem
  | m + 1, hm => by
      set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      have ih := mem_pool_of_universal_blockAdmissible bias admC admPG y₀ pool₀ hgood hν₀_mem
        hν₀_adm m (Nat.le_of_succ_le hm)
      change ν₀ ∈ (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        st (ω ⟨m, hm⟩)).pool
      dsimp only [budgetedStep]
      split_ifs with hact hsucc
      · exact ih
      · refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ih⟩
        set lam := selectBlockOracle st.pool stageCost st.level hact.2
        have hst_lt := planBlockEndpoint_gt st.pool stageCost B hact.1 lam
        have ht_le := planBlockEndpoint_le st.pool stageCost B hact.1 lam
        have hadm : IsBlockAdmissible admC admPG R₀ st.level
            (planBlockEndpoint st.pool stageCost B K st.level lam) (bias lam) := by
          rw [← heq]; exact hν₀_adm st.level _ (heq ▸ hst_lt) (heq ▸ ht_le)
        have hfail := (seqBlockOutcome_succeeded_eq_false_iff X hXne hXclosed hXconv μ L f
          contract pgReduce R₀ hst_lt lam st.point Rrep (ω ⟨m, hm⟩)).mp
            (Bool.eq_false_iff.mpr hsucc)
        exact (mem_noFalseEliminationEvent_iff X hXne hXclosed hXconv μ L f contract pgReduce
          stageCost B R₀ K Rrep bias admC admPG y₀ pool₀).mp hgood ⟨m, hm⟩ hact hadm hfail
      · exact ih

end BudgetedAlgorithm

/-! ### 2. Product measure and Proposition 2 -/

/-- Product probability measure on `Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp` for `n` outer-loop
blocks of Algorithm 3. -/
noncomputable def algMeasure {Ωs Ωp : Type u} [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (νs : Measure Ωs) (νp : Measure Ωp) (n Rrep : ℕ) :
    Measure (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin Rrep ↦ blockTrialMeasure νs νp

/-- Definitional unfolding of `algMeasure`. -/
theorem algMeasure_def {Ωs Ωp : Type u} [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (νs : Measure Ωs) (νp : Measure Ωp) (n Rrep : ℕ) :
    algMeasure νs νp n Rrep =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin Rrep ↦ blockTrialMeasure νs νp := by rfl

/-- Probability measure instance for `algMeasure`. -/
instance instIsProbabilityMeasureAlgMeasure {Ωs Ωp : Type u}
    [MeasurableSpace Ωs] [MeasurableSpace Ωp] (νs : Measure Ωs) (νp : Measure Ωp)
    [IsProbabilityMeasure νs] [IsProbabilityMeasure νp] (n Rrep : ℕ) :
    IsProbabilityMeasure (algMeasure νs νp n Rrep) := by
  dsimp only [algMeasure]; infer_instance

section BudgetedTheory

variable {d : ℕ} {ι : Type*} [DecidableEq ι] {Ωs Ωp : Type u}
  {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {μ L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {contract : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωs → EuclideanSpace ℝ (Fin d)}
  {pgReduce : ι → EuclideanSpace ℝ (Fin d) → ℝ → Ωp → EuclideanSpace ℝ (Fin d)}

/-- Deterministic step-by-step invariants of `budgetedRun`: level bound, pool containment,
feasibility, Lemma 1 certified squared-distance invariant, potential decrease, active block count,
and succeeded/failed block counts. -/
theorem budgetedRun_state_invariants (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hmemC : ∀ lam y R ωs, y ∈ X → contract lam y R ωs ∈ X)
    (hmemPG : ∀ lam y R ωp, y ∈ X → pgReduce lam y R ωp ∈ X)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    (pool₀ : Finset ι) {n : ℕ} (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) :
    ∀ m (hm : m ≤ n),
      let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm
      st.level ≤ K ∧ st.pool ⊆ pool₀ ∧ st.point ∈ X ∧
        ‖st.point - xStar‖ ^ 2 ≤ stageRadiusSq R₀ st.level ∧
        st.blocks.length + ((K - st.level) + st.pool.card) ≤ K + pool₀.card ∧
        (st.level < K ∧ st.pool.Nonempty → st.blocks.length = m) ∧
        (st.blocks.filter (·.succeeded)).length ≤ st.level ∧
        (st.blocks.filter (!·.succeeded)).length + st.pool.card = pool₀.card
  | 0, _ => ⟨Nat.zero_le K, Finset.Subset.rfl, hy₀_mem, by simpa [stageRadiusSq_def] using hy₀_sq,
      by simp [budgetedRun], fun _ ↦ rfl, Nat.zero_le 0, by simp [budgetedRun]⟩
  | m + 1, hm => by
      have ih := budgetedRun_state_invariants hf hxStar hmin hmemC hmemPG stageCost B hR₀ K Rrep
        hy₀_mem hy₀_sq pool₀ ω m (Nat.le_of_succ_le hm)
      set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      have hst_eq : budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m (Nat.le_of_succ_le hm) = st := by rfl
      dsimp only
      rw [budgetedRun_succ, hst_eq]
      by_cases hact : st.level < K ∧ st.pool.Nonempty
      · rw [budgetedStep_of_active X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep hact]
        dsimp only
        set lam := selectBlockOracle st.pool stageCost st.level hact.2
        set t := planBlockEndpoint st.pool stageCost B K st.level lam
        set out := seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t
          lam st.point Rrep (ω ⟨m, hm⟩)
        have hst_lt : st.level < t := planBlockEndpoint_gt st.pool stageCost B hact.1 lam
        have ht_le : t ≤ K := planBlockEndpoint_le st.pool stageCost B hact.1 lam
        have hspec := seqBlockOutcome_spec X hXne hXclosed hXconv μ L f contract pgReduce R₀
          hst_lt lam st.point Rrep (ω ⟨m, hm⟩)
        have hbl_ge : st.level ≤ out.bestLevel := hspec.1
        have hbl_le : out.bestLevel ≤ t := hspec.2.1
        have hpt_mem : out.bestPoint ∈ X := by
          rcases hspec.2.2.2.2 with ⟨_, hbp⟩ | ⟨r, _, _, hbp⟩
          · exact hbp ▸ ih.2.2.1
          · exact hbp ▸ blockRun_mem hmemC hmemPG R₀ st.level t lam ih.2.2.1 _
        have hpt_sq : ‖out.bestPoint - xStar‖ ^ 2 ≤ stageRadiusSq R₀ out.bestLevel := by
          rcases hspec.2.2.2.2 with ⟨hbl, hbp⟩ | ⟨r, hsl, hbl, hbp⟩
          · rw [hbl, hbp]; exact ih.2.2.2.1
          · rw [hbl, hbp]
            exact norm_sub_opt_sq_le_stageRadiusSq_of_lt_certifiedLevel hXne hXclosed hXconv hf
              hxStar hmin hR₀ hsl
        split_ifs with hsucc
        · have hbl_eq : out.bestLevel = t := hspec.2.2.2.1.mp hsucc
          refine ⟨ht_le, ih.2.1, hpt_mem, by dsimp only; rw [← hbl_eq]; exact hpt_sq,
            by simp only [List.length_append, List.length_singleton]; omega,
            fun _ ↦ by simp only [List.length_append, List.length_singleton, ih.2.2.2.2.2.1 hact],
            by simp only [List.filter_append, List.filter_cons, List.filter_nil, hsucc, ↓reduceIte,
              List.length_append, List.length_cons, List.length_nil]; omega,
            by simp only [List.filter_append, List.filter_cons, List.filter_nil, hsucc,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil,
              add_zero]
               exact ih.2.2.2.2.2.2.2⟩
        · have hcard : (st.pool.erase lam).card + 1 = st.pool.card :=
            Finset.card_erase_add_one (selectBlockOracle_mem st.pool stageCost st.level hact.2)
          have hsucc_f : out.succeeded = false := Bool.eq_false_iff.mpr hsucc
          refine ⟨hbl_le.trans ht_le, (Finset.erase_subset lam st.pool).trans ih.2.1,
            hpt_mem, hpt_sq,
            by simp only [List.length_append, List.length_singleton]; omega,
            fun _ ↦ by simp only [List.length_append, List.length_singleton, ih.2.2.2.2.2.1 hact],
            by simp only [List.filter_append, List.filter_cons, List.filter_nil, hsucc_f,
              Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil, add_zero]
               exact ih.2.2.2.2.2.2.1.trans hbl_ge,
            by simp only [List.filter_append, List.filter_cons, List.filter_nil, hsucc_f,
              Bool.not_false, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
               omega⟩
      · rw [budgetedStep_of_inactive X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep hact]
        exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, fun h ↦ absurd h hact,
          ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2⟩

/-- After `K + pool₀.card` outer-loop steps, Algorithm 3 has deterministically terminated:
either certified level `K` is reached or the oracle pool is empty. -/
theorem budgetedRun_terminates (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hmemC : ∀ lam y R ωs, y ∈ X → contract lam y R ωs ∈ X)
    (hmemPG : ∀ lam y R ωp, y ∈ X → pgReduce lam y R ωp ∈ X)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    (pool₀ : Finset ι) (ω : Fin (K + pool₀.card) → Fin Rrep → BlockTrialSpace Ωs Ωp) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω (K + pool₀.card) le_rfl
    st.level = K ∨ st.pool = ∅ := by
  have hinv := budgetedRun_state_invariants hXne hXclosed hXconv hf hxStar hmin hmemC hmemPG
    stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω (K + pool₀.card) le_rfl
  dsimp only; by_contra hne; push Not at hne
  have hlen := hinv.2.2.2.2.2.1 ⟨lt_of_le_of_ne hinv.1 hne.1, hne.2⟩
  have hpot := hinv.2.2.2.2.1; omega

/-- Total block count and total trusted-gradient evaluation bounds at any prefix `m ≤ n`. -/
theorem budgetedRun_total_trials_le (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (hmemC : ∀ lam y R ωs, y ∈ X → contract lam y R ωs ∈ X)
    (hmemPG : ∀ lam y R ωp, y ∈ X → pgReduce lam y R ωp ∈ X)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    (pool₀ : Finset ι) {n : ℕ} (ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp)
    (m : ℕ) (hm : m ≤ n) :
    let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm
    st.blocks.length ≤ K + pool₀.card ∧
      (st.blocks.map (·.trialsUsed)).sum ≤ (K + pool₀.card) * Rrep := by
  have hinv := budgetedRun_state_invariants hXne hXclosed hXconv hf hxStar hmin hmemC hmemPG
    stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω m hm
  have hmem := (budgetedRun_mem_blocks X hXne hXclosed hXconv μ L f contract pgReduce stageCost
    B R₀ K Rrep y₀ pool₀ ω m hm).2.1
  have hlen : (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω m hm).blocks.length ≤ K + pool₀.card := by omega
  have hsum_le : ∀ l : List (BlockRecord ι),
      (∀ br ∈ l, br.trialsUsed ≤ Rrep) → (l.map (·.trialsUsed)).sum ≤ l.length * Rrep := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have := h a (List.mem_cons_self ..); have := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
        omega
  exact ⟨hlen, (hsum_le _ fun br hbr ↦ (hmem br hbr).2.2.2.2.2.2.2.2.2.2.2).trans
    (Nat.mul_le_mul_right Rrep hlen)⟩

private lemma measurable_piecewise_finset {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (S : Finset α) {tag : Ω → α}
    (htag_mem : ∀ ω, tag ω ∈ S) (htag_meas : ∀ a ∈ S, MeasurableSet {ω | tag ω = a})
    {g : Ω → β} (hg : ∀ a ∈ S, ∃ h : Ω → β, Measurable h ∧ ∀ ω, tag ω = a → g ω = h ω) :
    Measurable g := by
  classical
  have hAux : ∀ T : Finset α, (∀ a ∈ T, MeasurableSet {ω | tag ω = a}) →
      (∀ a ∈ T, ∃ h : Ω → β, Measurable h ∧ ∀ ω, tag ω = a → g ω = h ω) →
      ∀ base : Ω → β, Measurable base → Measurable (fun ω ↦ if tag ω ∈ T then g ω else base ω) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ _ base hbase; simpa using hbase
    | insert a T _ ih =>
        intro htm hfg base hbase
        obtain ⟨h, hh, hgh⟩ := hfg a (Finset.mem_insert_self a T)
        have hrest := ih (fun x hx ↦ htm x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)) base hbase
        have hEq : (fun ω ↦ if tag ω ∈ insert a T then g ω else base ω) =
            fun ω ↦ if tag ω = a then h ω else if tag ω ∈ T then g ω else base ω := by
          ext ω; by_cases heq : tag ω = a <;> simp [Finset.mem_insert, heq, hgh ω]
        exact hEq ▸ Measurable.ite (htm a (Finset.mem_insert_self a T)) hh hrest
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne; obtain ⟨h₀, hh₀, _⟩ := hg a₀ ha₀
    simpa [htag_mem] using hAux S htag_meas hg h₀ hh₀
  · intro U _; convert MeasurableSet.empty; ext ω; exact False.elim (hne ⟨tag ω, htag_mem ω⟩)

private lemma budgetedRun_measurable [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (hf : IsSmoothStronglyConvex μ L f)
    (hmeasC : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω))
    (hmeasPG : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ pgReduce lam y R ω))
    (stageCost : ι → ℕ → ℝ) (B R₀ : ℝ) (K Rrep : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) {n : ℕ} :
    ∀ m (hm : m ≤ n),
      let st := fun ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp ↦
        budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m hm
      (∀ ω, (st ω).level ≤ K ∧ (st ω).pool ⊆ pool₀) ∧
      (∀ s P, MeasurableSet {ω | (st ω).level = s ∧ (st ω).pool = P}) ∧
      Measurable (fun ω ↦ (st ω).point)
  | 0, _ => ⟨fun _ ↦ ⟨Nat.zero_le K, Finset.Subset.rfl⟩,
      fun s P ↦ by by_cases h : 0 = s ∧ pool₀ = P <;> simp [budgetedRun, h], measurable_const⟩
  | m + 1, hm => by
      obtain ⟨hbnd, hset, hpt⟩ := budgetedRun_measurable hf hmeasC hmeasPG stageCost B R₀ K Rrep
        y₀ pool₀ m (Nat.le_of_succ_le hm)
      set prev := fun ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp ↦
        budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m (Nat.le_of_succ_le hm)
      set S : Finset (ℕ × Finset ι) := (Finset.range (K + 1)) ×ˢ pool₀.powerset
      have htag_mem : ∀ ω, ((prev ω).level, (prev ω).pool) ∈ S := fun ω ↦
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbnd ω).1),
          Finset.mem_powerset.mpr (hbnd ω).2⟩
      have htag_meas : ∀ a ∈ S, MeasurableSet {ω | ((prev ω).level, (prev ω).pool) = a} :=
        fun ⟨s, P⟩ _ ↦ by simpa [Prod.mk.injEq] using hset s P
      have hbranch : ∀ s P, (hact : s < K ∧ P.Nonempty) →
          let lam := selectBlockOracle P stageCost s hact.2
          let t := planBlockEndpoint P stageCost B K s lam
          let out := fun ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp ↦
            seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam
              (prev ω).point Rrep (ω ⟨m, hm⟩)
          Measurable (fun ω ↦ (out ω).bestLevel) ∧ Measurable (fun ω ↦ (out ω).bestPoint) ∧
            Measurable (fun ω ↦ (out ω).succeeded) := fun s P hact ↦
        measurable_seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce hf hmeasC
          hmeasPG R₀ s _ _ Rrep hpt (measurable_pi_apply (⟨m, hm⟩ : Fin n))
      refine ⟨fun ω ↦ ?_, fun s' P' ↦ ?_, ?_⟩
      · change (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
            (prev ω) (ω ⟨m, hm⟩)).level ≤ K ∧
          (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
            (prev ω) (ω ⟨m, hm⟩)).pool ⊆ pool₀
        by_cases hact : (prev ω).level < K ∧ (prev ω).pool.Nonempty
        · rw [budgetedStep_of_active X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
            K Rrep hact]
          dsimp only
          set lam := selectBlockOracle (prev ω).pool stageCost (prev ω).level hact.2
          have hst_lt := planBlockEndpoint_gt (prev ω).pool stageCost B hact.1 lam
          have ht_le := planBlockEndpoint_le (prev ω).pool stageCost B hact.1 lam
          have hspec := seqBlockOutcome_spec X hXne hXclosed hXconv μ L f contract pgReduce R₀
            hst_lt lam (prev ω).point Rrep (ω ⟨m, hm⟩)
          split_ifs
          · exact ⟨ht_le, (hbnd ω).2⟩
          · exact ⟨hspec.2.1.trans ht_le, (Finset.erase_subset _ _).trans (hbnd ω).2⟩
        · rw [budgetedStep_of_inactive X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
            K Rrep hact]
          exact hbnd ω
      · have hEq : {ω | (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
            K Rrep y₀ pool₀ ω (m + 1) hm).level = s' ∧
            (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
            K Rrep y₀ pool₀ ω (m + 1) hm).pool = P'} =
            ⋃ a ∈ S, {ω | ((prev ω).level, (prev ω).pool) = a} ∩
              {ω | (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
                K Rrep ⟨a.1, (prev ω).point, a.2, []⟩ (ω ⟨m, hm⟩)).level = s' ∧
                (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
                K Rrep ⟨a.1, (prev ω).point, a.2, []⟩ (ω ⟨m, hm⟩)).pool = P'} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          refine ⟨fun h ↦ ⟨((prev ω).level, (prev ω).pool), htag_mem ω, rfl, ?_⟩,
            fun ⟨⟨s, P⟩, _, htag, h⟩ ↦ ?_⟩
          · change (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prev ω) (ω ⟨m, hm⟩)).level = s' ∧
              (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prev ω) (ω ⟨m, hm⟩)).pool = P' at h
            dsimp only [budgetedStep] at h ⊢; split_ifs at h ⊢ <;> exact h
          · obtain ⟨hs, hP⟩ := Prod.mk.inj htag
            change (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prev ω) (ω ⟨m, hm⟩)).level = s' ∧
              (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prev ω) (ω ⟨m, hm⟩)).pool = P'
            cases hst : prev ω
            simp only [hst] at hs hP h ⊢
            subst hs; subst hP
            dsimp only [budgetedStep] at h ⊢; split_ifs at h ⊢ <;> exact h
        rw [hEq]
        refine Finset.measurableSet_biUnion S fun ⟨s, P⟩ ha ↦
          MeasurableSet.inter (htag_meas (s, P) ha) ?_
        by_cases hact : s < K ∧ P.Nonempty
        · obtain ⟨hbl, _, hs⟩ := hbranch s P hact
          set lam := selectBlockOracle P stageCost s hact.2
          set t := planBlockEndpoint P stageCost B K s lam
          set out := fun ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp ↦
            seqBlockOutcome X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t lam
              (prev ω).point Rrep (ω ⟨m, hm⟩)
          have hsplit : {ω | (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost
              B R₀ K Rrep ⟨s, (prev ω).point, P, []⟩ (ω ⟨m, hm⟩)).level = s' ∧
              (budgetedStep X hXne hXclosed hXconv μ L f contract pgReduce stageCost
              B R₀ K Rrep ⟨s, (prev ω).point, P, []⟩ (ω ⟨m, hm⟩)).pool = P'} =
              ({ω | (out ω).succeeded = true} ∩ {ω | t = s' ∧ P = P'}) ∪
              ({ω | (out ω).succeeded = false} ∩
                ({ω | (out ω).bestLevel = s'} ∩ {ω | P.erase lam = P'})) := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
            rw [budgetedStep_of_active X hXne hXclosed hXconv μ L f contract pgReduce stageCost
              B R₀ K Rrep (state := ⟨s, (prev ω).point, P, []⟩) hact]
            dsimp only
            cases h : (out ω).succeeded <;> simp [lam, t, out]
          rw [hsplit]
          exact MeasurableSet.union
            (MeasurableSet.inter (measurableSet_eq_fun hs measurable_const)
              (by by_cases h : t = s' ∧ P = P' <;> simp [h]))
            (MeasurableSet.inter (measurableSet_eq_fun hs measurable_const)
              (MeasurableSet.inter (measurableSet_eq_fun hbl measurable_const)
                (by by_cases h : P.erase lam = P' <;> simp [h])))
        · simp only [budgetedStep_of_inactive X hXne hXclosed hXconv μ L f contract pgReduce
            stageCost B R₀ K Rrep (state := ⟨s, _, P, []⟩) hact]
          by_cases h : s = s' ∧ P = P' <;> simp [h]
      · refine measurable_piecewise_finset S htag_mem htag_meas fun ⟨s, P⟩ _ ↦ ?_
        by_cases hact : s < K ∧ P.Nonempty
        · obtain ⟨_, hbp, _⟩ := hbranch s P hact
          refine ⟨_, hbp, fun ω htag ↦ ?_⟩
          obtain ⟨hs, hP⟩ := Prod.mk.inj htag
          change (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prev ω) (ω ⟨m, hm⟩)).point = _
          cases hst : prev ω
          simp only [hst] at hs hP ⊢
          subst hs; subst hP
          rw [budgetedStep_of_active X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
            K Rrep hact]
          dsimp only; split_ifs <;> rfl
        · refine ⟨fun ω ↦ (prev ω).point, hpt, fun ω htag ↦ ?_⟩
          obtain ⟨hs, hP⟩ := Prod.mk.inj htag
          change (budgetedStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prev ω) (ω ⟨m, hm⟩)).point = _
          cases hst : prev ω
          simp only [hst] at hs hP ⊢
          subst hs; subst hP
          rw [budgetedStep_of_inactive X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
            K Rrep hact]

/-- Measurability of `blockFalseElimEvent` and `noFalseEliminationEvent`. -/
theorem measurableSet_noFalseEliminationEvent [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    (hf : IsSmoothStronglyConvex μ L f) (bias : ι → ℝ) (admC admPG : ℝ → ℝ → Prop)
    (hmeasC : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ contract lam y R ω))
    (hmeasPG : ∀ lam R, Measurable (Function.uncurry fun y ω ↦ pgReduce lam y R ω))
    (stageCost : ι → ℕ → ℝ) (B R₀ : ℝ) (K Rrep : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (pool₀ : Finset ι) (n : ℕ) :
    (∀ b : Fin n, MeasurableSet (blockFalseElimEvent X hXne hXclosed hXconv μ L f contract
      pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ b)) ∧
    MeasurableSet (noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract
      pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ n) := by
  have hEb : ∀ b : Fin n, MeasurableSet (blockFalseElimEvent X hXne hXclosed hXconv μ L f contract
      pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ b) := fun b ↦ by
    obtain ⟨hbnd, hset, hpt⟩ := budgetedRun_measurable hXne hXclosed hXconv hf hmeasC hmeasPG
      stageCost B R₀ K Rrep y₀ pool₀ b.1 b.2.le
    set prev := fun ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp ↦
      budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω b.1 b.2.le
    set S : Finset (ℕ × Finset ι) := (Finset.range (K + 1)) ×ˢ pool₀.powerset
    have hEq : blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ b =
        ⋃ a ∈ S, {ω | (prev ω).level = a.1 ∧ (prev ω).pool = a.2} ∩
          {ω | ∃ hact : a.1 < K ∧ a.2.Nonempty,
            let lam := selectBlockOracle a.2 stageCost a.1 hact.2
            let t := planBlockEndpoint a.2 stageCost B K a.1 lam
            IsBlockAdmissible admC admPG R₀ a.1 t (bias lam) ∧
              seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ a.1 t lam
                (prev ω).point Rrep (ω b)} := by
      ext ω; simp only [blockFalseElimEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨((prev ω).level, (prev ω).pool),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbnd ω).1),
          Finset.mem_powerset.mpr (hbnd ω).2⟩, ⟨rfl, rfl⟩, h⟩,
        fun ⟨⟨s, P⟩, _, ⟨hs, hP⟩, h⟩ ↦ ?_⟩
      let Q : BudgetedState d ι → Prop := fun st ↦
        ∃ hact : st.level < K ∧ st.pool.Nonempty,
          let lam := selectBlockOracle st.pool stageCost st.level hact.2
          let t := planBlockEndpoint st.pool stageCost B K st.level lam
          IsBlockAdmissible admC admPG R₀ st.level t (bias lam) ∧
            seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t lam
              st.point Rrep (ω b)
      have heq_st : (⟨s, (prev ω).point, P, (prev ω).blocks⟩ : BudgetedState d ι) = prev ω := by
        cases hst : prev ω; simp only [hst] at hs hP; subst hs; subst hP; rfl
      change Q (prev ω)
      exact heq_st ▸ (h : Q ⟨s, (prev ω).point, P, (prev ω).blocks⟩)
    rw [hEq]
    refine Finset.measurableSet_biUnion S fun ⟨s, P⟩ _ ↦ MeasurableSet.inter (hset s P) ?_
    by_cases hact : s < K ∧ P.Nonempty
    · set lam := selectBlockOracle P stageCost s hact.2
      set t := planBlockEndpoint P stageCost B K s lam
      by_cases hadm : IsBlockAdmissible admC admPG R₀ s t (bias lam)
      · have hfail_eq : {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp |
            ∃ hact' : s < K ∧ P.Nonempty,
              let lam' := selectBlockOracle P stageCost s hact'.2
              let t' := planBlockEndpoint P stageCost B K s lam'
              IsBlockAdmissible admC admPG R₀ s t' (bias lam') ∧
                seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t' lam'
                  (prev ω).point Rrep (ω b)} =
            ⋂ r : Fin Rrep, {ω | certifiedLevel X hXne hXclosed hXconv μ L f R₀ s t
              (blockRun contract pgReduce R₀ s t lam (prev ω).point (ω b r)) < t} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, seqBlockFail_iff]
          exact ⟨fun ⟨_, _, hf⟩ ↦ hf, fun hf ↦ ⟨hact, hadm, hf⟩⟩
        rw [hfail_eq]
        exact MeasurableSet.iInter fun r ↦ measurableSet_lt
          ((measurable_certifiedLevel X hXne hXclosed hXconv hf R₀ s t).comp
            ((measurable_blockRun_uncurry hmeasC hmeasPG R₀ s t lam).comp
              (hpt.prodMk ((measurable_pi_apply r).comp (measurable_pi_apply b)))))
          measurable_const
      · have hemp : {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp |
            ∃ hact' : s < K ∧ P.Nonempty,
              let lam' := selectBlockOracle P stageCost s hact'.2
              let t' := planBlockEndpoint P stageCost B K s lam'
              IsBlockAdmissible admC admPG R₀ s t' (bias lam') ∧
                seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t' lam'
                  (prev ω).point Rrep (ω b)} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, h, _⟩; exact hadm h
        exact hemp ▸ MeasurableSet.empty
    · have hemp : {ω : Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp |
          ∃ hact' : s < K ∧ P.Nonempty,
            let lam' := selectBlockOracle P stageCost s hact'.2
            let t' := planBlockEndpoint P stageCost B K s lam'
            IsBlockAdmissible admC admPG R₀ s t' (bias lam') ∧
              seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ s t' lam'
                (prev ω).point Rrep (ω b)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, _⟩; exact hact h
      exact hemp ▸ MeasurableSet.empty
  exact ⟨hEb, (MeasurableSet.iUnion hEb).compl⟩

/-- Union-bound probability estimate for `noFalseEliminationEventᶜ`:
`P_alg.real (noFalseEliminationEventᶜ) ≤ n * (1 / 4) ^ Rrep`. -/
theorem noFalseEliminationEvent_compl_measureReal_le [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop} {T Ttilde : ℝ → ι → ℝ}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hsubPG : IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde
      pgReduce)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    (pool₀ : Finset ι) (n : ℕ) :
    (algMeasure νs νp n Rrep).real
      (noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ n)ᶜ ≤ (n : ℝ) * (1 / 4 : ℝ) ^ Rrep := by
  set μBlock : Measure (Fin Rrep → BlockTrialSpace Ωs Ωp) :=
    Measure.pi fun _ : Fin Rrep ↦ blockTrialMeasure νs νp
  have hmeas := measurableSet_noFalseEliminationEvent hXne hXclosed hXconv hf bias admC admPG
    hsubC.measurable_uncurry hsubPG.measurable_uncurry stageCost B R₀ K Rrep y₀ pool₀ n
  have hEb_le : ∀ b : Fin n,
      (algMeasure νs νp n Rrep) (blockFalseElimEvent X hXne hXclosed hXconv μ L f contract
        pgReduce stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ b) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ Rrep) := fun b ↦ by
    have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ↦ μBlock) b
    dsimp only [algMeasure]
    rw [← hmp.measure_preimage (hmeas.1 b).nullMeasurableSet,
      Measure.prod_apply (hmp.measurable (hmeas.1 b))]
    calc ∫⁻ ω₁, μBlock (Prod.mk ω₁ ⁻¹'
            ((fun q : (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) ×
                (Fin Rrep → BlockTrialSpace Ωs Ωp) ↦ Function.update q.1 b q.2) ⁻¹'
              blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
                B R₀ K Rrep bias admC admPG y₀ pool₀ b)) ∂(Measure.pi fun _ : Fin n ↦ μBlock)
        ≤ ∫⁻ _, ENNReal.ofReal ((1 / 4 : ℝ) ^ Rrep) ∂(Measure.pi fun _ : Fin n ↦ μBlock) := by
          refine lintegral_mono fun ω₁ ↦ ?_
          set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
            y₀ pool₀ ω₁ b.1 b.2.le
          have hfiber : ∀ ω₂, (ω₂ ∈ Prod.mk ω₁ ⁻¹'
                ((fun q : (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) ×
                    (Fin Rrep → BlockTrialSpace Ωs Ωp) ↦ Function.update q.1 b q.2) ⁻¹'
                  blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
                    B R₀ K Rrep bias admC admPG y₀ pool₀ b)) ↔
              (∃ hact : st.level < K ∧ st.pool.Nonempty,
                let lam := selectBlockOracle st.pool stageCost st.level hact.2
                let t := planBlockEndpoint st.pool stageCost B K st.level lam
                IsBlockAdmissible admC admPG R₀ st.level t (bias lam) ∧
                  seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t lam
                    st.point Rrep ω₂) := fun ω₂ ↦ by
            simp only [Set.mem_preimage, blockFalseElimEvent, Set.mem_ofPred_eq,
              budgetedRun_update_of_le X hXne hXclosed hXconv μ L f contract pgReduce stageCost
                B R₀ K Rrep y₀ pool₀ ω₁ b ω₂ b.1 b.2.le le_rfl, Function.update_self, st]
          by_cases hcond : ∃ hact : st.level < K ∧ st.pool.Nonempty,
              let lam := selectBlockOracle st.pool stageCost st.level hact.2
              let t := planBlockEndpoint st.pool stageCost B K st.level lam
              IsBlockAdmissible admC admPG R₀ st.level t (bias lam)
          · obtain ⟨hact, hadm⟩ := hcond
            set lam := selectBlockOracle st.pool stageCost st.level hact.2
            set t := planBlockEndpoint st.pool stageCost B K st.level lam
            have hset_eq : Prod.mk ω₁ ⁻¹'
                ((fun q : (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) ×
                    (Fin Rrep → BlockTrialSpace Ωs Ωp) ↦ Function.update q.1 b q.2) ⁻¹'
                  blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
                    B R₀ K Rrep bias admC admPG y₀ pool₀ b) =
                {ω₂ | seqBlockFail X hXne hXclosed hXconv μ L f contract pgReduce R₀ st.level t
                  lam st.point Rrep ω₂} := by
              ext ω₂; rw [hfiber]; exact ⟨fun ⟨_, _, hf⟩ ↦ hf, fun hf ↦ ⟨hact, hadm, hf⟩⟩
            rw [hset_eq]
            have hinv := budgetedRun_state_invariants hXne hXclosed hXconv hf hxStar hmin
              hsubC.mem_X hsubPG.mem_X stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω₁ b.1 b.2.le
            have hseq := sequential_block_certification hXne hXclosed hXconv hsubC hsubPG hadm
              (planBlockEndpoint_gt st.pool stageCost B hact.1 lam) hR₀ hf.mu_pos
              hinv.2.2.1 hinv.2.2.2.1 Rrep
            rw [← ENNReal.ofReal_toReal (measure_ne_top μBlock _)]
            exact ENNReal.ofReal_le_ofReal hseq.1
          · have hset_eq : Prod.mk ω₁ ⁻¹'
                ((fun q : (Fin n → Fin Rrep → BlockTrialSpace Ωs Ωp) ×
                    (Fin Rrep → BlockTrialSpace Ωs Ωp) ↦ Function.update q.1 b q.2) ⁻¹'
                  blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
                    B R₀ K Rrep bias admC admPG y₀ pool₀ b) = ∅ := by
              ext ω₂; rw [hfiber]; simp only [Set.mem_empty_iff_false, iff_false]
              rintro ⟨hact, hadm, _⟩; exact hcond ⟨hact, hadm⟩
            rw [hset_eq, measure_empty]; exact zero_le
      _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ Rrep) := by rw [lintegral_const, measure_univ, mul_one]
  rw [noFalseEliminationEvent, compl_compl, measureReal_def]
  have hunion : (algMeasure νs νp n Rrep)
      (⋃ b : Fin n, blockFalseElimEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ b) ≤
      (n : ENNReal) * ENNReal.ofReal ((1 / 4 : ℝ) ^ Rrep) :=
    (measure_iUnion_fintype_le _ _).trans <|
      (Finset.sum_le_sum fun b _ ↦ hEb_le b).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hfin : (n : ENNReal) * ENNReal.ofReal ((1 / 4 : ℝ) ^ Rrep) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono hfin hunion).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)])

/-- High-probability lower bound `1 - δ ≤ P_alg.real noFalseEliminationEvent` whenever
`Nat.ceil (Real.logb 4 (n / δ)) ≤ Rrep` (`0 < δ`, `0 < n`). -/
theorem noFalseEliminationEvent_measureReal_ge [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop} {T Ttilde : ℝ → ι → ℝ}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hsubPG : IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde
      pgReduce)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 < δ)
    (K Rrep : ℕ) {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X)
    (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2) (pool₀ : Finset ι) {n : ℕ} (hn : 0 < n)
    (hRrep : Nat.ceil (Real.logb 4 ((n : ℝ) / δ)) ≤ Rrep) :
    1 - δ ≤ (algMeasure νs νp n Rrep).real
      (noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
        B R₀ K Rrep bias admC admPG y₀ pool₀ n) := by
  have hmeas := (measurableSet_noFalseEliminationEvent hXne hXclosed hXconv hf bias admC admPG
    hsubC.measurable_uncurry hsubPG.measurable_uncurry stageCost B R₀ K Rrep y₀ pool₀ n).2
  have hcompl := noFalseEliminationEvent_compl_measureReal_le hXne hXclosed hXconv hf hxStar hmin
    hsubC hsubPG stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) / δ ≤ (4 : ℝ) ^ Rrep := by
    calc (n : ℝ) / δ = (4 : ℝ) ^ (Real.logb 4 ((n : ℝ) / δ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hn_pos hδ)).symm
      _ ≤ (4 : ℝ) ^ (Rrep : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            ((Nat.le_ceil _).trans (Nat.cast_le.mpr hRrep))
      _ = (4 : ℝ) ^ Rrep := Real.rpow_natCast 4 Rrep
  have hδ_le : (n : ℝ) * (1 / 4 : ℝ) ^ Rrep ≤ δ := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hδ).mp hpow]
  have hadd := measureReal_add_measureReal_compl (μ := algMeasure νs νp n Rrep) hmeas
  rw [probReal_univ] at hadd; linarith

/-- On `noFalseEliminationEvent`, availability of a block-admissible oracle in every unfinished
nonempty pool ensures that Algorithm 3 terminates at certified level `K`. -/
theorem budgetedRun_level_eq_of_avail (hf : IsSmoothStronglyConvex μ L f)
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop}
    (hmemC : ∀ lam y R ωs, y ∈ X → contract lam y R ωs ∈ X)
    (hmemPG : ∀ lam y R ωp, y ∈ X → pgReduce lam y R ωp ∈ X)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (K Rrep : ℕ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    {pool₀ : Finset ι} (hpool₀ : pool₀.Nonempty)
    {ω : Fin (K + pool₀.card) → Fin Rrep → BlockTrialSpace Ωs Ωp}
    (hgood : ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ (K + pool₀.card))
    (havail : ∀ m (hm : m ≤ K + pool₀.card),
      let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm
      st.level < K → st.pool.Nonempty →
        ∃ ν ∈ st.pool,
          IsBlockAdmissible admC admPG R₀ st.level
            (planBlockEndpoint st.pool stageCost B K st.level ν) (bias ν)) :
    (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
      y₀ pool₀ ω (K + pool₀.card) le_rfl).level = K := by
  have hnonempty : ∀ m (hm : m ≤ K + pool₀.card),
      (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm).level < K →
      (budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
        y₀ pool₀ ω m hm).pool.Nonempty := by
    intro m; induction m with
    | zero => intro _ _; exact hpool₀
    | succ m ih =>
        intro hm hlt_succ
        set st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀ K Rrep
          y₀ pool₀ ω m (Nat.le_of_succ_le hm)
        dsimp only [budgetedRun, budgetedStep] at hlt_succ ⊢
        split_ifs at hlt_succ ⊢ with hact hsucc
        · exact hact.2
        · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          set lam := selectBlockOracle st.pool stageCost st.level hact.2
          obtain ⟨ν, hν_mem, hν_adm⟩ := havail m (Nat.le_of_succ_le hm) hact.1 hact.2
          have hν_eq : ν = lam := by
            by_contra hne
            exact Finset.notMem_empty ν (hemp ▸ Finset.mem_erase.mpr ⟨hne, hν_mem⟩)
          subst hν_eq
          have hfail := (seqBlockOutcome_succeeded_eq_false_iff X hXne hXclosed hXconv μ L f
            contract pgReduce R₀ (planBlockEndpoint_gt st.pool stageCost B hact.1 lam) lam
            st.point Rrep (ω ⟨m, hm⟩)).mp (Bool.eq_false_iff.mpr hsucc)
          exact (mem_noFalseEliminationEvent_iff X hXne hXclosed hXconv μ L f contract pgReduce
            stageCost B R₀ K Rrep bias admC admPG y₀ pool₀).mp hgood ⟨m, hm⟩ hact hν_adm hfail
        · exact ih (Nat.le_of_succ_le hm) hlt_succ
  rcases budgetedRun_terminates hXne hXclosed hXconv hf hxStar hmin hmemC hmemPG
      stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω with hK | hemp
  · exact hK
  · by_contra hne
    have hinv := budgetedRun_state_invariants hXne hXclosed hXconv hf hxStar hmin hmemC hmemPG
      stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω (K + pool₀.card) le_rfl
    exact (Finset.nonempty_iff_ne_empty.mp
      (hnonempty (K + pool₀.card) le_rfl (lt_of_le_of_ne hinv.1 hne))) hemp

/-- Proposition 2: with `K = ⌈log₂(R₀² / ε)⌉₊` and
`Rrep ≥ ⌈log₄((K + |pool₀|) / δ)⌉₊`, the no-false-elimination event holds with probability at
least `1 - δ`, and on this event Algorithm 3 terminates at certified level `K` with
`‖y - xStar‖² ≤ ε`, at most `K + |pool₀|` total blocks, and at most `(K + |pool₀|) * Rrep`
trusted-gradient evaluations. -/
theorem budgeted_correctness [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop} {T Ttilde : ℝ → ι → ℝ}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hsubPG : IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde
      pgReduce)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ ε δ : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) (hδ : 0 < δ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    {pool₀ : Finset ι} (hpool₀ : pool₀.Nonempty) {Rrep : ℕ}
    (hRrep : Nat.ceil (Real.logb 4
      (((Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) + pool₀.card : ℕ) : ℝ) / δ)) ≤ Rrep)
    (havail : ∀ ω ∈ noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce
      stageCost B R₀ (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) Rrep bias admC admPG y₀ pool₀
      (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) + pool₀.card),
      ∀ m (hm : m ≤ Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) + pool₀.card),
        let st := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) Rrep y₀ pool₀ ω m hm
        st.level < Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) → st.pool.Nonempty →
          ∃ ν ∈ st.pool,
            IsBlockAdmissible admC admPG R₀ st.level
              (planBlockEndpoint st.pool stageCost B (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)))
                st.level ν) (bias ν)) :
    let K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
    let E := noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ (K + pool₀.card)
    1 - δ ≤ (algMeasure νs νp (K + pool₀.card) Rrep).real E ∧
      ∀ ω ∈ E,
        let fin := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep y₀ pool₀ ω (K + pool₀.card) le_rfl
        fin.level = K ∧ ‖fin.point - xStar‖ ^ 2 ≤ ε ∧
          fin.blocks.length ≤ K + pool₀.card ∧
          (fin.blocks.map (·.trialsUsed)).sum ≤ (K + pool₀.card) * Rrep := by
  set K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
  refine ⟨noFalseEliminationEvent_measureReal_ge hXne hXclosed hXconv hf hxStar hmin hsubC hsubPG
    stageCost B hR₀ hδ K Rrep hy₀_mem hy₀_sq pool₀ (Nat.add_pos_right K hpool₀.card_pos) hRrep,
    fun ω hω ↦ ?_⟩
  have hK_eq := budgetedRun_level_eq_of_avail hXne hXclosed hXconv hf hxStar hmin
    hsubC.mem_X hsubPG.mem_X stageCost B hR₀ K Rrep hy₀_mem hy₀_sq hpool₀ hω (havail ω hω)
  have hinv := budgetedRun_state_invariants hXne hXclosed hXconv hf hxStar hmin
    hsubC.mem_X hsubPG.mem_X stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω (K + pool₀.card) le_rfl
  have htri := budgetedRun_total_trials_le hXne hXclosed hXconv hf hxStar hmin
    hsubC.mem_X hsubPG.mem_X stageCost B hR₀ K Rrep hy₀_mem hy₀_sq pool₀ ω (K + pool₀.card) le_rfl
  exact ⟨hK_eq, (hK_eq ▸ hinv.2.2.2.1).trans (stageRadiusSq_ceil_logb_le hR₀ hε), htri.1, htri.2⟩

/-- Trajectory-independent specialization of Proposition 2: if the initial pool `pool₀` contains
at least one oracle `ν₀` that is block-admissible for every block `(s, t)` with `s < t ≤ K`,
then availability holds automatically on `noFalseEliminationEvent`. -/
theorem budgeted_correctness_of_universal_oracle [MeasurableSpace Ωs] [MeasurableSpace Ωp]
    {νs : Measure Ωs} [IsProbabilityMeasure νs] {νp : Measure Ωp} [IsProbabilityMeasure νp]
    (hf : IsSmoothStronglyConvex μ L f) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    {bias : ι → ℝ} {admC admPG : ℝ → ℝ → Prop} {T Ttilde : ℝ → ι → ℝ}
    (hsubC : IsDistanceContractionSubroutine νs X xStar bias admC T contract)
    (hsubPG : IsPGReductionSubroutine νp X hXne hXclosed hXconv μ L f xStar bias admPG Ttilde
      pgReduce)
    (stageCost : ι → ℕ → ℝ) (B : ℝ) {R₀ ε δ : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε) (hδ : 0 < δ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀_mem : y₀ ∈ X) (hy₀_sq : ‖y₀ - xStar‖ ^ 2 ≤ R₀ ^ 2)
    {pool₀ : Finset ι} {Rrep : ℕ}
    (hRrep : Nat.ceil (Real.logb 4
      (((Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) + pool₀.card : ℕ) : ℝ) / δ)) ≤ Rrep)
    (huniv : ∃ ν₀ ∈ pool₀, ∀ s t, s < t → t ≤ Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) →
      IsBlockAdmissible admC admPG R₀ s t (bias ν₀)) :
    let K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
    let E := noFalseEliminationEvent X hXne hXclosed hXconv μ L f contract pgReduce stageCost
      B R₀ K Rrep bias admC admPG y₀ pool₀ (K + pool₀.card)
    1 - δ ≤ (algMeasure νs νp (K + pool₀.card) Rrep).real E ∧
      ∀ ω ∈ E,
        let fin := budgetedRun X hXne hXclosed hXconv μ L f contract pgReduce stageCost B R₀
          K Rrep y₀ pool₀ ω (K + pool₀.card) le_rfl
        fin.level = K ∧ ‖fin.point - xStar‖ ^ 2 ≤ ε ∧
          fin.blocks.length ≤ K + pool₀.card ∧
          (fin.blocks.map (·.trialsUsed)).sum ≤ (K + pool₀.card) * Rrep := by
  obtain ⟨ν₀, hν₀_mem, hν₀_adm⟩ := huniv
  set K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
  refine budgeted_correctness hXne hXclosed hXconv hf hxStar hmin hsubC hsubPG stageCost B
    hR₀ hε hδ hy₀_mem hy₀_sq ⟨ν₀, hν₀_mem⟩ hRrep fun ω hω m hm hlt _ ↦
      ⟨ν₀, mem_pool_of_universal_blockAdmissible X hXne hXclosed hXconv μ L f contract pgReduce
        stageCost B R₀ K Rrep bias admC admPG y₀ pool₀ hω hν₀_mem hν₀_adm m hm,
      hν₀_adm _ _ (planBlockEndpoint_gt _ stageCost B hlt ν₀)
        (planBlockEndpoint_le _ stageCost B hlt ν₀)⟩

end BudgetedTheory

end Papers.arxiv_2610_21139
