module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack as
   Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic Foundations and
   Online Complexity", arXiv:2606.05245 (v2), https://arxiv.org/abs/2606.05245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05245.FingerTreeUpdate

/-!
# NNLS Estimation via the Stack Process and Overview Hysteresis Witness

This module formalizes Section 8 (`\label{sec:estimation}`, `\eqref{eq:nnls}`, Proposition 8.1
`\label{prop:estimation}`, Remark 8.2, lines 1543–1590) and Figure 1 (`\label{fig:overview}`,
lines 211–277) of `preisach_unified_NN.tex` (`arXiv:2606.05245v2`,
Piotr Frydrych, *The Extremum Stack as Optimal Memory for Rate-Independent Sequence Models:
Information-Theoretic Foundations and Online Complexity*), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

- **NNLS objective & stack-process reduction (`\eqref{eq:nnls}`, Proposition 8.1(1))**:
  `preisachOutputAt`, `nnlsObjective`, `stackNnlsObjective`, `preisachOutputAt_eq_stackProcess`,
  `nnlsObjective_eq_stackProcess`, `nnls_isMinOn_iff`.
- **Online stack-process assembly & complexity (Proposition 8.1(2)–(3))**:
  `peakStackDepth`, `length_stackProcess_le_peakStackDepth`, `one_le_peakStackDepth`,
  `peakStackDepth_le`, `peakStackDepth_monotone`, `peakStackDepth_antitone`,
  `card_gridCell_prod_le`, `estimation_via_stack_process`.
- **Final stack vs. stack process separation (Remark 8.2)**:
  `unitPreisachDensity`, `final_stack_insufficient_for_nnls`.
- **Overview 3-loop hysteresis witness (Figure 1)**:
  `figOverviewPairsL8`, `figOverviewStackL8`, `figOverviewWordL8`, `figOverviewSignalL8`,
  `figOverview_threeLoop_witness`.
-/

public section

namespace Papers.arxiv_2606_05245

open Data Dynamics MeasureTheory

section NnlsObjectiveReduction

/-- Continuous Preisach output $\mathcal{P}_\mu[u](t)$ at time step `t : Fin (n + 1)` along
a discrete grid input trajectory `u : Fin (n + 1) → PreisachGrid L`. -/
noncomputable def preisachOutputAt {L n : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) : ℝ :=
  preisachOperator μ ((NonemptyWord.ofFn u).«prefix» t.val).toRealWord.toList

/-- Definitional expansion of `preisachOutputAt`. -/
theorem preisachOutputAt_def {L n : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) :
    preisachOutputAt μ u t =
      preisachOperator μ ((NonemptyWord.ofFn u).«prefix» t.val).toRealWord.toList := by
  unfold preisachOutputAt
  rfl

/-- At each time `t`, `preisachOutputAt μ u t` factors through `(stackProcess u t).toReal` via
`preisachStackEval`. -/
theorem preisachOutputAt_eq_stackProcess {L n : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (u : Fin (n + 1) → PreisachGrid L) (t : Fin (n + 1)) :
    preisachOutputAt μ u t = preisachStackEval μ (stackProcess u t).toReal := by
  rw [preisachOutputAt_def, preisachOperator_grid_eq_preisachStackEval,
    extremumStack_prefix_ofFn, ← stackProcess_def]

/-- Non-negative least squares (NNLS) objective `\eqref{eq:nnls}`:
$\sum_{t=0}^n (Y_t - \mathcal{P}_\mu[u](t))^2$. -/
noncomputable def nnlsObjective {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L)
    (Y : Fin (n + 1) → ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) : ℝ :=
  ∑ t : Fin (n + 1), (Y t - preisachOutputAt μ u t) ^ 2

/-- Definitional expansion of `nnlsObjective`. -/
theorem nnlsObjective_def {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L)
    (Y : Fin (n + 1) → ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    nnlsObjective u Y μ = ∑ t : Fin (n + 1), (Y t - preisachOutputAt μ u t) ^ 2 := by
  unfold nnlsObjective
  rfl

/-- NNLS objective assembled directly from a sequence of extremum stacks
`stacks : Fin (n + 1) → ExtremumStack (PreisachGrid L)`. -/
noncomputable def stackNnlsObjective {L n : ℕ}
    (st : Fin (n + 1) → ExtremumStack (PreisachGrid L))
    (Y : Fin (n + 1) → ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) : ℝ :=
  ∑ t : Fin (n + 1), (Y t - preisachStackEval μ (st t).toReal) ^ 2

/-- Definitional expansion of `stackNnlsObjective`. -/
theorem stackNnlsObjective_def {L n : ℕ}
    (st : Fin (n + 1) → ExtremumStack (PreisachGrid L))
    (Y : Fin (n + 1) → ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    stackNnlsObjective st Y μ =
      ∑ t : Fin (n + 1), (Y t - preisachStackEval μ (st t).toReal) ^ 2 := by
  unfold stackNnlsObjective
  rfl

/-- Proposition 8.1(1) (`\label{prop:estimation}`, `\eqref{eq:nnls}`): the NNLS objective over
input trajectory `u` equals the stack-process objective `stackNnlsObjective (stackProcess u) Y μ`
for every `μ ∈ L^2(T)`. -/
theorem nnlsObjective_eq_stackProcess {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L)
    (Y : Fin (n + 1) → ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    nnlsObjective u Y μ = stackNnlsObjective (stackProcess u) Y μ := by
  rw [nnlsObjective_def, stackNnlsObjective_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [preisachOutputAt_eq_stackProcess]

/-- Minimizers of the NNLS objective `\eqref{eq:nnls}` over any feasible cone `S` (in particular
`{μ | ∀ᵐ p ∂volume.restrict preisachTriangle, 0 ≤ μ p}`) coincide with minimizers of
`stackNnlsObjective (stackProcess u) Y`. -/
theorem nnls_isMinOn_iff {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L)
    (Y : Fin (n + 1) → ℝ)
    (S : Set (MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)))
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    IsMinOn (nnlsObjective u Y) S μ ↔
      IsMinOn (stackNnlsObjective (stackProcess u) Y) S μ := by
  have heq : nnlsObjective u Y = stackNnlsObjective (stackProcess u) Y :=
    funext (nnlsObjective_eq_stackProcess u Y)
  rw [heq]

end NnlsObjectiveReduction

section EstimationComplexity

/-- Peak stack depth $\max_{0 \le t \le n} |\Pi_t|$ along `u : Fin (n + 1) → PreisachGrid L`. -/
def peakStackDepth {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L) : ℕ :=
  Finset.univ.sup (fun t : Fin (n + 1) ↦ (stackProcess u t).length)

/-- Definitional expansion of `peakStackDepth`. -/
theorem peakStackDepth_def {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L) :
    peakStackDepth u = Finset.univ.sup (fun t : Fin (n + 1) ↦ (stackProcess u t).length) := by
  unfold peakStackDepth
  rfl

/-- Every intermediate stack depth `(stackProcess u t).length` is bounded by `peakStackDepth u`. -/
theorem length_stackProcess_le_peakStackDepth {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L)
    (t : Fin (n + 1)) :
    (stackProcess u t).length ≤ peakStackDepth u :=
  Finset.le_sup (f := fun s : Fin (n + 1) ↦ (stackProcess u s).length) (Finset.mem_univ t)

/-- `peakStackDepth u` is always at least `1`. -/
theorem one_le_peakStackDepth {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L) :
    1 ≤ peakStackDepth u :=
  (stackProcess u 0).length_pos.trans_le (length_stackProcess_le_peakStackDepth u 0)

/-- Peak stack depth is bounded uniformly by `min (n / 2 + 1) (L / 2 + 1)`. -/
theorem peakStackDepth_le {L n : ℕ} (u : Fin (n + 1) → PreisachGrid L) :
    peakStackDepth u ≤ min (n / 2 + 1) (L / 2 + 1) := by
  rw [peakStackDepth_def]
  refine Finset.sup_le fun t _ ↦ ?_
  rw [stackProcess_def]
  have hle := length_extremumStackTrajectory_grid_le u t
  have ht : t.val / 2 + 1 ≤ n / 2 + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_right (Nat.lt_succ_iff.mp t.isLt))
  exact hle.trans (min_le_min ht le_rfl)

private lemma step_singleton_eq_singleton_of_le {α : Type*} [LinearOrder α] {a b : α}
    (hab : a ≤ b) : (ExtremumStack.singleton a).step b = ExtremumStack.singleton b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ExtremumStack.step_currentLevel _
  · obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt
      (s := ExtremumStack.singleton a) (x := b) (by simpa using hlt)
    have hnot : ¬ (b < a) := not_lt.mpr hab
    ext1
    rw [hpairs, ExtremumStack.pairs_singleton, List.takeWhile_cons, decide_eq_false hnot]
    rfl

private lemma pairs_step_singleton_le {α : Type*} [LinearOrder α] (s : ExtremumStack α)
    {M m x : α} (hs : s.pairs = [(M, m)]) (hx : x ≤ m) :
    (s.step x).pairs = [(M, x)] := by
  have hcur : s.currentLevel = m := by
    rw [ExtremumStack.currentLevel_def, ExtremumStack.topPair_def]
    simp [hs]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [← hcur, ExtremumStack.step_currentLevel, hs, hcur]
  · obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt (s := s) (x := x)
      (by rw [hcur]; exact hlt)
    have hnot : ¬ (m < x) := not_lt.mpr hx
    have htake : s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) = [] := by simp [hs, hnot]
    have hdrop : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) = [(M, m)] := by simp [hs, hnot]
    have hhead : (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest = (M, m) := by
      simp only [hdrop, List.head_cons]
    rw [hpairs, htake, List.nil_append, hhead]

/-- Slowly varying (monotone non-decreasing) grid trajectories maintain constant stack depth `1`,
yielding an `n + 1` storage reduction over raw input retention (Proposition 8.1(3)). -/
theorem peakStackDepth_monotone {L n : ℕ} {u : Fin (n + 1) → PreisachGrid L}
    (hu : Monotone u) : peakStackDepth u = 1 := by
  have hsing : ∀ t : Fin (n + 1), stackProcess u t = ExtremumStack.singleton (u t) := by
    intro t
    induction t using Fin.induction with
    | zero => exact stackProcess_zero u
    | succ t ih =>
      rw [stackProcess_succ, ih]
      exact step_singleton_eq_singleton_of_le (hu (Fin.castSucc_le_succ t))
  rw [peakStackDepth_def]
  apply le_antisymm
  · refine Finset.sup_le fun t _ ↦ ?_
    rw [hsing t, ExtremumStack.length_singleton]
  · exact (stackProcess u 0).length_pos.trans_le
      (Finset.le_sup (f := fun s : Fin (n + 1) ↦ (stackProcess u s).length) (Finset.mem_univ 0))

/-- Slowly varying (monotone non-increasing) grid trajectories also maintain constant stack
depth `1` (Proposition 8.1(3)). -/
theorem peakStackDepth_antitone {L n : ℕ} {u : Fin (n + 1) → PreisachGrid L}
    (hu : Antitone u) : peakStackDepth u = 1 := by
  have hpairs : ∀ t : Fin (n + 1), (stackProcess u t).pairs = [(u 0, u t)] := by
    intro t
    induction t using Fin.induction with
    | zero => simp [stackProcess_zero]
    | succ t ih =>
      rw [stackProcess_succ]
      exact pairs_step_singleton_le _ ih (hu (Fin.castSucc_le_succ t))
  rw [peakStackDepth_def]
  apply le_antisymm
  · refine Finset.sup_le fun t _ ↦ ?_
    rw [ExtremumStack.length_def, hpairs t, List.length_singleton]
  · exact (stackProcess u 0).length_pos.trans_le
      (Finset.le_sup (f := fun s : Fin (n + 1) ↦ (stackProcess u s).length) (Finset.mem_univ 0))

/-- The NNLS Gram-matrix index space `GridCell L × GridCell L` has cardinality at most `L ^ 4`,
independent of the trajectory length `n` (Proposition 8.1(3)). -/
theorem card_gridCell_prod_le (L : ℕ) : Fintype.card (GridCell L × GridCell L) ≤ L ^ 4 := by
  rw [Fintype.card_prod]
  have h := card_gridCell_le_sq L
  calc
    Fintype.card (GridCell L) * Fintype.card (GridCell L) ≤ L ^ 2 * L ^ 2 :=
      Nat.mul_le_mul h h
    _ = L ^ 4 := by ring

/-- Proposition 8.1 (`\label{prop:estimation}`, lines 1557–1581): the NNLS objective
`\eqref{eq:nnls}` can be assembled online from the stack process `stackProcess u` without
retaining `u`:
1. `nnlsObjective u Y μ = stackNnlsObjective (stackProcess u) Y μ`;
2. `fingerTreeAlgo L` tracks `(stackProcess u t).pairs` at every step `t` in `≤ 2 * k_t` tree
   nodes, `k_t ≤ peakStackDepth u ≤ min (n / 2 + 1) (L / 2 + 1)`, with `O(log k_t)` worst-case
   finger-tree visits and `O(1)` amortized array push/pop work (`≤ 2 * n`);
3. relay lookup cells satisfy `Fintype.card (GridCell L) ≤ L ^ 2` and the NNLS Gram matrix
   dimension satisfies `Fintype.card (GridCell L × GridCell L) ≤ L ^ 4`, independent of `n`. -/
theorem estimation_via_stack_process {L n : ℕ}
    (u : Fin (n + 1) → PreisachGrid L) (Y : Fin (n + 1) → ℝ)
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    nnlsObjective u Y μ = stackNnlsObjective (stackProcess u) Y μ ∧
      (∀ t : Fin (n + 1),
        ((fingerTreeAlgo L).run ((NonemptyWord.ofFn u).«prefix» t.val)).toList =
          (stackProcess u t).pairs ∧
        ((fingerTreeAlgo L).run ((NonemptyWord.ofFn u).«prefix» t.val)).nodeCount ≤
          2 * (stackProcess u t).length ∧
        (stackProcess u t).length ≤ peakStackDepth u) ∧
      peakStackDepth u ≤ min (n / 2 + 1) (L / 2 + 1) ∧
      (∀ t : Fin n,
        fingerTreeStepOps
          (fingerTreeRun ((NonemptyWord.ofFn u).«prefix» t.castSucc.val)) (u t.succ) ≤
            10 * Nat.clog 2 ((stackProcess u t.castSucc).length + 1) + 6) ∧
      (∑ t : Fin n, (stackProcess u t.castSucc).stepOps (u t.succ)) ≤ 2 * n ∧
      Fintype.card (GridCell L) ≤ L ^ 2 ∧
      Fintype.card (GridCell L × GridCell L) ≤ L ^ 4 := by
  refine ⟨nnlsObjective_eq_stackProcess u Y μ, fun t ↦ ?_, peakStackDepth_le u, fun t ↦ ?_, ?_,
    card_gridCell_le_sq L, card_gridCell_prod_le L⟩
  · refine ⟨?_, ?_, length_stackProcess_le_peakStackDepth u t⟩
    · rw [fingerTreeAlgo_run_eq, fingerTreeRun_toList, extremumStack_prefix_ofFn, stackProcess_def]
    · rw [fingerTreeAlgo_run_eq, stackProcess_def, ← extremumStack_prefix_ofFn]
      exact fingerTreeRun_nodeCount_le _
  · have hstep := fingerTree_stepOps_le_clog_length
      ((NonemptyWord.ofFn u).«prefix» t.castSucc.val) (u t.succ)
    rw [extremumStack_prefix_ofFn, ← stackProcess_def] at hstep
    exact hstep
  · rw [stackProcess_def]
    exact total_stepOps_trajectory_le_two_mul u

end EstimationComplexity

section RemarkFinalStackInsufficient

/-- Constant unit density `1` on the Preisach threshold triangle $\mathcal{T}$ as an element of
$L^2(\mathcal{T})$. -/
noncomputable def unitPreisachDensity :
    MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle) :=
  let ν : Measure (ℝ × ℝ) := volume.restrict preisachTriangle
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using volume_preisachTriangle_ne_top.lt_top⟩
  (memLp_const (1 : ℝ)).toLp (fun _ : ℝ × ℝ ↦ (1 : ℝ))

private lemma preisachStackEval_unit_pairs_one_zero (s : ExtremumStack ℝ)
    (hs : s.pairs = [(1, 0)]) :
    preisachStackEval unitPreisachDensity s = 0 := by
  rw [preisachStackEval_def]
  have hsub : staircaseRegion s ⊆ {p : ℝ × ℝ | p.2 = 0} := by
    intro p hp
    rw [mem_staircaseRegion_iff, hs, inStaircase_cons, inStaircase_nil] at hp
    rcases hp with ⟨hT, ⟨_, hle0, _⟩ | hfalse⟩
    · exact le_antisymm hle0 (mem_preisachTriangle_iff.mp hT).1
    · exact False.elim hfalse
  have hline : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext p
    simp
  have hnull : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    rw [hline, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact setIntegral_measure_zero _ (measure_mono_null hsub hnull)

private lemma preisachStackEval_unit_pairs_one_one (s : ExtremumStack ℝ)
    (hs : s.pairs = [(1, 1)]) :
    preisachStackEval unitPreisachDensity s = 1 / 2 := by
  let ν : Measure (ℝ × ℝ) := volume.restrict preisachTriangle
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using volume_preisachTriangle_ne_top.lt_top⟩
  have hmem : MemLp (fun _ : ℝ × ℝ ↦ (1 : ℝ)) 2 ν := memLp_const 1
  have hμ : (unitPreisachDensity : ℝ × ℝ → ℝ) =ᵐ[ν] fun _ ↦ 1 := hmem.coeFn_toLp
  have hline_eq : {p : ℝ × ℝ | p.1 = 1} = {(1 : ℝ)} ×ˢ Set.univ := by
    ext p
    simp
  have hline_null : volume {p : ℝ × ℝ | p.1 = 1} = 0 := by
    rw [hline_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae_ne : ∀ᵐ p ∂ν, p.1 ≠ 1 := by
    rw [ae_iff]
    push Not
    exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq hline_null)
  have hae_T : ∀ᵐ p ∂ν, p ∈ preisachTriangle := ae_restrict_mem measurableSet_preisachTriangle
  have hae_ind : (staircaseRegion s).indicator unitPreisachDensity =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_T, hae_ne, hμ] with p hpT hp1 hcoe
    have hmem_s : p ∈ staircaseRegion s := by
      rw [mem_staircaseRegion_iff, hs, inStaircase_cons]
      have hpT' := mem_preisachTriangle_iff.mp hpT
      exact ⟨hpT, Or.inl ⟨trivial, hpT'.2.1.trans hpT'.2.2, lt_of_le_of_ne hpT'.2.2 hp1⟩⟩
    simp [Set.indicator_of_mem hmem_s, hcoe]
  rw [preisachStackEval_def,
    ← Set.inter_eq_self_of_subset_right (staircaseRegion_subset_preisachTriangle s),
    ← setIntegral_indicator (measurableSet_staircaseRegion s)]
  change ∫ p, (staircaseRegion s).indicator unitPreisachDensity p ∂ν = 1 / 2
  rw [integral_congr_ae hae_ind, integral_const, smul_eq_mul, mul_one]
  simpa [ν, measureReal_def] using volume_real_preisachTriangle

/-- Remark 8.2 (`\label{sec:estimation}`, lines 1583–1590; cf. `\label{rem:final_vs_process}`):
for every nontrivial grid resolution `0 < L`, there exist two trajectories
`u, v : Fin 5 → PreisachGrid L`, observations `Y : Fin 5 → ℝ`, and the unit density
`unitPreisachDensity` such that `u` and `v` have the exact same final stack
`extremumStack (NonemptyWord.ofFn u) = extremumStack (NonemptyWord.ofFn v)`, yet at intermediate
time `t = 3` they differ in stack (`stackProcess u 3 ≠ stackProcess v 3`), differ in Preisach
output (`preisachOutputAt unitPreisachDensity u 3 ≠ preisachOutputAt unitPreisachDensity v 3`),
and yield strictly different NNLS objectives
(`nnlsObjective u Y unitPreisachDensity ≠ nnlsObjective v Y unitPreisachDensity`). -/
theorem final_stack_insufficient_for_nnls {L : ℕ} (hL : 0 < L) :
    ∃ (u v : Fin 5 → PreisachGrid L) (Y : Fin 5 → ℝ),
      extremumStack (NonemptyWord.ofFn u) = extremumStack (NonemptyWord.ofFn v) ∧
        stackProcess u 3 ≠ stackProcess v 3 ∧
        preisachOutputAt unitPreisachDensity u 3 ≠ preisachOutputAt unitPreisachDensity v 3 ∧
        nnlsObjective u Y unitPreisachDensity ≠ nnlsObjective v Y unitPreisachDensity := by
  let z : PreisachGrid L := PreisachGrid.zero L
  let o : PreisachGrid L := PreisachGrid.one L
  have hzo : z < o := by
    rw [PreisachGrid.lt_iff_index_lt]
    simpa [z, o] using hL
  let u : Fin 5 → PreisachGrid L := ![z, o, z, z, z]
  let v : Fin 5 → PreisachGrid L := ![z, z, z, o, z]
  let Y : Fin 5 → ℝ := fun t ↦ preisachOutputAt unitPreisachDensity v t
  have hu0 : stackProcess u 0 = ExtremumStack.singleton z := stackProcess_zero u
  have hu1 : stackProcess u 1 = ExtremumStack.singleton o := by
    change stackProcess u (0 : Fin 4).succ = _
    rw [stackProcess_succ u 0, Fin.castSucc_zero, hu0]
    exact step_singleton_eq_singleton_of_le hzo.le
  have hu2_pairs : (stackProcess u 2).pairs = [(o, z)] := by
    change (stackProcess u (1 : Fin 4).succ).pairs = [(o, z)]
    rw [stackProcess_succ u 1]
    have h1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
    have hu2v : u (1 : Fin 4).succ = z := rfl
    rw [h1, hu1, hu2v]
    exact pairs_step_singleton_le _ (ExtremumStack.pairs_singleton o) hzo.le
  have hu2_cur : (stackProcess u 2).currentLevel = z := currentLevel_stackProcess u 2
  have hu3 : stackProcess u 3 = stackProcess u 2 := by
    change stackProcess u (2 : Fin 4).succ = _
    rw [stackProcess_succ u 2]
    have h2 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
    rw [h2]
    exact ExtremumStack.step_of_eq hu2_cur.symm
  have hu4 : stackProcess u 4 = stackProcess u 3 := by
    change stackProcess u (3 : Fin 4).succ = _
    rw [stackProcess_succ u 3]
    have h3 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
    rw [h3]
    have hu3_cur : (stackProcess u 3).currentLevel = z := currentLevel_stackProcess u 3
    exact ExtremumStack.step_of_eq hu3_cur.symm
  have hv0 : stackProcess v 0 = ExtremumStack.singleton z := stackProcess_zero v
  have hv1 : stackProcess v 1 = ExtremumStack.singleton z := by
    change stackProcess v (0 : Fin 4).succ = _
    rw [stackProcess_succ v 0, Fin.castSucc_zero, hv0]
    exact ExtremumStack.step_of_eq rfl
  have hv2 : stackProcess v 2 = ExtremumStack.singleton z := by
    change stackProcess v (1 : Fin 4).succ = _
    rw [stackProcess_succ v 1]
    have h1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
    rw [h1, hv1]
    exact ExtremumStack.step_of_eq rfl
  have hv3 : stackProcess v 3 = ExtremumStack.singleton o := by
    change stackProcess v (2 : Fin 4).succ = _
    rw [stackProcess_succ v 2]
    have h2 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
    rw [h2, hv2]
    exact step_singleton_eq_singleton_of_le hzo.le
  have hv4_pairs : (stackProcess v 4).pairs = [(o, z)] := by
    change (stackProcess v (3 : Fin 4).succ).pairs = [(o, z)]
    rw [stackProcess_succ v 3]
    have h3 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
    have hv4v : v (3 : Fin 4).succ = z := rfl
    rw [h3, hv3, hv4v]
    exact pairs_step_singleton_le _ (ExtremumStack.pairs_singleton o) hzo.le
  have hfinal : extremumStack (NonemptyWord.ofFn u) = extremumStack (NonemptyWord.ofFn v) := by
    rw [← stackProcess_last u, ← stackProcess_last v]
    apply ExtremumStack.ext
    change (stackProcess u 4).pairs = (stackProcess v 4).pairs
    rw [hu4, hu3, hu2_pairs, hv4_pairs]
  have hneq_stack : stackProcess u 3 ≠ stackProcess v 3 := by
    intro heq
    have hp := congrArg ExtremumStack.pairs heq
    rw [hu3, hu2_pairs, hv3, ExtremumStack.pairs_singleton] at hp
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hp
    exact hzo.ne hp
  have ho_real : o.toReal = 1 := PreisachGrid.toReal_one hL
  have hz_real : z.toReal = 0 := PreisachGrid.toReal_zero L
  have hu3_eval : preisachOutputAt unitPreisachDensity u 3 = 0 := by
    rw [preisachOutputAt_eq_stackProcess]
    refine preisachStackEval_unit_pairs_one_zero _ ?_
    rw [ExtremumStack.pairs_toReal, hu3, hu2_pairs]
    simp [ho_real, hz_real]
  have hv3_eval : preisachOutputAt unitPreisachDensity v 3 = 1 / 2 := by
    rw [preisachOutputAt_eq_stackProcess]
    refine preisachStackEval_unit_pairs_one_one _ ?_
    rw [ExtremumStack.pairs_toReal, hv3, ExtremumStack.pairs_singleton]
    simp [ho_real]
  have hneq_out :
      preisachOutputAt unitPreisachDensity u 3 ≠ preisachOutputAt unitPreisachDensity v 3 := by
    rw [hu3_eval, hv3_eval]
    norm_num
  have hv_nnls : nnlsObjective v Y unitPreisachDensity = 0 := by
    simp [nnlsObjective_def, Y]
  have hu_nnls : 1 / 4 ≤ nnlsObjective u Y unitPreisachDensity := by
    rw [nnlsObjective_def]
    have hterm : (Y 3 - preisachOutputAt unitPreisachDensity u 3) ^ 2 = 1 / 4 := by
      dsimp only [Y]
      rw [hv3_eval, hu3_eval]
      norm_num
    have hle := Finset.single_le_sum
      (f := fun t : Fin 5 ↦ (Y t - preisachOutputAt unitPreisachDensity u t) ^ 2)
      (fun t _ ↦ sq_nonneg _) (Finset.mem_univ (3 : Fin 5))
    linarith
  refine ⟨u, v, Y, hfinal, hneq_stack, hneq_out, ?_⟩
  linarith

end RemarkFinalStackInsufficient

section FigureOverviewWitness

/-- Figure 1 concrete 3-loop extremum pair list on $\mathcal{G}_8$:
`[(7/8, 0), (6/8, 1/8), (5/8, 2/8)]`. -/
def figOverviewPairsL8 : List (PreisachGrid 8 × PreisachGrid 8) :=
  [(⟨7, by decide⟩, ⟨0, by decide⟩),
   (⟨6, by decide⟩, ⟨1, by decide⟩),
   (⟨5, by decide⟩, ⟨2, by decide⟩)]

/-- Definitional expansion of `figOverviewPairsL8`. -/
theorem figOverviewPairsL8_def :
    figOverviewPairsL8 =
      [(⟨7, by decide⟩, ⟨0, by decide⟩),
       (⟨6, by decide⟩, ⟨1, by decide⟩),
       (⟨5, by decide⟩, ⟨2, by decide⟩)] := by
  unfold figOverviewPairsL8
  rfl

/-- Canonical 3-pair `ExtremumStack` on $\mathcal{G}_8$ representing Figure 1(b). -/
def figOverviewStackL8 : ExtremumStack (PreisachGrid 8) where
  pairs := figOverviewPairsL8
  nonempty := by simp [figOverviewPairsL8_def]
  chain_fst := by
    rw [figOverviewPairsL8_def]
    simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
  chain_snd := by
    rw [figOverviewPairsL8_def]
    simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
  last_le := by
    intro p hp
    rw [figOverviewPairsL8_def] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [PreisachGrid.le_iff_index_le]

/-- Underlying pair list of `figOverviewStackL8`. -/
@[simp, grind =]
theorem pairs_figOverviewStackL8 : figOverviewStackL8.pairs = figOverviewPairsL8 := by
  unfold figOverviewStackL8
  rfl

/-- Canonical alternating extremum word on $\mathcal{G}_8$ producing `figOverviewStackL8`. -/
def figOverviewWordL8 : NonemptyWord (PreisachGrid 8) :=
  figOverviewStackL8.canonicalWord

/-- Definitional expansion of `figOverviewWordL8`. -/
theorem figOverviewWordL8_def :
    figOverviewWordL8 = figOverviewStackL8.canonicalWord := by
  unfold figOverviewWordL8
  rfl

/-- Seven-sample discrete signal on $\mathcal{G}_8$ matching Figure 1(a), starting at a
non-extremal point `2/8` before visiting `M₁ = 7/8`, `m₁ = 0`, `M₂ = 6/8`, `m₂ = 1/8`,
`M₃ = 5/8`, `m₃ = 2/8`. -/
def figOverviewSignalL8 : Fin 7 → PreisachGrid 8 :=
  ![⟨2, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩,
    ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩]

/-- Definitional expansion of `figOverviewSignalL8`. -/
theorem figOverviewSignalL8_def :
    figOverviewSignalL8 =
      ![⟨2, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩,
        ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩] := by
  unfold figOverviewSignalL8
  rfl

/-- Evaluating `extremumStack` on `figOverviewWordL8` recovers `figOverviewStackL8`. -/
@[simp, grind =]
theorem extremumStack_figOverviewWordL8 :
    extremumStack figOverviewWordL8 = figOverviewStackL8 := by
  rw [figOverviewWordL8_def]
  exact extremumStack_canonicalWord figOverviewStackL8

/-- Figure 1 (`\label{fig:overview}`, lines 211–277) concrete 3-loop witness on $\mathcal{G}_8$:
1. Panel (a): both `figOverviewSignalL8` (with initial non-extremal sample `2/8` discarded) and
   `figOverviewWordL8` reduce to `figOverviewStackL8`, satisfying `IsStrictExtremumStack` with
   strict decreasing maxima `7/8 > 6/8 > 5/8` and strict increasing minima `0 < 1/8 < 2/8`;
2. Panel (b): the finger-tree representation matches `figOverviewPairsL8` in `≤ 6` tree nodes;
3. Panel (c): the global maximum `u = PreisachGrid.one 8` (`toReal = 1`) erases all 3 pairs in
   one step (`wipedPairCount = 3`, `(deactivatedPairs A ... u).card = 3`, `onlineOutputChangeCost
   = 4`, `(ftreeSplitDom ... u).size = 0`) in `≤ 10 * Nat.clog 2 4 + 6 = 26` tree visits. -/
theorem figOverview_threeLoop_witness :
    let u := PreisachGrid.one 8
    let p₁ : PreisachGrid 8 × PreisachGrid 8 := (⟨7, by decide⟩, ⟨0, by decide⟩)
    let p₂ : PreisachGrid 8 × PreisachGrid 8 := (⟨6, by decide⟩, ⟨1, by decide⟩)
    let p₃ : PreisachGrid 8 × PreisachGrid 8 := (⟨5, by decide⟩, ⟨2, by decide⟩)
    extremumStack (NonemptyWord.ofFn figOverviewSignalL8) = figOverviewStackL8 ∧
      (extremumStack figOverviewWordL8).pairs = [p₁, p₂, p₃] ∧
      IsStrictExtremumStack (extremumStack figOverviewWordL8).pairs ∧
      (p₃.1 < p₂.1 ∧ p₂.1 < p₁.1) ∧
      (p₁.2 < p₂.2 ∧ p₂.2 < p₃.2) ∧
      ((fingerTreeAlgo 8).run figOverviewWordL8).toList = figOverviewPairsL8 ∧
      ((fingerTreeAlgo 8).run figOverviewWordL8).nodeCount ≤ 6 ∧
      (extremumStack (figOverviewWordL8.snoc u)).pairs = [(u, u)] ∧
      wipedPairCount ((fingerTreeAlgo 8).run figOverviewWordL8).toList u = 3 ∧
      (ftreeSplitDom ((fingerTreeAlgo 8).run figOverviewWordL8) u).size = 0 ∧
      (∀ A : DeterministicOnlineCompactRepr 8,
        (deactivatedPairs A figOverviewWordL8 u).card = 3 ∧
        onlineOutputChangeCost A figOverviewWordL8 u = 4) ∧
      fingerTreeStepOps ((fingerTreeAlgo 8).run figOverviewWordL8) u ≤ 26 := by
  intro u p₁ p₂ p₃
  have hlt : ∀ p ∈ (extremumStack figOverviewWordL8).pairs, p.1 < u := by
    rw [extremumStack_figOverviewWordL8, pairs_figOverviewStackL8, figOverviewPairsL8_def]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [u, PreisachGrid.lt_iff_index_lt]
  have hft := fingerTree_globalWipe_le_clog figOverviewWordL8 hlt
  have hstrict : IsStrictExtremumStack figOverviewStackL8.pairs := by
    rw [isStrictExtremumStack_def, pairs_figOverviewStackL8, figOverviewPairsL8_def]
    refine ⟨?_, ?_, ?_⟩
    · simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
    · simp [List.isChain_cons_cons, PreisachGrid.lt_iff_index_lt]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [PreisachGrid.lt_iff_index_lt]
  have hsig : extremumStack (NonemptyWord.ofFn figOverviewSignalL8) = figOverviewStackL8 := by
    let g : Fin 7 → PreisachGrid 8 := figOverviewSignalL8
    have h0 : stackProcess g 0 = ExtremumStack.singleton ⟨2, by decide⟩ := stackProcess_zero g
    have h1 : stackProcess g 1 = ExtremumStack.singleton ⟨7, by decide⟩ := by
      change stackProcess g (0 : Fin 6).succ = _
      rw [stackProcess_succ g 0, Fin.castSucc_zero, h0]
      exact step_singleton_eq_singleton_of_le (by decide)
    have h2 : (stackProcess g 2).pairs = [p₁] := by
      change (stackProcess g (1 : Fin 6).succ).pairs = [p₁]
      rw [stackProcess_succ g 1, show (1 : Fin 6).castSucc = (1 : Fin 7) from rfl, h1]
      exact pairs_step_singleton_le _ (ExtremumStack.pairs_singleton _) (by decide)
    have h3 : (stackProcess g 3).pairs = [p₁, (⟨6, by decide⟩, ⟨6, by decide⟩)] := by
      change (stackProcess g (2 : Fin 6).succ).pairs = _
      rw [stackProcess_succ g 2, show (2 : Fin 6).castSucc = (2 : Fin 7) from rfl]
      have hcur : (stackProcess g 2).currentLevel < g (2 : Fin 6).succ := by
        rw [currentLevel_stackProcess]; decide
      obtain ⟨hp, _⟩ := ExtremumStack.stepWithOps_of_gt hcur
      have ht : (stackProcess g 2).pairs.takeWhile
          (fun q ↦ decide (g (2 : Fin 6).succ < q.1)) = [p₁] := by rw [h2]; decide
      rw [hp, ht]; rfl
    have h4 : (stackProcess g 4).pairs = [p₁, (⟨6, by decide⟩, ⟨1, by decide⟩)] := by
      change (stackProcess g (3 : Fin 6).succ).pairs = _
      rw [stackProcess_succ g 3, show (3 : Fin 6).castSucc = (3 : Fin 7) from rfl]
      have hcur : g (3 : Fin 6).succ < (stackProcess g 3).currentLevel := by
        rw [currentLevel_stackProcess]; decide
      obtain ⟨hrest, hp, _⟩ := ExtremumStack.stepWithOps_of_lt hcur
      have ht : (stackProcess g 3).pairs.takeWhile
          (fun q ↦ decide (q.2 < g (3 : Fin 6).succ)) = [p₁] := by rw [h3]; decide
      have hd : (stackProcess g 3).pairs.dropWhile
          (fun q ↦ decide (q.2 < g (3 : Fin 6).succ)) = [(⟨6, by decide⟩, ⟨6, by decide⟩)] := by
        rw [h3]; decide
      have hh : ((stackProcess g 3).pairs.dropWhile
          (fun q ↦ decide (q.2 < g (3 : Fin 6).succ))).head hrest =
            (⟨6, by decide⟩, ⟨6, by decide⟩) := by simp only [hd, List.head_cons]
      rw [hp, ht, hh]; rfl
    have h5 : (stackProcess g 5).pairs = [p₁, p₂, (⟨5, by decide⟩, ⟨5, by decide⟩)] := by
      change (stackProcess g (4 : Fin 6).succ).pairs = _
      rw [stackProcess_succ g 4, show (4 : Fin 6).castSucc = (4 : Fin 7) from rfl]
      have hcur : (stackProcess g 4).currentLevel < g (4 : Fin 6).succ := by
        rw [currentLevel_stackProcess]; decide
      obtain ⟨hp, _⟩ := ExtremumStack.stepWithOps_of_gt hcur
      have ht : (stackProcess g 4).pairs.takeWhile
          (fun q ↦ decide (g (4 : Fin 6).succ < q.1)) = [p₁, p₂] := by rw [h4]; decide
      rw [hp, ht]; rfl
    have h6 : (stackProcess g 6).pairs = [p₁, p₂, p₃] := by
      change (stackProcess g (5 : Fin 6).succ).pairs = _
      rw [stackProcess_succ g 5, show (5 : Fin 6).castSucc = (5 : Fin 7) from rfl]
      have hcur : g (5 : Fin 6).succ < (stackProcess g 5).currentLevel := by
        rw [currentLevel_stackProcess]; decide
      obtain ⟨hrest, hp, _⟩ := ExtremumStack.stepWithOps_of_lt hcur
      have ht : (stackProcess g 5).pairs.takeWhile
          (fun q ↦ decide (q.2 < g (5 : Fin 6).succ)) = [p₁, p₂] := by rw [h5]; decide
      have hd : (stackProcess g 5).pairs.dropWhile
          (fun q ↦ decide (q.2 < g (5 : Fin 6).succ)) = [(⟨5, by decide⟩, ⟨5, by decide⟩)] := by
        rw [h5]; decide
      have hh : ((stackProcess g 5).pairs.dropWhile
          (fun q ↦ decide (q.2 < g (5 : Fin 6).succ))).head hrest =
            (⟨5, by decide⟩, ⟨5, by decide⟩) := by simp only [hd, List.head_cons]
      rw [hp, ht, hh]; rfl
    rw [← stackProcess_last]
    exact ExtremumStack.ext (by change (stackProcess g 6).pairs = _; rw [h6]; rfl)
  have hsnoc : (extremumStack (figOverviewWordL8.snoc u)).pairs = [(u, u)] := by
    rw [extremumStack_snoc]
    have hcur : (extremumStack figOverviewWordL8).currentLevel < u :=
      (extremumStack figOverviewWordL8).currentLevel_le_topMax.trans_lt
        (hlt _ (List.getLast_mem _))
    obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hcur
    have htake : (extremumStack figOverviewWordL8).pairs.takeWhile
        (fun p ↦ decide (u < p.1)) = [] := by
      rw [extremumStack_figOverviewWordL8, pairs_figOverviewStackL8, figOverviewPairsL8_def]
      decide
    rw [hpairs, htake, List.nil_append]
  refine ⟨hsig, ?_, ?_, ?_, ?_, ?_, ?_, hsnoc, ?_, ?_, fun A ↦ ?_, ?_⟩
  · rw [extremumStack_figOverviewWordL8, pairs_figOverviewStackL8, figOverviewPairsL8_def]
  · rw [extremumStack_figOverviewWordL8]
    exact hstrict
  · refine ⟨by simp [p₂, p₃, PreisachGrid.lt_iff_index_lt],
      by simp [p₁, p₂, PreisachGrid.lt_iff_index_lt]⟩
  · refine ⟨by simp [p₁, p₂, PreisachGrid.lt_iff_index_lt],
      by simp [p₂, p₃, PreisachGrid.lt_iff_index_lt]⟩
  · rw [fingerTreeAlgo_run_eq, fingerTreeRun_toList, extremumStack_figOverviewWordL8,
      pairs_figOverviewStackL8]
  · rw [fingerTreeAlgo_run_eq]
    have hnc := fingerTreeRun_nodeCount_le figOverviewWordL8
    rw [extremumStack_figOverviewWordL8, ExtremumStack.length_def, pairs_figOverviewStackL8,
      figOverviewPairsL8_def] at hnc
    simpa using hnc
  · rw [fingerTreeAlgo_run_eq]
    rw [extremumStack_figOverviewWordL8, ExtremumStack.length_def, pairs_figOverviewStackL8,
      figOverviewPairsL8_def] at hft
    simpa using hft.1
  · rw [fingerTreeAlgo_run_eq]
    exact hft.2.2.1
  · have hoc := onlineOutputChangeCost_of_forall_lt A figOverviewWordL8 hlt
    rw [extremumStack_figOverviewWordL8, ExtremumStack.length_def, pairs_figOverviewStackL8,
      figOverviewPairsL8_def] at hoc
    exact ⟨by simpa using hoc.1, by simpa using hoc.2.2⟩
  · rw [fingerTreeAlgo_run_eq]
    rw [extremumStack_figOverviewWordL8, ExtremumStack.length_def, pairs_figOverviewStackL8,
      figOverviewPairsL8_def] at hft
    have hlen : [p₁, p₂, p₃].length = 3 := rfl
    rw [hlen] at hft
    have hclog : 10 * Nat.clog 2 (3 + 1) + 6 = 26 := by decide
    omega

end FigureOverviewWitness

end Papers.arxiv_2606_05245

end
