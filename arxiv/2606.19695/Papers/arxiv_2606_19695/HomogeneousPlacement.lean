module

/-
Source paper attribution (adapted work):
* Authors: Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
* Title: A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection
* Source: arXiv:2606.19695 (v1), https://arxiv.org/abs/2606.19695
* Copyright: Copyright © 2026 Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
* License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
* Disclaimer: Provided without warranties; see CC BY 4.0 Section 5.
* Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
* Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import PaperLib.Optimization.SubmodularityRatio.AdditiveWeakSubmodularity
public import Papers.arxiv_2606_19695.SensorPlacement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous Sensor Placement (Corollary 1), Section 5 Baselines, and Joint Non-Vacuity

This module formalizes Corollary 1 (`sensorPlacement.tex:117-124`,
Appendix E `appendix.tex:550-554`), Section 5.3–5.4 performance metrics and uniform-scheduling
baselines (`experiments.tex:70-110`), and a joint intended-domain non-vacuity witness for
`arXiv:2606.19695v1`:

1. **Corollary 1 (`sensorPlacement.tex:117-124`, Appendix E
   `appendix.tex:550-554`)**:
   - Homogeneous sensor model `IsHomogeneousSensingModel` on the Cartesian product ground set
     $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$ (all sensors in $\mathcal{V}$ share identical
     detection probability and coverage matrix at every location $\ell \in \mathcal{L}$).
   - Relabeling marginal-return invariance `IsHomogeneousSensingModel.marginalReturn_eq_swap_sensor`
     via `schedulingGameValue_eq_of_subGameMatrix_equiv`.
   - Cardinality-greedy approximation engine `greedy_cardinality_approx_of_step_dom` yielding both
     the finite-$B$ factor $1 - (1 - 1/B)^B$ and the exponential factor $1 - 1/e$.
   - Direct product-space **Corollary 1** on $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$ under
     `IsProductFeasiblePlacement B` and `IsHomogeneousSensingModel M`
     (`greedy_homogeneous_schedulingGameValue_sdiffConst_bound`,
     `greedy_homogeneous_schedulingGameValue_sdiffConst_B_bound`,
     `greedy_homogeneous_schedulingGameValue_boundedConst_bound`,
     `greedy_homogeneous_schedulingGameValue_topB_bound`,
     `greedy_homogeneous_schedulingGameValue_bound`), together with the reduced uniform-matroid
     location-subset formulation (`greedy_uniformMatroid_approx_sdiff`,
     `greedy_uniformMatroid_schedulingGameValue_sdiffConst_bound`,
     `greedy_uniformMatroid_schedulingGameValue_boundedConst_bound`,
     `greedy_uniformMatroid_schedulingGameValue_topB_bound`).
2. **Section 5.3–5.4 (`experiments.tex:70-110`)**:
   - Placement performance ratio `placementPerformanceRatio` ($\rho = v(\mathcal{S}^g) /
     v(\mathcal{S}^{\mathrm{OPT}})$) with `placementPerformanceRatio_le_one` and
     `placementPerformanceRatio_ge_of_partitionMatroid`.
   - Uniform orientation scheduling baseline `uniformOrientationStrategy`, `jointUniformStrategy`,
     `uniformSchedulingValue`, and dominance theorem
     `uniformSchedulingValue_le_schedulingGameValue` ($v_{\mathrm{uniform}}(\mathcal{S}) \le
     v(\mathcal{S})$).
3. **Joint Intended-Domain Non-Vacuity Witness**:
   - Concrete $[0, 1]$-normalized homogeneous `SensingModel` `benchmarkSensingModel` on the
     product space $\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ (non-injective `Prod.fst`),
     $\Theta = \mathrm{Fin}\ 2$, $J = \mathrm{Fin}\ 2$, with a strictly mixed Nash equilibrium
     ($x^\star = (4/7, 3/7)$, $y^\star = (3/7, 4/7)$, $v = 4/35$) strictly beating both uniform
     scheduling ($1/10$) and every pure strategy, and budget $B = 2$ (so $B - 1 = 1 > 0$), jointly
     witnessing Problem 1, Theorems 1–3, Lemma 1, Problem 2, Corollary 1 on $\mathcal{V} \times
     \mathcal{L}$, and uniform-baseline dominance (`joint_framework_nonvacuity`).
-/

public section

namespace Papers.arxiv_2606_19695

/-! ### Corollary 1 & Appendix E: Homogeneous sensors and $(1 - 1/e)$ greedy guarantee -/

section HomogeneousCorollary

/-- **Homogeneous sensor model on $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$
(`sensorPlacement.tex:117-124`, Appendix E `appendix.tex:550-554`)**: all sensors in $\mathcal{V}$
are identical, so at every candidate location $\ell \in \mathcal{L}$ any two sensors
$s_1, s_2 \in \mathcal{V}$ have the same detection probability $p_{\mathrm{detect}}$ and the same
coverage matrix $V^{(s, \ell)}_{k, j}$. -/
@[expose] def IsHomogeneousSensingModel {V L Θ J : Type*} (M : SensingModel (V × L) Θ J) :
    Prop :=
  ∀ (s₁ s₂ : V) (ℓ : L),
    M.pDetect (s₁, ℓ) = M.pDetect (s₂, ℓ) ∧
      M.coverageCount (s₁, ℓ) = M.coverageCount (s₂, ℓ)

/-- When two candidate assignments $q_1, q_2 \in \mathcal{Q}$ have identical detection probability
and coverage matrix, their sub-game matrices $A^{q_1}$ and $A^{q_2}$ are identical. -/
theorem subGameMatrix_eq_of_pDetect_and_coverageCount_eq {Q Θ J : Type*}
    (M : SensingModel Q Θ J) {q₁ q₂ : Q}
    (hp : M.pDetect q₁ = M.pDetect q₂) (hV : M.coverageCount q₁ = M.coverageCount q₂) :
    subGameMatrix M q₁ = subGameMatrix M q₂ := by
  ext k j
  rw [subGameMatrix_def M, subGameMatrix_def M, hp, hV]

/-- When two candidate assignments $q_1, q_2 \in \mathcal{Q}$ have identical detection probability
and coverage matrix, their maximum contributions $\xi(s_{q_1})$ and $\xi(s_{q_2})$ are equal. -/
theorem sensorMaxContribution_eq_of_pDetect_and_coverageCount_eq {Q Θ J : Type*}
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) {q₁ q₂ : Q}
    (hp : M.pDetect q₁ = M.pDetect q₂) (hV : M.coverageCount q₁ = M.coverageCount q₂) :
    sensorMaxContribution M q₁ = sensorMaxContribution M q₂ := by
  simp [sensorMaxContribution_def, subGameMatrix_eq_of_pDetect_and_coverageCount_eq M hp hV]

/-- In a homogeneous sensing model on $\mathcal{V} \times \mathcal{L}$, any two sensors placed at
the same location $\ell$ induce identical sub-game matrices. -/
theorem IsHomogeneousSensingModel.subGameMatrix_eq {V L Θ J : Type*}
    {M : SensingModel (V × L) Θ J} (hhom : IsHomogeneousSensingModel M)
    (s₁ s₂ : V) (ℓ : L) :
    subGameMatrix M (s₁, ℓ) = subGameMatrix M (s₂, ℓ) :=
  subGameMatrix_eq_of_pDetect_and_coverageCount_eq M (hhom s₁ s₂ ℓ).1 (hhom s₁ s₂ ℓ).2

/-- In a homogeneous sensing model on $\mathcal{V} \times \mathcal{L}$, swapping the sensor
identity of a newly added pair $(s_1, \ell) \notin \mathcal{S}$ to another unused pair
$(s_2, \ell) \notin \mathcal{S}$ at the same location $\ell$ leaves the marginal return
$v(\cdot \mid \mathcal{S})$ unchanged. -/
theorem IsHomogeneousSensingModel.marginalReturn_eq_swap_sensor
    {V L Θ J : Type*} [DecidableEq V] [DecidableEq L]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    {M : SensingModel (V × L) Θ J} (hhom : IsHomogeneousSensingModel M)
    (S : Finset (V × L)) {s₁ s₂ : V} {ℓ : L}
    (h1 : (s₁, ℓ) ∉ S) (h2 : (s₂, ℓ) ∉ S) :
    marginalReturn (schedulingGameValue M) (s₁, ℓ) S =
      marginalReturn (schedulingGameValue M) (s₂, ℓ) S := by
  rw [marginalReturn_def, marginalReturn_def]
  congr 1
  let e : (insert (s₁, ℓ) S : Finset (V × L)) ≃ (insert (s₂, ℓ) S : Finset (V × L)) :=
    { toFun := fun q ↦
        if hq : q.1 = (s₁, ℓ) then
          ⟨(s₂, ℓ), Finset.mem_insert_self _ _⟩
        else
          ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne q.2 hq)⟩
      invFun := fun q ↦
        if hq : q.1 = (s₂, ℓ) then
          ⟨(s₁, ℓ), Finset.mem_insert_self _ _⟩
        else
          ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne q.2 hq)⟩
      left_inv := fun ⟨q, hq⟩ ↦ by
        refine Subtype.ext ?_
        by_cases hq1 : q = (s₁, ℓ)
        · simp [hq1]
        · have hqS : q ∈ S := Finset.mem_of_mem_insert_of_ne hq hq1
          have hq2 : q ≠ (s₂, ℓ) := fun h ↦ h2 (h ▸ hqS)
          simp [hq1, hq2]
      right_inv := fun ⟨q, hq⟩ ↦ by
        refine Subtype.ext ?_
        by_cases hq2 : q = (s₂, ℓ)
        · simp [hq2]
        · have hqS : q ∈ S := Finset.mem_of_mem_insert_of_ne hq hq2
          have hq1 : q ≠ (s₁, ℓ) := fun h ↦ h1 (h ▸ hqS)
          simp [hq2, hq1] }
  refine schedulingGameValue_eq_of_subGameMatrix_equiv M e fun ⟨q, hq⟩ ↦ ?_
  dsimp [e]
  split_ifs with hq1
  · rw [hq1]
    exact hhom.subGameMatrix_eq s₂ s₁ ℓ
  · rfl

/-- **Cardinality-Greedy Approximation Engine under Per-Step Dominance (Corollary 1 abstract engine,
`sensorPlacement.tex:118-124`, Appendix E `appendix.tex:550-554`, Proposition 2 of Hashemi et al.
2019)**: for any monotone set function $f : \mathrm{Finset}\ Q \to \mathbb{R}$ with
$f(\emptyset) = 0$, budget $B \ge 1$, $B$-step greedy trajectory
`IsGreedyPlacementTrajectory f sensorId B S_seq s_seq`, and target subset $S_{\mathrm{opt}}$ with
$|S_{\mathrm{opt}}| \le B$, if every $u \in S_{\mathrm{opt}} \setminus S_t$ satisfies
$f(u \mid S_t) \le f(s_t \mid S_t)$ at each step $t < B$ and $\epsilon \ge 0$ bounds
$f(u \mid T) - f(u \mid S) \le \epsilon$ whenever $S \subseteq T$, $|T \setminus S| \le B - 1$,
and $u \notin T$, then both
$$f(S_B) \ge \left(1 - \left(1 - \frac{1}{B}\right)^B\right)\big(f(S_{\mathrm{opt}}) -
  (B - 1) \epsilon\big)$$
and
$$f(S_B) \ge \left(1 - \frac{1}{e}\right)\big(f(S_{\mathrm{opt}}) -
  (B - 1) \epsilon\big).$$ -/
theorem greedy_cardinality_approx_of_step_dom {Q V : Type*}
    [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {sensorId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : S_opt.card ≤ B)
    (hstep_dom : ∀ t < B, ∀ u ∈ S_opt \ S_seq t,
      marginalReturn f u (S_seq t) ≤ marginalReturn f (s_seq t) (S_seq t))
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : ∀ ⦃S T : Finset Q⦄, S ⊆ T → (T \ S).card ≤ B - 1 → ∀ ⦃u : Q⦄, u ∉ T →
      marginalReturn f u T - marginalReturn f u S ≤ ε) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) :=
  Optimization.greedy_cardinality_approx_of_step_dom
    hf hf0 hB hgreedy hopt hstep_dom hε0 hweak

/-- **Corollary 1 on the full product ground set $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$
with set-difference weak-submodularity constant (`sensorPlacement.tex:117-124`,
Appendix E `appendix.tex:550-554`)**:
when all sensors in $\mathcal{V}$ are identical (`IsHomogeneousSensingModel M`), any $B$-step
partition-matroid greedy trajectory of Algorithm 2 on $\mathcal{V} \times \mathcal{L}$ (with
`sensorId = Prod.fst`) and any feasible placement $\mathcal{S}^{\mathrm{OPT}}$
(`IsProductFeasiblePlacement B S_opt`) satisfy both the exact $(1 - (1 - 1/B)^B)$ bound and the
$(1 - 1/e)$ bound with $\epsilon^{\Delta}_{v, B - 1}$. -/
theorem greedy_homogeneous_schedulingGameValue_sdiffConst_bound
    {V L Θ J : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel (V × L) Θ J) (hhom : IsHomogeneousSensingModel M)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset (V × L)} {s_seq : ℕ → V × L}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) Prod.fst B S_seq s_seq)
    {S_opt : Finset (V × L)} (hopt : IsProductFeasiblePlacement B S_opt) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
        schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
          schedulingGameValue M (S_seq B) := by
  refine greedy_cardinality_approx_of_step_dom (schedulingGameValue_mono M)
    (schedulingGameValue_empty M) hB hgreedy hopt.2 ?_
    (sdiffWeakSubmodularityConst_nonneg (schedulingGameValue M) (B - 1))
    (fun _ _ hST hcard _ huT ↦
      marginalReturn_sub_le_sdiffWeakSubmodularityConst (schedulingGameValue M) hST hcard huT)
  intro t ht u hu
  rcases u with ⟨s', ℓ⟩
  have hu_notMem : (s', ℓ) ∉ S_seq t := (Finset.mem_sdiff.mp hu).2
  have hdisj_t : IsUniqueSensorAssignment Prod.fst (S_seq t) :=
    (hgreedy.isUniqueSensorAssignment_and_card (Nat.le_of_lt ht)).1
  have hs_free_pool : s_seq t ∈ feasibleCandidatePool Prod.fst (S_seq t) := (hgreedy.2 t ht).1
  have hs_free_ne : ∀ p ∈ S_seq t, p.1 ≠ (s_seq t).1 :=
    ((mem_feasibleCandidatePool_iff_forall_sensorId_ne hdisj_t).mp hs_free_pool).2
  have hswap_notMem : ((s_seq t).1, ℓ) ∉ S_seq t := fun hmem ↦ hs_free_ne _ hmem rfl
  have hswap_pool : ((s_seq t).1, ℓ) ∈ feasibleCandidatePool Prod.fst (S_seq t) :=
    (mem_feasibleCandidatePool_iff_forall_sensorId_ne hdisj_t).mpr ⟨hswap_notMem, hs_free_ne⟩
  rw [hhom.marginalReturn_eq_swap_sensor (S_seq t) hu_notMem hswap_notMem]
  exact (hgreedy.2 t ht).2.2 ((s_seq t).1, ℓ) hswap_pool

/-- **Corollary 1 on the full product ground set $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$
with budget-$B$ set-difference weak-submodularity constant (`sensorPlacement.tex:117-124`,
Appendix E `appendix.tex:550-554`)**:
when all sensors in $\mathcal{V}$ are identical (`IsHomogeneousSensingModel M`), any $B$-step
partition-matroid greedy trajectory of Algorithm 2 on $\mathcal{V} \times \mathcal{L}$ (with
`sensorId = Prod.fst`) and any feasible placement $\mathcal{S}^{\mathrm{OPT}}$
(`IsProductFeasiblePlacement B S_opt`) satisfy both the exact $(1 - (1 - 1/B)^B)$ bound and the
$(1 - 1/e)$ bound with the literal budget index $\epsilon^{\Delta}_{v, B}$
(`sensorPlacement.tex:122`). -/
theorem greedy_homogeneous_schedulingGameValue_sdiffConst_B_bound
    {V L Θ J : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel (V × L) Θ J) (hhom : IsHomogeneousSensingModel M)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset (V × L)} {s_seq : ℕ → V × L}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) Prod.fst B S_seq s_seq)
    {S_opt : Finset (V × L)} (hopt : IsProductFeasiblePlacement B S_opt) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) B) ≤
        schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (S_seq B) := by
  have hbase := greedy_homogeneous_schedulingGameValue_sdiffConst_bound M hhom hB hgreedy hopt
  have hconst_le : sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) ≤
      sdiffWeakSubmodularityConst (schedulingGameValue M) B :=
    sdiffWeakSubmodularityConst_le (schedulingGameValue M) (B - 1)
      (sdiffWeakSubmodularityConst_nonneg (schedulingGameValue M) B)
      (fun _ _ hST hcard _ hi ↦
        marginalReturn_sub_le_sdiffWeakSubmodularityConst (schedulingGameValue M) hST
          (hcard.trans (Nat.sub_le B 1)) hi)
  have hsub_le : schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) B ≤
        schedulingGameValue M S_opt -
          ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) := by
    have hmul : ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) ≤
        ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) B :=
      mul_le_mul_of_nonneg_left hconst_le (Nat.cast_nonneg _)
    linarith
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfac1_nonneg : 0 ≤ 1 - (1 - 1 / (B : ℝ)) ^ B := by
    have h0 : 0 ≤ 1 - 1 / (B : ℝ) := by
      have : (1 : ℝ) / B ≤ 1 := (div_le_one hB_pos).mpr (by exact_mod_cast hB)
      linarith
    have h1 : 1 - 1 / (B : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / B := by positivity
      linarith
    have hpow : (1 - 1 / (B : ℝ)) ^ B ≤ 1 := pow_le_one₀ h0 h1
    linarith
  have hfac2_nonneg : 0 ≤ 1 - 1 / Real.exp 1 := by
    have h2 : 1 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp zero_le_one)
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left hsub_le hfac1_nonneg).trans hbase.1,
    (mul_le_mul_of_nonneg_left hsub_le hfac2_nonneg).trans hbase.2⟩

/-- **Corollary 1 on the full product ground set $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$
with the Lemma 1 top-$B$ sensor contribution bound (Equation `(13)`,
`sensorPlacement.tex:88-124`, Appendix E `appendix.tex:550-554`)**:
when all sensors in $\mathcal{V}$ are identical (`IsHomogeneousSensingModel M`), any $B$-step
partition-matroid greedy trajectory of Algorithm 2 on $\mathcal{V} \times \mathcal{L}$ satisfies
both the $(1 - (1 - 1/B)^B)$ and $(1 - 1/e)$ bounds with $2 \sum_{s \in \mathcal{S}^B} \xi(s)$. -/
theorem greedy_homogeneous_schedulingGameValue_topB_bound
    {V L Θ J : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel (V × L) Θ J) (hhom : IsHomogeneousSensingModel M)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset (V × L)} {s_seq : ℕ → V × L}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) Prod.fst B S_seq s_seq)
    {S_opt : Finset (V × L)} (hopt : IsProductFeasiblePlacement B S_opt) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B) ≤
        schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B) ≤
          schedulingGameValue M (S_seq B) := by
  have hbase := greedy_homogeneous_schedulingGameValue_sdiffConst_bound M hhom hB hgreedy hopt
  have hconst_le : sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) ≤
      topBSensorContributionSumBound M B := by
    refine sdiffWeakSubmodularityConst_le (schedulingGameValue M) (B - 1)
      (topBSensorContributionSumBound_nonneg M B) ?_
    intro S T hST hcard i hi
    calc
      marginalReturn (schedulingGameValue M) i T - marginalReturn (schedulingGameValue M) i S
          ≤ 2 * ∑ q ∈ T \ S, sensorMaxContribution M q :=
            marginalReturn_schedulingGameValue_sub_le_sdiff M hST hi
      _ = sensorContributionSumBound M (T \ S) :=
            (sensorContributionSumBound_def M (T \ S)).symm
      _ ≤ topBSensorContributionSumBound M B :=
            sensorContributionSumBound_le_topBSensorContributionSumBound M
              (hcard.trans (Nat.sub_le B 1))
  have hsub_le : schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B ≤
        schedulingGameValue M S_opt -
          ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) := by
    have hmul : ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) ≤
        ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B :=
      mul_le_mul_of_nonneg_left hconst_le (Nat.cast_nonneg _)
    linarith
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfac1_nonneg : 0 ≤ 1 - (1 - 1 / (B : ℝ)) ^ B := by
    have h0 : 0 ≤ 1 - 1 / (B : ℝ) := by
      have : (1 : ℝ) / B ≤ 1 := (div_le_one hB_pos).mpr (by exact_mod_cast hB)
      linarith
    have h1 : 1 - 1 / (B : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / B := by positivity
      linarith
    have hpow : (1 - 1 / (B : ℝ)) ^ B ≤ 1 := pow_le_one₀ h0 h1
    linarith
  have hfac2_nonneg : 0 ≤ 1 - 1 / Real.exp 1 := by
    have h2 : 1 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp zero_le_one)
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left hsub_le hfac1_nonneg).trans hbase.1,
    (mul_le_mul_of_nonneg_left hsub_le hfac2_nonneg).trans hbase.2⟩

/-- **Corollary 1 on $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$ with global additive
weak-submodularity bound (`sensorPlacement.tex:117-124`)**. -/
theorem greedy_homogeneous_schedulingGameValue_bound
    {V L Θ J : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel (V × L) Θ J) (hhom : IsHomogeneousSensingModel M)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset (V × L)} {s_seq : ℕ → V × L}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) Prod.fst B S_seq s_seq)
    {S_opt : Finset (V × L)} (hopt : IsProductFeasiblePlacement B S_opt)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : IsAdditiveWeakSubmodular (schedulingGameValue M) ε) :
    (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤
      schedulingGameValue M (S_seq B) := by
  have hbase := greedy_homogeneous_schedulingGameValue_sdiffConst_bound M hhom hB hgreedy hopt
  have hconst_le : sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) ≤ ε :=
    sdiffWeakSubmodularityConst_le (schedulingGameValue M) (B - 1) hε0
      (fun _ _ hST _ _ hi ↦ hweak hST hi)
  have hsub_le : schedulingGameValue M S_opt - ((B - 1 : ℕ) : ℝ) * ε ≤
      schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hconst_le (Nat.cast_nonneg (α := ℝ) (B - 1))
    linarith
  have hfac2_nonneg : 0 ≤ 1 - 1 / Real.exp 1 := by
    have h2 : 1 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp zero_le_one)
    linarith
  exact (mul_le_mul_of_nonneg_left hsub_le hfac2_nonneg).trans hbase.2

/-- **General Cardinality-Constrained Greedy Approximation Theorem (`appendix.tex:553`,
Proposition 2 of Hashemi et al. 2019)**: when `sensorId : Q → V` is injective on $Q$ (the reduced
uniform-matroid location-selection formulation of Corollary 1), any $B$-step greedy trajectory
satisfies both the $(1 - (1 - 1/B)^B)$ and $(1 - 1/e)$ bounds. -/
theorem greedy_uniformMatroid_approx_sdiff {Q V : Type*}
    [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {sensorId : Q → V} (hinj : Function.Injective sensorId) {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory f sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : S_opt.card ≤ B)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : ∀ ⦃S T : Finset Q⦄, S ⊆ T → (T \ S).card ≤ B - 1 → ∀ ⦃u : Q⦄, u ∉ T →
      marginalReturn f u T - marginalReturn f u S ≤ ε) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) := by
  refine greedy_cardinality_approx_of_step_dom hf hf0 hB hgreedy hopt ?_ hε0 hweak
  intro t ht u hu
  have hmem : u ∈ feasibleCandidatePool sensorId (S_seq t) := by
    rw [feasibleCandidatePool_eq_univ_sdiff_of_injective hinj]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
  exact (hgreedy.2 t ht).2.2 u hmem

/-- **Corollary 1 (reduced location-selection uniform-matroid form, `appendix.tex:553`)** with
global additive weak-submodularity bound $\epsilon \ge 0$. -/
theorem greedy_uniformMatroid_schedulingGameValue_bound
    {Q V Θ J : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq V]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) {sensorId : Q → V} (hinj : Function.Injective sensorId)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : IsAdditiveWeakSubmodular (schedulingGameValue M) ε) :
    (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤
      schedulingGameValue M (S_seq B) :=
  (greedy_uniformMatroid_approx_sdiff (schedulingGameValue_mono M) (schedulingGameValue_empty M)
    hinj hB hgreedy hopt.2 hε0 (fun _ _ hST _ _ huT ↦ hweak hST huT)).2

/-- **Corollary 1 (reduced uniform-matroid form, `appendix.tex:553`)** with
`sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1)`. -/
theorem greedy_uniformMatroid_schedulingGameValue_sdiffConst_bound
    {Q V Θ J : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq V]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) {sensorId : Q → V} (hinj : Function.Injective sensorId)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
        schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
          schedulingGameValue M (S_seq B) :=
  greedy_uniformMatroid_approx_sdiff (schedulingGameValue_mono M) (schedulingGameValue_empty M)
    hinj hB hgreedy hopt.2 (sdiffWeakSubmodularityConst_nonneg (schedulingGameValue M) (B - 1))
    (fun _ _ hST hcard _ huT ↦
      marginalReturn_sub_le_sdiffWeakSubmodularityConst (schedulingGameValue M) hST hcard huT)

/-- **Corollary 1 (reduced uniform-matroid form, `appendix.tex:553`)** with the Lemma 1 top-$B$
sensor contribution bound `topBSensorContributionSumBound M B`. -/
theorem greedy_uniformMatroid_schedulingGameValue_topB_bound
    {Q V Θ J : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq V]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) {sensorId : Q → V} (hinj : Function.Injective sensorId)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B) ≤
        schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B) ≤
          schedulingGameValue M (S_seq B) := by
  refine greedy_uniformMatroid_approx_sdiff (schedulingGameValue_mono M)
    (schedulingGameValue_empty M) hinj hB hgreedy hopt.2
    (topBSensorContributionSumBound_nonneg M B) ?_
  intro S T hST hcard u huT
  calc
    marginalReturn (schedulingGameValue M) u T -
        marginalReturn (schedulingGameValue M) u S
        ≤ 2 * ∑ q ∈ T \ S, sensorMaxContribution M q :=
          marginalReturn_schedulingGameValue_sub_le_sdiff M hST huT
    _ = sensorContributionSumBound M (T \ S) :=
          (sensorContributionSumBound_def M (T \ S)).symm
    _ ≤ topBSensorContributionSumBound M B :=
          sensorContributionSumBound_le_topBSensorContributionSumBound M
            (hcard.trans (Nat.sub_le B 1))

/-- **Corollary 1 on the full product ground set $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$
with the literal cardinality-bounded weak-submodularity constants $\epsilon_{v, B - 1}$ and
$\epsilon_{v, B}$ (`sensorPlacement.tex:117-124`, Appendix E
`appendix.tex:550-554`)**: using superadditivity of `schedulingGameValue M` on disjoint sensor
placements (`schedulingGameValue_superadditive`), when all sensors in $\mathcal{V}$ are identical
(`IsHomogeneousSensingModel M`), any $B$-step partition-matroid greedy trajectory of Algorithm 2
on $\mathcal{V} \times \mathcal{L}$ and any feasible placement $\mathcal{S}^{\mathrm{OPT}}$
(`IsProductFeasiblePlacement B S_opt`) satisfy both the exact $(1 - (1 - 1/B)^B)$ bound and the
$(1 - 1/e)$ bound with both $\epsilon_{v, B - 1}$ and the literal $\epsilon_{v, B}$. -/
theorem greedy_homogeneous_schedulingGameValue_boundedConst_bound
    {V L Θ J : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel (V × L) Θ J) (hhom : IsHomogeneousSensingModel M)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset (V × L)} {s_seq : ℕ → V × L}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) Prod.fst B S_seq s_seq)
    {S_opt : Finset (V × L)} (hopt : IsProductFeasiblePlacement B S_opt) :
    ((1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
          schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
          schedulingGameValue M (S_seq B)) ∧
    ((1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (S_seq B)) := by
  refine Optimization.greedy_cardinality_approx_of_superadditive (schedulingGameValue_mono M)
    (schedulingGameValue_empty M) (fun _ _ hdisj ↦ schedulingGameValue_superadditive M hdisj)
    hB hgreedy hopt.2 ?_
  intro t ht u hu
  rcases u with ⟨s', ℓ⟩
  have hu_notMem : (s', ℓ) ∉ S_seq t := (Finset.mem_sdiff.mp hu).2
  have hdisj_t : IsUniqueSensorAssignment Prod.fst (S_seq t) :=
    (hgreedy.isUniqueSensorAssignment_and_card (Nat.le_of_lt ht)).1
  have hs_free_pool : s_seq t ∈ feasibleCandidatePool Prod.fst (S_seq t) := (hgreedy.2 t ht).1
  have hs_free_ne : ∀ p ∈ S_seq t, p.1 ≠ (s_seq t).1 :=
    ((mem_feasibleCandidatePool_iff_forall_sensorId_ne hdisj_t).mp hs_free_pool).2
  have hswap_notMem : ((s_seq t).1, ℓ) ∉ S_seq t := fun hmem ↦ hs_free_ne _ hmem rfl
  have hswap_pool : ((s_seq t).1, ℓ) ∈ feasibleCandidatePool Prod.fst (S_seq t) :=
    (mem_feasibleCandidatePool_iff_forall_sensorId_ne hdisj_t).mpr ⟨hswap_notMem, hs_free_ne⟩
  rw [hhom.marginalReturn_eq_swap_sensor (S_seq t) hu_notMem hswap_notMem]
  exact (hgreedy.2 t ht).2.2 ((s_seq t).1, ℓ) hswap_pool

/-- **Corollary 1 (reduced uniform-matroid form, `appendix.tex:553`)** with the literal
cardinality-bounded weak-submodularity constants $\epsilon_{v, B - 1}$ and $\epsilon_{v, B}$
(`boundedWeakSubmodularityConst (schedulingGameValue M)`). -/
theorem greedy_uniformMatroid_schedulingGameValue_boundedConst_bound
    {Q V Θ J : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq V]
    [Fintype Θ] [Nonempty Θ] [Fintype J] [Nonempty J]
    (M : SensingModel Q Θ J) {sensorId : Q → V} (hinj : Function.Injective sensorId)
    {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt) :
    ((1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
          schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) (B - 1)) ≤
          schedulingGameValue M (S_seq B)) ∧
    ((1 - (1 - 1 / (B : ℝ)) ^ B) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (schedulingGameValue M S_opt -
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) B) ≤
          schedulingGameValue M (S_seq B)) := by
  refine Optimization.greedy_cardinality_approx_of_superadditive (schedulingGameValue_mono M)
    (schedulingGameValue_empty M) (fun _ _ hdisj ↦ schedulingGameValue_superadditive M hdisj)
    hB hgreedy hopt.2 ?_
  intro t ht u hu
  have hmem : u ∈ feasibleCandidatePool sensorId (S_seq t) := by
    rw [feasibleCandidatePool_eq_univ_sdiff_of_injective hinj]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
  exact (hgreedy.2 t ht).2.2 u hmem

end HomogeneousCorollary

/-! ### Section 5.3–5.4: Performance ratio and uniform-scheduling baseline -/

section ExperimentsAndBaselines

variable {Q V Θ J : Type*} [DecidableEq Q] [Fintype Θ] [Fintype J]

/-- **Section 5.3 placement performance ratio
$\rho = v(\mathcal{S}^g) / v(\mathcal{S}^{\mathrm{OPT}})$ (`experiments.tex:73-77`)**. -/
@[expose] noncomputable def placementPerformanceRatio
    (M : SensingModel Q Θ J) (S_g S_opt : Finset Q) : ℝ :=
  schedulingGameValue M S_g / schedulingGameValue M S_opt

/-- Definitional formula for `placementPerformanceRatio`. -/
theorem placementPerformanceRatio_def
    (M : SensingModel Q Θ J) (S_g S_opt : Finset Q) :
    placementPerformanceRatio M S_g S_opt =
      schedulingGameValue M S_g / schedulingGameValue M S_opt :=
  rfl

/-- For any feasible placement $\mathcal{S}^g$ and optimal placement $\mathcal{S}^{\mathrm{OPT}}$
(`IsOptimalSensorPlacement M sensorId B S_opt`) with positive optimal value
$v(\mathcal{S}^{\mathrm{OPT}}) > 0$, the performance ratio satisfies $\rho \le 1$. -/
theorem placementPerformanceRatio_le_one [DecidableEq V]
    (M : SensingModel Q Θ J) {sensorId : Q → V} {B : ℕ} {S_g S_opt : Finset Q}
    (hFeas : IsFeasiblePlacement sensorId B S_g)
    (hOpt : IsOptimalSensorPlacement M sensorId B S_opt)
    (hv_pos : 0 < schedulingGameValue M S_opt) :
    placementPerformanceRatio M S_g S_opt ≤ 1 := by
  rw [placementPerformanceRatio_def M]
  exact (div_le_one hv_pos).mpr (hOpt.2 S_g hFeas)

/-- Under the hypotheses of Theorem 3 with $v(\mathcal{S}^{\mathrm{OPT}}) > 0$, the placement
performance ratio satisfies
$$\rho = \frac{v(\mathcal{S}^g)}{v(\mathcal{S}^{\mathrm{OPT}})} \ge
  \frac{1}{2}\left(1 - \frac{(B - 1) \cdot 2 \sum_{s \in \mathcal{S}^B} \xi(s)}
    {v(\mathcal{S}^{\mathrm{OPT}})}\right).$$ -/
theorem placementPerformanceRatio_ge_of_partitionMatroid
    [Fintype Q] [DecidableEq V] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (sensorId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsGreedyPlacementTrajectory (schedulingGameValue M) sensorId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : IsFeasiblePlacement sensorId B S_opt)
    (hv_pos : 0 < schedulingGameValue M S_opt) :
    (1 / 2 : ℝ) * (1 - ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B /
      schedulingGameValue M S_opt) ≤
        placementPerformanceRatio M (S_seq B) S_opt := by
  rw [placementPerformanceRatio_def]
  have hthm3 := greedy_partitionMatroid_schedulingGameValue_topB_bound
    M sensorId hB hgreedy hopt
  have hdiv := div_le_div_of_nonneg_right hthm3 hv_pos.le
  have heq : (1 / 2 : ℝ) * (schedulingGameValue M S_opt -
      ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B) /
      schedulingGameValue M S_opt =
      (1 / 2 : ℝ) * (1 - ((B - 1 : ℕ) : ℝ) * topBSensorContributionSumBound M B /
        schedulingGameValue M S_opt) := by
    field_simp [hv_pos.ne']
  linarith

/-- **Per-sensor uniform orientation strategy (`experiments.tex:88-95`)**: assigns equal probability
$1 / |\Theta|$ to each orientation $\theta \in \Theta$. -/
@[expose] noncomputable def uniformOrientationStrategy (Θ' : Type*) [Fintype Θ'] [Nonempty Θ'] :
    Convexity.StdSimplex ℝ Θ' :=
  mkStdSimplex (fun _ ↦ (Fintype.card Θ' : ℝ)⁻¹)
    (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

@[simp, grind =]
theorem weights_uniformOrientationStrategy_apply [Nonempty Θ] (k : Θ) :
    (uniformOrientationStrategy Θ).weights k = (Fintype.card Θ : ℝ)⁻¹ :=
  rfl

/-- **Joint uniform product orientation strategy (`experiments.tex:88-107`)**: each deployed sensor
$q \in \mathcal{S}$ independently plays `uniformOrientationStrategy Θ`. -/
@[expose] noncomputable def jointUniformStrategy [Nonempty Θ] (S : Finset Q) :
    Convexity.StdSimplex ℝ (S → Θ) :=
  productMixedStrategy (fun _ : S ↦ uniformOrientationStrategy Θ)

/-- **Worst-case detection utility under uniform orientation scheduling
(`experiments.tex:90-107`)**:
$$v_{\mathrm{uniform}}(\mathcal{S}) = \min_{j \in J} \big(\bar{x}_{\mathcal{S}}^\top
  A^{\mathcal{S}}\big)_j.$$ -/
@[expose] noncomputable def uniformSchedulingValue [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun j : J ↦ intruderLoss (defenderPayoffMatrix M S) (jointUniformStrategy S) j)

/-- Definitional formula for `uniformSchedulingValue`. -/
theorem uniformSchedulingValue_def [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) :
    uniformSchedulingValue M S =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : J ↦ intruderLoss (defenderPayoffMatrix M S) (jointUniformStrategy S) j) :=
  rfl

/-- **Section 5.4 Dominance of Equilibrium Orientation Scheduling over Uniform Orientation
Scheduling (`experiments.tex:88-110`)**: for every sensor placement $\mathcal{S} \subseteq
\mathcal{Q}$, the Nash equilibrium scheduling game value $v(\mathcal{S})$ is at least the
worst-case detection utility $v_{\mathrm{uniform}}(\mathcal{S})$ achieved by uniform orientation
scheduling:
$$v_{\mathrm{uniform}}(\mathcal{S}) \le v(\mathcal{S}).$$ -/
theorem uniformSchedulingValue_le_schedulingGameValue [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) :
    uniformSchedulingValue M S ≤ schedulingGameValue M S := by
  rw [uniformSchedulingValue_def, schedulingGameValue_def]
  exact (inf_expectedGamePayoff_le_matrixGameValue
    (defenderPayoffMatrix M S) (jointUniformStrategy S)).2

end ExperimentsAndBaselines

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

/-- Genuine $[0, 1]$-normalized homogeneous `SensingModel` on the Cartesian product ground set
$\mathcal{Q} = \mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ ($\mathcal{V} = \mathrm{Fin}\ 2$ sensors,
$\mathcal{L} = \mathrm{Fin}\ 2$ locations, non-injective `Prod.fst`), $\Theta = \mathrm{Fin}\ 2$,
$J = \mathrm{Fin}\ 2$:
- Every sensor has $p_{\mathrm{detect}} = 1 - e^{-1/20} \in [1/32, 1 - e^{-1/2}] \subset (0, 1)$.
- At location $\ell = 0$, the coverage matrix is $\begin{pmatrix} 4 & 1 \\ 0 & 4 \end{pmatrix}$,
  giving sub-game matrix $A^{(s, 0)} = \begin{pmatrix} 1/5 & 1/20 \\ 0 & 1/5 \end{pmatrix}$ with
  strictly mixed Nash equilibrium $x^\star = (4/7, 3/7)$, $y^\star = (3/7, 4/7)$, value
  $v(\{(0, 0)\}) = 4/35$, uniform scheduling value $v_{\mathrm{uniform}}(\{(0, 0)\}) = 1/10 < 4/35$,
  and pure-strategy security levels $1/20, 0 < 4/35$.
- At location $\ell = 1$, the coverage matrix is $\begin{pmatrix} 2 & 2 \\ 0 & 0 \end{pmatrix}$,
  giving sub-game matrix $A^{(s, 1)} = \begin{pmatrix} 1/10 & 1/10 \\ 0 & 0 \end{pmatrix}$. -/
@[expose] noncomputable def benchmarkSensingModel :
    SensingModel (Fin 2 × Fin 2) (Fin 2) (Fin 2) where
  pMin _ := 1 / 32
  pMax _ := 1 - Real.exp (-1 / 2)
  pDetect _ := 1 - Real.exp (-1 / 20)
  coverageCount q k j :=
    if q.2 = 0 then
      if k = 0 then (if j = 0 then 4 else 1) else (if j = 0 then 0 else 4)
    else
      if k = 0 then 2 else 0
  pMin_pos _ := by norm_num
  pMin_lt_pMax _ := by
    have h1 : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
    linarith
  pMax_lt_one _ := sub_lt_self 1 (Real.exp_pos (-1 / 2))
  pMin_le_pDetect _ := by
    have h1 : Real.exp (-1 / 20 : ℝ) ≤ 20 / 21 := by
      rw [show (-1 / 20 : ℝ) = -(1 / 20) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 20 : ℝ)])
    linarith
  pDetect_le_pMax _ := by
    have h1 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-1 / 20 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith

/-- `benchmarkSensingModel` is homogeneous across sensors (`IsHomogeneousSensingModel`). -/
theorem isHomogeneousSensingModel_benchmarkSensingModel :
    IsHomogeneousSensingModel benchmarkSensingModel :=
  fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- Sub-game matrix formula for `benchmarkSensingModel`. -/
theorem subGameMatrix_benchmarkSensingModel (q : Fin 2 × Fin 2) (k j : Fin 2) :
    subGameMatrix benchmarkSensingModel q k j =
      if q.2 = 0 then
        if k = 0 then (if j = 0 then 1 / 5 else 1 / 20) else (if j = 0 then 0 else 1 / 5)
      else
        if k = 0 then 1 / 10 else 0 := by
  rw [subGameMatrix_def]
  have hlog : Real.log (1 - benchmarkSensingModel.pDetect q) = -1 / 20 := by
    change Real.log (1 - (1 - Real.exp (-1 / 20))) = -1 / 20
    rw [sub_sub_cancel, Real.log_exp]
  rw [hlog]
  dsimp [benchmarkSensingModel]
  split_ifs <;> norm_num

/-- Every payoff entry of `benchmarkSensingModel` on any subset
$S \subseteq \mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ lies in $[0, 1]$ (`experiments.tex:39`,
Footnote 2). -/
theorem defenderPayoffMatrix_benchmarkSensingModel_le_one
    (S : Finset (Fin 2 × Fin 2)) (i : S → Fin 2) (j : Fin 2) :
    defenderPayoffMatrix benchmarkSensingModel S i j ≤ 1 := by
  rw [defenderPayoffMatrix_eq_sum_subGameMatrix]
  calc
    ∑ q : S, subGameMatrix benchmarkSensingModel q.1 (i q) j
        ≤ ∑ q : S, (if q.1.2 = 0 then (1 / 5 : ℝ) else 1 / 10) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [subGameMatrix_benchmarkSensingModel]
          split_ifs <;> norm_num
    _ = ∑ q ∈ S, (if q.2 = 0 then (1 / 5 : ℝ) else 1 / 10) :=
          Finset.sum_coe_sort S (fun q ↦ if q.2 = 0 then (1 / 5 : ℝ) else 1 / 10)
    _ ≤ ∑ q : Fin 2 × Fin 2, (if q.2 = 0 then (1 / 5 : ℝ) else 1 / 10) :=
          Finset.sum_le_univ_sum_of_nonneg fun q ↦ by split_ifs <;> norm_num
    _ ≤ 1 := by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
          norm_num

/-- **Joint Intended-Domain Non-Vacuity Theorem**:
simultaneously witnesses on the $[0, 1]$-normalized homogeneous product model
`benchmarkSensingModel : SensingModel (Fin 2 × Fin 2) (Fin 2) (Fin 2)` (with non-injective
`Prod.fst` and budget $B = 2$ so $B - 1 = 1 > 0$):
1. `IsHomogeneousSensingModel M`,
2. Exact positive strictly-mixed Nash equilibrium value $v(\{(0, 0)\}) = 4/35 > 0$,
3. Strict dominance over uniform orientation scheduling
   ($v_{\mathrm{uniform}}(\{(0, 0)\}) = 1/10 < 4/35 = v(\{(0, 0)\})$),
4. Strict dominance over every pure defender orientation strategy,
5. Theorem 1 distributed best response optimality,
6. Theorem 2 Algorithm 1 convergence gap bound for the canonical DES rollout for all $T \ge 1$,
7. Problem 2 feasibility, Lemma 1 monotonicity/weak-submodularity, Theorem 3 partition-matroid
   greedy bound, and Corollary 1 homogeneous product-space greedy bound at budget $B = 2$ (with
   $B - 1 = 1 > 0$ and strictly positive greedy value $v(\mathcal{S}^g) \ge 4/35 > 0$). -/
theorem joint_framework_nonvacuity :
    let M := benchmarkSensingModel
    let S₀ : Finset (Fin 2 × Fin 2) := {(0, 0)}
    let S₂ : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    IsHomogeneousSensingModel M ∧
      schedulingGameValue M S₀ = 4 / 35 ∧
      uniformSchedulingValue M S₀ = 1 / 10 ∧
      uniformSchedulingValue M S₀ < schedulingGameValue M S₀ ∧
      (∀ i : S₀ → Fin 2,
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ defenderPayoffMatrix M S₀ i j) <
          schedulingGameValue M S₀) ∧
      (∀ y : Convexity.StdSimplex ℝ (Fin 2),
        ∀ x : Convexity.StdSimplex ℝ (S₀ → Fin 2),
          expectedGamePayoff (defenderPayoffMatrix M S₀) x y ≤
            expectedGamePayoff (defenderPayoffMatrix M S₀) (distributedBestResponse M S₀ y) y) ∧
      (∀ {T : ℕ} (hT : 1 ≤ T),
        |schedulingGameValue M S₀ -
          desEmpiricalValue M S₀
            (canonicalDesDefenderSeq M S₀ (desBeta (Fin 2) T))
            (canonicalDesIntruderSeq M S₀ (desBeta (Fin 2) T)) hT| ≤
          desEpsilon (Fin 2) T T) ∧
      (∃ s_seq : ℕ → Fin 2 × Fin 2,
        IsGreedyPlacementTrajectory (schedulingGameValue M) Prod.fst 2
          (canonicalGreedyPlacementSeq (schedulingGameValue M) Prod.fst) s_seq ∧
          IsProductFeasiblePlacement 2 (greedySensorPlacement M Prod.fst 2) ∧
          4 / 35 ≤ schedulingGameValue M (greedySensorPlacement M Prod.fst 2) ∧
          (1 / 2 : ℝ) * (schedulingGameValue M S₂ -
            ((2 - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) 2) ≤
              schedulingGameValue M (greedySensorPlacement M Prod.fst 2) ∧
          (1 - 1 / Real.exp 1) * (schedulingGameValue M S₂ -
            ((2 - 1 : ℕ) : ℝ) * sdiffWeakSubmodularityConst (schedulingGameValue M) (2 - 1)) ≤
              schedulingGameValue M (greedySensorPlacement M Prod.fst 2) ∧
          (1 / 2 : ℝ) * (schedulingGameValue M S₂ -
            ((2 - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) 2) ≤
              schedulingGameValue M (greedySensorPlacement M Prod.fst 2) ∧
          (1 - 1 / Real.exp 1) * (schedulingGameValue M S₂ -
            ((2 - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst (schedulingGameValue M) 2) ≤
              schedulingGameValue M (greedySensorPlacement M Prod.fst 2)) := by
  intro M S₀ S₂
  let u₀ : S₀ := ⟨(0, 0), Finset.mem_singleton_self (0, 0)⟩
  let i₀ : S₀ → Fin 2 := fun _ ↦ 0
  let i₁ : S₀ → Fin 2 := fun _ ↦ 1
  have hA_S₀ : ∀ (i : S₀ → Fin 2) (j : Fin 2),
      defenderPayoffMatrix M S₀ i j =
        if i u₀ = 0 then (if j = 0 then 1 / 5 else 1 / 20) else (if j = 0 then 0 else 1 / 5) := by
    intro i j
    dsimp [M]
    rw [defenderPayoffMatrix_eq_sum_subGameMatrix, Finset.univ_unique, Finset.sum_singleton]
    have hq : (default : S₀) = u₀ := Subsingleton.elim _ _
    rw [hq, subGameMatrix_benchmarkSensingModel]
    have hu₀ : u₀.1.2 = 0 := rfl
    rw [hu₀]
    simp
  have hsum_S₀ : ∀ f : (S₀ → Fin 2) → ℝ, ∑ i : S₀ → Fin 2, f i = f i₀ + f i₁ := by
    intro f
    let e : Fin 2 ≃ (S₀ → Fin 2) :=
      { toFun := fun k _ ↦ k
        invFun := fun i ↦ i u₀
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ by
          funext q
          rw [Subsingleton.elim q u₀] }
    rw [← Fintype.sum_equiv e (fun k ↦ f (e k)) f (fun _ ↦ rfl), Fin.sum_univ_two]
    rfl
  let xStar : Convexity.StdSimplex ℝ (S₀ → Fin 2) :=
    mkStdSimplex (fun i ↦ if i u₀ = 0 then (4 / 7 : ℝ) else 3 / 7)
      (fun i ↦ by split_ifs <;> norm_num)
      (by rw [hsum_S₀]; simp [i₀, i₁]; norm_num)
  let yStar : Convexity.StdSimplex ℝ (Fin 2) :=
    mkStdSimplex (fun j ↦ if j = 0 then (3 / 7 : ℝ) else 4 / 7)
      (fun j ↦ by split_ifs <;> norm_num)
      (by rw [Fin.sum_univ_two]; norm_num)
  have hNE : IsZeroSumNashEquilibrium (defenderPayoffMatrix M S₀) xStar yStar := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [expectedGamePayoff_def, expectedGamePayoff_def, hsum_S₀, hsum_S₀]
      simp only [Fin.sum_univ_two, hA_S₀, xStar, yStar, weights_mkStdSimplex_apply, i₀, i₁,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have htot : x.weights (fun _ ↦ 0) + x.weights (fun _ ↦ 1) = 1 := by
        simpa [hsum_S₀, i₀, i₁] using x.total_of_fintype
      linarith
    · rw [expectedGamePayoff_def, expectedGamePayoff_def, hsum_S₀, hsum_S₀]
      simp only [Fin.sum_univ_two, hA_S₀, xStar, yStar, weights_mkStdSimplex_apply, i₀, i₁,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have htot : y.weights 0 + y.weights 1 = 1 := by
        rw [← Fin.sum_univ_two]
        exact y.total_of_fintype
      linarith
  have hv_S₀ : schedulingGameValue M S₀ = 4 / 35 := by
    rw [schedulingGameValue_def, matrixGameValue_eq_of_isZeroSumNashEquilibrium hNE,
      expectedGamePayoff_def, hsum_S₀]
    simp only [Fin.sum_univ_two, hA_S₀, xStar, yStar, weights_mkStdSimplex_apply, i₀, i₁,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    norm_num
  have hunif_S₀ : uniformSchedulingValue M S₀ = 1 / 10 := by
    have hloss : ∀ j : Fin 2,
        intruderLoss (defenderPayoffMatrix M S₀) (jointUniformStrategy S₀) j =
          if j = 0 then 1 / 10 else 1 / 8 := by
      intro j
      have h1 := expectedGamePayoff_productMixedStrategy M S₀
        (fun _ : S₀ ↦ uniformOrientationStrategy (Fin 2)) (Convexity.StdSimplex.single j)
      rw [expectedGamePayoff_single_right, ← intruderLoss_def, Finset.univ_unique,
        Finset.sum_singleton] at h1
      change intruderLoss (defenderPayoffMatrix M S₀) (jointUniformStrategy S₀) j = _ at h1
      rw [h1, expectedGamePayoff_single_right, Fin.sum_univ_two]
      have hq : (default : S₀) = u₀ := Subsingleton.elim _ _
      dsimp [M]
      rw [hq, subGameMatrix_benchmarkSensingModel, subGameMatrix_benchmarkSensingModel]
      have hu₀ : u₀.1.2 = 0 := rfl
      rw [hu₀]
      fin_cases j <;> simp [Fintype.card_fin] <;> norm_num
    rw [uniformSchedulingValue_def]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by rw [hloss]; norm_num)
    · rw [Finset.le_inf'_iff]
      intro j _
      rw [hloss j]
      fin_cases j <;> norm_num
  have hpure : ∀ i : S₀ → Fin 2,
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ defenderPayoffMatrix M S₀ i j) <
        schedulingGameValue M S₀ := by
    intro i
    rw [hv_S₀]
    by_cases hi : i u₀ = 0
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_lt ?_
      rw [hA_S₀, hi]
      norm_num
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_lt ?_
      rw [hA_S₀]
      simp only [hi, ↓reduceIte]
      norm_num
  refine ⟨isHomogeneousSensingModel_benchmarkSensingModel, hv_S₀, hunif_S₀, by linarith, hpure,
    fun y x ↦ distributedBestResponse_isMax M S₀ y x, fun {T} hT ↦ ?_, ?_⟩
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    exact abs_schedulingGameValue_sub_desEmpiricalValue_le M S₀
      (defenderPayoffMatrix_benchmarkSensingModel_le_one S₀) hT hT_pos
      (isDesTrajectory_canonical M S₀ (desBeta_pos (Fin 2) T))
      (inf_sum_intruderLoss_le_T M S₀
        (defenderPayoffMatrix_benchmarkSensingModel_le_one S₀) _ T)
  · have hcard : 2 ≤ ((Finset.univ : Finset (Fin 2 × Fin 2)).image Prod.fst).card := by
      decide
    obtain ⟨s_seq, hgreedy⟩ :=
      exists_isGreedyPlacementTrajectory_canonical (schedulingGameValue M)
        (Prod.fst : Fin 2 × Fin 2 → Fin 2) hcard
    have hS₂_feas : IsProductFeasiblePlacement 2 S₂ := by
      refine ⟨?_, by decide⟩
      intro s
      fin_cases s <;> decide
    have hstep0_ge : 4 / 35 ≤ schedulingGameValue M (greedySensorPlacement M Prod.fst 2) := by
      have hcand0 : ((0 : Fin 2), (0 : Fin 2)) ∈
          feasibleCandidatePool (Prod.fst : Fin 2 × Fin 2 → Fin 2)
            (canonicalGreedyPlacementSeq (schedulingGameValue M) Prod.fst 0) := by
        rw [hgreedy.1, mem_feasibleCandidatePool_iff]
        refine ⟨Finset.notMem_empty _, ?_⟩
        intro s
        fin_cases s <;> decide
      have hg0 := (hgreedy.2 0 (by decide)).2.2 (0, 0) hcand0
      rw [hgreedy.1, marginalReturn_def, marginalReturn_def, schedulingGameValue_empty, sub_zero,
        sub_zero] at hg0
      have hS1_eq : canonicalGreedyPlacementSeq (schedulingGameValue M) Prod.fst 1 =
          insert (s_seq 0) ∅ := by
        rw [(hgreedy.2 0 (by decide)).2.1, hgreedy.1]
      have hS1_le_S2 : schedulingGameValue M
          (canonicalGreedyPlacementSeq (schedulingGameValue M) Prod.fst 1) ≤
            schedulingGameValue M (greedySensorPlacement M Prod.fst 2) :=
        schedulingGameValue_mono M (hgreedy.subset_of_le (by decide) le_rfl)
      have hS₀_eq : insert ((0 : Fin 2), (0 : Fin 2)) ∅ = S₀ := rfl
      rw [hS₀_eq, hv_S₀, ← hS1_eq] at hg0
      exact hg0.trans hS1_le_S2
    have hthm3 := greedy_partitionMatroid_schedulingGameValue_sdiffConst_bound
      M Prod.fst (by decide : 1 ≤ 2) hgreedy hS₂_feas
    have hcor1 := (greedy_homogeneous_schedulingGameValue_sdiffConst_bound
      M isHomogeneousSensingModel_benchmarkSensingModel (by decide : 1 ≤ 2) hgreedy hS₂_feas).2
    have hthm3_bnd := (greedySensorPlacement_boundedConst_bound
      M Prod.fst (by decide : 1 ≤ 2) hS₂_feas).2
    have hcor1_bnd := (greedy_homogeneous_schedulingGameValue_boundedConst_bound
      M isHomogeneousSensingModel_benchmarkSensingModel (by decide : 1 ≤ 2) hgreedy hS₂_feas).2.2
    exact ⟨s_seq, hgreedy, hgreedy.isFeasiblePlacement, hstep0_ge, hthm3, hcor1,
      hthm3_bnd, hcor1_bnd⟩

end JointNonVacuity

attribute [nolint defsWithUnderscore]
  IsHomogeneousSensingModel
  placementPerformanceRatio
  uniformOrientationStrategy
  jointUniformStrategy
  uniformSchedulingValue
  benchmarkSensingModel

end Papers.arxiv_2606_19695

end
