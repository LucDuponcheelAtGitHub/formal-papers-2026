module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v2), https://arxiv.org/abs/2605.04510v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_04510.ColumnCutSolver
public import Papers.arxiv_2605_04510.GubCutPool

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Iterative Demand-Capping Upper-Bounding Heuristic (Algorithm 7)

Formalizes the literal iterative demand-capping upper-bounding heuristic `FireDemandHeuristic`
(`arXiv:2605.04510v2`, Section 5.4 and Appendix B.9 (EC.2.9), Algorithm 7) built on top of the
alternating Step-1 column-and-cut solver (`step1CGAndCuts` from `ColumnCutSolver`) and the Step-2
restricted master integer solver (`solveRmpIP` from `MasterLP`), together with exact Step-1/Step-2
optimality certificates and a fractional-root wildfire benchmark.

## Main declarations

- `Papers.arxiv_2605_04510.initHeuristicCap`,
  `Papers.arxiv_2605_04510.initHeuristicCap_def`,
  `Papers.arxiv_2605_04510.heuristicCap`,
  `Papers.arxiv_2605_04510.heuristicCap_def`,
  `Papers.arxiv_2605_04510.initHeuristicCap_le`
- `Papers.arxiv_2605_04510.IsHeuristicCappedLPFeasible`,
  `Papers.arxiv_2605_04510.isHeuristicCappedLPFeasible_def`,
  `Papers.arxiv_2605_04510.IsHeuristicCappedIPFeasible`,
  `Papers.arxiv_2605_04510.isHeuristicCappedIPFeasible_def`,
  `Papers.arxiv_2605_04510.isHeuristicCappedLPFeasible_mono`,
  `Papers.arxiv_2605_04510.isHeuristicCappedIPFeasible_mono`,
  `Papers.arxiv_2605_04510.isHeuristicCappedIPFeasible_iff_of_le`,
  `Papers.arxiv_2605_04510.setPartitionIPVal_le_of_heuristicCap`,
  `Papers.arxiv_2605_04510.isHeuristicCappedLPFeasible_iff_cappedNode`
- `Papers.arxiv_2605_04510.HeuristicState`,
  `Papers.arxiv_2605_04510.heuristicStep`,
  `Papers.arxiv_2605_04510.fireDemandHeuristicState`,
  `Papers.arxiv_2605_04510.fireDemandHeuristicWithCuts`,
  `Papers.arxiv_2605_04510.fireDemandHeuristic`,
  `Papers.arxiv_2605_04510.fireDemandHeuristicWithCuts_step_spec`,
  `Papers.arxiv_2605_04510.fireDemandHeuristicWithCuts_spec`,
  `Papers.arxiv_2605_04510.fireDemandHeuristic_spec`
- `Papers.arxiv_2605_04510.exists_fireDemandHeuristic_benchmark`

## Source correspondence

Corresponds to Section 5.4 and Appendix B.9 (EC.2.9, Algorithm 7, `main.tex:1627-1639`) of
`main.tex` (`arXiv:2605.04510v2`).

## Formalization notes

Algorithm 7 (`fireDemandHeuristicWithCuts`, `fireDemandHeuristic`) is an upper-bounding primal
heuristic: at each step `k`, Step 1 solves the demand-capped cut-LP relaxation via
`step1CGAndCuts` (accumulating `(P', Q', U)`) and Step 2 solves the restricted master integer
program `solveRmpIP crews fires P' Q'` over the LP-generated columns `(P', Q')`, rather than a
global IP exactness oracle over all columns.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Demand Caps and Capped LP/IP Feasibility -/

section HeuristicCaps

variable {T J : ℕ} {G : Type*}

/-- Initial demand cap `D̄_{gt}^0 = ⌈∑_{q ∈ Q_g} B_{qt} y^*_q⌉` of the primal heuristic. -/
noncomputable def initHeuristicCap {fires : G → FireSpec T J}
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) : ℕ :=
  Nat.ceil (∑ q, (fireDemand q t : ℝ) * y g q)

/-- Definitional formula for `initHeuristicCap`. -/
theorem initHeuristicCap_def {fires : G → FireSpec T J}
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) : initHeuristicCap y g t =
      Nat.ceil (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) := by rfl

/-- Step-`k` demand cap `D̄_{gt}^{(k)} = initHeuristicCap y g t + k`. -/
noncomputable def heuristicCap {fires : G → FireSpec T J}
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (k : ℕ) (g : G) (t : ℕ) : ℕ :=
  initHeuristicCap y g t + k

/-- Definitional formula for `heuristicCap`. -/
theorem heuristicCap_def {fires : G → FireSpec T J}
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (k : ℕ) (g : G) (t : ℕ) :
    heuristicCap y k g t = initHeuristicCap y g t + k := by rfl

/-- On the probability simplex, `initHeuristicCap y g t ≤ J`. -/
theorem initHeuristicCap_le {fires : G → FireSpec T J} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    {g : G} (t : ℕ) (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) :
    initHeuristicCap y g t ≤ J := by
  rw [initHeuristicCap_def, Nat.ceil_le]
  calc ∑ q, (fireDemand q t : ℝ) * y g q ≤ ∑ q, (J : ℝ) * y g q := sum_le_sum fun q _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast fireDemand_le q t) (hy0 q)
    _ = (J : ℝ) := by rw [← mul_sum, hy1, mul_one]

/-- Demand-capped LP relaxation feasibility for the primal heuristic. -/
def IsHeuristicCappedLPFeasible (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (cap : G → ℕ → ℕ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsSetPartitionLPFeasible crews fires z y ∧ ∀ g : G, ∀ t ∈ Icc 1 T,
    ∑ q : FirePlan (fires g), (if fireDemand q t ≤ cap g t then (1 : ℝ) else 0) * y g q = 1

/-- Definitional characterization of `IsHeuristicCappedLPFeasible`. -/
theorem isHeuristicCappedLPFeasible_def (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (cap : G → ℕ → ℕ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsHeuristicCappedLPFeasible crews fires cap z y ↔
      IsSetPartitionLPFeasible crews fires z y ∧ ∀ g : G, ∀ t ∈ Icc 1 T, ∑ q : FirePlan (fires g),
        (if fireDemand q t ≤ cap g t then (1 : ℝ) else 0) * y g q = 1 := by exact Iff.rfl

/-- Demand-capped IP feasibility for the primal heuristic. -/
def IsHeuristicCappedIPFeasible (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (cap : G → ℕ → ℕ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsSetPartitionIPFeasible crews fires z y ∧ ∀ g : G, ∀ t ∈ Icc 1 T,
    ∑ q : FirePlan (fires g), (if fireDemand q t ≤ cap g t then (1 : ℝ) else 0) * y g q = 1

/-- Definitional characterization of `IsHeuristicCappedIPFeasible`. -/
theorem isHeuristicCappedIPFeasible_def (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (cap : G → ℕ → ℕ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsHeuristicCappedIPFeasible crews fires cap z y ↔
      IsSetPartitionIPFeasible crews fires z y ∧ ∀ g : G, ∀ t ∈ Icc 1 T, ∑ q : FirePlan (fires g),
        (if fireDemand q t ≤ cap g t then (1 : ℝ) else 0) * y g q = 1 := by exact Iff.rfl

/-- Monotonicity of demand-capped LP feasibility as the heuristic step `k` increases. -/
theorem isHeuristicCappedLPFeasible_mono {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) {k k' : ℕ} (hkk : k ≤ k')
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ k) z y) :
    IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ k') z y := by
  rw [isHeuristicCappedLPFeasible_def] at h ⊢
  refine ⟨h.1, fun g t ht ↦ ?_⟩; have hLP := h.1; rw [isSetPartitionLPFeasible_def] at hLP
  rw [sum_ite_one_mul_eq_one_iff _ (hLP.2.2.2.2 g) (hLP.1 g)]
  have hall := (sum_ite_one_mul_eq_one_iff _ (hLP.2.2.2.2 g) (hLP.1 g)).mp (h.2 g t ht)
  exact fun q hq ↦ (hall q hq).trans (by simp only [heuristicCap_def]; omega)

/-- Monotonicity of demand-capped IP feasibility as the heuristic step `k` increases. -/
theorem isHeuristicCappedIPFeasible_mono {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) {k k' : ℕ} (hkk : k ≤ k')
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k) z y) :
    IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k') z y := by
  rw [isHeuristicCappedIPFeasible_def] at h ⊢
  have hIP := h.1; rw [isSetPartitionIPFeasible_def] at hIP
  exact ⟨h.1, (isHeuristicCappedLPFeasible_mono y₀ hkk ⟨hIP.1, h.2⟩).2⟩

/-- Once `J ≤ k`, demand-capped heuristic IP feasibility coincides with full IP feasibility. -/
theorem isHeuristicCappedIPFeasible_iff_of_le
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) {k : ℕ} (hk : J ≤ k)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ} :
    IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k) z y ↔
      IsSetPartitionIPFeasible crews fires z y := by
  rw [isHeuristicCappedIPFeasible_def]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun g t _ ↦ ?_⟩⟩
  have hIP := h; rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def] at hIP
  rw [sum_ite_one_mul_eq_one_iff _ (hIP.1.2.2.2.2 g) (hIP.1.1 g)]
  exact fun q _ ↦ (fireDemand_le q t).trans (by simp only [heuristicCap_def]; omega)

/-- Every heuristic-feasible solution yields a valid primal upper bound on `setPartitionIPVal`. -/
theorem setPartitionIPVal_le_of_heuristicCap [Fintype G] {crews : Fin J → CrewSpec T G}
    {fires : G → FireSpec T J} {y₀ : ∀ g : G, FirePlan (fires g) → ℝ} {k : ℕ}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k) z y) :
    setPartitionIPVal crews fires ≤ setPartitionObj crews fires z y :=
  setPartitionIPVal_le_of_feasible h.1

/-- Demand-capped cut-LP feasibility equals capped root-node cut-LP feasibility (`B = []`). -/
theorem isHeuristicCappedLPFeasible_iff_cappedNode [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (cap : G → ℕ → ℕ)
    (U_pool : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    (IsHeuristicCappedLPFeasible crews fires cap z y ∧
      ∀ u ∈ U_pool, u.eval crews fires z y ≤ u.rhs) ↔
      IsCappedNodeCutLPFeasible crews fires [] cap U_pool z y := by
  rw [isHeuristicCappedLPFeasible_def, isCappedNodeCutLPFeasible_def]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, (fun _ hc ↦ by cases hc), h2⟩,
    fun ⟨h1, h2, _, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩⟩

end HeuristicCaps

/-! ### 2. Literal Algorithm 7 (`FireDemandHeuristic`) via `step1CGAndCuts` and `solveRmpIP` -/

section Algorithm7

/-- State carried across iterations of the demand-capping primal heuristic. -/
structure HeuristicState {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (stepCap : G → ℕ → ℕ) (U_pool : Finset (RobustCut G J)) where
  /-- Current incumbent integer primal solution, if one has been found. -/
  inc : Option (PrimalSolution crews fires)
  /-- Accumulated crew route column pool carried across heuristic iterations. -/
  P' : ∀ j : Fin J, Finset (CrewRoute (crews j))
  /-- Accumulated fire suppression plan column pool carried across heuristic iterations. -/
  Q' : ∀ g : G, Finset (FirePlan (fires g))
  /-- Accumulated active robust cut set carried across heuristic iterations. -/
  U : Finset (RobustCut G J)
  /-- Demand-capped IP feasibility invariant for any recorded incumbent solution. -/
  inc_ip : ∀ a, inc = some a → IsHeuristicCappedIPFeasible crews fires stepCap a.1 a.2
  /-- Inclusion of the active cut set `U` in the ambient cut pool `U_pool`. -/
  U_sub : U ⊆ U_pool
  /-- Demand-cap admissibility of every fire plan stored in `Q'`. -/
  Q'_adm : ∀ g : G, ∀ q ∈ Q' g, fireBranchCapAdmissible fires [] stepCap g q

private theorem lift_crewWalk_nilB {T J : ℕ} {G : Type*} (spec : CrewSpec T G) (j : Fin J) :
    ∀ {u v : CrewNode spec} (w : ArrowWalk (crewDigraph spec).AdjHom u v),
      ∃ w' : ArrowWalk (filteredCrewDigraph spec ([] : List (BranchConstraint G T J)) j).AdjHom u v,
        crewWalkOfFiltered w' = w
  | u, _, .nil _ => ⟨.nil u, by simp⟩
  | _, _, .cons p e => by
    obtain ⟨p', hp'⟩ := lift_crewWalk_nilB spec j p
    exact ⟨p'.cons ⟨filteredCrewDigraph_adj.mpr ⟨e.down, fun _ hc ↦ by cases hc⟩⟩,
      by rw [crewWalkOfFiltered_cons, hp']⟩

private theorem crewBranchAdmissible_nil {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (j : Fin J) (p : CrewRoute (crews j)) :
    crewBranchAdmissible crews [] j p := by
  rcases p with ⟨targ, htarg, pw⟩
  obtain ⟨w', hw'⟩ := lift_crewWalk_nilB (crews j) j pw
  have hadm := crewRoute_admissible_of_filteredWalk crews [] j htarg w'
  dsimp only at hadm
  rwa [hw'] at hadm

private theorem fireArrows_cap_of_filtered {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} :
    ∀ {u v : FireNode spec} (w : ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u v)
      {a : Σ x y, (fireDigraph spec).AdjHom x y},
      a ∈ (fireWalkOfFiltered w).arrows →
      a.1.time ∈ Icc 1 T → fireArcReqCrews a.2.2.down ≤ cap a.1.time
  | _, _, .nil _, _, ha => by simp at ha
  | _, _, .cons p e, a, ha => by
    rw [fireWalkOfFiltered_cons, ArrowWalk.arrows_cons, List.mem_append,
      List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact fireArrows_cap_of_filtered p ha
    · exact (filteredFireDigraph_adj.mp e.down).choose_spec.1

private theorem fireDemand_le_of_fireBranchCapAdmissible {T J : ℕ} {G : Type*}
    {fires : G → FireSpec T J} {cap : G → ℕ → ℕ} {g : G} {q : FirePlan (fires g)}
    (hq : fireBranchCapAdmissible fires [] cap g q) {t : ℕ} (ht : t ∈ Icc 1 T) :
    fireDemand q t ≤ cap g t := by
  obtain ⟨w, hw⟩ := exists_filteredWalk_of_fireBranchCapAdmissible fires [] cap g q hq
  have ht' := mem_Icc.mp ht
  obtain ⟨a, ha, hat⟩ := fireWalk_exists_arrow_at_time q.walk
    (FireNode.time_start ▸ ht'.1) (by rw [q.target_time]; omega)
  rw [fireDemand_eq_of_mem_arrows q ha hat, ← hat]
  rw [← hw] at ha
  exact fireArrows_cap_of_filtered w ha (hat ▸ ht)

private theorem lift_fireWalk_nilB_mono {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {cap₁ cap₂ : ℕ → ℕ} {g : G} (hle : ∀ t ∈ Icc 1 T, cap₁ t ≤ cap₂ t) :
    ∀ {u v : FireNode spec}
      (w : ArrowWalk
        (filteredFireDigraph spec ([] : List (BranchConstraint G T J)) cap₁ g).AdjHom u v),
      ∃ w' : ArrowWalk
        (filteredFireDigraph spec ([] : List (BranchConstraint G T J)) cap₂ g).AdjHom u v,
        fireWalkOfFiltered w' = fireWalkOfFiltered w
  | u, _, .nil _ => ⟨.nil u, by simp⟩
  | _, _, .cons p e => by
    obtain ⟨p', hp'⟩ := lift_fireWalk_nilB_mono hle p
    have he := filteredFireDigraph_adj.mp e.down
    refine ⟨p'.cons ⟨filteredFireDigraph_adj.mpr ⟨he.choose,
      fun ht ↦ (he.choose_spec.1 ht).trans (hle _ ht), fun _ hc ↦ by cases hc⟩⟩, ?_⟩
    rw [fireWalkOfFiltered_cons, fireWalkOfFiltered_cons, hp']

private theorem fireBranchCapAdmissible_nil_mono {T J : ℕ} {G : Type*}
    {fires : G → FireSpec T J} {cap₁ cap₂ : G → ℕ → ℕ}
    (hle : ∀ g, ∀ t ∈ Icc 1 T, cap₁ g t ≤ cap₂ g t)
    {g : G} {q : FirePlan (fires g)}
    (hq : fireBranchCapAdmissible fires [] cap₁ g q) :
    fireBranchCapAdmissible fires [] cap₂ g q := by
  obtain ⟨w, hw⟩ := exists_filteredWalk_of_fireBranchCapAdmissible fires [] cap₁ g q hq
  obtain ⟨w', hw'⟩ := lift_fireWalk_nilB_mono (hle g) w
  rcases q with ⟨targ, htarg, qw⟩
  have hadm := firePlan_admissible_of_filteredWalk fires [] cap₂ g htarg w'
  dsimp only at hadm
  have hqw : fireWalkOfFiltered w' = qw := hw'.trans hw
  rwa [hqw] at hadm

private def liftHeuristicState {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {U_pool : Finset (RobustCut G J)} (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (k : ℕ)
    (st : HeuristicState crews fires (heuristicCap y₀ k) U_pool) :
    HeuristicState crews fires (heuristicCap y₀ (k + 1)) U_pool where
  inc := st.inc
  P' := st.P'
  Q' := st.Q'
  U := st.U
  inc_ip a ha := isHeuristicCappedIPFeasible_mono y₀ (Nat.le_succ k) (st.inc_ip a ha)
  U_sub := st.U_sub
  Q'_adm g q hq := fireBranchCapAdmissible_nil_mono
    (fun _ _ _ ↦ by simp only [heuristicCap_def]; omega) (st.Q'_adm g q hq)

private theorem isHeuristicCappedIPFeasible_of_rmpIP {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {cap : G → ℕ → ℕ} {P' : ∀ j : Fin J, Finset (CrewRoute (crews j))}
    {Q' : ∀ g : G, Finset (FirePlan (fires g))}
    (hQadm : ∀ g : G, ∀ q ∈ Q' g, fireBranchCapAdmissible fires [] cap g q)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hIP : IsRmpIPFeasible crews fires P' Q' z y) :
    IsHeuristicCappedIPFeasible crews fires cap z y := by
  rw [isRmpIPFeasible_def, isRmpFeasible_def] at hIP
  rcases hIP with ⟨⟨hLP, _, hy_supp⟩, hz_int, hy_int⟩
  have hLP' := hLP
  rw [isSetPartitionLPFeasible_def] at hLP'
  rw [isHeuristicCappedIPFeasible_def, isSetPartitionIPFeasible_def]
  refine ⟨⟨hLP, hz_int, hy_int⟩, fun g t ht ↦ ?_⟩
  rw [sum_ite_one_mul_eq_one_iff _ (hLP'.2.2.2.2 g) (hLP'.1 g)]
  intro q hq_pos
  have hq_mem : q ∈ Q' g := by
    by_contra hnm
    have h0 := hy_supp g q hnm
    linarith
  exact fireDemand_le_of_fireBranchCapAdmissible (hQadm g q hq_mem) ht

private noncomputable def pickBetterCapped {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    Option (PrimalSolution crews fires) → Option (PrimalSolution crews fires) →
      Option (PrimalSolution crews fires)
  | none, c => c
  | c, none => c
  | some a, some b =>
    if setPartitionObj crews fires b.1 b.2 < setPartitionObj crews fires a.1 a.2
    then some b else some a

private theorem pickBetterCapped_spec {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    {P : PrimalSolution crews fires → Prop}
    (inc cand : Option (PrimalSolution crews fires))
    (hi : ∀ a, inc = some a → P a) (hc : ∀ b, cand = some b → P b) :
    (∀ u, pickBetterCapped crews fires inc cand = some u → P u) ∧
    (∀ a, inc = some a → ∃ u, pickBetterCapped crews fires inc cand = some u ∧
      setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires a.1 a.2) ∧
    (∀ b, cand = some b → ∃ u, pickBetterCapped crews fires inc cand = some u ∧
      setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires b.1 b.2) := by
  rcases inc with _ | a <;> rcases cand with _ | b <;> dsimp [pickBetterCapped]
  · exact ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ ⟨⟩⟩
  · exact ⟨fun _ h ↦ by cases h; exact hc b rfl, by rintro _ ⟨⟩,
      fun _ h ↦ by cases h; exact ⟨b, rfl, le_rfl⟩⟩
  · exact ⟨fun _ h ↦ by cases h; exact hi a rfl,
      fun _ h ↦ by cases h; exact ⟨a, rfl, le_rfl⟩, by rintro _ ⟨⟩⟩
  · split_ifs with hlt
    · exact ⟨fun _ h ↦ by cases h; exact hc b rfl, fun _ h ↦ by cases h; exact ⟨b, rfl, hlt.le⟩,
        fun _ h ↦ by cases h; exact ⟨b, rfl, le_rfl⟩⟩
    · exact ⟨fun _ h ↦ by cases h; exact hi a rfl, fun _ h ↦ by cases h; exact ⟨a, rfl, le_rfl⟩,
        fun _ h ↦ by cases h; exact ⟨a, rfl, not_lt.mp hlt⟩⟩

/-- One iteration of the demand-capping primal heuristic at step `k` with demand cap
`heuristicCap y₀ k`: runs `step1CGAndCuts` to solve the capped cut-LP and grow `(P', Q', U)`,
then runs `solveRmpIP` and updates the incumbent by smaller set-partitioning objective. -/
noncomputable def heuristicStep {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (U_pool : Finset (RobustCut G J)) (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (k : ℕ)
    (state : HeuristicState crews fires (heuristicCap y₀ k) U_pool) :
    HeuristicState crews fires (heuristicCap y₀ k) U_pool :=
  let step1 := step1CGAndCuts crews fires [] (heuristicCap y₀ k) U_pool
    state.U state.P' state.Q' state.U_sub (fun j p _ ↦ crewBranchAdmissible_nil crews j p)
    state.Q'_adm
  let P'₁ : ∀ j : Fin J, Finset (CrewRoute (crews j)) :=
    match step1 with | some sol => sol.P' | none => state.P'
  let Q'₁ : ∀ g : G, Finset (FirePlan (fires g)) :=
    match step1 with | some sol => sol.Q' | none => state.Q'
  let U₁ : Finset (RobustCut G J) :=
    match step1 with | some sol => sol.U | none => state.U
  have hU₁ : U₁ ⊆ U_pool := by
    dsimp only [U₁]
    cases step1 with
    | none => exact state.U_sub
    | some sol => exact sol.U_sub
  have hQ₁ : ∀ g : G, ∀ q ∈ Q'₁ g,
      fireBranchCapAdmissible fires [] (heuristicCap y₀ k) g q := by
    dsimp only [Q'₁]
    cases step1 with
    | none => exact state.Q'_adm
    | some sol => exact sol.Q'_adm
  let ipCand := solveRmpIP crews fires P'₁ Q'₁
  have hCand : ∀ b, ipCand = some b →
      IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k) b.1 b.2 := fun b hb ↦
    isHeuristicCappedIPFeasible_of_rmpIP hQ₁ ((solveRmpIP_spec crews fires P'₁ Q'₁).1 b hb).1
  { inc := pickBetterCapped crews fires state.inc ipCand
    P' := P'₁
    Q' := Q'₁
    U := U₁
    inc_ip := (pickBetterCapped_spec crews fires state.inc ipCand state.inc_ip hCand).1
    U_sub := hU₁
    Q'_adm := hQ₁ }

private theorem heuristicStep_spec {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (U_pool : Finset (RobustCut G J)) (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (k : ℕ)
    (state : HeuristicState crews fires (heuristicCap y₀ k) U_pool) :
    let st' := heuristicStep crews fires U_pool y₀ k state
    (∀ a, state.inc = some a → ∃ u, st'.inc = some u ∧
      setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires a.1 a.2) ∧
    ((¬∃ z y, IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ k) z y ∧
        ∀ u ∈ U_pool, u.eval crews fires z y ≤ u.rhs) ∨
      (∃ z_lp y_lp,
        (IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ k) z_lp y_lp ∧
          ∀ u ∈ U_pool, u.eval crews fires z_lp y_lp ≤ u.rhs) ∧
        IsRmpCutLPFeasible crews fires st'.P' st'.Q' st'.U z_lp y_lp ∧
        (∀ z' y', IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ k) z' y' →
          (∀ u ∈ U_pool, u.eval crews fires z' y' ≤ u.rhs) →
          setPartitionObj crews fires z_lp y_lp ≤ setPartitionObj crews fires z' y') ∧
        ∀ z' y', IsRmpIPFeasible crews fires st'.P' st'.Q' z' y' →
          ∃ u, st'.inc = some u ∧
            setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires z' y')) := by
  dsimp only [heuristicStep]
  have hStep1None := step1CGAndCuts_none_iff crews fires [] (heuristicCap y₀ k) U_pool
    state.U state.P' state.Q' state.U_sub (fun j p _ ↦ crewBranchAdmissible_nil crews j p)
    state.Q'_adm
  cases h1 : step1CGAndCuts crews fires [] (heuristicCap y₀ k) U_pool
      state.U state.P' state.Q' state.U_sub (fun j p _ ↦ crewBranchAdmissible_nil crews j p)
      state.Q'_adm with
  | none =>
    have hCandCap : ∀ b, solveRmpIP crews fires state.P' state.Q' = some b →
        IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k) b.1 b.2 := fun b hb ↦
      isHeuristicCappedIPFeasible_of_rmpIP state.Q'_adm
        ((solveRmpIP_spec crews fires state.P' state.Q').1 b hb).1
    refine ⟨?_, Or.inl ?_⟩
    · simpa [h1] using (pickBetterCapped_spec crews fires state.inc
        (solveRmpIP crews fires state.P' state.Q') state.inc_ip hCandCap).2.1
    · intro ⟨z, y, hfeas⟩
      exact (hStep1None.mp h1)
        ⟨z, y, (isHeuristicCappedLPFeasible_iff_cappedNode crews fires _ U_pool z y).mp hfeas⟩
  | some sol =>
    have hCandCap : ∀ b, solveRmpIP crews fires sol.P' sol.Q' = some b →
        IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ k) b.1 b.2 := fun b hb ↦
      isHeuristicCappedIPFeasible_of_rmpIP sol.Q'_adm
        ((solveRmpIP_spec crews fires sol.P' sol.Q').1 b hb).1
    have hPick := pickBetterCapped_spec crews fires state.inc
      (solveRmpIP crews fires sol.P' sol.Q') state.inc_ip hCandCap
    refine ⟨?_, Or.inr ⟨sol.z, sol.y, ?_, sol.rmp_feas, ?_, ?_⟩⟩
    · simpa [h1] using hPick.2.1
    · exact (isHeuristicCappedLPFeasible_iff_cappedNode crews fires _ U_pool sol.z sol.y).mpr
        sol.primal_feas
    · intro z' y' hLP hU
      exact sol.optimal z' y'
        ((isHeuristicCappedLPFeasible_iff_cappedNode crews fires _ U_pool z' y').mp ⟨hLP, hU⟩)
    · intro z' y' hRmpIP
      have hRmpSpec := solveRmpIP_spec crews fires sol.P' sol.Q'
      cases h2 : solveRmpIP crews fires sol.P' sol.Q' with
      | none => exact absurd ⟨z', y', hRmpIP⟩ (hRmpSpec.2.mp h2)
      | some b =>
        have hbMin := (hRmpSpec.1 b h2).2 z' y' hRmpIP
        obtain ⟨u, hu, hule⟩ := hPick.2.2 b h2
        rw [h2] at hu
        exact ⟨u, by simpa [h1] using hu, hule.trans hbMin⟩

/-- Full `HeuristicState` after running steps `0, ..., numSteps` of the demand-capping primal
heuristic over cut pool `U_pool`, starting from `(none, fun _ ↦ ∅, fun _ ↦ ∅, ∅)`. -/
noncomputable def fireDemandHeuristicState {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (U_pool : Finset (RobustCut G J)) (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) :
    (k : ℕ) → HeuristicState crews fires (heuristicCap y₀ k) U_pool
  | 0 => heuristicStep crews fires U_pool y₀ 0
      { inc := none
        P' := fun _ ↦ ∅
        Q' := fun _ ↦ ∅
        U := ∅
        inc_ip := fun _ h ↦ by cases h
        U_sub := empty_subset _
        Q'_adm := fun _ _ h ↦ by cases h }
  | k + 1 => heuristicStep crews fires U_pool y₀ (k + 1)
      (liftHeuristicState y₀ k (fireDemandHeuristicState crews fires U_pool y₀ k))

/-- Incumbent solution returned after running steps `0, ..., numSteps` of the demand-capping
primal heuristic over cut pool `U_pool`. -/
noncomputable def fireDemandHeuristicWithCuts {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (U_pool : Finset (RobustCut G J)) (y₀ : ∀ g : G, FirePlan (fires g) → ℝ)
    (numSteps : ℕ) : Option (PrimalSolution crews fires) :=
  (fireDemandHeuristicState crews fires U_pool y₀ numSteps).inc

/-- Canonical demand-capping primal heuristic over the explicit GUB cover cut pool
`gubCutPool T J`. -/
noncomputable def fireDemandHeuristic {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (numSteps : ℕ) :
    Option (PrimalSolution crews fires) := by
  classical
  exact fireDemandHeuristicWithCuts crews fires (gubCutPool T J) y₀ numSteps

/-- Exact Step-1 capped cut-LP and Step-2 restricted-IP certificate at step `numSteps` of
`fireDemandHeuristicWithCuts`. -/
theorem fireDemandHeuristicWithCuts_step_spec {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (U_pool : Finset (RobustCut G J)) (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (numSteps : ℕ) :
    let st := fireDemandHeuristicState crews fires U_pool y₀ numSteps
    (¬∃ z y, IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ numSteps) z y ∧
        ∀ u ∈ U_pool, u.eval crews fires z y ≤ u.rhs) ∨
      (∃ z_lp y_lp,
        (IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ numSteps) z_lp y_lp ∧
          ∀ u ∈ U_pool, u.eval crews fires z_lp y_lp ≤ u.rhs) ∧
        IsRmpCutLPFeasible crews fires st.P' st.Q' st.U z_lp y_lp ∧
        (∀ z' y', IsHeuristicCappedLPFeasible crews fires (heuristicCap y₀ numSteps) z' y' →
          (∀ u ∈ U_pool, u.eval crews fires z' y' ≤ u.rhs) →
          setPartitionObj crews fires z_lp y_lp ≤ setPartitionObj crews fires z' y') ∧
        ∀ z' y', IsRmpIPFeasible crews fires st.P' st.Q' z' y' →
          ∃ u, st.inc = some u ∧
            setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires z' y') := by
  cases numSteps with
  | zero => exact (heuristicStep_spec crews fires U_pool y₀ 0 _).2
  | succ k => exact (heuristicStep_spec crews fires U_pool y₀ (k + 1) _).2

/-- Soundness and step-monotonicity of `fireDemandHeuristicWithCuts`. -/
theorem fireDemandHeuristicWithCuts_spec {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (U_pool : Finset (RobustCut G J)) (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (numSteps : ℕ) :
    (∀ xy, fireDemandHeuristicWithCuts crews fires U_pool y₀ numSteps = some xy →
      IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ numSteps) xy.1 xy.2 ∧
      IsSetPartitionIPFeasible crews fires xy.1 xy.2 ∧
      setPartitionIPVal crews fires ≤ setPartitionObj crews fires xy.1 xy.2) ∧
    (∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ a,
      fireDemandHeuristicWithCuts crews fires U_pool y₀ k₁ = some a →
      ∃ b, fireDemandHeuristicWithCuts crews fires U_pool y₀ k₂ = some b ∧
        setPartitionObj crews fires b.1 b.2 ≤ setPartitionObj crews fires a.1 a.2) := by
  refine ⟨fun xy hxy ↦ ?_, fun {k₁ k₂} hk a ha ↦ ?_⟩
  · have hcap := (fireDemandHeuristicState crews fires U_pool y₀ numSteps).inc_ip xy hxy
    exact ⟨hcap, hcap.1, setPartitionIPVal_le_of_heuristicCap hcap⟩
  · induction k₂ with
    | zero =>
      have hk0 : k₁ = 0 := Nat.le_zero.mp hk
      subst hk0; exact ⟨a, ha, le_rfl⟩
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · obtain ⟨b, hb, hble⟩ := ih (Nat.le_of_lt_succ hlt)
        have hstep := (heuristicStep_spec crews fires U_pool y₀ (k + 1)
          (liftHeuristicState y₀ k (fireDemandHeuristicState crews fires U_pool y₀ k))).1 b hb
        obtain ⟨u, hu, hule⟩ := hstep
        exact ⟨u, hu, hule.trans hble⟩
      · exact ⟨a, ha, le_rfl⟩

/-- Soundness and step-monotonicity of `fireDemandHeuristic` specialized to `gubCutPool T J`. -/
theorem fireDemandHeuristic_spec {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (y₀ : ∀ g : G, FirePlan (fires g) → ℝ) (numSteps : ℕ) :
    (∀ xy, fireDemandHeuristic crews fires y₀ numSteps = some xy →
      IsSetPartitionIPFeasible crews fires xy.1 xy.2 ∧
      IsHeuristicCappedIPFeasible crews fires (heuristicCap y₀ numSteps) xy.1 xy.2 ∧
      setPartitionIPVal crews fires ≤ setPartitionObj crews fires xy.1 xy.2) ∧
    (∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ a,
      fireDemandHeuristic crews fires y₀ k₁ = some a →
      ∃ b, fireDemandHeuristic crews fires y₀ k₂ = some b ∧
        setPartitionObj crews fires b.1 b.2 ≤ setPartitionObj crews fires a.1 a.2) := by
  classical
  have hsp := fireDemandHeuristicWithCuts_spec crews fires (gubCutPool T J) y₀ numSteps
  refine ⟨fun xy hxy ↦ ?_, fun hk a ha ↦ ?_⟩
  · have h1 := hsp.1 xy (by simpa [fireDemandHeuristic] using hxy)
    exact ⟨h1.2.1, h1.1, h1.2.2⟩
  · simpa [fireDemandHeuristic] using (fireDemandHeuristicWithCuts_spec crews fires
      (gubCutPool T J) y₀ 0).2 hk a (by simpa [fireDemandHeuristic] using ha)

end Algorithm7

/-! ### 3. Concrete Fractional-Root Wildfire Benchmark for `fireDemandHeuristic` -/

section Benchmark

private def benchCrews (j : Fin 2) : CrewSpec 2 (Fin 1) :=
  let mk (fs : Finset (Fin 1)) (init : Option {g : Fin 1 // g ∈ fs}) : CrewSpec 2 (Fin 1) :=
    { fires := fs, initLoc := init, travelTime := fun _ _ ↦ 3, travelCost := fun _ _ ↦ 0,
      workCost := fun _ _ _ ↦ 0, baseCost := fun _ _ ↦ 0, restCost := fun _ _ ↦ 0,
      lastRest := 0, restFreq := 2, restDur := 3,
      restFreq_pos := by omega, restDur_pos := by omega }
  if j = 0 then mk {0} (some ⟨0, by simp⟩) else mk ∅ none

private noncomputable def benchFire : FireSpec 2 2 where
  states := {0, 1, 2}; states_nonempty := ⟨2, by simp⟩; initState := 2; initState_mem := by simp
  transition := fun t s x ↦ if t = 1 then max 0 (s - (x : ℝ)) else s
  stageCost := fun t _ x ↦ if t = 1 then (if x = 0 then 100 else if x = 1 then 80 else 0) else 0
  terminalCost := fun _ ↦ 0

private theorem bench_ceilState_eq {σ : ℝ} (hσ : σ ∈ benchFire.states) :
    ceilState benchFire.states benchFire.states_nonempty σ = σ :=
  le_antisymm (ceilState_le_of_mem benchFire.states_nonempty hσ le_rfl)
    (le_ceilState_of_le_max benchFire.states_nonempty (le_max' benchFire.states σ hσ))

private theorem benchFirePlan_cost_eq (q : FirePlan benchFire) : firePlanCost q =
    if fireDemand q 1 = 0 then 100 else if fireDemand q 1 = 1 then 80 else 0 := by
  rcases q with ⟨targ, htarg, w⟩; cases w with
  | nil => simp [FireNode.time_start] at htarg
  | @cons m _ w₁ e₂ =>
    have hm : m.time = 2 := by have := e₂.down.1; omega
    cases w₁ with
    | nil => simp [FireNode.time_start] at hm
    | @cons u _ w₀ e₁ =>
      have hust := FireNode.eq_start_of_time_eq_one (show u.time = 1 by have := e₁.down.1; omega)
      subst hust; cases w₀ with
      | @cons _ _ w' e₀ =>
        have h1 := fireWalk_time_le w'; have h2 := fireDigraph_time_lt e₀.down
        simp only [FireNode.time_start] at h1 h2; omega
      | nil =>
        let q' : FirePlan benchFire := ⟨targ, htarg, ((ArrowWalk.nil .start).cons e₁).cons e₂⟩
        have hdem : fireDemand q' 1 = fireArcReqCrews e₁.down :=
          fireDemand_eq_of_mem_arrows q' (a := ⟨.start, m, e₁⟩) (by simp [q']) rfl
        have hc2 : fireArcCost e₂.down = 0 := by rw [fireArcCost_def, hm]; simp [benchFire]
        have hc1 : fireArcCost e₁.down = if fireArcReqCrews e₁.down = 0 then 100
            else if fireArcReqCrews e₁.down = 1 then 80 else 0 := by
          rw [fireArcCost_def, FireNode.time_start]; simp only [benchFire]; norm_num
          exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
        change firePlanCost q' = _; rw [hdem, firePlanCost_def]; simp [q', hc1, hc2]

private noncomputable def benchMkPlan (k : ℕ) (hk : k ≤ 2) :
    {q : FirePlan benchFire // fireDemand q 1 = k ∧ fireDemand q 2 = 0} := by
  have hs : (2 - (k : ℝ)) ∈ benchFire.states := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [benchFire]; norm_num
  let m₁ : FireNode benchFire := .later ⟨2 - k, hs⟩ ⟨0, by omega⟩
  let m₂ : FireNode benchFire := .later ⟨2 - k, hs⟩ ⟨1, by omega⟩
  have ht1 : ceilState benchFire.states benchFire.states_nonempty
      (benchFire.transition (FireNode.start : FireNode benchFire).time
        (FireNode.start : FireNode benchFire).state k) = m₁.state := by
    simp only [benchFire, FireNode.time_start, ↓reduceIte, FireNode.state_start]
    rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast hk))]; exact bench_ceilState_eq hs
  have ht2 : ceilState benchFire.states benchFire.states_nonempty
      (benchFire.transition m₁.time m₁.state 0) = m₂.state := by
    change ceilState benchFire.states benchFire.states_nonempty
      (if m₁.time = 1 then max 0 (m₁.state - (0 : ℝ)) else m₁.state) = m₂.state
    rw [ite_eq_right_iff.mpr (by simp [m₁])]; exact bench_ceilState_eq hs
  have he1 : (fireDigraph benchFire).Adj .start m₁ := ⟨rfl, k, hk, ht1⟩
  have he2 : (fireDigraph benchFire).Adj m₁ m₂ := ⟨rfl, 0, by omega, ht2⟩
  let q : FirePlan benchFire := ⟨m₂, rfl, ((ArrowWalk.nil FireNode.start).cons ⟨he1⟩).cons ⟨he2⟩⟩
  have hd1 : fireDemand q 1 = fireArcReqCrews he1 :=
    fireDemand_eq_of_mem_arrows q (a := ⟨.start, m₁, ⟨he1⟩⟩) (by simp [q]) rfl
  have hd2 : fireDemand q 2 = fireArcReqCrews he2 :=
    fireDemand_eq_of_mem_arrows q (a := ⟨m₁, m₂, ⟨he2⟩⟩) (by simp [q]) rfl
  have h1 := fireArcReqCrews_spec he1; have h2 := fireArcReqCrews_spec he2
  refine ⟨q, Nat.le_antisymm (hd1 ▸ h1.2.2 k ht1) ?_, by have := h2.2.2 0 ht2; omega⟩
  by_contra hlt; push Not at hlt
  have hltR : (fireDemand q 1 : ℝ) + 1 ≤ k := by exact_mod_cast hlt
  have hmx : max 0 (2 - (fireDemand q 1 : ℝ)) ≤ benchFire.states.max' benchFire.states_nonempty :=
    (max_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (fireDemand q 1)])).trans
      (le_max' benchFire.states 2 (by simp [benchFire]))
  have hce : ceilState benchFire.states benchFire.states_nonempty
      (max 0 (2 - (fireDemand q 1 : ℝ))) = 2 - k := by
    rw [hd1]; simpa [benchFire, m₁] using h1.2.1
  linarith [le_max_right (0 : ℝ) (2 - (fireDemand q 1 : ℝ)),
    le_ceilState_of_le_max benchFire.states_nonempty hmx]

private theorem bench_obj_eq {fires : Fin 1 → FireSpec 2 2} (hf : fires = fun _ ↦ benchFire)
    (z : ∀ j : Fin 2, CrewRoute (benchCrews j) → ℝ) (y : ∀ g : Fin 1, FirePlan (fires g) → ℝ) :
    setPartitionObj benchCrews fires z y = ∑ q : FirePlan (fires 0), firePlanCost q * y 0 q := by
  subst hf; rw [setPartitionObj_def, Fin.sum_univ_one]
  have hz : ∑ j : Fin 2, ∑ p, crewRouteCost p * z j p = 0 := sum_eq_zero fun j _ ↦
    sum_eq_zero fun p _ ↦ by
      rw [crewRouteCost_def, List.sum_eq_zero (fun x hx ↦ ?_), zero_mul]
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      fin_cases j <;> exact crewArcCost_eq_zero a.2.2.down
        (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  linarith

private theorem bench_c1z (p : CrewRoute (benchCrews 1)) (t : ℕ) : crewAssign p 0 t = 0 :=
  crewAssign_eq_zero_iff.mpr fun ⟨_, _, _, hg, _⟩ ↦ by simp [benchCrews] at hg

private theorem bench_sup_le1 (z : ∀ j : Fin 2, CrewRoute (benchCrews j) → ℝ)
    (hz1 : ∀ j, ∑ p, z j p = 1) (hz0 : ∀ j p, 0 ≤ z j p) :
    ∑ j : Fin 2, ∑ p, (crewAssign p 0 1 : ℝ) * z j p ≤ 1 := by
  rw [Fin.sum_univ_two]
  have h0 : ∑ p, (crewAssign p 0 1 : ℝ) * z 0 p ≤ ∑ p, z 0 p := sum_le_sum fun p _ ↦ by
    rcases crewAssign_mem_zero_one p 0 1 with h | h <;> simp [h, hz0 0 p]
  have h1 : ∑ p, (crewAssign p 0 1 : ℝ) * z 1 p = 0 :=
    sum_eq_zero fun p _ ↦ by simp [bench_c1z p 1]
  linarith [hz1 0]

/-- Non-degenerate `T = 2, J = 2, G = Fin 1` fractional-root benchmark (`q₀` demand `0` cost
`100`, `q₁` demand `1` cost `80`, `q₂` demand `2` cost `0`, fractional `y₀ = 0.5 q₀ + 0.5 q₂`):
`initHeuristicCap y₀ 0 1 = 1`, `setPartitionLPVal = 50 < 80 = setPartitionIPVal`, and step `0`
of `fireDemandHeuristic` returns an IP-optimal solution of cost `80`. -/
theorem exists_fireDemandHeuristic_benchmark :
    ∃ (crews : Fin 2 → CrewSpec 2 (Fin 1)) (fires : Fin 1 → FireSpec 2 2)
      (z_lp : ∀ j : Fin 2, CrewRoute (crews j) → ℝ) (y_lp : ∀ g : Fin 1, FirePlan (fires g) → ℝ),
      (∀ j : Fin 2, 2 < (crews j).restFreq + (crews j).restDur) ∧
      IsSetPartitionLPFeasible crews fires z_lp y_lp ∧
      setPartitionObj crews fires z_lp y_lp = 50 ∧ setPartitionLPVal crews fires = 50 ∧
      setPartitionIPVal crews fires = 80 ∧ initHeuristicCap y_lp 0 1 = 1 ∧
      ∃ z_h y_h, fireDemandHeuristic crews fires y_lp 0 = some (z_h, y_h) ∧
        IsSetPartitionIPFeasible crews fires z_h y_h ∧
        setPartitionObj crews fires z_h y_h = 80 := by
  classical
  let fires : Fin 1 → FireSpec 2 2 := fun _ ↦ benchFire
  let loc0 : CrewLoc (benchCrews 0) := some ⟨0, by simp [benchCrews]⟩
  have hdl0 : ((CrewNode.start : CrewNode (benchCrews 0)).time : ℤ) ≤
      (benchCrews 0).restDeadline := by
    rw [CrewSpec.restDeadline_def, CrewNode.time_start]; simp [benchCrews]
  have hdl1 : ((CrewNode.later loc0 ⟨0, by omega⟩ false).time : ℤ) ≤
      (benchCrews 0).restDeadline := by
    rw [CrewSpec.restDeadline_def, CrewNode.time_later]; simp [benchCrews]
  have ha0_1 : (crewDigraph (benchCrews 0)).Adj .start (.later loc0 ⟨0, by omega⟩ false) :=
    Or.inr (Or.inl ⟨⟨0, by simp [benchCrews]⟩, rfl, rfl, rfl, Or.inl hdl0, rfl⟩)
  have ha0_2 : (crewDigraph (benchCrews 0)).Adj (.later loc0 ⟨0, by omega⟩ false)
      (.later loc0 ⟨1, by omega⟩ false) :=
    Or.inr (Or.inl ⟨⟨0, by simp [benchCrews]⟩, rfl, rfl, rfl, Or.inl hdl1, rfl⟩)
  let p₀ : CrewRoute (benchCrews 0) :=
    ⟨_, rfl, ((ArrowWalk.nil CrewNode.start).cons ⟨ha0_1⟩).cons ⟨ha0_2⟩⟩
  have hb1_1 : (crewDigraph (benchCrews 1)).Adj .start (.later none ⟨0, by omega⟩ false) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  have hb1_2 : (crewDigraph (benchCrews 1)).Adj (.later none ⟨0, by omega⟩ false)
      (.later none ⟨1, by omega⟩ false) := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  let p₁ : CrewRoute (benchCrews 1) :=
    ⟨_, rfl, ((ArrowWalk.nil CrewNode.start).cons ⟨hb1_1⟩).cons ⟨hb1_2⟩⟩
  have hp0_a1 : crewAssign p₀ 0 1 = 1 := crewAssign_eq_one_iff.mpr
    ⟨⟨.start, _, ⟨ha0_1⟩⟩, by simp [p₀], ha0_1, ⟨by simp [benchCrews], rfl, rfl⟩, rfl⟩
  have hp0_a2 : crewAssign p₀ 0 2 = 1 := crewAssign_eq_one_iff.mpr
    ⟨⟨_, _, ⟨ha0_2⟩⟩, by simp [p₀], ha0_2, ⟨by simp [benchCrews], rfl, rfl⟩, rfl⟩
  obtain ⟨q₀, hq0_1, hq0_2⟩ := benchMkPlan 0 (by omega)
  obtain ⟨q₁, hq1_1, hq1_2⟩ := benchMkPlan 1 (by omega)
  obtain ⟨q₂, hq2_1, hq2_2⟩ := benchMkPlan 2 (by omega)
  have hq02 : q₀ ≠ q₂ := fun h ↦ by have := congrArg (fun q ↦ fireDemand q 1) h; omega
  let z_lp : ∀ j : Fin 2, CrewRoute (benchCrews j) → ℝ
    | ⟨0, _⟩, p => if p = p₀ then 1 else 0 | ⟨1, _⟩, p => if p = p₁ then 1 else 0
  let y_lp : ∀ g : Fin 1, FirePlan (fires g) → ℝ :=
    fun _ q ↦ if q = q₀ then 1 / 2 else if q = q₂ then 1 / 2 else 0
  let y_ip : ∀ g : Fin 1, FirePlan (fires g) → ℝ := fun _ q ↦ if q = q₁ then 1 else 0
  have hsy : ∀ f : FirePlan benchFire → ℝ,
      (∑ q, f q * y_lp 0 q) = f q₀ * (1 / 2) + f q₂ * (1 / 2) := fun f ↦ by
    calc (∑ q, f q * y_lp 0 q) = ∑ q, ((if q = q₀ then f q₀ * (1 / 2) else 0) +
          if q = q₂ then f q₂ * (1 / 2) else 0) := sum_congr rfl fun q _ ↦ by
          by_cases h0 : q = q₀ <;> by_cases h2 : q = q₂ <;> simp [y_lp, h0, h2, hq02, hq02.symm]
      _ = _ := by rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
  have hLP_ylp : IsSetPartitionLPFeasible benchCrews fires z_lp y_lp := by
    rw [isSetPartitionLPFeasible_def]
    refine ⟨fun g ↦ by rw [Subsingleton.elim g 0]; simpa using (hsy fun _ ↦ 1).trans (by norm_num),
      fun j ↦ by fin_cases j <;> simp [z_lp], fun g t ht1 ht2 ↦ ?_,
      fun j p ↦ by fin_cases j <;> (simp only [z_lp]; split_ifs <;> norm_num),
      fun g q ↦ by simp only [y_lp]; split_ifs <;> norm_num⟩
    rw [Subsingleton.elim g 0]; rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · rw [Fin.sum_univ_two, hsy (fun q ↦ (fireDemand q 1 : ℝ))]
      simp [z_lp, hp0_a1, bench_c1z, hq0_1, hq2_1]
    · rw [Fin.sum_univ_two, hsy (fun q ↦ (fireDemand q 2 : ℝ))]
      simp [z_lp, hp0_a2, bench_c1z, hq0_2, hq2_2]
  have hIP_yip : IsSetPartitionIPFeasible benchCrews fires z_lp y_ip := by
    rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def]
    refine ⟨⟨fun g ↦ by simp [y_ip], fun j ↦ by fin_cases j <;> simp [z_lp], fun g t _ _ ↦ ?_,
      fun j p ↦ by fin_cases j <;> (simp only [z_lp]; split_ifs <;> norm_num),
      fun g q ↦ by simp only [y_ip]; split_ifs <;> norm_num⟩,
      fun j p ↦ by fin_cases j <;> (simp only [z_lp]; split_ifs <;> simp),
      fun g q ↦ by simp only [y_ip]; split_ifs <;> simp⟩
    rw [Subsingleton.elim g 0]; rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;>
      simp [Fin.sum_univ_two, z_lp, y_ip, hp0_a1, hp0_a2, bench_c1z, hq1_1, hq1_2]
  have hobj_lp : setPartitionObj benchCrews fires z_lp y_lp = 50 := by
    rw [bench_obj_eq rfl, hsy firePlanCost, benchFirePlan_cost_eq q₀, benchFirePlan_cost_eq q₂,
      hq0_1, hq2_1]; norm_num
  have hobj_ip : setPartitionObj benchCrews fires z_lp y_ip = 80 := by
    rw [bench_obj_eq rfl]; simp [y_ip, benchFirePlan_cost_eq q₁, hq1_1]
  have hlp_val : setPartitionLPVal benchCrews fires = 50 := by
    apply le_antisymm (hobj_lp ▸ setPartitionLPVal_le_of_feasible hLP_ylp)
    rw [setPartitionLPVal_def]; refine le_csInf ⟨50, z_lp, y_lp, hLP_ylp, hobj_lp⟩ ?_
    rintro v ⟨z, y, hLP, hv⟩; rw [← hv, bench_obj_eq rfl]
    rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, hlink, hz0, hy0⟩
    have hdem1 := (hlink 0 1 le_rfl (by omega)).trans (bench_sup_le1 z hz1 hz0)
    have hlb := sum_le_sum (s := univ) fun q _ ↦ mul_le_mul_of_nonneg_right (show
      100 - 50 * (fireDemand q 1 : ℝ) ≤ firePlanCost q from by
        have := fireDemand_le q 1; rw [benchFirePlan_cost_eq q]
        rcases (by omega : fireDemand q 1 = 0 ∨ fireDemand q 1 = 1 ∨ fireDemand q 1 = 2)
          with h | h | h <;> simp [h] <;> norm_num) (hy0 0 q)
    have hlin : ∑ q, (100 - 50 * (fireDemand q 1 : ℝ)) * y 0 q =
        100 * (∑ q, y 0 q) - 50 * ∑ q, (fireDemand q 1 : ℝ) * y 0 q := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, mul_assoc, ← mul_sum]
    rw [hlin, hy1 0] at hlb; linarith
  have hip_val : setPartitionIPVal benchCrews fires = 80 := by
    apply le_antisymm (hobj_ip ▸ setPartitionIPVal_le_of_feasible hIP_yip)
    rw [setPartitionIPVal_def]; refine le_csInf ⟨80, z_lp, y_ip, hIP_yip, hobj_ip⟩ ?_
    rintro v ⟨z, y, hIP, hv⟩; rw [← hv]
    rw [isSetPartitionIPFeasible_def] at hIP; rcases hIP with ⟨hLP, _, hy_int⟩
    rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, hlink, hz0, _⟩
    obtain ⟨qOpt, hqOpt1, hqOpt0⟩ := exists_unique_one_of_sum_eq_one (y 0) (hy1 0) (hy_int 0)
    have heq : ∀ f : FirePlan benchFire → ℝ, (∑ q, f q * y 0 q) = f qOpt := fun f ↦ by
      rw [sum_eq_single qOpt (fun q _ hne ↦ by rw [hqOpt0 q hne, mul_zero])
        (fun h ↦ absurd (mem_univ qOpt) h), hqOpt1, mul_one]
    have hd_nat : fireDemand qOpt 1 ≤ 1 := by exact_mod_cast (show (fireDemand qOpt 1 : ℝ) ≤ 1 by
      linarith [heq (fun q ↦ (fireDemand q 1 : ℝ)), hlink 0 1 le_rfl (by omega),
        bench_sup_le1 z hz1 hz0])
    rw [bench_obj_eq rfl, heq firePlanCost, benchFirePlan_cost_eq qOpt]
    rcases (by omega : fireDemand qOpt 1 = 0 ∨ fireDemand qOpt 1 = 1) with h | h <;>
      [simp [h]; simp [h]]; norm_num
  have hcap1 : initHeuristicCap y_lp 0 1 = 1 := by
    rw [initHeuristicCap_def, hsy (fun q ↦ (fireDemand q 1 : ℝ)), hq0_1, hq2_1]
    norm_num
  have hcap2 : initHeuristicCap y_lp 0 2 = 0 := by
    rw [initHeuristicCap_def, hsy (fun q ↦ (fireDemand q 2 : ℝ)), hq0_2, hq2_2]
    norm_num
  have hCapped_yip :
      IsHeuristicCappedLPFeasible benchCrews fires (heuristicCap y_lp 0) z_lp y_ip := by
    rw [isHeuristicCappedLPFeasible_def]
    refine ⟨((isSetPartitionIPFeasible_def _ _ _ _).mp hIP_yip).1, fun g t ht ↦ ?_⟩
    rw [mem_Icc] at ht; rw [Subsingleton.elim g 0]
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;>
      simp [y_ip, heuristicCap_def, hcap1, hcap2, hq1_1, hq1_2]
  let pool : Finset (RobustCut (Fin 1) 2) := @gubCutPool (Fin 1) _ (Classical.decEq (Fin 1)) 2 2
  have hCut_yip : ∀ u ∈ pool,
      u.eval benchCrews fires z_lp y_ip ≤ u.rhs :=
    fun u hu ↦ (@gubCutPool_time_and_valid 2 2 (Fin 1) _ (Classical.decEq (Fin 1))
      benchCrews fires u hu).2 z_lp y_ip hIP_yip
  have hstep := @fireDemandHeuristicWithCuts_step_spec 2 2 (Fin 1) _ (Classical.decEq (Fin 1))
    benchCrews fires pool y_lp 0
  rcases hstep with hinf | ⟨z_s, y_s, ⟨hCap_s, _⟩, hRmp_s, hOpt_s, hBest_s⟩
  · exact absurd ⟨z_lp, y_ip, hCapped_yip, hCut_yip⟩ hinf
  · have hObj_le : setPartitionObj benchCrews fires z_s y_s ≤ 80 :=
      hobj_ip ▸ hOpt_s z_lp y_ip hCapped_yip hCut_yip
    rw [isHeuristicCappedLPFeasible_def] at hCap_s
    rcases hCap_s with ⟨hLPs, hCaps⟩
    have hLPs' := hLPs; rw [isSetPartitionLPFeasible_def] at hLPs'
    rcases hLPs' with ⟨hys1, hzs1, hlinks, hzs0, hys0⟩
    have hq_exists : ∃ qStar : FirePlan (fires 0), 0 < y_s 0 qStar ∧ fireDemand qStar 1 = 1 := by
      by_contra hnone; push Not at hnone
      have h100 : ∑ q : FirePlan (fires 0), firePlanCost q * y_s 0 q = 100 := by
        calc ∑ q, firePlanCost q * y_s 0 q
            = ∑ q, 100 * y_s 0 q := sum_congr rfl fun q _ ↦ by
              by_cases hpos : 0 < y_s 0 q
              · have hle1 : fireDemand q 1 ≤ 1 := by
                  have hc := (sum_ite_one_mul_eq_one_iff _ (hys0 0) (hys1 0)).mp
                    (hCaps 0 1 (by simp)) q hpos
                  simpa [heuristicCap_def, hcap1] using hc
                have h0 : fireDemand q 1 = 0 := by have := hnone q hpos; omega
                change firePlanCost q * y_s 0 q = 100 * y_s 0 q
                rw [benchFirePlan_cost_eq, h0]; simp
              · have hz : y_s 0 q = 0 := le_antisymm (not_lt.mp hpos) (hys0 0 q)
                simp [hz]
          _ = 100 := by rw [← mul_sum, hys1 0, mul_one]
      rw [bench_obj_eq rfl] at hObj_le; linarith
    obtain ⟨qStar, hqStar_pos, hqStar_1⟩ := hq_exists
    have hqStar_2 : fireDemand qStar 2 = 0 := by
      have hc := (sum_ite_one_mul_eq_one_iff _ (hys0 0) (hys1 0)).mp
        (hCaps 0 2 (by simp)) qStar hqStar_pos
      simp only [heuristicCap_def, hcap2, add_zero] at hc; omega
    have hRmp_s' := (isRmpFeasible_def benchCrews fires _ _ z_s y_s).mp
      ((isRmpCutLPFeasible_def _ _ _ _ _ _ _).mp hRmp_s).1
    let st0 := @fireDemandHeuristicState 2 2 (Fin 1) _ (Classical.decEq (Fin 1))
      benchCrews fires pool y_lp 0
    have hqStar_mem : qStar ∈ st0.Q' 0 := by
      by_contra hnm; linarith [hRmp_s'.2.2 0 qStar hnm]
    have hdem_pos : 0 < ∑ j : Fin 2, ∑ p, (crewAssign p 0 1 : ℝ) * z_s j p := by
      have hterm : (1 : ℝ) * y_s 0 qStar ≤ ∑ q, (fireDemand q 1 : ℝ) * y_s 0 q := by
        have hle := single_le_sum (f := fun q ↦ (fireDemand q 1 : ℝ) * y_s 0 q)
          (fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hys0 0 q)) (mem_univ qStar)
        simpa [hqStar_1] using hle
      exact lt_of_lt_of_le (by linarith) (hterm.trans (hlinks 0 1 le_rfl (by omega)))
    have hp0_exists : ∃ p0Star : CrewRoute (benchCrews 0),
        0 < z_s 0 p0Star ∧ crewAssign p0Star 0 1 = 1 := by
      rw [Fin.sum_univ_two] at hdem_pos
      have hc1 : ∑ p, (crewAssign p 0 1 : ℝ) * z_s 1 p = 0 :=
        sum_eq_zero fun p _ ↦ by simp [bench_c1z p 1]
      rw [hc1, add_zero] at hdem_pos
      by_contra hnone; push Not at hnone
      have hsum0 : ∑ p, (crewAssign p 0 1 : ℝ) * z_s 0 p = 0 := sum_eq_zero fun p _ ↦ by
        by_cases hp : 0 < z_s 0 p
        · have hne1 := hnone p hp
          rcases crewAssign_mem_zero_one p 0 1 with h0 | h1
          · simp [h0]
          · exact absurd h1 hne1
        · have hz : z_s 0 p = 0 := le_antisymm (not_lt.mp hp) (hzs0 0 p)
          simp [hz]
      linarith
    obtain ⟨p0Star, hp0Star_pos, hp0Star_1⟩ := hp0_exists
    have hp0Star_mem : p0Star ∈ st0.P' 0 := by
      by_contra hnm; linarith [hRmp_s'.2.1 0 p0Star hnm]
    have hp1_exists : ∃ p1Star : CrewRoute (benchCrews 1), 0 < z_s 1 p1Star := by
      by_contra hnone; push Not at hnone
      have hsum0 : ∑ p, z_s 1 p = 0 := sum_eq_zero fun p _ ↦
        le_antisymm (hnone p) (hzs0 1 p)
      linarith [hzs1 1]
    obtain ⟨p1Star, hp1Star_pos⟩ := hp1_exists
    have hp1Star_mem : p1Star ∈ st0.P' 1 := by
      by_contra hnm; linarith [hRmp_s'.2.1 1 p1Star hnm]
    let z_cand : ∀ j : Fin 2, CrewRoute (benchCrews j) → ℝ
      | ⟨0, _⟩, p => if p = p0Star then 1 else 0
      | ⟨1, _⟩, p => if p = p1Star then 1 else 0
    let y_cand : ∀ g : Fin 1, FirePlan (fires g) → ℝ := fun _ q ↦ if q = qStar then 1 else 0
    have hCandRmpIP : IsRmpIPFeasible benchCrews fires st0.P' st0.Q' z_cand y_cand := by
      rw [isRmpIPFeasible_def, isRmpFeasible_def, isSetPartitionLPFeasible_def]
      refine ⟨⟨⟨fun g ↦ by simp [y_cand], fun j ↦ by fin_cases j <;> simp [z_cand],
        fun g t ht1 ht2 ↦ ?_,
        fun j p ↦ by fin_cases j <;> (simp only [z_cand]; split_ifs <;> norm_num),
        fun g q ↦ by simp only [y_cand]; split_ifs <;> norm_num⟩,
        fun j p hnm ↦ ?_,
        fun g q hnm ↦ by
          rw [Subsingleton.elim g 0] at hnm ⊢
          simp only [y_cand]; split_ifs with heq
          · exact absurd (heq ▸ hqStar_mem) hnm
          · rfl⟩,
        fun j p ↦ by fin_cases j <;> (simp only [z_cand]; split_ifs <;> simp),
        fun g q ↦ by simp only [y_cand]; split_ifs <;> simp⟩
      · rw [Subsingleton.elim g 0]; rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
        · simp [Fin.sum_univ_two, z_cand, y_cand, hqStar_1, hp0Star_1, bench_c1z]
        · simp [Fin.sum_univ_two, z_cand, y_cand, hqStar_2, bench_c1z]
      · fin_cases j
        · simp only [z_cand]; split_ifs with heq
          · exact absurd (heq ▸ hp0Star_mem) hnm
          · rfl
        · simp only [z_cand]; split_ifs with heq
          · exact absurd (heq ▸ hp1Star_mem) hnm
          · rfl
    have hCandObj : setPartitionObj benchCrews fires z_cand y_cand = 80 := by
      rw [bench_obj_eq rfl]; simp [y_cand, benchFirePlan_cost_eq qStar, hqStar_1]
    obtain ⟨⟨z_h, y_h⟩, hHeur, hLe⟩ := hBest_s z_cand y_cand hCandRmpIP
    have hHeur' : fireDemandHeuristic benchCrews fires y_lp 0 = some (z_h, y_h) :=
      hHeur
    have hSpec := (fireDemandHeuristic_spec benchCrews fires y_lp 0).1 (z_h, y_h) hHeur'
    exact ⟨benchCrews, fires, z_lp, y_lp, fun j ↦ by fin_cases j <;> simp [benchCrews],
      hLP_ylp, hobj_lp, hlp_val, hip_val, hcap1, z_h, y_h, hHeur', hSpec.1,
      le_antisymm (hLe.trans hCandObj.le) (hip_val ▸ hSpec.2.2)⟩

end Benchmark

end Papers.arxiv_2605_04510
