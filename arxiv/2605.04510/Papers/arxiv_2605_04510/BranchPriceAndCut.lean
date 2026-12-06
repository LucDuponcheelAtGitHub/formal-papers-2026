module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v1), https://arxiv.org/abs/2605.04510v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_04510.PrimalHeuristic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full Two-Sided Branch-and-Price-and-Cut Algorithm and Exact Convergence

Formalizes the combined column-and-cut non-cycling progress measure (Algorithm 2, Step 1),
dual-aware maximum-variance branching rule selection (`branchRuleDualScore`, `IsMaxDualVarRule`),
warm-started branch-and-price-and-cut nodes (`BpcNode`, `posDualCuts`, `filterCrewCols`,
`filterFireCols`), the full Algorithm 2 loop (`branchPriceAndCutWithCuts`, `branchPriceAndCut`,
`branchPriceAndCutSteps`) built directly over `step1CGAndCuts` and `fireDemandHeuristicWithCuts`,
exact optimality and finite node-count convergence (`branchPriceAndCutWithCuts_optimal_and_finite`,
`branchPriceAndCut_optimal_and_finite`, Theorem 3), and a fractional-root benchmark
(`exists_nonlinear_fractional_root_benchmark`, `arXiv:2605.04510v1`, Sections 5.2–5.5,
Appendix B.10 (EC.2.10)) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.IsValidCutPool`,
  `Papers.arxiv_2605_04510.step1ProgressMeasure`,
  `Papers.arxiv_2605_04510.step1ProgressMeasure_le`,
  `Papers.arxiv_2605_04510.step1_noncycling_progress`
- `Papers.arxiv_2605_04510.branchRuleDualScore`,
  `Papers.arxiv_2605_04510.IsMaxDualVarRule`,
  `Papers.arxiv_2605_04510.posDualCuts`,
  `Papers.arxiv_2605_04510.filterCrewCols`,
  `Papers.arxiv_2605_04510.filterFireCols`,
  `Papers.arxiv_2605_04510.BpcNode`
- `Papers.arxiv_2605_04510.branchPriceAndCutWithCuts`,
  `Papers.arxiv_2605_04510.branchPriceAndCutWithCuts_optimal_and_finite`,
  `Papers.arxiv_2605_04510.branchPriceAndCut`,
  `Papers.arxiv_2605_04510.branchPriceAndCutSteps`,
  `Papers.arxiv_2605_04510.branchPriceAndCut_optimal_and_finite`
- `Papers.arxiv_2605_04510.exists_nonlinear_fractional_root_benchmark`

## Source correspondence

Corresponds to Section 5.5 (Algorithm 2, Theorem 3) and Appendix B.10 (EC.2.10, Proof of
Theorem 3) together with the nonlinear-cost branching discussion (`main.tex:651, 730`) of
`main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

`branchPriceAndCut` instantiates Algorithm 2 with the explicit GUB cover cut pool `gubCutPool T J`,
dual-weight perturbation `ε = 1`, and `heurSteps = J` demand-capping heuristic steps at Step 5,
and skips Step 5 on pruned nodes (`c ≥ UB`) and integer (zero-variance) leaves (`go to step 6`).
-/

public section
namespace Papers.arxiv_2605_04510
open Finset TauCeti

/-! ### 1. Step-1 Column-and-Cut Progress -/

/-- Validity of a finite pool `U_pool` of cuts for integer set-partitioning solutions. -/
def IsValidCutPool {T J : ℕ} {G ι : Type*} (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (U_pool : Finset ι)
    (cutEval : ι → (∀ j : Fin J, CrewRoute (crews j) → ℝ) →
      (∀ g : G, FirePlan (fires g) → ℝ) → ℝ) (cutRhs : ι → ℝ) : Prop :=
  ∀ u ∈ U_pool, ∀ z y, IsSetPartitionIPFeasible crews fires z y → cutEval u z y ≤ cutRhs u

/-- Combined column-and-cut progress measure `|P'| + |Q'| + |U|`. -/
def step1ProgressMeasure {T J : ℕ} {G ι : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j))) (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U : Finset ι) : ℕ := totalRestrictedCols P' Q' + U.card

/-- Upper bound `totalFullCols crews fires + U_pool.card` on `step1ProgressMeasure`. -/
theorem step1ProgressMeasure_le {T J : ℕ} {G ι : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j))) (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    {U U_pool : Finset ι} (hU : U ⊆ U_pool) :
    step1ProgressMeasure P' Q' U ≤ totalFullCols crews fires + U_pool.card :=
  Nat.add_le_add (totalRestrictedCols_le_totalFullCols crews fires P' Q') (card_le_card hU)

/-- Non-cycling column-and-cut progress: adding a negative-reduced-cost column or violated cut
from `U_pool` invalidates the incumbent solution and increases `step1ProgressMeasure`. -/
theorem step1_noncycling_progress {T J : ℕ} {G ι : Type*} [Fintype G] [DecidableEq G]
    [DecidableEq ι] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j))) (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (U U_pool : Finset ι)
    (cutEval : ι → (∀ j : Fin J, CrewRoute (crews j) → ℝ) →
      (∀ g : G, FirePlan (fires g) → ℝ) → ℝ) (cutRhs : ι → ℝ) :
    (∀ ρ σ π, IsRmpDualFeasible crews fires P' Q' ρ σ π →
      ∀ (j₀ : Fin J) [DecidableEq (CrewRoute (crews j₀))] (p₀ : CrewRoute (crews j₀)),
        crewReducedCost crews ρ π j₀ p₀ < 0 →
        ¬IsRmpDualFeasible crews fires (Function.update P' j₀ (insert p₀ (P' j₀))) Q' ρ σ π ∧
        step1ProgressMeasure P' Q' U <
          step1ProgressMeasure (Function.update P' j₀ (insert p₀ (P' j₀))) Q' U) ∧
    (∀ ρ σ π, IsRmpDualFeasible crews fires P' Q' ρ σ π →
      ∀ (g₀ : G) [DecidableEq (FirePlan (fires g₀))] (q₀ : FirePlan (fires g₀)),
        fireReducedCost fires ρ σ g₀ q₀ < 0 →
        ¬IsRmpDualFeasible crews fires P' (Function.update Q' g₀ (insert q₀ (Q' g₀))) ρ σ π ∧
        step1ProgressMeasure P' Q' U <
          step1ProgressMeasure P' (Function.update Q' g₀ (insert q₀ (Q' g₀))) U) ∧
    (∀ z y, (∀ u ∈ U, cutEval u z y ≤ cutRhs u) → U ⊆ U_pool →
      ∀ u₀ ∈ U_pool, cutRhs u₀ < cutEval u₀ z y →
        ¬(∀ u ∈ insert u₀ U, cutEval u z y ≤ cutRhs u) ∧ insert u₀ U ⊆ U_pool ∧
        step1ProgressMeasure P' Q' U < step1ProgressMeasure P' Q' (insert u₀ U)) := by
  refine ⟨fun ρ σ π hD j₀ _ p₀ hn ↦ ⟨fun hD' ↦ by
      rw [isRmpDualFeasible_def] at hD'; linarith [hD'.2.1 j₀ p₀ (by simp)],
      Nat.add_lt_add_right
        (restricted_total_card_lt_of_neg_crewReducedCost crews fires P' Q' ρ σ π hD j₀ p₀ hn) _⟩,
    fun ρ σ π hD g₀ _ q₀ hn ↦ ⟨fun hD' ↦ by
      rw [isRmpDualFeasible_def] at hD'; linarith [hD'.2.2 g₀ q₀ (by simp)],
      Nat.add_lt_add_right
        (restricted_total_card_lt_of_neg_fireReducedCost crews fires P' Q' ρ σ π hD g₀ q₀ hn) _⟩,
    fun z y hS hSub u₀ hu₀ hV ↦ ?_⟩
  have hnm : u₀ ∉ U := fun hm ↦ absurd (hS u₀ hm) (not_le_of_gt hV)
  exact ⟨fun ha ↦ absurd (ha u₀ (mem_insert_self u₀ U)) (not_le_of_gt hV),
    insert_subset hu₀ hSub, by simp only [step1ProgressMeasure, card_insert_of_notMem hnm]; omega⟩

/-! ### 2. Branch-and-Price-and-Cut Algorithm and Exact Convergence (`Theorem 3`) -/

/-- Dual-aware variance score of a `BranchRule` under weights `ρ` at `(z, y)`. -/
noncomputable def branchRuleDualScore {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (r : BranchRule G T J) : ℝ :=
  match r with
  | .inl (g, t, _) => dualFireDemandVar ρ y g (t.val + 1)
  | .inr (j, g, t) => dualCrewSupplyVar ρ z j g (t.val + 1)

/-- Predicate certifying that `r` is triggered by `(z, y)` and maximizes `branchRuleDualScore`. -/
def IsMaxDualVarRule {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (r : BranchRule G T J) : Prop :=
  TriggersBranchRule crews fires z y r ∧
    ∀ r' : BranchRule G T J,
      branchRuleDualScore crews fires ρ z y r' ≤ branchRuleDualScore crews fires ρ z y r

/-- Subset of active cuts with strictly positive dual multipliers `α u > 0` for warm-start. -/
noncomputable def posDualCuts {G : Type*} {J : ℕ}
    (U : Finset (RobustCut G J)) (α : RobustCut G J → ℝ) : Finset (RobustCut G J) := by
  classical
  exact U.filter (fun u ↦ 0 < α u)

/-- Membership characterization for `posDualCuts`. -/
@[simp] theorem mem_posDualCuts {G : Type*} {J : ℕ}
    {U : Finset (RobustCut G J)} {α : RobustCut G J → ℝ} {u : RobustCut G J} :
    u ∈ posDualCuts U α ↔ u ∈ U ∧ 0 < α u := by
  classical
  simp only [posDualCuts, mem_filter]

/-- Crew columns from `P` that remain admissible under branching constraints `B`. -/
noncomputable def filterCrewCols {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (P : ∀ j : Fin J, Finset (CrewRoute (crews j))) (j : Fin J) :
    Finset (CrewRoute (crews j)) := by
  classical
  exact (P j).filter (crewBranchAdmissible crews B j)

/-- Membership characterization for `filterCrewCols`. -/
@[simp] theorem mem_filterCrewCols {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {B : List (BranchConstraint G T J)}
    {P : ∀ j : Fin J, Finset (CrewRoute (crews j))} {j : Fin J} {p : CrewRoute (crews j)} :
    p ∈ filterCrewCols crews B P j ↔ p ∈ P j ∧ crewBranchAdmissible crews B j p := by
  classical
  simp only [filterCrewCols, mem_filter]

/-- Fire plans from `Q` remaining admissible under branching constraints `B` and global cap `J`. -/
noncomputable def filterFireCols {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J))
    (Q : ∀ g : G, Finset (FirePlan (fires g))) (g : G) :
    Finset (FirePlan (fires g)) := by
  classical
  exact (Q g).filter (fireBranchCapAdmissible fires B (fun _ _ ↦ J) g)

/-- Membership characterization for `filterFireCols`. -/
@[simp] theorem mem_filterFireCols {T J : ℕ} {G : Type*}
    {fires : G → FireSpec T J} {B : List (BranchConstraint G T J)}
    {Q : ∀ g : G, Finset (FirePlan (fires g))} {g : G} {q : FirePlan (fires g)} :
    q ∈ filterFireCols fires B Q g ↔
      q ∈ Q g ∧ fireBranchCapAdmissible fires B (fun _ _ ↦ J) g q := by
  classical
  simp only [filterFireCols, mem_filter]

/-- Branch-and-price-and-cut search-tree node carrying branching constraints `B`, warm-started
admissible route/plan pools `(pInit, qInit)`, and warm-started active cuts `uInit ⊆ U_pool`. -/
structure BpcNode {T J : ℕ} {G : Type*} (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (U_pool : Finset (RobustCut G J)) where
  /-- Ancestor branching constraints active at this node. -/
  B : List (BranchConstraint G T J)
  /-- Warm-start admissible crew route pools. -/
  pInit : ∀ j : Fin J, Finset (CrewRoute (crews j))
  /-- Warm-start admissible fire suppression plan pools. -/
  qInit : ∀ g : G, Finset (FirePlan (fires g))
  /-- Warm-start active cut subset. -/
  uInit : Finset (RobustCut G J)
  /-- Admissibility of `pInit` under `B`. -/
  P_adm : ∀ j, ∀ p ∈ pInit j, crewBranchAdmissible crews B j p
  /-- Admissibility of `qInit` under `B` and global cap `J`. -/
  Q_adm : ∀ g, ∀ q ∈ qInit g, fireBranchCapAdmissible fires B (fun _ _ ↦ J) g q
  /-- Containment of warm-start cuts in `U_pool`. -/
  U_sub : uInit ⊆ U_pool

section BpcPriv
variable {T J : ℕ} {G : Type*} (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)

private theorem isCappedNodeCutLPFeasible_uncapped_of_IP [Fintype G]
    {B : List (BranchConstraint G T J)} {U_pool : Finset (RobustCut G J)}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hIP : IsSetPartitionIPFeasible crews fires z y)
    (hU : ∀ u ∈ U_pool, u.eval crews fires z y ≤ u.rhs)
    (hB : ∀ c ∈ B, SatisfiesBranchConstraint crews fires c z y) :
    IsCappedNodeCutLPFeasible crews fires B (fun _ _ ↦ J) U_pool z y := by
  rw [isCappedNodeCutLPFeasible_def]
  have hLP := isSetPartitionLPFeasible_of_IP hIP
  have hLP' := hLP; rw [isSetPartitionLPFeasible_def] at hLP'
  refine ⟨hLP, hU, hB, fun g t _ ↦ ?_⟩
  rw [sum_ite_one_mul_eq_one_iff _ (hLP'.2.2.2.2 g) (hLP'.1 g)]
  exact fun q _ ↦ fireDemand_le q t

private noncomputable def selectDualRule [Fintype G] (ρ : G → ℕ → ℝ)
    (hρ : ∀ g : G, ∀ t ∈ Icc 1 T, 0 < ρ g t)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hLP : IsSetPartitionLPFeasible crews fires z y)
    (hNZ : ¬((∀ g : G, ∀ t ∈ Icc 1 T, fireDemandVar y g t = 0) ∧
      (∀ j : Fin J, ∀ g : G, ∀ t ∈ Icc 1 T, crewSupplyVar z j g t = 0))) :
    {r : BranchRule G T J // IsMaxDualVarRule crews fires ρ z y r} := by
  classical
  let Cand := (G × Fin T) ⊕ (Fin J × G × Fin T)
  let score : Cand → ℝ := Sum.elim (fun p ↦ dualFireDemandVar ρ y p.1 (p.2.val + 1))
    (fun p ↦ dualCrewSupplyVar ρ z p.1 p.2.1 (p.2.2.val + 1))
  have hLP' := hLP; rw [isSetPartitionLPFeasible_def] at hLP'
  rcases hLP' with ⟨hy1, hz1, _, hz0, hy0⟩
  have hex : ∃ c₀ : Cand, 0 < score c₀ := by
    by_contra hall; push Not at hall; apply hNZ; refine ⟨fun g τ hτ ↦ ?_, fun j g τ hτ ↦ ?_⟩
    · rw [mem_Icc] at hτ; let t : Fin T := ⟨τ - 1, by omega⟩
      have hle : dualFireDemandVar ρ y g (t.val + 1) ≤ 0 := hall (.inl (g, t))
      rw [show t.val + 1 = τ by dsimp [t]; omega, dualFireDemandVar_eq_sq_mul] at hle
      nlinarith [fireDemandVar_nonneg (hy0 g) (hy1 g) τ,
        sq_pos_of_pos (hρ g τ (mem_Icc.mpr hτ))]
    · rw [mem_Icc] at hτ; let t : Fin T := ⟨τ - 1, by omega⟩
      have hle : dualCrewSupplyVar ρ z j g (t.val + 1) ≤ 0 := hall (.inr (j, g, t))
      rw [show t.val + 1 = τ by dsimp [t]; omega, dualCrewSupplyVar_eq_sq_mul] at hle
      nlinarith [crewSupplyVar_nonneg (hz0 j) (hz1 j) g τ,
        sq_pos_of_pos (hρ g τ (mem_Icc.mpr hτ))]
  have hne : (univ : Finset Cand).Nonempty := let ⟨c₀, _⟩ := hex; ⟨c₀, mem_univ _⟩
  let cS := Classical.choose (exists_max_image (univ : Finset Cand) score hne)
  have hcSmax : ∀ c : Cand, score c ≤ score cS := fun c ↦
    (Classical.choose_spec (exists_max_image _ score hne)).2 c (mem_univ c)
  have hcS : 0 < score cS := let ⟨c₀, hc₀⟩ := hex; hc₀.trans_le (hcSmax c₀)
  have hmax_of : ∀ (r : BranchRule G T J), branchRuleDualScore crews fires ρ z y r = score cS →
      ∀ r' : BranchRule G T J,
        branchRuleDualScore crews fires ρ z y r' ≤ branchRuleDualScore crews fires ρ z y r := by
    intro r hr r'; rw [hr]
    rcases r' with ⟨g', t', _⟩ | ⟨j', g', t'⟩
    · exact hcSmax (.inl (g', t'))
    · exact hcSmax (.inr (j', g', t'))
  rcases hcS_eq : cS with ⟨g, t⟩ | ⟨j, g, t⟩
  · have hsc : score cS = dualFireDemandVar ρ y g (t.val + 1) := by rw [hcS_eq]; rfl
    rw [hsc, dualFireDemandVar_eq_sq_mul] at hcS
    have hv := pos_of_mul_pos_right hcS
      (sq_pos_of_pos (hρ g (t.val + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))).le
    let d : Fin J := ⟨_, (exists_support_le_and_gt_floor_of_fireDemandVar_pos (hy0 g) (hy1 g)
      hv).1⟩
    exact ⟨.inl (g, t, d), (triggersBranchRule_inl_iff _ _ _ _ _ _ _).mpr ⟨hv, rfl⟩,
      hmax_of (.inl (g, t, d)) hsc.symm⟩
  · have hsc : score cS = dualCrewSupplyVar ρ z j g (t.val + 1) := by rw [hcS_eq]; rfl
    rw [hsc, dualCrewSupplyVar_eq_sq_mul] at hcS
    exact ⟨.inr (j, g, t), (triggersBranchRule_inr_iff _ _ _ _ _ _ _).mpr
      (pos_of_mul_pos_right hcS
        (sq_pos_of_pos (hρ g (t.val + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))).le),
      hmax_of (.inr (j, g, t)) hsc.symm⟩

private def nodePot [Fintype G] [DecidableEq G] (B : List (BranchConstraint G T J)) : ℕ :=
  2 ^ ((unbranchedRules B).card + 1) - 1

private def queuePot [Fintype G] [DecidableEq G] {U_pool : Finset (RobustCut G J)}
    (q : List (BpcNode crews fires U_pool)) : ℕ :=
  (q.map (fun node ↦ nodePot (G := G) (T := T) (J := J) node.B)).sum

private noncomputable def bpcOptHeur [Fintype G] [DecidableEq G]
    (U_pool : Finset (RobustCut G J)) (useH : Bool) (heurSteps : ℕ)
    (cur : Option (PrimalSolution crews fires)) (yRef : ∀ g : G, FirePlan (fires g) → ℝ) :
    Option (PrimalSolution crews fires) :=
  if useH then
    pickBetterPrimal crews fires cur
      (fireDemandHeuristicWithCuts crews fires U_pool yRef heurSteps)
  else cur

private theorem bpcOptHeur_spec [Fintype G] [DecidableEq G]
    (U_pool : Finset (RobustCut G J)) (useH : Bool) (heurSteps : ℕ)
    (cur : Option (PrimalSolution crews fires))
    (hc : ∀ a, cur = some a → IsSetPartitionIPFeasible crews fires a.1 a.2)
    (yRef : ∀ g : G, FirePlan (fires g) → ℝ) :
    (∀ u, bpcOptHeur crews fires U_pool useH heurSteps cur yRef = some u →
      IsSetPartitionIPFeasible crews fires u.1 u.2) ∧
    (∀ a, cur = some a → ∃ u, bpcOptHeur crews fires U_pool useH heurSteps cur yRef = some u ∧
      setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires a.1 a.2) := by
  dsimp [bpcOptHeur]; split_ifs
  · exact ⟨(pickBetterPrimal_spec crews fires cur _ hc fun _ hb ↦
      ((fireDemandHeuristicWithCuts_spec crews fires U_pool yRef heurSteps).1 _ hb).2.1).1,
      (pickBetterPrimal_spec crews fires cur _ hc fun _ hb ↦
      ((fireDemandHeuristicWithCuts_spec crews fires U_pool yRef heurSteps).1 _ hb).2.1).2.1⟩
  · exact ⟨hc, fun a ha ↦ ⟨a, ha, le_rfl⟩⟩

private noncomputable def mkChildNode [Fintype G]
    {U_pool : Finset (RobustCut G J)} (node : BpcNode crews fires U_pool)
    (sol : Step1CutSol crews fires node.B (fun _ _ ↦ J) U_pool
      node.uInit node.pInit node.qInit)
    (c : BranchConstraint G T J) : BpcNode crews fires U_pool where
  B := c :: node.B
  pInit := filterCrewCols crews (c :: node.B) sol.P'
  qInit := filterFireCols fires (c :: node.B) sol.Q'
  uInit := posDualCuts sol.U sol.α
  P_adm _ _ hp := (mem_filterCrewCols.mp hp).2
  Q_adm _ _ hq := (mem_filterFireCols.mp hq).2
  U_sub _ hu := sol.U_sub (mem_posDualCuts.mp hu).1

private noncomputable def bpcLoop [Fintype G] [DecidableEq G]
    (U_pool : Finset (RobustCut G J)) (ε : ℝ) (hε : 0 < ε) (useH : Bool) (heurSteps : ℕ) :
    ℕ → List (BpcNode crews fires U_pool) → Option (PrimalSolution crews fires) → ℕ →
      Option (PrimalSolution crews fires) × ℕ
  | 0, _, inc, n => (inc, n)
  | _ + 1, [], inc, n => (inc, n)
  | fuel + 1, node :: rest, inc, n => by
    classical
    exact match step1CGAndCuts crews fires node.B (fun _ _ ↦ J) U_pool node.uInit
        node.pInit node.qInit node.U_sub node.P_adm node.Q_adm with
    | none => bpcLoop U_pool ε hε useH heurSteps fuel rest inc (n + 1)
    | some sol =>
      have hLP := ((isCappedNodeCutLPFeasible_def _ _ _ _ _ _ _).mp sol.primal_feas).1
      if _hP : ∃ ub, inc = some ub ∧
          setPartitionObj crews fires ub.1 ub.2 ≤ setPartitionObj crews fires sol.z sol.y then
        bpcLoop U_pool ε hε useH heurSteps fuel rest inc (n + 1)
      else if hZ : (∀ g : G, ∀ t ∈ Icc 1 T, fireDemandVar sol.y g t = 0) ∧
          (∀ j : Fin J, ∀ g : G, ∀ t ∈ Icc 1 T, crewSupplyVar sol.z j g t = 0) then
        let hEx := exists_ip_le_of_zero_variance hLP hZ.1 hZ.2
        bpcLoop U_pool ε hε useH heurSteps fuel rest
          (pickBetterPrimal crews fires inc (some (Classical.choose hEx,
            Classical.choose (Classical.choose_spec hEx)))) (n + 1)
      else
        let ρ_node : G → ℕ → ℝ := fun g t ↦ sol.ρ g t + ε
        have hρ_node : ∀ g : G, ∀ t ∈ Icc 1 T, 0 < ρ_node g t := fun g t ht ↦
          add_pos_of_nonneg_of_pos (sol.dual_ρ_nonneg g t ht) hε
        let r := (selectDualRule crews fires ρ_node hρ_node hLP hZ).1
        let left := mkChildNode crews fires node sol (r, false)
        let right := mkChildNode crews fires node sol (r, true)
        bpcLoop U_pool ε hε useH heurSteps fuel (rest ++ [left, right])
          (bpcOptHeur crews fires U_pool useH heurSteps inc sol.y) (n + 1)
end BpcPriv

/-- Full parameterized branch-and-price-and-cut algorithm over any valid robust-cut pool
`U_pool`, dual-weight perturbation `ε > 0`, optional primal heuristic flag `useHeuristic`, and
primal heuristic step budget `heurSteps`. -/
noncomputable def branchPriceAndCutWithCuts {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (U_pool : Finset (RobustCut G J))
    (ε : ℝ) (hε : 0 < ε) (useHeuristic : Bool) (heurSteps : ℕ) :
    Option (PrimalSolution crews fires) × ℕ :=
  let root : BpcNode crews fires U_pool :=
    { B := []
      pInit := fun _ ↦ ∅
      qInit := fun _ ↦ ∅
      uInit := ∅
      P_adm := fun _ _ h ↦ by cases h
      Q_adm := fun _ _ h ↦ by cases h
      U_sub := empty_subset _ }
  bpcLoop crews fires U_pool ε hε useHeuristic heurSteps
    (2 ^ (2 * J * Fintype.card G * T + 1) - 1) [root] none 0

/-- Exactness and finite node-count bound for `branchPriceAndCutWithCuts`. -/
theorem branchPriceAndCutWithCuts_optimal_and_finite
    {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (U_pool : Finset (RobustCut G J))
    (hValid : IsValidCutPool crews fires U_pool
      (fun u z y ↦ u.eval crews fires z y) (fun u ↦ u.rhs))
    (ε : ℝ) (hε : 0 < ε) (useHeuristic : Bool) (heurSteps : ℕ) :
    let res := branchPriceAndCutWithCuts crews fires U_pool ε hε useHeuristic heurSteps
    res.2 ≤ 2 ^ (2 * J * Fintype.card G * T + 1) - 1 ∧
    ((∃ z y, IsSetPartitionIPFeasible crews fires z y) →
      ∃ z_opt y_opt, res.1 = some (z_opt, y_opt) ∧
        IsSetPartitionIPFeasible crews fires z_opt y_opt ∧
        setPartitionObj crews fires z_opt y_opt = setPartitionIPVal crews fires) ∧
    (res.1 = none ↔ ¬∃ z y, IsSetPartitionIPFeasible crews fires z y) := by
  classical
  let qp := queuePot crews fires (U_pool := U_pool)
  let Inv (q : List (BpcNode crews fires U_pool))
      (out : Option (PrimalSolution crews fires) × ℕ) (n : ℕ) : Prop :=
    out.2 ≤ n + qp q ∧ (∀ a, out.1 = some a → IsSetPartitionIPFeasible crews fires a.1 a.2) ∧
    (∀ z y, IsSetPartitionIPFeasible crews fires z y →
      ∃ a, out.1 = some a ∧ setPartitionObj crews fires a.1 a.2 ≤ setPartitionObj crews fires z y)
  have h1p : ∀ B : List (BranchConstraint G T J), 1 ≤ nodePot (G := G) (T := T) (J := J) B :=
    fun B ↦ by
      dsimp [nodePot]; rw [pow_succ]
      have := Nat.one_le_two_pow (n := (unbranchedRules B).card); omega
  have hInv : ∀ (fuel : ℕ) q inc n, qp q ≤ fuel →
      (∀ a, inc = some a → IsSetPartitionIPFeasible crews fires a.1 a.2) →
      (∀ z y, IsSetPartitionIPFeasible crews fires z y → (∃ a, inc = some a ∧
        setPartitionObj crews fires a.1 a.2 ≤ setPartitionObj crews fires z y) ∨
        (∃ node ∈ q, ∀ c ∈ node.B, SatisfiesBranchConstraint crews fires c z y)) →
      Inv q (bpcLoop crews fires U_pool ε hε useHeuristic heurSteps fuel q inc n) n := by
    intro fuel; induction fuel with
    | zero =>
      intro q inc n hp hi hc; cases q with
      | nil => exact ⟨by simp [bpcLoop, qp, queuePot], hi, fun z y h ↦
          (hc z y h).resolve_right (fun ⟨_, hm, _⟩ ↦ by cases hm)⟩
      | cons node _ =>
        have := h1p node.B; simp only [qp, queuePot, List.map_cons, List.sum_cons] at hp; omega
    | succ fuel ih =>
      intro q inc n hp hi hc; cases q with
      | nil => exact ⟨by simp [bpcLoop, qp, queuePot], hi, fun z y h ↦
          (hc z y h).resolve_right (fun ⟨_, hm, _⟩ ↦ by cases hm)⟩
      | cons node rest =>
        have hStep : ∀ q' (inc' : Option (PrimalSolution crews fires)),
            qp q' + 1 ≤ qp (node :: rest) → (∀ node' ∈ rest, node' ∈ q') →
            (∀ u, inc' = some u → IsSetPartitionIPFeasible crews fires u.1 u.2) →
            (∀ a, inc = some a → ∃ u, inc' = some u ∧
              setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires a.1 a.2) →
            (∀ z y, IsSetPartitionIPFeasible crews fires z y →
              (∀ c ∈ node.B, SatisfiesBranchConstraint crews fires c z y) →
              (∃ u, inc' = some u ∧
                setPartitionObj crews fires u.1 u.2 ≤ setPartitionObj crews fires z y) ∨
              (∃ node' ∈ q', ∀ c ∈ node'.B, SatisfiesBranchConstraint crews fires c z y)) →
            Inv (node :: rest) (bpcLoop crews fires U_pool ε hε useHeuristic heurSteps
              fuel q' inc' (n + 1)) n := fun q' inc' hq hsub h1 h2 h3 ↦ by
          have hr := ih q' inc' (n + 1) (by omega) h1 fun z y hIP ↦ by
            rcases hc z y hIP with ⟨a, ha, hl⟩ | ⟨node', hm, hs⟩
            · obtain ⟨u, hu, hule⟩ := h2 a ha; exact Or.inl ⟨u, hu, hule.trans hl⟩
            · rcases List.mem_cons.mp hm with rfl | hrt
              · exact h3 z y hIP hs
              · exact Or.inr ⟨node', hsub node' hrt, hs⟩
          exact ⟨by omega, hr.2.1, hr.2.2⟩
        have hqR : qp rest + 1 ≤ qp (node :: rest) := by
          have := h1p node.B; simp only [qp, queuePot, List.map_cons, List.sum_cons]; omega
        have hS1 := step1CGAndCuts_none_iff crews fires node.B (fun _ _ ↦ J) U_pool
          node.uInit node.pInit node.qInit node.U_sub node.P_adm node.Q_adm
        dsimp only [bpcLoop]
        rcases hStep1 : step1CGAndCuts crews fires node.B (fun _ _ ↦ J) U_pool
            node.uInit node.pInit node.qInit node.U_sub node.P_adm node.Q_adm with _ | sol
        · dsimp only
          exact hStep rest inc hqR (fun _ h ↦ h) hi (fun a ha ↦ ⟨a, ha, le_rfl⟩)
            fun z y hIP hs ↦ absurd ⟨z, y, isCappedNodeCutLPFeasible_uncapped_of_IP crews fires
              hIP (fun u hu ↦ hValid u hu z y hIP) hs⟩ (hS1.mp hStep1)
        · dsimp only
          have hFeas := (isCappedNodeCutLPFeasible_def _ _ _ _ _ _ _).mp sol.primal_feas
          split_ifs with hPrune hZero
          · obtain ⟨ub, hue, hul⟩ := hPrune
            exact hStep rest inc hqR (fun _ h ↦ h) hi (fun a ha ↦ ⟨a, ha, le_rfl⟩)
              fun z y hIP hs ↦ Or.inl ⟨ub, hue, hul.trans (sol.optimal z y
                (isCappedNodeCutLPFeasible_uncapped_of_IP crews fires hIP
                  (fun u' hu' ↦ hValid u' hu' z y hIP) hs))⟩
          · let hEx := exists_ip_le_of_zero_variance hFeas.1 hZero.1 hZero.2
            let zi := Classical.choose hEx; let yi := Classical.choose (Classical.choose_spec hEx)
            have h0 := Classical.choose_spec (Classical.choose_spec hEx)
            have hp1 := pickBetterPrimal_spec crews fires inc (some (zi, yi)) hi
              (fun b hb ↦ by injection hb with hb'; subst hb'; exact h0.1)
            refine hStep rest _ hqR (fun _ h ↦ h) hp1.1 hp1.2.1 fun z y hIP hs ↦ Or.inl ?_
            obtain ⟨u, hu, hl⟩ := hp1.2.2 (zi, yi) rfl
            exact ⟨u, hu, hl.trans (h0.2.2.2.trans (sol.optimal z y
              (isCappedNodeCutLPFeasible_uncapped_of_IP crews fires hIP
                (fun u' hu' ↦ hValid u' hu' z y hIP) hs)))⟩
          · set ρ_node : G → ℕ → ℝ := fun g t ↦ sol.ρ g t + ε
            have hρ_node : ∀ g : G, ∀ t ∈ Icc 1 T, 0 < ρ_node g t := fun g t ht ↦
              add_pos_of_nonneg_of_pos (sol.dual_ρ_nonneg g t ht) hε
            set rS := selectDualRule crews fires ρ_node hρ_node hFeas.1 hZero
            have hL := unbranchedRules_card_lt_of_triggers hFeas.1 hFeas.2.2.1 rS.2.1 false
            have hR := unbranchedRules_card_lt_of_triggers hFeas.1 hFeas.2.2.1 rS.2.1 true
            have hpe : nodePot (G := G) (T := T) (J := J) ((rS.1, false) :: node.B) +
                nodePot (G := G) (T := T) (J := J) ((rS.1, true) :: node.B) + 1 =
                nodePot (G := G) (T := T) (J := J) node.B := by
              dsimp [nodePot]; set u := (unbranchedRules ((rS.1, false) :: node.B)).card
              rw [show (unbranchedRules ((rS.1, true) :: node.B)).card = u by omega,
                show (unbranchedRules node.B).card = u + 1 by omega,
                pow_succ (2 : ℕ) (u + 1), pow_succ]
              have := Nat.one_le_two_pow (n := u); omega
            have hqa : qp (rest ++ [mkChildNode crews fires node sol (rS.1, false),
                mkChildNode crews fires node sol (rS.1, true)]) + 1 ≤ qp (node :: rest) := by
              simp only [qp, queuePot, mkChildNode, List.map_append, List.sum_append,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
              exact Nat.le_of_eq (by omega)
            have hh := bpcOptHeur_spec crews fires U_pool useHeuristic heurSteps inc hi sol.y
            refine hStep _ _ hqa (fun _ h ↦ List.mem_append_left _ h) hh.1 hh.2
              fun z y hIP hsB ↦ Or.inr ?_
            rcases satisfiesBranchConstraint_false_or_true_of_IP hIP rS.1 with hLc | hRc
            · exact ⟨mkChildNode crews fires node sol (rS.1, false), by simp,
                List.forall_mem_cons.mpr ⟨hLc, hsB⟩⟩
            · exact ⟨mkChildNode crews fires node sol (rS.1, true), by simp,
                List.forall_mem_cons.mpr ⟨hRc, hsB⟩⟩
  let root : BpcNode crews fires U_pool :=
    { B := []
      pInit := fun _ ↦ ∅
      qInit := fun _ ↦ ∅
      uInit := ∅
      P_adm := fun _ _ h ↦ by cases h
      Q_adm := fun _ _ h ↦ by cases h
      U_sub := empty_subset _ }
  have hrp : qp [root] = 2 ^ (2 * J * Fintype.card G * T + 1) - 1 := by
    simp [qp, queuePot, nodePot, unbranchedRules_nil_card, root]
  have hm := hInv (2 ^ (2 * J * Fintype.card G * T + 1) - 1) [root] none 0 hrp.le
    (fun _ h ↦ by cases h) (fun _ _ _ ↦ Or.inr ⟨root, by simp, fun _ h ↦ by cases h⟩)
  refine ⟨by dsimp [branchPriceAndCutWithCuts]; linarith [hm.1, hrp], fun ⟨z₀, y₀, h₀⟩ ↦ ?_,
    ⟨fun hnone ⟨z, y, hIP⟩ ↦ ?_, fun hinf ↦ ?_⟩⟩
  · obtain ⟨a, ha, _⟩ := hm.2.2 z₀ y₀ h₀; have haIP := hm.2.1 a ha
    refine ⟨a.1, a.2, ha, haIP, le_antisymm ?_ (setPartitionIPVal_le_of_feasible haIP)⟩
    rw [setPartitionIPVal_def]; refine le_csInf ⟨_, z₀, y₀, h₀, rfl⟩ ?_
    rintro v ⟨z', y', h', hv⟩; obtain ⟨a', ha', hl'⟩ := hm.2.2 z' y' h'
    rw [ha] at ha'; injection ha' with ha''; subst ha''; exact hv ▸ hl'
  · obtain ⟨a, ha, _⟩ := hm.2.2 z y hIP
    change (bpcLoop _ _ _ _ _ _ _ _ _ _ _).1 = none at hnone; rw [hnone] at ha; cases ha
  · cases hres : (branchPriceAndCutWithCuts crews fires U_pool ε hε useHeuristic heurSteps).1 with
    | none => rfl | some a => exact absurd ⟨a.1, a.2, hm.2.1 a hres⟩ hinf

/-- Canonical `branchPriceAndCut` specialization over `gubCutPool T J`, `ε = 1`, and `J`
heuristic steps. -/
noncomputable def branchPriceAndCut {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    Option (PrimalSolution crews fires) :=
  (branchPriceAndCutWithCuts crews fires (gubCutPool T J) 1 zero_lt_one true J).1

/-- Node iteration count of `branchPriceAndCut crews fires`. -/
noncomputable def branchPriceAndCutSteps {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℕ :=
  (branchPriceAndCutWithCuts crews fires (gubCutPool T J) 1 zero_lt_one true J).2

/-- Exactness and finite termination of `branchPriceAndCut` on any finite instance. -/
theorem branchPriceAndCut_optimal_and_finite {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    branchPriceAndCutSteps crews fires ≤ 2 ^ (2 * J * Fintype.card G * T + 1) - 1 ∧
    ((∃ z y, IsSetPartitionIPFeasible crews fires z y) →
      ∃ z_opt y_opt, branchPriceAndCut crews fires = some (z_opt, y_opt) ∧
        IsSetPartitionIPFeasible crews fires z_opt y_opt ∧
        setPartitionObj crews fires z_opt y_opt = setPartitionIPVal crews fires) ∧
    (branchPriceAndCut crews fires = none ↔ ¬∃ z y, IsSetPartitionIPFeasible crews fires z y) :=
  branchPriceAndCutWithCuts_optimal_and_finite crews fires (gubCutPool T J)
    (fun u hu z y hIP ↦ (gubCutPool_time_and_valid crews fires u hu).2 z y hIP)
    1 zero_lt_one true J

/-! ### 3. Nonlinear-Cost Fractional-Root Benchmark (`main.tex:651, 730`) -/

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

/-- Non-degenerate nonlinear-cost wildfire benchmark (`T = 2, J = 2`, satisfying `T < φ + γ`) in
which the root LP relaxation attains `setPartitionLPVal = 50` via a 50–50 fractional split between
a `0`-crew plan and a `2`-crew plan (`fireDemandVar = 1 > 0`), maximum-variance branching
eliminates the fractional solution from both children, `setPartitionIPVal = 80 > 50`, and
`branchPriceAndCut` terminates with an exact optimal integer solution of cost `80`. -/
theorem exists_nonlinear_fractional_root_benchmark :
    ∃ (crews : Fin 2 → CrewSpec 2 (Fin 1)) (fires : Fin 1 → FireSpec 2 2)
      (z_lp : ∀ j : Fin 2, CrewRoute (crews j) → ℝ) (y_lp : ∀ g : Fin 1, FirePlan (fires g) → ℝ),
      (∀ j : Fin 2, 2 < (crews j).restFreq + (crews j).restDur) ∧
      IsSetPartitionLPFeasible crews fires z_lp y_lp ∧
      setPartitionObj crews fires z_lp y_lp = 50 ∧ setPartitionLPVal crews fires = 50 ∧
      fireDemandVar y_lp 0 1 = 1 ∧ ¬FireDemandDisjunction fires y_lp 0 1 1 ∧
      setPartitionIPVal crews fires = 80 ∧ ∃ z_opt y_opt,
      branchPriceAndCut crews fires = some (z_opt, y_opt) ∧
      IsSetPartitionIPFeasible crews fires z_opt y_opt ∧
      setPartitionObj crews fires z_opt y_opt = 80 := by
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
  have hvar : fireDemandVar y_lp 0 1 = 1 := by
    rw [fireDemandVar_def, hsy (fun q ↦ (fireDemand q 1 : ℝ) ^ 2),
      hsy (fun q ↦ (fireDemand q 1 : ℝ)), hq0_1, hq2_1]; norm_num
  have hnodisj : ¬FireDemandDisjunction fires y_lp 0 1 1 := by
    rw [fireDemandDisjunction_iff, fireBranchSum_def,
      hsy (fun q ↦ if 1 < fireDemand q 1 then (1 : ℝ) else 0), hq0_1, hq2_1]; norm_num
  obtain ⟨z_opt, y_opt, hbpc, hopt_ip, hopt_val⟩ :=
    (branchPriceAndCut_optimal_and_finite benchCrews fires).2.1 ⟨z_lp, y_ip, hIP_yip⟩
  exact ⟨benchCrews, fires, z_lp, y_lp, fun j ↦ by fin_cases j <;> simp [benchCrews],
    hLP_ylp, hobj_lp, hlp_val, hvar, hnodisj, hip_val, z_opt, y_opt, hbpc, hopt_ip,
    hopt_val.trans hip_val⟩

end Papers.arxiv_2605_04510
