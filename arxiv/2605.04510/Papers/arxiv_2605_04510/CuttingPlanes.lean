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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2605_04510.SetPartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valid Inequalities, Robust Pricing Cuts, and Augmented GUB Cover Cuts

This module formalizes the induced `0`-`1` knapsack inequality, robust cutting-plane Lagrangian
pricing decomposition, generalized-upper-bound (GUB) cover cuts, the `10`-crew `2`-fire GUB cover
separation witness, and augmented GUB (A-GUB) cuts for the two-sided set-partitioning wildfire
suppression formulation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.knapsack_valid`
- `Papers.arxiv_2605_04510.knapsack_valid_of_lpFeasible`
- `Papers.arxiv_2605_04510.RobustCut`, `Papers.arxiv_2605_04510.agubBudgetSet`
- `Papers.arxiv_2605_04510.robustCut_fire_pricing_cost_identity`
- `Papers.arxiv_2605_04510.robustCut_crew_pricing_cost_identity`
- `Papers.arxiv_2605_04510.robustCut_pricing_cost_identity`
- `Papers.arxiv_2605_04510.agubCover_valid_ip`, `Papers.arxiv_2605_04510.agubCover_isRobust`
- `Papers.arxiv_2605_04510.agubCover_valid_of_ipFeasible`
- `Papers.arxiv_2605_04510.agubCover_valid_convexHull`
- `Papers.arxiv_2605_04510.gubCover_valid_ip`, `Papers.arxiv_2605_04510.gubCover_isRobust`
- `Papers.arxiv_2605_04510.gubCover_valid_of_ipFeasible`
- `Papers.arxiv_2605_04510.gubCover_valid_convexHull`
- `Papers.arxiv_2605_04510.gubExampleCrews`, `Papers.arxiv_2605_04510.gubExampleFires`
- `Papers.arxiv_2605_04510.gubExampleZ`, `Papers.arxiv_2605_04510.gubExampleY`
- `Papers.arxiv_2605_04510.gubExampleTargets`
- `Papers.arxiv_2605_04510.gubExample_violates_gubCover`

## Source correspondence

Corresponds to Section 5.2 (Equation (6), Proposition 2, Equation (7), Theorem 1, Equation (8),
the `10`-crew `2`-fire GUB cover example, Theorem 2, and Equation (9)) and Electronic Companion
Appendices B.3, B.4, and B.6 (EC.2.3, EC.2.4, and EC.2.6: Proof of Proposition 2, Proof of
Theorem 1, and Proof of Theorem 2) of `main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

In the proof of Theorem 1 (`main.tex:1461`), defining `γ_{ugjd} = 1`
for `g ∈ G_u, d = 0` would sum to `|G_u|` instead of `1` when crew `j` is idle across `G_u`
(and `|G_u| - 1` instead of `0` when working on a fire in `G_u`). Both `agubCover_isRobust`
(under `[Nonempty G]`) and `gubCover_isRobust` normalize these coefficients via
`γ g j 0 = 1 / |G_u|` and `γ g j 1 = 1 / |G_u| - 1` for `g ∈ G_u` when `G_u.Nonempty`, and
`γ g₀ j 0 = γ g₀ j 1 = 1` on an arbitrary `g₀ ∈ G` when `G_u = ∅`, recovering the exact idle
indicator `1[∑_{g ∈ G_u} A_{pgt} = 0]`.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Knapsack Valid Inequality and Robust Cut Pricing Decomposition -/

section KnapsackAndRobust

variable {T J : ℕ} {G : Type*}

/-- Induced `0`-`1` knapsack valid inequality at period `t`: total fire demand plus idle crew
weight across all crews is at most the crew budget `J`. -/
theorem knapsack_valid [Fintype G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (t : ℕ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hlink : ∀ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q ≤
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) :
    (∑ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) +
      (∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (if ∑ g : G, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤ (J : ℝ) := by
  classical
  have hfire : (∑ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) ≤
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), (∑ g : G, (crewAssign p g t : ℝ)) * z j p := by
    refine (Finset.sum_le_sum fun g _ ↦ hlink g).trans_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hidle : ∀ (j : Fin J) (p : CrewRoute (crews j)),
      (∑ g : G, (crewAssign p g t : ℝ)) * z j p +
        (if ∑ g : G, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p = z j p := fun j p ↦ by
    rcases sum_crewAssign_mem_zero_one p t with h0 | h1
    · have h0r : (∑ g : G, (crewAssign p g t : ℝ)) = 0 := by exact_mod_cast h0
      simp [h0, h0r]
    · have h1r : (∑ g : G, (crewAssign p g t : ℝ)) = 1 := by exact_mod_cast h1
      simp [h1, h1r]
  calc (∑ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) +
        (∑ j : Fin J, ∑ p : CrewRoute (crews j),
          (if ∑ g : G, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p)
      ≤ ∑ j : Fin J, ∑ p : CrewRoute (crews j), ((∑ g : G, (crewAssign p g t : ℝ)) * z j p +
          (if ∑ g : G, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) := by
        refine (add_le_add hfire le_rfl).trans_eq ?_; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm
    _ = (J : ℝ) := by simp_rw [hidle, hz_sum]; simp

/-- Induced `0`-`1` knapsack inequality at `1 ≤ t ≤ T` for `IsSetPartitionLPFeasible`. -/
theorem knapsack_valid_of_lpFeasible [Fintype G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hLP : IsSetPartitionLPFeasible crews fires z y) :
    (∑ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) +
      (∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (if ∑ g : G, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤ (J : ℝ) := by
  rcases (isSetPartitionLPFeasible_def crews fires z y).mp hLP with ⟨_, hz_sum, hlink, _, _⟩
  exact knapsack_valid crews fires t z y hz_sum fun g ↦ hlink g t ht1 ht2

/-- Robust cutting plane on the two-sided set-partitioning master problem. -/
@[ext]
structure RobustCut (G : Type*) (J : ℕ) where
  /-- Period `t_u` at which the inequality is evaluated. -/
  time : ℕ
  /-- Coefficients `δ_{u, g, d}` on fire demand indicator `1[B_{q, t_u} = d]`. -/
  fireCoeff : G → ℕ → ℝ
  /-- Coefficients `γ_{u, g, j, d}` on crew assignment indicator `1[A_{p, g, t_u} = d]`. -/
  crewCoeff : G → Fin J → ℕ → ℝ
  /-- Right-hand side `R_u`. -/
  rhs : ℝ

/-- Fire-plan left-hand-side contribution of a `RobustCut` for fire `g` and plan `q`. -/
noncomputable def RobustCut.fireTerm {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    (cut : RobustCut G J) (g : G) (q : FirePlan spec) : ℝ :=
  ∑ d ∈ Finset.range (J + 1),
    (if fireDemand q cut.time = d then (1 : ℝ) else 0) * cut.fireCoeff g d

/-- Definitional expansion of `RobustCut.fireTerm`. -/
theorem RobustCut.fireTerm_def {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    (cut : RobustCut G J) (g : G) (q : FirePlan spec) : cut.fireTerm g q =
      ∑ d ∈ Finset.range (J + 1),
        (if fireDemand q cut.time = d then (1 : ℝ) else 0) * cut.fireCoeff g d := by rfl

/-- Crew-route left-hand-side contribution of a `RobustCut` for crew `j` and route `p`. -/
noncomputable def RobustCut.crewTerm {T J : ℕ} {G : Type*} [Fintype G] {spec : CrewSpec T G}
    (cut : RobustCut G J) (j : Fin J) (p : CrewRoute spec) : ℝ :=
  ∑ g : G, ∑ d ∈ Finset.range 2,
    cut.crewCoeff g j d * (if crewAssign p g cut.time = d then (1 : ℝ) else 0)

/-- Definitional expansion of `RobustCut.crewTerm`. -/
theorem RobustCut.crewTerm_def {T J : ℕ} {G : Type*} [Fintype G] {spec : CrewSpec T G}
    (cut : RobustCut G J) (j : Fin J) (p : CrewRoute spec) : cut.crewTerm j p =
      ∑ g : G, ∑ d ∈ Finset.range 2,
        cut.crewCoeff g j d * (if crewAssign p g cut.time = d then (1 : ℝ) else 0) := by rfl

/-- Left-hand-side evaluation of a `RobustCut` on route/plan weights `(z, y)`. -/
noncomputable def RobustCut.eval {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (cut : RobustCut G J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : ℝ :=
  (∑ g : G, ∑ q : FirePlan (fires g), cut.fireTerm g q * y g q) +
    (∑ j : Fin J, ∑ p : CrewRoute (crews j), cut.crewTerm j p * z j p)

/-- Definitional expansion of `RobustCut.eval`. -/
theorem RobustCut.eval_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (cut : RobustCut G J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    cut.eval crews fires z y = (∑ g : G, ∑ q : FirePlan (fires g), cut.fireTerm g q * y g q) +
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), cut.crewTerm j p * z j p) := by rfl

/-- Evaluating a demand-indicator sum over `{0, ..., J}` selects `f n` when `n ≤ J`. -/
theorem sum_range_ite_eq {J n : ℕ} (hn : n ≤ J) (f : ℕ → ℝ) :
    (∑ d ∈ Finset.range (J + 1), (if n = d then (1 : ℝ) else 0) * f d) = f n := by
  have hmem : n ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  rw [Finset.sum_eq_single n]; · simp
  · intro d _ hd; simp [Ne.symm hd]
  · intro h; exact absurd hmem h

/-- Simplifies `cut.fireTerm g q` to `cut.fireCoeff g (fireDemand q cut.time)`. -/
theorem robustCut_fireTerm_eq {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    (cut : RobustCut G J) (g : G) (q : FirePlan spec) :
    cut.fireTerm g q = cut.fireCoeff g (fireDemand q cut.time) := by
  rw [RobustCut.fireTerm_def]; exact sum_range_ite_eq (fireDemand_le q cut.time) (cut.fireCoeff g)

/-- Expands `cut.crewTerm j p` into baseline `0`-terms plus active-assignment increments. -/
theorem robustCut_crewTerm_eq {T J : ℕ} {G : Type*} [Fintype G] {spec : CrewSpec T G}
    (cut : RobustCut G J) (j : Fin J) (p : CrewRoute spec) :
    cut.crewTerm j p = (∑ g : G, cut.crewCoeff g j 0) +
      ∑ g : G, (cut.crewCoeff g j 1 - cut.crewCoeff g j 0) * (crewAssign p g cut.time : ℝ) := by
  rw [RobustCut.crewTerm_def]
  have hterm : ∀ g : G, (∑ d ∈ Finset.range 2,
      cut.crewCoeff g j d * (if crewAssign p g cut.time = d then (1 : ℝ) else 0)) =
      cut.crewCoeff g j 0 +
        (cut.crewCoeff g j 1 - cut.crewCoeff g j 0) * (crewAssign p g cut.time : ℝ) := fun g ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rcases crewAssign_mem_zero_one p g cut.time with h0 | h1
    · simp [h0]
    · rw [h1]; norm_num
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Every walk in `fireDigraph spec` has an arrow departing at each intermediate timestamp. -/
theorem fireWalk_exists_arrow_at_time {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (w : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂)
    {t : ℕ} (ht1 : n₁.time ≤ t) (ht2 : t < n₂.time) : ∃ a ∈ w.arrows, a.1.time = t := by
  induction w with
  | nil => omega
  | @cons y z p e ih =>
    have hyz : z.time = y.time + 1 := e.down.1; rw [ArrowWalk.arrows_cons]
    rcases eq_or_lt_of_le (show t ≤ y.time by omega) with hty | hlt
    · exact ⟨⟨y, z, e⟩, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), by dsimp; omega⟩
    · obtain ⟨a, ha, hat⟩ := ih hlt; exact ⟨a, List.mem_append.mpr (Or.inl ha), hat⟩

private theorem dite_cond_true {α : Type*} {P : Prop} [Decidable P] (h : P)
    (t : P → α) (e : ¬P → α) : dite P t e = t h := by split_ifs; rfl

private theorem dite_cond_false {α : Type*} {P : Prop} [Decidable P] (h : ¬P)
    (t : P → α) (e : ¬P → α) : dite P t e = e h := by split_ifs; rfl

private theorem list_sum_map_eq_of_unique {α : Type*} (l : List α) (hnodup : l.Nodup)
    (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (huniq : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b) :
    (l.map (fun a ↦ if p a then f a else 0)).sum =
      if h : ∃ a ∈ l, p a then f h.choose else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup; rw [List.map_cons, List.sum_cons, ih hnodup.2
      (fun a ha b hb ↦ huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    by_cases hx : p x
    · have hnot : ¬∃ a ∈ xs, p a := fun ⟨a, ha, hpa⟩ ↦
        hnodup.1 ((huniq x List.mem_cons_self a (List.mem_cons_of_mem _ ha) hx hpa) ▸ ha)
      have hex : ∃ a ∈ x :: xs, p a := ⟨x, List.mem_cons_self, hx⟩
      rw [dite_cond_false hnot, dite_cond_true hex,
        ite_eq_left_iff.mpr (fun h ↦ absurd hx h), add_zero]
      exact congrArg f
        (huniq x List.mem_cons_self hex.choose hex.choose_spec.1 hx hex.choose_spec.2)
    · have hequiv : (∃ a ∈ x :: xs, p a) ↔ (∃ a ∈ xs, p a) := by simp [hx]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), zero_add]
      by_cases hxs : ∃ a ∈ xs, p a
      · have hex : ∃ a ∈ x :: xs, p a := hequiv.mpr hxs
        rw [dite_cond_true hxs, dite_cond_true hex]
        exact congrArg f (huniq hxs.choose (List.mem_cons_of_mem _ hxs.choose_spec.1)
          hex.choose hex.choose_spec.1 hxs.choose_spec.2 hex.choose_spec.2)
      · rw [dite_cond_false hxs, dite_cond_false (mt hequiv.mp hxs)]

private theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a ↦ f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_finset_sum {α β : Type*} (l : List α) (s : Finset β)
    (f : α → β → ℝ) :
    (l.map (fun a ↦ ∑ b ∈ s, f a b)).sum = ∑ b ∈ s, (l.map (fun a ↦ f a b)).sum := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hb ih => simp_rw [Finset.sum_insert hb, list_sum_map_add, ih]

/-- Fire subproblem Lagrangian pricing decomposition into arc-level cost adjustments. -/
theorem robustCut_fire_pricing_cost_identity {U : Type*} (sU : Finset U) (cut : U → RobustCut G J)
    (htime : ∀ u ∈ sU, 1 ≤ (cut u).time ∧ (cut u).time ≤ T) (α : U → ℝ) (g : G)
    {spec : FireSpec T J} (q : FirePlan spec) :
    firePlanCost q + ∑ u ∈ sU, α u * (cut u).fireTerm g q =
      (q.walk.arrows.map (fun a ↦ fireArcCost a.2.2.down +
        ∑ u ∈ sU, if (cut u).time = a.1.time then
          α u * (cut u).fireCoeff g (fireArcReqCrews a.2.2.down) else 0)).sum := by
  classical
  rw [firePlanCost_def, list_sum_map_add, list_sum_map_finset_sum]
  congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [robustCut_fireTerm_eq]
  have huniq : ∀ a ∈ q.walk.arrows, ∀ b ∈ q.walk.arrows,
      (cut u).time = a.1.time → (cut u).time = b.1.time → a = b := fun a ha b hb hta htb ↦
    fireWalk_arrows_unique_time q.walk ha hb (hta.symm.trans htb)
  rw [list_sum_map_eq_of_unique q.walk.arrows (fireWalk_arrows_nodup q.walk)
    (fun a ↦ (cut u).time = a.1.time)
    (fun a ↦ α u * (cut u).fireCoeff g (fireArcReqCrews a.2.2.down)) huniq]
  have hex : ∃ a ∈ q.walk.arrows, (cut u).time = a.1.time := by
    obtain ⟨a, ha, hat⟩ := fireWalk_exists_arrow_at_time q.walk
      (by simpa [FireNode.time_start] using (htime u hu).1)
      (by rw [q.target_time]; exact Nat.lt_succ_of_le (htime u hu).2)
    exact ⟨a, ha, hat.symm⟩
  rw [dite_cond_true hex, ← fireDemand_eq_of_mem_arrows q hex.choose_spec.1 hex.choose_spec.2.symm]

/-- Crew subproblem Lagrangian pricing decomposition into working-arc cost adjustments. -/
theorem robustCut_crew_pricing_cost_identity [Fintype G] {U : Type*} (sU : Finset U)
    (cut : U → RobustCut G J) (α : U → ℝ) (j : Fin J) {spec : CrewSpec T G}
    (p : CrewRoute spec) :
    crewRouteCost p + ∑ u ∈ sU, α u * (cut u).crewTerm j p =
      (p.walk.arrows.map (fun a ↦ crewArcCost spec a.2.2.down +
        ∑ u ∈ sU, ∑ g : G, @ite ℝ (IsCrewWorkingArc spec a.1 a.2.1 g (cut u).time)
          (Classical.propDecidable _)
          (α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0)) 0)).sum +
        ∑ u ∈ sU, α u * ∑ g : G, (cut u).crewCoeff g j 0 := by
  classical
  rw [crewRouteCost_def, list_sum_map_add, list_sum_map_finset_sum]
  have hswap : (∑ u ∈ sU, (p.walk.arrows.map (fun a ↦ ∑ g : G,
      if IsCrewWorkingArc spec a.1 a.2.1 g (cut u).time then
        α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0) else 0)).sum) +
      ∑ u ∈ sU, α u * ∑ g : G, (cut u).crewCoeff g j 0 =
      ∑ u ∈ sU, α u * (cut u).crewTerm j p := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [robustCut_crewTerm_eq, mul_add, add_comm]
    congr 1; rw [list_sum_map_finset_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have huniq : ∀ a ∈ p.walk.arrows, ∀ b ∈ p.walk.arrows,
        IsCrewWorkingArc spec a.1 a.2.1 g (cut u).time →
        IsCrewWorkingArc spec b.1 b.2.1 g (cut u).time → a = b := fun a ha b hb hwa hwb ↦
      crewWalk_arrows_unique_time p.walk ha hb
        ((isCrewWorkingArc_iff.mp hwa).2.2.trans (isCrewWorkingArc_iff.mp hwb).2.2.symm)
    rw [list_sum_map_eq_of_unique p.walk.arrows (crewWalk_arrows_nodup p.walk)
      (fun a ↦ IsCrewWorkingArc spec a.1 a.2.1 g (cut u).time)
      (fun _ ↦ α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0)) huniq]
    split_ifs with hex
    · rw [crewAssign_eq_one_iff.mpr hex]; ring
    · rw [crewAssign_eq_zero_iff.mpr hex]; ring
  have hcongr : (∑ u ∈ sU, (p.walk.arrows.map (fun a ↦ ∑ g : G,
      @ite ℝ (IsCrewWorkingArc spec a.1 a.2.1 g (cut u).time) (Classical.propDecidable _)
        (α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0)) 0)).sum) =
      (∑ u ∈ sU, (p.walk.arrows.map (fun a ↦ ∑ g : G,
      if IsCrewWorkingArc spec a.1 a.2.1 g (cut u).time then
        α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0) else 0)).sum) :=
    Finset.sum_congr rfl fun _ _ ↦ congrArg List.sum (List.map_congr_left fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl)
  rw [hcongr]; linarith

/-- Global Lagrangian pricing decomposition for robust cuts across all fires and crews. -/
theorem robustCut_pricing_cost_identity [Fintype G] {U : Type*} (sU : Finset U)
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (cut : U → RobustCut G J)
    (htime : ∀ u ∈ sU, 1 ≤ (cut u).time ∧ (cut u).time ≤ T) (α : U → ℝ)
    (p : ∀ j : Fin J, CrewRoute (crews j)) (q : ∀ g : G, FirePlan (fires g)) :
    (∑ g : G, firePlanCost (q g)) + (∑ j : Fin J, crewRouteCost (p j)) +
      ∑ u ∈ sU, α u *
        ((∑ g : G, (cut u).fireTerm g (q g)) + (∑ j : Fin J, (cut u).crewTerm j (p j))) =
      (∑ g : G, ((q g).walk.arrows.map (fun a ↦ fireArcCost a.2.2.down +
        ∑ u ∈ sU, if (cut u).time = a.1.time then
          α u * (cut u).fireCoeff g (fireArcReqCrews a.2.2.down) else 0)).sum) +
      (∑ j : Fin J, ((p j).walk.arrows.map (fun a ↦ crewArcCost (crews j) a.2.2.down +
        ∑ u ∈ sU, ∑ g : G, @ite ℝ (IsCrewWorkingArc (crews j) a.1 a.2.1 g (cut u).time)
          (Classical.propDecidable _)
          (α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0)) 0)).sum) +
      ∑ u ∈ sU, α u * ∑ g : G, ∑ j : Fin J, (cut u).crewCoeff g j 0 := by
  have hfire : (∑ g : G, firePlanCost (q g)) + ∑ u ∈ sU, α u * ∑ g : G, (cut u).fireTerm g (q g) =
      ∑ g : G, ((q g).walk.arrows.map (fun a ↦ fireArcCost a.2.2.down +
        ∑ u ∈ sU, if (cut u).time = a.1.time then
          α u * (cut u).fireCoeff g (fireArcReqCrews a.2.2.down) else 0)).sum := by
    have h1 : (∑ u ∈ sU, α u * ∑ g : G, (cut u).fireTerm g (q g)) =
        ∑ g : G, ∑ u ∈ sU, α u * (cut u).fireTerm g (q g) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦
      robustCut_fire_pricing_cost_identity sU cut htime α g (q g)
  have hcrew : (∑ j : Fin J, crewRouteCost (p j)) +
        ∑ u ∈ sU, α u * ∑ j : Fin J, (cut u).crewTerm j (p j) =
      (∑ j : Fin J, ((p j).walk.arrows.map (fun a ↦ crewArcCost (crews j) a.2.2.down +
        ∑ u ∈ sU, ∑ g : G, @ite ℝ (IsCrewWorkingArc (crews j) a.1 a.2.1 g (cut u).time)
          (Classical.propDecidable _)
          (α u * ((cut u).crewCoeff g j 1 - (cut u).crewCoeff g j 0)) 0)).sum) +
        ∑ u ∈ sU, α u * ∑ g : G, ∑ j : Fin J, (cut u).crewCoeff g j 0 := by
    have h1 : (∑ u ∈ sU, α u * ∑ j : Fin J, (cut u).crewTerm j (p j)) =
        ∑ j : Fin J, ∑ u ∈ sU, α u * (cut u).crewTerm j (p j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have h2 : (∑ j : Fin J, ∑ u ∈ sU, α u * ∑ g : G, (cut u).crewCoeff g j 0) =
        ∑ u ∈ sU, α u * ∑ g : G, ∑ j : Fin J, (cut u).crewCoeff g j 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [← Finset.mul_sum]; exact congrArg (α u * ·) Finset.sum_comm
    rw [h1, ← Finset.sum_add_distrib]
    simp_rw [robustCut_crew_pricing_cost_identity sU cut α _ (p _), Finset.sum_add_distrib, h2]
  have hsplit : ∑ u ∈ sU, α u *
      ((∑ g : G, (cut u).fireTerm g (q g)) + (∑ j : Fin J, (cut u).crewTerm j (p j))) =
      (∑ u ∈ sU, α u * ∑ g : G, (cut u).fireTerm g (q g)) +
        (∑ u ∈ sU, α u * ∑ j : Fin J, (cut u).crewTerm j (p j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  linarith
end KnapsackAndRobust

/-! ### 2. Augmented GUB Cuts and GUB Cover Cuts -/

section GubAndAgubCuts
variable {T J : ℕ} {G : Type*}

private theorem convexHull_le_of_isLinearMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : IsLinearMap ℝ f) (b : ℝ) {S : Set E}
    (hS : ∀ x ∈ S, f x ≤ b) {x : E} (hx : x ∈ convexHull ℝ S) : f x ≤ b :=
  mem_convexHull_iff.mp hx {w | f w ≤ b} (fun u hu ↦ hS u hu) (convex_halfSpace_le hf b)

private theorem convexHull_prod_sum_le
    {I₁ I₂ : Type*} {P : I₁ → Type*} {Q : I₂ → Type*} [∀ j, Fintype (P j)] [∀ g, Fintype (Q g)]
    (s₁ : Finset I₁) (s₂ : Finset I₂) (s₃ : Finset ℕ) (a : ∀ j, P j → ℝ) (b : ∀ g, Q g → ℕ → ℝ)
    (rhs : ℝ) {S : Set ((∀ j, P j → ℝ) × (∀ g, Q g → ℝ))}
    (hS : ∀ x ∈ S, (∑ g ∈ s₂, ∑ q : Q g, ∑ d ∈ s₃, b g q d * x.2 g q) +
      (∑ j ∈ s₁, ∑ p : P j, a j p * x.1 j p) ≤ rhs)
    {z : ∀ j, P j → ℝ} {y : ∀ g, Q g → ℝ} (hmem : (z, y) ∈ convexHull ℝ S) :
    (∑ g ∈ s₂, ∑ q : Q g, ∑ d ∈ s₃, b g q d * y g q) +
      (∑ j ∈ s₁, ∑ p : P j, a j p * z j p) ≤ rhs := by
  have hlin : IsLinearMap ℝ (fun x : (∀ j, P j → ℝ) × (∀ g, Q g → ℝ) ↦
      (∑ g ∈ s₂, ∑ q : Q g, ∑ d ∈ s₃, b g q d * x.2 g q) +
        (∑ j ∈ s₁, ∑ p : P j, a j p * x.1 j p)) := by
    refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
    · have hfst (j : I₁) (p : P j) : (u + v).1 j p = u.1 j p + v.1 j p := rfl
      have hsnd (g : I₂) (q : Q g) : (u + v).2 g q = u.2 g q + v.2 g q := rfl
      simp_rw [hfst, hsnd, mul_add, Finset.sum_add_distrib]; ring
    · have hfst (j : I₁) (p : P j) : (c • u).1 j p = c * u.1 j p := rfl
      have hsnd (g : I₂) (q : Q g) : (c • u).2 g q = c * u.2 g q := rfl
      change _ = c * _; simp_rw [hfst, hsnd, mul_left_comm _ c, ← Finset.mul_sum, mul_add]
  have hres := convexHull_le_of_isLinearMap hlin rhs hS hmem
  exact hres

/-- Budget-feasible target demand pairs `ℋ` for augmented GUB (A-GUB) cuts. -/
def agubBudgetSet [DecidableEq G] (J : ℕ) (G_u : Finset G) (J_u : Finset (Fin J)) :
    Finset (Finset (G × ℕ)) :=
  (G_u ×ˢ Finset.range (J + 1)).powerset.filter fun S ↦
    (∑ x ∈ S, x.2) + J_u.card ≤ J ∧ ∀ g ∈ G_u, (S.filter (fun x ↦ x.1 = g)).card ≤ 1

/-- Definitional characterization of `agubBudgetSet`. -/
theorem agubBudgetSet_def [DecidableEq G] (J : ℕ) (G_u : Finset G) (J_u : Finset (Fin J)) :
    agubBudgetSet J G_u J_u = (G_u ×ˢ Finset.range (J + 1)).powerset.filter fun S ↦
      (∑ x ∈ S, x.2) + J_u.card ≤ J ∧ ∀ g ∈ G_u, (S.filter (fun x ↦ x.1 = g)).card ≤ 1 := by rfl

/-- Membership characterization for the A-GUB budget set `agubBudgetSet J G_u J_u`. -/
@[grind =]
theorem mem_agubBudgetSet [DecidableEq G] {J : ℕ} {G_u : Finset G} {J_u : Finset (Fin J)}
    {S : Finset (G × ℕ)} : S ∈ agubBudgetSet J G_u J_u ↔ S ⊆ G_u ×ˢ Finset.range (J + 1) ∧
      (∑ x ∈ S, x.2) + J_u.card ≤ J ∧ ∀ g ∈ G_u, (S.filter (fun x ↦ x.1 = g)).card ≤ 1 := by
  rw [agubBudgetSet_def, Finset.mem_filter, Finset.mem_powerset]

private theorem exists_subset_card_ge_of_le {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) : ∀ {k : ℕ}, k ≤ s.card → ∃ t ⊆ s, t.card = k ∧ ∀ a ∈ t, ∀ b ∈ s \ t, f b ≤ f a
  | 0, _ => ⟨∅, Finset.empty_subset s, rfl, fun _ ha ↦ by simp at ha⟩
  | k + 1, hk => by
    obtain ⟨t, hts, htcard, hmax⟩ := exists_subset_card_ge_of_le s f (Nat.le_of_succ_le hk)
    have hne : (s \ t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hts, htcard]; omega
    obtain ⟨b₀, hb₀mem, hb₀max⟩ := Finset.exists_max_image (s \ t) f hne
    have hb₀s := (Finset.mem_sdiff.mp hb₀mem).1; have hb₀t := (Finset.mem_sdiff.mp hb₀mem).2
    refine ⟨insert b₀ t, Finset.insert_subset hb₀s hts,
      by rw [Finset.card_insert_of_notMem hb₀t, htcard], fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact hb₀max b (Finset.mem_sdiff.mpr ⟨hb.1, hb.2.2⟩)
    · exact hmax a hat b (Finset.mem_sdiff.mpr ⟨hb.1, hb.2.2⟩)

/-- Across any fire subset `G_u`, a crew route works on `0` or `1` fire at period `t`. -/
theorem sum_crewAssign_sub_mem_zero_one {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (G_u : Finset G) (p : CrewRoute spec) (t : ℕ) :
    ∑ g ∈ G_u, crewAssign p g t = 0 ∨ ∑ g ∈ G_u, crewAssign p g t = 1 := by
  classical
  let s := G_u.filter (fun g : G ↦ crewAssign p g t = 1)
  have hsum : ∑ g ∈ G_u, crewAssign p g t = s.card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rcases crewAssign_mem_zero_one p g t with hg | hg <;> simp [hg]
  have hle : s.card ≤ 1 := Finset.card_le_one.mpr fun _ hg₁ _ hg₂ ↦
    crewAssign_unique_fire p (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2
  omega

/-- Integer validity of augmented GUB (A-GUB) cuts at period `t`. -/
theorem agubCover_valid_ip [DecidableEq G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G) (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ)
    (K_u : ℝ) (hδ : ∀ g ∈ G_u, ∀ d ≤ J, δ g d ≤ 1)
    (hK : ∀ S ∈ agubBudgetSet J G_u J_u, ∑ x ∈ S, δ x.1 x.2 ≤ K_u)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hy_sum : ∀ g : G, ∑ q : FirePlan (fires g), y g q = 1)
    (hlink : ∀ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q ≤
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p)
    (hz_int : ∀ (j : Fin J) (p : CrewRoute (crews j)), z j p = 0 ∨ z j p = 1)
    (hy_int : ∀ (g : G) (q : FirePlan (fires g)), y g q = 0 ∨ y g q = 1) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
      (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) +
    (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤
      (J_u.card : ℝ) + K_u := by
  classical
  have hz_nonneg : ∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p := fun j p ↦ by
    rcases hz_int j p with h | h <;> simp [h]
  choose q_sel hq_one hq_zero using fun g : G ↦
    exists_unique_one_of_sum_eq_one (y g) (hy_sum g) (hy_int g)
  let d_val : G → ℕ := fun g ↦ fireDemand (q_sel g) t
  have hd_le : ∀ g : G, d_val g ≤ J := fun g ↦ fireDemand_le (q_sel g) t
  have hfire_eval (g : G) : (∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
      (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) = δ g (d_val g) := by
    rw [Finset.sum_eq_single (q_sel g) (fun q _ hq ↦ by simp [hq_zero g q hq])
      (fun h ↦ absurd (Finset.mem_univ _) h), hq_one g]
    simp_rw [mul_one]; exact sum_range_ite_eq (hd_le g) (δ g)
  have hdemand_eval (g : G) :
      (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) = (d_val g : ℝ) := by
    rw [Finset.sum_eq_single (q_sel g) (fun q _ hq ↦ by simp [hq_zero g q hq])
      (fun h ↦ absurd (Finset.mem_univ _) h), hq_one g, mul_one]
  let N : ℕ := ∑ g ∈ G_u, d_val g
  have hJu_le : J_u.card ≤ J := by simpa using J_u.card_le_univ
  let M : ℕ := (N + J_u.card) - J; let M' : ℕ := min M G_u.card
  obtain ⟨G'_u, hG'_sub, hG'_card, hG'_max⟩ :=
    exists_subset_card_ge_of_le G_u d_val (min_le_right M G_u.card)
  have hN_eq : N = (∑ g ∈ G_u \ G'_u, d_val g) + ∑ g ∈ G'_u, d_val g :=
    (Finset.sum_sdiff hG'_sub).symm
  have hG'_sum_ge : M' ≤ ∑ g ∈ G'_u, d_val g := by
    by_contra hlt; push Not at hlt
    obtain ⟨g₀, hg₀mem, _⟩ : ∃ g₀ ∈ G'_u, d_val g₀ = 0 := by
      by_contra hpos; push Not at hpos
      have := Finset.sum_le_sum (fun g hg ↦ Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hpos g hg)))
      simp only [Finset.sum_const, smul_eq_mul] at this; omega
    have hrest_sum : ∑ g ∈ G_u \ G'_u, d_val g = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by have := hG'_max g₀ hg₀mem g hg; omega
    have : M' ≤ M := min_le_left M G_u.card; omega
  have hrest_budget : (∑ g ∈ G_u \ G'_u, d_val g) + J_u.card ≤ J := by
    by_cases hMG : M ≤ G_u.card
    · have : M' = M := min_eq_left hMG; omega
    · have : M' = G_u.card := min_eq_right (le_of_not_ge hMG)
      simp [Finset.eq_of_subset_of_card_le hG'_sub (by omega), hJu_le]
  let S : Finset (G × ℕ) := (G_u \ G'_u).image (fun g ↦ (g, d_val g))
  have hinj : Function.Injective (fun g : G ↦ (g, d_val g)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hS_mem : S ∈ agubBudgetSet J G_u J_u := by
    rw [mem_agubBudgetSet]
    refine ⟨fun x hx ↦ ?_, ?_, fun g _ ↦ Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_sdiff.mp hg).1, Finset.mem_range.mpr (Nat.lt_succ_of_le (hd_le g))⟩
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]; exact hrest_budget
    · rw [Finset.mem_filter, Finset.mem_image] at hx₁ hx₂
      obtain ⟨⟨g₁, _, rfl⟩, hg₁⟩ := hx₁; obtain ⟨⟨g₂, _, rfl⟩, hg₂⟩ := hx₂
      change g₁ = g at hg₁; change g₂ = g at hg₂; subst hg₁ hg₂; rfl
  have hK_bound : ∑ g ∈ G_u \ G'_u, δ g (d_val g) ≤ K_u := by
    have h := hK S hS_mem
    rwa [Finset.sum_image (f := fun x : G × ℕ ↦ δ x.1 x.2) (fun _ _ _ _ h ↦ hinj h)] at h
  have hG'_bound : ∑ g ∈ G'_u, δ g (d_val g) ≤ (M : ℝ) := calc
    ∑ g ∈ G'_u, δ g (d_val g) ≤ ∑ _g ∈ G'_u, (1 : ℝ) :=
      Finset.sum_le_sum fun g hg ↦ hδ g (hG'_sub hg) (d_val g) (hd_le g)
    _ = (G'_u.card : ℝ) := by simp
    _ ≤ (M : ℝ) := by rw [hG'_card]; exact_mod_cast (min_le_left M G_u.card)
  have hfire_total : (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
      (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) ≤ (M : ℝ) + K_u := by
    simp_rw [hfire_eval]; rw [← Finset.sum_sdiff hG'_sub]; linarith
  let C : ℝ := ∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
    (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p
  have hC_le_Ju : C ≤ (J_u.card : ℝ) := calc
    C ≤ ∑ j ∈ J_u, ∑ p : CrewRoute (crews j), (1 : ℝ) * z j p :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (hz_nonneg j p)
    _ = (J_u.card : ℝ) := by simp [hz_sum]
  have hC_le_JN : C ≤ (J : ℝ) - (N : ℝ) := by
    have hsub_univ : C ≤ ∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ Finset.sum_nonneg fun p _ ↦
        mul_nonneg (by split_ifs <;> norm_num) (hz_nonneg j p)
    have hide (j : Fin J) (p : CrewRoute (crews j)) :
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p =
          z j p - (∑ g ∈ G_u, (crewAssign p g t : ℝ)) * z j p := by
      rcases sum_crewAssign_sub_mem_zero_one G_u p t with h0 | h1
      · simp [h0, (by exact_mod_cast h0 : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 0)]
      · simp [h1, (by exact_mod_cast h1 : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 1)]
    have hcrew_sum : (∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) =
        (J : ℝ) - ∑ g ∈ G_u, ∑ j : Fin J, ∑ p : CrewRoute (crews j),
          (crewAssign p g t : ℝ) * z j p := by
      simp_rw [hide, Finset.sum_sub_distrib, hz_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hlink_sum : (N : ℝ) ≤ ∑ g ∈ G_u, ∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (crewAssign p g t : ℝ) * z j p := by
      have hN_cast : (N : ℝ) = ∑ g ∈ G_u, ∑ q : FirePlan (fires g),
          (fireDemand q t : ℝ) * y g q := by simp [N, hdemand_eval]
      rw [hN_cast]; exact Finset.sum_le_sum fun g _ ↦ hlink g
    linarith
  have hMC : (M : ℝ) + C ≤ (J_u.card : ℝ) := by
    by_cases hle : J ≤ N + J_u.card
    · have hM_cast : (M : ℝ) = (N : ℝ) + (J_u.card : ℝ) - (J : ℝ) := by
        change (((N + J_u.card - J : ℕ) : ℝ)) = _; rw [Nat.cast_sub hle, Nat.cast_add]
      linarith
    · have hM0 : M = 0 := by dsimp [M]; omega
      simpa [hM0] using hC_le_Ju
  linarith

/-- Integer validity of A-GUB cuts for `IsSetPartitionIPFeasible` solutions (`1 ≤ t ≤ T`). -/
theorem agubCover_valid_of_ipFeasible [DecidableEq G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T) (G_u : Finset G)
    (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ) (K_u : ℝ) (hδ : ∀ g ∈ G_u, ∀ d ≤ J, δ g d ≤ 1)
    (hK : ∀ S ∈ agubBudgetSet J G_u J_u, ∑ x ∈ S, δ x.1 x.2 ≤ K_u)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hIP : IsSetPartitionIPFeasible crews fires z y) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
      (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) +
    (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤
      (J_u.card : ℝ) + K_u := by
  rcases (isSetPartitionIPFeasible_def crews fires z y).mp hIP with ⟨hLP, hz_int, hy_int⟩
  rcases (isSetPartitionLPFeasible_def crews fires z y).mp hLP with ⟨hy_sum, hz_sum, hlink, _, _⟩
  exact agubCover_valid_ip crews fires t G_u J_u δ K_u hδ hK z y
    hz_sum hy_sum (fun g ↦ hlink g t ht1 ht2) hz_int hy_int

/-- Convex-hull validity of A-GUB cuts on the IP convex hull (`1 ≤ t ≤ T`). -/
theorem agubCover_valid_convexHull [DecidableEq G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ T) (G_u : Finset G)
    (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ) (K_u : ℝ) (hδ : ∀ g ∈ G_u, ∀ d ≤ J, δ g d ≤ 1)
    (hK : ∀ S ∈ agubBudgetSet J G_u J_u, ∑ x ∈ S, δ x.1 x.2 ≤ K_u)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hmem : (z, y) ∈ convexHull ℝ (setPartitionIPFeasibleSet crews fires)) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
      (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) +
    (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤
      (J_u.card : ℝ) + K_u :=
  convexHull_prod_sum_le J_u G_u (Finset.range (J + 1))
    (fun _ p ↦ if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0)
    (fun g q d ↦ (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d) ((J_u.card : ℝ) + K_u)
    (fun _ hx ↦ agubCover_valid_of_ipFeasible crews fires ht1 ht2 G_u J_u δ K_u hδ hK
      (mem_setPartitionIPFeasibleSet.mp hx)) hmem

/-- Robustness of A-GUB cuts: every A-GUB inequality can be represented as a `RobustCut`. -/
theorem agubCover_isRobust [Fintype G] [Nonempty G] (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G) (J_u : Finset (Fin J)) (δ : G → ℕ → ℝ)
    (K_u : ℝ) :
    ∃ cut : RobustCut G J, cut.time = t ∧ cut.rhs = (J_u.card : ℝ) + K_u ∧
      ∀ (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ),
        cut.eval crews fires z y =
          (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
            (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q) +
          (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) := by
  classical
  let g₀ : G := Classical.arbitrary G
  let γ : G → Fin J → ℕ → ℝ := fun g j d ↦
    if G_u.Nonempty then
      if g ∈ G_u ∧ j ∈ J_u then
        if d = 0 then 1 / (G_u.card : ℝ) else if d = 1 then 1 / (G_u.card : ℝ) - 1 else 0
      else 0
    else if g = g₀ ∧ j ∈ J_u ∧ (d = 0 ∨ d = 1) then 1 else 0
  let δ' : G → ℕ → ℝ := fun g d ↦ if g ∈ G_u then δ g d else 0
  refine ⟨⟨t, δ', γ, (J_u.card : ℝ) + K_u⟩, rfl, rfl, fun z y ↦ ?_⟩
  rw [RobustCut.eval_def]; congr 1
  · have hfire_ite : (∑ g : G, ∑ q : FirePlan (fires g),
        (⟨t, δ', γ, (J_u.card : ℝ) + K_u⟩ : RobustCut G J).fireTerm g q * y g q) =
        ∑ g : G, if g ∈ G_u then ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
          (if fireDemand q t = d then (1 : ℝ) else 0) * δ g d * y g q else 0 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_; by_cases hg : g ∈ G_u
      · simp only [hg, ↓reduceIte]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [RobustCut.fireTerm_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [δ', hg]
      · simp only [hg, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ ↦ by rw [RobustCut.fireTerm_def]; simp [δ', hg]
    rw [hfire_ite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · have hcrew_term (j : Fin J) (p : CrewRoute (crews j)) :
        (⟨t, δ', γ, (J_u.card : ℝ) + K_u⟩ : RobustCut G J).crewTerm j p =
          if j ∈ J_u then (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) else 0 := by
      rw [robustCut_crewTerm_eq]; dsimp only; by_cases hGu : G_u.Nonempty
      · have hGu_ne : (G_u.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hGu.card_pos).ne'
        have hγ0 (g : G) : γ g j 0 = if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) else 0 := by
          simp [γ, hGu]
        have hγ1 (g : G) : γ g j 1 = if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) - 1 else 0 := by
          simp [γ, hGu]
        simp_rw [hγ0, hγ1]; by_cases hj : j ∈ J_u
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
          have h0_sum : (∑ g : G, if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) else 0) = 1 := by
            rw [(Finset.sum_congr rfl fun _ _ ↦ by simp [hj] : _ =
                ∑ g : G, if g ∈ G_u then 1 / (G_u.card : ℝ) else 0), ← Finset.sum_filter,
              Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              mul_one_div_cancel hGu_ne]
          have h1_sum : (∑ g : G,
              ((if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) - 1 else 0) -
               (if g ∈ G_u ∧ j ∈ J_u then 1 / (G_u.card : ℝ) else 0)) *
                (crewAssign p g t : ℝ)) = - ∑ g ∈ G_u, (crewAssign p g t : ℝ) := by
            rw [(Finset.sum_congr rfl fun g _ ↦ by
                by_cases hg : g ∈ G_u
                · simp only [hg, hj, and_self, ↓reduceIte]; ring
                · simp [hg] : _ = ∑ g : G, if g ∈ G_u then -(crewAssign p g t : ℝ) else 0),
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_neg_distrib]
          rw [h0_sum, h1_sum]; rcases sum_crewAssign_sub_mem_zero_one G_u p t with h0 | h1
          · simp [h0, (by exact_mod_cast h0 : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 0)]
          · simp [h1, (by exact_mod_cast h1 : (∑ g ∈ G_u, (crewAssign p g t : ℝ)) = 1)]
        · simp [hj]
      · have hGu_empty : G_u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGu
        have hγ0 (g : G) : γ g j 0 = if g = g₀ ∧ j ∈ J_u then 1 else 0 := by simp [γ, hGu]
        have hγ1 (g : G) : γ g j 1 = if g = g₀ ∧ j ∈ J_u then 1 else 0 := by simp [γ, hGu]
        simp_rw [hγ0, hγ1, hGu_empty]; by_cases hj : j ∈ J_u <;> simp [hj]
    have hcrew_sum : ∀ j : Fin J, (∑ p : CrewRoute (crews j),
        (⟨t, δ', γ, (J_u.card : ℝ) + K_u⟩ : RobustCut G J).crewTerm j p * z j p) =
          if j ∈ J_u then ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p else 0 :=
      fun j ↦ by by_cases hj : j ∈ J_u <;> simp [hcrew_term, hj]
    simp_rw [hcrew_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Embeds GUB cover hypotheses into A-GUB cover parameters with `K_u = |G_u| - 1`. -/
theorem gubCover_as_agubCover [DecidableEq G] (J : ℕ) (G_u : Finset G) (J_u : Finset (Fin J))
    (D : G → ℕ) (hcover : J < (∑ g ∈ G_u, D g) + J_u.card) :
    G_u.Nonempty ∧ (∀ g ∈ G_u, ∀ d ≤ J, (if D g ≤ d then (1 : ℝ) else 0) ≤ 1) ∧
      (∀ S ∈ agubBudgetSet J G_u J_u,
        ∑ x ∈ S, (if D x.1 ≤ x.2 then (1 : ℝ) else 0) ≤ (G_u.card : ℝ) - 1) := by
  have hJu_le : J_u.card ≤ J := by simpa using J_u.card_le_univ
  have hGu_ne : G_u.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, zero_add] at hcover; omega
  refine ⟨hGu_ne, fun _ _ _ _ ↦ by split_ifs <;> norm_num, fun S hS ↦ ?_⟩
  rcases mem_agubBudgetSet.mp hS with ⟨hS_sub, hS_budget, hS_uniq⟩
  let S_hit : Finset (G × ℕ) := S.filter (fun x ↦ D x.1 ≤ x.2)
  have hsum_eq : (∑ x ∈ S, if D x.1 ≤ x.2 then (1 : ℝ) else 0) = (S_hit.card : ℝ) := by
    rw [← Finset.sum_filter]; simp [S_hit]
  have hcov : S ⊆ G_u.biUnion (fun g ↦ S.filter (fun x ↦ x.1 = g)) := fun x hx ↦
    Finset.mem_biUnion.mpr
      ⟨x.1, (Finset.mem_product.mp (hS_sub hx)).1, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hS_le_Gu : S.card ≤ G_u.card := (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum hS_uniq))
  have hhit_lt : S_hit.card < G_u.card := by
    by_contra hge
    have hhit_eq_S : S_hit = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (hS_le_Gu.trans (Nat.not_lt.mp hge))
    have h_all_hit : ∀ x ∈ S, D x.1 ≤ x.2 := fun x hx ↦
      (Finset.mem_filter.mp (hhit_eq_S ▸ hx : x ∈ S_hit)).2
    have h_each_one : ∀ g ∈ G_u, (S.filter (fun x ↦ x.1 = g)).card = 1 := by
      by_contra hex; push Not at hex; obtain ⟨g₀, hg₀, hne1⟩ := hex
      have hsum_lt : ∑ g ∈ G_u, (S.filter (fun x ↦ x.1 = g)).card < G_u.card := by
        simpa using Finset.sum_lt_sum hS_uniq ⟨g₀, hg₀, lt_of_le_of_ne (hS_uniq g₀ hg₀) hne1⟩
      have hlt_Gu := (Finset.card_le_card hcov).trans_lt (Finset.card_biUnion_le.trans_lt hsum_lt)
      have hhit_le_S : S_hit.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hS_part : S = G_u.biUnion (fun g ↦ S.filter (fun x ↦ x.1 = g)) :=
      Subset.antisymm hcov (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    have hS_sum_ge : ∑ g ∈ G_u, D g ≤ ∑ x ∈ S, x.2 := by
      rw [hS_part, Finset.sum_biUnion (fun _ _ _ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))]
      refine Finset.sum_le_sum fun g hg ↦ ?_
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (h_each_one g hg)
      have hxf := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
      rw [hx, Finset.sum_singleton, ← hxf.2]; exact h_all_hit x hxf.1
    omega
  rw [hsum_eq]; have hcast : (S_hit.card : ℝ) + 1 ≤ (G_u.card : ℝ) := by exact_mod_cast hhit_lt
  linarith

/-- Collapses the A-GUB fire-demand sum into the GUB cover threshold indicator sum. -/
theorem gubCover_fire_lhs (fires : G → FireSpec T J) (t : ℕ) (G_u : Finset G) (D : G → ℕ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), ∑ d ∈ Finset.range (J + 1),
      (if fireDemand q t = d then (1 : ℝ) else 0) * (if D g ≤ d then (1 : ℝ) else 0) * y g q) =
      ∑ g ∈ G_u, ∑ q : FirePlan (fires g),
        (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q :=
  Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    simp_rw [← Finset.sum_mul, sum_range_ite_eq (fireDemand_le q t)
      (fun d ↦ if D g ≤ d then (1 : ℝ) else 0)]

/-- Integer validity of GUB cover cuts at period `t`. -/
theorem gubCover_valid_ip (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (t : ℕ)
    (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ) (hcover : J < (∑ g ∈ G_u, D g) + J_u.card)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hz_sum : ∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1)
    (hy_sum : ∀ g : G, ∑ q : FirePlan (fires g), y g q = 1)
    (hlink : ∀ g : G, ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q ≤
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p)
    (hz_int : ∀ (j : Fin J) (p : CrewRoute (crews j)), z j p = 0 ∨ z j p = 1)
    (hy_int : ∀ (g : G) (q : FirePlan (fires g)), y g q = 0 ∨ y g q = 1) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q) +
    (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤
      (G_u.card : ℝ) + (J_u.card : ℝ) - 1 := by
  classical
  obtain ⟨_, hδ, hK⟩ := gubCover_as_agubCover J G_u J_u D hcover
  have hagub := agubCover_valid_ip crews fires t G_u J_u
    (fun g d ↦ if D g ≤ d then (1 : ℝ) else 0) ((G_u.card : ℝ) - 1)
    hδ hK z y hz_sum hy_sum hlink hz_int hy_int
  rw [gubCover_fire_lhs] at hagub; linarith

/-- Integer validity of GUB cover cuts for `IsSetPartitionIPFeasible` solutions (`1 ≤ t ≤ T`). -/
theorem gubCover_valid_of_ipFeasible (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T) (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ)
    (hcover : J < (∑ g ∈ G_u, D g) + J_u.card)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hIP : IsSetPartitionIPFeasible crews fires z y) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q) +
    (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤
      (G_u.card : ℝ) + (J_u.card : ℝ) - 1 := by
  rcases (isSetPartitionIPFeasible_def crews fires z y).mp hIP with ⟨hLP, hz_int, hy_int⟩
  rcases (isSetPartitionLPFeasible_def crews fires z y).mp hLP with ⟨hy_sum, hz_sum, hlink, _, _⟩
  exact gubCover_valid_ip crews fires t G_u J_u D hcover z y
    hz_sum hy_sum (fun g ↦ hlink g t ht1 ht2) hz_int hy_int

/-- Convex-hull validity of GUB cover cuts on the IP convex hull (`1 ≤ t ≤ T`). -/
theorem gubCover_valid_convexHull (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ T) (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ)
    (hcover : J < (∑ g ∈ G_u, D g) + J_u.card)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (hmem : (z, y) ∈ convexHull ℝ (setPartitionIPFeasibleSet crews fires)) :
    (∑ g ∈ G_u, ∑ q : FirePlan (fires g), (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q) +
    (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
      (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) ≤
      (G_u.card : ℝ) + (J_u.card : ℝ) - 1 := by
  classical
  obtain ⟨_, hδ, hK⟩ := gubCover_as_agubCover J G_u J_u D hcover
  have hagub := agubCover_valid_convexHull crews fires t ht1 ht2 G_u J_u
    (fun g d ↦ if D g ≤ d then (1 : ℝ) else 0) ((G_u.card : ℝ) - 1) hδ hK z y hmem
  rw [gubCover_fire_lhs] at hagub; linarith

/-- Robustness of GUB cover cuts: every GUB cover cut can be represented as a `RobustCut`. -/
theorem gubCover_isRobust [Fintype G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (t : ℕ) (G_u : Finset G) (J_u : Finset (Fin J)) (D : G → ℕ)
    (hcover : J < (∑ g ∈ G_u, D g) + J_u.card) :
    ∃ cut : RobustCut G J, cut.time = t ∧ cut.rhs = (G_u.card : ℝ) + (J_u.card : ℝ) - 1 ∧
      ∀ (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ),
        cut.eval crews fires z y =
          (∑ g ∈ G_u, ∑ q : FirePlan (fires g),
            (if D g ≤ fireDemand q t then (1 : ℝ) else 0) * y g q) +
          (∑ j ∈ J_u, ∑ p : CrewRoute (crews j),
            (if ∑ g ∈ G_u, crewAssign p g t = 0 then (1 : ℝ) else 0) * z j p) := by
  classical
  obtain ⟨hGu_ne, _, _⟩ := gubCover_as_agubCover J G_u J_u D hcover
  let _ : Nonempty G := ⟨hGu_ne.choose⟩
  obtain ⟨cut, htime, hrhs, heval⟩ := agubCover_isRobust crews fires t G_u J_u
    (fun g d ↦ if D g ≤ d then (1 : ℝ) else 0) ((G_u.card : ℝ) - 1)
  refine ⟨cut, htime, by linarith, fun z y ↦ ?_⟩; rw [heval z y, gubCover_fire_lhs]

end GubAndAgubCuts

/-! ### 3. Two-Period Separation Networks and the 10-Crew, 2-Fire GUB Example -/

section GubExample

/-- Two-period, `10`-crew fire dynamic specification with integer states `{0, ..., 10}`. -/
noncomputable def twoPeriodFireSpec : FireSpec 2 10 where
  states := (Finset.range 11).image (Nat.cast : ℕ → ℝ)
  states_nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Nat.cast_zero⟩⟩
  initState := 0
  initState_mem := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Nat.cast_zero⟩
  transition t _ x := if t = 1 then 0 else (x : ℝ); stageCost _ _ _ := 0; terminalCost _ := 0

/-- Two-period crew specification starting at base with `1`-period travel to any fire in `G`. -/
def twoPeriodCrewSpec (G : Type*) [Fintype G] : CrewSpec 2 G where
  fires := Finset.univ; initLoc := none; travelTime _ _ := 1
  travelCost _ _ := 0; workCost _ _ _ := 0; baseCost _ _ := 0; restCost _ _ := 0
  lastRest := 0; restFreq := 5; restDur := 1; restFreq_pos := (by omega); restDur_pos := (by omega)

private theorem twoPeriod_ceilState_nat {x : ℕ} (hx : x ≤ 10) :
    ceilState twoPeriodFireSpec.states twoPeriodFireSpec.states_nonempty (x : ℝ) = (x : ℝ) := by
  have hxmem : (x : ℝ) ∈ twoPeriodFireSpec.states :=
    Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
  have h10mem : (10 : ℝ) ∈ twoPeriodFireSpec.states :=
    Finset.mem_image.mpr ⟨10, Finset.mem_range.mpr (by omega), by norm_num⟩
  have hxmax : (x : ℝ) ≤ twoPeriodFireSpec.states.max' twoPeriodFireSpec.states_nonempty :=
    (by exact_mod_cast hx : (x : ℝ) ≤ 10).trans (Finset.le_max' _ 10 h10mem)
  exact le_antisymm (ceilState_le_of_mem _ hxmem le_rfl) (le_ceilState_of_le_max _ hxmax)

/-- Two-period fire plan demanding `0` crews at period `1` and `d ≤ 10` crews at period `2`. -/
noncomputable def twoPeriodPlan (d : ℕ) (hd : d ≤ 10) : FirePlan twoPeriodFireSpec :=
  let n₁ : FireNode twoPeriodFireSpec := .later ⟨0, twoPeriodFireSpec.initState_mem⟩ ⟨0, by omega⟩
  let hdmem : (d : ℝ) ∈ twoPeriodFireSpec.states :=
    Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩
  let n₂ : FireNode twoPeriodFireSpec := .later ⟨(d : ℝ), hdmem⟩ ⟨1, by omega⟩
  let e₁ : (fireDigraph twoPeriodFireSpec).AdjHom .start n₁ := ⟨⟨rfl, 0, Nat.zero_le _, by
    simpa [n₁, twoPeriodFireSpec] using twoPeriod_ceilState_nat (Nat.zero_le 10)⟩⟩
  let e₂ : (fireDigraph twoPeriodFireSpec).AdjHom n₁ n₂ := ⟨⟨rfl, d, hd, by
    simpa [n₁, n₂, twoPeriodFireSpec] using twoPeriod_ceilState_nat hd⟩⟩
  { target := n₂, target_time := rfl, walk := .cons (.cons (ArrowWalk.nil FireNode.start) e₁) e₂ }

private theorem twoPeriod_reqCrews_eq {n₁ n₂ : FireNode twoPeriodFireSpec}
    (e : (fireDigraph twoPeriodFireSpec).Adj n₁ n₂) (ht1 : n₁.time ≠ 1) {d : ℕ}
    (hn₂ : n₂.state = (d : ℝ)) : fireArcReqCrews e = d := by
  have hspec := fireArcReqCrews_spec e; have hceil := hspec.2.1
  have htr : twoPeriodFireSpec.transition n₁.time n₁.state (fireArcReqCrews e) =
      (fireArcReqCrews e : ℝ) := ite_eq_right_iff.mpr (fun h ↦ absurd h ht1)
  rw [htr, hn₂, twoPeriod_ceilState_nat hspec.1] at hceil; exact_mod_cast hceil

private theorem twoPeriod_reqCrews_zero {n₂ : FireNode twoPeriodFireSpec}
    (e : (fireDigraph twoPeriodFireSpec).Adj .start n₂) (hn₂ : n₂.state = 0) :
    fireArcReqCrews e = 0 := by
  refine Nat.eq_zero_of_le_zero ((fireArcReqCrews_spec e).2.2 0 ?_)
  rw [hn₂]; simpa [twoPeriodFireSpec] using twoPeriod_ceilState_nat (Nat.zero_le 10)

/-- Crew demand of `twoPeriodPlan d hd` is `0` at period `1` and `d` at period `2`. -/
theorem twoPeriodPlan_demand {t : ℕ} (ht : t = 1 ∨ t = 2) {d : ℕ} (hd : d ≤ 10) :
    fireDemand (twoPeriodPlan d hd) t = if t = 1 then 0 else d := by
  obtain ⟨a, ha, hat⟩ := fireWalk_exists_arrow_at_time (twoPeriodPlan d hd).walk (t := t)
    (by simp [FireNode.time_start]; omega) (by simp [(twoPeriodPlan d hd).target_time]; omega)
  rw [fireDemand_eq_of_mem_arrows (twoPeriodPlan d hd) ha hat]
  have hmem : a ∈ (twoPeriodPlan d hd).walk.arrows := ha; dsimp only [twoPeriodPlan] at hmem
  rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    List.nil_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hmem
  rcases ht with rfl | rfl <;> rcases hmem with rfl | rfl
  · simpa using twoPeriod_reqCrews_zero _ rfl
  · simp at hat
  · simp at hat
  · simpa using twoPeriod_reqCrews_eq _ (by simp) rfl

/-- Injectivity of `twoPeriodPlan` in the period-`2` demand parameter `d ≤ 10`. -/
theorem twoPeriodPlan_inj {d₁ d₂ : ℕ} (h₁ : d₁ ≤ 10) (h₂ : d₂ ≤ 10)
    (heq : twoPeriodPlan d₁ h₁ = twoPeriodPlan d₂ h₂) : d₁ = d₂ := by
  simpa [twoPeriodPlan_demand (Or.inr rfl) h₁, twoPeriodPlan_demand (Or.inr rfl) h₂] using
    congrArg (fun q ↦ fireDemand q 2) heq

/-- Two-period crew route traveling to fire `g` at period `1` and suppressing `g` at period `2`. -/
noncomputable def twoPeriodWorkRoute {G : Type*} [Fintype G] (g : G) :
    CrewRoute (twoPeriodCrewSpec G) :=
  let spec := twoPeriodCrewSpec G; let gf : {x : G // x ∈ spec.fires} := ⟨g, Finset.mem_univ g⟩
  let n₁ : CrewNode spec := .later (some gf) ⟨0, by omega⟩ false
  let n₂ : CrewNode spec := .later (some gf) ⟨1, by omega⟩ false
  have hceil : ceilTime 2 (spec.travelTime none (some gf)) = some 1 := by
    rw [ceilTime_eq_some_iff]
    refine ⟨by omega, by omega, by simp [spec, twoPeriodCrewSpec], fun m hm1 _ hdm ↦ ?_⟩
    exact_mod_cast (by simpa [spec, twoPeriodCrewSpec] using hdm : (1 : ℝ) ≤ (m : ℝ))
  let e₁ : (crewDigraph spec).AdjHom .start n₁ := ⟨Or.inl ⟨by simp [n₁, spec, twoPeriodCrewSpec],
    rfl, (CrewNode.canDepart_iff spec .start).mpr
      (Or.inl (by simp [spec, twoPeriodCrewSpec, CrewSpec.restDeadline_def])), hceil⟩⟩
  let e₂ : (crewDigraph spec).AdjHom n₁ n₂ := ⟨Or.inr (Or.inl ⟨gf, rfl, rfl, rfl,
    (CrewNode.canDepart_iff spec n₁).mpr
      (Or.inl (by simp [n₁, spec, twoPeriodCrewSpec, CrewSpec.restDeadline_def])), rfl⟩)⟩
  { target := n₂, target_time := rfl, walk := .cons (.cons (ArrowWalk.nil CrewNode.start) e₁) e₂ }

/-- Two-period idle crew route remaining at base during periods `1` and `2`. -/
def twoPeriodIdleRoute (G : Type*) [Fintype G] : CrewRoute (twoPeriodCrewSpec G) :=
  let spec := twoPeriodCrewSpec G
  let b₁ : CrewNode spec := .later none ⟨0, by omega⟩ false
  let b₂ : CrewNode spec := .later none ⟨1, by omega⟩ false
  let e₁ : (crewDigraph spec).AdjHom .start b₁ := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩
  let e₂ : (crewDigraph spec).AdjHom b₁ b₂ := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩
  { target := b₂, target_time := rfl, walk := .cons (.cons (ArrowWalk.nil CrewNode.start) e₁) e₂ }

private theorem exists_arrow_cons {V : Type*} {R : V → V → Type*} {s y z : V}
    (w : ArrowWalk R s y) (e : R y z) {P : (a : V) × (b : V) × R a b → Prop}
    (h : ∀ e' : R y z, P ⟨y, z, e'⟩) : ∃ a ∈ (w.cons e).arrows, P a := by
  rw [ArrowWalk.arrows_cons]
  exact ⟨⟨y, z, e⟩, List.mem_append_right _ (List.mem_singleton_self _), h e⟩

/-- Assignment of `twoPeriodWorkRoute g` is `1` solely at period `2` on fire `g`. -/
theorem twoPeriodWorkRoute_assign {G : Type*} [Fintype G] [DecidableEq G] (g g' : G)
    {t : ℕ} (ht : t = 1 ∨ t = 2) :
    crewAssign (twoPeriodWorkRoute g) g' t = if t = 2 ∧ g' = g then 1 else 0 := by
  rcases ht with rfl | rfl
  · simp only [OfNat.one_ne_ofNat, false_and, ↓reduceIte, crewAssign_eq_zero_iff]
    rintro ⟨a, ha, hwork⟩; rw [isCrewWorkingArc_iff] at hwork
    rw [twoPeriodWorkRoute, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.mem_append, List.mem_singleton, List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rcases hwork.2.1 with ⟨_, hloc, _⟩; exact absurd hloc (by simp [twoPeriodCrewSpec])
    · exact absurd hwork.2.2 (by simp)
  · by_cases h : g' = g
    · subst h; simp only [true_and, ↓reduceIte, crewAssign_eq_one_iff]
      dsimp only [twoPeriodWorkRoute]
      exact exists_arrow_cons _ _ fun e' ↦
        isCrewWorkingArc_iff.mpr ⟨e'.down, ⟨Finset.mem_univ g', rfl, rfl⟩, rfl⟩
    · simp only [h, and_false, ↓reduceIte, crewAssign_eq_zero_iff]
      rintro ⟨a, ha, hwork⟩; rw [isCrewWorkingArc_iff] at hwork
      rw [twoPeriodWorkRoute, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
        List.nil_append, List.mem_append, List.mem_singleton, List.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact absurd hwork.2.2 (by simp)
      · rcases hwork.2.1 with ⟨hg', hloc, _⟩
        have : (⟨g, Finset.mem_univ g⟩ : {x : G // x ∈ (twoPeriodCrewSpec G).fires}) =
            ⟨g', hg'⟩ := by simpa using hloc
        exact h (congrArg Subtype.val this).symm

/-- Injectivity of `twoPeriodWorkRoute` in the assigned fire `g`. -/
theorem twoPeriodWorkRoute_inj {G : Type*} [Fintype G] {g₁ g₂ : G}
    (heq : twoPeriodWorkRoute g₁ = twoPeriodWorkRoute g₂) : g₁ = g₂ := by
  classical
  have := congrArg (fun p ↦ crewAssign p g₁ 2) heq
  rw [twoPeriodWorkRoute_assign g₁ g₁ (Or.inr rfl),
    twoPeriodWorkRoute_assign g₂ g₁ (Or.inr rfl)] at this
  by_contra hne; simp [hne] at this

/-- The idle route `twoPeriodIdleRoute G` has zero assignment on all fires and periods. -/
theorem twoPeriodIdleRoute_assign {G : Type*} [Fintype G] (g' : G) (t : ℕ) :
    crewAssign (twoPeriodIdleRoute G) g' t = 0 := by
  rw [crewAssign_eq_zero_iff]; rintro ⟨a, ha, hwork⟩; rw [isCrewWorkingArc_iff] at hwork
  rw [twoPeriodIdleRoute, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    List.nil_append, List.mem_append, List.mem_singleton, List.mem_singleton] at ha
  rcases ha with rfl | rfl <;>
    (rcases hwork.2.1 with ⟨_, hloc, _⟩; exact absurd hloc (by simp [twoPeriodCrewSpec]))

/-- Evaluates a finite sum against a single-point indicator weight. -/
theorem sum_mul_ite_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) (u : ℝ) (f : α → ℝ) :
    (∑ x : α, f x * (if x = a then u else 0)) = u * f a := by
  have h : (∑ x : α, f x * (if x = a then u else 0)) = ∑ x : α, if x = a then u * f a else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = a <;> simp [hx, mul_comm]
  rw [h]; simp

/-- Evaluates a finite sum against a two-point indicator weight on distinct elements. -/
theorem sum_mul_ite_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b)
    (u v : ℝ) (f : α → ℝ) :
    (∑ x : α, f x * (if x = a then u else if x = b then v else 0)) = u * f a + v * f b := by
  have h : (∑ x : α, f x * (if x = a then u else if x = b then v else 0)) =
      (∑ x : α, if x = a then u * f a else 0) + ∑ x : α, if x = b then v * f b else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab, mul_comm]
    · by_cases hxb : x = b <;> simp [hxa, hxb, Ne.symm hab, mul_comm]
  rw [h]; simp

/-- Evaluates a finite sum against a three-point indicator weight on distinct elements. -/
theorem sum_mul_ite_three {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v w : ℝ) (f : α → ℝ) :
    (∑ x : α, f x * (if x = a then u else if x = b then v else if x = c then w else 0)) =
      u * f a + v * f b + w * f c := by
  have h : (∑ x : α, f x * (if x = a then u else if x = b then v else if x = c then w else 0)) =
      ((∑ x : α, if x = a then u * f a else 0) + ∑ x : α, if x = b then v * f b else 0) +
        ∑ x : α, if x = c then w * f c else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab, hac, mul_comm]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, hbc, mul_comm]
      · by_cases hxc : x = c <;> simp [hxa, hxb, hxc, Ne.symm hac, Ne.symm hbc, mul_comm]
  rw [h]; simp

/-- Crew specifications for the `10`-crew, `2`-fire GUB cover separation instance. -/
abbrev gubExampleCrews : Fin 10 → CrewSpec 2 (Fin 2) := fun _ ↦ twoPeriodCrewSpec (Fin 2)

/-- Fire specifications for the `10`-crew, `2`-fire GUB cover separation instance. -/
noncomputable abbrev gubExampleFires : Fin 2 → FireSpec 2 10 := fun _ ↦ twoPeriodFireSpec

/-- Fractional crew route weights `z*` for the `10`-crew, `2`-fire GUB cover example. -/
noncomputable def gubExampleZ : ∀ j : Fin 10, CrewRoute (gubExampleCrews j) → ℝ := fun j p ↦ by
  classical
  exact if j.val < 2 then (if p = twoPeriodWorkRoute 0 then 1 else 0)
    else if p = twoPeriodWorkRoute 1 then 3 / 4
    else if p = twoPeriodIdleRoute (Fin 2) then 1 / 4 else 0

/-- Fractional fire suppression plan weights `y*` (`1` on `2`; `0.6, 0.2, 0.2` on `4, 8, 10`). -/
noncomputable def gubExampleY : ∀ g : Fin 2, FirePlan (gubExampleFires g) → ℝ := fun g q ↦ by
  classical
  exact if g = 0 then (if q = twoPeriodPlan 2 (by omega) then 1 else 0)
    else if q = twoPeriodPlan 4 (by omega) then 3 / 5
    else if q = twoPeriodPlan 8 (by omega) then 1 / 5
    else if q = twoPeriodPlan 10 (by omega) then 1 / 5 else 0

/-- Initial GUB cover target demand vector `D = ![2, 10]` for the `10`-crew, `2`-fire example. -/
def gubExampleTargets : Fin 2 → ℕ := ![2, 10]

/-- Definitional equation for `gubExampleTargets`. -/
theorem gubExampleTargets_def : gubExampleTargets = ![2, 10] := by rfl

/-- Evaluates the first GUB cover target `gubExampleTargets 0 = 2`. -/
@[simp] theorem gubExampleTargets_zero : gubExampleTargets 0 = 2 := by rfl

/-- Evaluates the second GUB cover target `gubExampleTargets 1 = 10`. -/
@[simp] theorem gubExampleTargets_one : gubExampleTargets 1 = 10 := by rfl

private theorem gubExampleY_eval (g : Fin 2) (f : FirePlan (gubExampleFires g) → ℝ) :
    (∑ q : FirePlan (gubExampleFires g), f q * gubExampleY g q) =
      if g = 0 then f (twoPeriodPlan 2 (by omega))
      else (3 / 5) * f (twoPeriodPlan 4 (by omega)) + (1 / 5) * f (twoPeriodPlan 8 (by omega)) +
        (1 / 5) * f (twoPeriodPlan 10 (by omega)) := by
  classical
  have hne {a b : ℕ} (ha : a ≤ 10) (hb : b ≤ 10) (h : a ≠ b) :
      twoPeriodPlan a ha ≠ twoPeriodPlan b hb := fun heq ↦ h (twoPeriodPlan_inj ha hb heq)
  by_cases hg : g = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h), (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [gubExampleY]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)] : _ =
        ∑ q, f q * (if q = twoPeriodPlan 2 (by omega) then 1 else 0)),
      sum_mul_ite_one (twoPeriodPlan 2 (by omega)) 1 f, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg), (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [gubExampleY]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)] : _ =
        ∑ q, f q * (if q = twoPeriodPlan 4 (by omega) then 3 / 5
          else if q = twoPeriodPlan 8 (by omega) then 1 / 5
          else if q = twoPeriodPlan 10 (by omega) then 1 / 5 else 0)),
      sum_mul_ite_three (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
        (3 / 5) (1 / 5) (1 / 5) f]

private theorem gubExampleZ_eval (j : Fin 10) (f : CrewRoute (gubExampleCrews j) → ℝ) :
    (∑ p : CrewRoute (gubExampleCrews j), f p * gubExampleZ j p) =
      if j.val < 2 then f (twoPeriodWorkRoute 0)
      else (3 / 4) * f (twoPeriodWorkRoute 1) + (1 / 4) * f (twoPeriodIdleRoute (Fin 2)) := by
  classical
  have h1idle : twoPeriodWorkRoute (1 : Fin 2) ≠ twoPeriodIdleRoute (Fin 2) := fun h ↦ by
    have := congrArg (fun p ↦ crewAssign p 1 2) h
    rw [twoPeriodWorkRoute_assign 1 1 (Or.inr rfl), twoPeriodIdleRoute_assign 1 2] at this
    simp at this
  by_cases hj : j.val < 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [gubExampleZ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] : _ =
        ∑ p, f p * (if p = twoPeriodWorkRoute 0 then 1 else 0)),
      sum_mul_ite_one (twoPeriodWorkRoute 0) 1 f, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [gubExampleZ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] : _ =
        ∑ p, f p * (if p = twoPeriodWorkRoute 1 then 3 / 4
          else if p = twoPeriodIdleRoute (Fin 2) then 1 / 4 else 0)),
      sum_mul_ite_two h1idle (3 / 4) (1 / 4) f]

/-- Expected period-`2` fire demand under `gubExampleY` is `2` on fire `0` and `6` on `1`. -/
theorem gubExample_expectedDemand (g : Fin 2) :
    (∑ q : FirePlan (gubExampleFires g), (fireDemand q 2 : ℝ) * gubExampleY g q) =
      if g = 0 then 2 else 6 := by
  rw [gubExampleY_eval g (fun q ↦ (fireDemand q 2 : ℝ))]
  simp only [twoPeriodPlan_demand (Or.inr rfl), OfNat.ofNat_ne_one, ↓reduceIte]
  split_ifs <;> norm_num

/-- Closed-form evaluation of the period-`2` GUB threshold sum under `gubExampleY`. -/
theorem gubExample_fireIndicator_sum (D : Fin 2 → ℕ) (g : Fin 2) :
    (∑ q : FirePlan (gubExampleFires g),
      (if D g ≤ fireDemand q 2 then (1 : ℝ) else 0) * gubExampleY g q) =
      if g = 0 then (if D 0 ≤ 2 then 1 else 0)
      else (if D 1 ≤ 4 then 3 / 5 else 0) + (if D 1 ≤ 8 then 1 / 5 else 0) +
        (if D 1 ≤ 10 then 1 / 5 else 0) := by
  rw [gubExampleY_eval g (fun q ↦ if D g ≤ fireDemand q 2 then (1 : ℝ) else 0)]
  simp only [twoPeriodPlan_demand (Or.inr rfl), OfNat.ofNat_ne_one, ↓reduceIte]
  by_cases hg : g = 0
  · subst hg; simp
  · obtain rfl : g = 1 := by fin_cases g <;> simp_all
    simp

/-- Every crew in the `10`-crew GUB witness has positive period-`2` activity. -/
theorem gubExample_crewActive_pos (j : Fin 10) :
    0 < ∑ p : CrewRoute (gubExampleCrews j), ∑ g : Fin 2,
      (crewAssign p g 2 : ℝ) * gubExampleZ j p := by
  rw [(Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm : _ =
      ∑ p, (∑ g : Fin 2, (crewAssign p g 2 : ℝ)) * gubExampleZ j p),
    gubExampleZ_eval j (fun p ↦ ∑ g : Fin 2, (crewAssign p g 2 : ℝ))]
  simp only [Fin.sum_univ_two, twoPeriodWorkRoute_assign _ _ (Or.inr rfl),
    twoPeriodIdleRoute_assign, true_and]; split_ifs <;> norm_num

/-- The `10`-crew, `2`-fire witness `(gubExampleZ, gubExampleY)` is LP-feasible. -/
theorem gubExample_lpFeasible :
    IsSetPartitionLPFeasible gubExampleCrews gubExampleFires gubExampleZ gubExampleY := by
  rw [isSetPartitionLPFeasible_def]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g; have h := gubExampleY_eval g (fun _ ↦ 1)
    simp only [one_mul] at h; rw [h]; split_ifs <;> norm_num
  · intro j; have h := gubExampleZ_eval j (fun _ ↦ 1)
    simp only [one_mul] at h; rw [h]; split_ifs <;> norm_num
  · intro g t ht1 ht2; rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · rw [gubExampleY_eval g (fun q ↦ (fireDemand q 1 : ℝ)), Finset.sum_eq_zero fun j _ ↦ by
        rw [gubExampleZ_eval j (fun p ↦ (crewAssign p g 1 : ℝ))]
        simp [twoPeriodWorkRoute_assign _ _ (Or.inl rfl), twoPeriodIdleRoute_assign]]
      simp [twoPeriodPlan_demand (Or.inl rfl)]
    · rw [gubExample_expectedDemand g]
      have hpt (j : Fin 10) : (∑ p : CrewRoute (gubExampleCrews j),
          (crewAssign p g 2 : ℝ) * gubExampleZ j p) =
          if j.val < 2 then (if g = 0 then 1 else 0)
          else (3 / 4) * (if g = 1 then 1 else 0) := by
        rw [gubExampleZ_eval j (fun p ↦ (crewAssign p g 2 : ℝ)),
          twoPeriodWorkRoute_assign _ _ (Or.inr rfl), twoPeriodWorkRoute_assign _ _ (Or.inr rfl),
          twoPeriodIdleRoute_assign]; simp
      simp_rw [hpt]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
      fin_cases g <;> norm_num
  · intro j p; dsimp only [gubExampleZ]; split_ifs <;> norm_num
  · intro g q; dsimp only [gubExampleY]; split_ifs <;> norm_num

/-- Concrete `10`-crew, `2`-fire GUB cover separation witness: `(gubExampleZ, gubExampleY)` is
LP-feasible and strictly violates the GUB cover cut (`6 / 5 > 1`). -/
theorem gubExample_violates_gubCover :
    IsSetPartitionLPFeasible gubExampleCrews gubExampleFires gubExampleZ gubExampleY ∧
    10 < (∑ g ∈ (Finset.univ : Finset (Fin 2)), gubExampleTargets g) +
      (∅ : Finset (Fin 10)).card ∧
    (∑ g ∈ (Finset.univ : Finset (Fin 2)), ∑ q : FirePlan (gubExampleFires g),
      (if gubExampleTargets g ≤ fireDemand q 2 then (1 : ℝ) else 0) * gubExampleY g q) +
    (∑ j ∈ (∅ : Finset (Fin 10)), ∑ p : CrewRoute (gubExampleCrews j),
      (if ∑ g ∈ (Finset.univ : Finset (Fin 2)), crewAssign p g 2 = 0 then (1 : ℝ) else 0) *
        gubExampleZ j p) = 6 / 5 ∧
    ((Finset.univ : Finset (Fin 2)).card : ℝ) + ((∅ : Finset (Fin 10)).card : ℝ) - 1 <
      (∑ g ∈ (Finset.univ : Finset (Fin 2)), ∑ q : FirePlan (gubExampleFires g),
        (if gubExampleTargets g ≤ fireDemand q 2 then (1 : ℝ) else 0) * gubExampleY g q) +
      (∑ j ∈ (∅ : Finset (Fin 10)), ∑ p : CrewRoute (gubExampleCrews j),
        (if ∑ g ∈ (Finset.univ : Finset (Fin 2)), crewAssign p g 2 = 0 then (1 : ℝ) else 0) *
          gubExampleZ j p) ∧
    (gubExampleZ, gubExampleY) ∉
      convexHull ℝ (setPartitionIPFeasibleSet gubExampleCrews gubExampleFires) := by
  have hcov : 10 < (∑ g ∈ (Finset.univ : Finset (Fin 2)), gubExampleTargets g) +
      (∅ : Finset (Fin 10)).card := by rw [Fin.sum_univ_two]; simp
  have hlhs : (∑ g ∈ (Finset.univ : Finset (Fin 2)), ∑ q : FirePlan (gubExampleFires g),
      (if gubExampleTargets g ≤ fireDemand q 2 then (1 : ℝ) else 0) * gubExampleY g q) +
      (∑ j ∈ (∅ : Finset (Fin 10)), ∑ p : CrewRoute (gubExampleCrews j),
        (if ∑ g ∈ (Finset.univ : Finset (Fin 2)), crewAssign p g 2 = 0 then (1 : ℝ) else 0) *
          gubExampleZ j p) = 6 / 5 := by
    rw [Finset.sum_empty, add_zero, Fin.sum_univ_two,
      gubExample_fireIndicator_sum gubExampleTargets 0,
      gubExample_fireIndicator_sum gubExampleTargets 1]; simp; norm_num
  refine ⟨gubExample_lpFeasible, hcov, hlhs, by rw [hlhs]; simp; norm_num, fun hmem ↦ ?_⟩
  have hvalid := gubCover_valid_convexHull gubExampleCrews gubExampleFires 2 (by omega)
    (by omega) Finset.univ ∅ gubExampleTargets hcov gubExampleZ gubExampleY hmem
  rw [hlhs] at hvalid; simp at hvalid; norm_num at hvalid

end GubExample

end Papers.arxiv_2605_04510
