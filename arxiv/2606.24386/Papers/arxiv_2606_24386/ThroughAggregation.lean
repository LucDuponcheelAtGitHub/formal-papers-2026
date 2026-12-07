module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24386.Sparsification

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Demand Sparsification: Through-Station Aggregation (Section 5.3)

Mathematical analysis of through-station demand aggregation from *Line Planning at Scale: Models,
Methods, and Insights* (`arXiv:2606.24386`, Section 5.3):

## Main declarations

- **Station classification & corridors**: `IsJunctionStation`, `IsThroughStation`,
  `not_isJunction_of_isThrough`, `ThroughConnected`, `exists_bounding_junction_of_walk_exit`.
- **Through-station aggregation**: `stationActive`, `activeThroughStations`, `aggregateStation`,
  `IsThroughAggStep`, `IsThroughAggStep.isDemandMatrix`,
  `IsThroughAggStep.not_stationActive_src`, `IsThroughAggStep.activeThrough_card_lt`,
  `IsThroughAggStep.totalDemand_eq`, `exists_throughAggregation_terminal`,
  `exists_nontrivial_throughAggStep`.

## Source correspondence

- `Sections/5Solution.tex`, Section 5.3 (`sec:preprocessing`, *Through-station aggregation*):
  `IsJunctionStation`–`exists_nontrivial_throughAggStep`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u

section ThroughStationAggregation

variable {S : Type u}

/-- A *junction station* in the PTN `G` is a station of degree at least `3` (Section 5.3). -/
def IsJunctionStation (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] (s : S) : Prop :=
  3 ≤ G.degree s

@[simp] lemma isJunctionStation_iff (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] (s : S) :
    IsJunctionStation G s ↔ 3 ≤ G.degree s := Iff.rfl

/-- A *through station* in the PTN `G` is a station of degree `1` or `2` (Section 5.3). -/
def IsThroughStation (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] (s : S) : Prop :=
  G.degree s = 1 ∨ G.degree s = 2

@[simp] lemma isThroughStation_iff (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] (s : S) :
    IsThroughStation G s ↔ G.degree s = 1 ∨ G.degree s = 2 := Iff.rfl

/-- Two stations `u` and `v` lie in the same *through-station corridor* (`ThroughConnected G u v`)
if they are joined by a walk in `G` visiting only through stations. -/
def ThroughConnected (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] (u v : S) : Prop :=
  ∃ w : G.Walk u v, ∀ s ∈ w.support, IsThroughStation G s

lemma throughConnected_iff (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] (u v : S) :
    ThroughConnected G u v ↔ ∃ w : G.Walk u v, ∀ s ∈ w.support, IsThroughStation G s := Iff.rfl

section CorridorAPI

variable {G : SimpleGraph S} [Fintype S] [DecidableRel G.Adj]

/-- Junction stations and through stations are disjoint. -/
theorem not_isJunction_of_isThrough {s : S} (h : IsThroughStation G s) : ¬ IsJunctionStation G s :=
  by rw [isThroughStation_iff] at h; rw [isJunctionStation_iff]; omega

lemma ThroughConnected.left_isThrough {u v : S} (h : ThroughConnected G u v) :
    IsThroughStation G u := let ⟨w, hw⟩ := h; hw u w.start_mem_support

lemma ThroughConnected.right_isThrough {u v : S} (h : ThroughConnected G u v) :
    IsThroughStation G v := let ⟨w, hw⟩ := h; hw v w.end_mem_support

theorem ThroughConnected.refl {u : S} (hu : IsThroughStation G u) : ThroughConnected G u u :=
  ⟨.nil, fun s hs ↦ by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hs; exact hs ▸ hu⟩

theorem ThroughConnected.symm {u v : S} (h : ThroughConnected G u v) : ThroughConnected G v u :=
  let ⟨w, hw⟩ := h
  ⟨w.reverse, fun s hs ↦ hw s (by simpa [SimpleGraph.Walk.support_reverse] using hs)⟩

theorem ThroughConnected.trans {u v z : S} (h₁ : ThroughConnected G u v)
    (h₂ : ThroughConnected G v z) : ThroughConnected G u z :=
  let ⟨w₁, hw₁⟩ := h₁; let ⟨w₂, hw₂⟩ := h₂
  ⟨w₁.append w₂, fun s hs ↦
    ((SimpleGraph.Walk.mem_support_append_iff w₁ w₂).mp hs).elim (hw₁ s) (hw₂ s)⟩

theorem ThroughConnected.of_adj {u v : S} (hadj : G.Adj u v) (hu : IsThroughStation G u)
    (hv : IsThroughStation G v) : ThroughConnected G u v :=
  ⟨.cons hadj .nil, fun s hs ↦ by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> assumption⟩

/-- **Corridor exit theorem (Section 5.3).** Any walk leaving a through station `u` for a
non-through station `v` visits a bounding junction station `j` adjacent to a through station `t`
in `u`'s corridor (`ThroughConnected G u t`). -/
theorem exists_bounding_junction_of_walk_exit {u v : S} (hu : IsThroughStation G u)
    (hv : ¬ IsThroughStation G v) (w : G.Walk u v) :
    ∃ t j : S, t ∈ w.support ∧ j ∈ w.support ∧
      ThroughConnected G u t ∧ G.Adj t j ∧ IsJunctionStation G j := by
  induction w with
  | nil => exact absurd hu hv
  | @cons a x b hadj w' ih =>
    by_cases hx : IsThroughStation G x
    · obtain ⟨t, j, ht, hj, hxt, hadj_tj, hjunc⟩ := ih hx hv
      exact ⟨t, j, List.mem_cons_of_mem _ ht, List.mem_cons_of_mem _ hj,
        (ThroughConnected.of_adj hadj hu hx).trans hxt, hadj_tj, hjunc⟩
    · have hdeg_pos : 0 < G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G x a).mpr hadj.symm⟩
      have hjunc : IsJunctionStation G x := by
        rw [isThroughStation_iff] at hx; rw [isJunctionStation_iff]; omega
      exact ⟨a, x, List.mem_cons_self, List.mem_cons_of_mem _ w'.start_mem_support,
        ThroughConnected.refl hu, hadj, hjunc⟩

end CorridorAPI

/-- A station `s` is *active* under demand matrix `D` if it originates or receives positive
passenger demand. -/
def stationActive (D : S → S → ℝ) (s : S) : Prop := (∃ d, 0 < D s d) ∨ (∃ o, 0 < D o s)

@[simp] lemma stationActive_iff (D : S → S → ℝ) (s : S) :
    stationActive D s ↔ (∃ d, 0 < D s d) ∨ (∃ o, 0 < D o s) := Iff.rfl

/-- Finite set of active through stations under PTN `G` and demand matrix `D`. -/
noncomputable def activeThroughStations (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj]
    (D : S → S → ℝ) : Finset S := by
  classical
  exact Finset.univ.filter fun s ↦ IsThroughStation G s ∧ stationActive D s

lemma mem_activeThroughStations_iff {G : SimpleGraph S} [Fintype S] [DecidableRel G.Adj]
    {D : S → S → ℝ} {s : S} :
    s ∈ activeThroughStations G D ↔ IsThroughStation G s ∧ stationActive D s := by
  classical
  simp [activeThroughStations]

/-- Demand matrix obtained by aggregating all demand originating at or destined for `s₁` onto
`s₂`, zeroing all entries incident to `s₁` and the diagonal `(s₂, s₂)`. -/
def aggregateStation [DecidableEq S] (D : S → S → ℝ) (s₁ s₂ : S) (x y : S) : ℝ :=
  if x = s₁ ∨ y = s₁ ∨ (x = s₂ ∧ y = s₂) then 0
  else if x = s₂ then D s₂ y + D s₁ y
  else if y = s₂ then D x s₂ + D x s₁
  else D x y

lemma aggregateStation_def [DecidableEq S] (D : S → S → ℝ) (s₁ s₂ x y : S) :
    aggregateStation D s₁ s₂ x y =
      (if x = s₁ ∨ y = s₁ ∨ (x = s₂ ∧ y = s₂) then 0
       else if x = s₂ then D s₂ y + D s₁ y
       else if y = s₂ then D x s₂ + D x s₁
       else D x y) := rfl

lemma isDemandMatrix_aggregateStation [DecidableEq S] {D : S → S → ℝ}
    (hD : IsDemandMatrix D) (s₁ s₂ : S) : IsDemandMatrix (aggregateStation D s₁ s₂) := by
  refine ⟨fun x y ↦ ?_, fun s ↦ ?_⟩
  · rw [aggregateStation_def]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hD.1 s₂ y) (hD.1 s₁ y)
    · exact add_nonneg (hD.1 x s₂) (hD.1 x s₁)
    · exact hD.1 x y
  · rw [aggregateStation_def]
    by_cases h1 : s = s₁; · simp [h1]
    by_cases h2 : s = s₂; · simp [h2]
    simp [h1, h2, hD.2 s]

lemma not_stationActive_aggregateStation_src [DecidableEq S] (D : S → S → ℝ) (s₁ s₂ : S) :
    ¬ stationActive (aggregateStation D s₁ s₂) s₁ := by
  rw [stationActive_iff]; rintro (⟨d, hd⟩ | ⟨o, ho⟩) <;> simp [aggregateStation_def] at *

lemma activeThroughStations_aggregateStation_subset {G : SimpleGraph S} [Fintype S]
    [DecidableRel G.Adj] [DecidableEq S] {D : S → S → ℝ} {s₁ s₂ : S}
    (hact₂ : stationActive D s₂) :
    activeThroughStations G (aggregateStation D s₁ s₂) ⊆
      (activeThroughStations G D).erase s₁ := by
  intro s hs; rw [mem_activeThroughStations_iff] at hs
  have hs₁ : s ≠ s₁ := fun heq ↦ not_stationActive_aggregateStation_src D s₁ s₂ (heq ▸ hs.2)
  refine Finset.mem_erase.mpr ⟨hs₁, mem_activeThroughStations_iff.mpr ⟨hs.1, ?_⟩⟩
  by_cases hs₂ : s = s₂; · exact hs₂ ▸ hact₂
  rcases hs.2 with ⟨d, hd⟩ | ⟨o, ho⟩
  · rw [aggregateStation_def] at hd
    by_cases hd₁ : d = s₁; · simp [hd₁] at hd
    by_cases hd₂ : d = s₂
    · have h21 : s₂ ≠ s₁ := hd₂ ▸ hd₁
      have hd' : 0 < D s s₂ + D s s₁ := by simpa [hs₁, hs₂, hd₂, h21] using hd
      by_cases hds : 0 < D s s₂; · exact Or.inl ⟨s₂, hds⟩
      exact Or.inl ⟨s₁, by linarith⟩
    · exact Or.inl ⟨d, by simpa [hs₁, hs₂, hd₁, hd₂] using hd⟩
  · rw [aggregateStation_def] at ho
    by_cases ho₁ : o = s₁; · simp [ho₁] at ho
    by_cases ho₂ : o = s₂
    · have h21 : s₂ ≠ s₁ := ho₂ ▸ ho₁
      have ho' : 0 < D s₂ s + D s₁ s := by simpa [hs₁, hs₂, ho₂, h21] using ho
      by_cases hos : 0 < D s₂ s; · exact Or.inr ⟨s₂, hos⟩
      exact Or.inr ⟨s₁, by linarith⟩
    · exact Or.inr ⟨o, by simpa [hs₁, hs₂, ho₁, ho₂] using ho⟩

lemma sum_aggregateStation [Fintype S] [DecidableEq S] {D : S → S → ℝ}
    (hD : IsDemandMatrix D) {s₁ s₂ : S} (h12 : s₁ ≠ s₂) :
    ∑ x, ∑ y, aggregateStation D s₁ s₂ x y + D s₁ s₂ + D s₂ s₁ = ∑ x, ∑ y, D x y := by
  have hrow_s₁ : ∑ y, aggregateStation D s₁ s₂ s₁ y = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by simp [aggregateStation_def]
  have hrow_s₂ : ∑ y, aggregateStation D s₁ s₂ s₂ y + D s₁ s₂ + D s₂ s₁ =
      ∑ y, D s₂ y + ∑ y, D s₁ y := by
    have hpt : ∀ y : S, aggregateStation D s₁ s₂ s₂ y =
        D s₂ y + D s₁ y - (if y = s₁ then D s₂ s₁ else 0) - (if y = s₂ then D s₁ s₂ else 0) :=
      fun y ↦ by
        rw [aggregateStation_def]
        by_cases hy₁ : y = s₁; · rw [hy₁]; simp [h12, h12.symm, hD.2 s₁]
        by_cases hy₂ : y = s₂; · rw [hy₂]; simp [h12.symm, hD.2 s₂]
        simp [h12.symm, hy₁, hy₂]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hrow_other : ∀ x : S, x ≠ s₁ → x ≠ s₂ →
      ∑ y, aggregateStation D s₁ s₂ x y = ∑ y, D x y := fun x hx₁ hx₂ ↦ by
    have hpt : ∀ y : S, aggregateStation D s₁ s₂ x y =
        D x y - (if y = s₁ then D x s₁ else 0) + (if y = s₂ then D x s₁ else 0) := fun y ↦ by
      rw [aggregateStation_def]
      by_cases hy₁ : y = s₁; · rw [hy₁]; simp [hx₁, h12]
      by_cases hy₂ : y = s₂; · rw [hy₂]; simp [hx₁, hx₂, h12.symm]
      simp [hx₁, hx₂, hy₁, hy₂]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hsplit : ∀ f : S → ℝ,
      ∑ x : S, f x = f s₁ + f s₂ + ∑ x ∈ (Finset.univ.erase s₁).erase s₂, f x := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ s₁),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩), add_assoc]
  rw [hsplit (fun x ↦ ∑ y, aggregateStation D s₁ s₂ x y), hsplit (fun x ↦ ∑ y, D x y), hrow_s₁]
  have hrem : ∑ x ∈ (Finset.univ.erase s₁).erase s₂, ∑ y, aggregateStation D s₁ s₂ x y =
      ∑ x ∈ (Finset.univ.erase s₁).erase s₂, ∑ y, D x y :=
    Finset.sum_congr rfl fun x hx ↦
      hrow_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [hrem]; linarith

/-- One through-station aggregation step (Section 5.3): picks two distinct active stations
`s₁ ≠ s₂` in the same through-station corridor (`ThroughConnected G s₁ s₂`) and redirects all
demand incident to `s₁` onto `s₂`. -/
def IsThroughAggStep (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] [DecidableEq S]
    (D D' : S → S → ℝ) : Prop :=
  ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ ThroughConnected G s₁ s₂ ∧ stationActive D s₁ ∧ stationActive D s₂ ∧
    D' = aggregateStation D s₁ s₂

lemma isThroughAggStep_iff (G : SimpleGraph S) [Fintype S] [DecidableRel G.Adj] [DecidableEq S]
    (D D' : S → S → ℝ) :
    IsThroughAggStep G D D' ↔
      ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ ThroughConnected G s₁ s₂ ∧ stationActive D s₁ ∧ stationActive D s₂ ∧
        D' = aggregateStation D s₁ s₂ := Iff.rfl

section ThroughAggStepAPI

variable {G : SimpleGraph S} [Fintype S] [DecidableRel G.Adj] [DecidableEq S]

/-- Through-station aggregation preserves demand-matrix validity. -/
theorem IsThroughAggStep.isDemandMatrix {D D' : S → S → ℝ} (h : IsThroughAggStep G D D')
    (hD : IsDemandMatrix D) : IsDemandMatrix D' := by
  rcases h with ⟨s₁, s₂, _, _, _, _, rfl⟩; exact isDemandMatrix_aggregateStation hD s₁ s₂

/-- Every aggregation step deactivates its source through station `s₁` and restricts the set of
active through stations into `(activeThroughStations G D).erase s₁`. -/
theorem IsThroughAggStep.not_stationActive_src {D D' : S → S → ℝ} (h : IsThroughAggStep G D D') :
    ∃ s₁ ∈ activeThroughStations G D, ¬ stationActive D' s₁ ∧
      activeThroughStations G D' ⊆ (activeThroughStations G D).erase s₁ := by
  rcases h with ⟨s₁, s₂, _, hconn, hact₁, hact₂, rfl⟩
  exact ⟨s₁, mem_activeThroughStations_iff.mpr ⟨hconn.left_isThrough, hact₁⟩,
    not_stationActive_aggregateStation_src D s₁ s₂,
    activeThroughStations_aggregateStation_subset hact₂⟩

/-- Every through-station aggregation step strictly decreases the number of active through
stations. -/
theorem IsThroughAggStep.activeThrough_card_lt {D D' : S → S → ℝ} (h : IsThroughAggStep G D D') :
    (activeThroughStations G D').card < (activeThroughStations G D).card := by
  obtain ⟨s₁, hs₁, _, hsub⟩ := h.not_stationActive_src
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hs₁)

/-- Exact total-demand accounting for a through-station aggregation step: total demand drops by
precisely the intra-pair demand `D s₁ s₂ + D s₂ s₁`. -/
theorem IsThroughAggStep.totalDemand_eq {D D' : S → S → ℝ} (h : IsThroughAggStep G D D')
    (hD : IsDemandMatrix D) :
    ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ ThroughConnected G s₁ s₂ ∧
      ∑ x, ∑ y, D' x y + D s₁ s₂ + D s₂ s₁ = ∑ x, ∑ y, D x y := by
  rcases h with ⟨s₁, s₂, h12, hconn, _, _, rfl⟩
  exact ⟨s₁, s₂, h12, hconn, sum_aggregateStation hD h12⟩

/-- **Finite termination of through-station aggregation (Section 5.3).** Starting from any valid OD
demand matrix `D`, iterated through-station aggregation terminates in at most
`(activeThroughStations G D).card ≤ Fintype.card S` steps at a valid demand matrix `D*` in which
every through-station corridor contains at most one active through station. -/
theorem exists_throughAggregation_terminal {D : S → S → ℝ} (hD : IsDemandMatrix D) :
    ∃ (D_term : S → S → ℝ) (n : ℕ) (chain : Fin (n + 1) → (S → S → ℝ)),
      n ≤ (activeThroughStations G D).card ∧
      (activeThroughStations G D).card ≤ Fintype.card S ∧
      chain 0 = D ∧
      chain (Fin.last n) = D_term ∧
      (∀ i : Fin n, IsThroughAggStep G (chain i.castSucc) (chain i.succ)) ∧
      Relation.ReflTransGen (IsThroughAggStep G) D D_term ∧
      IsDemandMatrix D_term ∧
      (∀ u v, ThroughConnected G u v →
        stationActive D_term u → stationActive D_term v → u = v) := by
  have hcard_le : ∀ D₀ : S → S → ℝ, (activeThroughStations G D₀).card ≤ Fintype.card S :=
    fun D₀ ↦ Finset.card_le_univ _
  induction hk : (activeThroughStations G D).card using Nat.strong_induction_on generalizing D with
  | _ k ih =>
    by_cases hstep : ∃ D', IsThroughAggStep G D D'
    · obtain ⟨D', hDD'⟩ := hstep
      have hlt : (activeThroughStations G D').card < k := hk ▸ hDD'.activeThrough_card_lt
      obtain ⟨D_term, n, chain, hn, _, h0, hlast, hsteps, hrtg, hDt, huniq⟩ :=
        ih (activeThroughStations G D').card hlt (hDD'.isDemandMatrix hD) rfl
      let chain' : Fin (n + 1 + 1) → (S → S → ℝ) := Fin.cons D chain
      refine ⟨D_term, n + 1, chain', by omega, hk ▸ hcard_le D, rfl,
        by simpa [chain', Fin.cons_last] using hlast,
        fun i ↦ Fin.cases (by simpa [chain', h0] using hDD')
          (fun j ↦ by simpa [chain'] using hsteps j) i,
        Relation.ReflTransGen.head hDD' hrtg, hDt, huniq⟩
    · refine ⟨D, 0, fun _ ↦ D, Nat.zero_le _, hk ▸ hcard_le D, rfl, rfl,
        fun i ↦ Fin.elim0 i, Relation.ReflTransGen.refl, hD, fun u v hconn hu hv ↦ ?_⟩
      by_contra huv
      exact hstep ⟨aggregateStation D u v, u, v, huv, hconn, hu, hv, rfl⟩

end ThroughAggStepAPI

private def fiveStationEdge (a b : Fin 5) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (b == 0 && (a == 1 || a == 2 || a == 3)) ||
  (a == 3 && b == 4) || (a == 4 && b == 3)

private def fiveStationPTN : SimpleGraph (Fin 5) where
  Adj a b := fiveStationEdge a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelFiveStationPTN : DecidableRel fiveStationPTN.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (fiveStationEdge a b = true))

private def fiveStationDemand (o d : Fin 5) : ℝ :=
  if o = 3 ∧ d = 1 then 2
  else if o = 4 ∧ d = 2 then 3
  else 0

/-- Unconditional non-degenerate 5-station witness for corridor exit
(`exists_bounding_junction_of_walk_exit`) and through-station demand aggregation
(`IsThroughAggStep`), with undirected edges `0-1`, `0-2`, `0-3`, `3-4` and demand `D 3 1 = 2`,
`D 4 2 = 3`. -/
theorem exists_nontrivial_throughAggStep :
    ∃ (G : SimpleGraph (Fin 5)) (D D' : Fin 5 → Fin 5 → ℝ) (w : G.Walk 4 0),
      ∀ [DecidableRel G.Adj],
        G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 0 3 ∧ G.Adj 3 4 ∧
        G.degree 0 = 3 ∧ G.degree 1 = 1 ∧ G.degree 2 = 1 ∧ G.degree 3 = 2 ∧ G.degree 4 = 1 ∧
        IsJunctionStation G 0 ∧ IsThroughStation G 3 ∧ IsThroughStation G 4 ∧
        ThroughConnected G 3 4 ∧
        (∃ t j : Fin 5, t ∈ w.support ∧ j ∈ w.support ∧
          ThroughConnected G 4 t ∧ G.Adj t j ∧ IsJunctionStation G j ∧ j = 0) ∧
        D 3 1 = 2 ∧ D 4 2 = 3 ∧
        (∀ o d, (o, d) ≠ (3, 1) → (o, d) ≠ (4, 2) → D o d = 0) ∧
        IsDemandMatrix D ∧ (activeThroughStations G D).card = 4 ∧
        D' = aggregateStation D 4 3 ∧
        IsThroughAggStep G D D' ∧ IsDemandMatrix D' ∧ ¬ stationActive D' 4 ∧
        (activeThroughStations G D').card = 3 ∧
        (activeThroughStations G D').card < (activeThroughStations G D).card ∧
        D' 3 1 = 2 ∧ D' 3 2 = 3 := by
  have hadj43 : fiveStationPTN.Adj 4 3 := by decide
  have hadj30 : fiveStationPTN.Adj 3 0 := by decide
  let w : fiveStationPTN.Walk 4 0 := .cons hadj43 (.cons hadj30 .nil)
  refine ⟨fiveStationPTN, fiveStationDemand, aggregateStation fiveStationDemand 4 3, w, ?_⟩
  intro dec
  have hdec : dec = instDecidableRelFiveStationPTN := Subsingleton.elim _ _
  subst hdec
  have hadj01 : fiveStationPTN.Adj 0 1 := by decide
  have hadj02 : fiveStationPTN.Adj 0 2 := by decide
  have hadj03 : fiveStationPTN.Adj 0 3 := by decide
  have hadj34 : fiveStationPTN.Adj 3 4 := by decide
  have hdeg0 : fiveStationPTN.degree 0 = 3 := by decide
  have hdeg1 : fiveStationPTN.degree 1 = 1 := by decide
  have hdeg2 : fiveStationPTN.degree 2 = 1 := by decide
  have hdeg3 : fiveStationPTN.degree 3 = 2 := by decide
  have hdeg4 : fiveStationPTN.degree 4 = 1 := by decide
  have hjunc0 : IsJunctionStation fiveStationPTN 0 := by rw [isJunctionStation_iff, hdeg0]
  have hthr1 : IsThroughStation fiveStationPTN 1 := by
    rw [isThroughStation_iff]; exact Or.inl hdeg1
  have hthr2 : IsThroughStation fiveStationPTN 2 := by
    rw [isThroughStation_iff]; exact Or.inl hdeg2
  have hthr3 : IsThroughStation fiveStationPTN 3 := by
    rw [isThroughStation_iff]; exact Or.inr hdeg3
  have hthr4 : IsThroughStation fiveStationPTN 4 := by
    rw [isThroughStation_iff]; exact Or.inl hdeg4
  have hconn34 : ThroughConnected fiveStationPTN 3 4 :=
    ThroughConnected.of_adj hadj34 hthr3 hthr4
  have hnot0 : ¬ IsThroughStation fiveStationPTN 0 :=
    fun h ↦ not_isJunction_of_isThrough h hjunc0
  obtain ⟨t, j, ht, hj, hconn4t, hadj_tj, hjunc_j⟩ :=
    exists_bounding_junction_of_walk_exit hthr4 hnot0 w
  have hj0 : j = 0 := by
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact absurd hjunc_j (not_isJunction_of_isThrough hthr4)
    · exact absurd hjunc_j (not_isJunction_of_isThrough hthr3)
    · rfl
  have hD31 : fiveStationDemand 3 1 = 2 := by norm_num [fiveStationDemand]
  have hD42 : fiveStationDemand 4 2 = 3 := by norm_num [fiveStationDemand]
  have hDother : ∀ o d : Fin 5, (o, d) ≠ (3, 1) → (o, d) ≠ (4, 2) →
      fiveStationDemand o d = 0 := by
    intro o d h31 h42
    dsimp [fiveStationDemand]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1.1 h1.2) h31
    · exact absurd (Prod.ext h2.1 h2.2) h42
    · rfl
  have hD : IsDemandMatrix fiveStationDemand := by
    rw [isDemandMatrix_iff]
    refine ⟨fun o d ↦ ?_, fun s ↦ ?_⟩
    · dsimp [fiveStationDemand]; split_ifs <;> norm_num
    · fin_cases s <;> simp [fiveStationDemand]
  have hact1 : stationActive fiveStationDemand 1 := Or.inr ⟨3, by linarith⟩
  have hact2 : stationActive fiveStationDemand 2 := Or.inr ⟨4, by linarith⟩
  have hact3 : stationActive fiveStationDemand 3 := Or.inl ⟨1, by linarith⟩
  have hact4 : stationActive fiveStationDemand 4 := Or.inl ⟨2, by linarith⟩
  have hsetD : activeThroughStations fiveStationPTN fiveStationDemand = {1, 2, 3, 4} := by
    ext s
    rw [mem_activeThroughStations_iff]
    fin_cases s
    · exact ⟨fun h ↦ absurd h.1 hnot0, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr1, hact1⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr2, hact2⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr3, hact3⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr4, hact4⟩⟩
  have hcardD : (activeThroughStations fiveStationPTN fiveStationDemand).card = 4 := by
    rw [hsetD]; decide
  have hstep : IsThroughAggStep fiveStationPTN fiveStationDemand
      (aggregateStation fiveStationDemand 4 3) :=
    ⟨4, 3, by decide, hconn34.symm, hact4, hact3, rfl⟩
  have hD' : IsDemandMatrix (aggregateStation fiveStationDemand 4 3) := hstep.isDemandMatrix hD
  have hnact4' : ¬ stationActive (aggregateStation fiveStationDemand 4 3) 4 :=
    not_stationActive_aggregateStation_src fiveStationDemand 4 3
  have hD'31 : aggregateStation fiveStationDemand 4 3 3 1 = 2 := by
    simp [aggregateStation_def, fiveStationDemand]
  have hD'32 : aggregateStation fiveStationDemand 4 3 3 2 = 3 := by
    simp [aggregateStation_def, fiveStationDemand]
  have hact1' : stationActive (aggregateStation fiveStationDemand 4 3) 1 :=
    Or.inr ⟨3, by linarith⟩
  have hact2' : stationActive (aggregateStation fiveStationDemand 4 3) 2 :=
    Or.inr ⟨3, by linarith⟩
  have hact3' : stationActive (aggregateStation fiveStationDemand 4 3) 3 :=
    Or.inl ⟨1, by linarith⟩
  have hsetD' :
      activeThroughStations fiveStationPTN (aggregateStation fiveStationDemand 4 3) =
        {1, 2, 3} := by
    ext s
    rw [mem_activeThroughStations_iff]
    fin_cases s
    · exact ⟨fun h ↦ absurd h.1 hnot0, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr1, hact1'⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr2, hact2'⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hthr3, hact3'⟩⟩
    · exact ⟨fun h ↦ absurd h.2 hnact4', fun h ↦ absurd h (by decide)⟩
  have hcardD' :
      (activeThroughStations fiveStationPTN (aggregateStation fiveStationDemand 4 3)).card = 3 := by
    rw [hsetD']; decide
  exact ⟨hadj01, hadj02, hadj03, hadj34, hdeg0, hdeg1, hdeg2, hdeg3, hdeg4,
    hjunc0, hthr3, hthr4, hconn34, ⟨t, j, ht, hj, hconn4t, hadj_tj, hjunc_j, hj0⟩,
    hD31, hD42, hDother, hD, hcardD, rfl, hstep, hD', hnact4', hcardD', by omega, hD'31, hD'32⟩

end ThroughStationAggregation

end Papers.arxiv_2606_24386
