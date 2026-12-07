module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Routing for the Path Connector Lemma

This module formalizes the deterministic robust-expansion routing half of Section 5.2 (Claim 5.2
and property **B3** of Lemma `path_connecter`) of Chase Wilson's "Rainbow paths in directed
graphs" (`arXiv:2609.06706`):

- Iterated robust out-neighborhoods `iterRobustOut` (`N_{i, u}`) and two-arc color-conflict sets
  `colorConflictSet` (`C_{u, w}`), `heavyConflictOut` (`H_u`), and `heavyConflictIn` (`F_v`).
- Deterministic sample goodness `IsPathConnecterSample` encoding properties **B1**, **B2**, and
  **B3** of Lemma `path_connecter`.
- Deterministic short rainbow path routing (`claim_path_connecter` and `b3_of_claim`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_06706

open Finset

public section

section NeighborhoodAndConflictDefs

variable {V α : Type*} [Fintype V]

/-- Iterated robust out-neighborhoods `N_{i, u}`: `N_{0, u} = N^+(u)` and
`N_{i+1, u} = N_{i, u} ∪ RN^+_{ν, G}(N_{i, u})`. -/
noncomputable def iterRobustOut (G : Digraph V) (ν : ℝ) (u : V) : ℕ → Finset V
  | 0 => by classical exact Finset.univ.filter fun w ↦ G.Adj u w
  | i + 1 => by
    classical
    let prev := iterRobustOut G ν u i
    exact prev ∪ G.robustOutNeighborhood ν prev

/-- Membership in `iterRobustOut G ν u 0` is adjacency `G.Adj u w`. -/
@[simp] theorem mem_iterRobustOut_zero_iff {G : Digraph V} {ν : ℝ} {u w : V} :
    w ∈ iterRobustOut G ν u 0 ↔ G.Adj u w := by
  classical
  simp [iterRobustOut]

/-- Membership in `iterRobustOut G ν u (i + 1)`. -/
theorem mem_iterRobustOut_succ_iff {G : Digraph V} {ν : ℝ} {u w : V} {i : ℕ} :
    w ∈ iterRobustOut G ν u (i + 1) ↔
      w ∈ iterRobustOut G ν u i ∨ w ∈ G.robustOutNeighborhood ν (iterRobustOut G ν u i) := by
  classical
  simp [iterRobustOut]

/-- `iterRobustOut` is monotone in the step index. -/
theorem iterRobustOut_mono (G : Digraph V) (ν : ℝ) (u : V) {i j : ℕ} (hij : i ≤ j) :
    iterRobustOut G ν u i ⊆ iterRobustOut G ν u j := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro w hw
    exact mem_iterRobustOut_succ_iff.mpr (Or.inl (ih hw))

/-- Cardinality of `iterRobustOut G ν u 0` equals `G.outDegree u`. -/
theorem card_iterRobustOut_zero (G : Digraph V) (ν : ℝ) (u : V) :
    #(iterRobustOut G ν u 0) = G.outDegree u := by
  classical
  rw [Digraph.outDegree_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [Digraph.mem_outNeighborSet_iff]

/-- Every element in `iterRobustOut G ν u m \ iterRobustOut G ν u 0` belongs to
`G.robustOutNeighborhood ν (iterRobustOut G ν u j)` for some `j < m`. -/
theorem exists_mem_robustOutNeighborhood_of_mem_sdiff [DecidableEq V] {G : Digraph V} {ν : ℝ}
    {u w : V} {m : ℕ} (hw : w ∈ iterRobustOut G ν u m \ iterRobustOut G ν u 0) :
    ∃ j < m, w ∈ G.robustOutNeighborhood ν (iterRobustOut G ν u j) := by
  induction m with
  | zero => simp at hw
  | succ m ih =>
    have ⟨hwm1, hwnot0⟩ := Finset.mem_sdiff.mp hw
    rcases mem_iterRobustOut_succ_iff.mp hwm1 with hwm | hwrob
    · obtain ⟨j, hjm, hj⟩ := ih (Finset.mem_sdiff.mpr ⟨hwm, hwnot0⟩)
      exact ⟨j, Nat.lt_succ_of_lt hjm, hj⟩
    · exact ⟨m, Nat.lt_succ_self m, hwrob⟩

/-- Two-arc monochromatic middle-vertex set `C_{u, w} = {x ∈ V : G.Adj u x ∧ G.Adj x w ∧
c u x = c x w}`. -/
noncomputable def colorConflictSet (G : Digraph V) (c : V → V → α) (u w : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ G.Adj u x ∧ G.Adj x w ∧ c u x = c x w

/-- Membership characterization of `colorConflictSet`. -/
@[simp] theorem mem_colorConflictSet_iff {G : Digraph V} {c : V → V → α} {u w x : V} :
    x ∈ colorConflictSet G c u w ↔ G.Adj u x ∧ G.Adj x w ∧ c u x = c x w := by
  classical
  simp [colorConflictSet]

/-- Heavy out-conflict set `H_u = {w ∈ V : √|V| ≤ #C_{u, w}}`. -/
noncomputable def heavyConflictOut (G : Digraph V) (c : V → V → α) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦
    Real.sqrt (Fintype.card V : ℝ) ≤ (#(colorConflictSet G c u w) : ℝ)

/-- Membership characterization of `heavyConflictOut`. -/
@[simp] theorem mem_heavyConflictOut_iff {G : Digraph V} {c : V → V → α} {u w : V} :
    w ∈ heavyConflictOut G c u ↔
      Real.sqrt (Fintype.card V : ℝ) ≤ (#(colorConflictSet G c u w) : ℝ) := by
  classical
  simp [heavyConflictOut]

/-- Heavy in-conflict set `F_v = {w ∈ V : v ∈ H_w}`. -/
noncomputable def heavyConflictIn (G : Digraph V) (c : V → V → α) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ v ∈ heavyConflictOut G c w

/-- Membership characterization of `heavyConflictIn`. -/
@[simp] theorem mem_heavyConflictIn_iff {G : Digraph V} {c : V → V → α} {v w : V} :
    w ∈ heavyConflictIn G c v ↔ v ∈ heavyConflictOut G c w := by
  classical
  simp [heavyConflictIn]

/-- Under a proper arc coloring on `n ≥ 1` vertices, `#(heavyConflictOut G c u) ≤ √n`. -/
theorem card_heavyConflictOut_le_sqrt [Nonempty V] {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) (u : V) :
    (#(heavyConflictOut G c u) : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdisj : Set.PairwiseDisjoint (heavyConflictOut G c u : Set V)
      (fun w ↦ colorConflictSet G c u w) := by
    intro w₁ _ w₂ _ hne
    change Disjoint (colorConflictSet G c u w₁) (colorConflictSet G c u w₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_colorConflictSet_iff] at hx₁ hx₂
    exact hne (hc.out_inj hx₁.2.1 hx₂.2.1 (hx₁.2.2.symm.trans hx₂.2.2))
  have hsum_le : ∑ w ∈ heavyConflictOut G c u, #(colorConflictSet G c u w) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hlow : (#(heavyConflictOut G c u) : ℝ) * Real.sqrt n ≤
      ∑ w ∈ heavyConflictOut G c u, (#(colorConflictSet G c u w) : ℝ) := by
    calc (#(heavyConflictOut G c u) : ℝ) * Real.sqrt n
        = ∑ _w ∈ heavyConflictOut G c u, Real.sqrt n := by simp
      _ ≤ ∑ w ∈ heavyConflictOut G c u, (#(colorConflictSet G c u w) : ℝ) :=
          Finset.sum_le_sum fun w hw ↦ mem_heavyConflictOut_iff.mp hw
  have hsum_leR : ∑ w ∈ heavyConflictOut G c u, (#(colorConflictSet G c u w) : ℝ) ≤ n := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hsum_le
  have hsq_eq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (le_of_lt hn_pos)
  exact le_of_mul_le_mul_right (by linarith) hsq_pos

/-- Under a proper arc coloring on `n ≥ 1` vertices, `#(heavyConflictIn G c v) ≤ √n`. -/
theorem card_heavyConflictIn_le_sqrt [Nonempty V] {G : Digraph V} {c : V → V → α}
    (hc : IsProperArcColoring G c) (v : V) :
    (#(heavyConflictIn G c v) : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdisj : Set.PairwiseDisjoint (heavyConflictIn G c v : Set V)
      (fun u ↦ colorConflictSet G c u v) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (colorConflictSet G c u₁ v) (colorConflictSet G c u₂ v)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_colorConflictSet_iff] at hx₁ hx₂
    exact hne (hc.in_inj hx₁.1 hx₂.1 (hx₁.2.2.trans hx₂.2.2.symm))
  have hsum_le : ∑ u ∈ heavyConflictIn G c v, #(colorConflictSet G c u v) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hlow : (#(heavyConflictIn G c v) : ℝ) * Real.sqrt n ≤
      ∑ u ∈ heavyConflictIn G c v, (#(colorConflictSet G c u v) : ℝ) := by
    calc (#(heavyConflictIn G c v) : ℝ) * Real.sqrt n
        = ∑ _u ∈ heavyConflictIn G c v, Real.sqrt n := by simp
      _ ≤ ∑ u ∈ heavyConflictIn G c v, (#(colorConflictSet G c u v) : ℝ) :=
          Finset.sum_le_sum fun u hu ↦ mem_heavyConflictOut_iff.mp (mem_heavyConflictIn_iff.mp hu)
  have hsum_leR : ∑ u ∈ heavyConflictIn G c v, (#(colorConflictSet G c u v) : ℝ) ≤ n := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hsum_le
  have hsq_eq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (le_of_lt hn_pos)
  exact le_of_mul_le_mul_right (by linarith) hsq_pos

/-- Conjunction of properties **B1**, **B2**, and **B3** of Lemma `path_connecter` for a pair
of subsets `(V₀, C₀)`. -/
def IsPathConnecterSample (G : Digraph V) (c : V → V → α) (ν τ p : ℝ) (M : ℕ)
    (V₀ : Finset V) (C₀ : Finset α) : Prop :=
  (#V₀ : ℝ) ≤ 2 * p * (Fintype.card V : ℝ) ∧
  (∀ v : V,
    (1 - 3 * p) * (G.outDegree v : ℝ) ≤
      (outDegreeVC G c v (V₀ : Set V)ᶜ (C₀ : Set α)ᶜ : ℝ) ∧
    p ^ 2 * (G.outDegree v : ℝ) / 3 ≤
      (outDegreeVC G c v (V₀ : Set V) (C₀ : Set α) : ℝ)) ∧
  (∀ u v : V, u ≠ v →
    (τ + ν) * (Fintype.card V : ℝ) ≤ (G.inDegree v : ℝ) →
    ∀ (V₁ : Finset V) (C₁ : Finset α), #V₁ ≤ M → #C₁ ≤ M →
      ∃ P : List V,
        IsRainbowPathFromTo G c P u v ∧
        (pathLength P : ℝ) ≤ ν⁻¹ + 1 ∧
        (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
        (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁))

/-- Definitional unfolding of `IsPathConnecterSample`. -/
lemma isPathConnecterSample_def (G : Digraph V) (c : V → V → α) (ν τ p : ℝ) (M : ℕ)
    (V₀ : Finset V) (C₀ : Finset α) :
    IsPathConnecterSample G c ν τ p M V₀ C₀ =
      ((#V₀ : ℝ) ≤ 2 * p * (Fintype.card V : ℝ) ∧
      (∀ v : V,
        (1 - 3 * p) * (G.outDegree v : ℝ) ≤
          (outDegreeVC G c v (V₀ : Set V)ᶜ (C₀ : Set α)ᶜ : ℝ) ∧
        p ^ 2 * (G.outDegree v : ℝ) / 3 ≤
          (outDegreeVC G c v (V₀ : Set V) (C₀ : Set α) : ℝ)) ∧
      (∀ u v : V, u ≠ v →
        (τ + ν) * (Fintype.card V : ℝ) ≤ (G.inDegree v : ℝ) →
        ∀ (V₁ : Finset V) (C₁ : Finset α), #V₁ ≤ M → #C₁ ≤ M →
          ∃ P : List V,
            IsRainbowPathFromTo G c P u v ∧
            (pathLength P : ℝ) ≤ ν⁻¹ + 1 ∧
            (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
            (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁))) := by rfl

/-- Characterization of `IsPathConnecterSample`. -/
@[simp] theorem isPathConnecterSample_iff {G : Digraph V} {c : V → V → α} {ν τ p : ℝ} {M : ℕ}
    {V₀ : Finset V} {C₀ : Finset α} :
    IsPathConnecterSample G c ν τ p M V₀ C₀ ↔
      (#V₀ : ℝ) ≤ 2 * p * (Fintype.card V : ℝ) ∧
      (∀ v : V,
        (1 - 3 * p) * (G.outDegree v : ℝ) ≤
          (outDegreeVC G c v (V₀ : Set V)ᶜ (C₀ : Set α)ᶜ : ℝ) ∧
        p ^ 2 * (G.outDegree v : ℝ) / 3 ≤
          (outDegreeVC G c v (V₀ : Set V) (C₀ : Set α) : ℝ)) ∧
      (∀ u v : V, u ≠ v →
        (τ + ν) * (Fintype.card V : ℝ) ≤ (G.inDegree v : ℝ) →
        ∀ (V₁ : Finset V) (C₁ : Finset α), #V₁ ≤ M → #C₁ ≤ M →
          ∃ P : List V,
            IsRainbowPathFromTo G c P u v ∧
            (pathLength P : ℝ) ≤ ν⁻¹ + 1 ∧
            (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
            (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁)) := by rfl

end NeighborhoodAndConflictDefs

section DeterministicRouting

private lemma IsRainbowPathFromTo.dirFromTo {V α : Type*} {G : Digraph V} {c : V → V → α}
    {P : List V} {u v : V} (h : IsRainbowPathFromTo G c P u v) :
    G.IsDirectedPathFromTo P u v :=
  (isRainbowPathFromTo_iff.mp h).1

private lemma IsRainbowPathFromTo.colors_nodup {V α : Type*} {G : Digraph V} {c : V → V → α}
    {P : List V} {u v : V} (h : IsRainbowPathFromTo G c P u v) :
    (pathColors c P).Nodup :=
  (isRainbowPathFromTo_iff.mp h).2

private lemma isRainbowPathFromTo_mk {V α : Type*} {G : Digraph V} {c : V → V → α}
    {P : List V} {u v : V} (hne : P ≠ []) (hnd : P.Nodup) (hch : P.IsChain G.Adj)
    (hhd : P.head? = some u) (hlast : P.getLast? = some v) (hcol : (pathColors c P).Nodup) :
    IsRainbowPathFromTo G c P u v :=
  isRainbowPathFromTo_iff.mpr
    ⟨Digraph.isDirectedPathFromTo_iff.mpr
      ⟨Digraph.isDirectedPath_iff.mpr ⟨hne, hnd, hch⟩, hhd, hlast⟩, hcol⟩

private lemma isRainbowPathFromTo_singleton {V α : Type*} (G : Digraph V) (c : V → V → α) (v : V) :
    IsRainbowPathFromTo G c [v] v v :=
  isRainbowPathFromTo_iff.mpr
    ⟨Digraph.isDirectedPathFromTo_iff.mpr ⟨G.isDirectedPath_singleton v, rfl, rfl⟩, by simp⟩

variable {V α : Type*} [Fintype V]

/-- Growth of `iterRobustOut` in a robust `(ν, τ)`-out-expander with minimum out-degree `≥ α n`
(`ν + τ ≤ α`). -/
private lemma card_iterRobustOut_ge [Nonempty V] {G : Digraph V} {ν τ α_deg : ℝ}
    (hν : 0 < ν) (hsum : ν + τ ≤ α_deg)
    (hrob : IsRobustExtOutExpander G ν τ)
    (hdeg : α_deg * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ)) (u : V) (j : ℕ) :
    min ((1 - τ) * (Fintype.card V : ℝ)) ((τ + ((j + 1 : ℕ) : ℝ) * ν) * (Fintype.card V : ℝ)) ≤
      (#(iterRobustOut G ν u j) : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have h0_ge : (τ + ν) * n ≤ (#(iterRobustOut G ν u 0) : ℝ) := by
    rw [card_iterRobustOut_zero]
    have hu := Digraph.real_le_minOutDegree_iff.mp hdeg u
    have hmul : (τ + ν) * n ≤ α_deg * n := mul_le_mul_of_nonneg_right (by linarith) hn_nn
    linarith
  induction j with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, one_mul]
    exact le_trans (min_le_right _ _) h0_ge
  | succ j ih =>
    set prev := iterRobustOut G ν u j
    have hsub : prev ⊆ iterRobustOut G ν u (j + 1) :=
      iterRobustOut_mono G ν u (Nat.le_succ j)
    have hprev_le : (#prev : ℝ) ≤ (#(iterRobustOut G ν u (j + 1)) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    by_cases hhigh : (1 - τ) * n ≤ (#prev : ℝ)
    · exact le_trans (min_le_left _ _) (le_trans hhigh hprev_le)
    · push Not at hhigh
      have hprev_low : τ * n ≤ (#prev : ℝ) := by
        have h0_sub : (#(iterRobustOut G ν u 0) : ℝ) ≤ (#prev : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (iterRobustOut_mono G ν u (Nat.zero_le j)))
        have hτ_le : τ * n ≤ (τ + ν) * n := mul_le_mul_of_nonneg_right (by linarith) hn_nn
        linarith
      have hexp := (isRobustExtOutExpander_iff.mp hrob) prev hprev_low (le_of_lt hhigh)
      have hncard : ((G.robustOutNeighborhood ν prev : Set V) \ (prev : Set V)).ncard =
          #(G.robustOutNeighborhood ν prev \ prev) := by
        rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
      rw [hncard] at hexp
      have hunion : iterRobustOut G ν u (j + 1) =
          prev ∪ (G.robustOutNeighborhood ν prev \ prev) := by
        ext w
        simp only [mem_iterRobustOut_succ_iff, Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hcard_add : #(iterRobustOut G ν u (j + 1)) =
          #prev + #(G.robustOutNeighborhood ν prev \ prev) := by
        rw [hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
      have hcardR : (#(iterRobustOut G ν u (j + 1)) : ℝ) =
          (#prev : ℝ) + (#(G.robustOutNeighborhood ν prev \ prev) : ℝ) := by
        exact_mod_cast hcard_add
      have hprev_j : (τ + ((j + 1 : ℕ) : ℝ) * ν) * n ≤ (#prev : ℝ) := by
        rcases min_cases ((1 - τ) * n) ((τ + ((j + 1 : ℕ) : ℝ) * ν) * n) with
          ⟨hmin, hlt⟩ | ⟨hmin, _⟩
        · linarith
        · rwa [← hmin]
      have hstep : (τ + ((j + 1 + 1 : ℕ) : ℝ) * ν) * n =
          (τ + ((j + 1 : ℕ) : ℝ) * ν) * n + ν * n := by
        push_cast; ring
      exact le_trans (min_le_right _ _) (by linarith)

/-- Reachability threshold ensuring `⌊1 / ν⌋ ≥ 2` and `v ∈ RN^+_{ν, G}(N_{⌊1/ν⌋ - 2, u})`. -/
noncomputable def expanderReachN0 (ν τ : ℝ) : ℕ :=
  let L := Nat.floor (1 / ν)
  let η := ((L + 1 : ℕ) : ℝ) * ν - 1
  max (Nat.ceil (2 / η) + 1)
    (max (if τ < 1 / 2 then Nat.ceil (2 / (1 - 2 * τ)) + 1 else 1)
      (if τ < ν then Nat.ceil (1 / (ν - τ)) + 1 else 1))

/-- In a loopless robust `(ν, τ)`-out-expander on `n ≥ expanderReachN0 ν τ` vertices with
`δ^+(G) ≥ α n` and `ν + τ ≤ α`, we have `2 ≤ ⌊1 / ν⌋` and every vertex `v` with
`deg^-(v) ≥ (τ + ν) n` belongs to `G.robustOutNeighborhood ν (iterRobustOut G ν u (⌊1/ν⌋ - 2))`. -/
private lemma mem_robustOutNeighborhood_floor_sub_two [Nonempty V] {G : Digraph V}
    {ν τ α_deg : ℝ}
    (hloop : G.IsLoopless) (hν : 0 < ν) (hτ : 0 < τ) (hsum : ν + τ ≤ α_deg)
    (hrob : IsRobustExtOutExpander G ν τ)
    (hdeg : α_deg * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hn : expanderReachN0 ν τ ≤ Fintype.card V)
    (u v : V) (hv : (τ + ν) * (Fintype.card V : ℝ) ≤ (G.inDegree v : ℝ)) :
    2 ≤ Nat.floor (1 / ν) ∧
      v ∈ G.robustOutNeighborhood ν (iterRobustOut G ν u (Nat.floor (1 / ν) - 2)) := by
  classical
  set n_nat := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  -- Show α_deg < 1 from looplessness
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg_lt_n : G.outDegree v₀ < n_nat := by
    rw [Digraph.outDegree_eq_ncard]
    have hsub : G.outNeighborSet v₀ ⊆ ((Finset.univ.erase v₀ : Finset V) : Set V) := by
      intro w hw
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.coe_univ, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
      exact fun heq ↦ hloop.not_adj_self v₀ (heq ▸ hw)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ] at hle
    have hpos_card : 0 < n_nat := Fintype.card_pos
    omega
  have hα_lt1 : α_deg < 1 := by
    have h1 := Digraph.real_le_minOutDegree_iff.mp hdeg v₀
    have h2 : (G.outDegree v₀ : ℝ) < n := Nat.cast_lt.mpr hdeg_lt_n
    nlinarith
  have hν_lt1 : ν < 1 := by linarith
  have h1_lt_inv : 1 < 1 / ν := (one_lt_div hν).mpr hν_lt1
  set L := Nat.floor (1 / ν)
  have hL_ge1 : 1 ≤ L := Nat.floor_pos.mpr (le_of_lt h1_lt_inv)
  have hL_gt : 1 / ν < ((L + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (1 / ν)
  set η : ℝ := ((L + 1 : ℕ) : ℝ) * ν - 1
  have hη_pos : 0 < η := by
    have h1 := mul_lt_mul_of_pos_right hL_gt hν
    rw [div_mul_cancel₀ 1 (ne_of_gt hν)] at h1
    dsimp [η]; linarith
  -- Unpack n bounds from expanderReachN0
  have hn_η : Nat.ceil (2 / η) + 1 ≤ n_nat := le_trans (le_max_left _ _) hn
  have hn_τ : (if τ < 1 / 2 then Nat.ceil (2 / (1 - 2 * τ)) + 1 else 1) ≤ n_nat :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ντ : (if τ < ν then Nat.ceil (1 / (ν - τ)) + 1 else 1) ≤ n_nat :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h2_le_ηn : 2 ≤ η * n := by
    have h1 : 2 / η ≤ n :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_η))
    have h2 := (div_le_iff₀ hη_pos).mp h1
    linarith
  -- Helper: when τ < 1 / 2, ν * n < τ * n + 1
  have hτ_bound_of_lt : τ < 1 / 2 → ν * n < τ * n + 1 := by
    intro hτ2
    simp only [hτ2, ↓reduceIte] at hn_τ
    have h12_pos : 0 < 1 - 2 * τ := by linarith
    have h2_le : 2 ≤ (1 - 2 * τ) * n := by
      have h1 : 2 / (1 - 2 * τ) ≤ n :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_τ))
      have h2 := (div_le_iff₀ h12_pos).mp h1
      linarith
    set m := Nat.ceil (τ * n)
    have hm_low : τ * n ≤ (m : ℝ) := Nat.le_ceil (τ * n)
    have hm_lt : (m : ℝ) < τ * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm_high : (m : ℝ) ≤ (1 - τ) * n := by linarith
    have hm_le_n : m ≤ n_nat := by
      have hm_R : (m : ℝ) ≤ n := by linarith [mul_pos hτ hn_pos]
      exact Nat.cast_le.mp hm_R
    obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa [Finset.card_univ] using hm_le_n)
    have hexp := (isRobustExtOutExpander_iff.mp hrob) U
      (by rwa [hUcard]) (by rwa [hUcard])
    have hpos_rob : 0 < ((G.robustOutNeighborhood ν U : Set V) \ (U : Set V)).ncard := by
      have h1 : (0 : ℝ) < (((G.robustOutNeighborhood ν U : Set V) \ (U : Set V)).ncard : ℝ) :=
        lt_of_lt_of_le (mul_pos hν hn_pos) hexp
      exact Nat.cast_pos.mp h1
    obtain ⟨x, hxrob, _⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt hpos_rob)
    have hx_in : ν * n ≤ ((G.inNeighborSet x ∩ (U : Set V)).ncard : ℝ) :=
      Digraph.mem_robustOutNeighborhood_iff.mp hxrob
    have hx_le_U : ((G.inNeighborSet x ∩ (U : Set V)).ncard : ℝ) ≤ (m : ℝ) := by
      rw [← hUcard, ← Set.ncard_coe_finset]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _))
    linarith
  -- Prove 2 ≤ L
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt2
    have hL_eq1 : L = 1 := by omega
    have hinv_lt2 : 1 / ν < 2 := by
      have h := hL_gt; rw [hL_eq1] at h; push_cast at h; linarith
    have hν_gt_half : 1 / 2 < ν := by
      have h1 := mul_lt_mul_of_pos_right hinv_lt2 hν
      rw [div_mul_cancel₀ 1 (ne_of_gt hν)] at h1; linarith
    have hτ2 : τ < 1 / 2 := by linarith
    have hτ_lt_ν : τ < ν := by linarith
    have hlt_one := hτ_bound_of_lt hτ2
    simp only [hτ_lt_ν, ↓reduceIte] at hn_ντ
    have h1_le_diff : 1 ≤ (ν - τ) * n := by
      have h1 : 1 / (ν - τ) ≤ n :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn_ντ))
      have h2 := (div_le_iff₀ (by linarith)).mp h1
      linarith
    linarith
  refine ⟨hL_ge2, ?_⟩
  -- Prove #(iterRobustOut G ν u (L - 2)) ≥ (1 - τ) * n
  set S := iterRobustOut G ν u (L - 2)
  have hS_min := card_iterRobustOut_ge hν hsum hrob hdeg u (L - 2)
  have hLsub : L - 2 + 1 = L - 1 := by omega
  rw [hLsub] at hS_min
  have h1_sub_le : (1 - τ) * n ≤ (τ + ((L - 1 : ℕ) : ℝ) * ν) * n := by
    by_cases hτ2 : τ < 1 / 2
    · have hlt_one := hτ_bound_of_lt hτ2
      have hcast_L : ((L + 1 : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) + 2 := by
        have : L + 1 = (L - 1) + 2 := by omega
        exact_mod_cast this
      have hη_rew : η * n = ((L - 1 : ℕ) : ℝ) * ν * n + 2 * ν * n - n := by
        dsimp [η]; rw [hcast_L]; ring
      linarith
    · push Not at hτ2
      have hnn : 0 ≤ ((L - 1 : ℕ) : ℝ) * ν := by positivity
      have h1 : 1 - τ ≤ τ + ((L - 1 : ℕ) : ℝ) * ν := by linarith
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
  have hS_card : (1 - τ) * n ≤ (#S : ℝ) := by
    rwa [min_eq_left h1_sub_le] at hS_min
  -- Deduce v ∈ G.robustOutNeighborhood ν S
  rw [Digraph.mem_robustOutNeighborhood_iff]
  have hcompl_card : (#(Finset.univ \ S) : ℝ) ≤ τ * n := by
    have h1 : #(Finset.univ \ S) + #S = n_nat := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rwa [Finset.card_univ] at this
    have h1R : (#(Finset.univ \ S) : ℝ) + (#S : ℝ) = n := by rw [← Nat.cast_add, h1]
    linarith
  have hsub_in : G.inNeighborSet v ⊆
      (G.inNeighborSet v ∩ (S : Set V)) ∪ ((Finset.univ \ S : Finset V) : Set V) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx, hxS⟩
    · exact Or.inr (by simp [hxS])
  have hin_le : G.inDegree v ≤
      (G.inNeighborSet v ∩ (S : Set V)).ncard + #(Finset.univ \ S) := by
    rw [Digraph.inDegree_eq_ncard]
    have h1 := Set.ncard_le_ncard hsub_in (Set.toFinite _)
    have h2 := Set.ncard_union_le (G.inNeighborSet v ∩ (S : Set V))
      ((Finset.univ \ S : Finset V) : Set V)
    rw [Set.ncard_coe_finset] at h2
    exact le_trans h1 h2
  have hin_leR : (G.inDegree v : ℝ) ≤
      ((G.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) + (#(Finset.univ \ S) : ℝ) := by
    exact_mod_cast hin_le
  linarith

/-- Candidate reservoir middle vertices `Y'_{u, v', 0}` for a 2-step connection `u → w → v'`. -/
noncomputable def candTwoStep (G : Digraph V) (c : V → V → α)
    (V₀ : Finset V) (C₀ : Finset α) (u v' : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦
    G.Adj u w ∧ G.Adj w v' ∧ c u w ≠ c w v' ∧ w ∈ V₀ ∧ c u w ∈ C₀ ∧ c w v' ∈ C₀

/-- Membership characterization of `candTwoStep`. -/
@[simp] theorem mem_candTwoStep_iff {G : Digraph V} {c : V → V → α}
    {V₀ : Finset V} {C₀ : Finset α} {u v' w : V} :
    w ∈ candTwoStep G c V₀ C₀ u v' ↔
      G.Adj u w ∧ G.Adj w v' ∧ c u w ≠ c w v' ∧ w ∈ V₀ ∧ c u w ∈ C₀ ∧ c w v' ∈ C₀ := by
  classical
  simp [candTwoStep]

/-- Candidate reservoir step vertices `Y_{u, v', m}` for an intermediate backward step
`w → v'` with `w ∈ N_{m, u} \ N_{0, u}`. -/
noncomputable def candBackStep (G : Digraph V) (c : V → V → α) (ν : ℝ)
    (V₀ : Finset V) (C₀ : Finset α) (u v' : V) (m : ℕ) : Finset V := by
  classical
  exact (iterRobustOut G ν u m \ iterRobustOut G ν u 0).filter fun w ↦
    G.Adj w v' ∧ w ∈ V₀ ∧ c w v' ∈ C₀

/-- Membership characterization of `candBackStep`. -/
@[simp] theorem mem_candBackStep_iff {G : Digraph V} {c : V → V → α} {ν : ℝ}
    {V₀ : Finset V} {C₀ : Finset α} {u v' w : V} {m : ℕ} :
    w ∈ candBackStep G c ν V₀ C₀ u v' m ↔
      (w ∈ iterRobustOut G ν u m ∧ w ∉ iterRobustOut G ν u 0) ∧
        G.Adj w v' ∧ w ∈ V₀ ∧ c w v' ∈ C₀ := by
  classical
  simp [candBackStep]

/-- Required candidate count `3 * (M + 1) + 3 * L + ⌊√n⌋ + 6` guaranteeing clean greedy choices
at every step of the backward path-finding algorithm. -/
noncomputable def reqCandCount (n M L : ℕ) : ℕ :=
  3 * (M + 1) + 3 * L + Nat.floor (Real.sqrt (n : ℝ)) + 6

/-- Definitional unfolding of `reqCandCount`. -/
lemma reqCandCount_def (n M L : ℕ) :
    reqCandCount n M L = 3 * (M + 1) + 3 * L + Nat.floor (Real.sqrt (n : ℝ)) + 6 := by rfl

/-- Claim 5.2 (repaired in-degree scaling `(τ + ν) n`): given deterministic candidate lower bounds
on `candTwoStep` and `candBackStep`, for any `v` with `deg^-(v) ≥ (τ + ν) n`, any sets `V₁, C₁`
of size `≤ M + 1`, and any `u ∉ F_v ∪ V₁`, there is a rainbow directed path from `u` to `v` of
length `≤ ν⁻¹` with internal vertices in `V₀ \ V₁` and colors in `C₀ \ C₁`. -/
theorem claim_path_connecter [Nonempty V] {G : Digraph V} {c : V → V → α}
    {ν τ α_deg : ℝ} {M : ℕ} {V₀ : Finset V} {C₀ : Finset α}
    (hloop : G.IsLoopless) (hc : IsProperArcColoring G c)
    (hν : 0 < ν) (hτ : 0 < τ) (hsum : ν + τ ≤ α_deg)
    (hrob : IsRobustExtOutExpander G ν τ)
    (hdeg : α_deg * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hn : expanderReachN0 ν τ ≤ Fintype.card V)
    (hY0 : ∀ u v' : V, v' ∉ heavyConflictOut G c u →
      v' ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν u 0) →
      reqCandCount (Fintype.card V) M (Nat.floor (1 / ν)) ≤ #(candTwoStep G c V₀ C₀ u v'))
    (hYm : ∀ u v' : V, ∀ m : ℕ, 1 ≤ m → m ≤ Nat.floor (1 / ν) - 2 →
      v' ∉ heavyConflictOut G c u →
      v' ∈ G.robustOutNeighborhood (ν / 4)
        (by classical exact iterRobustOut G ν u m \ iterRobustOut G ν u 0) →
      reqCandCount (Fintype.card V) M (Nat.floor (1 / ν)) ≤ #(candBackStep G c ν V₀ C₀ u v' m))
    {v u : V} (hv : (τ + ν) * (Fintype.card V : ℝ) ≤ (G.inDegree v : ℝ))
    {V₁ : Finset V} {C₁ : Finset α} (hV₁ : #V₁ ≤ M + 1) (hC₁ : #C₁ ≤ M + 1)
    (huF : u ∉ heavyConflictIn G c v) :
    ∃ P : List V,
      IsRainbowPathFromTo G c P u v ∧
      (pathLength P : ℝ) ≤ ν⁻¹ ∧
      (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
      (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁) := by
  classical
  by_cases huv : u = v
  · subst huv
    refine ⟨[u], isRainbowPathFromTo_singleton G c u, ?_, ?_, ?_⟩
    · simp only [pathLength_singleton, Nat.cast_zero]; positivity
    · intro x hx; rw [Digraph.pathInterior_singleton] at hx; simp at hx
    · intro a ha; simp at ha
  set L := Nat.floor (1 / ν)
  have hL_le_inv : (L : ℝ) ≤ ν⁻¹ := by
    rw [← one_div]
    exact Nat.floor_le (by positivity)
  obtain ⟨hL_ge2, hv_rob⟩ :=
    mem_robustOutNeighborhood_floor_sub_two hloop hν hτ hsum hrob hdeg hn u v hv
  have hv_rob2 : v ∈ G.robustOutNeighborhood (ν / 2) (iterRobustOut G ν u (L - 2)) :=
    Digraph.robustOutNeighborhood_mono le_rfl (by linarith) Subset.rfl hv_rob
  have hv_notH : v ∉ heavyConflictOut G c u := fun hmem ↦
    huF (mem_heavyConflictIn_iff.mpr hmem)
  -- Helper completing a 2-step bridge `u → w → v'` onto a suffix path `Q` from `v'` to `v`
  have hfinish : ∀ (v' : V) (Q : List V),
      IsRainbowPathFromTo G c Q v' v →
      u ∉ Q →
      (∀ x ∈ Q, x ≠ v → x ∈ V₀ ∧ x ∉ V₁) →
      (∀ a ∈ pathColors c Q, a ∈ C₀ ∧ a ∉ C₁) →
      pathLength Q + 2 ≤ L →
      v' ∉ heavyConflictOut G c u →
      v' ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν u 0) →
      ∃ P : List V,
        IsRainbowPathFromTo G c P u v ∧
        pathLength P ≤ L ∧
        (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
        (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁) := by
    intro v' Q hQ huQ hQint hQcol hQlen hv'H hv'0
    set Y := candTwoStep G c V₀ C₀ u v'
    have hY_card : reqCandCount (Fintype.card V) M L ≤ #Y := hY0 u v' hv'H hv'0
    set C_used : Finset α := C₁ ∪ (pathColors c Q).toFinset
    have hCused_card : #C_used ≤ M + 1 + L := by
      have h1 : #C_used ≤ #C₁ + #(pathColors c Q).toFinset := Finset.card_union_le _ _
      have h2 := List.toFinset_card_le (pathColors c Q)
      rw [length_pathColors] at h2
      omega
    set BadV : Finset V := V₁ ∪ insert u Q.toFinset
    have hBadV_card : #BadV ≤ M + 1 + (L + 1) := by
      have h1 : #BadV ≤ #V₁ + #(insert u Q.toFinset) := Finset.card_union_le _ _
      have h2 := Finset.card_insert_le u Q.toFinset
      have h3 := List.toFinset_card_le Q
      have hQpos := hQ.dirFromTo.isDirectedPath.length_pos
      have hQlen_eq : Q.length = pathLength Q + 1 := by simp only [pathLength_def]; omega
      omega
    set BadC1 : Finset V := Y.filter fun w ↦ c u w ∈ C_used
    set BadC2 : Finset V := Y.filter fun w ↦ c w v' ∈ C_used
    have hBadC1_card : #BadC1 ≤ M + 1 + L := by
      have himg : #(BadC1.image (c u)) = #BadC1 :=
        Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ by
          simp only [BadC1, Y, candTwoStep, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hw₁ hw₂
          exact hc.out_inj hw₁.1.1 hw₂.1.1 heq
      rw [← himg]
      have hsub : BadC1.image (c u) ⊆ C_used := fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      exact le_trans (Finset.card_le_card hsub) hCused_card
    have hBadC2_card : #BadC2 ≤ M + 1 + L := by
      have himg : #(BadC2.image (fun w ↦ c w v')) = #BadC2 :=
        Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ by
          simp only [BadC2, Y, candTwoStep, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hw₁ hw₂
          exact hc.in_inj hw₁.1.2.1 hw₂.1.2.1 heq
      rw [← himg]
      have hsub : BadC2.image (fun w ↦ c w v') ⊆ C_used := fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      exact le_trans (Finset.card_le_card hsub) hCused_card
    have hRem_pos : 0 < #(Y \ (BadV ∪ BadC1 ∪ BadC2)) := by
      have h1 := Finset.le_card_sdiff (BadV ∪ BadC1 ∪ BadC2) Y
      have h2 : #(BadV ∪ BadC1 ∪ BadC2) ≤ #BadV + #BadC1 + #BadC2 :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      dsimp [reqCandCount] at hY_card
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hRem_pos
    simp only [Finset.mem_sdiff, Finset.mem_union, BadV, BadC1, BadC2, Finset.mem_filter,
      Finset.mem_insert, List.mem_toFinset, not_or, not_and] at hw
    have hwY : G.Adj u w ∧ G.Adj w v' ∧ c u w ≠ c w v' ∧ w ∈ V₀ ∧ c u w ∈ C₀ ∧ c w v' ∈ C₀ := by
      simpa [Y, candTwoStep] using hw.1
    have hw_not_V1 : w ∉ V₁ := hw.2.1.1.1
    have hw_ne_u : w ≠ u := hw.2.1.1.2.1
    have hw_not_Q : w ∉ Q := hw.2.1.1.2.2
    have hcuw_not : c u w ∉ C_used := hw.2.1.2 hw.1
    have hcwv_not : c w v' ∉ C_used := hw.2.2 hw.1
    -- Build P = u :: w :: Q
    cases hQ_cases : Q with
    | nil => exact absurd hQ_cases hQ.dirFromTo.isDirectedPath.ne_nil
    | cons q₀ qt =>
      have hq₀ : q₀ = v' := by
        have := hQ.dirFromTo.head?_eq; rw [hQ_cases] at this; simpa using this
      rw [hq₀] at hQ_cases
      set P := u :: w :: v' :: qt
      have hP_nd : P.Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · rw [List.mem_cons]
          exact not_or.mpr ⟨Ne.symm hw_ne_u, by rwa [← hQ_cases]⟩
        · rw [List.nodup_cons]
          exact ⟨by simpa [hQ_cases] using hw_not_Q,
            by simpa [hQ_cases] using hQ.dirFromTo.isDirectedPath.nodup⟩
      have hP_chain : P.IsChain G.Adj := by
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨hwY.1, hwY.2.1, by simpa [hQ_cases] using hQ.dirFromTo.isDirectedPath.isChain⟩
      have hP_last : P.getLast? = some v := by
        have hlastQ := hQ.dirFromTo.getLast?_eq
        rw [hQ_cases] at hlastQ
        simpa [P] using hlastQ
      have hP_col_nd : (pathColors c P).Nodup := by
        simp only [P, pathColors_cons_cons]
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, not_or]
          refine ⟨hwY.2.2.1, fun hmem ↦ hcuw_not (Finset.mem_union_right _ ?_)⟩
          rw [hQ_cases]
          exact List.mem_toFinset.mpr hmem
        · rw [List.nodup_cons]
          refine ⟨fun hmem ↦ hcwv_not (Finset.mem_union_right _ ?_), ?_⟩
          · rw [hQ_cases]; exact List.mem_toFinset.mpr hmem
          · simpa [hQ_cases] using hQ.colors_nodup
      have hP_fromTo : IsRainbowPathFromTo G c P u v :=
        isRainbowPathFromTo_mk (by simp [P]) hP_nd hP_chain rfl hP_last hP_col_nd
      have hP_len : pathLength P ≤ L := by
        have hlen_eq : pathLength P = pathLength (v' :: qt) + 2 := by
          simp [P, pathLength_def]
        rw [← hQ_cases] at hlen_eq
        omega
      refine ⟨P, hP_fromTo, hP_len, ?_, ?_⟩
      · intro x hx
        rw [Digraph.mem_pathInterior_iff hP_nd rfl hP_last] at hx
        rcases hx with ⟨hxP, hxu, hxv⟩
        simp only [P, List.mem_cons] at hxP
        rcases hxP with rfl | rfl | hxQ
        · exact absurd rfl hxu
        · exact ⟨hwY.2.2.2.1, hw_not_V1⟩
        · exact hQint x (by rw [hQ_cases]; exact List.mem_cons.mpr hxQ) hxv
      · intro a ha
        simp only [P, pathColors_cons_cons, List.mem_cons] at ha
        rcases ha with rfl | rfl | haQ
        · exact ⟨hwY.2.2.2.2.1, fun h ↦ hcuw_not (Finset.mem_union_left _ h)⟩
        · exact ⟨hwY.2.2.2.2.2, fun h ↦ hcwv_not (Finset.mem_union_left _ h)⟩
        · exact hQcol a (by rwa [hQ_cases])
  -- Strong induction on `m ≤ L - 2`
  have hrec : ∀ m : ℕ, m ≤ L - 2 →
      ∀ (v' : V) (Q : List V),
        IsRainbowPathFromTo G c Q v' v →
        u ∉ Q →
        (∀ x ∈ Q, x ≠ v → x ∈ V₀ ∧ x ∉ V₁) →
        (∀ a ∈ pathColors c Q, a ∈ C₀ ∧ a ∉ C₁) →
        pathLength Q + (m + 2) ≤ L →
        v' ∉ heavyConflictOut G c u →
        v' ∈ G.robustOutNeighborhood (ν / 2) (iterRobustOut G ν u m) →
        ∃ P : List V,
          IsRainbowPathFromTo G c P u v ∧
          pathLength P ≤ L ∧
          (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
          (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm v' Q hQ huQ hQint hQcol hQlen hv'H hv'm
      by_cases hv'0 : v' ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν u 0)
      · exact hfinish v' Q hQ huQ hQint hQcol (by omega) hv'H hv'0
      · cases m with
        | zero =>
          exfalso
          exact hv'0 (Digraph.robustOutNeighborhood_mono le_rfl (by linarith) Subset.rfl hv'm)
        | succ m₀ =>
          set m := m₀ + 1
          have hm_ge1 : 1 ≤ m := Nat.succ_pos m₀
          -- Deduce v' ∈ RN^+_{ν/4}(N_{m, u} \ N_{0, u})
          have hv'_sdiff : v' ∈ G.robustOutNeighborhood (ν / 4)
              (iterRobustOut G ν u m \ iterRobustOut G ν u 0) := by
            rw [Digraph.mem_robustOutNeighborhood_iff] at hv'm hv'0 ⊢
            push Not at hv'0
            have hsub : G.inNeighborSet v' ∩ (iterRobustOut G ν u m : Set V) ⊆
                (G.inNeighborSet v' ∩ (iterRobustOut G ν u 0 : Set V)) ∪
                (G.inNeighborSet v' ∩
                  ((iterRobustOut G ν u m \ iterRobustOut G ν u 0 : Finset V) : Set V)) := by
              intro x ⟨hxin, hxm⟩
              by_cases hx0 : x ∈ iterRobustOut G ν u 0
              · exact Or.inl ⟨hxin, hx0⟩
              · exact Or.inr ⟨hxin, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hxm, hx0⟩)⟩
            have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
            have h2 := Set.ncard_union_le
              (G.inNeighborSet v' ∩ (iterRobustOut G ν u 0 : Set V))
              (G.inNeighborSet v' ∩
                ((iterRobustOut G ν u m \ iterRobustOut G ν u 0 : Finset V) : Set V))
            have hcardR : ((G.inNeighborSet v' ∩ (iterRobustOut G ν u m : Set V)).ncard : ℝ) ≤
                ((G.inNeighborSet v' ∩ (iterRobustOut G ν u 0 : Set V)).ncard : ℝ) +
                ((G.inNeighborSet v' ∩
                  ((iterRobustOut G ν u m \ iterRobustOut G ν u 0 : Finset V) : Set V)).ncard :
                    ℝ) := by
              exact_mod_cast le_trans h1 h2
            linarith
          set Y := candBackStep G c ν V₀ C₀ u v' m
          have hY_card : reqCandCount (Fintype.card V) M L ≤ #Y :=
            hYm u v' m hm_ge1 hm hv'H hv'_sdiff
          set C_used : Finset α := C₁ ∪ (pathColors c Q).toFinset
          have hCused_card : #C_used ≤ M + 1 + L := by
            have h1 : #C_used ≤ #C₁ + #(pathColors c Q).toFinset := Finset.card_union_le _ _
            have h2 := List.toFinset_card_le (pathColors c Q)
            rw [length_pathColors] at h2
            omega
          set BadV : Finset V := V₁ ∪ insert u Q.toFinset ∪ heavyConflictOut G c u
          have hHu_card : #(heavyConflictOut G c u) ≤ Nat.floor (Real.sqrt (Fintype.card V : ℝ)) :=
            Nat.le_floor (card_heavyConflictOut_le_sqrt hc u)
          have hBadV_card :
              #BadV ≤ M + 1 + (L + 1) + Nat.floor (Real.sqrt (Fintype.card V : ℝ)) := by
            have h1 : #BadV ≤ #(V₁ ∪ insert u Q.toFinset) + #(heavyConflictOut G c u) :=
              Finset.card_union_le _ _
            have h2 := Finset.card_union_le V₁ (insert u Q.toFinset)
            have h3 := Finset.card_insert_le u Q.toFinset
            have h4 := List.toFinset_card_le Q
            have hQpos := hQ.dirFromTo.isDirectedPath.length_pos
            have hQlen_eq : Q.length = pathLength Q + 1 := by simp only [pathLength_def]; omega
            omega
          set BadC : Finset V := Y.filter fun w ↦ c w v' ∈ C_used
          have hBadC_card : #BadC ≤ M + 1 + L := by
            have himg : #(BadC.image (fun w ↦ c w v')) = #BadC :=
              Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ by
                simp only [BadC, Y, candBackStep, Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
                exact hc.in_inj hw₁.1.2.1 hw₂.1.2.1 heq
            rw [← himg]
            have hsub : BadC.image (fun w ↦ c w v') ⊆ C_used := fun a ha ↦ by
              rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
              exact (Finset.mem_filter.mp hw).2
            exact le_trans (Finset.card_le_card hsub) hCused_card
          have hRem_pos : 0 < #(Y \ (BadV ∪ BadC)) := by
            have h1 := Finset.le_card_sdiff (BadV ∪ BadC) Y
            have h2 := Finset.card_union_le BadV BadC
            dsimp [reqCandCount] at hY_card
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hRem_pos
          simp only [Finset.mem_sdiff, Finset.mem_union, BadV, BadC, Finset.mem_filter,
            Finset.mem_insert, List.mem_toFinset, not_or, not_and] at hw
          have hwY : w ∈ iterRobustOut G ν u m \ iterRobustOut G ν u 0 ∧
              G.Adj w v' ∧ w ∈ V₀ ∧ c w v' ∈ C₀ := by
            simpa [Y, candBackStep] using hw.1
          have hw_not_V1 : w ∉ V₁ := hw.2.1.1.1
          have hw_ne_u : w ≠ u := hw.2.1.1.2.1
          have hw_not_Q : w ∉ Q := hw.2.1.1.2.2
          have hw_not_Hu : w ∉ heavyConflictOut G c u := hw.2.1.2
          have hcwv_not : c w v' ∉ C_used := hw.2.2 hw.1
          obtain ⟨m', hm'_lt, hw_rob⟩ := exists_mem_robustOutNeighborhood_of_mem_sdiff hwY.1
          have hw_rob2 : w ∈ G.robustOutNeighborhood (ν / 2) (iterRobustOut G ν u m') :=
            Digraph.robustOutNeighborhood_mono le_rfl (by linarith) Subset.rfl hw_rob
          -- Prepend w to Q
          cases hQ_cases : Q with
          | nil => exact absurd hQ_cases hQ.dirFromTo.isDirectedPath.ne_nil
          | cons q₀ qt =>
            have hq₀ : q₀ = v' := by
              have := hQ.dirFromTo.head?_eq; rw [hQ_cases] at this; simpa using this
            rw [hq₀] at hQ_cases
            set Q' := w :: v' :: qt
            have hQ'_nd : Q'.Nodup := by
              rw [List.nodup_cons]
              exact ⟨by simpa [hQ_cases] using hw_not_Q,
                by simpa [hQ_cases] using hQ.dirFromTo.isDirectedPath.nodup⟩
            have hQ'_chain : Q'.IsChain G.Adj := by
              rw [List.isChain_cons_cons]
              exact ⟨hwY.2.1, by simpa [hQ_cases] using hQ.dirFromTo.isDirectedPath.isChain⟩
            have hQ'_last : Q'.getLast? = some v := by
              have hlastQ := hQ.dirFromTo.getLast?_eq
              rw [hQ_cases] at hlastQ
              simpa [Q'] using hlastQ
            have hQ'_col_nd : (pathColors c Q').Nodup := by
              simp only [Q', pathColors_cons_cons]
              rw [List.nodup_cons]
              refine ⟨fun hmem ↦ hcwv_not (Finset.mem_union_right _ ?_),
                by simpa [hQ_cases] using hQ.colors_nodup⟩
              rw [hQ_cases]; exact List.mem_toFinset.mpr hmem
            have hQ'_fromTo : IsRainbowPathFromTo G c Q' w v :=
              isRainbowPathFromTo_mk (by simp [Q']) hQ'_nd hQ'_chain rfl hQ'_last hQ'_col_nd
            have hu_not_Q' : u ∉ Q' := by
              rw [List.mem_cons]
              exact not_or.mpr ⟨Ne.symm hw_ne_u, by rwa [← hQ_cases]⟩
            have hQ'_int : ∀ x ∈ Q', x ≠ v → x ∈ V₀ ∧ x ∉ V₁ := by
              intro x hx hxv
              simp only [Q', List.mem_cons] at hx
              rcases hx with rfl | hxQ
              · exact ⟨hwY.2.2.1, hw_not_V1⟩
              · exact hQint x (by rw [hQ_cases]; exact List.mem_cons.mpr hxQ) hxv
            have hQ'_col : ∀ a ∈ pathColors c Q', a ∈ C₀ ∧ a ∉ C₁ := by
              intro a ha
              simp only [Q', pathColors_cons_cons, List.mem_cons] at ha
              rcases ha with rfl | haQ
              · exact ⟨hwY.2.2.2, fun h ↦ hcwv_not (Finset.mem_union_left _ h)⟩
              · exact hQcol a (by rwa [hQ_cases])
            have hQ'_len : pathLength Q' + (m' + 2) ≤ L := by
              have hlen_eq : pathLength Q' = pathLength (v' :: qt) + 1 := by
                simp [Q', pathLength_def]
              rw [← hQ_cases] at hlen_eq
              omega
            exact ih m' hm'_lt (le_trans (le_of_lt hm'_lt) hm) w Q' hQ'_fromTo hu_not_Q'
              hQ'_int hQ'_col hQ'_len hw_not_Hu hw_rob2
  obtain ⟨P, hP_ft, hP_len, hP_int, hP_col⟩ := hrec (L - 2) le_rfl v [v]
    (isRainbowPathFromTo_singleton G c v)
    (by simpa using huv)
    (fun x hx hxv ↦ absurd (List.mem_singleton.mp hx) hxv)
    (fun a ha ↦ by simp at ha)
    (by simp; omega)
    hv_notH hv_rob2
  exact ⟨P, hP_ft, le_trans (Nat.cast_le.mpr hP_len) hL_le_inv, hP_int, hP_col⟩

/-- Deduce **B3** from **B2** (second part) and `claim_path_connecter` when
`2 * M + √n + 2 ≤ (p^2 * α / 3) * n`. -/
theorem b3_of_claim [Nonempty V] {G : Digraph V} {c : V → V → α}
    {ν τ α_deg p : ℝ} {M : ℕ} {V₀ : Finset V} {C₀ : Finset α}
    (hloop : G.IsLoopless) (hc : IsProperArcColoring G c)
    (hν : 0 < ν) (hτ : 0 < τ) (hsum : ν + τ ≤ α_deg)
    (hrob : IsRobustExtOutExpander G ν τ)
    (hdeg : α_deg * (Fintype.card V : ℝ) ≤ (G.minOutDegree : ℝ))
    (hn_reach : expanderReachN0 ν τ ≤ Fintype.card V)
    (hn_b2 : 2 * (M : ℝ) + Real.sqrt (Fintype.card V : ℝ) + 2 ≤
      (p ^ 2 * α_deg / 3) * (Fintype.card V : ℝ))
    (hb2_in : ∀ w : V, p ^ 2 * (G.outDegree w : ℝ) / 3 ≤
      (outDegreeVC G c w (V₀ : Set V) (C₀ : Set α) : ℝ))
    (hY0 : ∀ u v' : V, v' ∉ heavyConflictOut G c u →
      v' ∈ G.robustOutNeighborhood (ν / 4) (iterRobustOut G ν u 0) →
      reqCandCount (Fintype.card V) (M + 1) (Nat.floor (1 / ν)) ≤ #(candTwoStep G c V₀ C₀ u v'))
    (hYm : ∀ u v' : V, ∀ m : ℕ, 1 ≤ m → m ≤ Nat.floor (1 / ν) - 2 →
      v' ∉ heavyConflictOut G c u →
      v' ∈ G.robustOutNeighborhood (ν / 4)
        (by classical exact iterRobustOut G ν u m \ iterRobustOut G ν u 0) →
      reqCandCount (Fintype.card V) (M + 1) (Nat.floor (1 / ν)) ≤
        #(candBackStep G c ν V₀ C₀ u v' m)) :
    ∀ u v : V, u ≠ v →
      (τ + ν) * (Fintype.card V : ℝ) ≤ (G.inDegree v : ℝ) →
      ∀ (V₁ : Finset V) (C₁ : Finset α), #V₁ ≤ M → #C₁ ≤ M →
        ∃ P : List V,
          IsRainbowPathFromTo G c P u v ∧
          (pathLength P : ℝ) ≤ ν⁻¹ + 1 ∧
          (∀ x ∈ Digraph.pathInterior P, x ∈ V₀ ∧ x ∉ V₁) ∧
          (∀ a ∈ pathColors c P, a ∈ C₀ ∧ a ∉ C₁) := by
  classical
  intro u v huv hv V₁ C₁ hV₁ hC₁
  set Cand : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∈ V₀ ∧ c u w ∈ C₀
  have hCand_card : (p ^ 2 * α_deg / 3) * (Fintype.card V : ℝ) ≤ (#Cand : ℝ) := by
    have h1 : #Cand = outDegreeVC G c u (V₀ : Set V) (C₀ : Set α) := by
      rw [outDegreeVC_eq_ncard, ← Set.ncard_coe_finset]
      congr 1; ext w; simp [Cand]
    rw [h1]
    have hu_deg := Digraph.real_le_minOutDegree_iff.mp hdeg u
    have hmul : p ^ 2 * (α_deg * (Fintype.card V : ℝ)) / 3 ≤ p ^ 2 * (G.outDegree u : ℝ) / 3 := by
      have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith
    linarith [hb2_in u]
  set BadV : Finset V := insert v (V₁ ∪ heavyConflictIn G c v)
  set BadC : Finset V := Cand.filter fun w ↦ c u w ∈ C₁
  have hFv : (#(heavyConflictIn G c v) : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) :=
    card_heavyConflictIn_le_sqrt hc v
  have hBadV_R : (#BadV : ℝ) ≤ 1 + (M : ℝ) + Real.sqrt (Fintype.card V : ℝ) := by
    have h1 : #BadV ≤ #(V₁ ∪ heavyConflictIn G c v) + 1 := Finset.card_insert_le _ _
    have h2 := Finset.card_union_le V₁ (heavyConflictIn G c v)
    have h12 : #BadV ≤ #V₁ + #(heavyConflictIn G c v) + 1 := by omega
    have h12R : (#BadV : ℝ) ≤ (#V₁ : ℝ) + (#(heavyConflictIn G c v) : ℝ) + 1 := by
      exact_mod_cast h12
    have hV1R : (#V₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hV₁
    linarith
  have hBadC_card : #BadC ≤ M := by
    have himg : #(BadC.image (c u)) = #BadC :=
      Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ by
        simp only [BadC, Cand, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw₁ hw₂
        exact hc.out_inj hw₁.1.1 hw₂.1.1 heq
    rw [← himg]
    have hsub : BadC.image (c u) ⊆ C₁ := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
    exact le_trans (Finset.card_le_card hsub) hC₁
  have hRem_pos : 0 < #(Cand \ (BadV ∪ BadC)) := by
    have h1 := Finset.le_card_sdiff (BadV ∪ BadC) Cand
    have h2 := Finset.card_union_le BadV BadC
    have hBadC_R : (#BadC : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hBadC_card
    have hlt_R : (#BadV : ℝ) + (#BadC : ℝ) < (#Cand : ℝ) := by linarith
    have hlt_nat : #BadV + #BadC < #Cand := by exact_mod_cast hlt_R
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hRem_pos
  simp only [Finset.mem_sdiff, Finset.mem_union, BadV, BadC, Finset.mem_filter,
    Finset.mem_insert, not_or, not_and] at hw
  have hwCand : G.Adj u w ∧ w ∈ V₀ ∧ c u w ∈ C₀ := by simpa [Cand] using hw.1
  have hw_ne_v : w ≠ v := hw.2.1.1
  have hw_not_V1 : w ∉ V₁ := hw.2.1.2.1
  have hw_not_Fv : w ∉ heavyConflictIn G c v := hw.2.1.2.2
  have hcuw_not_C1 : c u w ∉ C₁ := hw.2.2 hw.1
  have hu_ne_w : u ≠ w := hloop.ne_of_adj hwCand.1
  -- Apply Claim 5.2 from w to v avoiding insert u V₁ and insert (c u w) C₁
  have hV1' : #(insert u V₁) ≤ (M + 1) + 1 :=
    le_trans (Finset.card_insert_le u V₁) (by omega)
  have hC1' : #(insert (c u w) C₁) ≤ (M + 1) + 1 :=
    le_trans (Finset.card_insert_le _ C₁) (by omega)
  obtain ⟨R, hR_ft, hR_len, hR_int, hR_col⟩ :=
    claim_path_connecter hloop hc hν hτ hsum hrob hdeg hn_reach hY0 hYm hv hV1' hC1' hw_not_Fv
  -- Prepend u to R
  have hu_not_R : u ∉ R := by
    intro huR
    by_cases hu_int : u ∈ Digraph.pathInterior R
    · exact (hR_int u hu_int).2 (Finset.mem_insert_self u V₁)
    · rw [Digraph.mem_pathInterior_iff hR_ft.dirFromTo.isDirectedPath.nodup
          hR_ft.dirFromTo.head?_eq hR_ft.dirFromTo.getLast?_eq] at hu_int
      push Not at hu_int
      exact huv (hu_int huR hu_ne_w)
  cases hR_cases : R with
  | nil => exact absurd hR_cases hR_ft.dirFromTo.isDirectedPath.ne_nil
  | cons r₀ rt =>
    have hr₀ : r₀ = w := by
      have := hR_ft.dirFromTo.head?_eq; rw [hR_cases] at this; simpa using this
    rw [hr₀] at hR_cases
    set P := u :: w :: rt
    have hP_nd : P.Nodup := by
      rw [List.nodup_cons]
      exact ⟨by simpa [hR_cases] using hu_not_R,
        by simpa [hR_cases] using hR_ft.dirFromTo.isDirectedPath.nodup⟩
    have hP_chain : P.IsChain G.Adj := by
      rw [List.isChain_cons_cons]
      exact ⟨hwCand.1, by simpa [hR_cases] using hR_ft.dirFromTo.isDirectedPath.isChain⟩
    have hP_last : P.getLast? = some v := by
      have hlastR := hR_ft.dirFromTo.getLast?_eq
      rw [hR_cases] at hlastR
      simpa [P] using hlastR
    have hP_col_nd : (pathColors c P).Nodup := by
      simp only [P, pathColors_cons_cons]
      rw [List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, by simpa [hR_cases] using hR_ft.colors_nodup⟩
      exact (hR_col (c u w) (by rwa [hR_cases])).2 (Finset.mem_insert_self _ _)
    have hP_fromTo : IsRainbowPathFromTo G c P u v :=
      isRainbowPathFromTo_mk (by simp [P]) hP_nd hP_chain rfl hP_last hP_col_nd
    have hP_len : (pathLength P : ℝ) ≤ ν⁻¹ + 1 := by
      have hlen_eq : pathLength P = pathLength (w :: rt) + 1 := by simp [P, pathLength_def]
      rw [← hR_cases] at hlen_eq
      have hlenR : (pathLength P : ℝ) = (pathLength R : ℝ) + 1 := by exact_mod_cast hlen_eq
      linarith
    refine ⟨P, hP_fromTo, hP_len, ?_, ?_⟩
    · intro x hx
      rw [Digraph.mem_pathInterior_iff hP_nd rfl hP_last] at hx
      rcases hx with ⟨hxP, hxu, hxv⟩
      simp only [P, List.mem_cons] at hxP
      rcases hxP with rfl | rfl | hxrt
      · exact absurd rfl hxu
      · exact ⟨hwCand.2.1, hw_not_V1⟩
      · have hxR : x ∈ R := by rw [hR_cases]; exact List.mem_cons_of_mem w hxrt
        have hx_ne_w : x ≠ w := fun hxw ↦ by
          have hnd := hR_ft.dirFromTo.isDirectedPath.nodup
          rw [hR_cases, List.nodup_cons] at hnd
          exact hnd.1 (hxw ▸ hxrt)
        have hx_intR : x ∈ Digraph.pathInterior R :=
          (Digraph.mem_pathInterior_iff hR_ft.dirFromTo.isDirectedPath.nodup
            hR_ft.dirFromTo.head?_eq hR_ft.dirFromTo.getLast?_eq).mpr ⟨hxR, hx_ne_w, hxv⟩
        obtain ⟨h1, h2⟩ := hR_int x hx_intR
        exact ⟨h1, fun hmem ↦ h2 (Finset.mem_insert_of_mem hmem)⟩
    · intro a ha
      simp only [P, pathColors_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | haR
      · exact ⟨hwCand.2.2, hcuw_not_C1⟩
      · obtain ⟨h1, h2⟩ := hR_col a (by rwa [hR_cases])
        exact ⟨h1, fun hmem ↦ h2 (Finset.mem_insert_of_mem hmem)⟩

end DeterministicRouting

end

end Papers.arxiv_2609_06706
