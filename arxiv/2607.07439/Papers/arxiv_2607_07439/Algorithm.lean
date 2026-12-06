module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, Archie
   Walton, Eric Wang, "On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching:
   Simplification, Alternative Analysis, and Hard Instance", arXiv:2607.07439,
   https://arxiv.org/abs/2607.07439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.Online.BipartiteMatching.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# The Simplified Assadi–Liu–Tarjan (ALT) Auction Algorithm

This module formalizes Algorithm 1 (`alg:1-eps`, `main.tex:118-135`) and Basic Properties
**P1**–**P3** (`main.tex:156-163`) from Christian Konrad, Kheeran K. Naidu, Archie Walton, and
Eric Wang, *On the Assadi–Liu–Tarjan Auction Algorithm for Bipartite Matching: Simplification,
Alternative Analysis, and Hard Instance* (`arXiv:2607.07439`).

We model finite bipartite graphs on `(A, B)` via `G : A × B → Bool`, reusing the canonical
`CslibFrontier` definitions `IsMatching`, `IsMaxMatching`, `IsMaximalMatching`, `matchedLeft`,
and `matchedRight`.

## Main definitions

* `ALTState`: the algorithm state `(M, c)` consisting of a matching and right-vertex counters.
* `cMin` / `cMinReal`: the minimum counter `c_min(a) = min { c(b) : b ∈ Γ(a) }` in `WithTop ℕ`
  and `WithTop ℝ` (taking value `⊤` on isolated vertices so no default-zero artifacts arise).
* `demandGraph` / `demandGraphFrozen`: the demand subgraph `H_r` without and with the original
  freezing constraint `c(b) ≤ bound`.
* `ALTStep` / `ALTRun` and `ALTStepFrozen` / `ALTRunFrozen`: relational specifications of single
  rounds and multi-round executions of Algorithm 1.
* `IsSaturated`: the saturation threshold `c_min(a) ≥ 6 / ε` (`main.tex:163`).

## Main results

* `exists_altRun` / `exists_altRunFrozen`: every finite bipartite graph admits a valid execution of
  any length `R`.
* `ALTRun.take`: prefix property of the simplified unfrozen algorithm (`main.tex:142`).
* `ALTRun.matchedRight_mono`, `ALTRun.card_matching_mono`,
  `ALTRun.cost_eq_zero_of_not_mem_matchedRight`: Property **P1** (`main.tex:159`).
* `ALTRun.cost_mono`, `ALTRun.cMin_mono`: Property **P2** (`main.tex:160`).
* `ALTRun.cMin_succ_of_unmatched`: Property **P3** (`main.tex:161`).
* `ALTRun.cost_le_cMin_add_one`: the matching-cost invariant `c(b) ≤ c_min(a) + 1` for
  `(a, b) ∈ M`.
-/

public section

namespace Papers.arxiv_2607_07439

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Online.BipartiteMatching

section StateAndDefs

variable {A B : Type*}

/-- The state of the simplified Assadi–Liu–Tarjan (ALT) auction algorithm: a matching `matching`
between `A` and `B`, together with a counter `cost b` tracking how many times each `b ∈ B` has
been matched or rematched. -/
@[ext]
structure ALTState (A B : Type*) where
  /-- The current matching `M`. -/
  matching : Finset (A × B)
  /-- The rematch counter `c : B → ℕ`. -/
  cost : B → ℕ

/-- The initial state of Algorithm 1 (`main.tex:124`): empty matching and all counters `0`. -/
def initState (A B : Type*) : ALTState A B :=
  ⟨∅, fun _ ↦ 0⟩

@[simp]
theorem initState_matching : (initState A B).matching = ∅ := by rfl

@[simp]
theorem initState_cost (b : B) : (initState A B).cost b = 0 := by rfl

/-- The neighborhood `Γ(a) = { b ∈ B : G (a, b) = true }` of a left vertex `a`. -/
def neighbors [Fintype B] (G : A × B → Bool) (a : A) : Finset B :=
  Finset.univ.filter fun b ↦ G (a, b) = true

@[simp]
theorem mem_neighbors [Fintype B] {G : A × B → Bool} {a : A} {b : B} :
    b ∈ neighbors G a ↔ G (a, b) = true := by
  simp [neighbors]

/-- The minimum counter `c_min(a) = min { c(b) : b ∈ Γ(a) }` in `WithTop ℕ`. For an isolated
vertex `a` with `Γ(a) = ∅`, this evaluates to `⊤`. -/
def cMin [Fintype B] (G : A × B → Bool) (c : B → ℕ) (a : A) : WithTop ℕ :=
  (neighbors G a).inf fun b ↦ (c b : WithTop ℕ)

/-- Real-valued view of `cMin G c a` in `WithTop ℝ`, mapping finite natural values by coercion
and preserving `⊤`. -/
def cMinReal [Fintype B] (G : A × B → Bool) (c : B → ℕ) (a : A) : WithTop ℝ :=
  (cMin G c a).map ((↑) : ℕ → ℝ)

/-- An `A`-vertex `a` is saturated (`main.tex:163`) when `c_min(a) ≥ 6 / ε`. -/
def IsSaturated [Fintype B] (G : A × B → Bool) (ε : ℝ) (c : B → ℕ) (a : A) : Prop :=
  ((6 / ε : ℝ) : WithTop ℝ) ≤ cMinReal G c a

/-- Characterization of `IsSaturated`. -/
theorem isSaturated_iff [Fintype B] {G : A × B → Bool} {ε : ℝ} {c : B → ℕ} {a : A} :
    IsSaturated G ε c a ↔ ((6 / ε : ℝ) : WithTop ℝ) ≤ cMinReal G c a :=
  Iff.rfl

/-- The demand subgraph `H_r` of Algorithm 1 (`main.tex:128`): edges `(a, b)` of `G` with
`a ∉ A(M)` and `c(b) = c_min(a)`. -/
def demandGraph [Fintype B] [DecidableEq A] (G : A × B → Bool)
    (M : Finset (A × B)) (c : B → ℕ) : A × B → Bool :=
  fun e ↦ G e && decide (e.1 ∉ matchedLeft M) && decide ((c e.2 : WithTop ℕ) = cMin G c e.1)

/-- The demand subgraph with the original freezing constraint `c(b) ≤ bound` (`main.tex:140`). -/
noncomputable def demandGraphFrozen [Fintype B] [DecidableEq A] (G : A × B → Bool)
    (M : Finset (A × B)) (c : B → ℕ) (bound : ℝ) : A × B → Bool := by
  classical
  exact fun e ↦ demandGraph G M c e && decide ((c e.2 : ℝ) ≤ bound)

/-- The demand subgraph with the strict freezing constraint `c(b) < bound` (`main.tex:128`). -/
noncomputable def demandGraphFrozenLt [Fintype B] [DecidableEq A] (G : A × B → Bool)
    (M : Finset (A × B)) (c : B → ℕ) (bound : ℝ) : A × B → Bool := by
  classical
  exact fun e ↦ demandGraph G M c e && decide ((c e.2 : ℝ) < bound)

/-- Matching update rule of Algorithm 1 (`main.tex:130`):
`M ← { (a, b) ∈ M : b ∉ B(N) } ∪ N`. -/
def updateMatching [DecidableEq A] [DecidableEq B]
    (M N : Finset (A × B)) : Finset (A × B) :=
  M.filter (fun e ↦ e.2 ∉ matchedRight N) ∪ N

/-- Counter update rule of Algorithm 1 (`main.tex:131`):
increment `c(b)` by `1` for every `b ∈ B(N)`. -/
def updateCost [DecidableEq B] (c : B → ℕ) (N : Finset (A × B)) : B → ℕ :=
  fun b ↦ if b ∈ matchedRight N then c b + 1 else c b

/-- One round of the simplified ALT algorithm (`main.tex:126-132`): `N` is a maximal matching in
the demand subgraph `H_r`, and `(M, c)` is updated via `updateMatching` and `updateCost`. -/
structure ALTStep [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (s s' : ALTState A B) (N : Finset (A × B)) : Prop where
  /-- `N` is a maximal matching in the demand subgraph `H_r`. -/
  isMaximal : IsMaximalMatching (demandGraph G s.matching s.cost) N
  /-- Matching update `M ← { ab ∈ M : b ∉ B(N) } ∪ N`. -/
  matching_eq : s'.matching = updateMatching s.matching N
  /-- Counter update `c(b) ← c(b) + 1` for `b ∈ B(N)`. -/
  cost_eq : s'.cost = updateCost s.cost N

/-- One round of the ALT algorithm with the freezing constraint `c(b) ≤ bound` (`main.tex:140`). -/
structure ALTStepFrozen [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (bound : ℝ) (s s' : ALTState A B) (N : Finset (A × B)) : Prop where
  /-- `N` is a maximal matching in the frozen demand subgraph `H_r`. -/
  isMaximal : IsMaximalMatching (demandGraphFrozen G s.matching s.cost bound) N
  /-- Matching update `M ← { ab ∈ M : b ∉ B(N) } ∪ N`. -/
  matching_eq : s'.matching = updateMatching s.matching N
  /-- Counter update `c(b) ← c(b) + 1` for `b ∈ B(N)`. -/
  cost_eq : s'.cost = updateCost s.cost N

/-- One round of the ALT algorithm with strict freezing constraint `c(b) < bound`. -/
structure ALTStepFrozenLt [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (bound : ℝ) (s s' : ALTState A B) (N : Finset (A × B)) : Prop where
  /-- `N` is a maximal matching in the strictly frozen demand subgraph `H_r`. -/
  isMaximal : IsMaximalMatching (demandGraphFrozenLt G s.matching s.cost bound) N
  /-- Matching update `M ← { ab ∈ M : b ∉ B(N) } ∪ N`. -/
  matching_eq : s'.matching = updateMatching s.matching N
  /-- Counter update `c(b) ← c(b) + 1` for `b ∈ B(N)`. -/
  cost_eq : s'.cost = updateCost s.cost N

/-- An `R`-round execution of the simplified ALT algorithm (`main.tex:118-135`), starting from
`initState A B` and taking valid `ALTStep` transitions at rounds `r = 0, ..., R - 1`. -/
structure ALTRun [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (states : ℕ → ALTState A B)
    (matchings : ℕ → Finset (A × B)) (R : ℕ) : Prop where
  /-- Initial state at round `0`. -/
  init : states 0 = initState A B
  /-- Each round `r < R` performs a valid ALT step. -/
  step : ∀ r < R, ALTStep G (states r) (states (r + 1)) (matchings r)

/-- An `R`-round execution of the ALT algorithm with freezing constraint `c(b) ≤ bound`. -/
structure ALTRunFrozen [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (bound : ℝ) (states : ℕ → ALTState A B)
    (matchings : ℕ → Finset (A × B)) (R : ℕ) : Prop where
  /-- Initial state at round `0`. -/
  init : states 0 = initState A B
  /-- Each round `r < R` performs a valid frozen ALT step. -/
  step : ∀ r < R, ALTStepFrozen G bound (states r) (states (r + 1)) (matchings r)

/-- An `R`-round execution of the ALT algorithm with strict freezing constraint `c(b) < bound`. -/
structure ALTRunFrozenLt [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (bound : ℝ) (states : ℕ → ALTState A B)
    (matchings : ℕ → Finset (A × B)) (R : ℕ) : Prop where
  /-- Initial state at round `0`. -/
  init : states 0 = initState A B
  /-- Each round `r < R` performs a valid strictly frozen ALT step. -/
  step : ∀ r < R, ALTStepFrozenLt G bound (states r) (states (r + 1)) (matchings r)

end StateAndDefs

section CMinAPI

variable {A B : Type*} [Fintype B]

/-- Every neighbor `b` of `a` bounds `cMin G c a` from above. -/
theorem cMin_le_cost {G : A × B → Bool} {c : B → ℕ} {a : A} {b : B}
    (h : G (a, b) = true) : cMin G c a ≤ (c b : WithTop ℕ) :=
  Finset.inf_le (mem_neighbors.mpr h)

/-- Lower bound characterization for `cMin G c a` by a natural number `k`. -/
theorem le_cMin_iff {G : A × B → Bool} {c : B → ℕ} {a : A} {k : ℕ} :
    (k : WithTop ℕ) ≤ cMin G c a ↔ ∀ b, G (a, b) = true → k ≤ c b := by
  simp only [cMin, Finset.le_inf_iff, mem_neighbors, Nat.cast_le]

/-- Strict upper bound characterization for `cMin G c a` by a natural number `k`. -/
theorem cMin_lt_iff {G : A × B → Bool} {c : B → ℕ} {a : A} {k : ℕ} :
    cMin G c a < (k : WithTop ℕ) ↔ ∃ b, G (a, b) = true ∧ c b < k := by
  rw [← not_iff_not]
  push Not
  simp only [le_cMin_iff]

/-- Characterization of `cMin G c a = k` for a finite natural number `k`. -/
theorem cMin_eq_coe_iff {G : A × B → Bool} {c : B → ℕ} {a : A} {k : ℕ} :
    cMin G c a = (k : WithTop ℕ) ↔
      (∃ b, G (a, b) = true ∧ c b = k) ∧ ∀ b, G (a, b) = true → k ≤ c b := by
  constructor
  · intro hk
    have hle : ∀ b, G (a, b) = true → k ≤ c b := le_cMin_iff.mp hk.ge
    have hlt : cMin G c a < ((k + 1 : ℕ) : WithTop ℕ) := by
      rw [hk]
      exact_mod_cast Nat.lt_succ_self k
    obtain ⟨b, hab, hcb⟩ := cMin_lt_iff.mp hlt
    exact ⟨⟨b, hab, by have := hle b hab; omega⟩, hle⟩
  · rintro ⟨⟨b, hab, rfl⟩, hle⟩
    exact le_antisymm (cMin_le_cost hab) (le_cMin_iff.mpr hle)

/-- A non-isolated vertex `a` attains its minimum counter at some neighbor `b ∈ Γ(a)`. -/
theorem exists_adj_cost_eq_cMin {G : A × B → Bool} {c : B → ℕ} {a : A}
    (hne : ∃ b, G (a, b) = true) :
    ∃ b, G (a, b) = true ∧ (c b : WithTop ℕ) = cMin G c a := by
  have hne' : (neighbors G a).Nonempty := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, mem_neighbors.mpr hb⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (neighbors G a) c hne'
  refine ⟨b, mem_neighbors.mp hb, ?_⟩
  symm
  rw [cMin_eq_coe_iff]
  exact ⟨⟨b, mem_neighbors.mp hb, rfl⟩, fun b' hb' ↦ hmin b' (mem_neighbors.mpr hb')⟩

/-- A non-isolated vertex has finite `cMin G c a`. -/
theorem cMin_ne_top_of_adj {G : A × B → Bool} {c : B → ℕ} {a : A} {b : B}
    (h : G (a, b) = true) : cMin G c a ≠ ⊤ :=
  ne_top_of_le_ne_top (WithTop.coe_ne_top) (cMin_le_cost h)

/-- Monotonicity of `cMin` in the counter function `c`. -/
theorem cMin_mono_cost {G : A × B → Bool} {c₁ c₂ : B → ℕ}
    (h : ∀ b, c₁ b ≤ c₂ b) (a : A) : cMin G c₁ a ≤ cMin G c₂ a := by
  apply Finset.le_inf
  intro b hb
  exact le_trans (cMin_le_cost (mem_neighbors.mp hb)) (WithTop.coe_le_coe.mpr (h b))

/-- Exact characterization of `cMinReal G c a < r`. -/
theorem cMinReal_lt_iff {G : A × B → Bool} {c : B → ℕ} {a : A} {r : ℝ} :
    cMinReal G c a < (r : WithTop ℝ) ↔ ∃ b, G (a, b) = true ∧ (c b : ℝ) < r := by
  unfold cMinReal
  cases hm : cMin G c a with
  | top =>
    simp only [WithTop.map_top, not_top_lt, false_iff, not_exists, not_and]
    intro b hb
    exact absurd hm (cMin_ne_top_of_adj hb)
  | coe m =>
    rw [WithTop.map_coe, WithTop.coe_lt_coe]
    obtain ⟨⟨b₀, hb₀, hcb₀⟩, hle⟩ := cMin_eq_coe_iff.mp hm
    constructor
    · intro hmr
      exact ⟨b₀, hb₀, hcb₀.symm ▸ hmr⟩
    · rintro ⟨b, hb, hbr⟩
      have hmb : (m : ℝ) ≤ (c b : ℝ) := by exact_mod_cast hle b hb
      linarith

/-- Exact characterization of `r ≤ cMinReal G c a`. -/
theorem le_cMinReal_iff {G : A × B → Bool} {c : B → ℕ} {a : A} {r : ℝ} :
    (r : WithTop ℝ) ≤ cMinReal G c a ↔ ∀ b, G (a, b) = true → r ≤ (c b : ℝ) := by
  rw [← not_iff_not]
  push Not
  exact cMinReal_lt_iff

/-- Comparison of `cMinReal G c a` against a positive real `r` matches comparison of `cMin G c a`
against `⌈r⌉₊`. -/
theorem cMinReal_lt_iff_cMin_lt_ceil {G : A × B → Bool} {c : B → ℕ} {a : A} {r : ℝ} :
    cMinReal G c a < (r : WithTop ℝ) ↔ cMin G c a < (Nat.ceil r : WithTop ℕ) := by
  rw [cMinReal_lt_iff, cMin_lt_iff]
  constructor
  · rintro ⟨b, hb, hbr⟩
    exact ⟨b, hb, Nat.lt_ceil.mpr hbr⟩
  · rintro ⟨b, hb, hbc⟩
    exact ⟨b, hb, Nat.lt_ceil.mp hbc⟩

end CMinAPI

section DemandAndUpdateAPI

variable {A B : Type*}

/-- Edge membership characterization for the demand subgraph `demandGraph`. -/
theorem demandGraph_eq_true_iff [Fintype B] [DecidableEq A]
    {G : A × B → Bool} {M : Finset (A × B)} {c : B → ℕ} {a : A} {b : B} :
    demandGraph G M c (a, b) = true ↔
      G (a, b) = true ∧ a ∉ matchedLeft M ∧ (c b : WithTop ℕ) = cMin G c a := by
  simp [demandGraph, Bool.and_eq_true, and_assoc]

/-- Edge membership characterization for the frozen demand subgraph `demandGraphFrozen`. -/
theorem demandGraphFrozen_eq_true_iff [Fintype B] [DecidableEq A]
    {G : A × B → Bool} {M : Finset (A × B)} {c : B → ℕ} {bound : ℝ} {a : A} {b : B} :
    demandGraphFrozen G M c bound (a, b) = true ↔
      demandGraph G M c (a, b) = true ∧ (c b : ℝ) ≤ bound := by
  classical
  simp [demandGraphFrozen, Bool.and_eq_true]

/-- Edge membership characterization for `demandGraphFrozenLt`. -/
theorem demandGraphFrozenLt_eq_true_iff [Fintype B] [DecidableEq A]
    {G : A × B → Bool} {M : Finset (A × B)} {c : B → ℕ} {bound : ℝ} {a : A} {b : B} :
    demandGraphFrozenLt G M c bound (a, b) = true ↔
      demandGraph G M c (a, b) = true ∧ (c b : ℝ) < bound := by
  classical
  simp [demandGraphFrozenLt, Bool.and_eq_true]

/-- If every vertex cost satisfies `c b ≤ bound`, the frozen demand subgraph coincides with the
unfrozen demand subgraph. -/
theorem demandGraphFrozen_eq_of_cost_le [Fintype B] [DecidableEq A]
    {G : A × B → Bool} {M : Finset (A × B)} {c : B → ℕ} {bound : ℝ}
    (hb : ∀ b, (c b : ℝ) ≤ bound) :
    demandGraphFrozen G M c bound = demandGraph G M c := by
  funext ⟨a, b⟩
  apply Bool.eq_iff_iff.mpr
  rw [demandGraphFrozen_eq_true_iff]
  exact ⟨And.left, fun h ↦ ⟨h, hb b⟩⟩

/-- If every vertex cost satisfies `c b < bound`, the strictly frozen demand subgraph coincides
with the unfrozen demand subgraph. -/
theorem demandGraphFrozenLt_eq_of_cost_lt [Fintype B] [DecidableEq A]
    {G : A × B → Bool} {M : Finset (A × B)} {c : B → ℕ} {bound : ℝ}
    (hb : ∀ b, (c b : ℝ) < bound) :
    demandGraphFrozenLt G M c bound = demandGraph G M c := by
  funext ⟨a, b⟩
  apply Bool.eq_iff_iff.mpr
  rw [demandGraphFrozenLt_eq_true_iff]
  exact ⟨And.left, fun h ↦ ⟨h, hb b⟩⟩

/-- Membership characterization for `updateMatching`. -/
theorem mem_updateMatching [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} {e : A × B} :
    e ∈ updateMatching M N ↔ (e ∈ M ∧ e.2 ∉ matchedRight N) ∨ e ∈ N := by
  simp [updateMatching]

/-- Right-matched vertices after `updateMatching M N` are `matchedRight M ∪ matchedRight N`. -/
theorem matchedRight_updateMatching [DecidableEq A] [DecidableEq B]
    (M N : Finset (A × B)) :
    matchedRight (updateMatching M N) = matchedRight M ∪ matchedRight N := by
  ext b
  simp only [mem_matchedRight, Finset.mem_union, mem_updateMatching]
  constructor
  · rintro ⟨a, ⟨hM, _⟩ | hN⟩
    · exact Or.inl ⟨a, hM⟩
    · exact Or.inr ⟨a, hN⟩
  · rintro (⟨a, hM⟩ | ⟨a, hN⟩)
    · by_cases hb : b ∈ matchedRight N
      · obtain ⟨a', hN'⟩ := mem_matchedRight.mp hb
        exact ⟨a', Or.inr hN'⟩
      · exact ⟨a, Or.inl ⟨hM, mem_matchedRight.not.mp hb⟩⟩
    · exact ⟨a, Or.inr hN⟩

/-- Any matching `N` in `demandGraph G M c` is also a matching in `G`. -/
theorem isMatching_of_demandGraph [Fintype B] [DecidableEq A]
    {G : A × B → Bool} {M : Finset (A × B)} {c : B → ℕ} {N : Finset (A × B)}
    (hN : IsMatching (demandGraph G M c) N) : IsMatching G N := by
  refine ⟨fun e he ↦ ?_, hN.2.1, hN.2.2⟩
  exact (demandGraph_eq_true_iff.mp (hN.1 e he)).1

/-- Updating a matching `M` in `G` by a matching `N` in `demandGraph G M c` produces a valid
matching in `G`. -/
theorem isMatching_updateMatching [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M N : Finset (A × B)} {c : B → ℕ}
    (hM : IsMatching G M) (hN : IsMatching (demandGraph G M c) N) :
    IsMatching G (updateMatching M N) := by
  have hNG : IsMatching G N := isMatching_of_demandGraph hN
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_updateMatching.mp he with ⟨h1, _⟩ | h2
    · exact hM.1 e h1
    · exact hNG.1 e h2
  · intro a b₁ b₂ h₁ h₂
    rcases mem_updateMatching.mp h₁ with ⟨hM₁, _⟩ | hN₁ <;>
    rcases mem_updateMatching.mp h₂ with ⟨hM₂, _⟩ | hN₂
    · exact hM.2.1 a b₁ b₂ hM₁ hM₂
    · exact absurd (mem_matchedLeft.mpr ⟨b₁, hM₁⟩) (demandGraph_eq_true_iff.mp (hN.1 _ hN₂)).2.1
    · exact absurd (mem_matchedLeft.mpr ⟨b₂, hM₂⟩) (demandGraph_eq_true_iff.mp (hN.1 _ hN₁)).2.1
    · exact hNG.2.1 a b₁ b₂ hN₁ hN₂
  · intro a₁ a₂ b h₁ h₂
    rcases mem_updateMatching.mp h₁ with ⟨hM₁, hnot₁⟩ | hN₁ <;>
    rcases mem_updateMatching.mp h₂ with ⟨hM₂, hnot₂⟩ | hN₂
    · exact hM.2.2 a₁ a₂ b hM₁ hM₂
    · exact absurd (mem_matchedRight.mpr ⟨a₂, hN₂⟩) hnot₁
    · exact absurd (mem_matchedRight.mpr ⟨a₁, hN₁⟩) hnot₂
    · exact hNG.2.2 a₁ a₂ b hN₁ hN₂

/-- An `A`-vertex that was unmatched in `M` is matched in `updateMatching M N` iff it is matched
in `N`. -/
theorem mem_matchedLeft_updateMatching_iff_of_not_mem [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} {a : A} (ha : a ∉ matchedLeft M) :
    a ∈ matchedLeft (updateMatching M N) ↔ a ∈ matchedLeft N := by
  simp only [mem_matchedLeft, mem_updateMatching]
  constructor
  · rintro ⟨b, ⟨hM, _⟩ | hN⟩
    · exact absurd (mem_matchedLeft.mpr ⟨b, hM⟩) ha
    · exact ⟨b, hN⟩
  · rintro ⟨b, hN⟩
    exact ⟨b, Or.inr hN⟩

/-- Value of `updateCost c N b` when `b ∈ matchedRight N`. -/
theorem updateCost_of_mem [DecidableEq B] {c : B → ℕ} {N : Finset (A × B)} {b : B}
    (hb : b ∈ matchedRight N) : updateCost c N b = c b + 1 := by
  simp [updateCost, hb]

/-- Value of `updateCost c N b` when `b ∉ matchedRight N`. -/
theorem updateCost_of_not_mem [DecidableEq B] {c : B → ℕ} {N : Finset (A × B)} {b : B}
    (hb : b ∉ matchedRight N) : updateCost c N b = c b := by
  simp [updateCost, hb]

/-- `updateCost` never decreases any vertex counter. -/
theorem cost_le_updateCost [DecidableEq B] (c : B → ℕ) (N : Finset (A × B)) (b : B) :
    c b ≤ updateCost c N b := by
  unfold updateCost
  split_ifs <;> omega

end DemandAndUpdateAPI

section Existence

variable {A B : Type*}

private theorem exists_maximal_matching_from [Fintype A] (G : A × B → Bool) :
    ∀ k : ℕ, ∀ M : Finset (A × B), IsMatching G M →
      Fintype.card A - M.card ≤ k →
      ∃ N : Finset (A × B), IsMaximalMatching G N := by
  classical
  intro k
  induction k with
  | zero =>
    intro M hM hle
    refine ⟨M, hM, ?_⟩
    intro a b hab
    have hcard : M.card = Fintype.card A :=
      le_antisymm hM.card_le_card_left (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hle))
    have hfull : matchedLeft M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_matchedLeft hM, hcard]
    have ha : a ∈ matchedLeft M := hfull ▸ Finset.mem_univ a
    exact Or.inl (mem_matchedLeft.mp ha)
  | succ k ih =>
    intro M hM hle
    by_cases hmax : ∀ a b, G (a, b) = true → (∃ b', (a, b') ∈ M) ∨ (∃ a', (a', b) ∈ M)
    · exact ⟨M, hM, hmax⟩
    · push Not at hmax
      obtain ⟨a, b, hab, haM, hbM⟩ := hmax
      have hnotmem : (a, b) ∉ M := fun h ↦ haM b h
      have hM' : IsMatching G (insert (a, b) M) := by
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | heM
          · exact hab
          · exact hM.1 e heM
        · intro u v₁ v₂ h₁ h₂
          rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
          rcases Finset.mem_insert.mp h₂ with h2 | h2
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · exact absurd ((Prod.mk.inj h1).1 ▸ h2) (haM v₂)
          · exact absurd ((Prod.mk.inj h2).1 ▸ h1) (haM v₁)
          · exact hM.2.1 u v₁ v₂ h1 h2
        · intro u₁ u₂ v h₁ h₂
          rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
          rcases Finset.mem_insert.mp h₂ with h2 | h2
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · exact absurd ((Prod.mk.inj h1).2 ▸ h2) (hbM u₂)
          · exact absurd ((Prod.mk.inj h2).2 ▸ h1) (hbM u₁)
          · exact hM.2.2 u₁ u₂ v h1 h2
      have hcard' : (insert (a, b) M).card = M.card + 1 := Finset.card_insert_of_notMem hnotmem
      have hlt : M.card < Fintype.card A := by
        have hne : matchedLeft M ≠ Finset.univ := by
          intro hfull
          have ha : a ∈ matchedLeft M := hfull ▸ Finset.mem_univ a
          obtain ⟨b', hb'⟩ := mem_matchedLeft.mp ha
          exact haM b' hb'
        have hlt' : (matchedLeft M).card < Fintype.card A :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
        rwa [card_matchedLeft hM] at hlt'
      exact ih (insert (a, b) M) hM' (by omega)

/-- Every finite bipartite graph admits a maximal matching. -/
theorem exists_isMaximalMatching [Finite A] (G : A × B → Bool) :
    ∃ N : Finset (A × B), IsMaximalMatching G N := by
  have : Fintype A := Fintype.ofFinite A
  exact exists_maximal_matching_from G (Fintype.card A) ∅
    ⟨fun _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩
    (by simp)

/-- Non-vacuity of `ALTRun`: every finite bipartite graph admits a valid execution of Algorithm 1
for any number of rounds `R`. -/
theorem exists_altRun [Finite A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (R : ℕ) :
    ∃ (states : ℕ → ALTState A B) (matchings : ℕ → Finset (A × B)),
      ALTRun G states matchings R := by
  induction R with
  | zero =>
    exact ⟨fun _ ↦ initState A B, fun _ ↦ ∅, ⟨rfl, fun r hr ↦ absurd hr (Nat.not_lt_zero r)⟩⟩
  | succ R ih =>
    obtain ⟨states, matchings, hrun⟩ := ih
    obtain ⟨N, hN⟩ := exists_isMaximalMatching (demandGraph G (states R).matching (states R).cost)
    let sNext : ALTState A B :=
      ⟨updateMatching (states R).matching N, updateCost (states R).cost N⟩
    refine ⟨fun r ↦ if r = R + 1 then sNext else states r,
      fun r ↦ if r = R then N else matchings r, ?_, ?_⟩
    · simp [hrun.init]
    · intro r hr
      by_cases hrR : r = R
      · subst hrR
        have hne : r ≠ r + 1 := Nat.ne_of_lt (Nat.lt_succ_self r)
        simp only [hne, ↓reduceIte]
        exact ⟨hN, rfl, rfl⟩
      · have hlt : r < R := by omega
        have hne1 : r ≠ R + 1 := by omega
        have hne2 : r + 1 ≠ R + 1 := by omega
        simp only [hne1, hne2, hrR, ↓reduceIte]
        exact hrun.step r hlt

/-- Non-vacuity of `ALTRunFrozen`: every finite bipartite graph admits a valid frozen execution
for any freezing threshold `bound` and round count `R`. -/
theorem exists_altRunFrozen [Finite A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : A × B → Bool) (bound : ℝ) (R : ℕ) :
    ∃ (states : ℕ → ALTState A B) (matchings : ℕ → Finset (A × B)),
      ALTRunFrozen G bound states matchings R := by
  induction R with
  | zero =>
    exact ⟨fun _ ↦ initState A B, fun _ ↦ ∅, ⟨rfl, fun r hr ↦ absurd hr (Nat.not_lt_zero r)⟩⟩
  | succ R ih =>
    obtain ⟨states, matchings, hrun⟩ := ih
    obtain ⟨N, hN⟩ :=
      exists_isMaximalMatching (demandGraphFrozen G (states R).matching (states R).cost bound)
    let sNext : ALTState A B :=
      ⟨updateMatching (states R).matching N, updateCost (states R).cost N⟩
    refine ⟨fun r ↦ if r = R + 1 then sNext else states r,
      fun r ↦ if r = R then N else matchings r, ?_, ?_⟩
    · simp [hrun.init]
    · intro r hr
      by_cases hrR : r = R
      · subst hrR
        have hne : r ≠ r + 1 := Nat.ne_of_lt (Nat.lt_succ_self r)
        simp only [hne, ↓reduceIte]
        exact ⟨hN, rfl, rfl⟩
      · have hlt : r < R := by omega
        have hne1 : r ≠ R + 1 := by omega
        have hne2 : r + 1 ≠ R + 1 := by omega
        simp only [hne1, hne2, hrR, ↓reduceIte]
        exact hrun.step r hlt

end Existence

section BasicProperties

variable {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
variable {G : A × B → Bool} {states : ℕ → ALTState A B}
variable {matchings : ℕ → Finset (A × B)} {R : ℕ}

/-- Prefix property (`main.tex:142`): any `R`-round execution of the simplified ALT algorithm
restricts to a valid `R'`-round execution for every `R' ≤ R`. -/
theorem ALTRun.take (hrun : ALTRun G states matchings R) {R' : ℕ} (hR' : R' ≤ R) :
    ALTRun G states matchings R' :=
  ⟨hrun.init, fun r hr ↦ hrun.step r (lt_of_lt_of_le hr hR')⟩

/-- If every vertex counter stays `≤ bound` throughout an unfrozen execution, then the same
execution is a valid execution of the frozen ALT algorithm (`c(b) ≤ bound`). -/
theorem ALTRun.toFrozen (hrun : ALTRun G states matchings R) {bound : ℝ}
    (hb : ∀ r < R, ∀ b, ((states r).cost b : ℝ) ≤ bound) :
    ALTRunFrozen G bound states matchings R := by
  refine ⟨hrun.init, fun r hr ↦ ?_⟩
  have hstep := hrun.step r hr
  refine ⟨?_, hstep.matching_eq, hstep.cost_eq⟩
  rw [demandGraphFrozen_eq_of_cost_le (hb r hr)]
  exact hstep.isMaximal

/-- If every vertex counter stays `< bound` throughout an unfrozen execution, then the same
execution is a valid execution of the strictly frozen ALT algorithm (`c(b) < bound`). -/
theorem ALTRun.toFrozenLt (hrun : ALTRun G states matchings R) {bound : ℝ}
    (hb : ∀ r < R, ∀ b, ((states r).cost b : ℝ) < bound) :
    ALTRunFrozenLt G bound states matchings R := by
  refine ⟨hrun.init, fun r hr ↦ ?_⟩
  have hstep := hrun.step r hr
  refine ⟨?_, hstep.matching_eq, hstep.cost_eq⟩
  rw [demandGraphFrozenLt_eq_of_cost_lt (hb r hr)]
  exact hstep.isMaximal

/-- At every round `r ≤ R`, the maintained edge set `(states r).matching` is a matching in `G`. -/
theorem ALTRun.isMatching (hrun : ALTRun G states matchings R) :
    ∀ r ≤ R, IsMatching G (states r).matching := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [hrun.init, initState_matching]
    exact ⟨fun _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩
  | succ r ih =>
    intro hr
    have hstep := hrun.step r hr
    rw [hstep.matching_eq]
    exact isMatching_updateMatching (ih (Nat.le_of_succ_le hr)) hstep.isMaximal.1

/-- Single-step **P1** (`main.tex:159`): matched `B`-vertices remain matched in the next round. -/
theorem ALTRun.matchedRight_step_subset (hrun : ALTRun G states matchings R)
    {r : ℕ} (hr : r < R) :
    matchedRight (states r).matching ⊆ matchedRight (states (r + 1)).matching := by
  rw [(hrun.step r hr).matching_eq, matchedRight_updateMatching]
  exact Finset.subset_union_left

/-- Property **P1** (`main.tex:159`): once a `B`-vertex is matched, it remains matched in every
subsequent round. -/
theorem ALTRun.matchedRight_mono (hrun : ALTRun G states matchings R)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) :
    matchedRight (states r₁).matching ⊆ matchedRight (states r₂).matching := by
  induction h12 with
  | refl => exact Finset.Subset.refl _
  | @step m hm ih =>
    exact Finset.Subset.trans (ih (Nat.le_of_succ_le hr₂))
      (hrun.matchedRight_step_subset hr₂)

/-- Property **P1** (`main.tex:159`), cardinality form: the size of the maintained matching `M`
never decreases. -/
theorem ALTRun.card_matching_mono (hrun : ALTRun G states matchings R)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) :
    (states r₁).matching.card ≤ (states r₂).matching.card := by
  have h1 := hrun.isMatching r₁ (le_trans h12 hr₂)
  have h2 := hrun.isMatching r₂ hr₂
  rw [← card_matchedRight h1, ← card_matchedRight h2]
  exact Finset.card_le_card (hrun.matchedRight_mono h12 hr₂)

/-- Every `B`-vertex matched in `matchings r` is matched at round `r + 1` (and hence in every
later round `r₂ ≥ r + 1`). -/
theorem ALTRun.matchedRight_step_matching_subset (hrun : ALTRun G states matchings R)
    {r : ℕ} (hr : r < R) :
    matchedRight (matchings r) ⊆ matchedRight (states (r + 1)).matching := by
  rw [(hrun.step r hr).matching_eq, matchedRight_updateMatching]
  exact Finset.subset_union_right

/-- Consequence of **P1** (`main.tex:199`): any `B`-vertex unmatched at round `r` has counter
`0`. -/
theorem ALTRun.cost_eq_zero_of_not_mem_matchedRight (hrun : ALTRun G states matchings R) :
    ∀ r ≤ R, ∀ b, b ∉ matchedRight (states r).matching → (states r).cost b = 0 := by
  intro r
  induction r with
  | zero =>
    intro _ b _
    rw [hrun.init, initState_cost]
  | succ r ih =>
    intro hr b hb
    have hstep := hrun.step r hr
    have hbN : b ∉ matchedRight (matchings r) :=
      fun h ↦ hb (hrun.matchedRight_step_matching_subset hr h)
    have hbr : b ∉ matchedRight (states r).matching :=
      fun h ↦ hb (hrun.matchedRight_step_subset hr h)
    rw [hstep.cost_eq, updateCost_of_not_mem hbN]
    exact ih (Nat.le_of_succ_le hr) b hbr

/-- Property **P2** for `B`-vertices (`main.tex:160`): the counter `c(b)` never decreases. -/
theorem ALTRun.cost_mono (hrun : ALTRun G states matchings R)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (b : B) :
    (states r₁).cost b ≤ (states r₂).cost b := by
  induction h12 with
  | refl => exact le_refl _
  | @step m hm ih =>
    have hstep := hrun.step m hr₂
    exact le_trans (ih (Nat.le_of_succ_le hr₂))
      (hstep.cost_eq ▸ cost_le_updateCost (states m).cost (matchings m) b)

/-- Property **P2** for `A`-vertices (`main.tex:160`): `c_min(a)` never decreases. -/
theorem ALTRun.cMin_mono (hrun : ALTRun G states matchings R)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (a : A) :
    cMin G (states r₁).cost a ≤ cMin G (states r₂).cost a :=
  cMin_mono_cost (hrun.cost_mono h12 hr₂) a

/-- Property **P3** (`main.tex:161`): if a non-isolated vertex `a` is unmatched at the start of
round `r` and remains unmatched at the end of round `r`, then `c_min(a)` increases by `1`. -/
theorem ALTRun.cMin_succ_of_unmatched (hrun : ALTRun G states matchings R)
    {r : ℕ} (hr : r < R) {a : A}
    (ha_before : a ∉ matchedLeft (states r).matching)
    (ha_after : a ∉ matchedLeft (states (r + 1)).matching)
    (hne : ∃ b, G (a, b) = true) :
    cMin G (states (r + 1)).cost a = cMin G (states r).cost a + 1 := by
  have hstep := hrun.step r hr
  have haN : a ∉ matchedLeft (matchings r) := by
    intro h
    apply ha_after
    rw [hstep.matching_eq, mem_matchedLeft_updateMatching_iff_of_not_mem ha_before]
    exact h
  obtain ⟨b₀, hb₀, hcb₀⟩ := exists_adj_cost_eq_cMin (c := (states r).cost) hne
  have hm_eq : cMin G (states r).cost a = ((states r).cost b₀ : WithTop ℕ) := hcb₀.symm
  rw [hm_eq]
  have hcoe_add : ((states r).cost b₀ : WithTop ℕ) + 1 =
      (((states r).cost b₀ + 1 : ℕ) : WithTop ℕ) := rfl
  rw [hcoe_add, cMin_eq_coe_iff]
  have hb₀N : b₀ ∈ matchedRight (matchings r) := by
    have hedge : demandGraph G (states r).matching (states r).cost (a, b₀) = true :=
      demandGraph_eq_true_iff.mpr ⟨hb₀, ha_before, hcb₀⟩
    rcases hstep.isMaximal.2 a b₀ hedge with ⟨b', hb'⟩ | ⟨a', ha'⟩
    · exact absurd (mem_matchedLeft.mpr ⟨b', hb'⟩) haN
    · exact mem_matchedRight.mpr ⟨a', ha'⟩
  refine ⟨⟨b₀, hb₀, ?_⟩, ?_⟩
  · rw [hstep.cost_eq, updateCost_of_mem hb₀N]
  · intro b hb
    have hge : (states r).cost b₀ ≤ (states r).cost b :=
      (le_cMin_iff.mp hm_eq.ge) b hb
    by_cases heq : (states r).cost b = (states r).cost b₀
    · have hedge : demandGraph G (states r).matching (states r).cost (a, b) = true :=
        demandGraph_eq_true_iff.mpr ⟨hb, ha_before, by rw [heq, hcb₀]⟩
      have hbN : b ∈ matchedRight (matchings r) := by
        rcases hstep.isMaximal.2 a b hedge with ⟨b', hb'⟩ | ⟨a', ha'⟩
        · exact absurd (mem_matchedLeft.mpr ⟨b', hb'⟩) haN
        · exact mem_matchedRight.mpr ⟨a', ha'⟩
      rw [hstep.cost_eq, updateCost_of_mem hbN, heq]
    · have hgt : (states r).cost b₀ + 1 ≤ (states r).cost b := by omega
      exact le_trans hgt (hstep.cost_eq ▸ cost_le_updateCost (states r).cost (matchings r) b)

/-- Core matching-cost invariant (`main.tex:195-198`): at every round `r ≤ R`, if `(a, b) ∈ M_r`,
then `c_r(b) ≤ c_min,r(a) + 1`. -/
theorem ALTRun.cost_le_cMin_add_one (hrun : ALTRun G states matchings R) :
    ∀ r ≤ R, ∀ a b, (a, b) ∈ (states r).matching →
      ((states r).cost b : WithTop ℕ) ≤ cMin G (states r).cost a + 1 := by
  intro r
  induction r with
  | zero =>
    intro _ a b h
    rw [hrun.init, initState_matching] at h
    simp at h
  | succ r ih =>
    intro hr a b hab
    have hstep := hrun.step r hr
    have hmono : cMin G (states r).cost a ≤ cMin G (states (r + 1)).cost a :=
      hrun.cMin_mono (Nat.le_succ r) hr a
    rw [hstep.matching_eq, mem_updateMatching] at hab
    rcases hab with ⟨hM, hbnotN⟩ | hN
    · have hcb : (states (r + 1)).cost b = (states r).cost b := by
        rw [hstep.cost_eq, updateCost_of_not_mem hbnotN]
      rw [hcb]
      exact le_trans (ih (Nat.le_of_succ_le hr) a b hM) (add_le_add_left hmono 1)
    · have hbN : b ∈ matchedRight (matchings r) := mem_matchedRight.mpr ⟨a, hN⟩
      have hdem := demandGraph_eq_true_iff.mp (hstep.isMaximal.1.1 (a, b) hN)
      have hcb : (states (r + 1)).cost b = (states r).cost b + 1 := by
        rw [hstep.cost_eq, updateCost_of_mem hbN]
      rw [hcb, Nat.cast_add, Nat.cast_one, hdem.2.2]
      exact add_le_add_left hmono 1

end BasicProperties

attribute [nolint defsWithUnderscore] ALTState.matching ALTState.cost initState neighbors cMin
  cMinReal IsSaturated demandGraph demandGraphFrozen demandGraphFrozenLt updateMatching updateCost

end Papers.arxiv_2607_07439

end
