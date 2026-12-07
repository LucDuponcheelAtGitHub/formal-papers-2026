module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2609_00394.Clock
public import Papers.arxiv_2609_00394.SlidingGap

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unified Multi-Clock Construction and Many-Clock Pseudosimilarity Chains

Formalization of the unified $r$-clock engine ($r \ge 1$, $r \ne 3$) and Section 6 (Theorem 6.1)
of Sergey Ivanov's paper *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex
Deletions* (`arXiv:2609.00394v1`), proved under standard Lean axioms:

1. **Unified $r$-clock construction (`multiClockAmbient`, `multiClockStage`)**: for $r \ge 1$,
   $r \ne 3$, and pairwise coprime moduli $m_0, \ldots, m_{r-1} \ge 6$ with $L = \prod_j m_j$,
   joining $X = \{x_0, \ldots, x_{L-1}\}$ to $a^{(j)}_{k \bmod m_j}$ across all $r$ clocks yields
   connected asymmetric stage graphs $G_i = H - \{x_0, \ldots, x_{i-1}\}$ ($1 \le i \le L - 1$)
   with no universal vertices, pseudosimilar pairs $(x_i, x_{L-1})$ ($1 \le i \le L - 2$), and
   $\mathrm{psd}(G_1) \ge L - 2$.
2. **Many-clock chains (`manyClockStage_*`)**: specialization to $r \ge 4$ clocks, giving
   $|V(G_1)| = L + 2 \sum_j m_j - 1$, $\mathrm{psd}(G_1) \ge |V(G_1)| - 2 \sum_j m_j - 1$, and
   connectedness and asymmetry at every stage along the active pseudosimilarity chain.

## Main declarations

- **Unified $r$-clock engine**: `multiClockProd`, `multiClockProd_eq`, `instNeZeroMultiClockProd`,
  `dvd_multiClockProd`, `multiClockProd_pos`, `six_le_multiClockProd`, `MultiClockVertex`,
  `multiClockAmbient`, `multiClockRotation`, `multiClockDeleted`, `multiClockStage`,
  `multiClockStage_connected`, `multiClockStage_not_isUniversal`, `multiClockStage_isAsymmetric`,
  `multiClockStage_isPseudosimilar`, `multiClockStage_one_card`, `multiClockStage_activeChain`,
  `multiClockStage_activeChain_stageIso`, `multiClockStage_activeChain_firstStageIso`,
  `multiClockStage_activeChain_isActive`, `multiClockStage_one_depth_ge`.
- **Many-clock theorems**: `manyClockStage_connected`, `manyClockStage_isAsymmetric`,
  `manyClockStage_connected_and_isAsymmetric`, `manyClockStage_isPseudosimilar`,
  `manyClockStage_one_card`, `manyClockStage_one_depth_ge`,
  `manyClockStage_one_depth_eq_card_sub`,
  `manyClockStage_chain_intermediate_connected_and_isAsymmetric`,
  `manyClockStage_chain_stage_connected_and_isAsymmetric`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`): Section 6 (`\label{thm:many-clock}`, lines 323–358) and Appendix A.10
  (`\label{app:many-clock}`, lines 562–581).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00394

open scoped Function

/-! ### 1. Unified Multi-Clock Construction -/

/-- Product `∏ j : Fin r, m j` of the clock moduli `m : Fin r → ℕ`. -/
def multiClockProd {r : ℕ} (m : Fin r → ℕ) : ℕ := ∏ j : Fin r, m j

/-- Definitional unfolding of `multiClockProd`. -/
theorem multiClockProd_eq {r : ℕ} (m : Fin r → ℕ) : multiClockProd m = ∏ j : Fin r, m j := by rfl

/-- If every clock modulus `m j` is nonzero, then `multiClockProd m` is nonzero. -/
instance instNeZeroMultiClockProd {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)] :
    NeZero (multiClockProd m) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun j _ ↦ NeZero.ne (m j)⟩

/-- Each clock modulus `m j` divides `multiClockProd m`. -/
theorem dvd_multiClockProd {r : ℕ} (m : Fin r → ℕ) (j : Fin r) : m j ∣ multiClockProd m := by
  rw [multiClockProd_eq]; exact Finset.dvd_prod_of_mem m (Finset.mem_univ j)

/-- If every clock modulus satisfies `6 ≤ m j`, then `0 < multiClockProd m`. -/
theorem multiClockProd_pos {r : ℕ} {m : Fin r → ℕ} (hm : ∀ j, 6 ≤ m j) : 0 < multiClockProd m := by
  rw [multiClockProd_eq]; exact Finset.prod_pos fun j _ ↦ by have := hm j; omega

/-- If `1 ≤ r` and every clock modulus satisfies `6 ≤ m j`, then `6 ≤ multiClockProd m`. -/
theorem six_le_multiClockProd {r : ℕ} {m : Fin r → ℕ} (hr1 : 1 ≤ r) (hm : ∀ j, 6 ≤ m j) :
    6 ≤ multiClockProd m := by
  let j₀ : Fin r := ⟨0, hr1⟩
  have hle := Nat.le_of_dvd (multiClockProd_pos hm) (dvd_multiClockProd m j₀)
  have hm0 := hm j₀; omega

private lemma zmod_cast_add {r : ℕ} (m : Fin r → ℕ) (j : Fin r) (a b : ZMod (multiClockProd m)) :
    (ZMod.cast (a + b) : ZMod (m j)) = (ZMod.cast a : ZMod (m j)) + (ZMod.cast b : ZMod (m j)) :=
  ZMod.cast_add (dvd_multiClockProd m j) a b

/-- Vertex type `(Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) ⊕ ZMod (multiClockProd m)` of the
`r`-clock ambient graph `multiClockAmbient m`. -/
abbrev MultiClockVertex {r : ℕ} (m : Fin r → ℕ) : Type :=
  (Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) ⊕ ZMod (multiClockProd m)

/-- The `r`-clock ambient graph `H`, formed by taking the disjoint union of `r` cyclic clocks
`clockGraph (m j)` and joining each `x_k` (`k : ZMod (multiClockProd m)`) to `a^{(j)}_{k mod m_j}`
for every `j : Fin r`. -/
def multiClockAmbient {r : ℕ} (m : Fin r → ℕ) : SimpleGraph (MultiClockVertex m) where
  Adj
    | .inl ⟨j₁, u⟩, .inl ⟨j₂, v⟩ =>
        if h : j₁ = j₂ then (clockGraph (m j₂)).Adj (h ▸ u) v else False
    | .inr _, .inr _ => False
    | .inr k, .inl ⟨j, u⟩ => u = .inl (ZMod.cast k : ZMod (m j))
    | .inl ⟨j, u⟩, .inr k => u = .inl (ZMod.cast k : ZMod (m j))
  symm := ⟨by
    rintro (⟨j₁, u⟩ | k₁) (⟨j₂, v⟩ | k₂) h
    · dsimp only at h ⊢
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceDIte] at h ⊢; exact h.symm
      · simp only [hj, ↓reduceDIte] at h
    all_goals exact h⟩
  loopless := ⟨by
    rintro (⟨j, u⟩ | k) h
    · dsimp only at h; simp only [↓reduceDIte] at h; exact (clockGraph (m j)).loopless.irrefl u h
    · exact h⟩

/-- Adjacency within the same clock `j` in `multiClockAmbient m`. -/
@[simp] theorem multiClockAmbient_adj_inl_inl_same {r : ℕ} (m : Fin r → ℕ) (j : Fin r)
    (u v : ZMod (m j) ⊕ ZMod (m j)) :
    (multiClockAmbient m).Adj (.inl ⟨j, u⟩) (.inl ⟨j, v⟩) ↔ (clockGraph (m j)).Adj u v := by
  change (if h : j = j then (clockGraph (m j)).Adj (h ▸ u) v else False) ↔ _; simp

/-- Vertices in distinct clocks `j₁ ≠ j₂` are non-adjacent in `multiClockAmbient m`. -/
@[simp] theorem multiClockAmbient_adj_inl_inl_of_ne {r : ℕ} (m : Fin r → ℕ) {j₁ j₂ : Fin r}
    (h : j₁ ≠ j₂) (u : ZMod (m j₁) ⊕ ZMod (m j₁)) (v : ZMod (m j₂) ⊕ ZMod (m j₂)) :
    (multiClockAmbient m).Adj (.inl ⟨j₁, u⟩) (.inl ⟨j₂, v⟩) ↔ False := by
  change (if h' : j₁ = j₂ then (clockGraph (m j₂)).Adj (h' ▸ u) v else False) ↔ False; simp [h]

/-- Vertices in the independent set `X` are non-adjacent in `multiClockAmbient m`. -/
@[simp] theorem multiClockAmbient_adj_inr_inr {r : ℕ} (m : Fin r → ℕ)
    (k₁ k₂ : ZMod (multiClockProd m)) :
    (multiClockAmbient m).Adj (.inr k₁) (.inr k₂) ↔ False := by rfl

/-- Adjacency between `x_k` and a clock vertex in `multiClockAmbient m`. -/
@[simp] theorem multiClockAmbient_adj_inr_inl {r : ℕ} (m : Fin r → ℕ)
    (k : ZMod (multiClockProd m)) (j : Fin r) (u : ZMod (m j) ⊕ ZMod (m j)) :
    (multiClockAmbient m).Adj (.inr k) (.inl ⟨j, u⟩) ↔
      u = .inl (ZMod.cast k : ZMod (m j)) := by rfl

/-- Adjacency between a clock vertex and `x_k` in `multiClockAmbient m`. -/
@[simp] theorem multiClockAmbient_adj_inl_inr {r : ℕ} (m : Fin r → ℕ)
    (j : Fin r) (u : ZMod (m j) ⊕ ZMod (m j)) (k : ZMod (multiClockProd m)) :
    (multiClockAmbient m).Adj (.inl ⟨j, u⟩) (.inr k) ↔
      u = .inl (ZMod.cast k : ZMod (m j)) := by rfl

/-- Decidable adjacency instance for `multiClockAmbient m`. -/
instance instDecidableRelMultiClockAmbientAdj {r : ℕ} (m : Fin r → ℕ) :
    DecidableRel (multiClockAmbient m).Adj
  | .inl ⟨j₁, u⟩, .inl ⟨j₂, v⟩ =>
      if h : j₁ = j₂ then by
        subst h; exact decidable_of_iff _ (multiClockAmbient_adj_inl_inl_same m j₁ u v).symm
      else decidable_of_iff False (multiClockAmbient_adj_inl_inl_of_ne m h u v).symm
  | .inr k₁, .inr k₂ => decidable_of_iff False (multiClockAmbient_adj_inr_inr m k₁ k₂).symm
  | .inr k, .inl ⟨j, u⟩ => decidable_of_iff _ (multiClockAmbient_adj_inr_inl m k j u).symm
  | .inl ⟨j, u⟩, .inr k => decidable_of_iff _ (multiClockAmbient_adj_inl_inr m j u k).symm

/-- Simultaneous cyclic rotation of `multiClockAmbient m` by `d : ZMod (multiClockProd m)`,
rotating each clock `j` by `ZMod.cast d : ZMod (m j)` and shifting `x_k ↦ x_{k + d}`. -/
def multiClockRotation {r : ℕ} (m : Fin r → ℕ) (d : ZMod (multiClockProd m)) :
    multiClockAmbient m ≃g multiClockAmbient m where
  toFun
    | .inl ⟨j, u⟩ => .inl ⟨j, clockRotation (m j) (ZMod.cast d : ZMod (m j)) u⟩
    | .inr k => .inr (k + d)
  invFun
    | .inl ⟨j, u⟩ => .inl ⟨j, (clockRotation (m j) (ZMod.cast d : ZMod (m j))).symm u⟩
    | .inr k => .inr (k - d)
  left_inv := by rintro (⟨j, u⟩ | k) <;> simp
  right_inv := by rintro (⟨j, u⟩ | k) <;> simp
  map_rel_iff' := by
    rintro (⟨j₁, u⟩ | k₁) (⟨j₂, v⟩ | k₂)
    · by_cases hj : j₁ = j₂
      · subst hj; simp [(clockRotation (m j₁) (ZMod.cast d : ZMod (m j₁))).map_rel_iff]
      · simp [hj]
    · rcases u with s | s <;> simp [zmod_cast_add]
    · rcases v with s | s <;> simp [zmod_cast_add]
    · exact Iff.rfl

/-- Left-summand evaluation of `multiClockRotation m d`. -/
@[simp] theorem multiClockRotation_apply_inl {r : ℕ} (m : Fin r → ℕ)
    (d : ZMod (multiClockProd m)) (j : Fin r) (u : ZMod (m j) ⊕ ZMod (m j)) :
    multiClockRotation m d (.inl ⟨j, u⟩) =
      .inl ⟨j, clockRotation (m j) (ZMod.cast d : ZMod (m j)) u⟩ := by rfl

/-- Right-summand evaluation of `multiClockRotation m d`. -/
@[simp] theorem multiClockRotation_apply_inr {r : ℕ} (m : Fin r → ℕ)
    (d k : ZMod (multiClockProd m)) : multiClockRotation m d (.inr k) = .inr (k + d) := by rfl

/-- Left-summand inverse evaluation of `multiClockRotation m d`. -/
@[simp] theorem multiClockRotation_symm_apply_inl {r : ℕ} (m : Fin r → ℕ)
    (d : ZMod (multiClockProd m)) (j : Fin r) (u : ZMod (m j) ⊕ ZMod (m j)) :
    (multiClockRotation m d).symm (.inl ⟨j, u⟩) =
      .inl ⟨j, (clockRotation (m j) (ZMod.cast d : ZMod (m j))).symm u⟩ := by rfl

/-- Right-summand inverse evaluation of `multiClockRotation m d`. -/
@[simp] theorem multiClockRotation_symm_apply_inr {r : ℕ} (m : Fin r → ℕ)
    (d k : ZMod (multiClockProd m)) :
    (multiClockRotation m d).symm (.inr k) = .inr (k - d) := by rfl

/-- The deleted vertex set `{x_0, ..., x_{i-1}}` at stage `i` of `multiClockAmbient m`. -/
abbrev multiClockDeleted {r : ℕ} (m : Fin r → ℕ) (i : ℕ) : Set (MultiClockVertex m) :=
  slidingGapDeleted Sum.inr i

/-- Decidable membership in `multiClockDeleted m i`. -/
instance instDecidablePredMemMultiClockDeleted {r : ℕ} (m : Fin r → ℕ) (i : ℕ) :
    DecidablePred (· ∈ multiClockDeleted m i) := fun w ↦
  decidable_of_iff
    (∃ j ∈ Finset.range i, (Sum.inr (j : ZMod (multiClockProd m)) : MultiClockVertex m) = w)
    (by simp [multiClockDeleted, mem_slidingGapDeleted_iff])

/-- The stage-`i` induced subgraph `G_i = H - {x_0, ..., x_{i-1}}` of `multiClockAmbient m`. -/
abbrev multiClockStage {r : ℕ} (m : Fin r → ℕ) (i : ℕ) :
    SimpleGraph {v : MultiClockVertex m // v ∉ multiClockDeleted m i} :=
  (multiClockAmbient m).induce (multiClockDeleted m i)ᶜ

private lemma inl_notMem {r : ℕ} (m : Fin r → ℕ) (i : ℕ)
    (w : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) : Sum.inl w ∉ multiClockDeleted m i := by
  simp [multiClockDeleted, mem_slidingGapDeleted_iff]

/-- Fintype instance for neighbor sets of `multiClockStage m i`. -/
instance instFintypeMultiClockStageNeighborSet {r : ℕ} (m : Fin r → ℕ)
    [NeZero (multiClockProd m)] (i : ℕ)
    (v : {w : MultiClockVertex m // w ∉ multiClockDeleted m i}) :
    Fintype ((multiClockStage m i).neighborSet v) := by
  let s : Finset (MultiClockVertex m) := match v.1 with
    | .inl ⟨j, .inl a⟩ =>
        {.inl ⟨j, .inl (a - 1)⟩, .inl ⟨j, .inl (a + 1)⟩, .inl ⟨j, .inr a⟩,
          .inl ⟨j, .inr (a - 1)⟩, .inl ⟨j, .inr (a - 3)⟩} ∪
          (Finset.univ : Finset (ZMod (multiClockProd m))).map ⟨Sum.inr, Sum.inr_injective⟩
    | .inl ⟨j, .inr b⟩ => {.inl ⟨j, .inl b⟩, .inl ⟨j, .inl (b + 1)⟩, .inl ⟨j, .inl (b + 3)⟩}
    | .inr k => (Finset.univ : Finset (Fin r)).map
        ⟨fun j ↦ .inl ⟨j, .inl (ZMod.cast k : ZMod (m j))⟩, fun _ _ h ↦ by cases h; rfl⟩
  refine Fintype.ofEquiv ((s.subtype (· ∉ multiClockDeleted m i)).filter
      (· ∈ (multiClockStage m i).neighborSet v))
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr ?_, x.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rcases v with ⟨⟨j, a | b⟩ | k, hv⟩ <;> rcases x with ⟨⟨⟨j', u | u⟩ | l, hx⟩, hadj⟩
  · obtain rfl : j = j' := by by_contra hne; exact absurd hadj (by simp [hne])
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
      multiClockAmbient_adj_inl_inl_same, clockGraph_adj_inl_inl_iff] at hadj
    rcases hadj.2 with rfl | h
    · simp [s]
    · obtain rfl : u = a - 1 := by linear_combination -h
      simp [s]
  · obtain rfl : j = j' := by by_contra hne; exact absurd hadj (by simp [hne])
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
      multiClockAmbient_adj_inl_inl_same, clockGraph_adj_inl_inr] at hadj
    rcases hadj with rfl | h | h
    · simp [s]
    · obtain rfl : u = a - 1 := by linear_combination -h
      simp [s]
    · obtain rfl : u = a - 3 := by linear_combination -h
      simp [s]
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩)
  · obtain rfl : j = j' := by by_contra hne; exact absurd hadj (by simp [hne])
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
      multiClockAmbient_adj_inl_inl_same, clockGraph_adj_inr_inl] at hadj
    rcases hadj with rfl | rfl | rfl <;> simp [s]
  · by_cases hne : j = j' <;> [subst hne; skip] <;> exact False.elim (by simp [*] at hadj)
  · exact False.elim (by simp at hadj)
  · obtain rfl : u = ZMod.cast k := by simpa using hadj
    exact Finset.mem_map.mpr ⟨j', Finset.mem_univ j', rfl⟩
  all_goals exact False.elim (by simp at hadj)

private def multiClockToStageEmbedding {r : ℕ} (m : Fin r → ℕ) (i : ℕ) (j : Fin r) :
    clockGraph (m j) ↪g multiClockStage m i where
  toFun u := ⟨.inl ⟨j, u⟩, inl_notMem m i ⟨j, u⟩⟩
  inj' _ _ h := by
    cases (Sum.inl.inj (Subtype.ext_iff.mp h) : (⟨j, _⟩ : Σ k, ZMod (m k) ⊕ ZMod (m k)) = ⟨j, _⟩)
    rfl
  map_rel_iff' := @fun u v ↦ multiClockAmbient_adj_inl_inl_same m j u v

@[simp] private lemma multiClockToStageEmbedding_apply {r : ℕ} (m : Fin r → ℕ) (i : ℕ) (j : Fin r)
    (u : ZMod (m j) ⊕ ZMod (m j)) :
    (multiClockToStageEmbedding m i j u : MultiClockVertex m) = .inl ⟨j, u⟩ := rfl

/-- For `r ≥ 1`, clock moduli `m j ≥ 6`, and `i ≤ multiClockProd m - 1`, the stage graph
`multiClockStage m i` is connected. -/
theorem multiClockStage_connected {r i : ℕ} {m : Fin r → ℕ}
    (hr1 : 1 ≤ r) (hm : ∀ j, 6 ≤ m j) (him : i ≤ multiClockProd m - 1) :
    (multiClockStage m i).Connected := by
  have hL6 : 6 ≤ multiClockProd m := six_le_multiClockProd hr1 hm
  let j₀ : Fin r := ⟨0, hr1⟩
  let base := multiClockToStageEmbedding m i j₀ (.inl 0)
  let k₀ : ZMod (multiClockProd m) := (i : ZMod (multiClockProd m))
  let x₀ : {v : MultiClockVertex m // v ∉ multiClockDeleted m i} :=
    ⟨.inr k₀, slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩
  have hreach_x₀ : (multiClockStage m i).Reachable base x₀ := by
    refine ((clockGraph_connected (hm j₀) (.inl 0) (.inl (ZMod.cast k₀ : ZMod (m j₀)))).map
      (multiClockToStageEmbedding m i j₀).toHom).trans (SimpleGraph.Adj.reachable ?_)
    change (multiClockAmbient m).Adj (.inl ⟨j₀, .inl (ZMod.cast k₀ : ZMod (m j₀))⟩) (.inr k₀); simp
  have hreach : ∀ v : {v : MultiClockVertex m // v ∉ multiClockDeleted m i},
      (multiClockStage m i).Reachable base v := by
    rintro ⟨⟨j, u⟩ | k, hv⟩
    · refine hreach_x₀.trans ((SimpleGraph.Adj.reachable ?_).trans
        ((clockGraph_connected (hm j) (.inl (ZMod.cast k₀ : ZMod (m j))) u).map
          (multiClockToStageEmbedding m i j).toHom))
      change (multiClockAmbient m).Adj (.inr k₀) (.inl ⟨j, .inl (ZMod.cast k₀ : ZMod (m j))⟩)
      simp
    · refine ((clockGraph_connected (hm j₀) (.inl 0) (.inl (ZMod.cast k : ZMod (m j₀)))).map
        (multiClockToStageEmbedding m i j₀).toHom).trans (SimpleGraph.Adj.reachable ?_)
      change (multiClockAmbient m).Adj (.inl ⟨j₀, .inl (ZMod.cast k : ZMod (m j₀))⟩) (.inr k)
      simp
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨base⟩ }

/-- For `r ≥ 1` and clock moduli `m j ≥ 6`, no vertex of `multiClockStage m i` is universal. -/
theorem multiClockStage_not_isUniversal {r i : ℕ} {m : Fin r → ℕ}
    (hr1 : 1 ≤ r) (hm : ∀ j, 6 ≤ m j)
    (v : {w : MultiClockVertex m // w ∉ multiClockDeleted m i}) :
    ¬ (multiClockStage m i).IsUniversal v := by
  intro hv; rcases v with ⟨⟨j, u⟩ | k, hv_mem⟩
  · apply clockGraph_not_isUniversal (hm j) u; intro w hne
    exact (multiClockToStageEmbedding m i j).map_rel_iff.mp
      (hv fun h ↦ hne ((multiClockToStageEmbedding m i j).injective h))
  · let b := multiClockToStageEmbedding m i ⟨0, hr1⟩ (.inr 0)
    have hadj : (multiClockStage m i).Adj ⟨.inr k, hv_mem⟩ b :=
      hv fun h ↦ Sum.inr_ne_inl (Subtype.ext_iff.mp h)
    change (multiClockAmbient m).Adj (.inr k) (.inl ⟨⟨0, hr1⟩, .inr 0⟩) at hadj; simp at hadj

private lemma multiClockStage_degree_inr {r : ℕ} (m : Fin r → ℕ) [NeZero (multiClockProd m)]
    (i : ℕ) (k : ZMod (multiClockProd m)) (hk : Sum.inr k ∉ multiClockDeleted m i) :
    (multiClockStage m i).degree ⟨.inr k, hk⟩ = r := by
  let e : Fin r ≃ (multiClockStage m i).neighborSet ⟨.inr k, hk⟩ :=
    { toFun := fun j ↦ ⟨⟨.inl ⟨j, .inl (ZMod.cast k : ZMod (m j))⟩, inl_notMem m i _⟩, by simp⟩
      invFun := fun
        | ⟨⟨.inl ⟨j, _⟩, _⟩, _⟩ => j
        | ⟨⟨.inr _, _⟩, hadj⟩ => False.elim (by simp at hadj)
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨⟨j, u⟩ | k', hw⟩, hadj⟩
        · obtain rfl : u = .inl (ZMod.cast k : ZMod (m j)) := by simpa using hadj
          rfl
        · exact False.elim (by simp at hadj) }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_fin]

private lemma multiClockStage_degree_inl_inr {r : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hm : ∀ j, 6 ≤ m j) (i : ℕ) (j : Fin r) (s : ZMod (m j)) :
    (multiClockStage m i).degree ⟨.inl ⟨j, .inr s⟩, inl_notMem m i _⟩ = 3 := by
  have hsub : (multiClockStage m i).neighborSet (multiClockToStageEmbedding m i j (.inr s)) ⊆
      Set.range (multiClockToStageEmbedding m i j) := by
    rintro ⟨⟨j', u⟩ | k, hw⟩ hadj
    · obtain rfl : j = j' := by by_contra hne; exact absurd hadj (by simp [hne])
      exact ⟨u, rfl⟩
    · exact False.elim (by simp at hadj)
  exact ((multiClockToStageEmbedding m i j).degree_eq_of_neighborSet_subset_range hsub).trans
    (clockGraph_degree_inr (hm j) s)

private lemma multiClockStage_five_le_degree_inl_inl {r : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hm : ∀ j, 6 ≤ m j) (i : ℕ) (j : Fin r) (s : ZMod (m j)) :
    5 ≤ (multiClockStage m i).degree ⟨.inl ⟨j, .inl s⟩, inl_notMem m i _⟩ := by
  have hsub : ((clockGraph (m j)).neighborFinset (.inl s)).map
      (multiClockToStageEmbedding m i j).toEmbedding ⊆
      (multiClockStage m i).neighborFinset ⟨.inl ⟨j, .inl s⟩, inl_notMem m i _⟩ := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact (multiClockToStageEmbedding m i j).map_rel_iff.mpr hu
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, clockGraph_degree_inl (hm j) s] at hcard

private lemma multiClockStage_aut_preserves_B {r i : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (φ : multiClockStage m i ≃g multiClockStage m i) (j : Fin r) (s : ZMod (m j)) :
    ∃ (j' : Fin r) (s' : ZMod (m j')),
      (φ ⟨.inl ⟨j, .inr s⟩, inl_notMem m i _⟩).1 = .inl ⟨j', .inr s'⟩ := by
  let b : {w : MultiClockVertex m // w ∉ multiClockDeleted m i} :=
    ⟨.inl ⟨j, .inr s⟩, inl_notMem m i _⟩
  have hdeg := φ.degree_eq b
  rcases h : (φ b).1 with ⟨j', s' | s'⟩ | k'
  · rw [(Subtype.ext h : φ b = ⟨.inl ⟨j', .inl s'⟩, h ▸ (φ b).2⟩),
      multiClockStage_degree_inl_inr hm i j s] at hdeg
    have h5 := multiClockStage_five_le_degree_inl_inl hm i j' s'; omega
  · exact ⟨j', s', rfl⟩
  · rw [(Subtype.ext h : φ b = ⟨.inr k', h ▸ (φ b).2⟩),
      multiClockStage_degree_inl_inr hm i j s, multiClockStage_degree_inr m i k' _] at hdeg
    exact absurd hdeg hr3

private lemma multiClockStage_aut_preserves_A {r i : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (φ : multiClockStage m i ≃g multiClockStage m i) (j : Fin r) (s : ZMod (m j)) :
    ∃ (j' : Fin r) (s' : ZMod (m j')),
      (φ ⟨.inl ⟨j, .inl s⟩, inl_notMem m i _⟩).1 = .inl ⟨j', .inl s'⟩ := by
  obtain ⟨jB, sB, hb⟩ := multiClockStage_aut_preserves_B hr3 hm φ j s
  let a : {w : MultiClockVertex m // w ∉ multiClockDeleted m i} :=
    ⟨.inl ⟨j, .inl s⟩, inl_notMem m i _⟩
  let b : {w : MultiClockVertex m // w ∉ multiClockDeleted m i} :=
    ⟨.inl ⟨j, .inr s⟩, inl_notMem m i _⟩
  have hadj_ab : (multiClockStage m i).Adj a b := by
    change (multiClockAmbient m).Adj (.inl ⟨j, .inl s⟩) (.inl ⟨j, .inr s⟩)
    rw [multiClockAmbient_adj_inl_inl_same, clockGraph_adj_inl_inr]; exact Or.inl rfl
  have hadj_im := φ.map_rel_iff.mpr hadj_ab
  rw [(Subtype.ext hb : φ b = ⟨.inl ⟨jB, .inr sB⟩, inl_notMem m i _⟩)] at hadj_im
  rcases h : (φ a).1 with ⟨j', s' | s'⟩ | k'
  · exact ⟨j', s', rfl⟩
  · rw [(Subtype.ext h : φ a = ⟨.inl ⟨j', .inr s'⟩, h ▸ (φ a).2⟩)] at hadj_im
    change (multiClockAmbient m).Adj (.inl ⟨j', .inr s'⟩) (.inl ⟨jB, .inr sB⟩) at hadj_im
    by_cases hj : j' = jB <;> [subst hj; skip] <;> simp [*] at hadj_im
  · rw [(Subtype.ext h : φ a = ⟨.inr k', h ▸ (φ a).2⟩)] at hadj_im
    change (multiClockAmbient m).Adj (.inr k') (.inl ⟨jB, .inr sB⟩) at hadj_im; simp at hadj_im

private lemma multiClockStage_aut_preserves_clocks {r i : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (φ : multiClockStage m i ≃g multiClockStage m i)
    (w : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) :
    ∃ w' : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j),
      (φ ⟨.inl w, inl_notMem m i w⟩).1 = .inl w' := by
  rcases w with ⟨j, s | s⟩
  · obtain ⟨j', s', h⟩ := multiClockStage_aut_preserves_A hr3 hm φ j s; exact ⟨⟨j', .inl s'⟩, h⟩
  · obtain ⟨j', s', h⟩ := multiClockStage_aut_preserves_B hr3 hm φ j s; exact ⟨⟨j', .inr s'⟩, h⟩

private lemma multiClockStage_aut_preserves_X {r i : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (φ : multiClockStage m i ≃g multiClockStage m i)
    (k : ZMod (multiClockProd m)) (hk : Sum.inr k ∉ multiClockDeleted m i) :
    ∃ k' : ZMod (multiClockProd m), (φ ⟨.inr k, hk⟩).1 = .inr k' := by
  rcases h : (φ ⟨.inr k, hk⟩).1 with w' | k'
  · obtain ⟨w, hw⟩ := multiClockStage_aut_preserves_clocks hr3 hm φ.symm w'
    have hinv := congrArg (fun x ↦ (φ.symm x).1)
      (Subtype.ext h : φ ⟨.inr k, hk⟩ = ⟨.inl w', inl_notMem m i w'⟩)
    rw [φ.symm_apply_apply, hw] at hinv; exact absurd hinv Sum.inr_ne_inl
  · exact ⟨k', rfl⟩

private noncomputable def clocksFun {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    (w : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j) :=
  (multiClockStage_aut_preserves_clocks hr3 hm ψ w).choose

private lemma clocksFun_sub {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    (w : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) :
    ψ ⟨.inl w, inl_notMem m i w⟩ = ⟨.inl (clocksFun hr3 hm ψ w), inl_notMem m i _⟩ :=
  Subtype.ext (multiClockStage_aut_preserves_clocks hr3 hm ψ w).choose_spec

private lemma clocksFun_left_inv {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    (w : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) :
    clocksFun hr3 hm ψ.symm (clocksFun hr3 hm ψ w) = w := by
  have h := ψ.symm_apply_apply ⟨.inl w, inl_notMem m i w⟩
  rw [clocksFun_sub hr3 hm ψ w, clocksFun_sub hr3 hm ψ.symm _] at h
  exact Sum.inl.inj (Subtype.ext_iff.mp h)

private lemma clocksFun_right_inv {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    (w : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)) :
    clocksFun hr3 hm ψ (clocksFun hr3 hm ψ.symm w) = w := by
  have h := ψ.apply_symm_apply ⟨.inl w, inl_notMem m i w⟩
  rw [clocksFun_sub hr3 hm ψ.symm w, clocksFun_sub hr3 hm ψ _] at h
  exact Sum.inl.inj (Subtype.ext_iff.mp h)

private lemma clocksFun_adj {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    {w₁ w₂ : Σ j : Fin r, ZMod (m j) ⊕ ZMod (m j)} :
    (multiClockAmbient m).Adj (.inl (clocksFun hr3 hm ψ w₁)) (.inl (clocksFun hr3 hm ψ w₂)) ↔
      (multiClockAmbient m).Adj (.inl w₁) (.inl w₂) := by
  have h := ψ.map_rel_iff (a := ⟨.inl w₁, inl_notMem m i w₁⟩) (b := ⟨.inl w₂, inl_notMem m i w₂⟩)
  rwa [clocksFun_sub hr3 hm ψ w₁, clocksFun_sub hr3 hm ψ w₂] at h

private lemma clocksFun_fst_eq {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    (j : Fin r) (u : ZMod (m j) ⊕ ZMod (m j)) :
    (clocksFun hr3 hm ψ ⟨j, u⟩).1 = (clocksFun hr3 hm ψ ⟨j, .inl 0⟩).1 := by
  have walk_eq : ∀ {u v : ZMod (m j) ⊕ ZMod (m j)}, (clockGraph (m j)).Walk u v →
      (clocksFun hr3 hm ψ ⟨j, u⟩).1 = (clocksFun hr3 hm ψ ⟨j, v⟩).1 := by
    intro u v p; induction p with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have hadj' :=
        (clocksFun_adj hr3 hm ψ).mpr ((multiClockAmbient_adj_inl_inl_same m j a b).mpr hadj)
      have hab : (clocksFun hr3 hm ψ ⟨j, a⟩).1 = (clocksFun hr3 hm ψ ⟨j, b⟩).1 := by
        rcases ha : clocksFun hr3 hm ψ ⟨j, a⟩ with ⟨ja, ua⟩
        rcases hb : clocksFun hr3 hm ψ ⟨j, b⟩ with ⟨jb, ub⟩
        rw [ha, hb] at hadj'; dsimp only; by_contra hne
        exact (multiClockAmbient_adj_inl_inl_of_ne m hne ua ub).mp hadj'
      exact hab.trans ih
  exact walk_eq (clockGraph_connected (hm j) u (.inl 0)).some

private lemma clocksFun_mod_le {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (ψ : multiClockStage m i ≃g multiClockStage m i)
    (j : Fin r) : m j ≤ m (clocksFun hr3 hm ψ ⟨j, .inl 0⟩).1 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  let j' := (clocksFun hr3 hm ψ ⟨j, .inl 0⟩).1
  have hex : ∀ x : ZMod (m j) ⊕ ZMod (m j), ∃ y : ZMod (m j') ⊕ ZMod (m j'),
      clocksFun hr3 hm ψ ⟨j, x⟩ = ⟨j', y⟩ := fun x ↦ by
    rcases hp : clocksFun hr3 hm ψ ⟨j, x⟩ with ⟨jx, ux⟩
    obtain rfl : jx = j' := (congrArg Sigma.fst hp).symm.trans (clocksFun_fst_eq hr3 hm ψ j x)
    exact ⟨ux, rfl⟩
  have hinj : Function.Injective (fun x ↦ (hex x).choose) := fun x₁ x₂ h ↦ by
    have h2 := congrArg (clocksFun hr3 hm ψ.symm)
      ((hex x₁).choose_spec.trans ((congrArg (Sigma.mk j') h).trans (hex x₂).choose_spec.symm))
    rw [clocksFun_left_inv, clocksFun_left_inv] at h2; simpa using h2
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [clockGraph_card_verts (m j), clockGraph_card_verts (m j')] at hcard
  change m j ≤ m j'; omega

private lemma clocksFun_fst {r i : ℕ} {m : Fin r → ℕ} [NeZero (multiClockProd m)]
    (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m))
    (ψ : multiClockStage m i ≃g multiClockStage m i) (j : Fin r)
    (u : ZMod (m j) ⊕ ZMod (m j)) : (clocksFun hr3 hm ψ ⟨j, u⟩).1 = j := by
  rcases h0 : clocksFun hr3 hm ψ ⟨j, .inl 0⟩ with ⟨j', u'⟩
  have hsymm0 : (clocksFun hr3 hm ψ.symm ⟨j', .inl 0⟩).1 = j := by
    rw [← clocksFun_fst_eq hr3 hm ψ.symm j' u', ← h0, clocksFun_left_inv]
  have hle1 : m j ≤ m j' := by simpa [h0] using clocksFun_mod_le hr3 hm ψ j
  have hle2 : m j' ≤ m j := by simpa [hsymm0] using clocksFun_mod_le hr3 hm ψ.symm j'
  have hjj' : j = j' := by
    by_contra hne; have hc : Nat.Coprime (m j) (m j') := hcop hne
    rw [Nat.le_antisymm hle1 hle2, Nat.coprime_self] at hc; have hm6 := hm j'; omega
  rw [clocksFun_fst_eq hr3 hm ψ j u, h0, hjj']

private lemma multiClockStage_aut_clock_rotations {r i : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (hcop : Pairwise (Nat.Coprime on m)) (φ : multiClockStage m i ≃g multiClockStage m i) :
    ∃ s : ∀ j : Fin r, ZMod (m j), ∀ (j : Fin r) (u : ZMod (m j) ⊕ ZMod (m j)),
      (φ ⟨.inl ⟨j, u⟩, inl_notMem m i ⟨j, u⟩⟩).1 = .inl ⟨j, clockRotation (m j) (s j) u⟩ := by
  have hrot_j : ∀ j : Fin r, ∃ sj : ZMod (m j), ∀ u : ZMod (m j) ⊕ ZMod (m j),
      clocksFun hr3 hm φ ⟨j, u⟩ = ⟨j, clockRotation (m j) sj u⟩ := fun j ↦ by
    have hf_ex : ∀ u, ∃ u', clocksFun hr3 hm φ ⟨j, u⟩ = ⟨j, u'⟩ := fun u ↦ by
      rcases hp : clocksFun hr3 hm φ ⟨j, u⟩ with ⟨j', u'⟩
      obtain rfl : j' = j := (congrArg Sigma.fst hp).symm.trans (clocksFun_fst hr3 hm hcop φ j u)
      exact ⟨u', rfl⟩
    have hg_ex : ∀ u, ∃ u', clocksFun hr3 hm φ.symm ⟨j, u⟩ = ⟨j, u'⟩ := fun u ↦ by
      rcases hp : clocksFun hr3 hm φ.symm ⟨j, u⟩ with ⟨j', u'⟩
      obtain rfl : j' = j :=
        (congrArg Sigma.fst hp).symm.trans (clocksFun_fst hr3 hm hcop φ.symm j u)
      exact ⟨u', rfl⟩
    let ψj : clockGraph (m j) ≃g clockGraph (m j) :=
      { toFun := fun u ↦ (hf_ex u).choose, invFun := fun u ↦ (hg_ex u).choose
        left_inv := fun u ↦ by
          have h1 := clocksFun_left_inv hr3 hm φ ⟨j, u⟩
          rw [(hf_ex u).choose_spec, (hg_ex _).choose_spec] at h1; simpa using h1
        right_inv := fun u ↦ by
          have h1 := clocksFun_right_inv hr3 hm φ ⟨j, u⟩
          rw [(hg_ex u).choose_spec, (hf_ex _).choose_spec] at h1; simpa using h1
        map_rel_iff' := fun {u v} ↦ by
          have h1 := clocksFun_adj hr3 hm φ (w₁ := ⟨j, u⟩) (w₂ := ⟨j, v⟩)
          rwa [(hf_ex u).choose_spec, (hf_ex v).choose_spec, multiClockAmbient_adj_inl_inl_same,
            multiClockAmbient_adj_inl_inl_same] at h1 }
    obtain ⟨sj, hsj⟩ := clockRotation_eq_of_aut (hm j) ψj
    exact ⟨sj, fun u ↦
      (hf_ex u).choose_spec.trans (congrArg (Sigma.mk j) (DFunLike.congr_fun hsj u))⟩
  exact ⟨fun j ↦ (hrot_j j).choose, fun j u ↦
    (multiClockStage_aut_preserves_clocks hr3 hm φ ⟨j, u⟩).choose_spec.trans
      (congrArg Sum.inl ((hrot_j j).choose_spec u))⟩

private lemma multiClockStage_aut_shift_eq_zero {r i : ℕ} {m : Fin r → ℕ}
    [NeZero (multiClockProd m)] (hr1 : 1 ≤ r) (hm : ∀ j, 6 ≤ m j)
    (hi1 : 1 ≤ i) (him : i ≤ multiClockProd m - 1)
    (φ : multiClockStage m i ≃g multiClockStage m i) (d : ZMod (multiClockProd m))
    (hinr_rot : ∀ (k : ZMod (multiClockProd m)) (hk : Sum.inr k ∉ multiClockDeleted m i),
      (φ ⟨.inr k, hk⟩).1 = .inr (k + d)) : d = 0 := by
  let L := multiClockProd m; have hL6 : 6 ≤ L := six_le_multiClockProd hr1 hm
  obtain ⟨dv, rfl⟩ : ∃ dv : ℕ, d = (dv : ZMod L) := ⟨d.val, (ZMod.natCast_zmod_val d).symm⟩
  let dv' := dv % L; have hdv_lt : dv' < L := Nat.mod_lt dv (by omega)
  have hdv_eq : (dv : ZMod L) = (dv' : ZMod L) := (ZMod.natCast_mod dv L).symm
  by_contra hd_ne
  have hdv_pos : 0 < dv' := Nat.pos_of_ne_zero fun hz ↦ hd_ne (by rw [hdv_eq, hz, Nat.cast_zero])
  by_cases hsum : i + dv' < L
  · let k : ℕ := L - dv'; have hk_not : Sum.inr (k : ZMod L) ∉ multiClockDeleted m i :=
      slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)
    have hkd : ((k : ZMod L) + (dv : ZMod L)) = ((0 : ℕ) : ZMod L) := by
      rw [hdv_eq, ← Nat.cast_add, show k + dv' = L by omega, ZMod.natCast_self, Nat.cast_zero]
    have hmem : Sum.inr ((k : ZMod L) + (dv : ZMod L)) ∉ multiClockDeleted m i :=
      hinr_rot (k : ZMod L) hk_not ▸ (φ ⟨.inr (k : ZMod L), hk_not⟩).2
    rw [hkd] at hmem; exact hmem ((mem_slidingGapDeleted_iff _ _ _).mpr ⟨0, by omega, rfl⟩)
  · have hi_not : Sum.inr (i : ZMod L) ∉ multiClockDeleted m i :=
      slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)
    let q := i + dv' - L; have hid : ((i : ZMod L) + (dv : ZMod L)) = (q : ZMod L) := by
      rw [hdv_eq, ← Nat.cast_add, show i + dv' = q + L by omega, Nat.cast_add, ZMod.natCast_self,
        add_zero]
    have hmem : Sum.inr ((i : ZMod L) + (dv : ZMod L)) ∉ multiClockDeleted m i :=
      hinr_rot (i : ZMod L) hi_not ▸ (φ ⟨.inr (i : ZMod L), hi_not⟩).2
    rw [hid] at hmem; exact hmem ((mem_slidingGapDeleted_iff _ _ _).mpr ⟨q, by omega, rfl⟩)

/-- For `r ≥ 1`, `r ≠ 3`, pairwise coprime clock moduli `m j ≥ 6`, and
`1 ≤ i ≤ multiClockProd m - 1`, the stage graph `multiClockStage m i` is asymmetric. -/
theorem multiClockStage_isAsymmetric {r i : ℕ} {m : Fin r → ℕ}
    (hr1 : 1 ≤ r) (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (hcop : Pairwise (Nat.Coprime on m)) (hi1 : 1 ≤ i) (him : i ≤ multiClockProd m - 1) :
    (multiClockStage m i).IsAsymmetric := by
  have : NeZero (multiClockProd m) := ⟨(multiClockProd_pos hm).ne'⟩
  rw [SimpleGraph.isAsymmetric_iff]; refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  suffices h : ∀ φ : multiClockStage m i ≃g multiClockStage m i, φ = SimpleGraph.Iso.refl by
    rw [h φ₁, h φ₂]
  intro φ; obtain ⟨s, hs⟩ := multiClockStage_aut_clock_rotations hr3 hm hcop φ
  let crt : ZMod (multiClockProd m) ≃+* (∀ j : Fin r, ZMod (m j)) :=
    (ZMod.ringEquivCongr (multiClockProd_eq m)).trans (ZMod.prodEquivPi m hcop)
  have hcrt : ∀ (x : ZMod (multiClockProd m)) (j : Fin r),
      crt x j = (ZMod.cast x : ZMod (m j)) := fun x j ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    simp [crt, map_intCast, ZMod.cast_intCast (dvd_multiClockProd m j)]
  let d : ZMod (multiClockProd m) := crt.symm s
  have hds : ∀ j : Fin r, (ZMod.cast d : ZMod (m j)) = s j := fun j ↦ by
    rw [← hcrt d j]; exact congrFun (crt.apply_symm_apply s) j
  have hinr_rot : ∀ (k : ZMod (multiClockProd m)) (hk : Sum.inr k ∉ multiClockDeleted m i),
      (φ ⟨.inr k, hk⟩).1 = .inr (k + d) := fun k hk ↦ by
    obtain ⟨k', hk'⟩ := multiClockStage_aut_preserves_X hr3 hm φ k hk
    suffices k' = k + d by rw [hk', this]
    apply crt.injective; ext j; rw [hcrt k' j, hcrt (k + d) j]
    have hsub1 : ⟨.inr k', hk' ▸ (φ ⟨.inr k, hk⟩).2⟩ = φ ⟨.inr k, hk⟩ := (Subtype.ext hk').symm
    have hsub2 : ⟨.inl ⟨j, .inl ((ZMod.cast k : ZMod (m j)) + s j)⟩, inl_notMem m i _⟩ =
        φ ⟨.inl ⟨j, .inl (ZMod.cast k : ZMod (m j))⟩, inl_notMem m i _⟩ :=
      Subtype.ext (by rw [hs j (.inl (ZMod.cast k : ZMod (m j))), clockRotation_apply_inl])
    have hadj : (multiClockStage m i).Adj ⟨.inr k', hk' ▸ (φ ⟨.inr k, hk⟩).2⟩
        ⟨.inl ⟨j, .inl ((ZMod.cast k : ZMod (m j)) + s j)⟩, inl_notMem m i _⟩ := by
      rw [hsub1, hsub2, φ.map_rel_iff]; simp
    have heq : (Sum.inl ((ZMod.cast k : ZMod (m j)) + s j) : ZMod (m j) ⊕ ZMod (m j)) =
        .inl (ZMod.cast k' : ZMod (m j)) := hadj
    rw [(Sum.inl.inj heq).symm, ← hds j, zmod_cast_add]
  have hd0 : d = 0 := multiClockStage_aut_shift_eq_zero hr1 hm hi1 him φ d hinr_rot
  refine RelIso.ext fun ⟨v, hv⟩ ↦ ?_; rcases v with ⟨j, u⟩ | k
  · apply Subtype.ext; rw [hs j u, ← hds j, hd0, ZMod.cast_zero]; rcases u with a | b <;> simp
  · exact Subtype.ext (by rw [hinr_rot k hv, hd0, add_zero]; rfl)

/-- For `r ≥ 1`, `r ≠ 3`, pairwise coprime clock moduli `m j ≥ 6`, and
`1 ≤ i ≤ multiClockProd m - 2`, the vertices `x_i` and `x_{L-1}` are pseudosimilar in
`multiClockStage m i`. -/
theorem multiClockStage_isPseudosimilar {r i : ℕ} {m : Fin r → ℕ}
    (hr1 : 1 ≤ r) (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j)
    (hcop : Pairwise (Nat.Coprime on m)) (hi1 : 1 ≤ i) (him : i ≤ multiClockProd m - 2) :
    (multiClockStage m i).IsPseudosimilar
      ⟨Sum.inr (i : ZMod (multiClockProd m)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩
      ⟨Sum.inr ((multiClockProd m - 1 : ℕ) : ZMod (multiClockProd m)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ := by
  have hasym := multiClockStage_isAsymmetric hr1 hr3 hm hcop hi1 (by omega)
  have hne : (⟨Sum.inr (i : ZMod (multiClockProd m)),
      slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩ :
      {v : MultiClockVertex m // v ∉ multiClockDeleted m i}) ≠
      ⟨Sum.inr ((multiClockProd m - 1 : ℕ) : ZMod (multiClockProd m)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ := fun h ↦ by
    have hval := congrArg ZMod.val (Sum.inr.inj (Subtype.ext_iff.mp h))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega
  exact hasym.isPseudosimilar hne (isRemovalSimilar_slidingGap
    (multiClockAmbient m) (multiClockRotation m 1) hi1 him Sum.inr Sum.inr_injective (fun _ ↦ rfl))

/-- For clock moduli `m j ≥ 6`, the starting stage graph `multiClockStage m 1` has
`multiClockProd m + 2 * (∑ j : Fin r, m j) - 1` vertices. -/
theorem multiClockStage_one_card {r : ℕ} {m : Fin r → ℕ} (hm : ∀ j, 6 ≤ m j) :
    Nat.card {v : MultiClockVertex m // v ∉ multiClockDeleted m 1} =
      multiClockProd m + 2 * (∑ j : Fin r, m j) - 1 := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [Nat.card_eq_fintype_card]
  let e : {v : MultiClockVertex m // v ∉ multiClockDeleted m 1} ≃
      {v : MultiClockVertex m // v ≠ Sum.inr 0} :=
    Equiv.subtypeEquivRight fun v ↦ by simp [multiClockDeleted, mem_slidingGapDeleted_iff, eq_comm]
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp only [Fintype.card_sum, Fintype.card_sigma, ZMod.card, ← two_mul, ← Finset.mul_sum]
  change 2 * (∑ j : Fin r, m j) + multiClockProd m - 1 = _; rw [add_comm]

/-- Canonical active pseudosimilarity chain `(x_1, x_2, ..., x_{L-2})` of length
`multiClockProd m - 2` in `multiClockStage m 1`. -/
def multiClockStage_activeChain {r : ℕ} (m : Fin r → ℕ) :
    Fin (multiClockProd m - 2) → {v : MultiClockVertex m // v ∉ multiClockDeleted m 1} :=
  fun t ↦ ⟨Sum.inr ((t.1 + 1 : ℕ) : ZMod (multiClockProd m)),
    slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩

/-- Underlying vertex evaluation of `multiClockStage_activeChain m`. -/
@[simp] theorem multiClockStage_activeChain_coe {r : ℕ} (m : Fin r → ℕ)
    (t : Fin (multiClockProd m - 2)) :
    (multiClockStage_activeChain m t : MultiClockVertex m) =
      Sum.inr ((t.1 + 1 : ℕ) : ZMod (multiClockProd m)) := by rfl

/-- Canonical isomorphism between stage `j` along `multiClockStage_activeChain m` and
`multiClockStage m (j.1 + 1)`. -/
def multiClockStage_activeChain_stageIso {r : ℕ} (m : Fin r → ℕ)
    (j : Fin (multiClockProd m - 2)) :
    (multiClockStage m 1).induce (deletedPrefix (multiClockStage_activeChain m) j)ᶜ ≃g
      multiClockStage m (j.1 + 1) :=
  slidingGapStageIso (multiClockAmbient m) Sum.inr Sum.inr_injective
    (multiClockStage_activeChain m) (fun _ ↦ rfl) j

/-- Forward evaluation of `multiClockStage_activeChain_stageIso` on underlying vertices. -/
@[simp] theorem multiClockStage_activeChain_stageIso_apply_coe {r : ℕ} (m : Fin r → ℕ)
    (j : Fin (multiClockProd m - 2)) (x : ↥(deletedPrefix (multiClockStage_activeChain m) j)ᶜ) :
    (multiClockStage_activeChain_stageIso m j x : MultiClockVertex m) = x.1.1 :=
  slidingGapStageIso_apply_coe (multiClockAmbient m) Sum.inr Sum.inr_injective
    (multiClockStage_activeChain m) (fun _ ↦ rfl) j x

/-- Inverse evaluation of `multiClockStage_activeChain_stageIso` on underlying vertices. -/
@[simp] theorem multiClockStage_activeChain_stageIso_symm_apply_coe {r : ℕ} (m : Fin r → ℕ)
    (j : Fin (multiClockProd m - 2))
    (y : {v : MultiClockVertex m // v ∉ multiClockDeleted m (j.1 + 1)}) :
    ((multiClockStage_activeChain_stageIso m j).symm y : MultiClockVertex m) = y.1 :=
  slidingGapStageIso_symm_apply_coe (multiClockAmbient m) Sum.inr Sum.inr_injective
    (multiClockStage_activeChain m) (fun _ ↦ rfl) j y

/-- Canonical isomorphism between the graph after deleting the first `s ≤ multiClockProd m - 2`
vertices of `multiClockStage_activeChain m` from `multiClockStage m 1` and
`multiClockStage m (s + 1)`. -/
def multiClockStage_activeChain_firstStageIso {r : ℕ} (m : Fin r → ℕ)
    {s : ℕ} (hs : s ≤ multiClockProd m - 2) :
    (multiClockStage m 1).induce (deletedFirst (multiClockStage_activeChain m) s)ᶜ ≃g
      multiClockStage m (s + 1) :=
  slidingGapFirstStageIso (multiClockAmbient m) Sum.inr Sum.inr_injective
    (multiClockStage_activeChain m) (fun _ ↦ rfl) hs

/-- Forward evaluation of `multiClockStage_activeChain_firstStageIso` on underlying vertices. -/
@[simp] theorem multiClockStage_activeChain_firstStageIso_apply_coe {r : ℕ} (m : Fin r → ℕ)
    {s : ℕ} (hs : s ≤ multiClockProd m - 2)
    (x : ↥(deletedFirst (multiClockStage_activeChain m) s)ᶜ) :
    (multiClockStage_activeChain_firstStageIso m hs x : MultiClockVertex m) = x.1.1 :=
  slidingGapFirstStageIso_apply_coe (multiClockAmbient m) Sum.inr Sum.inr_injective
    (multiClockStage_activeChain m) (fun _ ↦ rfl) hs x

/-- Inverse evaluation of `multiClockStage_activeChain_firstStageIso` on underlying vertices. -/
@[simp] theorem multiClockStage_activeChain_firstStageIso_symm_apply_coe {r : ℕ} (m : Fin r → ℕ)
    {s : ℕ} (hs : s ≤ multiClockProd m - 2)
    (y : {v : MultiClockVertex m // v ∉ multiClockDeleted m (s + 1)}) :
    ((multiClockStage_activeChain_firstStageIso m hs).symm y : MultiClockVertex m) = y.1 :=
  slidingGapFirstStageIso_symm_apply_coe (multiClockAmbient m) Sum.inr Sum.inr_injective
    (multiClockStage_activeChain m) (fun _ ↦ rfl) hs y

/-- For `r ≥ 1`, `r ≠ 3`, and pairwise coprime clock moduli `m j ≥ 6`,
`multiClockStage_activeChain m` is an active pseudosimilarity chain in `multiClockStage m 1`. -/
theorem multiClockStage_activeChain_isActive {r : ℕ} {m : Fin r → ℕ}
    (hr1 : 1 ≤ r) (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m)) :
    IsActivePseudosimilarChain (multiClockStage m 1) (multiClockStage_activeChain m) := by
  have hinj := slidingGap_chain_injective Sum.inr Sum.inr_injective (multiClockStage_activeChain m)
    (fun _ ↦ rfl)
  refine IsActivePseudosimilarChain.mk' hinj fun j ↦ ?_
  refine ((multiClockStage_activeChain_stageIso m j).hasPseudosimilarMate_iff _).mpr ?_
  have himg : multiClockStage_activeChain_stageIso m j
      ⟨multiClockStage_activeChain m j, deletedPrefix_notMem_of_injective hinj j⟩ =
      ⟨Sum.inr ((j.1 + 1 : ℕ) : ZMod (multiClockProd m)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ :=
    Subtype.ext (by
      rw [multiClockStage_activeChain_stageIso_apply_coe, multiClockStage_activeChain_coe])
  rw [himg]
  exact SimpleGraph.HasPseudosimilarMate.mk ((multiClockStage_isPseudosimilar hr1 hr3 hm hcop
    (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 ≤ multiClockProd m - 2)).symm)

/-- For `r ≥ 1`, `r ≠ 3`, and pairwise coprime clock moduli `m j ≥ 6`, the starting stage graph
`multiClockStage m 1` has pseudosimilarity depth at least `multiClockProd m - 2`. -/
theorem multiClockStage_one_depth_ge {r : ℕ} {m : Fin r → ℕ}
    (hr1 : 1 ≤ r) (hr3 : r ≠ 3) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m)) :
    multiClockProd m - 2 ≤ pseudosimilarityDepth (multiClockStage m 1) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  exact le_pseudosimilarityDepth (multiClockStage_activeChain_isActive hr1 hr3 hm hcop)

/-! ### 2. Many-Clock Pseudosimilarity Chains -/

/-- For `r ≥ 4`, clock moduli `m j ≥ 6`, and `i ≤ multiClockProd m - 1`, the many-clock stage
graph `multiClockStage m i` is connected. -/
theorem manyClockStage_connected {r i : ℕ} {m : Fin r → ℕ}
    (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (him : i ≤ multiClockProd m - 1) :
    (multiClockStage m i).Connected :=
  multiClockStage_connected (by omega) hm him

/-- For `r ≥ 4`, pairwise coprime clock moduli `m j ≥ 6`, and `1 ≤ i ≤ multiClockProd m - 1`,
the many-clock stage graph `multiClockStage m i` is asymmetric. -/
theorem manyClockStage_isAsymmetric {r i : ℕ} {m : Fin r → ℕ}
    (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m))
    (hi1 : 1 ≤ i) (him : i ≤ multiClockProd m - 1) : (multiClockStage m i).IsAsymmetric :=
  multiClockStage_isAsymmetric (by omega) (by omega) hm hcop hi1 him

/-- For `r ≥ 4`, pairwise coprime clock moduli `m j ≥ 6`, and `1 ≤ i ≤ multiClockProd m - 1`,
the many-clock stage graph `multiClockStage m i` is both connected and asymmetric. -/
theorem manyClockStage_connected_and_isAsymmetric {r i : ℕ} {m : Fin r → ℕ}
    (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m))
    (hi1 : 1 ≤ i) (him : i ≤ multiClockProd m - 1) :
    (multiClockStage m i).Connected ∧ (multiClockStage m i).IsAsymmetric :=
  ⟨manyClockStage_connected hr4 hm him, manyClockStage_isAsymmetric hr4 hm hcop hi1 him⟩

/-- For `r ≥ 4`, pairwise coprime clock moduli `m j ≥ 6`, and `1 ≤ i ≤ multiClockProd m - 2`,
the vertices `x_i` and `x_{L-1}` are pseudosimilar in `multiClockStage m i`. -/
theorem manyClockStage_isPseudosimilar {r i : ℕ} {m : Fin r → ℕ}
    (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m))
    (hi1 : 1 ≤ i) (him : i ≤ multiClockProd m - 2) :
    (multiClockStage m i).IsPseudosimilar
      ⟨Sum.inr (i : ZMod (multiClockProd m)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective le_rfl (by omega)⟩
      ⟨Sum.inr ((multiClockProd m - 1 : ℕ) : ZMod (multiClockProd m)),
        slidingGapDeleted_notMem_of_lt Sum.inr_injective (by omega) (by omega)⟩ :=
  multiClockStage_isPseudosimilar (by omega) (by omega) hm hcop hi1 him

/-- For clock moduli `m j ≥ 6`, the many-clock starting stage graph `multiClockStage m 1` has
`multiClockProd m + 2 * (∑ j : Fin r, m j) - 1` vertices. -/
theorem manyClockStage_one_card {r : ℕ} {m : Fin r → ℕ} (hm : ∀ j, 6 ≤ m j) :
    Nat.card {v : MultiClockVertex m // v ∉ multiClockDeleted m 1} =
      multiClockProd m + 2 * (∑ j : Fin r, m j) - 1 :=
  multiClockStage_one_card hm

/-- For `r ≥ 4` and pairwise coprime clock moduli `m j ≥ 6`, the starting stage graph
`multiClockStage m 1` has pseudosimilarity depth at least `multiClockProd m - 2`. -/
theorem manyClockStage_one_depth_ge {r : ℕ} {m : Fin r → ℕ}
    (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m)) :
    multiClockProd m - 2 ≤ pseudosimilarityDepth (multiClockStage m 1) :=
  multiClockStage_one_depth_ge (by omega) (by omega) hm hcop

/-- For `r ≥ 4` and pairwise coprime clock moduli `m j ≥ 6`, the pseudosimilarity depth of
`multiClockStage m 1` is at least
`Nat.card {v : MultiClockVertex m // v ∉ multiClockDeleted m 1} - 2 * (∑ j : Fin r, m j) - 1`. -/
theorem manyClockStage_one_depth_eq_card_sub {r : ℕ} {m : Fin r → ℕ}
    (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m)) :
    Nat.card {v : MultiClockVertex m // v ∉ multiClockDeleted m 1} -
        2 * (∑ j : Fin r, m j) - 1 ≤
      pseudosimilarityDepth (multiClockStage m 1) := by
  have hcard := multiClockStage_one_card hm
  have hdepth := manyClockStage_one_depth_ge hr4 hm hcop; omega

/-- For `r ≥ 4` and pairwise coprime clock moduli `m j ≥ 6`, every intermediate graph along
`multiClockStage_activeChain m` in `multiClockStage m 1` is connected and asymmetric. -/
theorem manyClockStage_chain_intermediate_connected_and_isAsymmetric
    {r : ℕ} {m : Fin r → ℕ} (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j) (hcop : Pairwise (Nat.Coprime on m))
    (j : Fin (multiClockProd m - 2)) :
    ((multiClockStage m 1).induce
      (deletedPrefix (multiClockStage_activeChain m) j)ᶜ).Connected ∧
    ((multiClockStage m 1).induce
      (deletedPrefix (multiClockStage_activeChain m) j)ᶜ).IsAsymmetric := by
  let e := multiClockStage_activeChain_stageIso m j
  exact ⟨(iso_connected_iff e).mpr (manyClockStage_connected hr4 hm (by omega)),
    (iso_isAsymmetric_iff e).mpr (manyClockStage_isAsymmetric hr4 hm hcop (by omega) (by omega))⟩

/-- For `r ≥ 4` and pairwise coprime clock moduli `m j ≥ 6`, every stage graph obtained by
deleting the first `s ≤ multiClockProd m - 2` vertices of `multiClockStage_activeChain m` from
`multiClockStage m 1` (including `G_1` at `s = 0` and `G_{L-1}` at `s = multiClockProd m - 2`) is
connected and asymmetric. -/
theorem manyClockStage_chain_stage_connected_and_isAsymmetric
    {r s : ℕ} {m : Fin r → ℕ} (hr4 : 4 ≤ r) (hm : ∀ j, 6 ≤ m j)
    (hcop : Pairwise (Nat.Coprime on m)) (hs : s ≤ multiClockProd m - 2) :
    ((multiClockStage m 1).induce
      (deletedFirst (multiClockStage_activeChain m) s)ᶜ).Connected ∧
    ((multiClockStage m 1).induce
      (deletedFirst (multiClockStage_activeChain m) s)ᶜ).IsAsymmetric := by
  have hL6 : 6 ≤ multiClockProd m := six_le_multiClockProd (by omega) hm
  let e := multiClockStage_activeChain_firstStageIso m hs
  obtain ⟨hconn, hasym⟩ := manyClockStage_connected_and_isAsymmetric hr4 hm hcop
    (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ multiClockProd m - 1)
  exact ⟨(iso_connected_iff e).mpr hconn, (iso_isAsymmetric_iff e).mpr hasym⟩

end Papers.arxiv_2609_00394
