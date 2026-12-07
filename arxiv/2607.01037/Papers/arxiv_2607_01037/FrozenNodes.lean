module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romina Yalovetzky, Martin J. A. Schuetz,
   Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond, Shauna Sahay, Kishore Perla, Ruben S. Andrist,
   Grant Salton, Helmut G. Katzgraber, Roger Bongiovanni, Niraj Kumar, Rob Otter,
   "Quantum-Informed Portfolio Selection: An End-to-End Pipeline Validated on Trapped-Ion
   Hardware with Real Market Data", arXiv:2607.01037 (v2), https://arxiv.org/abs/2607.01037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frozen-Node Sampling Theory and Repaired Lower Bounds

This module formalizes the ground-truth maximum independent set (MIS) families, in-set and
out-set frozen nodes, the conductance-like hardness parameter `ℍ`, the finite-graph sampling
probability model on `PMF (Finset V)`, the Appendix D probability decompositions, and the
repaired versions of Theorem 2 (`theo:prob_frozen`) from `arXiv:2607.01037` (v1), Sections III–IV
and Appendix D.

In particular, we prove the exact combinatorial bound
`|E_{MIS-1}| ≤ D_MIS · |MIS|` together with its sharp equality characterization in terms of
pairwise MIS overlap (`|M₁ ∩ M₂| + 2 ≤ α(G)` for distinct MIS solutions `M₁ ≠ M₂`), which
explains when the uniform-sampling coefficient equals `1 / ℍ` versus strictly less than `1 / ℍ`.
All results are proved under standard Lean axioms.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2607_01037

universe u

variable {V : Type u}

/-! ### Part 1: Ground-Truth MIS Families, Frozen Nodes, and Hardness Parameter -/

/-- The finite set of all maximum independent sets of a finite simple graph. -/
noncomputable def misFinsets (G : SimpleGraph V) [Fintype V] : Finset (Finset V) :=
  have := Classical.decPred fun I : Finset V ↦ G.IsMaximumIndepSet I
  Finset.univ.filter fun I : Finset V ↦ G.IsMaximumIndepSet I

/-- Membership in `misFinsets G` characterizes maximum independent sets of `G`. -/
@[simp]
theorem mem_misFinsets (G : SimpleGraph V) [Fintype V] {I : Finset V} :
    I ∈ misFinsets G ↔ G.IsMaximumIndepSet I := by
  simp [misFinsets]

/-- Every finite simple graph admits at least one maximum independent set. -/
theorem misFinsets_nonempty (G : SimpleGraph V) [Fintype V] :
    (misFinsets G).Nonempty := by
  obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
  exact ⟨M, (mem_misFinsets G).mpr hM⟩

/-- Every element of `misFinsets G` has cardinality equal to the independence number of `G`. -/
theorem card_eq_indepNum_of_mem_misFinsets (G : SimpleGraph V) [Fintype V]
    {M : Finset V} (hM : M ∈ misFinsets G) : M.card = G.indepNum :=
  G.maximumIndepSet_card_eq_indepNum M ((mem_misFinsets G).mp hM)

/-- The degeneracy `D_MIS`: the number of maximum independent sets of `G`. -/
noncomputable def misDegeneracy (G : SimpleGraph V) [Fintype V] : ℕ :=
  (misFinsets G).card

theorem misDegeneracy_def (G : SimpleGraph V) [Fintype V] :
    misDegeneracy G = (misFinsets G).card := by rfl

/-- The MIS degeneracy of any finite simple graph is strictly positive. -/
theorem misDegeneracy_pos (G : SimpleGraph V) [Fintype V] :
    0 < misDegeneracy G :=
  Finset.Nonempty.card_pos (misFinsets_nonempty G)

/-- The finite set of all independent sets of `G` of exact cardinality `k`. -/
noncomputable def indepFinsetsOfCard (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    Finset (Finset V) :=
  have := Classical.decPred fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ I.card = k
  Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ I.card = k

/-- Membership in `indepFinsetsOfCard G k`. -/
@[simp]
theorem mem_indepFinsetsOfCard (G : SimpleGraph V) [Fintype V] {k : ℕ} {I : Finset V} :
    I ∈ indepFinsetsOfCard G k ↔ G.IsIndepSet (I : Set V) ∧ I.card = k := by
  simp [indepFinsetsOfCard]

/-- The finite set of all independent sets of `G` of size `α(G) - 1`. -/
noncomputable def misSubOneFinsets (G : SimpleGraph V) [Fintype V] : Finset (Finset V) :=
  indepFinsetsOfCard G (G.indepNum - 1)

theorem misSubOneFinsets_def (G : SimpleGraph V) [Fintype V] :
    misSubOneFinsets G = indepFinsetsOfCard G (G.indepNum - 1) := by rfl

/-- Membership in `misSubOneFinsets G`. -/
@[simp]
theorem mem_misSubOneFinsets (G : SimpleGraph V) [Fintype V] {I : Finset V} :
    I ∈ misSubOneFinsets G ↔ G.IsIndepSet (I : Set V) ∧ I.card = G.indepNum - 1 := by
  simp [misSubOneFinsets]

/-- Every finite simple graph admits at least one independent set of size `α(G) - 1`. -/
theorem misSubOneFinsets_nonempty (G : SimpleGraph V) [Fintype V] :
    (misSubOneFinsets G).Nonempty := by
  classical
  obtain ⟨M, hM⟩ := misFinsets_nonempty G
  have hMcard : M.card = G.indepNum := card_eq_indepNum_of_mem_misFinsets G hM
  by_cases h0 : G.indepNum = 0
  · refine ⟨∅, (mem_misSubOneFinsets G).mpr ?_⟩
    simp [h0, SimpleGraph.IsIndepSet]
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    refine ⟨M.erase v, (mem_misSubOneFinsets G).mpr ⟨?_, ?_⟩⟩
    · exact ((mem_misFinsets G).mp hM).isIndepSet.mono
        (Finset.coe_subset.mpr (Finset.erase_subset v M))
    · rw [Finset.card_erase_of_mem hv, hMcard]

/-- The degeneracy `D_{MIS-1}`: the number of independent sets of size `α(G) - 1`. -/
noncomputable def misSubOneDegeneracy (G : SimpleGraph V) [Fintype V] : ℕ :=
  (misSubOneFinsets G).card

theorem misSubOneDegeneracy_def (G : SimpleGraph V) [Fintype V] :
    misSubOneDegeneracy G = (misSubOneFinsets G).card := by rfl

/-- The degeneracy `D_{MIS-1}` is strictly positive for every finite simple graph. -/
theorem misSubOneDegeneracy_pos (G : SimpleGraph V) [Fintype V] :
    0 < misSubOneDegeneracy G :=
  Finset.Nonempty.card_pos (misSubOneFinsets_nonempty G)

/-- When `1 ≤ α(G)`, independent sets of size `α(G) - 1` are disjoint from maximum independent
sets. -/
theorem disjoint_misSubOneFinsets_misFinsets (G : SimpleGraph V) [Fintype V]
    (hα : 1 ≤ G.indepNum) : Disjoint (misSubOneFinsets G) (misFinsets G) := by
  rw [Finset.disjoint_left]
  intro I hsub hmis
  have h1 : I.card = G.indepNum - 1 := ((mem_misSubOneFinsets G).mp hsub).2
  have h2 : I.card = G.indepNum := card_eq_indepNum_of_mem_misFinsets G hmis
  omega

/-- When `1 ≤ α(G)`, `misSubOneFinsets G` is contained in `(misFinsets G)ᶜ`. -/
theorem misSubOneFinsets_subset_compl_misFinsets (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (hα : 1 ≤ G.indepNum) : misSubOneFinsets G ⊆ (misFinsets G)ᶜ := by
  intro I hI
  rw [Finset.mem_compl]
  exact Finset.disjoint_left.mp (disjoint_misSubOneFinsets_misFinsets G hα) hI

/-- The finite set of extendable suboptimal independent sets obtained by removing one vertex
from some maximum independent set of `G`. -/
noncomputable def extendableMisSubOneFinsets (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    Finset (Finset V) :=
  (misFinsets G).biUnion fun M ↦ M.image fun v ↦ M.erase v

theorem extendableMisSubOneFinsets_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    extendableMisSubOneFinsets G =
      (misFinsets G).biUnion fun M ↦ M.image fun v ↦ M.erase v := by rfl

/-- Membership in `extendableMisSubOneFinsets G` via single-vertex deletion from an MIS. -/
@[simp]
theorem mem_extendableMisSubOneFinsets (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {I : Finset V} :
    I ∈ extendableMisSubOneFinsets G ↔ ∃ M ∈ misFinsets G, ∃ v ∈ M, I = M.erase v := by
  simp only [extendableMisSubOneFinsets, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨M, hM, v, hv, rfl⟩; exact ⟨M, hM, v, hv, rfl⟩
  · rintro ⟨M, hM, v, hv, rfl⟩; exact ⟨M, hM, v, hv, rfl⟩

/-- Every extendable suboptimal independent set is an independent set of size `α(G) - 1`. -/
theorem extendableMisSubOneFinsets_subset (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    extendableMisSubOneFinsets G ⊆ misSubOneFinsets G := by
  intro I hI
  obtain ⟨M, hM, v, hv, rfl⟩ := (mem_extendableMisSubOneFinsets G).mp hI
  refine (mem_misSubOneFinsets G).mpr ⟨?_, ?_⟩
  · exact ((mem_misFinsets G).mp hM).isIndepSet.mono
      (Finset.coe_subset.mpr (Finset.erase_subset v M))
  · rw [Finset.card_erase_of_mem hv, card_eq_indepNum_of_mem_misFinsets G hM]

/-- When `1 ≤ α(G)`, an independent set lies in `extendableMisSubOneFinsets G` if and only if it
has size `α(G) - 1` and is a subset of some maximum independent set. -/
theorem mem_extendableMisSubOneFinsets_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (hα : 1 ≤ G.indepNum) {I : Finset V} :
    I ∈ extendableMisSubOneFinsets G ↔
      I ∈ misSubOneFinsets G ∧ ∃ M ∈ misFinsets G, I ⊆ M := by
  constructor
  · intro hI
    refine ⟨extendableMisSubOneFinsets_subset G hI, ?_⟩
    obtain ⟨M, hM, v, _, rfl⟩ := (mem_extendableMisSubOneFinsets G).mp hI
    exact ⟨M, hM, Finset.erase_subset v M⟩
  · rintro ⟨hIsub, M, hM, hIM⟩
    have hIcard : I.card = G.indepNum - 1 := ((mem_misSubOneFinsets G).mp hIsub).2
    have hMcard : M.card = G.indepNum := card_eq_indepNum_of_mem_misFinsets G hM
    have hdiff_card : (M \ I).card = 1 := by
      rw [Finset.card_sdiff_of_subset hIM, hMcard, hIcard]; omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hv_mem : v ∈ M \ I := by rw [hv_eq]; exact Finset.mem_singleton_self v
    have hIeq : I = M.erase v := by
      ext x
      rw [Finset.mem_erase]
      constructor
      · intro hxI
        exact ⟨fun hxv ↦ (Finset.mem_sdiff.mp hv_mem).2 (hxv ▸ hxI), hIM hxI⟩
      · rintro ⟨hxv, hxM⟩
        by_contra hxI
        have hx_diff : x ∈ M \ I := Finset.mem_sdiff.mpr ⟨hxM, hxI⟩
        rw [hv_eq, Finset.mem_singleton] at hx_diff
        exact hxv hx_diff
    exact (mem_extendableMisSubOneFinsets G).mpr ⟨M, hM, v, (Finset.mem_sdiff.mp hv_mem).1, hIeq⟩

/-- When `1 ≤ α(G)`, there exists at least one extendable suboptimal independent set. -/
theorem extendableMisSubOneFinsets_nonempty (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (hα : 1 ≤ G.indepNum) : (extendableMisSubOneFinsets G).Nonempty := by
  obtain ⟨M, hM⟩ := misFinsets_nonempty G
  have hpos : 0 < M.card := by rw [card_eq_indepNum_of_mem_misFinsets G hM]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨M.erase v, (mem_extendableMisSubOneFinsets G).mpr ⟨M, hM, v, hv, rfl⟩⟩

/-- Ground-truth in-set frozen nodes: vertices belonging to at least one maximum independent
set of `G`. -/
noncomputable def inSetFrozenNodes (G : SimpleGraph V) [Fintype V] : Finset V :=
  have := Classical.decPred fun v : V ↦ ∃ M ∈ misFinsets G, v ∈ M
  Finset.univ.filter fun v : V ↦ ∃ M ∈ misFinsets G, v ∈ M

/-- Membership in `inSetFrozenNodes G`. -/
@[simp]
theorem mem_inSetFrozenNodes (G : SimpleGraph V) [Fintype V] {v : V} :
    v ∈ inSetFrozenNodes G ↔ ∃ M : Finset V, G.IsMaximumIndepSet M ∧ v ∈ M := by
  simp [inSetFrozenNodes]

/-- Ground-truth out-set frozen nodes: vertices belonging to no maximum independent set of `G`. -/
noncomputable def outSetFrozenNodes (G : SimpleGraph V) [Fintype V] : Finset V :=
  have := Classical.decPred fun v : V ↦ v ∉ inSetFrozenNodes G
  Finset.univ.filter fun v : V ↦ v ∉ inSetFrozenNodes G

/-- Membership in `outSetFrozenNodes G`. -/
@[simp]
theorem mem_outSetFrozenNodes (G : SimpleGraph V) [Fintype V] {v : V} :
    v ∈ outSetFrozenNodes G ↔ v ∉ inSetFrozenNodes G := by
  simp [outSetFrozenNodes]

/-- Every maximum independent set is a subset of the ground-truth in-set frozen nodes. -/
theorem subset_inSetFrozenNodes_of_isMaximumIndepSet (G : SimpleGraph V) [Fintype V]
    {M : Finset V} (hM : G.IsMaximumIndepSet M) : M ⊆ inSetFrozenNodes G := fun _ hv ↦
  (mem_inSetFrozenNodes G).mpr ⟨M, hM, hv⟩

/-- Every extendable suboptimal independent set consists exclusively of in-set frozen nodes. -/
theorem subset_inSetFrozenNodes_of_mem_extendableMisSubOne (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] {I : Finset V} (hI : I ∈ extendableMisSubOneFinsets G) :
    I ⊆ inSetFrozenNodes G := by
  obtain ⟨M, hM, v, _, rfl⟩ := (mem_extendableMisSubOneFinsets G).mp hI
  exact (Finset.erase_subset v M).trans
    (subset_inSetFrozenNodes_of_isMaximumIndepSet G ((mem_misFinsets G).mp hM))

/-- The conductance-like hardness parameter `ℍ = D_{MIS-1} / (α(G) · D_MIS)`. -/
noncomputable def hardnessParam (G : SimpleGraph V) [Fintype V] : ℝ :=
  (misSubOneDegeneracy G : ℝ) / ((G.indepNum : ℝ) * (misDegeneracy G : ℝ))

theorem hardnessParam_def (G : SimpleGraph V) [Fintype V] :
    hardnessParam G =
      (misSubOneDegeneracy G : ℝ) / ((G.indepNum : ℝ) * (misDegeneracy G : ℝ)) := by rfl

/-- The hardness parameter is nonnegative. -/
theorem hardnessParam_nonneg (G : SimpleGraph V) [Fintype V] : 0 ≤ hardnessParam G := by
  rw [hardnessParam_def]; positivity

/-- The inverse hardness parameter `1 / ℍ = (D_MIS · α(G)) / D_{MIS-1}`. -/
noncomputable def invHardnessParam (G : SimpleGraph V) [Fintype V] : ℝ :=
  ((misDegeneracy G : ℝ) * (G.indepNum : ℝ)) / (misSubOneDegeneracy G : ℝ)

theorem invHardnessParam_def (G : SimpleGraph V) [Fintype V] :
    invHardnessParam G =
      ((misDegeneracy G : ℝ) * (G.indepNum : ℝ)) / (misSubOneDegeneracy G : ℝ) := by rfl

/-- The inverse hardness parameter is nonnegative. -/
theorem invHardnessParam_nonneg (G : SimpleGraph V) [Fintype V] : 0 ≤ invHardnessParam G := by
  rw [invHardnessParam_def]; positivity

/-- The algebraic inverse of `hardnessParam G` equals `invHardnessParam G`. -/
theorem invHardnessParam_eq_inv_hardnessParam (G : SimpleGraph V) [Fintype V] :
    (hardnessParam G)⁻¹ = invHardnessParam G := by
  rw [hardnessParam_def, invHardnessParam_def, inv_div, mul_comm]

/-! ### Part 2: Exact Combinatorics of Extendable Suboptimal Independent Sets -/

private theorem card_biUnion_eq_sum_iff {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card = ∑ a ∈ s, (f a).card ↔ (s : Set α).PairwiseDisjoint f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, Finset.coe_insert,
      Set.pairwiseDisjoint_insert_of_notMem ha]
    have hle : (s.biUnion f).card ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
    have hui : (f a ∪ s.biUnion f).card + (f a ∩ s.biUnion f).card =
        (f a).card + (s.biUnion f).card := Finset.card_union_add_card_inter _ _
    constructor
    · intro heq
      have hinter0 : (f a ∩ s.biUnion f).card = 0 := by omega
      have hs_eq : (s.biUnion f).card = ∑ x ∈ s, (f x).card := by omega
      have hdisj : Disjoint (f a) (s.biUnion f) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
      refine ⟨ih.mp hs_eq, fun b hb ↦ Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj hxa (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
    · rintro ⟨hpd, hdisj_each⟩
      have hdisj : Disjoint (f a) (s.biUnion f) := by
        rw [Finset.disjoint_left]
        intro x hxa hxs
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxs
        exact Finset.disjoint_left.mp (hdisj_each b hb) hxa hxb
      have hinter0 : (f a ∩ s.biUnion f).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
      have hs_eq : (s.biUnion f).card = ∑ x ∈ s, (f x).card := ih.mpr hpd
      omega

private theorem injOn_erase [DecidableEq V] (M : Finset V) :
    Set.InjOn (fun v ↦ M.erase v) (M : Set V) := by
  intro u hu v hv heq
  dsimp only at heq
  by_contra huv
  have hu_mem : u ∈ M.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
  rw [← heq] at hu_mem
  exact Finset.notMem_erase u M hu_mem

private theorem erase_eq_inter_of_sdiff_eq_singleton [DecidableEq V]
    {A B : Finset V} {v : V} (hv : A \ B = {v}) :
    v ∈ A ∧ A.erase v = A ∩ B := by
  have hv_mem : v ∈ A \ B := by rw [hv]; exact Finset.mem_singleton_self v
  refine ⟨(Finset.mem_sdiff.mp hv_mem).1, ?_⟩
  ext x
  rw [Finset.mem_erase, Finset.mem_inter]
  constructor
  · rintro ⟨hxv, hxA⟩
    refine ⟨hxA, ?_⟩
    by_contra hxB
    have hx_diff : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
    rw [hv, Finset.mem_singleton] at hx_diff
    exact hxv hx_diff
  · rintro ⟨hxA, hxB⟩
    exact ⟨fun hxv ↦ (Finset.mem_sdiff.mp hv_mem).2 (hxv ▸ hxB), hxA⟩

private theorem disjoint_image_erase_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {M₁ M₂ : Finset V} (hM₁ : M₁ ∈ misFinsets G) (hM₂ : M₂ ∈ misFinsets G) (hne : M₁ ≠ M₂) :
    Disjoint (M₁.image fun v ↦ M₁.erase v) (M₂.image fun v ↦ M₂.erase v) ↔
      (M₁ ∩ M₂).card + 2 ≤ G.indepNum := by
  have hc₁ : M₁.card = G.indepNum := card_eq_indepNum_of_mem_misFinsets G hM₁
  have hc₂ : M₂.card = G.indepNum := card_eq_indepNum_of_mem_misFinsets G hM₂
  have hinter_lt : (M₁ ∩ M₂).card < G.indepNum := by
    have hle : (M₁ ∩ M₂).card ≤ M₁.card := Finset.card_le_card Finset.inter_subset_left
    by_contra hge
    have hsub₁ : M₁ ∩ M₂ = M₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hM₁_sub : M₁ ⊆ M₂ := by rw [← hsub₁]; exact Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hM₁_sub (by omega))
  constructor
  · intro hdisj
    by_contra hlt
    have hdiff₁_card : (M₁ \ M₂).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter M₁ M₂; omega
    have hdiff₂_card : (M₂ \ M₁).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter M₂ M₁; rw [Finset.inter_comm] at h; omega
    obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hdiff₁_card
    obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hdiff₂_card
    obtain ⟨hv₁, he₁⟩ := erase_eq_inter_of_sdiff_eq_singleton hv₁_eq
    obtain ⟨hv₂, he₂⟩ := erase_eq_inter_of_sdiff_eq_singleton hv₂_eq
    rw [Finset.inter_comm] at he₂
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr ⟨v₁, hv₁, he₁⟩) (Finset.mem_image.mpr ⟨v₂, hv₂, he₂⟩)
  · intro hsep
    rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hI₁
    obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.mp hI₂
    have hsub : M₁.erase v₁ ⊆ M₁ ∩ M₂ := by
      refine Finset.subset_inter (Finset.erase_subset v₁ M₁) ?_
      rw [← heq]; exact Finset.erase_subset v₂ M₂
    have hcard_le : (M₁.erase v₁).card ≤ (M₁ ∩ M₂).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv₁, hc₁] at hcard_le
    omega

/-- The number of extendable suboptimal independent sets is bounded above by `D_MIS · α(G)`. -/
theorem card_extendableMisSubOne_le (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    (extendableMisSubOneFinsets G).card ≤ misDegeneracy G * G.indepNum := by
  calc
    (extendableMisSubOneFinsets G).card
        ≤ ∑ M ∈ misFinsets G, (M.image fun v ↦ M.erase v).card := Finset.card_biUnion_le
    _ = ∑ M ∈ misFinsets G, G.indepNum := by
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          rw [Finset.card_image_of_injOn (injOn_erase M), card_eq_indepNum_of_mem_misFinsets G hM]
    _ = misDegeneracy G * G.indepNum := by
          rw [Finset.sum_const, smul_eq_mul, misDegeneracy_def]

/-- Exact characterization of equality in `|E_{MIS-1}| ≤ D_MIS · α(G)`: equality holds if and
only if no two distinct maximum independent sets share `α(G) - 1` vertices. -/
theorem card_extendableMisSubOne_eq_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    (extendableMisSubOneFinsets G).card = misDegeneracy G * G.indepNum ↔
      ∀ M₁ ∈ misFinsets G, ∀ M₂ ∈ misFinsets G, M₁ ≠ M₂ → (M₁ ∩ M₂).card + 2 ≤ G.indepNum := by
  have hsum : ∑ M ∈ misFinsets G, (M.image fun v ↦ M.erase v).card =
      misDegeneracy G * G.indepNum := by
    calc
      ∑ M ∈ misFinsets G, (M.image fun v ↦ M.erase v).card
          = ∑ M ∈ misFinsets G, G.indepNum := by
              refine Finset.sum_congr rfl fun M hM ↦ ?_
              rw [Finset.card_image_of_injOn (injOn_erase M),
                card_eq_indepNum_of_mem_misFinsets G hM]
      _ = misDegeneracy G * G.indepNum := by
            rw [Finset.sum_const, smul_eq_mul, misDegeneracy_def]
  rw [extendableMisSubOneFinsets_def, ← hsum, card_biUnion_eq_sum_iff]
  constructor
  · intro hpd M₁ hM₁ M₂ hM₂ hne
    exact (disjoint_image_erase_iff G hM₁ hM₂ hne).mp (hpd hM₁ hM₂ hne)
  · intro hsep M₁ hM₁ M₂ hM₂ hne
    exact (disjoint_image_erase_iff G hM₁ hM₂ hne).mpr (hsep M₁ hM₁ M₂ hM₂ hne)

/-- The fraction of suboptimal independent sets that are extendable is bounded above by the
inverse hardness parameter `1 / ℍ`. -/
theorem extendableFraction_le_invHardnessParam (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    ((extendableMisSubOneFinsets G).card : ℝ) / (misSubOneDegeneracy G : ℝ) ≤
      invHardnessParam G := by
  rw [invHardnessParam_def]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_extendableMisSubOne_le G

/-- The extendable fraction equals `1 / ℍ` if and only if distinct maximum independent sets share
at most `α(G) - 2` vertices. -/
theorem extendableFraction_eq_invHardnessParam_iff (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] :
    ((extendableMisSubOneFinsets G).card : ℝ) / (misSubOneDegeneracy G : ℝ) = invHardnessParam G ↔
      ∀ M₁ ∈ misFinsets G, ∀ M₂ ∈ misFinsets G, M₁ ≠ M₂ → (M₁ ∩ M₂).card + 2 ≤ G.indepNum := by
  have hden : (misSubOneDegeneracy G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (misSubOneDegeneracy_pos G))
  rw [invHardnessParam_def, div_eq_div_iff hden hden, mul_left_inj' hden,
    ← Nat.cast_mul, Nat.cast_inj]
  exact card_extendableMisSubOne_eq_iff G

/-! ### Part 3: Probability Model on `PMF (Finset V)` and Decompositions -/

/-- The real-valued probability assigned by a PMF `P` on `Finset V` to an event `E`. -/
noncomputable def eventProb (P : PMF (Finset V)) (E : Finset (Finset V)) : ℝ :=
  ∑ I ∈ E, (P I).toReal

theorem eventProb_def (P : PMF (Finset V)) (E : Finset (Finset V)) :
    eventProb P E = ∑ I ∈ E, (P I).toReal := by rfl

/-- A point mass of a PMF has strictly positive real value iff it is nonzero. -/
theorem pmf_toReal_pos_iff (P : PMF (Finset V)) (I : Finset V) :
    0 < (P I).toReal ↔ P I ≠ 0 := by
  rw [ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ne_of_gt h.1, fun h ↦ ⟨pos_iff_ne_zero.mpr h, P.apply_lt_top I⟩⟩

/-- The real-valued probabilities of a PMF on `Finset V` sum to `1`. -/
theorem sum_pmf_toReal_eq_one [Fintype V] (P : PMF (Finset V)) :
    ∑ I : Finset V, (P I).toReal = 1 := by
  have htsum : ∑ I : Finset V, P I = 1 :=
    (hasSum_fintype P).tsum_eq.symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum (fun I _ ↦ P.apply_ne_top I), htsum, ENNReal.toReal_one]

/-- Event probabilities are nonnegative. -/
theorem eventProb_nonneg (P : PMF (Finset V)) (E : Finset (Finset V)) :
    0 ≤ eventProb P E :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Event probability is monotone under set inclusion. -/
theorem eventProb_mono (P : PMF (Finset V)) {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) :
    eventProb P E₁ ≤ eventProb P E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Event probabilities are at most `1`. -/
theorem eventProb_le_one (P : PMF (Finset V)) (E : Finset (Finset V)) :
    eventProb P E ≤ 1 := by
  rw [eventProb_def, ← ENNReal.toReal_sum (fun I _ ↦ P.apply_ne_top I), ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (P.tsum_coe ▸ sum_le_tsum E)

/-- Additivity of `eventProb` on disjoint events. -/
theorem eventProb_union_of_disjoint [DecidableEq V] (P : PMF (Finset V))
    {E₁ E₂ : Finset (Finset V)} (h : Disjoint E₁ E₂) :
    eventProb P (E₁ ∪ E₂) = eventProb P E₁ + eventProb P E₂ := by
  rw [eventProb_def, eventProb_def, eventProb_def, Finset.sum_union h]

/-- Complement rule for `eventProb`. -/
theorem eventProb_compl [Fintype V] [DecidableEq V] (P : PMF (Finset V))
    (E : Finset (Finset V)) :
    eventProb P Eᶜ = 1 - eventProb P E := by
  have hunion : eventProb P E + eventProb P Eᶜ = 1 := by
    rw [← eventProb_union_of_disjoint P disjoint_compl_right, Finset.union_compl,
      eventProb_def, sum_pmf_toReal_eq_one]
  linarith

/-- Predicate stating that `P` is supported exclusively on independent sets of `G`. -/
def SupportedOnIndepSets (G : SimpleGraph V) (P : PMF (Finset V)) : Prop :=
  ∀ I : Finset V, P I ≠ 0 → G.IsIndepSet (I : Set V)

theorem supportedOnIndepSets_iff (G : SimpleGraph V) (P : PMF (Finset V)) :
    SupportedOnIndepSets G P ↔ ∀ I : Finset V, P I ≠ 0 → G.IsIndepSet (I : Set V) := by rfl

/-- The probability `P_MIS` of sampling a maximum independent set. -/
noncomputable def probMIS (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) : ℝ :=
  eventProb P (misFinsets G)

theorem probMIS_def (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) :
    probMIS G P = eventProb P (misFinsets G) := by rfl

/-- `probMIS` is nonnegative. -/
theorem probMIS_nonneg (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) :
    0 ≤ probMIS G P :=
  eventProb_nonneg P (misFinsets G)

/-- `probMIS` is at most `1`. -/
theorem probMIS_le_one (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) :
    probMIS G P ≤ 1 :=
  eventProb_le_one P (misFinsets G)

/-- The probability `P_{MIS-1}` of sampling an independent set of size `α(G) - 1`. -/
noncomputable def probMisSubOne (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) : ℝ :=
  eventProb P (misSubOneFinsets G)

theorem probMisSubOne_def (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) :
    probMisSubOne G P = eventProb P (misSubOneFinsets G) := by rfl

/-- `probMisSubOne` is nonnegative. -/
theorem probMisSubOne_nonneg (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) :
    0 ≤ probMisSubOne G P :=
  eventProb_nonneg P (misSubOneFinsets G)

/-- The probability of sampling an extendable suboptimal independent set of size `α(G) - 1`. -/
noncomputable def probExtendableMisSubOne (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) : ℝ :=
  eventProb P (extendableMisSubOneFinsets G)

theorem probExtendableMisSubOne_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) :
    probExtendableMisSubOne G P = eventProb P (extendableMisSubOneFinsets G) := by rfl

/-- `probExtendableMisSubOne` is nonnegative. -/
theorem probExtendableMisSubOne_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) : 0 ≤ probExtendableMisSubOne G P :=
  eventProb_nonneg P (extendableMisSubOneFinsets G)

/-- Conditional probability `P(A | B) = P(A ∩ B) / P(B)`. -/
noncomputable def condProb [DecidableEq V] (P : PMF (Finset V))
    (A B : Finset (Finset V)) : ℝ :=
  eventProb P (A ∩ B) / eventProb P B

theorem condProb_def [DecidableEq V] (P : PMF (Finset V)) (A B : Finset (Finset V)) :
    condProb P A B = eventProb P (A ∩ B) / eventProb P B := by rfl

/-- The conditional probability `P_{MIS-1 | non-MIS}`. -/
noncomputable def probMisSubOneGivenNonMIS (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) : ℝ :=
  condProb P (misSubOneFinsets G) (misFinsets G)ᶜ

theorem probMisSubOneGivenNonMIS_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) :
    probMisSubOneGivenNonMIS G P = condProb P (misSubOneFinsets G) (misFinsets G)ᶜ := by rfl

/-- When `1 ≤ α(G)`, `P_{MIS-1 | non-MIS} = P_{MIS-1} / (1 - P_MIS)`. -/
theorem probMisSubOneGivenNonMIS_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (hα : 1 ≤ G.indepNum) :
    probMisSubOneGivenNonMIS G P = probMisSubOne G P / (1 - probMIS G P) := by
  rw [probMisSubOneGivenNonMIS_def, condProb_def,
    Finset.inter_eq_left.mpr (misSubOneFinsets_subset_compl_misFinsets G hα),
    eventProb_compl, probMisSubOne_def, probMIS_def]

/-- The conditional probability of an extendable suboptimal independent set given `MIS - 1`. -/
noncomputable def probExtendableGivenMisSubOne (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) : ℝ :=
  condProb P (extendableMisSubOneFinsets G) (misSubOneFinsets G)

theorem probExtendableGivenMisSubOne_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) :
    probExtendableGivenMisSubOne G P =
      condProb P (extendableMisSubOneFinsets G) (misSubOneFinsets G) := by rfl

/-- Simplified formula for `probExtendableGivenMisSubOne`. -/
theorem probExtendableGivenMisSubOne_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) :
    probExtendableGivenMisSubOne G P = probExtendableMisSubOne G P / probMisSubOne G P := by
  rw [probExtendableGivenMisSubOne_def, condProb_def,
    Finset.inter_eq_left.mpr (extendableMisSubOneFinsets_subset G),
    probExtendableMisSubOne_def, probMisSubOne_def]

/-- The double sum over `(M, v)` with `M ∈ misFinsets G` and `v ∈ M` of
`P(M \ {v}) / P_{MIS-1}`, which overcounts shared `MIS - 1` sets when distinct MIS solutions
overlap in `α(G) - 1` vertices. -/
noncomputable def overcountedExtendableProb (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) : ℝ :=
  ∑ M ∈ misFinsets G, ∑ v ∈ M, (P (M.erase v)).toReal / probMisSubOne G P

theorem overcountedExtendableProb_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) :
    overcountedExtendableProb G P =
      ∑ M ∈ misFinsets G, ∑ v ∈ M, (P (M.erase v)).toReal / probMisSubOne G P := by rfl

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion f, g b ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ f a ∪ s.biUnion f, g b + ∑ b ∈ f a ∩ s.biUnion f, g b =
        ∑ b ∈ f a, g b + ∑ b ∈ s.biUnion f, g b := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := Finset.sum_nonneg fun b _ ↦ hg b
    linarith

/-- The true conditional extendable probability is always bounded above by the double sum
`overcountedExtendableProb G P`. -/
theorem probExtendableGivenMisSubOne_le_overcounted (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (P : PMF (Finset V)) :
    probExtendableGivenMisSubOne G P ≤ overcountedExtendableProb G P := by
  rw [probExtendableGivenMisSubOne_eq, probExtendableMisSubOne_def, eventProb_def,
    Finset.sum_div, overcountedExtendableProb_def, extendableMisSubOneFinsets_def]
  have hnn : ∀ I : Finset V, 0 ≤ (P I).toReal / probMisSubOne G P := fun _ ↦
    div_nonneg ENNReal.toReal_nonneg (probMisSubOne_nonneg G P)
  calc
    ∑ I ∈ (misFinsets G).biUnion fun M ↦ M.image fun v ↦ M.erase v,
        (P I).toReal / probMisSubOne G P
        ≤ ∑ M ∈ misFinsets G, ∑ I ∈ M.image fun v ↦ M.erase v,
            (P I).toReal / probMisSubOne G P :=
          sum_biUnion_le_of_nonneg _ _ _ hnn
    _ = ∑ M ∈ misFinsets G, ∑ v ∈ M, (P (M.erase v)).toReal / probMisSubOne G P := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          exact Finset.sum_image (injOn_erase M)

/-- A valid conditional frozen-node draw rule assigns to each sampled set `I` a probability
`q I ∈ [0, 1]` of drawing an in-set frozen node from `I`, equaling `1` whenever `I` is nonempty
and contained in the ground-truth in-set frozen nodes. -/
def IsValidFrozenDrawRule (G : SimpleGraph V) [Fintype V] (q : Finset V → ℝ) : Prop :=
  (∀ I, 0 ≤ q I ∧ q I ≤ 1) ∧ ∀ I : Finset V, I.Nonempty → I ⊆ inSetFrozenNodes G → q I = 1

theorem isValidFrozenDrawRule_iff (G : SimpleGraph V) [Fintype V] (q : Finset V → ℝ) :
    IsValidFrozenDrawRule G q ↔
      (∀ I, 0 ≤ q I ∧ q I ≤ 1) ∧
        ∀ I : Finset V, I.Nonempty → I ⊆ inSetFrozenNodes G → q I = 1 := by rfl

/-- The canonical single-node uniform draw rule: given a sampled set `I`, draw one vertex
uniformly at random from `I` and check whether it is an in-set frozen node. -/
noncomputable def uniformNodeFrozenProb (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (I : Finset V) : ℝ :=
  ((I ∩ inSetFrozenNodes G).card : ℝ) / (I.card : ℝ)

theorem uniformNodeFrozenProb_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] (I : Finset V) :
    uniformNodeFrozenProb G I = ((I ∩ inSetFrozenNodes G).card : ℝ) / (I.card : ℝ) := by rfl

/-- The uniform single-node draw rule is a valid frozen-node draw rule. -/
theorem isValidFrozenDrawRule_uniformNodeFrozenProb (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] : IsValidFrozenDrawRule G (uniformNodeFrozenProb G) := by
  refine ⟨fun I ↦ ⟨?_, ?_⟩, fun I hne hsub ↦ ?_⟩
  · rw [uniformNodeFrozenProb_def]; positivity
  · rw [uniformNodeFrozenProb_def]
    exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)
  · rw [uniformNodeFrozenProb_def, Finset.inter_eq_left.mpr hsub]
    exact div_self (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hne).ne')

/-- The overall probability `Pr(F)` of sampling an in-set frozen node under distribution `P`
and conditional draw rule `q`. -/
noncomputable def frozenSamplingProb [Fintype V] (P : PMF (Finset V)) (q : Finset V → ℝ) : ℝ :=
  ∑ I : Finset V, (P I).toReal * q I

theorem frozenSamplingProb_def [Fintype V] (P : PMF (Finset V)) (q : Finset V → ℝ) :
    frozenSamplingProb P q = ∑ I : Finset V, (P I).toReal * q I := by rfl

/-- `frozenSamplingProb` is nonnegative whenever `q` is nonnegative. -/
theorem frozenSamplingProb_nonneg [Fintype V] (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hq : ∀ I, 0 ≤ q I) : 0 ≤ frozenSamplingProb P q := by
  rw [frozenSamplingProb_def]
  exact Finset.sum_nonneg fun I _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq I)

/-- `frozenSamplingProb` is at most `1` whenever `q ≤ 1`. -/
theorem frozenSamplingProb_le_one [Fintype V] (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hq : ∀ I, q I ≤ 1) : frozenSamplingProb P q ≤ 1 := by
  rw [frozenSamplingProb_def, ← sum_pmf_toReal_eq_one P]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  calc
    (P I).toReal * q I ≤ (P I).toReal * 1 := mul_le_mul_of_nonneg_left (hq I) ENNReal.toReal_nonneg
    _ = (P I).toReal := mul_one _

/-- Total-probability decomposition of `Pr(F)` into MIS and non-MIS contributions. -/
theorem frozenSamplingProb_eq_probMIS_add_nonMIS (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 1 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q) :
    frozenSamplingProb P q =
      probMIS G P + ∑ I ∈ (misFinsets G)ᶜ, (P I).toReal * q I := by
  rw [frozenSamplingProb_def, ← Finset.sum_add_sum_compl (misFinsets G)]
  congr 1
  rw [probMIS_def, eventProb_def]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hcard : I.card = G.indepNum := card_eq_indepNum_of_mem_misFinsets G hI
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : I ⊆ inSetFrozenNodes G :=
    subset_inSetFrozenNodes_of_isMaximumIndepSet G ((mem_misFinsets G).mp hI)
  rw [hq.2 I hne hsub, mul_one]

/-- Weak structural lower bound: sampling an in-set frozen node is always at least as likely
as sampling an MIS solution. -/
theorem probMIS_le_frozenSamplingProb (G : SimpleGraph V) [Fintype V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 1 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q) :
    probMIS G P ≤ frozenSamplingProb P q := by
  classical
  rw [frozenSamplingProb_eq_probMIS_add_nonMIS G P q hα hq]
  have hnn : 0 ≤ ∑ I ∈ (misFinsets G)ᶜ, (P I).toReal * q I :=
    Finset.sum_nonneg fun I _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq.1 I).1
  linarith

/-- Sharp characterization of when `Pr(F)` strictly exceeds `P_MIS`. -/
theorem probMIS_lt_frozenSamplingProb_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 1 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q) :
    probMIS G P < frozenSamplingProb P q ↔
      0 < ∑ I ∈ (misFinsets G)ᶜ, (P I).toReal * q I := by
  rw [frozenSamplingProb_eq_probMIS_add_nonMIS G P q hα hq]
  constructor <;> intro h <;> linarith

/-- Sufficient witness condition for `P_MIS < Pr(F)`: some non-MIS set has positive probability
and positive conditional frozen-node draw probability. -/
theorem probMIS_lt_frozenSamplingProb_of_exists (G : SimpleGraph V) [Fintype V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 1 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hex : ∃ I ∉ misFinsets G, P I ≠ 0 ∧ 0 < q I) :
    probMIS G P < frozenSamplingProb P q := by
  classical
  rw [probMIS_lt_frozenSamplingProb_iff G P q hα hq]
  obtain ⟨I, hI, hPI, hqI⟩ := hex
  have hpos : 0 < (P I).toReal * q I := mul_pos ((pmf_toReal_pos_iff P I).mpr hPI) hqI
  have hle : (P I).toReal * q I ≤ ∑ J ∈ (misFinsets G)ᶜ, (P J).toReal * q J :=
    Finset.single_le_sum (fun J _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq.1 J).1)
      (Finset.mem_compl.mpr hI)
  linarith

/-- Decomposition of `Pr(F)` isolating the MIS term, the extendable `MIS - 1` term, the
non-extendable `MIS - 1` term, and all remaining non-MIS states. -/
theorem frozenSamplingProb_decomp_misSubOne (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q) :
    frozenSamplingProb P q =
      probMIS G P + probExtendableMisSubOne G P +
        (∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I) +
        (∑ I ∈ (misFinsets G)ᶜ \ misSubOneFinsets G, (P I).toReal * q I) := by
  have hα1 : 1 ≤ G.indepNum := by omega
  rw [frozenSamplingProb_eq_probMIS_add_nonMIS G P q hα1 hq]
  have hsplit₁ :
      ∑ I ∈ (misFinsets G)ᶜ, (P I).toReal * q I =
        (∑ I ∈ misSubOneFinsets G, (P I).toReal * q I) +
        (∑ I ∈ (misFinsets G)ᶜ \ misSubOneFinsets G, (P I).toReal * q I) := by
    rw [← Finset.sum_sdiff (misSubOneFinsets_subset_compl_misFinsets G hα1), add_comm]
  have hsplit₂ :
      ∑ I ∈ misSubOneFinsets G, (P I).toReal * q I =
        (∑ I ∈ extendableMisSubOneFinsets G, (P I).toReal * q I) +
        (∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I) := by
    rw [← Finset.sum_sdiff (extendableMisSubOneFinsets_subset G), add_comm]
  have hext :
      ∑ I ∈ extendableMisSubOneFinsets G, (P I).toReal * q I = probExtendableMisSubOne G P := by
    rw [probExtendableMisSubOne_def, eventProb_def]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard : I.card = G.indepNum - 1 :=
      ((mem_misSubOneFinsets G).mp (extendableMisSubOneFinsets_subset G hI)).2
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rw [hq.2 I hne (subset_inSetFrozenNodes_of_mem_extendableMisSubOne G hI), mul_one]
  rw [hsplit₁, hsplit₂, hext]
  ring

/-- When `P` is supported on independent sets of `G`, all remaining non-MIS states outside
`MIS - 1` decompose exactly by independent-set cardinality `k < α(G) - 1`. -/
theorem frozenSamplingProb_decomp_sizeClasses (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hsupp : SupportedOnIndepSets G P)
    (hq : IsValidFrozenDrawRule G q) :
    frozenSamplingProb P q =
      probMIS G P + probExtendableMisSubOne G P +
        (∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I) +
        ∑ k ∈ Finset.range (G.indepNum - 1),
          ∑ I ∈ indepFinsetsOfCard G k, (P I).toReal * q I := by
  rw [frozenSamplingProb_decomp_misSubOne G P q hα hq]
  congr 1
  let U : Finset (Finset V) := (Finset.range (G.indepNum - 1)).biUnion (indepFinsetsOfCard G)
  have hpd : (Finset.range (G.indepNum - 1) : Set ℕ).PairwiseDisjoint (indepFinsetsOfCard G) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    exact hne (((mem_indepFinsetsOfCard G).mp hI₁).2.symm.trans
      ((mem_indepFinsetsOfCard G).mp hI₂).2)
  have hU_sub : U ⊆ (misFinsets G)ᶜ \ misSubOneFinsets G := by
    intro I hI
    obtain ⟨k, hk, hIk⟩ := Finset.mem_biUnion.mp hI
    have hkr : k < G.indepNum - 1 := Finset.mem_range.mp hk
    have hIcard : I.card = k := ((mem_indepFinsetsOfCard G).mp hIk).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr ?_, ?_⟩
    · intro hmis; have := card_eq_indepNum_of_mem_misFinsets G hmis; omega
    · intro hsub; have := ((mem_misSubOneFinsets G).mp hsub).2; omega
  rw [← Finset.sum_biUnion hpd]
  symm
  refine Finset.sum_subset hU_sub fun I hI hIU ↦ ?_
  by_cases hPI : P I = 0
  · simp [hPI]
  · exfalso
    have hind : G.IsIndepSet (I : Set V) := hsupp I hPI
    have hle : I.card ≤ G.indepNum := hind.card_le_indepNum
    have hnotmis : I ∉ misFinsets G := Finset.mem_compl.mp (Finset.mem_sdiff.mp hI).1
    have hnotsub : I ∉ misSubOneFinsets G := (Finset.mem_sdiff.mp hI).2
    have hne_top : I.card ≠ G.indepNum := fun hcard ↦
      hnotmis ((mem_misFinsets G).mpr ⟨hind, fun _ ht ↦ hcard ▸ ht.card_le_indepNum⟩)
    have hne_sub : I.card ≠ G.indepNum - 1 := fun hcard ↦
      hnotsub ((mem_misSubOneFinsets G).mpr ⟨hind, hcard⟩)
    exact hIU (Finset.mem_biUnion.mpr
      ⟨I.card, Finset.mem_range.mpr (by omega), (mem_indepFinsetsOfCard G).mpr ⟨hind, rfl⟩⟩)

/-! ### Part 4: Repaired Frozen-Node Sampling Lower Bounds -/

/-- Chain-rule identity relating conditional extendable probability to `probExtendableMisSubOne`. -/
theorem probExtendableGivenMisSubOne_mul_probMisSubOneGivenNonMIS (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] (P : PMF (Finset V))
    (hα : 1 ≤ G.indepNum) (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P) :
    probExtendableGivenMisSubOne G P * probMisSubOneGivenNonMIS G P * (1 - probMIS G P) =
      probExtendableMisSubOne G P := by
  rw [probExtendableGivenMisSubOne_eq, probMisSubOneGivenNonMIS_eq G P hα]
  have h1 : 1 - probMIS G P ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpmis)
  have h2 : probMisSubOne G P ≠ 0 := ne_of_gt hsub
  field_simp

/-- General repaired lower bound on `Pr(F)` using the true conditional extendable probability. -/
theorem theorem_prob_frozen_general (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P) :
    probMIS G P +
      probExtendableGivenMisSubOne G P * probMisSubOneGivenNonMIS G P * (1 - probMIS G P) ≤
      frozenSamplingProb P q := by
  rw [probExtendableGivenMisSubOne_mul_probMisSubOneGivenNonMIS G P (by omega) hpmis hsub,
    frozenSamplingProb_decomp_misSubOne G P q hα hq]
  have hnn₁ : 0 ≤ ∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I :=
    Finset.sum_nonneg fun I _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq.1 I).1
  have hnn₂ : 0 ≤ ∑ I ∈ (misFinsets G)ᶜ \ misSubOneFinsets G, (P I).toReal * q I :=
    Finset.sum_nonneg fun I _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq.1 I).1
  linarith

/-- Strict version of `theorem_prob_frozen_general` when discarded non-MIS terms contribute
strictly positively. -/
theorem theorem_prob_frozen_general_strict (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P)
    (hpos : 0 < (∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I) +
      (∑ I ∈ (misFinsets G)ᶜ \ misSubOneFinsets G, (P I).toReal * q I)) :
    probMIS G P +
      probExtendableGivenMisSubOne G P * probMisSubOneGivenNonMIS G P * (1 - probMIS G P) <
      frozenSamplingProb P q := by
  rw [probExtendableGivenMisSubOne_mul_probMisSubOneGivenNonMIS G P (by omega) hpmis hsub,
    frozenSamplingProb_decomp_misSubOne G P q hα hq]
  linarith

/-- Uniform sampling among independent sets of a fixed cardinality `k`. -/
def UniformOnCard (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) (k : ℕ) : Prop :=
  ∀ I₁ ∈ indepFinsetsOfCard G k, ∀ I₂ ∈ indepFinsetsOfCard G k, P I₁ = P I₂

theorem uniformOnCard_iff (G : SimpleGraph V) [Fintype V] (P : PMF (Finset V)) (k : ℕ) :
    UniformOnCard G P k ↔
      ∀ I₁ ∈ indepFinsetsOfCard G k, ∀ I₂ ∈ indepFinsetsOfCard G k, P I₁ = P I₂ := by rfl

private theorem probMisSubOne_eq_card_mul_of_uniform (G : SimpleGraph V) [Fintype V]
    (P : PMF (Finset V)) (hunif : UniformOnCard G P (G.indepNum - 1))
    {I₀ : Finset V} (hI₀ : I₀ ∈ misSubOneFinsets G) :
    probMisSubOne G P = (misSubOneDegeneracy G : ℝ) * (P I₀).toReal := by
  rw [probMisSubOne_def, eventProb_def, misSubOneDegeneracy_def]
  calc
    ∑ I ∈ misSubOneFinsets G, (P I).toReal
        = ∑ _I ∈ misSubOneFinsets G, (P I₀).toReal :=
            Finset.sum_congr rfl fun I hI ↦ by rw [hunif I hI I₀ hI₀]
    _ = ((misSubOneFinsets G).card : ℝ) * (P I₀).toReal := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- Under uniform sampling on `MIS - 1`, the true conditional extendable probability equals
`|E_{MIS-1}| / D_{MIS-1}`. -/
theorem probExtendableGivenMisSubOne_eq_of_uniform (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (P : PMF (Finset V))
    (hunif : UniformOnCard G P (G.indepNum - 1)) (hsub : 0 < probMisSubOne G P) :
    probExtendableGivenMisSubOne G P =
      ((extendableMisSubOneFinsets G).card : ℝ) / (misSubOneDegeneracy G : ℝ) := by
  obtain ⟨I₀, hI₀⟩ := misSubOneFinsets_nonempty G
  have hden : probMisSubOne G P = (misSubOneDegeneracy G : ℝ) * (P I₀).toReal :=
    probMisSubOne_eq_card_mul_of_uniform G P hunif hI₀
  have hc_ne : (P I₀).toReal ≠ 0 := fun hc0 ↦ by rw [hc0, mul_zero] at hden; linarith
  have hnum : probExtendableMisSubOne G P =
      ((extendableMisSubOneFinsets G).card : ℝ) * (P I₀).toReal := by
    rw [probExtendableMisSubOne_def, eventProb_def]
    calc
      ∑ I ∈ extendableMisSubOneFinsets G, (P I).toReal
          = ∑ _I ∈ extendableMisSubOneFinsets G, (P I₀).toReal :=
              Finset.sum_congr rfl fun I hI ↦ by
                rw [hunif I (extendableMisSubOneFinsets_subset G hI) I₀ hI₀]
      _ = ((extendableMisSubOneFinsets G).card : ℝ) * (P I₀).toReal := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [probExtendableGivenMisSubOne_eq, hnum, hden, mul_div_mul_right _ _ hc_ne]

/-- Under uniform sampling on `MIS - 1`, the overcounted double sum equals `1 / ℍ`. -/
theorem overcountedExtendableProb_eq_invHardnessParam_of_uniform (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (P : PMF (Finset V))
    (hunif : UniformOnCard G P (G.indepNum - 1)) (hsub : 0 < probMisSubOne G P) :
    overcountedExtendableProb G P = invHardnessParam G := by
  obtain ⟨I₀, hI₀⟩ := misSubOneFinsets_nonempty G
  have hden : probMisSubOne G P = (misSubOneDegeneracy G : ℝ) * (P I₀).toReal :=
    probMisSubOne_eq_card_mul_of_uniform G P hunif hI₀
  have hc_ne : (P I₀).toReal ≠ 0 := fun hc0 ↦ by rw [hc0, mul_zero] at hden; linarith
  have hd_ne : (misSubOneDegeneracy G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (misSubOneDegeneracy_pos G))
  rw [overcountedExtendableProb_def, invHardnessParam_def]
  calc
    ∑ M ∈ misFinsets G, ∑ v ∈ M, (P (M.erase v)).toReal / probMisSubOne G P
        = ∑ M ∈ misFinsets G, ∑ _v ∈ M, (P I₀).toReal / probMisSubOne G P := by
            refine Finset.sum_congr rfl fun M hM ↦ Finset.sum_congr rfl fun v hv ↦ ?_
            have her : M.erase v ∈ misSubOneFinsets G :=
              extendableMisSubOneFinsets_subset G
                ((mem_extendableMisSubOneFinsets G).mpr ⟨M, hM, v, hv, rfl⟩)
            rw [hunif (M.erase v) her I₀ hI₀]
    _ = ∑ _M ∈ misFinsets G, (G.indepNum : ℝ) * ((P I₀).toReal / probMisSubOne G P) := by
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, card_eq_indepNum_of_mem_misFinsets G hM]
    _ = (misDegeneracy G : ℝ) * ((G.indepNum : ℝ) * ((P I₀).toReal / probMisSubOne G P)) := by
          rw [Finset.sum_const, nsmul_eq_mul, misDegeneracy_def]
    _ = ((misDegeneracy G : ℝ) * (G.indepNum : ℝ)) / (misSubOneDegeneracy G : ℝ) := by
          rw [hden]; field_simp

/-- Repaired uniform-sampling lower bound on `Pr(F)` with the exact coefficient
`|E_{MIS-1}| / D_{MIS-1}`. -/
theorem theorem_prob_frozen_uniform (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hunif : UniformOnCard G P (G.indepNum - 1))
    (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P) :
    probMIS G P +
      ((extendableMisSubOneFinsets G).card : ℝ) / (misSubOneDegeneracy G : ℝ) *
        probMisSubOneGivenNonMIS G P * (1 - probMIS G P) ≤
      frozenSamplingProb P q := by
  rw [← probExtendableGivenMisSubOne_eq_of_uniform G P hunif hsub]
  exact theorem_prob_frozen_general G P q hα hq hpmis hsub

/-- Strict version of `theorem_prob_frozen_uniform`. -/
theorem theorem_prob_frozen_uniform_strict (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hunif : UniformOnCard G P (G.indepNum - 1))
    (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P)
    (hpos : 0 < (∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I) +
      (∑ I ∈ (misFinsets G)ᶜ \ misSubOneFinsets G, (P I).toReal * q I)) :
    probMIS G P +
      ((extendableMisSubOneFinsets G).card : ℝ) / (misSubOneDegeneracy G : ℝ) *
        probMisSubOneGivenNonMIS G P * (1 - probMIS G P) <
      frozenSamplingProb P q := by
  rw [← probExtendableGivenMisSubOne_eq_of_uniform G P hunif hsub]
  exact theorem_prob_frozen_general_strict G P q hα hq hpmis hsub hpos

/-- Repaired uniform-sampling lower bound with coefficient `1 / ℍ`, valid under the sharp
pairwise MIS separation condition `|M₁ ∩ M₂| + 2 ≤ α(G)` for all distinct `M₁, M₂`. -/
theorem theorem_prob_frozen_uniform_invHardness (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hunif : UniformOnCard G P (G.indepNum - 1))
    (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P)
    (hsep : ∀ M₁ ∈ misFinsets G, ∀ M₂ ∈ misFinsets G, M₁ ≠ M₂ →
      (M₁ ∩ M₂).card + 2 ≤ G.indepNum) :
    probMIS G P +
      invHardnessParam G * probMisSubOneGivenNonMIS G P * (1 - probMIS G P) ≤
      frozenSamplingProb P q := by
  rw [← (extendableFraction_eq_invHardnessParam_iff G).mpr hsep]
  exact theorem_prob_frozen_uniform G P q hα hq hunif hpmis hsub

/-- Strict version of `theorem_prob_frozen_uniform_invHardness` when discarded non-MIS terms
contribute strictly positively. -/
theorem theorem_prob_frozen_uniform_invHardness_strict (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (P : PMF (Finset V)) (q : Finset V → ℝ)
    (hα : 2 ≤ G.indepNum) (hq : IsValidFrozenDrawRule G q)
    (hunif : UniformOnCard G P (G.indepNum - 1))
    (hpmis : probMIS G P < 1) (hsub : 0 < probMisSubOne G P)
    (hsep : ∀ M₁ ∈ misFinsets G, ∀ M₂ ∈ misFinsets G, M₁ ≠ M₂ →
      (M₁ ∩ M₂).card + 2 ≤ G.indepNum)
    (hpos : 0 < (∑ I ∈ misSubOneFinsets G \ extendableMisSubOneFinsets G, (P I).toReal * q I) +
      (∑ I ∈ (misFinsets G)ᶜ \ misSubOneFinsets G, (P I).toReal * q I)) :
    probMIS G P +
      invHardnessParam G * probMisSubOneGivenNonMIS G P * (1 - probMIS G P) <
      frozenSamplingProb P q := by
  rw [← (extendableFraction_eq_invHardnessParam_iff G).mpr hsep]
  exact theorem_prob_frozen_uniform_strict G P q hα hq hunif hpmis hsub hpos

end Papers.arxiv_2607_01037
