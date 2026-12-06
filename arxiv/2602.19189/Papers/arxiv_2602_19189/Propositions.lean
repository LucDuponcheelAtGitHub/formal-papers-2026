module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19189.AtomTheory
public import Papers.arxiv_2602_19189.MCS

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# MCS Clique-Separator Exclusion, Proposition 3.1, and Proposition 3.2

This module formalizes Propositions 3.1 and 3.2 together with
the MCS clique-separator exclusion theorem and the RDA step operators (`rdaStepHull`,
`rdaNextVerts`) from Section 3 (lines 266–294) of Pei Heng, Yi Sun, and
Jianhua Guo, *An efficient recursive decomposition algorithm for undirected graphs*
(`arXiv:2602.19189v1`), using the canonical `SimpleGraph.closedNeighborSet` and
`SimpleGraph.monophonicHull` carriers.

## Main declarations

- `Papers.arxiv_2602_19189.mcsCutWeight`,
  `Papers.arxiv_2602_19189.IsMCSOrdering.weak_bound_disjunction`,
  `Papers.arxiv_2602_19189.IsMCSOrdering.trap_of_strict_cutWeight`,
  `Papers.arxiv_2602_19189.IsMCSOrdering.not_exists_adj_gt_of_isClique_sep`,
  `Papers.arxiv_2602_19189.IsMCSOrdering.not_isVertexSep_of_isClique_of_adj`,
  `Papers.arxiv_2602_19189.prop_1`
- `Papers.arxiv_2602_19189.rdaStepHull`, `Papers.arxiv_2602_19189.rdaNextVerts`,
  `Papers.arxiv_2602_19189.IsMCSOrdering.not_isVertexSep_induce_of_isConvexSubgraph_subset`,
  `Papers.arxiv_2602_19189.exists_convex_branch_rdaNextVerts`,
  `Papers.arxiv_2602_19189.isAtom_rdaStepHull_of_convex_branch`,
  `Papers.arxiv_2602_19189.prop_2_not_subset`,
  `Papers.arxiv_2602_19189.prop_2_atom_induce`,
  `Papers.arxiv_2602_19189.prop_2_atom_of_not_subset`,
  `Papers.arxiv_2602_19189.prop_2_atom`

## Source correspondence

- `main.tex`, Section 3 (lines 266–294):
  Proposition 3.1 and Proposition 3.2.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

/-! ### 1. MCS Clique-Separator Exclusion Lemma and Proposition 3.1 -/

section MCSExclusionAndProp1

variable {V : Type*} {G : SimpleGraph V}

/-- The cut weight $|N_G(x) \cap \{w \in V \mid k < \alpha(w)\}|$ of vertex `x` at label threshold
`k`. -/
@[nolint defsWithUnderscore]
noncomputable def mcsCutWeight (G : SimpleGraph V) (α : V → ℕ) (k : ℕ) (x : V) : ℕ :=
  Set.ncard (G.neighborSet x ∩ {w : V | k < α w})

lemma mcsCutWeight_def (G : SimpleGraph V) (α : V → ℕ) (k : ℕ) (x : V) :
    mcsCutWeight G α k x = Set.ncard (G.neighborSet x ∩ {w : V | k < α w}) := by rfl

theorem mcsCutWeight_apply_eq_mcsWeightBefore (G : SimpleGraph V) (α : V → ℕ) (u x : V) :
    mcsCutWeight G α (α u) x = mcsWeightBefore G α u x := by
  rw [mcsCutWeight_def, mcsWeightBefore_def, mcsBefore_def]

theorem mcsCutWeight_eq_mcsWeightAfter_of_eq_succ {α : V → ℕ} {u : V} {k : ℕ}
    (hu : α u = k + 1) (x : V) : mcsCutWeight G α k x = mcsWeightAfter G α u x := by
  rw [mcsCutWeight_def, mcsWeightAfter_def, mcsAfter_def]
  congr 2; ext w; simp only [Set.mem_ofPred_eq, hu]; omega

theorem mcsCutWeight_card_eq_zero [Fintype V] {α : V → ℕ} (hα : IsNodeOrdering V α) (x : V) :
    mcsCutWeight G α (Fintype.card V) x = 0 := by
  rw [mcsCutWeight_def]
  have hemp : G.neighborSet x ∩ {w : V | Fintype.card V < α w} = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hlt ↦ not_lt_of_ge (hα.le_card w) hlt
  rw [hemp, Set.ncard_empty]

theorem mcsCutWeight_le_of_eq_succ [Finite V] {α : V → ℕ} {u : V} {k : ℕ}
    (hu : α u = k + 1) (x : V) : mcsCutWeight G α (k + 1) x ≤ mcsCutWeight G α k x := by
  rw [mcsCutWeight_eq_mcsWeightAfter_of_eq_succ hu, ← hu, mcsCutWeight_apply_eq_mcsWeightBefore]
  exact mcsWeightBefore_le_mcsWeightAfter G α u x

theorem mcsCutWeight_eq_add_one_of_eq_succ_of_adj [Finite V] {α : V → ℕ}
    (hα : Function.Injective α) {u x : V} {k : ℕ} (hu : α u = k + 1) (hadj : G.Adj u x) :
    mcsCutWeight G α k x = mcsCutWeight G α (k + 1) x + 1 := by
  rw [mcsCutWeight_eq_mcsWeightAfter_of_eq_succ hu, ← hu, mcsCutWeight_apply_eq_mcsWeightBefore]
  exact mcsWeightAfter_eq_add_one_of_adj hα hadj

theorem mcsCutWeight_eq_of_eq_succ_of_not_adj {α : V → ℕ}
    (hα : Function.Injective α) {u x : V} {k : ℕ} (hu : α u = k + 1) (hnadj : ¬ G.Adj u x) :
    mcsCutWeight G α k x = mcsCutWeight G α (k + 1) x := by
  rw [mcsCutWeight_eq_mcsWeightAfter_of_eq_succ hu, ← hu, mcsCutWeight_apply_eq_mcsWeightBefore]
  exact mcsWeightAfter_eq_of_not_adj hα hnadj

theorem mcsCutWeight_le_add_one_of_eq_succ [Finite V] {α : V → ℕ}
    (hα : Function.Injective α) {u x : V} {k : ℕ} (hu : α u = k + 1) :
    mcsCutWeight G α k x ≤ mcsCutWeight G α (k + 1) x + 1 := by
  classical
  by_cases hadj : G.Adj u x
  · rw [mcsCutWeight_eq_add_one_of_eq_succ_of_adj hα hu hadj]
  · rw [mcsCutWeight_eq_of_eq_succ_of_not_adj hα hu hadj]; exact Nat.le_succ _

/-- **Weak-bound disjunction invariant for an MCS ordering across a clique separator**:
If `A ∪ B ∪ S = Set.univ`, `S` is a clique in `G`, `G.IsAntiCompleteBetween A B`, and `v ∈ S`, then
at every label threshold `k` with `α v ≤ k ≤ Fintype.card V`, either all vertices `a ∈ A` with
`α a ≤ k` have cut weight at most `mcsCutWeight G α k v`, or all vertices `b ∈ B` with `α b ≤ k`
have cut weight at most `mcsCutWeight G α k v`. -/
theorem IsMCSOrdering.weak_bound_disjunction [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α)
    {A B S : Set V} (hcov : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w ∈ S)
    (hS : G.IsClique S) (hanti : G.IsAntiCompleteBetween A B) {v : V} (hvS : v ∈ S)
    {k : ℕ} (hvk : α v ≤ k) (hkn : k ≤ Fintype.card V) :
    (∀ a ∈ A, α a ≤ k → mcsCutWeight G α k a ≤ mcsCutWeight G α k v) ∨
      (∀ b ∈ B, α b ≤ k → mcsCutWeight G α k b ≤ mcsCutWeight G α k v) := by
  let n := Fintype.card V
  have step : ∀ (d : ℕ) {k : ℕ}, k + d = n → α v ≤ k →
      (∀ a ∈ A, α a ≤ k → mcsCutWeight G α k a ≤ mcsCutWeight G α k v) ∨
        (∀ b ∈ B, α b ≤ k → mcsCutWeight G α k b ≤ mcsCutWeight G α k v) := by
    intro d; induction d with
    | zero =>
      intro k hk _; have hkn_eq : k = n := by omega
      subst hkn_eq; left; intro a _ _
      rw [mcsCutWeight_card_eq_zero hα.isNodeOrdering, mcsCutWeight_card_eq_zero hα.isNodeOrdering]
    | succ d ih =>
      intro k hk hvk'; have hIH := ih (k := k + 1) (by omega) (by omega)
      obtain ⟨u, hu⟩ := hα.isNodeOrdering.exists_apply_eq (by omega) (by omega : k + 1 ≤ n)
      have hmcs_u (x : V) (hx : α x ≤ k + 1) :
          mcsCutWeight G α (k + 1) x ≤ mcsCutWeight G α (k + 1) u := by
        rw [← hu] at hx ⊢
        rw [mcsCutWeight_apply_eq_mcsWeightBefore, mcsCutWeight_apply_eq_mcsWeightBefore]
        exact hα.mcsWeightBefore_le hx
      rcases hcov u with huA | huB | huS
      · right
        have hB_k1 : ∀ b ∈ B, α b ≤ k + 1 →
            mcsCutWeight G α (k + 1) b ≤ mcsCutWeight G α (k + 1) v :=
          hIH.elim (fun hA_k1 b _ hb_le ↦ (hmcs_u b hb_le).trans (hA_k1 u huA (by omega))) id
        intro b hbB hb_le
        rw [mcsCutWeight_eq_of_eq_succ_of_not_adj hα.isNodeOrdering.injective hu (hanti huA hbB)]
        exact (hB_k1 b hbB (by omega)).trans (mcsCutWeight_le_of_eq_succ hu v)
      · left
        have hA_k1 : ∀ a ∈ A, α a ≤ k + 1 →
            mcsCutWeight G α (k + 1) a ≤ mcsCutWeight G α (k + 1) v :=
          hIH.elim id (fun hB_k1 a _ ha_le ↦ (hmcs_u a ha_le).trans (hB_k1 u huB (by omega)))
        intro a haA ha_le
        rw [mcsCutWeight_eq_of_eq_succ_of_not_adj hα.isNodeOrdering.injective hu
          (fun hadj ↦ hanti haA huB hadj.symm)]
        exact (hA_k1 a haA (by omega)).trans (mcsCutWeight_le_of_eq_succ hu v)
      · have huv_ne : u ≠ v := fun h ↦ by rw [h] at hu; omega
        have hv_eq := mcsCutWeight_eq_add_one_of_eq_succ_of_adj (G := G)
          hα.isNodeOrdering.injective hu (hS huS hvS huv_ne)
        rcases hIH with hA_k1 | hB_k1
        · left; intro a haA ha_le
          have h1 := mcsCutWeight_le_add_one_of_eq_succ (G := G)
            hα.isNodeOrdering.injective hu (x := a)
          have h2 := hA_k1 a haA (by omega); omega
        · right; intro b hbB hb_le
          have h1 := mcsCutWeight_le_add_one_of_eq_succ (G := G)
            hα.isNodeOrdering.injective hu (x := b)
          have h2 := hB_k1 b hbB (by omega); omega
  exact step (n - k) (by omega) hvk

/-- **Trap lemma for strict cut-weight dominance along an MCS ordering**:
If at threshold `k₀` with `α v ≤ k₀ ≤ Fintype.card V` every `b ∈ B` with `α b ≤ k₀` has cut weight
strictly less than `mcsCutWeight G α k₀ v`, then no vertex of `B` can receive a label in
`[α v, k₀]`. -/
theorem IsMCSOrdering.trap_of_strict_cutWeight [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α)
    {A B S : Set V} (hcov : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w ∈ S)
    (hS : G.IsClique S) (hanti : G.IsAntiCompleteBetween A B) {v : V} (hvS : v ∈ S)
    {k₀ : ℕ} (hvk₀ : α v ≤ k₀) (hk₀n : k₀ ≤ Fintype.card V)
    (hstrict : ∀ b ∈ B, α b ≤ k₀ → mcsCutWeight G α k₀ b < mcsCutWeight G α k₀ v) :
    ∀ b ∈ B, α b < α v ∨ k₀ < α b := by
  have step : ∀ (d : ℕ) {k : ℕ}, α v + d = k → k ≤ Fintype.card V →
      (∀ b ∈ B, α b ≤ k → mcsCutWeight G α k b < mcsCutWeight G α k v) →
      ∀ b ∈ B, α b < α v ∨ k < α b := by
    intro d; induction d with
    | zero =>
      intro k hk _ hstr b hbB; have hkeq : k = α v := by omega
      subst hkeq; by_cases hlt : α v < α b
      · exact Or.inr hlt
      · push Not at hlt; rcases eq_or_lt_of_le hlt with heq | hlt'
        · exfalso; have h1 := hstr b hbB hlt
          rw [hα.isNodeOrdering.injective heq] at h1; exact lt_irrefl _ h1
        · exact Or.inl hlt'
    | succ d ih =>
      intro k hk hkn hstr
      have hno_k (b : V) (hbB : b ∈ B) : α b ≠ k := fun hbk ↦ by
        have hlt := hstr b hbB (by omega)
        have hle : mcsCutWeight G α k v ≤ mcsCutWeight G α k b := by
          rw [← hbk, mcsCutWeight_apply_eq_mcsWeightBefore, mcsCutWeight_apply_eq_mcsWeightBefore]
          exact hα.mcsWeightBefore_le (by omega)
        omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hstr' : ∀ b ∈ B, α b ≤ k' → mcsCutWeight G α k' b < mcsCutWeight G α k' v := by
        intro b hbB hbk'; obtain ⟨u, hu⟩ := hα.isNodeOrdering.exists_apply_eq (by omega) hkn
        rcases hcov u with huA | huB | huS
        · rw [mcsCutWeight_eq_of_eq_succ_of_not_adj hα.isNodeOrdering.injective hu (hanti huA hbB)]
          exact lt_of_lt_of_le (hstr b hbB (by omega)) (mcsCutWeight_le_of_eq_succ hu v)
        · exact (hno_k u huB hu).elim
        · have huv_ne : u ≠ v := fun h ↦ by rw [h] at hu; omega
          have hv_eq := mcsCutWeight_eq_add_one_of_eq_succ_of_adj (G := G)
            hα.isNodeOrdering.injective hu (hS huS hvS huv_ne)
          have hb_le := mcsCutWeight_le_add_one_of_eq_succ (G := G)
            hα.isNodeOrdering.injective hu (x := b)
          have hlt := hstr b hbB (by omega); omega
      have hIH := ih (k := k') (by omega) (by omega) hstr'; intro b hbB
      exact (hIH b hbB).elim Or.inl fun h2 ↦ by have hne := hno_k b hbB; exact Or.inr (by omega)
  exact step (k₀ - α v) (by omega) hk₀n hstrict

/-- **MCS Clique-Separator Exclusion Theorem**:
If `A ∪ B ∪ S = Set.univ`, `Disjoint A B`, `S` is a clique in `G`, `G.IsAntiCompleteBetween A B`,
and `v ∈ S`, then it is impossible to have both a neighbor `a ∈ N_G(v) ∩ A` with `α v < α a` and a
neighbor `b ∈ N_G(v) ∩ B` with `α v < α b`. -/
theorem IsMCSOrdering.not_exists_adj_gt_of_isClique_sep [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) {A B S : Set V} (hcov : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w ∈ S)
    (hdisj : Disjoint A B) (hS : G.IsClique S) (hanti : G.IsAntiCompleteBetween A B)
    {v : V} (hvS : v ∈ S) {a b : V} (haA : a ∈ A) (hbB : b ∈ B)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hαa : α v < α a) (hαb : α v < α b) : False := by
  have one_side : ∀ {A' B' : Set V} {a' b' : V},
      (∀ w : V, w ∈ A' ∨ w ∈ B' ∨ w ∈ S) → G.IsAntiCompleteBetween A' B' →
      a' ∈ A' → b' ∈ B' → G.Adj v a' → α v < α b' → α b' < α a' → False := by
    intro A' B' a' b' hcov' hanti' ha' hb' hva' hvb' hba'
    let k := α a' - 1; have ha'_eq : α a' = k + 1 := by omega
    have hk1_le : k + 1 ≤ Fintype.card V := ha'_eq ▸ hα.isNodeOrdering.le_card a'
    have hdisj' := hα.weak_bound_disjunction hcov' hS hanti' hvS (k := k + 1) (by omega) hk1_le
    have hB'_k1 : ∀ y ∈ B', α y ≤ k + 1 →
        mcsCutWeight G α (k + 1) y ≤ mcsCutWeight G α (k + 1) v := by
      rcases hdisj' with hA'_k1 | hB'_k1
      · intro y _ hy_le
        have hmcs : mcsCutWeight G α (k + 1) y ≤ mcsCutWeight G α (k + 1) a' := by
          rw [← ha'_eq] at hy_le ⊢
          rw [mcsCutWeight_apply_eq_mcsWeightBefore, mcsCutWeight_apply_eq_mcsWeightBefore]
          exact hα.mcsWeightBefore_le hy_le
        exact hmcs.trans (hA'_k1 a' ha' (by omega))
      · exact hB'_k1
    have hstrict : ∀ y ∈ B', α y ≤ k → mcsCutWeight G α k y < mcsCutWeight G α k v := by
      intro y hyB' hy_le
      rw [mcsCutWeight_eq_of_eq_succ_of_not_adj hα.isNodeOrdering.injective ha'_eq
          (hanti' ha' hyB'),
        mcsCutWeight_eq_add_one_of_eq_succ_of_adj hα.isNodeOrdering.injective ha'_eq hva'.symm]
      exact Nat.lt_succ_of_le (hB'_k1 y hyB' (by omega))
    have htrap :=
      hα.trap_of_strict_cutWeight hcov' hS hanti' hvS (by omega) (by omega) hstrict b' hb'
    omega
  have hab_ne : α a ≠ α b :=
    fun h ↦ Set.disjoint_left.mp hdisj haA (hα.isNodeOrdering.injective h ▸ hbB)
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · exact one_side (fun w ↦ by rcases hcov w with h | h | h <;> tauto)
      (fun x hx y hy hadj ↦ hanti hy hx hadj.symm) hbB haA hvb hαa hab
  · exact one_side hcov hanti haA hbB hva hαb hba

/-- **MCS Clique-Separator Vertex-Separation Corollary**:
In an MCS ordering `α` of `G`, no clique `S` containing `v` can separate two neighbors `a, b` of
`v` in `G` that both satisfy `α v < α a` and `α v < α b`. -/
theorem IsMCSOrdering.not_isVertexSep_of_isClique_of_adj [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) {S : Set V} (hS : G.IsClique S) {v a b : V}
    (hvS : v ∈ S) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hαa : α v < α a) (hαb : α v < α b) : ¬ G.IsVertexSep a b S := by
  classical
  intro hsep; let A := connectedComponentOf G Sᶜ a hsep.1
  have hA_comp : IsConnectedComponentOf G Sᶜ A :=
    isConnectedComponentOf_connectedComponentOf G Sᶜ hsep.1
  have haA : a ∈ A := self_mem_connectedComponentOf G Sᶜ hsep.1; let B := Sᶜ \ A
  have hbB : b ∈ B := ⟨hsep.2.1, fun hbA ↦ by
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp ((mem_connectedComponentOf_iff hsep.1).mp hbA).2
    obtain ⟨w, hw, hwS⟩ := hsep.2.2 p; exact hp w hw hwS⟩
  have hcov (w : V) : w ∈ A ∨ w ∈ B ∨ w ∈ S := if hwS : w ∈ S then Or.inr (Or.inr hwS)
    else if hwA : w ∈ A then Or.inl hwA else Or.inr (Or.inl ⟨hwS, hwA⟩)
  exact hα.not_exists_adj_gt_of_isClique_sep hcov Set.disjoint_sdiff_right hS
    hA_comp.isAntiCompleteBetween hvS haA hbB hva hvb hαa hαb

/-- **Universal Convex-Hull Atom Characterization**:
On a finite simple graph `G₀`, if no clique `S` containing `u` separates two neighbors of `u` in
`G₀`, then `G₀.monophonicHull (G₀.closedNeighborSet u)` is an atom of `G₀`. -/
theorem isAtom_monophonicHull_closedNeighborSet_of_forall_isClique_not_isVertexSep
    {W : Type*} [Finite W] {G₀ : SimpleGraph W} {u : W}
    (hno_sep : ∀ (S : Set W) (a b : W),
      G₀.IsClique S → u ∈ S → G₀.Adj u a → G₀.Adj u b → ¬ G₀.IsVertexSep a b S) :
    IsAtom G₀ (G₀.monophonicHull (G₀.closedNeighborSet u)) := by
  let H := G₀.monophonicHull (G₀.closedNeighborSet u)
  have hN_sub : G₀.closedNeighborSet u ⊆ H := G₀.subset_monophonicHull (G₀.closedNeighborSet u)
  have hH_conv : IsConvexSubgraph G₀ H :=
    isConvexSubgraph_monophonicHull G₀ (G₀.closedNeighborSet u)
  have hH_conn : (G₀.induce H).Connected :=
    connected_induce_monophonicHull_of_connected (connected_induce_closedNeighborSet G₀ u)
  have hH_prime : IsPrimeSubgraph G₀ H := by
    refine isPrimeSubgraph_iff.mpr ⟨hH_conn, fun hsep ↦ ?_⟩
    obtain ⟨A, B, S, hdecomp, hSH, ⟨xA, hxA, hxAH⟩, ⟨xB, hxB, hxBH⟩⟩ :=
      hH_conv.exists_isCliqueSepDecomp_of_hasCliqueMinimalSeparatorIn hsep
    have hnot_sub_AS : ¬ (G₀.closedNeighborSet u ⊆ A ∪ S) := fun hsub ↦
      (hdecomp.eq_compl_union ▸ hxB : xB ∈ (A ∪ S)ᶜ)
        (monophonicHull_min_of_isConvexSubgraph hsub hdecomp.isConvexSubgraph_left_union_sep hxBH)
    have hnot_sub_BS : ¬ (G₀.closedNeighborSet u ⊆ B ∪ S) := fun hsub ↦
      (monophonicHull_min_of_isConvexSubgraph hsub
        hdecomp.isConvexSubgraph_right_union_sep hxAH).elim
        (Set.disjoint_left.mp hdecomp.disjoint_left_right hxA)
        (Set.disjoint_left.mp hdecomp.disjoint_left_sep hxA)
    have huS : u ∈ S := by
      by_contra hu_notS
      rcases Set.eq_univ_iff_forall.mp hdecomp.union_eq_univ u with (huA | huB) | huS'
      · refine hnot_sub_AS fun w hw ↦ hw.elim (fun h ↦ Or.inl (h ▸ huA)) fun hadj ↦ ?_
        by_contra hw_notAS
        exact hdecomp.isAntiCompleteBetween huA (hdecomp.eq_compl_union.symm ▸ hw_notAS) hadj
      · refine hnot_sub_BS fun w hw ↦ hw.elim (fun h ↦ Or.inl (h ▸ huB)) fun hadj ↦ ?_
        by_contra hw_notBS
        have hwA : w ∈ A := by
          rcases Set.eq_univ_iff_forall.mp hdecomp.union_eq_univ w with (h1 | h2) | h3
          · exact h1
          · exact (hw_notBS (Or.inl h2)).elim
          · exact (hw_notBS (Or.inr h3)).elim
        exact hdecomp.isAntiCompleteBetween hwA huB hadj.symm
      · exact hu_notS huS'
    have hexA : ∃ a ∈ A, G₀.Adj u a := by
      by_contra! hnoA
      refine hnot_sub_BS fun w hw ↦ hw.elim (fun h ↦ Or.inr (h ▸ huS)) fun hadj ↦ ?_
      rcases Set.eq_univ_iff_forall.mp hdecomp.union_eq_univ w with (hwA | hwB) | hwS
      · exact (hnoA w hwA hadj).elim
      · exact Or.inl hwB
      · exact Or.inr hwS
    have hexB : ∃ b ∈ B, G₀.Adj u b := by
      by_contra! hnoB
      refine hnot_sub_AS fun w hw ↦ hw.elim (fun h ↦ Or.inr (h ▸ huS)) fun hadj ↦ ?_
      rcases Set.eq_univ_iff_forall.mp hdecomp.union_eq_univ w with (hwA | hwB) | hwS
      · exact Or.inl hwA
      · exact (hnoB w hwB hadj).elim
      · exact Or.inr hwS
    obtain ⟨a, haA, hua⟩ := hexA; obtain ⟨b, hbB, hub⟩ := hexB
    exact hno_sep S a b hdecomp.isClique huS hua hub (hdecomp.isVertexSep haA hbB)
  refine isAtom_iff.mpr ⟨hH_prime, fun H' hH' hsub ↦ ?_⟩
  by_contra hne
  exact hH'.not_hasCliqueMinimalSeparatorIn
    (hasCliqueMinimalSeparatorIn_of_isConvexSubgraph_of_ssubset hH_conv hN_sub
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩))

/-- **Proposition 3.1**: If `G` is a finite simple graph with an MCS node
ordering `α` and `v` is the vertex with the smallest label (`∀ w : V, α v ≤ α w`), then the convex
hull `G.monophonicHull (G.closedNeighborSet v)` containing `N_G[v]` is an atom of `G`. -/
theorem prop_1 [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) {v : V} (hv : ∀ w : V, α v ≤ α w) :
    IsAtom G (G.monophonicHull (G.closedNeighborSet v)) :=
  isAtom_monophonicHull_closedNeighborSet_of_forall_isClique_not_isVertexSep
    fun _ a b hS hvS hva hvb ↦ hα.not_isVertexSep_of_isClique_of_adj hS hvS hva hvb
      (lt_of_le_of_ne (hv a) fun h ↦ hva.ne (hα.isNodeOrdering.injective h))
      (lt_of_le_of_ne (hv b) fun h ↦ hvb.ne (hα.isNodeOrdering.injective h))

end MCSExclusionAndProp1

/-! ### 2. Recursive Decomposition Step Operators, Lifting, and Proposition 3.2 -/

section StepOperatorsAndProp2

variable {V : Type*} {G : SimpleGraph V}

/-- The candidate atom hull $H_u = \mathrm{monophonicHull}_{G_U}(N_{G_U}[u])$ at an RDA/PRDA step
on active vertex set `U ⊆ V` with chosen minimum-label vertex `u : U`. -/
@[nolint defsWithUnderscore]
def rdaStepHull (G : SimpleGraph V) (U : Set V) (u : U) : Set V :=
  Subtype.val '' (G.induce U).monophonicHull ((G.induce U).closedNeighborSet u)

lemma rdaStepHull_def (G : SimpleGraph V) (U : Set V) (u : U) :
    rdaStepHull G U u =
      Subtype.val '' (G.induce U).monophonicHull ((G.induce U).closedNeighborSet u) := by rfl

/-- The next active vertex set $U' = N_{G_U}[U \setminus H]$ after removing the interior of `H` in
`G_U`. -/
@[nolint defsWithUnderscore]
def rdaNextVerts (G : SimpleGraph V) (U H : Set V) : Set V :=
  Subtype.val '' ((G.induce U).setClosedNeighborSet (Subtype.val ⁻¹' (U \ H)))

lemma rdaNextVerts_def (G : SimpleGraph V) (U H : Set V) :
    rdaNextVerts G U H =
      Subtype.val '' ((G.induce U).setClosedNeighborSet (Subtype.val ⁻¹' (U \ H))) := by rfl

theorem self_mem_rdaStepHull (G : SimpleGraph V) (U : Set V) (u : U) : u.1 ∈ rdaStepHull G U u :=
  ⟨u, (G.induce U).subset_monophonicHull _ ((G.induce U).self_mem_closedNeighborSet u), rfl⟩

theorem rdaStepHull_subset (G : SimpleGraph V) (U : Set V) (u : U) : rdaStepHull G U u ⊆ U := by
  rintro _ ⟨w, -, rfl⟩; exact w.2

theorem rdaNextVerts_subset (G : SimpleGraph V) (U H : Set V) : rdaNextVerts G U H ⊆ U := by
  rintro _ ⟨w, -, rfl⟩; exact w.2

theorem sdiff_subset_rdaNextVerts (G : SimpleGraph V) (U H : Set V) :
    U \ H ⊆ rdaNextVerts G U H := fun x hx ↦
  ⟨⟨x, hx.1⟩, subset_setClosedNeighborSet (G.induce U) _ hx, rfl⟩

theorem not_mem_rdaNextVerts_rdaStepHull (G : SimpleGraph V) (U : Set V) (u : U) :
    u.1 ∉ rdaNextVerts G U (rdaStepHull G U u) := by
  rintro ⟨w, hw, hwu⟩; have hweq : w = u := Subtype.ext hwu; subst hweq
  rw [(G.induce U).setClosedNeighborSet_eq_union_externalNeighborSet] at hw
  rcases hw with ⟨_, huH⟩ | ⟨_, z, ⟨_, hzH⟩, hadj⟩
  · exact huH (self_mem_rdaStepHull G U w)
  · exact hzH ⟨z, (G.induce U).subset_monophonicHull _ (Or.inr hadj.symm), rfl⟩

theorem ncard_rdaNextVerts_rdaStepHull_lt [Finite V] {U : Set V} (u : U) :
    (rdaNextVerts G U (rdaStepHull G U u)).ncard < U.ncard :=
  Set.ncard_lt_ncard
    ⟨rdaNextVerts_subset G U _, fun hsub ↦ not_mem_rdaNextVerts_rdaStepHull G U u (hsub u.2)⟩
    (Set.toFinite U)

theorem isConvexSubgraph_induce_preimage_rdaStepHull (G : SimpleGraph V) (U : Set V) (u : U) :
    IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' rdaStepHull G U u) := by
  rw [rdaStepHull_def, Set.preimage_image_eq _ Subtype.val_injective]
  exact isConvexSubgraph_monophonicHull (G.induce U) ((G.induce U).closedNeighborSet u)

theorem rdaStepHull_subset_of_isConvexSubgraph {U W : Set V} (u : U)
    (hW : IsConvexSubgraph G W) (hsub : G.closedNeighborSet u.1 ∩ U ⊆ W) :
    rdaStepHull G U u ⊆ W := by
  have hpre : (G.induce U).closedNeighborSet u ⊆ Subtype.val ⁻¹' W := by
    rintro w (hEq | hadj) <;>
      [exact hsub ⟨Or.inl (congrArg Subtype.val hEq), w.2⟩; exact hsub ⟨Or.inr hadj, w.2⟩]
  have hconv := monophonicHull_min_of_isConvexSubgraph hpre hW.induce_preimage
  rintro _ ⟨w, hw, rfl⟩; exact hconv hw

theorem subset_rdaNextVerts_of_isPrimeSubgraph [Finite V] {U H A : Set V}
    (hH : IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' H))
    (hA : IsPrimeSubgraph G A) (hAU : A ⊆ U) (hnot : ¬ (A ⊆ H)) : A ⊆ rdaNextVerts G U H := by
  have hA' : IsPrimeSubgraph (G.induce U) (Subtype.val ⁻¹' A) :=
    (isPrimeSubgraph_induce_preimage_iff hAU).mpr hA
  have hnot' : ¬ (Subtype.val ⁻¹' A ⊆ Subtype.val ⁻¹' H) :=
    fun hsub ↦ hnot fun x hxA ↦ hsub (show (⟨x, hAU hxA⟩ : U) ∈ Subtype.val ⁻¹' A from hxA)
  have hsub' := hA'.subset_setClosedNeighborSet_compl_of_not_subset hH hnot'
  have hcompl : (Subtype.val ⁻¹' H : Set U)ᶜ = Subtype.val ⁻¹' (U \ H) := by ext z; simp
  exact fun x hxA ↦ ⟨⟨x, hAU hxA⟩, hcompl ▸ hsub' hxA, rfl⟩

/-- If `D ⊆ U` is convex in `G`, `u ∈ U` minimizes `α` on `U`, and
`G.closedNeighborSet u.1 ∩ U ⊆ D`, then in `G.induce U` no clique containing `u` can separate two
neighbors of `u`. -/
theorem IsMCSOrdering.not_isVertexSep_induce_of_isConvexSubgraph_subset
    [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) {U D : Set V}
    (hDU : D ⊆ U) (hD : IsConvexSubgraph G D) {u : U}
    (hu_min : ∀ x ∈ U, α u.1 ≤ α x) (hND : G.closedNeighborSet u.1 ∩ U ⊆ D)
    {S' : Set U} (hS'cl : (G.induce U).IsClique S') (huS' : u ∈ S')
    {a b : U} (hua : (G.induce U).Adj u a) (hub : (G.induce U).Adj u b) :
    ¬ (G.induce U).IsVertexSep a b S' := by
  intro hsep'; have haD : a.1 ∈ D := hND ⟨Or.inr hua, a.2⟩
  have hbD : b.1 ∈ D := hND ⟨Or.inr hub, b.2⟩
  let f : G.induce D ↪g G.induce U :=
    { toFun := fun z ↦ ⟨z.1, hDU z.2⟩, map_rel_iff' := Iff.rfl
      inj' := fun x y hxy ↦ Subtype.ext (congrArg (fun w : U ↦ w.1) hxy) }
  let T₀ : Set D := f ⁻¹' S'
  have hsepD : (G.induce D).IsVertexSep ⟨a.1, haD⟩ ⟨b.1, hbD⟩ T₀ := by
    refine SimpleGraph.isVertexSep_iff.mpr ⟨hsep'.1, hsep'.2.1, fun p ↦ ?_⟩
    obtain ⟨w, hw, hwS'⟩ := hsep'.2.2 (p.map f.toHom)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Walk.support_map f.toHom p ▸ hw); exact ⟨z, hz, hwS'⟩
  have hsepG : G.IsVertexSep a.1 b.1 (Subtype.val '' T₀) := hD.isVertexSep_iff_induce.mpr hsepD
  have hclG : G.IsClique (Subtype.val '' T₀) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hS'cl hx hy (f.injective.ne (Subtype.coe_ne_coe.mp hne))
  have huD : u.1 ∈ D := hND ⟨G.self_mem_closedNeighborSet u.1, u.2⟩
  have huaG : G.Adj u.1 a.1 := hua; have hubG : G.Adj u.1 b.1 := hub
  exact hα.not_isVertexSep_of_isClique_of_adj hclG ⟨⟨u.1, huD⟩, huS', rfl⟩ huaG hubG
    (lt_of_le_of_ne (hu_min a.1 a.2) fun h ↦ huaG.ne (hα.isNodeOrdering.injective h))
    (lt_of_le_of_ne (hu_min b.1 b.2) fun h ↦ hubG.ne (hα.isNodeOrdering.injective h)) hsepG

/-- Convex-branch persistence across an RDA step: if a minimum-label vertex `v' ∈ U'` has its closed
neighborhood in `U'` covered by a convex set `D ⊆ U` and not contained in `H`, then there is a
convex set `D' ⊆ rdaNextVerts G U H` still covering that neighborhood. -/
theorem exists_convex_branch_rdaNextVerts [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) {U D H U' : Set V} {v' : V} (hDU : D ⊆ U) (hD : IsConvexSubgraph G D)
    (hH : IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' H)) (hv'U' : v' ∈ U')
    (hv'_min : ∀ x ∈ U', α v' ≤ α x) (hND : G.closedNeighborSet v' ∩ U' ⊆ D)
    (hnotH : ¬ (G.closedNeighborSet v' ∩ U' ⊆ H)) :
    ∃ D' ⊆ rdaNextVerts G U H, IsConvexSubgraph G D' ∧ G.closedNeighborSet v' ∩ U' ⊆ D' := by
  rw [Set.not_subset] at hnotH; obtain ⟨z, hzN', hzH⟩ := hnotH; have hzD : z ∈ D := hND hzN'
  let GD := G.induce D; let HD : Set D := Subtype.val ⁻¹' H
  have hHD_conv : IsConvexSubgraph GD HD := by
    let f : GD ↪g G.induce U :=
      { toFun := fun w ↦ ⟨w.1, hDU w.2⟩, map_rel_iff' := Iff.rfl
        inj' := fun x y hxy ↦ Subtype.ext (congrArg (fun w : U ↦ w.1) hxy) }
    rw [isConvexSubgraph_iff_isMonophonicConvex, GD.isMonophonicConvex_iff_forall_isInducedPath]
    intro a b ha hb p hp w hw
    have hwU : f w ∈ (p.map f.toHom).support := Walk.support_map f.toHom p ▸ List.mem_map_of_mem hw
    exact ((G.induce U).isMonophonicConvex_iff_forall_isInducedPath.mp
      (isConvexSubgraph_iff_isMonophonicConvex.mp hH)) ha hb (hp.map_embedding f) hwU
  have hzHDc : (⟨z, hzD⟩ : D) ∈ HDᶜ := hzH; let MD := connectedComponentOf GD HDᶜ ⟨z, hzD⟩ hzHDc
  have hMD : IsConnectedComponentOf GD HDᶜ MD :=
    isConnectedComponentOf_connectedComponentOf GD HDᶜ hzHDc
  have hzMD : (⟨z, hzD⟩ : D) ∈ MD := self_mem_connectedComponentOf GD HDᶜ hzHDc
  let D₁ : Set V := Subtype.val '' (GD.setClosedNeighborSet MD)
  have hD₁_sub_D : D₁ ⊆ D := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hD₁_conv : IsConvexSubgraph G D₁ := by
    have hpre : Subtype.val ⁻¹' D₁ = GD.setClosedNeighborSet MD :=
      Set.preimage_image_eq _ Subtype.val_injective
    exact hD.of_induce hD₁_sub_D (hpre.symm ▸
      isConvexSubgraph_setClosedNeighborSet_of_isClique_externalNeighborSet
        ((isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique.mp hHD_conv) MD hMD))
  have hD₁_next : D₁ ⊆ rdaNextVerts G U H := by
    rintro _ ⟨w, hw, rfl⟩; refine ⟨⟨w.1, hDU w.2⟩, ?_, rfl⟩
    rw [GD.setClosedNeighborSet_eq_union_externalNeighborSet] at hw
    rw [(G.induce U).setClosedNeighborSet_eq_union_externalNeighborSet]
    rcases hw with hwMD | ⟨_, y, hyMD, hadj⟩
    · exact Or.inl ⟨hDU w.2, hMD.subset hwMD⟩
    · by_cases hwH : w.1 ∈ H <;>
        [exact Or.inr ⟨fun h ↦ h.2 hwH, ⟨y.1, hDU y.2⟩, ⟨hDU y.2, hMD.subset hyMD⟩, hadj⟩;
         exact Or.inl ⟨hDU w.2, hwH⟩]
  refine ⟨D₁, hD₁_next, hD₁_conv, fun w ⟨hwv', hwU'⟩ ↦ ?_⟩; have hwD : w ∈ D := hND ⟨hwv', hwU'⟩
  have hv'D : v' ∈ D := hND ⟨G.self_mem_closedNeighborSet v', hv'U'⟩
  let KD := GD.externalNeighborSet MD
  have hKDcl : GD.IsClique KD :=
    (isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique.mp hHD_conv) MD hMD
  have hv'D₁ : (⟨v', hv'D⟩ : D) ∈ GD.setClosedNeighborSet MD := by
    rw [GD.setClosedNeighborSet_eq_union_externalNeighborSet]; rcases hzN'.1 with rfl | hadj_v'z
    · exact Or.inl hzMD
    · by_cases hv'MD : (⟨v', hv'D⟩ : D) ∈ MD
      · exact Or.inl hv'MD
      · exact Or.inr ⟨hv'MD, ⟨z, hzD⟩, hzMD, hadj_v'z.symm⟩
  refine ⟨⟨w, hwD⟩, ?_, rfl⟩; rcases hwv' with rfl | hadj_v'w
  · exact hv'D₁
  · classical
    by_contra hw_notD₁
    rw [GD.setClosedNeighborSet_eq_union_externalNeighborSet] at hw_notD₁ hv'D₁
    have hv'KD : (⟨v', hv'D⟩ : D) ∈ KD := hv'D₁.resolve_left fun hv'MD ↦
      hw_notD₁ (if hwMD : (⟨w, hwD⟩ : D) ∈ MD then Or.inl hwMD
        else Or.inr ⟨hwMD, ⟨v', hv'D⟩, hv'MD, hadj_v'w⟩)
    have hadj_v'z : G.Adj v' z := hzN'.1.resolve_left fun hEq ↦
      hv'KD.1 ((Subtype.ext hEq.symm : (⟨v', hv'D⟩ : D) = ⟨z, hzD⟩) ▸ hzMD)
    have hsepKD : GD.IsVertexSep ⟨z, hzD⟩ ⟨w, hwD⟩ KD := by
      refine SimpleGraph.isVertexSep_iff.mpr
        ⟨fun hzK ↦ hzK.1 hzMD, fun hwK ↦ hw_notD₁ (Or.inr hwK), fun p ↦ ?_⟩
      by_contra! hp
      have hanti : GD.IsAntiCompleteBetween MD (KDᶜ \ MD) := fun a ha b hb hadj ↦
        hb.1 ⟨hb.2, a, ha, hadj⟩
      exact hw_notD₁ (Or.inl (walk_mem_of_isAntiCompleteBetween hanti p hzMD hp))
    have hsepG : G.IsVertexSep z w (Subtype.val '' KD) := hD.isVertexSep_iff_induce.mpr hsepKD
    have hclG : G.IsClique (Subtype.val '' KD) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne; exact hKDcl ha hb (Subtype.coe_ne_coe.mp hne)
    exact hα.not_isVertexSep_of_isClique_of_adj hclG ⟨⟨v', hv'D⟩, hv'KD, rfl⟩ hadj_v'z hadj_v'w
      (lt_of_le_of_ne (hv'_min z hzN'.2) fun h ↦ hadj_v'z.ne (hα.isNodeOrdering.injective h))
      (lt_of_le_of_ne (hv'_min w hwU') fun h ↦ hadj_v'w.ne (hα.isNodeOrdering.injective h)) hsepG

/-- Lifting an induced atom `H₀` of `G.induce U` to an atom of `G` when every atom of `G`
containing `Subtype.val '' H₀` lies in `U`. -/
theorem IsAtom.image_of_induce [Finite V] {U : Set V} {H₀ : Set U}
    (hH₀ : IsAtom (G.induce U) H₀) (hcov : ∀ A, IsAtom G A → Subtype.val '' H₀ ⊆ A → A ⊆ U) :
    IsAtom G (Subtype.val '' H₀) := by
  have hHU : Subtype.val '' H₀ ⊆ U := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hpre : Subtype.val ⁻¹' (Subtype.val '' H₀) = H₀ :=
    Set.preimage_image_eq H₀ Subtype.val_injective
  obtain ⟨A, hHA, hA⟩ := ((isPrimeSubgraph_induce_preimage_iff hHU).mp
    (hpre.symm ▸ hH₀.isPrimeSubgraph)).exists_subset_isAtom
  have hAU : A ⊆ U := hcov A hA hHA
  have hEq₀ : Subtype.val ⁻¹' A = H₀ :=
    hH₀.eq_of_isPrimeSubgraph_of_subset (hA.induce_preimage hAU).isPrimeSubgraph
      fun w hw ↦ hHA ⟨w, hw, rfl⟩
  have hEq : Subtype.val '' H₀ = A := by
    rw [← hEq₀]; exact Set.image_preimage_eq_iff.mpr (hAU.trans (by simp))
  exact hEq.symm ▸ hA

/-- Convex-branch atom certification for an RDA step hull `rdaStepHull G U u`. -/
theorem isAtom_rdaStepHull_of_convex_branch [Fintype V] {α : V → ℕ}
    (hα : IsMCSOrdering G α) {U D : Set V} {acc : List (Set V)}
    (hDU : D ⊆ U) (hD : IsConvexSubgraph G D) {u : U}
    (hu_min : ∀ x ∈ U, α u.1 ≤ α x) (hND : G.closedNeighborSet u.1 ∩ U ⊆ D)
    (hacc_cov : ∀ A, IsAtom G A → A ∉ acc → A ⊆ U)
    (hnot_acc : ∀ W ∈ acc, ¬ (rdaStepHull G U u ⊆ W)) :
    IsAtom G (rdaStepHull G U u) :=
  (isAtom_monophonicHull_closedNeighborSet_of_forall_isClique_not_isVertexSep
    fun _ _ _ hS'cl huS' hua hub ↦
      hα.not_isVertexSep_induce_of_isConvexSubgraph_subset hDU hD hu_min hND hS'cl huS' hua
        hub).image_of_induce
    fun A hA hHA ↦ hacc_cov A hA fun hA_acc ↦ hnot_acc A hA_acc hHA

/-- **Proposition 3.2 — non-containment**: For any
`u ∈ G.setClosedNeighborSet H_vᶜ`, `Subtype.val '' H_u` always contains a vertex of `H_vᶜ` and
hence is never contained in `H_v`. -/
theorem prop_2_not_subset {v u : V}
    (hu : u ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ) :
    let H_v := G.monophonicHull (G.closedNeighborSet v)
    let V' := G.setClosedNeighborSet H_vᶜ
    let G' := G.induce V'
    let H_u := G'.monophonicHull (G'.closedNeighborSet ⟨u, hu⟩)
    ¬ (Subtype.val '' H_u ⊆ H_v) := by
  intro H_v V' G' H_u hsub
  have hN_sub : G'.closedNeighborSet ⟨u, hu⟩ ⊆ H_u :=
    G'.subset_monophonicHull (G'.closedNeighborSet ⟨u, hu⟩)
  have hu' : u ∈ H_vᶜ ∪ G.externalNeighborSet H_vᶜ := by
    rw [← G.setClosedNeighborSet_eq_union_externalNeighborSet]; exact hu
  rcases hu' with huHc | ⟨_, z, hzHc, hzu⟩
  · exact huHc (hsub ⟨⟨u, hu⟩, hN_sub (G'.self_mem_closedNeighborSet _), rfl⟩)
  · exact hzHc (hsub ⟨⟨z, subset_setClosedNeighborSet G H_vᶜ hzHc⟩, hN_sub (Or.inr hzu.symm), rfl⟩)

/-- **Proposition 3.2 — atom of `G'`**: Let `G` be a finite simple graph with
MCS ordering `α`, `H_v := G.monophonicHull (G.closedNeighborSet v)`,
`V' := G.setClosedNeighborSet H_vᶜ`, and `u ∈ V'` minimizing `α` on `V'`. Then
`H_u := G'.monophonicHull (G'.closedNeighborSet ⟨u, hu⟩)` is an atom of `G' = G.induce V'`. -/
theorem prop_2_atom_induce [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) {v u : V}
    (hu : u ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ)
    (hu_min :
      ∀ x ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ, α u ≤ α x) :
    let V' := G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ
    let G' := G.induce V'
    IsAtom G' (G'.monophonicHull (G'.closedNeighborSet ⟨u, hu⟩)) := by
  intro V' G'; let H_v := G.monophonicHull (G.closedNeighborSet v)
  have hHv_conv : IsConvexSubgraph G H_v :=
    isConvexSubgraph_monophonicHull G (G.closedNeighborSet v)
  have hnot_sub : ¬ (G.closedNeighborSet u ∩ V' ⊆ H_v) := fun hsub ↦
    prop_2_not_subset hu (rdaStepHull_subset_of_isConvexSubgraph ⟨u, hu⟩ hHv_conv hsub)
  obtain ⟨D', hD'_next, hD'_conv, hND'⟩ :=
    exists_convex_branch_rdaNextVerts hα (U := Set.univ) (D := Set.univ) Set.Subset.rfl
      (isConvexSubgraph_univ G) hHv_conv.induce_preimage hu hu_min
      (Set.subset_univ _) hnot_sub
  have hD'V' : D' ⊆ V' := by
    refine hD'_next.trans ?_; rintro _ ⟨w, hw, rfl⟩; dsimp only [V']
    rw [(G.induce Set.univ).setClosedNeighborSet_eq_union_externalNeighborSet] at hw
    rw [G.setClosedNeighborSet_eq_union_externalNeighborSet]
    rcases hw with ⟨_, hwHc⟩ | ⟨hwHc, z, ⟨_, hzHc⟩, hadj⟩
    · exact Or.inl hwHc
    · exact Or.inr ⟨fun h ↦ hwHc ⟨trivial, h⟩, z.1, hzHc, hadj⟩
  exact isAtom_monophonicHull_closedNeighborSet_of_forall_isClique_not_isVertexSep
    fun S' _ _ hS'cl huS' hua hub ↦
      hα.not_isVertexSep_induce_of_isConvexSubgraph_subset (u := ⟨u, hu⟩) hD'V' hD'_conv hu_min
        hND' hS'cl huS' hua hub

/-- **Proposition 3.2 — lifting under `H_u ⊈ H_v`**: If
`u ∈ V' := G.setClosedNeighborSet H_vᶜ` minimizes an MCS ordering `α` on `V'` and
`Subtype.val '' H_u` is not contained in `H_v`, then `Subtype.val '' H_u` is an atom of `G`. -/
theorem prop_2_atom_of_not_subset [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) {v u : V}
    (hu : u ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ)
    (hu_min :
      ∀ x ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ, α u ≤ α x) :
    let H_v := G.monophonicHull (G.closedNeighborSet v)
    let V' := G.setClosedNeighborSet H_vᶜ
    let G' := G.induce V'
    let H_u := G'.monophonicHull (G'.closedNeighborSet ⟨u, hu⟩)
    ¬ (Subtype.val '' H_u ⊆ H_v) → IsAtom G (Subtype.val '' H_u) := by
  intro _ _ _ _ hnot
  exact (prop_2_atom_induce hα hu hu_min).image_of_induce fun A hA hsub ↦
    hA.isPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset
      (isConvexSubgraph_monophonicHull G (G.closedNeighborSet v)) fun hAV ↦ hnot (hsub.trans hAV)

/-- **Proposition 3.2 — unconditional lifting**: If
`u ∈ V' := G.setClosedNeighborSet H_vᶜ` minimizes an MCS ordering `α` on `V'`, then
`Subtype.val '' H_u` is an atom of `G`. -/
theorem prop_2_atom [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) {v u : V}
    (hu : u ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ)
    (hu_min :
      ∀ x ∈ G.setClosedNeighborSet (G.monophonicHull (G.closedNeighborSet v))ᶜ, α u ≤ α x) :
    let H_v := G.monophonicHull (G.closedNeighborSet v)
    let V' := G.setClosedNeighborSet H_vᶜ
    let G' := G.induce V'
    let H_u := G'.monophonicHull (G'.closedNeighborSet ⟨u, hu⟩)
    IsAtom G (Subtype.val '' H_u) :=
  prop_2_atom_of_not_subset hα hu hu_min (prop_2_not_subset hu)

end StepOperatorsAndProp2

end Papers.arxiv_2602_19189
