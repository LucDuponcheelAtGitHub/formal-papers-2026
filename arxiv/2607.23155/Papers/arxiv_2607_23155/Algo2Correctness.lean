module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.Algo2WordRAM
public import Papers.arxiv_2607_23155.CaterpillarBounds

/-!
# Correctness of Repaired Algorithm 2 Word-RAM Encoding (Section 5)

This module connects the linear-time standard word-RAM program `algo2Program` (`Algo2WordRAM`) to
the repaired Algorithm 2 configurations `(algo2C1 sp S, algo2C2 sp S)` on any non-wheel caterpillar
Halin graph (`thm:main_caterpillar_bound`), and provides a concrete joint non-vacuity witness for
`algo2_wordRAM_correct` on `counterexHalin`.
-/

public section

namespace Papers.arxiv_2607_23155

open Cslib.WordRAM SimpleGraph

section Algo2Correctness

/-- The unique spine index `p : Fin sp.len` adjacent in `H.tree` to cycle leaf `H.cycle t`. -/
noncomputable def CaterpillarSpine.leafParentIdx {V : Type*} {H : HalinGraph V}
    (sp : CaterpillarSpine H) (t : ZMod H.cycleLen) : Fin sp.len :=
  ((sp.isTreeInternal_iff_mem_range (H.cycleNeighbor t)).mp
    (H.isTreeInternal_cycleNeighbor t)).choose

theorem CaterpillarSpine.tree_adj_leafParentIdx {V : Type*} {H : HalinGraph V}
    (sp : CaterpillarSpine H) (t : ZMod H.cycleLen) :
    H.tree.Adj (sp.vert (sp.leafParentIdx t)) (H.cycle t) := by
  have hspec := ((sp.isTreeInternal_iff_mem_range (H.cycleNeighbor t)).mp
    (H.isTreeInternal_cycleNeighbor t)).choose_spec
  change H.tree.Adj (sp.vert (sp.leafParentIdx t)) (H.cycle t)
  unfold CaterpillarSpine.leafParentIdx
  rw [hspec]
  exact (H.tree_adj_cycleNeighbor t).symm

theorem CaterpillarSpine.leafParentIdx_eq_iff {V : Type*} {H : HalinGraph V}
    (sp : CaterpillarSpine H) (t : ZMod H.cycleLen) (i : Fin sp.len) :
    sp.leafParentIdx t = i ↔ H.tree.Adj (sp.vert i) (H.cycle t) := by
  constructor
  · rintro rfl; exact sp.tree_adj_leafParentIdx t
  · intro hadj
    exact sp.vert_injective
      ((H.isTreeLeaf_cycle t).unique (sp.tree_adj_leafParentIdx t).symm hadj.symm)

/-- Canonical `Algo2Instance` extracted from a non-wheel caterpillar Halin graph `H`, spine `sp`,
and vertex cover `S`. -/
noncomputable def mkAlgo2Instance {V : Type*} {H : HalinGraph V} (sp : CaterpillarSpine H)
    (S : Set V) : Algo2Instance := by
  classical
  exact {
    s := sp.len
    l := H.cycleLen
    two_le_s := sp.two_le_len
    three_le_l := H.three_le_cycleLen
    inSpine := fun i ↦ if sp.vert i ∈ S then 1 else 0
    inCycle := fun t ↦ if H.cycle (t.val : ZMod H.cycleLen) ∈ S then 1 else 0
    inSpine_bit := fun i ↦ by split_ifs <;> simp
    inCycle_bit := fun t ↦ by split_ifs <;> simp
    parent := fun t ↦ sp.leafParentIdx (t.val : ZMod H.cycleLen)
  }

/-- Exact correspondence between the Word-RAM output of `algo2Program` on `mkAlgo2Instance sp S`
and the repaired Algorithm 2 configurations `(algo2C1 sp S, algo2C2 sp S)`:
* `p1Bit i = 1 ↔ sp.vert i ∈ algo2C1 sp S`, `q1Bit t = 1 ↔ H.cycle t ∈ algo2C1 sp S`,
* `p2Bit i = 1 ↔ sp.vert i ∈ algo2C2 sp S`, `q2Bit t = 1 ↔ H.cycle t ∈ algo2C2 sp S`,
* `c1Count = |C₁|`, and `algo2Class sp S` is an eternal vertex cover class of size `c1Count`
  satisfying `3 * c1Count ≤ 4 * mvc H.graph` (**Theorem `thm:main_caterpillar_bound`**). -/
theorem algo2_wordRAM_correct {V : Type*} [Finite V] {H : HalinGraph V}
    (sp : CaterpillarSpine H) {S : Finset V}
    (hS : H.graph.IsVertexCover (S : Set V))
    (hScard : S.card = mvc H.graph)
    (hno3 : ∀ t : ZMod H.cycleLen,
      ¬ (H.cycle t ∈ (S : Set V) ∧ H.cycle (t + 1) ∈ (S : Set V) ∧
         H.cycle (t + 2) ∈ (S : Set V))) :
    let I := mkAlgo2Instance sp (S : Set V)
    (∀ i : Fin sp.len, I.p1Bit i.val = 1 ↔ sp.vert i ∈ algo2C1 sp (S : Set V)) ∧
    (∀ t : Fin H.cycleLen, I.q1Bit t.val = 1 ↔
      H.cycle (t.val : ZMod H.cycleLen) ∈ algo2C1 sp (S : Set V)) ∧
    (∀ i : Fin sp.len, I.p2Bit i.val = 1 ↔ sp.vert i ∈ algo2C2 sp (S : Set V)) ∧
    (∀ t : Fin H.cycleLen, I.q2Bit t.val = 1 ↔
      H.cycle (t.val : ZMod H.cycleLen) ∈ algo2C2 sp (S : Set V)) ∧
    IsEternalVertexCoverClassOfSize H.graph I.c1Count (algo2Class sp (S : Set V)) ∧
    3 * I.c1Count ≤ 4 * mvc H.graph := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  intro I
  have hI_s : I.s = sp.len := rfl
  have hI_l : I.l = H.cycleLen := rfl
  have hhas_iff : ∀ p : Fin sp.len, I.hasCycInS p.val = 1 ↔
      ∃ t : ZMod H.cycleLen, H.tree.Adj (sp.vert p) (H.cycle t) ∧ H.cycle t ∈ (S : Set V) := by
    intro p
    rw [I.hasCycInS_eq_one_iff]
    constructor
    · rintro ⟨t, hp, hc⟩
      have hpeq : sp.leafParentIdx (t.val : ZMod H.cycleLen) = p := Fin.ext hp
      have hadj : H.tree.Adj (sp.vert p) (H.cycle (t.val : ZMod H.cycleLen)) :=
        (sp.leafParentIdx_eq_iff _ p).mp hpeq
      have hin : H.cycle (t.val : ZMod H.cycleLen) ∈ (S : Set V) := by
        dsimp only [I, mkAlgo2Instance] at hc
        split_ifs at hc with h
        exact h
      exact ⟨(t.val : ZMod H.cycleLen), hadj, hin⟩
    · rintro ⟨t, hadj, hin⟩
      refine ⟨⟨t.val, ZMod.val_lt t⟩, ?_, ?_⟩
      · have hcast : ((t.val : ℕ) : ZMod H.cycleLen) = t := ZMod.natCast_zmod_val t
        have hpeq := (sp.leafParentIdx_eq_iff t p).mpr hadj
        simpa [I, mkAlgo2Instance, hcast] using congrArg Fin.val hpeq
      · have hcast : ((t.val : ℕ) : ZMod H.cycleLen) = t := ZMod.natCast_zmod_val t
        dsimp only [I, mkAlgo2Instance]; rw [hcast]; simp [hin]
  have hdeg_ge2 : ∀ p : Fin sp.len, 2 ≤ I.leafDeg p.val ↔
      ∃ t₁ t₂ : ZMod H.cycleLen, t₁ ≠ t₂ ∧
        H.tree.Adj (sp.vert p) (H.cycle t₁) ∧ H.tree.Adj (sp.vert p) (H.cycle t₂) := by
    intro p
    let L := (List.range I.l).filter
      (fun t ↦ if ht : t < I.l then (I.parent ⟨t, ht⟩).val = p.val else false)
    have hnodup : L.Nodup := (List.nodup_range).filter _
    have hmem : ∀ n : ℕ, n ∈ L ↔ ∃ hn : n < H.cycleLen,
        H.tree.Adj (sp.vert p) (H.cycle (n : ZMod H.cycleLen)) := by
      intro n
      simp only [L, List.mem_filter, List.mem_range, hI_l]
      constructor
      · rintro ⟨hn, hcond⟩
        simp only [hn, ↓reduceDIte, decide_eq_true_eq] at hcond
        exact ⟨hn, (sp.leafParentIdx_eq_iff _ p).mp (Fin.ext hcond)⟩
      · rintro ⟨hn, hadj⟩
        refine ⟨hn, ?_⟩
        simp only [hn, ↓reduceDIte, decide_eq_true_eq]
        exact congrArg Fin.val ((sp.leafParentIdx_eq_iff _ p).mpr hadj)
    constructor
    · intro h2
      change 2 ≤ L.length at h2
      rcases L with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at h2
      · simp at h2
      · have hab : a ≠ b := (List.nodup_cons.mp hnodup).1 ∘ fun h ↦ by subst h; simp
        obtain ⟨ha_lt, ha_adj⟩ := (hmem a).mp (by simp)
        obtain ⟨hb_lt, hb_adj⟩ := (hmem b).mp (by simp)
        refine ⟨(a : ZMod H.cycleLen), (b : ZMod H.cycleLen), ?_, ha_adj, hb_adj⟩
        intro heq
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this
        exact hab this
    · rintro ⟨t₁, t₂, hne, ha1, ha2⟩
      have h1 : t₁.val ∈ L := (hmem t₁.val).mpr ⟨ZMod.val_lt t₁, by rwa [ZMod.natCast_zmod_val]⟩
      have h2 : t₂.val ∈ L := (hmem t₂.val).mpr ⟨ZMod.val_lt t₂, by rwa [ZMod.natCast_zmod_val]⟩
      have hvne : t₁.val ≠ t₂.val := fun h ↦ hne (ZMod.val_injective _ h)
      have hsub : ({t₁.val, t₂.val} : Finset ℕ) ⊆ L.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hvne, List.toFinset_card_of_nodup hnodup] at hcard
      exact hcard
  have hp1_iff : ∀ i : Fin sp.len, I.p1Bit i.val = 1 ↔ sp.vert i ∈ algo2C1 sp (S : Set V) := by
    intro i
    rw [vert_mem_algo2C1_iff, mem_algo2P1_iff, mem_algo2F_iff]
    by_cases hlt : i.val + 1 < sp.len
    · rw [I.p1Bit_eq_one_iff_of_lt i.isLt hlt]
      have hne_far : sp.vert i ≠ sp.far := fun h ↦ by
        have := congrArg Fin.val (sp.vert_injective h)
        rw [sp.val_farIdx] at this; omega
      have hsp_in : I.inSpine i = 1 ↔ sp.vert i ∈ (S : Set V) := by
        dsimp only [I, mkAlgo2Instance]; split_ifs with h <;> simp [h]
      have hnext := hhas_iff ⟨i.val + 1, hlt⟩
      have hdeg := hdeg_ge2 i
      constructor
      · rintro (h1 | h2 | ⟨hi0, hd2⟩)
        · exact Or.inl ⟨sp.isTreeInternal_vert i, hsp_in.mp h1⟩
        · by_cases hS' : sp.vert i ∈ (S : Set V)
          · exact Or.inl ⟨sp.isTreeInternal_vert i, hS'⟩
          · exact Or.inr (Or.inl ⟨i, hlt, rfl, hS', hne_far, Or.inr (hnext.mp h2)⟩)
        · by_cases hS' : sp.vert i ∈ (S : Set V)
          · exact Or.inl ⟨sp.isTreeInternal_vert i, hS'⟩
          · have hne_r : sp.vert i ≠ sp.root := fun h ↦ by
              have := congrArg Fin.val (sp.vert_injective h)
              rw [sp.val_rootIdx] at this; omega
            exact Or.inr (Or.inl ⟨i, hlt, rfl, hS', hne_far, Or.inl ⟨hne_r, hdeg.mp hd2⟩⟩)
      · rintro (⟨_, hS'⟩ | ⟨j, hj, hveq, _, _, hcase⟩ | hfar)
        · exact Or.inl (hsp_in.mpr hS')
        · have hji : j = i := sp.vert_injective hveq.symm
          subst hji
          rcases hcase with ⟨hne_r, h2l⟩ | hchild
          · right; right
            refine ⟨?_, hdeg.mpr h2l⟩
            by_contra h0
            exact hne_r (congrArg sp.vert (Fin.ext (by rw [sp.val_rootIdx]; omega)))
          · exact Or.inr (Or.inl (hnext.mpr hchild))
        · exact absurd hfar hne_far
    · rw [I.p1Bit_eq_one_of_last i.isLt hlt]
      simp only [true_iff]
      right; right
      exact congrArg sp.vert (Fin.ext (by rw [sp.val_farIdx]; omega))
  have hq1_iff : ∀ t : Fin H.cycleLen, I.q1Bit t.val = 1 ↔
      H.cycle (t.val : ZMod H.cycleLen) ∈ algo2C1 sp (S : Set V) := by
    intro t
    rw [cycle_mem_algo2C1_iff, I.q1Bit_of_lt t.isLt]
    dsimp only [I, mkAlgo2Instance]; split_ifs with h <;> simp [h]
  have hp2_iff : ∀ i : Fin sp.len, I.p2Bit i.val = 1 ↔ sp.vert i ∈ algo2C2 sp (S : Set V) := by
    intro i
    rw [vert_mem_algo2C2_iff]
    by_cases hi0 : i.val = 0
    · simp only [hi0, I.p2Bit_zero, true_or]
    · rw [I.p2Bit_of_ne_zero hi0, hp1_iff ⟨i.val - 1, by omega⟩]
      exact ⟨fun h ↦ Or.inr ⟨by omega, h⟩, fun h ↦ h.resolve_left hi0 |>.2⟩
  have hq2_iff : ∀ t : Fin H.cycleLen, I.q2Bit t.val = 1 ↔
      H.cycle (t.val : ZMod H.cycleLen) ∈ algo2C2 sp (S : Set V) := by
    intro t
    have hpred : H.cycle (t.val : ZMod H.cycleLen) ∈ algo2C2 sp (S : Set V) ↔
        H.cycle ((t.val : ZMod H.cycleLen) - 1) ∈ algo2C1 sp (S : Set V) := by
      have h := cycle_mem_algo2C2_iff sp (S : Set V) ((t.val : ZMod H.cycleLen) - 1)
      rwa [sub_add_cancel] at h
    rw [hpred]
    by_cases ht0 : t.val = 0
    · rw [ht0, I.q2Bit_zero, Nat.cast_zero, zero_sub]
      have hl1 : H.cycleLen - 1 < H.cycleLen := by have := H.three_le_cycleLen; omega
      rw [hI_l, hq1_iff ⟨H.cycleLen - 1, hl1⟩]
      have hcast : ((H.cycleLen - 1 : ℕ) : ZMod H.cycleLen) = -1 := by
        have h1 : ((H.cycleLen - 1 : ℕ) : ZMod H.cycleLen) + 1 = 0 := by
          have : H.cycleLen - 1 + 1 = H.cycleLen := by have := H.three_le_cycleLen; omega
          norm_cast; rw [this, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left h1
      rw [hcast]
    · rw [I.q2Bit_of_ne_zero ht0, hq1_iff ⟨t.val - 1, by omega⟩]
      have hcast : ((t.val - 1 : ℕ) : ZMod H.cycleLen) = (t.val : ZMod H.cycleLen) - 1 := by
        cases htv : t.val with
        | zero => exact absurd htv ht0
        | succ m => push_cast; ring
      rw [hcast]
  -- Show `I.c1Count = C1F.card`
  let C1F : Finset V := Finset.univ.filter (· ∈ algo2C1 sp (S : Set V))
  have hcount_eq : I.c1Count = C1F.card := by
    let C1_sp := Finset.univ.filter (fun i : Fin sp.len ↦ sp.vert i ∈ algo2C1 sp (S : Set V))
    let C1_cy := Finset.univ.filter (fun t : Fin H.cycleLen ↦
      H.cycle (t.val : ZMod H.cycleLen) ∈ algo2C1 sp (S : Set V))
    have hsp_sum : ((List.range I.s).filter (fun i ↦ I.p1Bit i = 1)).length = C1_sp.card := by
      have hnodup : ((List.range I.s).filter (fun i ↦ I.p1Bit i = 1)).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_bij (fun n hn ↦ ⟨n, (List.mem_range.mp
          (List.mem_filter.mp (List.mem_toFinset.mp hn)).1)⟩) ?_ ?_ ?_
      · intro n hn
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hn)
        have hlt : n < sp.len := List.mem_range.mp h1.1
        simp only [C1_sp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hp1_iff ⟨n, hlt⟩).mp (of_decide_eq_true h1.2)
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro i hi
        simp only [C1_sp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr i.isLt, decide_eq_true ((hp1_iff i).mpr hi)⟩), Fin.ext rfl⟩
    have hcy_sum : ((List.range I.l).filter (fun t ↦ I.q1Bit t = 1)).length = C1_cy.card := by
      have hnodup : ((List.range I.l).filter (fun t ↦ I.q1Bit t = 1)).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_bij (fun n hn ↦ ⟨n, (List.mem_range.mp
          (List.mem_filter.mp (List.mem_toFinset.mp hn)).1)⟩) ?_ ?_ ?_
      · intro n hn
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hn)
        have hlt : n < H.cycleLen := List.mem_range.mp h1.1
        simp only [C1_cy, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hq1_iff ⟨n, hlt⟩).mp (of_decide_eq_true h1.2)
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro t ht
        simp only [C1_cy, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨t.val, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr t.isLt, decide_eq_true ((hq1_iff t).mpr ht)⟩), Fin.ext rfl⟩
    have hdisj : Disjoint (C1_sp.image sp.vert)
        (C1_cy.image (fun t : Fin H.cycleLen ↦ H.cycle (t.val : ZMod H.cycleLen))) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨t, _, hveq⟩
      exact sp.vert_ne_cycle i (t.val : ZMod H.cycleLen) hveq.symm
    have hunion : C1_sp.image sp.vert ∪
        C1_cy.image (fun t : Fin H.cycleLen ↦ H.cycle (t.val : ZMod H.cycleLen)) = C1F := by
      ext v
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        C1_sp, C1_cy, C1F]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩) <;> assumption
      · intro hv
        rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
        · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hl
          right; refine ⟨⟨t.val, ZMod.val_lt t⟩, ?_, by simp⟩
          simpa [ZMod.natCast_zmod_val] using hv
        · obtain ⟨i, rfl⟩ := (sp.isTreeInternal_iff_mem_range v).mp hi
          exact Or.inl ⟨i, hv, rfl⟩
    have hcy_inj :
        Function.Injective (fun t : Fin H.cycleLen ↦ H.cycle (t.val : ZMod H.cycleLen)) :=
      fun a b h ↦ by
        have h1 := congrArg ZMod.val (H.cycle_injective h)
        rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at h1
        exact Fin.ext h1
    rw [I.c1Count_eq_length_filter, hsp_sum, hcy_sum, ← hunion,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ sp.vert_injective,
      Finset.card_image_of_injective _ hcy_inj]
  have hcls := algo2_isEternalVertexCoverClass sp hS hno3
  have h34 := algo2_card_le_four_thirds sp hS
  dsimp only at h34
  have h34' : 3 * C1F.card ≤ 4 * S.card := by convert h34
  have hC1_coe : (C1F : Set V) = algo2C1 sp (S : Set V) := by ext v; simp [C1F]
  have hC1_encard : (algo2C1 sp (S : Set V)).encard = C1F.card := by
    rw [← hC1_coe, Set.encard_coe_eq_coe_finsetCard]
  have hcard_eq : (algo2C1 sp (S : Set V)).encard = (algo2C2 sp (S : Set V)).encard :=
    (algo2_isVertexCover_and_same_size sp hS).2.2
  have hofsize : IsEternalVertexCoverClassOfSize H.graph I.c1Count (algo2Class sp (S : Set V)) :=
    isEternalVertexCoverClassOfSize_iff.mpr ⟨hcls, by
      intro C hC
      rw [hcount_eq]
      rcases (mem_algo2Class_iff sp (S : Set V)).mp hC with rfl | rfl
      · exact hC1_encard
      · rw [← hcard_eq, hC1_encard]⟩
  exact ⟨hp1_iff, hq1_iff, hp2_iff, hq2_iff, hofsize, by omega⟩

/-- Concrete joint non-vacuity witness for `algo2_wordRAM_correct` on the 7-vertex non-wheel
caterpillar Halin graph `counterexHalin` with minimum vertex cover `{1, 2, 3, 5}` (`mvc = 4`). -/
theorem algo2_wordRAM_counterex_witness :
    ∃ (S : Finset (Fin 7)),
      counterexHalin.graph.IsVertexCover (S : Set (Fin 7)) ∧
      S.card = mvc counterexHalin.graph ∧
      (∀ t : ZMod counterexHalin.cycleLen,
        ¬ (counterexHalin.cycle t ∈ (S : Set (Fin 7)) ∧
           counterexHalin.cycle (t + 1) ∈ (S : Set (Fin 7)) ∧
           counterexHalin.cycle (t + 2) ∈ (S : Set (Fin 7)))) ∧
      let I := mkAlgo2Instance counterexSpine (S : Set (Fin 7))
      IsEternalVertexCoverClassOfSize counterexHalin.graph I.c1Count
        (algo2Class counterexSpine (S : Set (Fin 7))) ∧
      3 * I.c1Count ≤ 4 * mvc counterexHalin.graph := by
  classical
  let S : Finset (Fin 7) := Finset.univ.filter (· ∈ counterexMVC)
  have hspec := counterexMVC_spec
  have hScoe : (S : Set (Fin 7)) = counterexMVC := by ext x; simp [S]
  have hvc : counterexHalin.graph.IsVertexCover (S : Set (Fin 7)) := by
    rw [hScoe]; exact hspec.1
  have hcard : S.card = mvc counterexHalin.graph := by
    have he := hspec.2.1
    rw [← hScoe, Set.encard_coe_eq_coe_finsetCard] at he
    exact Nat.cast_injective he
  have hno3 : ∀ t : ZMod counterexHalin.cycleLen,
      ¬ (counterexHalin.cycle t ∈ (S : Set (Fin 7)) ∧
         counterexHalin.cycle (t + 1) ∈ (S : Set (Fin 7)) ∧
         counterexHalin.cycle (t + 2) ∈ (S : Set (Fin 7))) := by
    simpa only [hScoe] using hspec.2.2.2.1
  have hcor := algo2_wordRAM_correct counterexSpine hvc hcard hno3
  exact ⟨S, hvc, hcard, hno3, hcor.2.2.2.2.1, hcor.2.2.2.2.2⟩

end Algo2Correctness

end Papers.arxiv_2607_23155
