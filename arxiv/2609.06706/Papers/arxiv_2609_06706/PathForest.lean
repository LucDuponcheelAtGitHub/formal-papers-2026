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

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rainbow Path Forest Lemma

This module formalizes the rainbow path forest lemma from Chase Wilson's "Rainbow paths in
directed graphs" (`arXiv:2609.06706`): in any finite properly arc-colored digraph `G` with
minimum out-degree at least `d ≥ pathForestD0 ε`, given `⌈4 / ε²⌉ + 1` distinct starting
vertices, there exists a family of pairwise vertex-disjoint and color-disjoint rainbow directed
paths starting at those vertices whose total edge length is at least `(1 - ε) d`.
All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_06706

open Finset

section PrivateHelpers

variable {V α : Type*}

private lemma isRainbowPath_dir {G : Digraph V} {c : V → V → α} {P : List V}
    (h : IsRainbowPath G c P) : G.IsDirectedPath P :=
  (isRainbowPath_iff.mp h).1

private lemma isRainbowPath_nodup {G : Digraph V} {c : V → V → α} {P : List V}
    (h : IsRainbowPath G c P) : (pathColors c P).Nodup :=
  (isRainbowPath_iff.mp h).2

/-- Every non-initial vertex of a list `Q` is the target of an arc in `pathArcs Q`. -/
private lemma exists_arc_of_mem_not_head {Q : List V} {w : V}
    (hw : w ∈ Q) (hhead : Q.head? ≠ some w) :
    ∃ u : V, (u, w) ∈ pathArcs Q := by
  induction Q with
  | nil => simp at hw
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hw
      exact absurd (by simp [hw]) hhead
    | cons b t' =>
      rw [List.mem_cons] at hw
      rcases hw with rfl | hwt
      · exact absurd rfl hhead
      · by_cases hwb : w = b
        · subst hwb
          exact ⟨a, by simp⟩
        · obtain ⟨u, hu⟩ := ih hwt (by simpa using Ne.symm hwb)
          rw [pathArcs_cons_cons]
          exact ⟨u, List.mem_cons_of_mem _ hu⟩

/-- Splitting a list `Q` at an arc `(u, w) ∈ pathArcs Q` into nonempty prefix and suffix. -/
private lemma split_at_arc {Q : List V} {u w : V} (he : (u, w) ∈ pathArcs Q) :
    ∃ pre suf : List V,
      Q = pre ++ suf ∧ pre ≠ [] ∧ suf ≠ [] ∧
      pre.getLast? = some u ∧ suf.head? = some w ∧
      pathArcs Q = pathArcs pre ++ (u, w) :: pathArcs suf := by
  induction Q with
  | nil => simp at he
  | cons a t ih =>
    cases t with
    | nil => simp at he
    | cons b t' =>
      simp only [pathArcs_cons_cons, List.mem_cons] at he
      rcases he with heq | he'
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨[u], w :: t', rfl, by simp, by simp, by simp, rfl, by simp⟩
      · obtain ⟨pre, suf, hQ, hpre, hsuf, hlast, hhead, harcs⟩ := ih he'
        cases pre with
        | nil => exact absurd rfl hpre
        | cons p pt =>
          have hp : p = b := by
            have := congrArg List.head? hQ
            simpa using this.symm
          subst hp
          refine ⟨a :: p :: pt, suf, by simp [hQ], by simp, hsuf, ?_, hhead, ?_⟩
          · rw [List.getLast?_cons_cons]
            exact hlast
          · simp only [pathArcs_cons_cons, List.cons_append]
            rw [harcs]

/-- Arcs of `A ++ B` when `A` ends at `a` and `B` starts at `b`. -/
private lemma pathArcs_append_of_getLast?_head? {A B : List V} {a b : V}
    (hA : A.getLast? = some a) (hB : B.head? = some b) :
    pathArcs (A ++ B) = pathArcs A ++ (a, b) :: pathArcs B := by
  induction A with
  | nil => simp at hA
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hA
      subst hA
      cases B with
      | nil => simp at hB
      | cons y yt =>
        simp only [List.head?_cons, Option.some.injEq] at hB
        subst hB
        simp
    | cons y t' =>
      rw [List.getLast?_cons_cons] at hA
      simp only [List.cons_append, pathArcs_cons_cons]
      rw [← List.cons_append, ih hA]

/-- Colors of `A ++ B` when `A` ends at `a` and `B` starts at `b`. -/
private lemma pathColors_append_of_getLast?_head? (c : V → V → α) {A B : List V} {a b : V}
    (hA : A.getLast? = some a) (hB : B.head? = some b) :
    pathColors c (A ++ B) = pathColors c A ++ c a b :: pathColors c B := by
  simp [pathColors_def, pathArcs_append_of_getLast?_head? hA hB]

/-- Concatenating two vertex-disjoint directed paths joined by an arc yields a directed path. -/
private lemma isDirectedPath_append_of_adj {G : Digraph V} {A B : List V} {a b : V}
    (hA : G.IsDirectedPath A) (hB : G.IsDirectedPath B)
    (hAlast : A.getLast? = some a) (hBhead : B.head? = some b)
    (hadj : G.Adj a b) (hdisj : List.Disjoint A B) :
    G.IsDirectedPath (A ++ B) := by
  refine ⟨by simp [hA.ne_nil], ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hA.nodup, hB.nodup, List.disjoint_iff_ne.mp hdisj⟩
  · rw [List.isChain_append]
    refine ⟨hA.isChain, hB.isChain, fun x hx y hy ↦ ?_⟩
    have hx' : a = x := by simpa [hAlast] using hx
    have hy' : b = y := by simpa [hBhead] using hy
    rw [← hx', ← hy']
    exact hadj

/-- A nonempty prefix of a directed path is a directed path. -/
private lemma isDirectedPath_of_append_left {G : Digraph V} {A B : List V}
    (h : G.IsDirectedPath (A ++ B)) (hA : A ≠ []) : G.IsDirectedPath A := by
  refine ⟨hA, (List.nodup_append.mp h.nodup).1, (List.isChain_append.mp h.isChain).1⟩

/-- A nonempty suffix of a directed path is a directed path. -/
private lemma isDirectedPath_of_append_right {G : Digraph V} {A B : List V}
    (h : G.IsDirectedPath (A ++ B)) (hB : B ≠ []) : G.IsDirectedPath B := by
  refine ⟨hB, (List.nodup_append.mp h.nodup).2.1, (List.isChain_append.mp h.isChain).2.1⟩

/-- Edge length of `A ++ B` for nonempty lists `A, B`. -/
private lemma pathLength_append_of_ne_nil {A B : List V} (hA : A ≠ []) (hB : B ≠ []) :
    pathLength (A ++ B) = pathLength A + pathLength B + 1 := by
  have h1 : 0 < A.length := List.length_pos_iff.mpr hA
  have h2 : 0 < B.length := List.length_pos_iff.mpr hB
  simp only [pathLength_def, List.length_append]
  omega

/-- A `Nodup` sum of list multisets implies each list is `Nodup` and pairwise disjoint. -/
private lemma nodup_and_disjoint_of_sum_nodup {k : ℕ} {L : Fin k → List α}
    (hnd : (∑ r : Fin k, (L r : Multiset α)).Nodup) :
    (∀ r, (L r).Nodup) ∧ (∀ r₁ r₂, r₁ ≠ r₂ → List.Disjoint (L r₁) (L r₂)) := by
  constructor
  · intro r
    have hsplit : ∑ s : Fin k, (L s : Multiset α) =
        (L r : Multiset α) + ∑ s ∈ Finset.univ.erase r, (L s : Multiset α) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
    rw [hsplit] at hnd
    exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp hnd).1
  · intro r₁ r₂ hne
    have h1 : ∑ s : Fin k, (L s : Multiset α) =
        (L r₁ : Multiset α) + ∑ s ∈ Finset.univ.erase r₁, (L s : Multiset α) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)).symm
    have hr₂ : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩
    have h2 : ∑ s ∈ Finset.univ.erase r₁, (L s : Multiset α) =
        (L r₂ : Multiset α) + ∑ s ∈ (Finset.univ.erase r₁).erase r₂, (L s : Multiset α) :=
      (Finset.add_sum_erase _ _ hr₂).symm
    rw [h1, h2, ← add_assoc] at hnd
    have hpair : ((L r₁ : Multiset α) + (L r₂ : Multiset α)).Nodup :=
      (Multiset.nodup_add.mp hnd).1
    have hdisj := (Multiset.nodup_add.mp hpair).2.2
    intro a ha₁ ha₂
    exact Multiset.disjoint_left.mp hdisj (Multiset.mem_coe.mpr ha₁) (Multiset.mem_coe.mpr ha₂)

/-- Choosing the `m` smallest elements of a finite set `S` under a weight `f : ι → ℕ`. -/
private lemma exists_min_subset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) :
    ∀ m ≤ #S, ∃ A ⊆ S, #A = m ∧ ∀ a ∈ A, ∀ b ∈ S \ A, f a ≤ f b := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset S, rfl, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | succ m ih =>
    intro hm
    obtain ⟨A, hAS, hAcard, hAmin⟩ := ih (Nat.le_of_succ_le hm)
    have hne : (S \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := Finset.card_sdiff_add_card_eq_card hAS
      rw [hemp, Finset.card_empty, zero_add, hAcard] at hcard
      omega
    obtain ⟨x, hxSA, hxmin⟩ := Finset.exists_min_image (S \ A) f hne
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxSA).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hxSA).2
    refine ⟨insert x A, Finset.insert_subset_iff.mpr ⟨hxS, hAS⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxA, hAcard]
    · intro a ha b hb
      have hbSA : b ∈ S \ A := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb ⊢
        exact ⟨hb.1, hb.2.2⟩
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact hxmin b hbSA
      · exact hAmin a haA b hbSA

/-- Pigeonhole on `Fin k`: selecting `m ≤ k` indices with sum at most `(m / k)` of the total. -/
private lemma exists_small_subset_fin {k m : ℕ} (hm : m ≤ k) (f : Fin k → ℕ) :
    ∃ idx : Fin m ↪ Fin k, k * (∑ s : Fin m, f (idx s)) ≤ m * (∑ r : Fin k, f r) := by
  have hcardU : #(Finset.univ : Finset (Fin k)) = k := Finset.card_fin k
  obtain ⟨A, _, hAcard, hAmin⟩ := exists_min_subset (Finset.univ : Finset (Fin k)) f m (by omega)
  set B : Finset (Fin k) := Finset.univ \ A
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hBcard : #B = k - m := by
    have h1 : #B + #A = #(Finset.univ : Finset (Fin k)) :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [hAcard, hcardU] at h1
    omega
  have hcross : #B * (∑ a ∈ A, f a) ≤ #A * (∑ b ∈ B, f b) := by
    calc
      #B * (∑ a ∈ A, f a) = ∑ a ∈ A, (#B * f a) := by rw [Finset.mul_sum]
      _ = ∑ a ∈ A, ∑ _b ∈ B, f a := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A, ∑ b ∈ B, f b :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hAmin a ha b hb
      _ = #A * (∑ b ∈ B, f b) := by simp [Finset.sum_const, smul_eq_mul]
  have hsum_tot : ∑ r : Fin k, f r = (∑ a ∈ A, f a) + ∑ b ∈ B, f b := by
    rw [← hAB_union, Finset.sum_union hAB_disj]
  have havg : k * (∑ a ∈ A, f a) ≤ m * (∑ r : Fin k, f r) := by
    rw [hsum_tot, mul_add]
    have hk : k = m + #B := by omega
    have hlhs : k * (∑ a ∈ A, f a) = m * (∑ a ∈ A, f a) + #B * (∑ a ∈ A, f a) :=
      (congrArg (· * ∑ a ∈ A, f a) hk).trans (add_mul m #B (∑ a ∈ A, f a))
    have hcross' : #B * (∑ a ∈ A, f a) ≤ m * (∑ b ∈ B, f b) := by simpa [hAcard] using hcross
    omega
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hAcard)).symm
  let idx : Fin m ↪ Fin k := ⟨fun s ↦ (e s).1, fun s₁ s₂ h ↦ e.injective (Subtype.ext h)⟩
  have hsum_idx : ∑ s : Fin m, f (idx s) = ∑ a ∈ A, f a := by
    rw [← Finset.sum_attach A f]
    exact Fintype.sum_equiv e (fun s ↦ f (idx s)) (fun a ↦ f a.1) fun s ↦ rfl
  exact ⟨idx, by simpa [hsum_idx] using havg⟩

/-- Valid family of `k` vertex-disjoint, color-disjoint rainbow paths starting at `v`. -/
private def IsValidPathFamily {k : ℕ} (G : Digraph V) (c : V → V → α) (v : Fin k → V)
    (P : Fin k → List V) : Prop :=
  (∀ i, IsRainbowPath G c (P i) ∧ (P i).head? = some (v i)) ∧
  (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
  (∀ i j, i ≠ j → List.Disjoint (pathColors c (P i)) (pathColors c (P j)))

/-- Total edge length of a valid path family is bounded by `Fintype.card V`. -/
private lemma total_pathLength_le_card [Fintype V] {k : ℕ} {G : Digraph V} {c : V → V → α}
    {v : Fin k → V} {P : Fin k → List V} (hP : IsValidPathFamily G c v P) :
    ∑ i : Fin k, pathLength (P i) ≤ Fintype.card V := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) fun i ↦ (P i).toFinset := by
    intro i _ j _ hne
    change Disjoint (P i).toFinset (P j).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hP.2.1 i j hne (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
  calc
    ∑ i : Fin k, pathLength (P i) ≤ ∑ i : Fin k, (P i).length :=
      Finset.sum_le_sum fun i _ ↦ by simp [pathLength_def]
    _ = ∑ i : Fin k, #(P i).toFinset :=
      Finset.sum_congr rfl fun i _ ↦
        (List.toFinset_card_of_nodup (isRainbowPath_dir (hP.1 i).1).nodup).symm
    _ = #(Finset.univ.biUnion fun i : Fin k ↦ (P i).toFinset) :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Exact color-set cardinality for a valid path family equals total edge length. -/
private lemma card_family_colors [DecidableEq α] {k : ℕ} {G : Digraph V} {c : V → V → α}
    {v : Fin k → V} {P : Fin k → List V} (hP : IsValidPathFamily G c v P) :
    #(Finset.univ.biUnion fun i : Fin k ↦ (pathColors c (P i)).toFinset) =
      ∑ i : Fin k, pathLength (P i) := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
      fun i ↦ (pathColors c (P i)).toFinset := by
    intro i _ j _ hne
    change Disjoint (pathColors c (P i)).toFinset (pathColors c (P j)).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hP.2.2 i j hne (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.toFinset_card_of_nodup (isRainbowPath_nodup (hP.1 i).1), length_pathColors]

/-- The multiset sum of path colors of a valid family equals the `val` of its color finset. -/
private lemma sum_pathColors_eq_finset_val [DecidableEq α] {k : ℕ} {G : Digraph V}
    {c : V → V → α} {v : Fin k → V} {P : Fin k → List V} (hP : IsValidPathFamily G c v P) :
    (∑ i : Fin k, (pathColors c (P i) : Multiset α)) =
      (Finset.univ.biUnion fun i : Fin k ↦ (pathColors c (P i)).toFinset).val := by
  have hnd : (∑ i : Fin k, (pathColors c (P i) : Multiset α)).Nodup := by
    have hgen : ∀ S : Finset (Fin k),
        (∑ i ∈ S, (pathColors c (P i) : Multiset α)).Nodup := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Multiset.nodup_add]
        refine ⟨Multiset.coe_nodup.mpr (isRainbowPath_nodup (hP.1 a).1), ih, ?_⟩
        rw [Multiset.disjoint_left]
        intro x hxa hxs
        rw [Multiset.mem_sum] at hxs
        rcases hxs with ⟨b, hbs, hxb⟩
        have hne : a ≠ b := fun h ↦ has (h ▸ hbs)
        exact hP.2.2 a b hne (Multiset.mem_coe.mp hxa) (Multiset.mem_coe.mp hxb)
    exact hgen Finset.univ
  apply (Multiset.Nodup.ext hnd (Finset.nodup _)).mpr
  intro a
  simp only [Multiset.mem_sum, Multiset.mem_coe, Finset.mem_val, Finset.mem_biUnion,
    Finset.mem_univ, true_and, List.mem_toFinset]

/-- On all arcs of a valid path family, the coloring `e ↦ c e.1 e.2` is injective. -/
private lemma color_injOn_family_arcs [DecidableEq V] {k : ℕ} {G : Digraph V} {c : V → V → α}
    {v : Fin k → V} {P : Fin k → List V} (hP : IsValidPathFamily G c v P) :
    Set.InjOn (fun e : V × V ↦ c e.1 e.2)
      ((Finset.univ.biUnion fun i : Fin k ↦ (pathArcs (P i)).toFinset : Finset (V × V)) :
        Set (V × V)) := by
  intro e₁ he₁ e₂ he₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset] at he₁ he₂
  rcases he₁ with ⟨r₁, hr₁⟩
  rcases he₂ with ⟨r₂, hr₂⟩
  have hr : r₁ = r₂ := by
    by_contra hne
    have h1 : c e₁.1 e₁.2 ∈ pathColors c (P r₁) := by
      rw [pathColors_def, List.mem_map]
      exact ⟨e₁, hr₁, rfl⟩
    have h2 : c e₁.1 e₁.2 ∈ pathColors c (P r₂) := by
      rw [heq, pathColors_def, List.mem_map]
      exact ⟨e₂, hr₂, rfl⟩
    exact hP.2.2 r₁ r₂ hne h1 h2
  subst hr
  have hnd : ((pathArcs (P r₁)).map fun e ↦ c e.1 e.2).Nodup := by
    simpa [pathColors_def] using isRainbowPath_nodup (hP.1 r₁).1
  have harcs_nd : (pathArcs (P r₁)).Nodup := hnd.of_map _
  exact (List.nodup_map_iff_inj_on harcs_nd).mp hnd e₁ hr₁ e₂ hr₂ heq

end PrivateHelpers

public section

/-- Explicit minimum out-degree threshold `d₀(ε)` for the rainbow path forest lemma. -/
noncomputable def pathForestD0 (ε : ℝ) : ℕ :=
  Nat.ceil (4 * ((Nat.ceil (4 / ε ^ 2) + 1 : ℕ) : ℝ) / ε ^ 2) + 1

/-- Definitional unfolding of `pathForestD0`. -/
lemma pathForestD0_def (ε : ℝ) :
    pathForestD0 ε = Nat.ceil (4 * ((Nat.ceil (4 / ε ^ 2) + 1 : ℕ) : ℝ) / ε ^ 2) + 1 := by
  rfl

/-- Rainbow path forest lemma: in any finite properly arc-colored digraph `G` with minimum
out-degree at least `d ≥ pathForestD0 ε`, given `⌈4 / ε²⌉ + 1` distinct vertices `v_i`, there
exists a family of pairwise vertex-disjoint and color-disjoint rainbow directed paths `P_i`
starting at `v_i` with total edge length at least `(1 - ε) d`. -/
theorem lemma_path_forest {V α : Type*} [Fintype V]
    {ε : ℝ} (hε : 0 < ε)
    {G : Digraph V} {c : V → V → α} (hc : IsProperArcColoring G c)
    {d : ℕ} (hd : pathForestD0 ε ≤ d) (hdeg : d ≤ G.minOutDegree)
    (v : Fin (Nat.ceil (4 / ε ^ 2) + 1) → V) (hv : Function.Injective v) :
    ∃ P : Fin (Nat.ceil (4 / ε ^ 2) + 1) → List V,
      (∀ i, IsRainbowPath G c (P i) ∧ (P i).head? = some (v i)) ∧
      (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
      (∀ i j, i ≠ j → List.Disjoint (pathColors c (P i)) (pathColors c (P j))) ∧
      (1 - ε) * (d : ℝ) ≤ (∑ i : Fin (Nat.ceil (4 / ε ^ 2) + 1), (pathLength (P i) : ℝ)) := by
  classical
  let t : ℕ := Nat.ceil (4 / ε ^ 2)
  let k : ℕ := t + 1
  -- Trivial case: `1 ≤ ε`, where singleton paths `[v i]` suffice since `(1 - ε) * d ≤ 0`.
  by_cases hε1 : ε < 1
  swap
  · push Not at hε1
    refine ⟨fun i ↦ [v i], ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨isRainbowPath_singleton G c (v i), rfl⟩
    · intro i j hne x hxi hxj
      simp only [List.mem_singleton] at hxi hxj
      exact hne (hv (hxi.symm.trans hxj))
    · intro i j _ x hxi
      simp at hxi
    · simp only [pathLength_singleton, Nat.cast_zero, Finset.sum_const_zero]
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
  -- Main case: `0 < ε < 1`.
  have hneV : Nonempty V := ⟨v ⟨0, Nat.succ_pos t⟩⟩
  have hdeg_all : ∀ u : V, d ≤ G.outDegree u := Digraph.le_minOutDegree_iff.mp hdeg
  -- Choose a valid path family `P` of maximum total length `L`.
  set S_len : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun L ↦
    ∃ P : Fin k → List V, IsValidPathFamily G c v P ∧ ∑ i : Fin k, pathLength (P i) = L
  have h0_mem : 0 ∈ S_len := by
    simp only [S_len, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, fun i ↦ [v i], ⟨?_, ?_, ?_⟩, by simp⟩
    · intro i; exact ⟨isRainbowPath_singleton G c (v i), rfl⟩
    · intro i j hne x hxi hxj
      simp only [List.mem_singleton] at hxi hxj
      exact hne (hv (hxi.symm.trans hxj))
    · intro i j _ x hxi; simp at hxi
  set L : ℕ := S_len.max' ⟨0, h0_mem⟩
  have hL_mem : L ∈ S_len := Finset.max'_mem S_len ⟨0, h0_mem⟩
  simp only [S_len, Finset.mem_filter, Finset.mem_range] at hL_mem
  obtain ⟨_, P, hP, hPL⟩ := hL_mem
  have hL_max : ∀ P' : Fin k → List V, IsValidPathFamily G c v P' →
      ∑ i : Fin k, pathLength (P' i) ≤ L := by
    intro P' hP'
    have hleV : ∑ i : Fin k, pathLength (P' i) ≤ Fintype.card V := total_pathLength_le_card hP'
    have hmem : (∑ i : Fin k, pathLength (P' i)) ∈ S_len := by
      simp only [S_len, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hleV, P', hP', rfl⟩
    exact Finset.le_max' S_len _ hmem
  -- If `L ≥ (1 - ε) d`, we are done immediately.
  by_cases hdone : (1 - ε) * (d : ℝ) ≤ (L : ℝ)
  · refine ⟨P, hP.1, hP.2.1, hP.2.2, ?_⟩
    rw [← Nat.cast_sum, hPL]
    exact hdone
  -- Otherwise assume `(L : ℝ) < (1 - ε) * (d : ℝ)` and derive a contradiction.
  push Not at hdone
  exfalso
  -- Set `m = ⌈2 / ε⌉` and establish the arithmetic inequalities relating `m, k, d, ε`.
  set m : ℕ := Nat.ceil (2 / ε)
  have hm_ge : 2 / ε ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_gt : 4 / ε ^ 2 < (k : ℝ) := by
    have h1 : 4 / ε ^ 2 ≤ (t : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = (t : ℝ) + 1 := by simp [k]
    linarith
  have hm_le_k : m ≤ k := by
    have h1 : 2 / ε < 4 / ε ^ 2 := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [div_lt_div_iff₀ hε hε2]
      nlinarith
    have h2 : m ≤ t := Nat.ceil_le.mpr (le_trans (le_of_lt h1) (Nat.le_ceil _))
    omega
  have hd_ge_R : 4 * (k : ℝ) / ε ^ 2 ≤ (d : ℝ) := by
    have h1 : (pathForestD0 ε : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    have h2 : 4 * (k : ℝ) / ε ^ 2 ≤ (Nat.ceil (4 * (k : ℝ) / ε ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (pathForestD0 ε : ℝ) = (Nat.ceil (4 * (k : ℝ) / ε ^ 2) : ℝ) + 1 := by
      simp [pathForestD0_def, k, t]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have h0 : 0 < 4 * (k : ℝ) / ε ^ 2 := by positivity
    linarith
  have hk_le_eps2d : (k : ℝ) ≤ (ε ^ 2 / 4) * (d : ℝ) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h1 : 4 * (k : ℝ) ≤ ε ^ 2 * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_right hd_ge_R (le_of_lt hε2)
      have hcancel : 4 * (k : ℝ) / ε ^ 2 * ε ^ 2 = 4 * (k : ℝ) := by field_simp
      linarith
    linarith
  have hmk_bound : ((m : ℝ) / (k : ℝ)) * (1 - ε) < ε / 2 - ε ^ 2 / 4 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk_pos]
    have h1 : (m : ℝ) * (1 - ε) < (2 / ε + 1) * (1 - ε) :=
      mul_lt_mul_of_pos_right hm_lt (by linarith)
    have h2 : (2 / ε + 1) * (1 - ε) = 2 / ε - 1 - ε := by field_simp; ring
    have h3 : 2 / ε - 1 = (ε / 2 - ε ^ 2 / 4) * (4 / ε ^ 2) := by field_simp; ring
    have h4 : 0 < ε / 2 - ε ^ 2 / 4 := by nlinarith
    have h5 : (ε / 2 - ε ^ 2 / 4) * (4 / ε ^ 2) < (ε / 2 - ε ^ 2 / 4) * (k : ℝ) :=
      mul_lt_mul_of_pos_left hk_gt h4
    linarith
  -- Select `m` shortest paths `idx : Fin m ↪ Fin k` with total length `L' ≤ (m / k) * L`.
  obtain ⟨idx, hidx_avg⟩ := exists_small_subset_fin hm_le_k (fun r ↦ pathLength (P r))
  set L' : ℕ := ∑ s : Fin m, pathLength (P (idx s))
  have hL'_le : (L' : ℝ) ≤ ((m : ℝ) / (k : ℝ)) * (L : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hcast : (k : ℝ) * (L' : ℝ) ≤ (m : ℝ) * (L : ℝ) := by
      have : k * L' ≤ m * L := by simpa [L', hPL] using hidx_avg
      exact_mod_cast this
    rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
    linarith
  have hbad_bound : (L' : ℝ) + (k : ℝ) < (ε / 2) * (d : ℝ) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by positivity
    have h1 : (L' : ℝ) ≤ ((m : ℝ) / (k : ℝ)) * ((1 - ε) * (d : ℝ)) :=
      le_trans hL'_le (mul_le_mul_of_nonneg_left (le_of_lt hdone) hm_nn)
    have h2 : ((m : ℝ) / (k : ℝ)) * (1 - ε) * (d : ℝ) < (ε / 2 - ε ^ 2 / 4) * (d : ℝ) :=
      mul_lt_mul_of_pos_right hmk_bound hd_pos
    linarith
  -- Endpoints `h s` of the `m` selected paths `P (idx s)`.
  let h : Fin m → V := fun s ↦ (P (idx s)).getLast (isRainbowPath_dir (hP.1 (idx s)).1).ne_nil
  have hh_last : ∀ s : Fin m, (P (idx s)).getLast? = some (h s) := fun s ↦
    List.getLast?_eq_some_getLast (isRainbowPath_dir (hP.1 (idx s)).1).ne_nil
  -- Key vertex, arc, and color sets.
  set V_init : Finset V := Finset.univ.image v
  set V_P : Finset V := Finset.univ.biUnion fun r : Fin k ↦ (P r).toFinset
  set V_P' : Finset V := Finset.univ.biUnion fun s : Fin m ↦ (P (idx s)).toFinset
  set Bad : Finset V := V_init ∪ V_P'
  set C_P : Finset α := Finset.univ.biUnion fun r : Fin k ↦ (pathColors c (P r)).toFinset
  set E_P : Finset (V × V) := Finset.univ.biUnion fun r : Fin k ↦ (pathArcs (P r)).toFinset
  set E_star : Finset (V × V) :=
    (Finset.univ.filter fun r : Fin k ↦ ∀ s : Fin m, idx s ≠ r).biUnion
      fun r ↦ (pathArcs (P r)).toFinset
  have hCP_card : #C_P = L := by rw [card_family_colors hP, hPL]
  have hEstar_sub : E_star ⊆ E_P := by
    intro e he
    simp only [E_star, E_P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at he ⊢
    rcases he with ⟨r, _, her⟩
    exact ⟨r, her⟩
  -- Size bound `#Bad ≤ k + L'`.
  have hBad_card : #Bad ≤ k + L' := by
    have hsub : Bad ⊆ V_init ∪ (Finset.univ.biUnion fun s : Fin m ↦ (P (idx s)).tail.toFinset) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxI | hxP'
      · exact Finset.mem_union_left _ hxI
      · simp only [V_P', Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at hxP'
        rcases hxP' with ⟨s, hxs⟩
        cases hEq : P (idx s) with
        | nil => exact absurd hEq (isRainbowPath_dir (hP.1 (idx s)).1).ne_nil
        | cons a tl =>
          have ha : a = v (idx s) := by
            have := (hP.1 (idx s)).2
            rw [hEq] at this
            simpa using this
          rw [hEq, List.mem_cons] at hxs
          rcases hxs with rfl | hxtl
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨idx s, Finset.mem_univ _, ha.symm⟩)
          · refine Finset.mem_union_right _ ?_
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
            exact ⟨s, by simpa [hEq] using hxtl⟩
    have hVinit_card : #V_init ≤ k := by
      calc
        #V_init ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_image_le
        _ = k := Finset.card_fin k
    have htail_card : #(Finset.univ.biUnion fun s : Fin m ↦ (P (idx s)).tail.toFinset) ≤ L' := by
      calc
        #(Finset.univ.biUnion fun s : Fin m ↦ (P (idx s)).tail.toFinset) ≤
            ∑ s : Fin m, #(P (idx s)).tail.toFinset := Finset.card_biUnion_le
        _ ≤ ∑ s : Fin m, pathLength (P (idx s)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          calc
            #(P (idx s)).tail.toFinset ≤ (P (idx s)).tail.length := List.toFinset_card_le _
            _ = pathLength (P (idx s)) := by simp [pathLength_def]
    calc
      #Bad ≤ #(V_init ∪ (Finset.univ.biUnion fun s : Fin m ↦ (P (idx s)).tail.toFinset)) :=
        Finset.card_le_card hsub
      _ ≤ #V_init + #(Finset.univ.biUnion fun s : Fin m ↦ (P (idx s)).tail.toFinset) :=
        Finset.card_union_le _ _
      _ ≤ k + L' := Nat.add_le_add hVinit_card htail_card
  -- Every vertex `w ∈ V_P \ Bad` has an incoming arc `(u, w) ∈ E_star`.
  have hin_Estar : ∀ w ∈ V_P \ Bad, ∃ u : V, (u, w) ∈ E_star := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwVP, hwBad⟩
    simp only [V_P, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at hwVP
    rcases hwVP with ⟨r, hwr⟩
    have hr_not_idx : ∀ s : Fin m, idx s ≠ r := by
      intro s hs
      apply hwBad
      refine Finset.mem_union_right _ ?_
      simp only [V_P', Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨s, hs.symm ▸ hwr⟩
    have hnot_head : (P r).head? ≠ some w := by
      intro hh
      rw [(hP.1 r).2, Option.some.injEq] at hh
      apply hwBad
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hh⟩)
    obtain ⟨u, hu⟩ := exists_arc_of_mem_not_head hwr hnot_head
    refine ⟨u, ?_⟩
    simp only [E_star, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    exact ⟨r, hr_not_idx, hu⟩
  -- Define the inductive hierarchy `E i`, `D i`, `C i`, `N s`, `E' s`.
  let D_of : Finset (V × V) → Finset α := fun S ↦ S.image fun e ↦ c e.1 e.2
  let C_of : Finset (V × V) → Set α := fun S ↦ (C_P : Set α)ᶜ ∪ (D_of S : Set α)
  let N_of : Finset (V × V) → Fin m → Finset V := fun S s ↦
    Finset.univ.filter fun w ↦ G.Adj (h s) w ∧ c (h s) w ∈ C_of S
  let E : ℕ → Finset (V × V) :=
    Nat.rec ∅ fun i Ei ↦
      if hi : i < m then
        Ei ∪ (E_star.filter fun e ↦ e.2 ∈ N_of Ei ⟨i, hi⟩ ∧ e.2 ∉ Bad)
      else
        Ei
  have hE_zero : E 0 = ∅ := rfl
  have hE_step : ∀ i, E (i + 1) =
      if hi : i < m then
        E i ∪ (E_star.filter fun e ↦ e.2 ∈ N_of (E i) ⟨i, hi⟩ ∧ e.2 ∉ Bad)
      else
        E i := fun _ ↦ rfl
  let D : ℕ → Finset α := fun i ↦ D_of (E i)
  let C : ℕ → Set α := fun i ↦ C_of (E i)
  let N : Fin m → Finset V := fun s ↦ N_of (E s.1) s
  let E' : Fin m → Finset (V × V) := fun s ↦ E_star.filter fun e ↦ e.2 ∈ N s ∧ e.2 ∉ Bad
  have hE_succ : ∀ s : Fin m, E (s.1 + 1) = E s.1 ∪ E' s := by
    intro s
    rw [hE_step s.1]
    split_ifs with hlt
    · rfl
    · exact (hlt s.isLt).elim
  have hE_sub_star : ∀ i, E i ⊆ E_star := by
    intro i
    induction i with
    | zero => rw [hE_zero]; exact Finset.empty_subset _
    | succ i ih =>
      rw [hE_step]
      split_ifs
      · exact Finset.union_subset ih (Finset.filter_subset _ _)
      · exact ih
  have hE_mono : ∀ {i j : ℕ}, i ≤ j → E i ⊆ E j := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | @step j _ ih =>
      rw [hE_step]
      split_ifs
      · exact Subset.trans ih Finset.subset_union_left
      · exact ih
  have hD_sub_CP : ∀ i, D i ⊆ C_P := by
    intro i a ha
    rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
    have heP : e ∈ E_P := hEstar_sub (hE_sub_star i he)
    simp only [E_P, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at heP
    rcases heP with ⟨r, her⟩
    simp only [C_P, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      pathColors_def, List.mem_map]
    exact ⟨r, e, her, rfl⟩
  -- Step 1: Show `∃ s₀ : Fin m, ¬ (N s₀ ⊆ V_P)` by counting `|D i|`.
  have hex_outside : ∃ s₀ : Fin m, ¬ (N s₀ ⊆ V_P) := by
    by_contra hall
    push Not at hall
    -- Lower bound on `#(N s)` from proper coloring and `outDegree_subdigraphColors_compl_ge`.
    have hN_card : ∀ s : Fin m, ε * (d : ℝ) + (#(D s.1) : ℝ) < (#(N s) : ℝ) := by
      intro s
      have hdeg_hs : d ≤ G.outDegree (h s) := hdeg_all (h s)
      have hsub_deg := outDegree_subdigraphColors_compl_ge hc (C_P \ D s.1) (h s)
      have hN_eq : #(N s) = (subdigraphColors G c ((C_P \ D s.1 : Finset α) : Set α)ᶜ).outDegree
          (h s) := by
        rw [Digraph.outDegree_eq_ncard, ← Set.ncard_coe_finset]
        congr 1
        ext w
        simp only [N, N_of, C_of, D, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
          true_and, Digraph.mem_outNeighborSet_iff, subdigraphColors_adj, Set.mem_compl_iff,
          Finset.mem_coe, Finset.mem_sdiff, Set.mem_union]
        tauto
      have hsdiff_card : #(C_P \ D s.1) = L - #(D s.1) := by
        rw [Finset.card_sdiff_of_subset (hD_sub_CP s.1), hCP_card]
      have hnat : d - (L - #(D s.1)) ≤ #(N s) := by
        rw [hN_eq, ← hsdiff_card]
        exact le_trans (Nat.sub_le_sub_right hdeg_hs _) hsub_deg
      have hD_le_L : #(D s.1) ≤ L := by
        rw [← hCP_card]
        exact Finset.card_le_card (hD_sub_CP s.1)
      have hL_le_d : L ≤ d := by
        have h1 : (L : ℝ) < (d : ℝ) := by nlinarith
        exact_mod_cast le_of_lt h1
      have hnat' : d + #(D s.1) ≤ #(N s) + L := by omega
      have hR : (d : ℝ) + (#(D s.1) : ℝ) ≤ (#(N s) : ℝ) + (L : ℝ) := by exact_mod_cast hnat'
      linarith
    -- Induction: `∀ i ≤ m, i * (ε / 2 * d) ≤ #(D i)`.
    have hD_grow : ∀ i ≤ m, (i : ℝ) * ((ε / 2) * (d : ℝ)) ≤ (#(D i) : ℝ) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ i ih =>
        intro hi
        have him : i < m := by omega
        let s : Fin m := ⟨i, him⟩
        have hprev := ih (by omega)
        have hNs := hN_card s
        -- Every `w ∈ N s \ Bad` is the second coordinate of some `e ∈ E' s`.
        have hsurj : N s \ Bad ⊆ (E' s).image Prod.snd := by
          intro w hw
          have hwVP : w ∈ V_P \ Bad :=
            Finset.mem_sdiff.mpr ⟨hall s (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
          obtain ⟨u, hu⟩ := hin_Estar w hwVP
          refine Finset.mem_image.mpr ⟨(u, w), ?_, rfl⟩
          simp only [E', Finset.mem_filter]
          exact ⟨hu, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
        have hE'_ge : #(N s) - #Bad ≤ #(E' s) := by
          calc
            #(N s) - #Bad ≤ #(N s \ Bad) := Finset.le_card_sdiff Bad (N s)
            _ ≤ #((E' s).image Prod.snd) := Finset.card_le_card hsurj
            _ ≤ #(E' s) := Finset.card_image_le
        have hD_eq_E : #(D (i + 1)) = #(E (i + 1)) := by
          apply Finset.card_image_of_injOn
          exact (color_injOn_family_arcs hP).mono (Finset.coe_subset.mpr
            (Subset.trans (hE_sub_star (i + 1)) hEstar_sub))
        have hE_ge_E' : #(E' s) ≤ #(E (i + 1)) := by
          have : E (i + 1) = E i ∪ E' s := hE_succ s
          rw [this]
          exact Finset.card_le_card Finset.subset_union_right
        have hD_ge_nat : #(N s) ≤ #(D (i + 1)) + #Bad := by omega
        have hD_ge_R : (#(N s) : ℝ) ≤ (#(D (i + 1)) : ℝ) + (#Bad : ℝ) := by
          exact_mod_cast hD_ge_nat
        have hBad_R : (#Bad : ℝ) ≤ (k : ℝ) + (L' : ℝ) := by exact_mod_cast hBad_card
        rw [Nat.cast_add, Nat.cast_one]
        linarith
    have hm_bound := hD_grow m le_rfl
    have hDm_le_L : (#(D m) : ℝ) ≤ (L : ℝ) := by
      rw [← hCP_card]
      exact Nat.cast_le.mpr (Finset.card_le_card (hD_sub_CP m))
    have hd_le_m : (d : ℝ) ≤ (m : ℝ) * ((ε / 2) * (d : ℝ)) := by
      have h1 : (2 / ε) * ((ε / 2) * (d : ℝ)) ≤ (m : ℝ) * ((ε / 2) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hm_ge (by positivity)
      have h2 : (2 / ε) * ((ε / 2) * (d : ℝ)) = (d : ℝ) := by field_simp
      linarith
    linarith [mul_pos hε hd_pos]
  -- Step 2: Pick `s₀` and `x ∈ N s₀ \ V_P`, and augment by strong induction on `b < m`.
  obtain ⟨s₀, hs₀⟩ := hex_outside
  rw [Finset.not_subset] at hs₀
  obtain ⟨x, hxN, hxVP⟩ := hs₀
  have hx_not_mem : ∀ r : Fin k, x ∉ P r := by
    intro r hxr
    apply hxVP
    simp only [V_P, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨r, hxr⟩
  have hx_adj : G.Adj (h s₀) x ∧ c (h s₀) x ∈ C s₀.1 := by
    simpa [N, N_of, C] using hxN
  -- Strong induction on `b : ℕ` for the augmentation invariant.
  have haug : ∀ b : ℕ, b < m →
      ∀ (F : Fin k → List V) (c_cur : α),
        (∀ r : Fin k, G.IsDirectedPath (F r) ∧ (F r).head? = some (v r)) →
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → List.Disjoint (F r₁) (F r₂)) →
        (∑ r : Fin k, pathLength (F r) = L + 1) →
        (∀ s : Fin m, s.1 < b → F (idx s) = P (idx s)) →
        (∀ e ∈ E b, ∃ r : Fin k, e ∈ pathArcs (F r)) →
        (∑ r : Fin k, (pathColors c (F r) : Multiset α) = C_P.val + {c_cur}) →
        c_cur ∈ C b →
        False := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hbm F c_cur hFpath hFvdisj hFlen hFpref hFedges hFcols hcur
      by_cases hcCP : c_cur ∈ C_P
      · -- `c_cur ∈ C_P` and `c_cur ∈ C b` forces `c_cur ∈ D b`.
        have hcDb : c_cur ∈ D b := by
          rcases hcur with hnot | hmem
          · exact absurd hcCP hnot
          · exact hmem
        have hexD : ∃ q : ℕ, c_cur ∈ D q := ⟨b, hcDb⟩
        let j : ℕ := Nat.find hexD
        have hj_mem : c_cur ∈ D j := Nat.find_spec hexD
        have hj_le : j ≤ b := Nat.find_min' hexD hcDb
        have hj_min : ∀ q < j, c_cur ∉ D q := fun q hq ↦ Nat.find_min hexD hq
        have hj_ne0 : j ≠ 0 := by
          intro h0
          rw [h0] at hj_mem
          simp only [D, D_of, hE_zero, Finset.image_empty] at hj_mem
          exact Finset.notMem_empty _ hj_mem
        let b' : ℕ := j - 1
        have hb'_lt_b : b' < b := by omega
        have hb'_lt_m : b' < m := by omega
        have hj_eq : j = b' + 1 := by omega
        let s' : Fin m := ⟨b', hb'_lt_m⟩
        have hc_not_Db' : c_cur ∉ D b' := hj_min b' (by omega)
        -- Extract `(u, w) ∈ E' s'` with `c u w = c_cur`.
        have hex_edge : ∃ e ∈ E' s', c e.1 e.2 = c_cur := by
          rw [hj_eq] at hj_mem
          rcases Finset.mem_image.mp hj_mem with ⟨e, he, hce⟩
          have he_split : e ∈ E b' ∪ E' s' := by
            rw [← hE_succ s']
            exact he
          rcases Finset.mem_union.mp he_split with he1 | he2
          · exact absurd (Finset.mem_image.mpr ⟨e, he1, hce⟩) hc_not_Db'
          · exact ⟨e, he2, hce⟩
        obtain ⟨⟨u, w⟩, huw_E', hcuw⟩ := hex_edge
        have huw_props : (u, w) ∈ E_star ∧ w ∈ N s' ∧ w ∉ Bad := by
          simpa [E'] using huw_E'
        have hw_adj : G.Adj (h s') w ∧ c (h s') w ∈ C b' := by
          simpa [N, N_of, C, s'] using huw_props.2.1
        have huw_Eb : (u, w) ∈ E b :=
          hE_mono (by omega : b' + 1 ≤ b) (by
            rw [hE_succ s']
            exact Finset.mem_union_right _ huw_E')
        obtain ⟨r₀, hr₀⟩ := hFedges (u, w) huw_Eb
        have hw_mem_Fr₀ : w ∈ F r₀ := (mem_pathArcs_mem hr₀).2
        -- Check `r₀ ≠ idx s'`, and in fact `r₀ ≠ idx s` for all `s < b`.
        have hr₀_ne_idx : ∀ s : Fin m, s.1 < b → r₀ ≠ idx s := by
          intro s hs hreq
          apply huw_props.2.2
          refine Finset.mem_union_right _ ?_
          simp only [V_P', Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
          exact ⟨s, by rwa [← hFpref s hs, ← hreq]⟩
        have hr₀_ne_s' : r₀ ≠ idx s' := hr₀_ne_idx s' hb'_lt_b
        -- Split `F r₀` at `(u, w)` into `pre` and `suf`.
        obtain ⟨pre, suf, hFr₀_eq, hpre_ne, hsuf_ne, hpre_last, hsuf_head, hFr₀_arcs⟩ :=
          split_at_arc hr₀
        -- Build the updated path family `F'`.
        let F' : Fin k → List V := fun r ↦
          if r = r₀ then pre
          else if r = idx s' then F (idx s') ++ suf
          else F r
        have hF'_r₀ : F' r₀ = pre := by simp [F']
        have hF'_s' : F' (idx s') = F (idx s') ++ suf := by
          simp [F', Ne.symm hr₀_ne_s']
        have hF'_other : ∀ r, r ≠ r₀ → r ≠ idx s' → F' r = F r := by
          intro r h1 h2
          simp [F', h1, h2]
        have hFs'_eq : F (idx s') = P (idx s') := hFpref s' hb'_lt_b
        have hFs'_last : (F (idx s')).getLast? = some (h s') := by
          rw [hFs'_eq]
          exact hh_last s'
        -- Verify invariant 1: `hF'path`.
        have hpre_sub : ∀ y ∈ pre, y ∈ F r₀ := fun y hy ↦ by
          rw [hFr₀_eq]; exact List.mem_append_left suf hy
        have hsuf_sub : ∀ y ∈ suf, y ∈ F r₀ := fun y hy ↦ by
          rw [hFr₀_eq]; exact List.mem_append_right pre hy
        have hpre_suf_disj : List.Disjoint pre suf := by
          have hnd := (hFpath r₀).1.nodup
          rw [hFr₀_eq, List.nodup_append] at hnd
          exact List.disjoint_iff_ne.mpr hnd.2.2
        have hF'path : ∀ r : Fin k, G.IsDirectedPath (F' r) ∧ (F' r).head? = some (v r) := by
          intro r
          by_cases h1 : r = r₀
          · rw [h1, hF'_r₀]
            refine ⟨isDirectedPath_of_append_left (hFr₀_eq ▸ (hFpath r₀).1) hpre_ne, ?_⟩
            have hhd := (hFpath r₀).2
            rw [hFr₀_eq, List.head?_append_of_ne_nil _ hpre_ne] at hhd
            exact hhd
          · by_cases h2 : r = idx s'
            · rw [h2, hF'_s']
              have hsuf_path : G.IsDirectedPath suf :=
                isDirectedPath_of_append_right (hFr₀_eq ▸ (hFpath r₀).1) hsuf_ne
              have hdisj_s'_suf : List.Disjoint (F (idx s')) suf := fun y hy₁ hy₂ ↦
                hFvdisj (idx s') r₀ (Ne.symm hr₀_ne_s') hy₁ (hsuf_sub y hy₂)
              refine ⟨isDirectedPath_append_of_adj (hFpath (idx s')).1 hsuf_path hFs'_last
                hsuf_head hw_adj.1 hdisj_s'_suf, ?_⟩
              rw [List.head?_append_of_ne_nil _ (hFpath (idx s')).1.ne_nil]
              exact (hFpath (idx s')).2
            · rw [hF'_other r h1 h2]
              exact hFpath r
        -- Verify invariant 2: `hF'vdisj`.
        have hF'vdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → List.Disjoint (F' r₁) (F' r₂) := by
          intro r₁ r₂ hne y hy₁ hy₂
          have hmem : ∀ r, y ∈ F' r →
              (r = r₀ ∧ y ∈ pre) ∨
              (r = idx s' ∧ (y ∈ F (idx s') ∨ y ∈ suf)) ∨
              (r ≠ r₀ ∧ r ≠ idx s' ∧ y ∈ F r) := by
            intro r hy
            by_cases h1 : r = r₀
            · exact Or.inl ⟨h1, by simpa [F', h1] using hy⟩
            · by_cases h2 : r = idx s'
              · rw [h2, hF'_s', List.mem_append] at hy
                exact Or.inr (Or.inl ⟨h2, hy⟩)
              · exact Or.inr (Or.inr ⟨h1, h2, by simpa [F', h1, h2] using hy⟩)
          rcases hmem r₁ hy₁ with ⟨hr1, hp1⟩ | ⟨hr1, hs1 | hsuf1⟩ | ⟨h1a, h1b, hf1⟩ <;>
          rcases hmem r₂ hy₂ with ⟨hr2, hp2⟩ | ⟨hr2, hs2 | hsuf2⟩ | ⟨h2a, h2b, hf2⟩
          · exact hne (hr1.trans hr2.symm)
          · exact hFvdisj r₀ (idx s') hr₀_ne_s' (hpre_sub y hp1) hs2
          · exact hpre_suf_disj hp1 hsuf2
          · exact hFvdisj r₀ r₂ (Ne.symm h2a) (hpre_sub y hp1) hf2
          · exact hFvdisj (idx s') r₀ (Ne.symm hr₀_ne_s') hs1 (hpre_sub y hp2)
          · exact hne (hr1.trans hr2.symm)
          · exact hne (hr1.trans hr2.symm)
          · exact hFvdisj (idx s') r₂ (Ne.symm h2b) hs1 hf2
          · exact hpre_suf_disj hp2 hsuf1
          · exact hne (hr1.trans hr2.symm)
          · exact hne (hr1.trans hr2.symm)
          · exact hFvdisj r₀ r₂ (Ne.symm h2a) (hsuf_sub y hsuf1) hf2
          · exact hFvdisj r₁ r₀ h1a hf1 (hpre_sub y hp2)
          · exact hFvdisj r₁ (idx s') h1b hf1 hs2
          · exact hFvdisj r₁ r₀ h1a hf1 (hsuf_sub y hsuf2)
          · exact hFvdisj r₁ r₂ hne hf1 hf2
        -- Verify invariant 3: `hF'len`.
        have hF'len : ∑ r : Fin k, pathLength (F' r) = L + 1 := by
          have hpair : pathLength (F' r₀) + pathLength (F' (idx s')) =
              pathLength (F r₀) + pathLength (F (idx s')) := by
            rw [hF'_r₀, hF'_s', pathLength_append_of_ne_nil (hFpath (idx s')).1.ne_nil hsuf_ne]
            have hlen_r₀ : pathLength (F r₀) = pathLength pre + pathLength suf + 1 := by
              rw [hFr₀_eq]
              exact pathLength_append_of_ne_nil hpre_ne hsuf_ne
            omega
          have hsum_eq : ∀ g : Fin k → ℕ,
              ∑ r : Fin k, g r = g r₀ + g (idx s') +
                ∑ r ∈ (Finset.univ.erase r₀).erase (idx s'), g r := by
            intro g
            rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r₀)]
            have hm' : idx s' ∈ Finset.univ.erase r₀ :=
              Finset.mem_erase.mpr ⟨Ne.symm hr₀_ne_s', Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ g hm', add_assoc]
          rw [hsum_eq (fun r ↦ pathLength (F' r)), hpair, ← hFlen,
            hsum_eq (fun r ↦ pathLength (F r))]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
          rw [hF'_other r hr.2 hr.1]
        -- Verify invariant 4: `hF'pref`.
        have hF'pref : ∀ s : Fin m, s.1 < b' → F' (idx s) = P (idx s) := by
          intro s hs
          have h1 : idx s ≠ r₀ := Ne.symm (hr₀_ne_idx s (by omega))
          have h2 : idx s ≠ idx s' := fun heq ↦ by
            have hval : s.1 = b' := congrArg Fin.val (idx.injective heq)
            omega
          rw [hF'_other (idx s) h1 h2]
          exact hFpref s (by omega)
        -- Verify invariant 5: `hF'edges`.
        have hF'edges : ∀ e ∈ E b', ∃ r : Fin k, e ∈ pathArcs (F' r) := by
          intro e he
          have he_ne : e ≠ (u, w) := by
            intro heq
            apply hc_not_Db'
            exact Finset.mem_image.mpr ⟨e, he, by simp [heq, hcuw]⟩
          have he_Eb : e ∈ E b := hE_mono (by omega : b' ≤ b) he
          obtain ⟨r, hr⟩ := hFedges e he_Eb
          by_cases h1 : r = r₀
          · rw [h1, hFr₀_arcs, List.mem_append, List.mem_cons] at hr
            rcases hr with hpre_e | heq | hsuf_e
            · exact ⟨r₀, by rwa [hF'_r₀]⟩
            · exact absurd heq he_ne
            · refine ⟨idx s', ?_⟩
              rw [hF'_s', pathArcs_append_of_getLast?_head? hFs'_last hsuf_head,
                List.mem_append, List.mem_cons]
              exact Or.inr (Or.inr hsuf_e)
          · by_cases h2 : r = idx s'
            · rw [h2] at hr
              refine ⟨idx s', ?_⟩
              rw [hF'_s', pathArcs_append_of_getLast?_head? hFs'_last hsuf_head,
                List.mem_append]
              exact Or.inl hr
            · exact ⟨r, by rwa [hF'_other r h1 h2]⟩
        -- Verify invariant 6: `hF'cols`.
        have hF'cols : ∑ r : Fin k, (pathColors c (F' r) : Multiset α) =
            C_P.val + {c (h s') w} := by
          have hcol_r₀ : (pathColors c (F r₀) : Multiset α) =
              (pathColors c pre : Multiset α) + (pathColors c suf : Multiset α) + {c_cur} := by
            have hlist : pathColors c (F r₀) =
                pathColors c pre ++ c_cur :: pathColors c suf := by
              simp [pathColors_def, hFr₀_arcs, hcuw]
            rw [hlist, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
          have hcol_s' : (pathColors c (F' (idx s')) : Multiset α) =
              (pathColors c (F (idx s')) : Multiset α) + (pathColors c suf : Multiset α) +
                {c (h s') w} := by
            rw [hF'_s', pathColors_append_of_getLast?_head? c hFs'_last hsuf_head,
              ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
          have hpair : (pathColors c (F' r₀) : Multiset α) +
              (pathColors c (F' (idx s')) : Multiset α) + {c_cur} =
              (pathColors c (F r₀) : Multiset α) +
              (pathColors c (F (idx s')) : Multiset α) + {c (h s') w} := by
            rw [hF'_r₀, hcol_r₀, hcol_s']
            ac_rfl
          have hsum_eq : ∀ g : Fin k → Multiset α,
              ∑ r : Fin k, g r = g r₀ + g (idx s') +
                ∑ r ∈ (Finset.univ.erase r₀).erase (idx s'), g r := by
            intro g
            rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r₀)]
            have hm' : idx s' ∈ Finset.univ.erase r₀ :=
              Finset.mem_erase.mpr ⟨Ne.symm hr₀_ne_s', Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ g hm', add_assoc]
          have hrest : ∑ r ∈ (Finset.univ.erase r₀).erase (idx s'),
              (pathColors c (F' r) : Multiset α) =
              ∑ r ∈ (Finset.univ.erase r₀).erase (idx s'),
              (pathColors c (F r) : Multiset α) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
            rw [hF'_other r hr.2 hr.1]
          have hboth : (∑ r : Fin k, (pathColors c (F' r) : Multiset α)) + {c_cur} =
              (C_P.val + {c (h s') w}) + {c_cur} := by
            calc
              (∑ r : Fin k, (pathColors c (F' r) : Multiset α)) + {c_cur} =
                  ((pathColors c (F' r₀) : Multiset α) +
                    (pathColors c (F' (idx s')) : Multiset α) + {c_cur}) +
                    ∑ r ∈ (Finset.univ.erase r₀).erase (idx s'),
                      (pathColors c (F' r) : Multiset α) := by
                rw [hsum_eq (fun r ↦ (pathColors c (F' r) : Multiset α))]
                ac_rfl
              _ = ((pathColors c (F r₀) : Multiset α) +
                    (pathColors c (F (idx s')) : Multiset α) + {c (h s') w}) +
                    ∑ r ∈ (Finset.univ.erase r₀).erase (idx s'),
                      (pathColors c (F r) : Multiset α) := by
                rw [hpair, hrest]
              _ = (∑ r : Fin k, (pathColors c (F r) : Multiset α)) + {c (h s') w} := by
                rw [hsum_eq (fun r ↦ (pathColors c (F r) : Multiset α))]
                ac_rfl
              _ = (C_P.val + {c (h s') w}) + {c_cur} := by
                rw [hFcols]
                ac_rfl
          exact add_right_cancel hboth
        -- Recurse to `b' < b`.
        exact ih b' hb'_lt_b hb'_lt_m F' (c (h s') w) hF'path hF'vdisj hF'len hF'pref
          hF'edges hF'cols hw_adj.2
      · -- Base termination: `c_cur ∉ C_P`, so `F` is a valid rainbow family of length `L + 1`.
        have hnd_sum : (∑ r : Fin k, (pathColors c (F r) : Multiset α)).Nodup := by
          rw [hFcols, Multiset.nodup_add]
          refine ⟨C_P.nodup, Multiset.nodup_singleton c_cur, ?_⟩
          rw [Multiset.disjoint_left]
          intro a ha1 ha2
          rw [Multiset.mem_singleton] at ha2
          subst ha2
          exact hcCP ha1
        obtain ⟨hnd_each, hcdisj⟩ := nodup_and_disjoint_of_sum_nodup hnd_sum
        have hF_valid : IsValidPathFamily G c v F :=
          ⟨fun r ↦ ⟨isRainbowPath_iff.mpr ⟨(hFpath r).1, hnd_each r⟩, (hFpath r).2⟩,
            hFvdisj, hcdisj⟩
        have hle := hL_max F hF_valid
        omega
  -- Instantiate the strong induction at `(s₀.1, F₀, c (h s₀) x)`.
  let F₀ : Fin k → List V := fun r ↦ if r = idx s₀ then P (idx s₀) ++ [x] else P r
  have hF₀_path : ∀ r : Fin k, G.IsDirectedPath (F₀ r) ∧ (F₀ r).head? = some (v r) := by
    intro r
    by_cases hr : r = idx s₀
    · rw [hr]
      simp only [F₀, ↓reduceIte]
      have hx_ne : List.Disjoint (P (idx s₀)) [x] := fun y hy₁ hy₂ ↦ by
        simp only [List.mem_singleton] at hy₂
        subst hy₂
        exact hx_not_mem (idx s₀) hy₁
      refine ⟨isDirectedPath_append_of_adj (isRainbowPath_dir (hP.1 (idx s₀)).1)
        (G.isDirectedPath_singleton x) (hh_last s₀) rfl hx_adj.1 hx_ne, ?_⟩
      rw [List.head?_append_of_ne_nil _ (isRainbowPath_dir (hP.1 (idx s₀)).1).ne_nil]
      exact (hP.1 (idx s₀)).2
    · simp only [F₀, hr, ↓reduceIte]
      exact ⟨isRainbowPath_dir (hP.1 r).1, (hP.1 r).2⟩
  have hF₀_vdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → List.Disjoint (F₀ r₁) (F₀ r₂) := by
    intro r₁ r₂ hne y hy₁ hy₂
    have hmem : ∀ r, y ∈ F₀ r → y ∈ P r ∨ (r = idx s₀ ∧ y = x) := by
      intro r hy
      by_cases hr : r = idx s₀
      · rw [hr] at hy
        simp only [F₀, ↓reduceIte, List.mem_append, List.mem_singleton] at hy
        exact hy.imp (fun h ↦ by rwa [hr]) fun h ↦ ⟨hr, h⟩
      · simp only [F₀, hr, ↓reduceIte] at hy
        exact Or.inl hy
    rcases hmem r₁ hy₁ with h1 | ⟨hr1, hyx1⟩ <;> rcases hmem r₂ hy₂ with h2 | ⟨hr2, hyx2⟩
    · exact hP.2.1 r₁ r₂ hne h1 h2
    · rw [hyx2] at h1
      exact hx_not_mem r₁ h1
    · rw [hyx1] at h2
      exact hx_not_mem r₂ h2
    · exact hne (hr1.trans hr2.symm)
  have hF₀_len : ∑ r : Fin k, pathLength (F₀ r) = L + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ pathLength (F₀ r)) (Finset.mem_univ (idx s₀))]
    have hrest : ∑ r ∈ Finset.univ.erase (idx s₀), pathLength (F₀ r) =
        ∑ r ∈ Finset.univ.erase (idx s₀), pathLength (P r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp [F₀, (Finset.mem_erase.mp hr).1]
    rw [hrest]
    simp only [F₀, ↓reduceIte, pathLength_concat (isRainbowPath_dir (hP.1 (idx s₀)).1).ne_nil x]
    have horig := Finset.add_sum_erase Finset.univ (fun r ↦ pathLength (P r))
      (Finset.mem_univ (idx s₀))
    omega
  have hF₀_pref : ∀ s : Fin m, s.1 < s₀.1 → F₀ (idx s) = P (idx s) := by
    intro s hs
    have hne : idx s ≠ idx s₀ := fun heq ↦ by
      have : s.1 = s₀.1 := congrArg Fin.val (idx.injective heq)
      omega
    simp [F₀, hne]
  have hF₀_edges : ∀ e ∈ E s₀.1, ∃ r : Fin k, e ∈ pathArcs (F₀ r) := by
    intro e he
    have heS : e ∈ E_star := hE_sub_star s₀.1 he
    simp only [E_star, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset] at heS
    rcases heS with ⟨r, hr_not, her⟩
    have hne : r ≠ idx s₀ := Ne.symm (hr_not s₀)
    exact ⟨r, by simpa [F₀, hne] using her⟩
  have hF₀_cols : ∑ r : Fin k, (pathColors c (F₀ r) : Multiset α) = C_P.val + {c (h s₀) x} := by
    rw [← sum_pathColors_eq_finset_val hP]
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (pathColors c (F₀ r) : Multiset α))
      (Finset.mem_univ (idx s₀))]
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (pathColors c (P r) : Multiset α))
      (Finset.mem_univ (idx s₀))]
    have hrest : ∑ r ∈ Finset.univ.erase (idx s₀), (pathColors c (F₀ r) : Multiset α) =
        ∑ r ∈ Finset.univ.erase (idx s₀), (pathColors c (P r) : Multiset α) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp [F₀, (Finset.mem_erase.mp hr).1]
    rw [hrest]
    simp only [F₀, ↓reduceIte, pathColors_append_singleton c (hh_last s₀) x]
    rw [← Multiset.coe_add, Multiset.coe_singleton]
    ac_rfl
  exact haug s₀.1 s₀.isLt F₀ (c (h s₀) x) hF₀_path hF₀_vdisj hF₀_len hF₀_pref hF₀_edges
    hF₀_cols hx_adj.2

end

end Papers.arxiv_2609_06706
