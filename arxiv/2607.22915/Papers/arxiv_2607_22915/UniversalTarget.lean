module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22915.ExtendedGraph

/-!
# The Universal Target Theorem (`Theorem: Critical Upper`)

This module formalizes the remaining steps of Section 3.1 of Alexander Clow, *MAD Phase Transitions
in the Oriented Chromatic Number* (`arXiv:2607.22915`):

1. **Bipartition of `exDigraph D d` into high-degree (`≥ 3 * d`) and degree-`2` vertices**:
   `ExHighVert`, `ExLowVert`, `exVertex_high_or_low`, and `exLowVertInHigh` / `exLowVertOutHigh`
   characterizing the unique high-degree in-neighbor and out-neighbor of each degree-`2` vertex.
2. **Common low-degree neighbor bound (`Lemma: The Fun Bit`, `paper.tex:531-614`)**:
   `the_fun_bit`, proving that in a smallest counterexample, every vertex `v` of degree `≥ 3 * d`
   with `k ≤ 3 * d - 1` neighbors in `A` shares a low-degree neighbor with at least
   `coeffD d * √n * 2 ^ (-k + (3 * d - 1))` distinct vertices `w ∈ A`.
3. **Universal target theorem (`Theorem: Critical Upper`, `paper.tex:323-327, 619-714`)**:
   `critical_upper`, proving by twin reduction on `B` and average-degree double counting via
   `Lemma: MAD` (`mad_lt_two_mul_of_isDegenerate`) that every orientation of a finite `d`-degenerate
   graph (`2 ≤ d`) admits a homomorphism to every `(d, |V|)`-critical target `T`.

## Main declarations

- `ExHighVert`, `ExLowVert`, `exLowVertInHigh`, `exLowVertOutHigh`
- `the_fun_bit`
- `critical_upper`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - `Lemma: The Fun Bit` (`paper.tex:531-614`): `the_fun_bit`.
  - `Theorem: Critical Upper` (`paper.tex:323-327, 619-714`): `critical_upper`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2607_22915

/-! ### 1. Partition of `exDigraph D d` into High-Degree and Degree-2 Vertices -/

section ExtendedPartition

variable {V : Type*}

/-- High-degree vertices of `exDigraph D d`: retained original vertices with
`3 * d ≤ D.totalDegree a.1` (corresponding to `A` in `paper.tex:533, 632`). -/
abbrev ExHighVert [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  {a : ExKeep D d // 3 * d ≤ Digraph.totalDegree D a.1}

/-- Low-degree vertices of `exDigraph D d`: vertices of total degree at most `2` in
`exDigraph D d` (corresponding to `B` in `paper.tex:533, 633`). -/
abbrev ExLowVert [Fintype V] (D : Digraph V) (d : ℕ) : Type _ :=
  {x : ExVertex D d // Digraph.totalDegree (exDigraph D d) x ≤ 2}

private lemma smallestCounterexample_sep_low {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) (u v : V)
    (hu : IsLowElimVertex D d u) (hadj : D.Adj u v ∨ D.Adj v u) :
    ¬ IsLowElimVertex D d v := by
  have hdeg := counter_low_neighbours hd hD (hadj.symm) hu.2
  rw [isLowElimVertex_def]
  omega

private lemma smallestCounterexample_no_oneway_low {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) (u : V) (hu : IsLowElimVertex D d u) :
    1 ≤ D.outDegree u ∧ 1 ≤ D.inDegree u :=
  counter_no_oneway hd hD u hu.2

/-- Every vertex of `exDigraph D d` for a smallest counterexample `D` is either a high-degree
vertex `Sum.inl a.1` (`a : ExHighVert D d`) or a degree-`2` vertex `b : ExLowVert D d`. -/
lemma exVertex_high_or_low {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) (x : ExVertex D d) :
    (∃ a : ExHighVert D d, x = Sum.inl a.1) ∨
      Digraph.totalDegree (exDigraph D d) x = 2 := by
  obtain ⟨_, hDG, _, _, _, _, _, _⟩ := hD.1
  have hsep := smallestCounterexample_sep_low hd hD
  cases x with
  | inl a =>
    by_cases hhigh : 3 * d ≤ Digraph.totalDegree D a.1
    · exact Or.inl ⟨⟨a, hhigh⟩, rfl⟩
    · right
      have ha_not_low := a.2
      simp only [isLowElimVertex_def, not_and_or, not_le] at ha_not_low
      have ha_le2 : Digraph.totalDegree D a.1 ≤ 2 := by omega
      have ha_ge2 : 2 ≤ Digraph.totalDegree D a.1 :=
        hD.two_le_totalDegree hd a.1 (by omega)
      have ha_eq2 : Digraph.totalDegree D a.1 = 2 := by omega
      have hno_low : ∀ u, (D.Adj a.1 u ∨ D.Adj u a.1) → ¬ IsLowElimVertex D d u := by
        intro u hadj hu
        have hdeg := counter_low_neighbours hd hD hadj hu.2
        omega
      rw [exDigraph_totalDegree_inl_eq_of_no_low_nb a hno_low, ha_eq2]
  | inr p =>
    exact Or.inr (exDigraph_totalDegree_inr hsep p)

/-- Every vertex `b : ExLowVert D d` in a smallest counterexample has a unique high-degree
in-neighbor `exLowVertInHigh` and a unique high-degree out-neighbor `exLowVertOutHigh` in
`exDigraph D d`. -/
lemma exLowVert_exists_unique_in_out {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) (b : ExLowVert D d) :
    ∃ (u w : ExHighVert D d),
      u ≠ w ∧
      (∀ x : ExVertex D d, (exDigraph D d).Adj x b.1 ↔ x = Sum.inl u.1) ∧
      (∀ y : ExVertex D d, (exDigraph D d).Adj b.1 y ↔ y = Sum.inl w.1) := by
  classical
  obtain ⟨_, hDG, _, _, _, _, _, _⟩ := hD.1
  have hsep := smallestCounterexample_sep_low hd hD
  cases hb : b.1 with
  | inl c =>
    have hc_not_low := c.2
    have hdeg_ex : Digraph.totalDegree (exDigraph D d) (Sum.inl c) ≤ 2 := hb ▸ b.2
    have hdeg_c_le : Digraph.totalDegree D c.1 ≤ 2 :=
      (exDigraph_totalDegree_inl_ge
        (smallestCounterexample_no_oneway_low hd hD) c).trans hdeg_ex
    obtain ⟨hout1, hin1⟩ := counter_no_oneway hd hD c.1 (by omega)
    have hdeg_c_eq2 : Digraph.totalDegree D c.1 = 2 := by
      rw [Digraph.totalDegree_def] at hdeg_c_le ⊢; omega
    have hout_eq1 : D.outDegree c.1 = 1 := by
      rw [Digraph.totalDegree_def] at hdeg_c_eq2; omega
    have hin_eq1 : D.inDegree c.1 = 1 := by
      rw [Digraph.totalDegree_def] at hdeg_c_eq2; omega
    rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one] at hin_eq1
    obtain ⟨u₀, hu₀_eq⟩ := hin_eq1
    have hu₀_adj : D.Adj u₀ c.1 := by
      have : u₀ ∈ Finset.univ.filter fun v ↦ D.Adj v c.1 := by rw [hu₀_eq]; simp
      exact (Finset.mem_filter.mp this).2
    rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout_eq1
    obtain ⟨w₀, hw₀_eq⟩ := hout_eq1
    have hw₀_adj : D.Adj c.1 w₀ := by
      have : w₀ ∈ Finset.univ.filter fun w ↦ D.Adj c.1 w := by rw [hw₀_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hu₀_high : 3 * d ≤ Digraph.totalDegree D u₀ := by
      have := counter_low_neighbours hd hD (Or.inl hu₀_adj)
        (by omega : Digraph.totalDegree D c.1 ≤ 3 * d - 1)
      omega
    have hw₀_high : 3 * d ≤ Digraph.totalDegree D w₀ := by
      have := counter_low_neighbours hd hD (Or.inr hw₀_adj)
        (by omega : Digraph.totalDegree D c.1 ≤ 3 * d - 1)
      omega
    let u : ExHighVert D d := ⟨⟨u₀, by simp [isLowElimVertex_def]; omega⟩, hu₀_high⟩
    let w : ExHighVert D d := ⟨⟨w₀, by simp [isLowElimVertex_def]; omega⟩, hw₀_high⟩
    have huw_ne : u ≠ w := by
      intro heq
      have hval : u₀ = w₀ := congrArg (fun z : ExHighVert D d ↦ z.1.1) heq
      exact hDG.isOriented.not_adj_symm hu₀_adj (hval ▸ hw₀_adj)
    refine ⟨u, w, huw_ne, fun x ↦ ?_, fun y ↦ ?_⟩
    · cases x with
      | inl a =>
        rw [exDigraph_adj_inl_inl]
        constructor
        · intro ha_adj
          have ha_mem : a.1 ∈ Finset.univ.filter fun v ↦ D.Adj v c.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_adj⟩
          rw [hu₀_eq, Finset.mem_singleton] at ha_mem
          exact congrArg Sum.inl (Subtype.ext ha_mem)
        · intro hx_eq
          have ha_eq : a.1 = u₀ := congrArg Subtype.val (Sum.inl.inj hx_eq)
          exact ha_eq ▸ hu₀_adj
      | inr p =>
        rw [exDigraph_adj_inr_inl]
        constructor
        · intro hc_eq
          have hadj : D.Adj p.1.1 c.1 := by rw [hc_eq]; exact p.2.2.2
          have hdeg_p := counter_low_neighbours (v := p.1.1) hd hD (Or.inr hadj) p.2.1.2
          have := hdeg_c_eq2
          omega
        · intro h; cases h
    · cases y with
      | inl a =>
        rw [exDigraph_adj_inl_inl]
        constructor
        · intro ha_adj
          have ha_mem : a.1 ∈ Finset.univ.filter fun z ↦ D.Adj c.1 z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_adj⟩
          rw [hw₀_eq, Finset.mem_singleton] at ha_mem
          exact congrArg Sum.inl (Subtype.ext ha_mem)
        · intro hy_eq
          have ha_eq : a.1 = w₀ := congrArg Subtype.val (Sum.inl.inj hy_eq)
          exact ha_eq ▸ hw₀_adj
      | inr p =>
        rw [exDigraph_adj_inl_inr]
        constructor
        · intro hc_eq
          have hadj : D.Adj c.1 p.1.1 := by rw [hc_eq]; exact p.2.2.1
          have hdeg_p := counter_low_neighbours (v := p.1.1) hd hD (Or.inl hadj) p.2.1.2
          have := hdeg_c_eq2
          omega
        · intro h; cases h
  | inr p =>
    have hu₀_high : 3 * d ≤ Digraph.totalDegree D p.1.2.1 := by
      have := counter_low_neighbours hd hD (Or.inl p.2.2.1) p.2.1.2
      omega
    have hw₀_high : 3 * d ≤ Digraph.totalDegree D p.1.2.2 := by
      have := counter_low_neighbours hd hD (Or.inr p.2.2.2) p.2.1.2
      omega
    let u : ExHighVert D d := ⟨⟨p.1.2.1, hsep p.1.1 p.1.2.1 p.2.1 (Or.inr p.2.2.1)⟩, hu₀_high⟩
    let w : ExHighVert D d := ⟨⟨p.1.2.2, hsep p.1.1 p.1.2.2 p.2.1 (Or.inl p.2.2.2)⟩, hw₀_high⟩
    have huw_ne : u ≠ w := by
      intro heq
      have hval : p.1.2.1 = p.1.2.2 := congrArg (fun z : ExHighVert D d ↦ z.1.1) heq
      exact hDG.isOriented.not_adj_symm p.2.2.1 (hval ▸ p.2.2.2)
    refine ⟨u, w, huw_ne, fun x ↦ ?_, fun y ↦ ?_⟩
    · cases x with
      | inl a =>
        rw [exDigraph_adj_inl_inr]
        exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h),
          fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
      | inr _ => simp
    · cases y with
      | inl a =>
        rw [exDigraph_adj_inr_inl]
        exact ⟨fun h ↦ congrArg Sum.inl (Subtype.ext h),
          fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
      | inr _ => simp

/-- Unique high-degree in-neighbor of `b : ExLowVert D d`. -/
@[expose] noncomputable def exLowVertInHigh {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) (b : ExLowVert D d) : ExHighVert D d :=
  (exLowVert_exists_unique_in_out hd hD b).choose

/-- Unique high-degree out-neighbor of `b : ExLowVert D d`. -/
@[expose] noncomputable def exLowVertOutHigh {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V]
    {D : Digraph V} (hD : IsSmallestCounterexample d D) (b : ExLowVert D d) : ExHighVert D d :=
  (exLowVert_exists_unique_in_out hd hD b).choose_spec.choose

lemma exLowVertInHigh_ne_outHigh {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) (b : ExLowVert D d) :
    exLowVertInHigh hd hD b ≠ exLowVertOutHigh hd hD b :=
  (exLowVert_exists_unique_in_out hd hD b).choose_spec.choose_spec.1

lemma exLowVert_adj_in_iff {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) (b : ExLowVert D d) (x : ExVertex D d) :
    (exDigraph D d).Adj x b.1 ↔ x = Sum.inl (exLowVertInHigh hd hD b).1 :=
  (exLowVert_exists_unique_in_out hd hD b).choose_spec.choose_spec.2.1 x

lemma exLowVert_adj_out_iff {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) (b : ExLowVert D d) (y : ExVertex D d) :
    (exDigraph D d).Adj b.1 y ↔ y = Sum.inl (exLowVertOutHigh hd hD b).1 :=
  (exLowVert_exists_unique_in_out hd hD b).choose_spec.choose_spec.2.2 y

end ExtendedPartition

/-! ### 2. Common Low-Degree Neighbor Bound (`Lemma: The Fun Bit`, `paper.tex:531-614`) -/

section TheFunBit

/-- **Lemma (`Lemma: The Fun Bit`, `paper.tex:531-614`)**: in a smallest counterexample `D` on `V`
(`2 ≤ d`), let `A = ExHighVert D d` be the set of vertices of degree `≥ 3 * d` in `exDigraph D d`
and `B = ExLowVert D d` be the set of vertices of degree `≤ 2`. For every `v ∈ A` having
`k ≤ 3 * d - 1` neighbors in `A`, there are at least `coeffD d * √|V| * 2 ^ (-k + (3 * d - 1))`
distinct vertices `w ∈ A` sharing a common neighbor `b ∈ B` with `v` in `exDigraph D d`. -/
theorem the_fun_bit {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsSmallestCounterexample d D) (v : ExHighVert D d)
    (hk_le : ({w : ExHighVert D d |
        (exDigraph D d).Adj (Sum.inl v.1) (Sum.inl w.1) ∨
        (exDigraph D d).Adj (Sum.inl w.1) (Sum.inl v.1)} : Set (ExHighVert D d)).ncard ≤
        3 * d - 1) :
    let k : ℕ := ({w : ExHighVert D d |
        (exDigraph D d).Adj (Sum.inl v.1) (Sum.inl w.1) ∨
        (exDigraph D d).Adj (Sum.inl w.1) (Sum.inl v.1)} : Set (ExHighVert D d)).ncard
    let W_shared : Set (ExHighVert D d) := {w : ExHighVert D d |
        w ≠ v ∧ ∃ b : ExLowVert D d,
          ((exDigraph D d).Adj (Sum.inl v.1) b.1 ∨ (exDigraph D d).Adj b.1 (Sum.inl v.1)) ∧
          ((exDigraph D d).Adj (Sum.inl w.1) b.1 ∨ (exDigraph D d).Adj b.1 (Sum.inl w.1))}
    coeffD d * Real.sqrt (Fintype.card V) *
        (2 : ℝ) ^ (-(k : ℤ) + ((3 * d - 1 : ℕ) : ℤ)) ≤
      (W_shared.ncard : ℝ) := by
  classical
  let : Fintype (ExHighVert D d) := Fintype.ofFinite _
  let : Fintype (ExLowVert D d) := Fintype.ofFinite _
  dsimp only
  set kFin : Finset (ExHighVert D d) := Finset.univ.filter fun w : ExHighVert D d ↦
    (exDigraph D d).Adj (Sum.inl v.1) (Sum.inl w.1) ∨
    (exDigraph D d).Adj (Sum.inl w.1) (Sum.inl v.1)
  have hk_eq : ({w : ExHighVert D d |
      (exDigraph D d).Adj (Sum.inl v.1) (Sum.inl w.1) ∨
      (exDigraph D d).Adj (Sum.inl w.1) (Sum.inl v.1)} : Set (ExHighVert D d)).ncard =
      #kFin := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp [kFin]
  set W_shared : Finset (ExHighVert D d) := Finset.univ.filter fun w : ExHighVert D d ↦
    w ≠ v ∧ ∃ b : ExLowVert D d,
      ((exDigraph D d).Adj (Sum.inl v.1) b.1 ∨ (exDigraph D d).Adj b.1 (Sum.inl v.1)) ∧
      ((exDigraph D d).Adj (Sum.inl w.1) b.1 ∨ (exDigraph D d).Adj b.1 (Sum.inl w.1))
  have hW_eq : ({w : ExHighVert D d |
      w ≠ v ∧ ∃ b : ExLowVert D d,
        ((exDigraph D d).Adj (Sum.inl v.1) b.1 ∨ (exDigraph D d).Adj b.1 (Sum.inl v.1)) ∧
        ((exDigraph D d).Adj (Sum.inl w.1) b.1 ∨ (exDigraph D d).Adj b.1 (Sum.inl w.1))} :
      Set (ExHighVert D d)).ncard = #W_shared := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext w; simp [W_shared]
  rw [hk_eq] at hk_le ⊢
  rw [hW_eq]
  set k : ℕ := #kFin
  have hk_bound : k ≤ 3 * d - 1 := hk_le
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hDG, hdegG, W, _, T, hT, hempty⟩ := hD.1
  have hn : 2 ≤ Fintype.card V := hD.two_le_card hd
  let ExG := (exDigraph D d).toSimpleGraphInclusive
  have hExDG : (exDigraph D d).IsOrientationOf ExG := exDigraph_isOrientationOf hDG.isOriented d
  have hdeg_v_ex : 3 * d ≤ Digraph.totalDegree (exDigraph D d) (Sum.inl v.1) :=
    v.2.trans (exDigraph_totalDegree_inl_ge
      (smallestCounterexample_no_oneway_low hd hD) v.1)
  have hex_b0 : ∃ b₀ : ExLowVert D d,
      (exDigraph D d).Adj (Sum.inl v.1) b₀.1 ∨ (exDigraph D d).Adj b₀.1 (Sum.inl v.1) := by
    by_contra hno_b
    push Not at hno_b
    have hsub : ExG.neighborFinset (Sum.inl v.1) ⊆
        kFin.image (fun w : ExHighVert D d ↦ (Sum.inl w.1 : ExVertex D d)) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      simp only [ExG, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hx
      have hadj_x : (exDigraph D d).Adj (Sum.inl v.1) x ∨ (exDigraph D d).Adj x (Sum.inl v.1) :=
        hx.2
      rcases exVertex_high_or_low hd hD x with ⟨w, rfl⟩ | hlow_x
      · refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_x⟩
      · rcases hadj_x with h1 | h2
        · exact False.elim ((hno_b ⟨x, hlow_x.le⟩).1 h1)
        · exact False.elim ((hno_b ⟨x, hlow_x.le⟩).2 h2)
    have hcard_nb : #(ExG.neighborFinset (Sum.inl v.1)) =
        Digraph.totalDegree (exDigraph D d) (Sum.inl v.1) := by
      rw [ExG.card_neighborFinset_eq_degree, ← digraphTotalDegree_eq_degree hExDG (Sum.inl v.1)]
      rfl
    have hle_k := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  obtain ⟨b₀, hb₀_adj⟩ := hex_b0
  have hex_z : ∃ z : V, Digraph.totalDegree D z ≤ 3 * d - 1 ∧
      (D.Adj v.1.1 z ∨ D.Adj z v.1.1) := by
    cases hb₀_val : b₀.1 with
    | inl c =>
      have hc_ex : Digraph.totalDegree (exDigraph D d) (Sum.inl c) ≤ 2 := hb₀_val ▸ b₀.2
      have hc_le : Digraph.totalDegree D c.1 ≤ 2 :=
        (exDigraph_totalDegree_inl_ge
          (smallestCounterexample_no_oneway_low hd hD) c).trans hc_ex
      rw [hb₀_val] at hb₀_adj
      exact ⟨c.1, by omega, hb₀_adj⟩
    | inr p =>
      rw [hb₀_val] at hb₀_adj
      rw [exDigraph_adj_inl_inr, exDigraph_adj_inr_inl] at hb₀_adj
      rcases hb₀_adj with hv_in | hv_out
      · exact ⟨p.1.1, p.2.1.2, Or.inl (hv_in ▸ p.2.2.1)⟩
      · exact ⟨p.1.1, p.2.1.2, Or.inr (hv_out ▸ p.2.2.2)⟩
  obtain ⟨z, hz_deg, hvz_adj⟩ := hex_z
  have hvz_ne : v.1.1 ≠ z := by
    rintro rfl
    rcases hvz_adj with h | h <;> exact hDG.isLoopless.not_adj_self v.1.1 h
  let H : Digraph V :=
    { Adj := fun x y ↦ D.Adj x y ∧ ¬ ((x = v.1.1 ∧ y = z) ∨ (x = z ∧ y = v.1.1)) }
  have hH_le : H ≤ D := fun _ _ h ↦ h.1
  have hHor : H.IsOriented := hDG.isOriented.anti hH_le
  have harc_lt : H.arcCount < D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
    refine Finset.card_lt_card ⟨fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, H] at hp ⊢
      exact hp.1
    · rw [Finset.not_subset]
      rcases hvz_adj with hvz | hzv
      · exact ⟨(v.1.1, z), by simp [hvz], by simp [H]⟩
      · exact ⟨(z, v.1.1), by simp [hzv], by simp [H]⟩
  obtain ⟨φH⟩ := hD.hom_of_lt_arcCount hDG hdegG hH_le harc_lt hT
  have hdegH_le_D : ∀ u : V, Digraph.totalDegree H u ≤ Digraph.totalDegree D u := by
    intro u
    rw [Digraph.totalDegree_def, Digraph.totalDegree_def,
      Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter,
      Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    have h1 : #(Finset.univ.filter fun w ↦ H.Adj u w) ≤
        #(Finset.univ.filter fun w ↦ D.Adj u w) :=
      Finset.card_le_card fun w hw ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
    have h2 : #(Finset.univ.filter fun w ↦ H.Adj w u) ≤
        #(Finset.univ.filter fun w ↦ D.Adj w u) :=
      Finset.card_le_card fun w hw ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
    omega
  have hdegH_eq_D : ∀ u : V, u ≠ v.1.1 → u ≠ z →
      Digraph.totalDegree H u = Digraph.totalDegree D u := by
    intro u huv huz
    have hout : H.outDegree u = D.outDegree u := by
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      congr 1; ext w; simp [H, huv, huz]
    have hin : H.inDegree u = D.inDegree u := by
      rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      congr 1; ext w; simp [H, huv, huz]
    rw [Digraph.totalDegree_def, Digraph.totalDegree_def, hout, hin]
  have hdegH_v_ge : Digraph.totalDegree D v.1.1 ≤ Digraph.totalDegree H v.1.1 + 1 := by
    rcases hvz_adj with hvz | hzv
    · have hout : D.outDegree v.1.1 ≤ H.outDegree v.1.1 + 1 := by
        rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
        have hsub : Finset.univ.filter (fun w ↦ D.Adj v.1.1 w) ⊆
            insert z (Finset.univ.filter fun w ↦ H.Adj v.1.1 w) := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, H] at hw ⊢
          exact if hwz : w = z then Or.inl hwz else Or.inr ⟨hw, by tauto⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hin : D.inDegree v.1.1 = H.inDegree v.1.1 := by
        rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
        refine ⟨fun hw ↦ ⟨hw, ?_⟩, fun hw ↦ hw.1⟩
        rintro (⟨_, h2⟩ | ⟨rfl, _⟩)
        · exact hvz_ne h2
        · exact hDG.isOriented.not_adj_symm hvz hw
      rw [Digraph.totalDegree_def, Digraph.totalDegree_def]; omega
    · have hout : D.outDegree v.1.1 = H.outDegree v.1.1 := by
        rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
        refine ⟨fun hw ↦ ⟨hw, ?_⟩, fun hw ↦ hw.1⟩
        rintro (⟨_, rfl⟩ | ⟨h2, _⟩)
        · exact hDG.isOriented.not_adj_symm hzv hw
        · exact hvz_ne h2
      have hin : D.inDegree v.1.1 ≤ H.inDegree v.1.1 + 1 := by
        rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        have hsub : Finset.univ.filter (fun w ↦ D.Adj w v.1.1) ⊆
            insert z (Finset.univ.filter fun w ↦ H.Adj w v.1.1) := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, H] at hw ⊢
          exact if hwz : w = z then Or.inl hwz else Or.inr ⟨hw, by tauto⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Digraph.totalDegree_def, Digraph.totalDegree_def]; omega
  have hdegH_z : Digraph.totalDegree H z + 1 = Digraph.totalDegree D z := by
    have hsum_out : H.outDegree z + (if D.Adj z v.1.1 then 1 else 0) = D.outDegree z := by
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      by_cases hzv : D.Adj z v.1.1
      · have heq : Finset.univ.filter (fun w ↦ D.Adj z w) =
            insert v.1.1 (Finset.univ.filter fun w ↦ H.Adj z w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, H]
          constructor
          · intro hzw
            by_cases hwv : w = v.1.1
            · exact Or.inl hwv
            · exact Or.inr ⟨hzw, by tauto⟩
          · rintro (rfl | ⟨hzw, _⟩)
            · exact hzv
            · exact hzw
        have hnot : v.1.1 ∉ Finset.univ.filter fun w ↦ H.Adj z w := by simp [H]
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp [hzv]
      · have heq : Finset.univ.filter (fun w ↦ H.Adj z w) =
            Finset.univ.filter fun w ↦ D.Adj z w := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
          refine ⟨fun h ↦ h.1, fun hzw ↦ ⟨hzw, ?_⟩⟩
          rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
          · exact hvz_ne.symm h1
          · exact hzv hzw
        rw [heq]
        simp [hzv]
    have hsum_in : H.inDegree z + (if D.Adj v.1.1 z then 1 else 0) = D.inDegree z := by
      rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      by_cases hvz : D.Adj v.1.1 z
      · have heq : Finset.univ.filter (fun w ↦ D.Adj w z) =
            insert v.1.1 (Finset.univ.filter fun w ↦ H.Adj w z) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, H]
          constructor
          · intro hwz
            by_cases hwv : w = v.1.1
            · exact Or.inl hwv
            · exact Or.inr ⟨hwz, by tauto⟩
          · rintro (rfl | ⟨hwz, _⟩)
            · exact hvz
            · exact hwz
        have hnot : v.1.1 ∉ Finset.univ.filter fun w ↦ H.Adj w z := by simp [H]
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp [hvz]
      · have heq : Finset.univ.filter (fun w ↦ H.Adj w z) =
            Finset.univ.filter fun w ↦ D.Adj w z := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H]
          refine ⟨fun h ↦ h.1, fun hwz ↦ ⟨hwz, ?_⟩⟩
          rintro (⟨rfl, _⟩ | ⟨_, h2⟩)
          · exact hvz hwz
          · exact hvz_ne.symm h2
        rw [heq]
        simp [hvz]
    have hsum_if : (if D.Adj z v.1.1 then 1 else 0) + (if D.Adj v.1.1 z then 1 else 0) = 1 := by
      rcases hvz_adj with hvz | hzv
      · have hnot : ¬ D.Adj z v.1.1 := fun h ↦ hDG.isOriented.not_adj_symm hvz h
        simp [hvz, hnot]
      · have hnot : ¬ D.Adj v.1.1 z := fun h ↦ hDG.isOriented.not_adj_symm hzv h
        simp [hzv, hnot]
    rw [Digraph.totalDegree_def, Digraph.totalDegree_def]
    omega
  have hH_indep : ∀ u w : V, Digraph.totalDegree H u ≤ 3 * d - 1 →
      Digraph.totalDegree H w ≤ 3 * d - 1 → ¬ H.Adj u w := by
    intro u w hu_le hw_le huw
    have hu_D : Digraph.totalDegree D u ≤ 3 * d - 1 := by
      by_cases huv : u = v.1.1
      · subst huv
        have h1 := counter_low_neighbours hd hD hvz_adj hz_deg
        omega
      · by_cases huz : u = z
        · exact huz ▸ hz_deg
        · rw [hdegH_eq_D u huv huz] at hu_le; exact hu_le
    have hw_D := counter_low_neighbours hd hD (Or.inr huw.1) hu_D
    have hw_H : 3 * d ≤ Digraph.totalDegree H w := by
      by_cases hwv : w = v.1.1
      · subst hwv; omega
      · by_cases hwz : w = z
        · subst hwz; omega
        · rw [hdegH_eq_D w hwv hwz]; omega
    omega
  have hT1 : IsComprehensive T (3 * d - 1) 1 := hT.isComprehensive_one hd (by omega)
  obtain ⟨φExH⟩ := (extendedEquiv hd hHor hT.1 hT1 hH_indep).mp ⟨φH⟩
  let S_rem : Finset (ExVertex D d) := Finset.univ.filter fun x : ExVertex D d ↦
    x ≠ Sum.inl v.1 ∧
      ¬ (Digraph.totalDegree (exDigraph D d) x ≤ 2 ∧
        ((exDigraph D d).Adj (Sum.inl v.1) x ∨ (exDigraph D d).Adj x (Sum.inl v.1)))
  have hnot_z_in_Srem : ∀ a : ExKeep D d, Sum.inl a ∈ S_rem → a.1 ≠ z := by
    intro a ha haz
    have ha_props := (Finset.mem_filter.mp ha).2
    apply ha_props.2
    have ha_le2 : Digraph.totalDegree D a.1 ≤ 2 := by
      have ha_D : Digraph.totalDegree D a.1 ≤ 3 * d - 1 := haz ▸ hz_deg
      have := a.2; simp only [isLowElimVertex_def, not_and_or, not_le] at this; omega
    have ha_ex_le2 : Digraph.totalDegree (exDigraph D d) (Sum.inl a) ≤ 2 := by
      have hno_low : ∀ u, (D.Adj a.1 u ∨ D.Adj u a.1) → ¬ IsLowElimVertex D d u := by
        intro u hadj hu
        have := counter_low_neighbours hd hD hadj hu.2; omega
      rw [exDigraph_totalDegree_inl_eq_of_no_low_nb a hno_low]; exact ha_le2
    refine ⟨ha_ex_le2, ?_⟩
    rcases haz ▸ hvz_adj with hva | hav
    · exact Or.inl hva
    · exact Or.inr hav
  have hmap_Srem : ∀ x : S_rem, ∃ y : ExVertex H d,
      (∀ a : ExKeep D d, x.1 = Sum.inl a →
        ∃ hlow : ¬ IsLowElimVertex H d a.1, y = Sum.inl ⟨a.1, hlow⟩) ∧
      (∀ p : ExSubdiv D d, x.1 = Sum.inr p →
        (p.1.1 = z ∧ Digraph.totalDegree D z = 3 →
          ∃ hlow : ¬ IsLowElimVertex H d z, y = Sum.inl ⟨z, hlow⟩) ∧
        (∀ hnot3 : ¬ (p.1.1 = z ∧ Digraph.totalDegree D z = 3),
          ∃ hpH : IsLowElimVertex H d p.1.1 ∧ H.Adj p.1.2.1 p.1.1 ∧ H.Adj p.1.1 p.1.2.2,
            y = Sum.inr ⟨p.1, hpH⟩)) := by
    intro x
    cases hx : x.1 with
    | inl a =>
      have hne_v : a.1 ≠ v.1.1 := fun h ↦
        (Finset.mem_filter.mp x.2).2.1 (hx ▸ congrArg Sum.inl (Subtype.ext h))
      have hne_z : a.1 ≠ z := hnot_z_in_Srem a (hx ▸ x.2)
      refine ⟨Sum.inl ⟨a.1, by rw [isLowElimVertex_def, hdegH_eq_D a.1 hne_v hne_z]; exact a.2⟩,
        fun a' ha' ↦ ?_, fun _ h ↦ nomatch h⟩
      obtain rfl : a' = a := Sum.inl.inj ha'.symm
      exact ⟨_, rfl⟩
    | inr p =>
      by_cases hcase : p.1.1 = z ∧ Digraph.totalDegree D z = 3
      · refine Exists.intro (Sum.inl ⟨z, by simp [isLowElimVertex_def]; omega⟩)
          ⟨(fun _ h ↦ nomatch h), fun p' hp' ↦ ?_⟩
        obtain rfl : p' = p := Sum.inr.inj hp'.symm
        exact ⟨fun _ ↦ ⟨_, rfl⟩, fun h ↦ False.elim (h hcase)⟩
      · have hp_ne_v : v.1.1 ≠ p.1.2.1 ∧ v.1.1 ≠ p.1.2.2 := by
          have hnot_nb := (Finset.mem_filter.mp (hx ▸ x.2)).2.2
          have hlow_p : Digraph.totalDegree (exDigraph D d) (Sum.inr p) ≤ 2 :=
            (exDigraph_totalDegree_inr (smallestCounterexample_sep_low hd hD) p).le
          refine ⟨fun h ↦ hnot_nb ⟨hlow_p, Or.inl h⟩, fun h ↦ hnot_nb ⟨hlow_p, Or.inr h⟩⟩
        have hH21 : H.Adj p.1.2.1 p.1.1 := ⟨p.2.2.1, fun h ↦ by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hp_ne_v.1 h1.symm
          · have hv_high := v.2
            have hp_low := p.2.1.2
            rw [h2] at hp_low
            omega⟩
        have hH12 : H.Adj p.1.1 p.1.2.2 := ⟨p.2.2.2, fun h ↦ by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · have hv_high := v.2
            have hp_low := p.2.1.2
            rw [h1] at hp_low
            omega
          · exact hp_ne_v.2 h2.symm⟩
        have hlowH : IsLowElimVertex H d p.1.1 := by
          refine ⟨?_, (hdegH_le_D p.1.1).trans p.2.1.2⟩
          by_cases hpz : p.1.1 = z
          · have hp3 : Digraph.totalDegree D z ≠ 3 := fun h3 ↦ hcase ⟨hpz, h3⟩
            have hp_ge3 := p.2.1.1
            rw [hpz] at hp_ge3 ⊢
            omega
          · have hpv : p.1.1 ≠ v.1.1 := by
              have := counter_low_neighbours hd hD hvz_adj hz_deg
              have := p.2.1.2
              intro h; rw [h] at this; omega
            rw [hdegH_eq_D p.1.1 hpv hpz]; exact p.2.1.1
        refine Exists.intro (Sum.inr ⟨p.1, hlowH, hH21, hH12⟩)
          ⟨(fun _ h ↦ nomatch h), fun p' hp' ↦ ?_⟩
        obtain rfl : p' = p := Sum.inr.inj hp'.symm
        exact ⟨fun h ↦ False.elim (hcase h), fun _ ↦ ⟨_, rfl⟩⟩
  let ι : S_rem → ExVertex H d := fun x ↦ (hmap_Srem x).choose
  have hι_hom : ∀ x y : S_rem, (exDigraph D d).Adj x.1 y.1 → (exDigraph H d).Adj (ι x) (ι y) := by
    intro x y hxy
    dsimp only [ι]
    generalize (hmap_Srem x).choose = x₀, (hmap_Srem x).choose_spec = hx_spec
    generalize (hmap_Srem y).choose = y₀, (hmap_Srem y).choose_spec = hy_spec
    rcases x with ⟨x_val, hxS⟩
    rcases y with ⟨y_val, hyS⟩
    cases x_val with
    | inl a =>
      obtain ⟨_, hιx⟩ := hx_spec.1 a rfl
      cases y_val with
      | inl b =>
        obtain ⟨_, hιy⟩ := hy_spec.1 b rfl
        rw [hιx, hιy]
        rw [exDigraph_adj_inl_inl] at hxy ⊢
        have ha_ne_v : a.1 ≠ v.1.1 := fun h ↦
          (Finset.mem_filter.mp hxS).2.1 (congrArg Sum.inl (Subtype.ext h))
        have hb_ne_v : b.1 ≠ v.1.1 := fun h ↦
          (Finset.mem_filter.mp hyS).2.1 (congrArg Sum.inl (Subtype.ext h))
        refine ⟨hxy, fun h ↦ ?_⟩
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_ne_v h1
        · exact hb_ne_v h2
      | inr p =>
        rw [exDigraph_adj_inl_inr] at hxy
        by_cases hcase : p.1.1 = z ∧ Digraph.totalDegree D z = 3
        · obtain ⟨_, hιy⟩ := (hy_spec.2 p rfl).1 hcase
          rw [hιx, hιy]
          rw [exDigraph_adj_inl_inl]
          have ha_ne_v : a.1 ≠ v.1.1 := fun h ↦
            (Finset.mem_filter.mp hxS).2.1 (congrArg Sum.inl (Subtype.ext h))
          refine ⟨hxy ▸ hcase.1 ▸ p.2.2.1, fun h ↦ ?_⟩
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha_ne_v h1
          · exact hvz_ne.symm h2
        · obtain ⟨_, hιy⟩ := (hy_spec.2 p rfl).2 hcase
          rw [hιx, hιy]
          exact hxy
    | inr p =>
      cases y_val with
      | inl b =>
        rw [exDigraph_adj_inr_inl] at hxy
        by_cases hcase : p.1.1 = z ∧ Digraph.totalDegree D z = 3
        · obtain ⟨_, hιx⟩ := (hx_spec.2 p rfl).1 hcase
          obtain ⟨_, hιy⟩ := hy_spec.1 b rfl
          rw [hιx, hιy]
          rw [exDigraph_adj_inl_inl]
          have hb_ne_v : b.1 ≠ v.1.1 := fun h ↦
            (Finset.mem_filter.mp hyS).2.1 (congrArg Sum.inl (Subtype.ext h))
          refine ⟨hxy ▸ hcase.1 ▸ p.2.2.2, fun h ↦ ?_⟩
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hvz_ne.symm h1
          · exact hb_ne_v h2
        · obtain ⟨_, hιx⟩ := (hx_spec.2 p rfl).2 hcase
          obtain ⟨_, hιy⟩ := hy_spec.1 b rfl
          rw [hιx, hιy]
          exact hxy
      | inr _ =>
        exact False.elim hxy
  let ψ₀ : S_rem → W := fun x ↦ φExH (ι x)
  have hψ₀_hom : ∀ x y : S_rem, (exDigraph D d).Adj x.1 y.1 → T.Adj (ψ₀ x) (ψ₀ y) :=
    fun x y hxy ↦ φExH.map_rel (hι_hom x y hxy)
  have hv_not_low_H : ¬ IsLowElimVertex H d v.1.1 := by
    have h1 := counter_low_neighbours hd hD hvz_adj hz_deg
    simp [isLowElimVertex_def]; omega
  let qv_ref : W := φExH (Sum.inl ⟨v.1.1, hv_not_low_H⟩)
  have hsep_v : ∀ x y : S_rem,
      (exDigraph D d).Adj x.1 (Sum.inl v.1) →
      (exDigraph D d).Adj (Sum.inl v.1) y.1 → ψ₀ x ≠ ψ₀ y := by
    intro x y hxv hvy heq
    have ht1 : T.Adj (ψ₀ x) qv_ref := by
      apply φExH.map_rel
      dsimp only [ι]
      generalize (hmap_Srem x).choose = x₀, (hmap_Srem x).choose_spec = hx_spec
      rcases x with ⟨x_val, hxS⟩
      cases x_val with
      | inl a =>
        obtain ⟨_, hιx⟩ := hx_spec.1 a rfl
        rw [hιx]
        rw [exDigraph_adj_inl_inl] at hxv ⊢
        have ha_ne_z : a.1 ≠ z := hnot_z_in_Srem a hxS
        exact ⟨hxv, by tauto⟩
      | inr p =>
        exact False.elim ((Finset.mem_filter.mp hxS).2.2
          ⟨(exDigraph_totalDegree_inr (smallestCounterexample_sep_low hd hD) p).le, Or.inr hxv⟩)
    have ht2 : T.Adj qv_ref (ψ₀ y) := by
      apply φExH.map_rel
      dsimp only [ι]
      generalize (hmap_Srem y).choose = y₀, (hmap_Srem y).choose_spec = hy_spec
      rcases y with ⟨y_val, hyS⟩
      cases y_val with
      | inl b =>
        obtain ⟨_, hιy⟩ := hy_spec.1 b rfl
        rw [hιy]
        rw [exDigraph_adj_inl_inl] at hvy ⊢
        have hb_ne_z : b.1 ≠ z := hnot_z_in_Srem b hyS
        exact ⟨hvy, by tauto⟩
      | inr p =>
        exact False.elim ((Finset.mem_filter.mp hyS).2.2
          ⟨(exDigraph_totalDegree_inr (smallestCounterexample_sep_low hd hD) p).le, Or.inl hvy⟩)
    rw [heq] at ht1
    exact hT.1.not_adj_symm ht1 ht2
  have hNSrem_le : ∀ [DecidablePred fun x ↦
        (exDigraph D d).Adj x (Sum.inl v.1) ∨ (exDigraph D d).Adj (Sum.inl v.1) x],
      #(S_rem.filter fun x ↦
        (exDigraph D d).Adj x (Sum.inl v.1) ∨ (exDigraph D d).Adj (Sum.inl v.1) x) ≤
        max 1 k := by
    intro _
    have hsub : S_rem.filter (fun x ↦
        (exDigraph D d).Adj x (Sum.inl v.1) ∨ (exDigraph D d).Adj (Sum.inl v.1) x) ⊆
        (Finset.univ.filter fun w : ExHighVert D d ↦
          (exDigraph D d).Adj (Sum.inl v.1) (Sum.inl w.1) ∨
          (exDigraph D d).Adj (Sum.inl w.1) (Sum.inl v.1)).image
        (fun w : ExHighVert D d ↦ (Sum.inl w.1 : ExVertex D d)) := by
      intro x hx
      obtain ⟨hxS, hadj_x⟩ := Finset.mem_filter.mp hx
      have hx_props := (Finset.mem_filter.mp hxS).2
      rcases exVertex_high_or_low hd hD x with ⟨w, rfl⟩ | hlow_x
      · refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact hadj_x.symm
      · exact False.elim (hx_props.2 ⟨hlow_x.le, hadj_x.symm⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_max_right 1 k))
  have hw_in_Srem : ∀ w : ExHighVert D d, w ≠ v → (Sum.inl w.1 : ExVertex D d) ∈ S_rem := by
    intro w hwv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro heq
      exact hwv (Subtype.ext (Sum.inl.inj heq))
    · rintro ⟨hlow_w, _⟩
      have hge := w.2.trans (exDigraph_totalDegree_inl_ge
        (smallestCounterexample_no_oneway_low hd hD) w.1)
      omega
  let F_forbid : Finset W := W_shared.attach.image fun w ↦
    ψ₀ ⟨Sum.inl w.1.1, hw_in_Srem w.1 (Finset.mem_filter.mp w.2).2.1⟩
  have hF_card_le : #F_forbid ≤ #W_shared :=
    Finset.card_image_le.trans (by simp)
  have hex_qv : ∃ qv : W, qv ∉ F_forbid ∧
      (∀ x : S_rem, (exDigraph D d).Adj (Sum.inl v.1) x.1 → T.Adj qv (ψ₀ x)) ∧
      (∀ x : S_rem, (exDigraph D d).Adj x.1 (Sum.inl v.1) → T.Adj (ψ₀ x) qv) := by
    by_cases hk0 : k = 0
    · have hno_Srem_nb : ∀ x : S_rem,
          ¬ ((exDigraph D d).Adj (Sum.inl v.1) x.1 ∨ (exDigraph D d).Adj x.1 (Sum.inl v.1)) := by
        intro x hadj
        by_cases hlow : Digraph.totalDegree (exDigraph D d) x.1 ≤ 2
        · exact (Finset.mem_filter.mp x.2).2.2 ⟨hlow, hadj⟩
        · rcases exVertex_high_or_low hd hD x.1 with ⟨w, hxw⟩ | hlow'
          · have hw_mem : w ∈ Finset.univ.filter fun w : ExHighVert D d ↦
                (exDigraph D d).Adj (Sum.inl v.1) (Sum.inl w.1) ∨
                (exDigraph D d).Adj (Sum.inl w.1) (Sum.inl v.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw ▸ hadj⟩
            have hk_pos : 0 < k := Finset.card_pos.mpr ⟨w, hw_mem⟩
            omega
          · omega
      have hcard_W_gt : #F_forbid < #(Finset.univ : Finset W) := by
        rw [Finset.card_univ]
        have hge := hT.2.card_ge hT.1
        let t₀ := Nat.ceil (coeffD d * Real.sqrt (Fintype.card V))
        have ht₀_ge : coeffD d * Real.sqrt (Fintype.card V) ≤ (t₀ : ℝ) := Nat.le_ceil _
        have hz_eq : -((0 : ℕ) : ℤ) + ((3 * d - 1 : ℕ) : ℤ) = ((3 * d - 1 : ℕ) : ℤ) := by simp
        have hlt0 : (#W_shared : ℝ) <
            coeffD d * Real.sqrt (Fintype.card V) * (2 : ℝ) ^ (3 * d - 1) := by
          have hlt' := hlt
          rw [hk0, hz_eq, zpow_natCast] at hlt'
          exact hlt'
        have hle_t₀ : coeffD d * Real.sqrt (Fintype.card V) * (2 : ℝ) ^ (3 * d - 1) ≤
            ((t₀ * 2 ^ (3 * d - 1) : ℕ) : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_right ht₀_ge (by positivity)
        have hW_lt_t₀ : #W_shared < t₀ * 2 ^ (3 * d - 1) :=
          Nat.cast_lt.mp (hlt0.trans_le hle_t₀)
        dsimp only [t₀] at hW_lt_t₀
        omega
      obtain ⟨qv, _, hqv_notF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_W_gt
      exact ⟨qv, hqv_notF,
        fun x hadj ↦ False.elim (hno_Srem_nb x (Or.inl hadj)),
        fun x hadj ↦ False.elim (hno_Srem_nb x (Or.inr hadj))⟩
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hT_comp_k : IsComprehensive T (max 1 k) (#W_shared + 1) := by
        let t₀ := Nat.ceil (coeffD d * Real.sqrt (Fintype.card V))
        have hmax_le : max 1 k ≤ 3 * d - 1 := max_le (by omega) hk_bound
        have hit := comp_step_iterate hT.1 (le_max_left 1 k) hmax_le hT.2
        refine hit.mono ?_
        have ht₀_ge : coeffD d * Real.sqrt (Fintype.card V) ≤ (t₀ : ℝ) := Nat.le_ceil _
        have hmaxk : max 1 k = k := max_eq_right hk1
        have hz_eq : -(k : ℤ) + ((3 * d - 1 : ℕ) : ℤ) = ((3 * d - 1 - k : ℕ) : ℤ) := by omega
        have hpow_bound :
            (coeffD d * Real.sqrt (Fintype.card V) *
              (2 : ℝ) ^ (-(k : ℤ) + ((3 * d - 1 : ℕ) : ℤ))) ≤
            ((t₀ * 2 ^ (3 * d - 1 - max 1 k) : ℕ) : ℝ) := by
          rw [hmaxk, hz_eq, zpow_natCast]
          push_cast
          exact mul_le_mul_of_nonneg_right ht₀_ge (by positivity)
        exact Nat.cast_lt.mp (hlt.trans_le hpow_bound)
      exact extend_hom_of_comprehensive_avoid hT.1 (le_max_left 1 k) hT_comp_k
        S_rem (Sum.inl v.1) ψ₀ hsep_v hNSrem_le F_forbid (Nat.lt_succ_of_le hF_card_le)
  obtain ⟨qv, hqv_notF, hqv_out, hqv_in⟩ := hex_qv
  let S₁ : Finset (ExVertex D d) := insert (Sum.inl v.1) S_rem
  let ψ₁ : S₁ → W := fun x ↦ if hx : x.1 = Sum.inl v.1 then qv else ψ₀ ⟨x.1,
    (Finset.mem_insert.mp x.2).resolve_left hx⟩
  have hψ₁_hom : ∀ x y : S₁, (exDigraph D d).Adj x.1 y.1 → T.Adj (ψ₁ x) (ψ₁ y) := by
    intro x y hxy
    by_cases hx : x.1 = Sum.inl v.1 <;> by_cases hy : y.1 = Sum.inl v.1
    · rw [hx, hy] at hxy
      exact False.elim (Digraph.IsOriented.not_adj_symm
        (exDigraph_isOriented hDG.isOriented d) hxy hxy)
    · have hyS : y.1 ∈ S_rem := (Finset.mem_insert.mp y.2).resolve_left hy
      simp only [ψ₁, hx, ↓reduceDIte, hy]
      exact hqv_out ⟨y.1, hyS⟩ (hx ▸ hxy)
    · have hxS : x.1 ∈ S_rem := (Finset.mem_insert.mp x.2).resolve_left hx
      simp only [ψ₁, hx, ↓reduceDIte, hy]
      exact hqv_in ⟨x.1, hxS⟩ (hy ▸ hxy)
    · have hxS : x.1 ∈ S_rem := (Finset.mem_insert.mp x.2).resolve_left hx
      have hyS : y.1 ∈ S_rem := (Finset.mem_insert.mp y.2).resolve_left hy
      simp only [ψ₁, hx, ↓reduceDIte, hy]
      exact hψ₀_hom ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ hxy
  have hT2 : IsComprehensive T 2 1 := by
    have hit := comp_step_iterate hT.1 (by decide : 1 ≤ 2) (by omega : 2 ≤ 3 * d - 1) hT.2
    have hceil_pos : 0 < Nat.ceil (coeffD d * Real.sqrt (Fintype.card V)) :=
      Nat.ceil_pos.mpr (mul_pos (coeffD_pos (by omega)) (Real.sqrt_pos.mpr (by positivity)))
    exact hit.mono (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hex_b : ∀ b : ExVertex D d, b ∉ S₁ → ∃ qb : W,
      (∀ y : S₁, (exDigraph D d).Adj b y.1 → T.Adj qb (ψ₁ y)) ∧
      (∀ x : S₁, (exDigraph D d).Adj x.1 b → T.Adj (ψ₁ x) qb) := by
    intro b hbS₁
    have hb_not_v : b ≠ Sum.inl v.1 := fun h ↦ hbS₁ (Finset.mem_insert.mpr (Or.inl h))
    have hb_not_Srem : b ∉ S_rem := fun h ↦ hbS₁ (Finset.mem_insert.mpr (Or.inr h))
    have hb_low : Digraph.totalDegree (exDigraph D d) b ≤ 2 ∧
        ((exDigraph D d).Adj (Sum.inl v.1) b ∨ (exDigraph D d).Adj b (Sum.inl v.1)) := by
      simp only [S_rem, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hb_not_Srem
      refine ⟨?_, ?_⟩
      · by_contra hgt
        exact hb_not_Srem hb_not_v (fun hle _ ↦ hgt hle)
      · by_contra hno
        exact hb_not_Srem hb_not_v (fun _ hadj ↦ hno hadj)
    let bLow : ExLowVert D d := ⟨b, hb_low.1⟩
    let uIn := exLowVertInHigh hd hD bLow
    let wOut := exLowVertOutHigh hd hD bLow
    have hsep_b : ∀ x y : S₁,
        (exDigraph D d).Adj x.1 b → (exDigraph D d).Adj b y.1 → ψ₁ x ≠ ψ₁ y := by
      intro x y hxb hby heq
      have hx_eq : x.1 = Sum.inl uIn.1 := (exLowVert_adj_in_iff hd hD bLow x.1).mp hxb
      have hy_eq : y.1 = Sum.inl wOut.1 := (exLowVert_adj_out_iff hd hD bLow y.1).mp hby
      have huw_ne : uIn ≠ wOut := exLowVertInHigh_ne_outHigh hd hD bLow
      rcases hb_low.2 with hvb | hbv
      · have hv_eq : Sum.inl v.1 = Sum.inl uIn.1 :=
          (exLowVert_adj_in_iff hd hD bLow (Sum.inl v.1)).mp hvb
        have hv_u : v = uIn := Subtype.ext (Sum.inl.inj hv_eq)
        have hw_ne_v : wOut ≠ v := fun h ↦ huw_ne (hv_u.symm.trans h.symm)
        have hw_shared : wOut ∈ W_shared := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hw_ne_v, bLow, Or.inl hvb, Or.inr ?_⟩
          exact (exLowVert_adj_out_iff hd hD bLow (Sum.inl wOut.1)).mpr rfl
        have hψx : ψ₁ x = qv := by simp [ψ₁, hx_eq, hv_u]
        have hψy_mem : ψ₁ y ∈ F_forbid := by
          have hy_not_v : y.1 ≠ Sum.inl v.1 := by
            rw [hy_eq]; intro h; exact hw_ne_v (Subtype.ext (Sum.inl.inj h))
          simp only [ψ₁, hy_not_v, ↓reduceDIte]
          refine Finset.mem_image.mpr ⟨⟨wOut, hw_shared⟩, Finset.mem_univ _, ?_⟩
          congr 1; exact Subtype.ext hy_eq.symm
        exact hqv_notF (hψx ▸ heq ▸ hψy_mem)
      · have hv_eq : Sum.inl v.1 = Sum.inl wOut.1 :=
          (exLowVert_adj_out_iff hd hD bLow (Sum.inl v.1)).mp hbv
        have hv_w : v = wOut := Subtype.ext (Sum.inl.inj hv_eq)
        have hu_ne_v : uIn ≠ v := fun h ↦ huw_ne (h.trans hv_w)
        have hu_shared : uIn ∈ W_shared := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hu_ne_v, bLow, Or.inr hbv, Or.inl ?_⟩
          exact (exLowVert_adj_in_iff hd hD bLow (Sum.inl uIn.1)).mpr rfl
        have hψy : ψ₁ y = qv := by simp [ψ₁, hy_eq, hv_w]
        have hψx_mem : ψ₁ x ∈ F_forbid := by
          have hx_not_v : x.1 ≠ Sum.inl v.1 := by
            rw [hx_eq]; intro h; exact hu_ne_v (Subtype.ext (Sum.inl.inj h))
          simp only [ψ₁, hx_not_v, ↓reduceDIte]
          refine Finset.mem_image.mpr ⟨⟨uIn, hu_shared⟩, Finset.mem_univ _, ?_⟩
          congr 1; exact Subtype.ext hx_eq.symm
        exact hqv_notF (hψy ▸ heq.symm ▸ hψx_mem)
    have hdeg_b_le : ∀ [DecidablePred fun x ↦ (exDigraph D d).Adj x b ∨ (exDigraph D d).Adj b x],
        #(S₁.filter fun x ↦ (exDigraph D d).Adj x b ∨ (exDigraph D d).Adj b x) ≤ 2 := by
      intro _
      have hsub : S₁.filter (fun x ↦ (exDigraph D d).Adj x b ∨ (exDigraph D d).Adj b x) ⊆
          {Sum.inl uIn.1, Sum.inl wOut.1} := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with hxb | hbx
        · exact Finset.mem_insert.mpr (Or.inl ((exLowVert_adj_in_iff hd hD bLow x).mp hxb))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            ((exLowVert_adj_out_iff hd hD bLow x).mp hbx)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    exact extend_hom_of_comprehensive hT.1
      (by decide : 1 ≤ 2) hT2 S₁ b ψ₁ hsep_b hdeg_b_le
  have hExHom : Nonempty ((exDigraph D d).Hom T) := by
    refine ⟨⟨fun x ↦ if hx : x ∈ S₁ then ψ₁ ⟨x, hx⟩ else (hex_b x hx).choose, ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
    · simp only [hx, hy, ↓reduceDIte]
      exact hψ₁_hom ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · simp only [hx, hy, ↓reduceDIte]
      exact (hex_b y hy).choose_spec.2 ⟨x, hx⟩ hxy
    · simp only [hx, hy, ↓reduceDIte]
      exact (hex_b x hx).choose_spec.1 ⟨y, hy⟩ hxy
    · exfalso
      have hx_not_v : x ≠ Sum.inl v.1 := fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h))
      have hx_not_Srem : x ∉ S_rem := fun h ↦ hx (Finset.mem_insert.mpr (Or.inr h))
      have hx_low : Digraph.totalDegree (exDigraph D d) x ≤ 2 := by
        simp only [S_rem, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx_not_Srem
        by_contra hnot
        exact hx_not_Srem hx_not_v fun hle _ ↦ hnot hle
      have hy_eq := (exLowVert_adj_out_iff hd hD ⟨x, hx_low⟩ y).mp hxy
      have hy_not_v : y ≠ Sum.inl v.1 := fun h ↦ hy (Finset.mem_insert.mpr (Or.inl h))
      have hy_not_Srem : y ∉ S_rem := fun h ↦ hy (Finset.mem_insert.mpr (Or.inr h))
      have hy_low : Digraph.totalDegree (exDigraph D d) y ≤ 2 := by
        simp only [S_rem, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hy_not_Srem
        by_contra hnot
        exact hy_not_Srem hy_not_v fun hle _ ↦ hnot hle
      have hge := (exLowVertOutHigh hd hD ⟨x, hx_low⟩).2.trans
        (exDigraph_totalDegree_inl_ge
          (smallestCounterexample_no_oneway_low hd hD) (exLowVertOutHigh hd hD ⟨x, hx_low⟩).1)
      rw [hy_eq] at hy_low
      omega
  have hD_indep : ∀ u w : V, Digraph.totalDegree D u ≤ 3 * d - 1 →
      Digraph.totalDegree D w ≤ 3 * d - 1 → ¬ D.Adj u w := by
    intro u w hu_le _ huw
    have := counter_low_neighbours hd hD (Or.inr huw) hu_le
    omega
  have hD_hom := (extendedEquiv hd hDG.isOriented hT.1 hT1 hD_indep).mpr hExHom
  exact hempty.false hD_hom.some

end TheFunBit

/-! ### 3. Universal Target Theorem (`Theorem: Critical Upper`, `paper.tex:323-327, 619-714`) -/

section CriticalUpper

/-- **Theorem (`Theorem: Critical Upper`, `paper.tex:323-327, 619-714`)**: let `2 ≤ d` and let `D`
be an orientation of a finite `d`-degenerate simple graph `G` on `V`. If `T` is a
`(3 * d - 1, coeffD d * √|V|)`-comprehensive oriented graph, then `D` admits an oriented
homomorphism to `T`. -/
theorem critical_upper {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} (hDG : D.IsOrientationOf G) (hdeg : G.IsSubgraphDegenerate d)
    {W : Type*} [Finite W] {T : Digraph W}
    (hT : IsCriticalTarget d (Fintype.card V) T) :
    Nonempty (D.Hom T) := by
  classical
  cases nonempty_fintype W
  by_contra hno
  rw [not_nonempty_iff] at hno
  have hce : IsCounterexample d D := isCounterexample_of_arbitrary_universe hDG hdeg hT hno
  obtain ⟨n, D₀, hD₀⟩ := exists_isSmallestCounterexample_of_isCounterexample hce
  let : Fintype (ExHighVert D₀ d) := Fintype.ofFinite _
  let : Fintype (ExLowVert D₀ d) := Fintype.ofFinite _
  have hn : 2 ≤ n := by simpa [Fintype.card_fin] using hD₀.two_le_card hd
  obtain ⟨G₀, hDG₀, hdegG₀, _, _, _, _, _⟩ := hD₀.1
  let A := ExHighVert D₀ d
  let B := ExLowVert D₀ d
  let TwinPairs : Finset (A × A) :=
    Finset.univ.image fun b : B ↦ (exLowVertInHigh hd hD₀ b, exLowVertOutHigh hd hD₀ b)
  let H : Digraph (A ⊕ TwinPairs) :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl a₁, Sum.inl a₂ => (exDigraph D₀ d).Adj (Sum.inl a₁.1) (Sum.inl a₂.1)
        | Sum.inl a, Sum.inr tw => a = tw.1.1
        | Sum.inr tw, Sum.inl a => a = tw.1.2
        | Sum.inr _, Sum.inr _ => False }
  have hex_witness : ∀ tw : TwinPairs, ∃ b : B,
      exLowVertInHigh hd hD₀ b = tw.1.1 ∧ exLowVertOutHigh hd hD₀ b = tw.1.2 := by
    intro tw
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp tw.2
    exact ⟨b, Prod.mk.inj hb⟩
  let embFun : A ⊕ TwinPairs → ExVertex D₀ d
    | Sum.inl a => Sum.inl a.1
    | Sum.inr tw => (hex_witness tw).choose.1
  let embH : H.Embedding (exDigraph D₀ d) :=
    ⟨⟨embFun, fun x₁ x₂ heq ↦ by
        cases x₁ with
        | inl a₁ =>
          cases x₂ with
          | inl a₂ =>
            change Sum.inl a₁.1 = Sum.inl a₂.1 at heq
            exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj heq))
          | inr tw₂ =>
            change Sum.inl a₁.1 = (hex_witness tw₂).choose.1 at heq
            have hlow := (hex_witness tw₂).choose.2
            have hhigh := a₁.2.trans (exDigraph_totalDegree_inl_ge
              (smallestCounterexample_no_oneway_low hd hD₀) a₁.1)
            rw [← heq] at hlow
            omega
        | inr tw₁ =>
          cases x₂ with
          | inl a₂ =>
            change (hex_witness tw₁).choose.1 = Sum.inl a₂.1 at heq
            have hlow := (hex_witness tw₁).choose.2
            have hhigh := a₂.2.trans (exDigraph_totalDegree_inl_ge
              (smallestCounterexample_no_oneway_low hd hD₀) a₂.1)
            rw [heq] at hlow
            omega
          | inr tw₂ =>
            change (hex_witness tw₁).choose.1 = (hex_witness tw₂).choose.1 at heq
            have hb_eq : (hex_witness tw₁).choose = (hex_witness tw₂).choose := Subtype.ext heq
            have h1 := (hex_witness tw₁).choose_spec
            have h2 := (hex_witness tw₂).choose_spec
            apply congrArg Sum.inr
            apply Subtype.ext
            apply Prod.ext
            · exact h1.1.symm.trans (hb_eq ▸ h2.1)
            · exact h1.2.symm.trans (hb_eq ▸ h2.2)⟩, by
      intro x₁ x₂
      change (exDigraph D₀ d).Adj (embFun x₁) (embFun x₂) ↔ H.Adj x₁ x₂
      cases x₁ with
      | inl a₁ =>
        cases x₂ with
        | inl a₂ => dsimp [H, embFun]; rfl
        | inr tw₂ =>
          dsimp [H, embFun]
          rw [exLowVert_adj_in_iff hd hD₀ (hex_witness tw₂).choose (Sum.inl a₁.1),
            (hex_witness tw₂).choose_spec.1]
          exact ⟨fun h ↦ Subtype.ext (Sum.inl.inj h),
            fun h ↦ congrArg (fun a : A ↦ (Sum.inl a.1 : ExVertex D₀ d)) h⟩
      | inr tw₁ =>
        cases x₂ with
        | inl a₂ =>
          dsimp [H, embFun]
          rw [exLowVert_adj_out_iff hd hD₀ (hex_witness tw₁).choose (Sum.inl a₂.1),
            (hex_witness tw₁).choose_spec.2]
          exact ⟨fun h ↦ Subtype.ext (Sum.inl.inj h),
            fun h ↦ congrArg (fun a : A ↦ (Sum.inl a.1 : ExVertex D₀ d)) h⟩
        | inr tw₂ =>
          dsimp [H, embFun]
          simp only [iff_false]
          intro hadj
          have hlow := (hex_witness tw₂).choose.2
          have hy_eq := (exLowVert_adj_out_iff hd hD₀ (hex_witness tw₁).choose
            (hex_witness tw₂).choose.1).mp hadj
          have hhigh := (exLowVertOutHigh hd hD₀ (hex_witness tw₁).choose).2.trans
            (exDigraph_totalDegree_inl_ge
              (smallestCounterexample_no_oneway_low hd hD₀)
              (exLowVertOutHigh hd hD₀ (hex_witness tw₁).choose).1)
          rw [hy_eq] at hlow
          omega⟩
  have hHor : H.IsOriented := fun x y hxy hyx ↦
    (exDigraph_isOriented hDG₀.isOriented d) (embH.map_rel_iff.mpr hxy) (embH.map_rel_iff.mpr hyx)
  let GH := H.toSimpleGraphInclusive
  have hHGH : H.IsOrientationOf GH := by
    rw [Digraph.isOrientationOf_iff]; exact ⟨hHor, rfl⟩
  let embGH : GH ↪g (exDigraph D₀ d).toSimpleGraphInclusive :=
    { toEmbedding := embH.toEmbedding
      map_rel_iff' := by
        intro x₁ x₂
        change (embH x₁ ≠ embH x₂ ∧
          ((exDigraph D₀ d).Adj (embH x₁) (embH x₂) ∨
            (exDigraph D₀ d).Adj (embH x₂) (embH x₁))) ↔
          (x₁ ≠ x₂ ∧ (H.Adj x₁ x₂ ∨ H.Adj x₂ x₁))
        simp only [embH.injective.ne_iff, embH.map_rel_iff] }
  have hdegGH : GH.IsSubgraphDegenerate d :=
    (exDigraph_isSubgraphDegenerate hDG₀ (by omega : 1 ≤ d) hdegG₀).of_embedding embGH
  have hA_nonempty : Nonempty A := by
    rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce] at hdegG₀
    have huniv0 : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨v₀, hv₀_deg⟩ := hdegG₀ Finset.univ huniv0
    have hv₀_le : Digraph.totalDegree D₀ v₀.1 ≤ 3 * d - 1 := by
      change digraphTotalDegree D₀ v₀.1 ≤ 3 * d - 1
      rw [digraphTotalDegree_eq_degree hDG₀ v₀.1]
      have hdeg_eq : G₀.degree v₀.1 =
          (G₀.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).degree v₀ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun x _ ↦ ⟨x, Finset.mem_univ x⟩) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) (fun y hy ↦ ⟨y.1, ?_, by ext; rfl⟩)
        · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
            Function.Embedding.coe_subtype] at hx ⊢
          exact hx
        · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
            Function.Embedding.coe_subtype] at hy ⊢
          exact hy
      have : G₀.degree v₀.1 ≤ d := hdeg_eq.le.trans hv₀_deg
      omega
    obtain ⟨hout0, _⟩ := counter_no_oneway hd hD₀ v₀.1 hv₀_le
    rw [Digraph.outDegree_eq_card_filter] at hout0
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp
      (by omega : 0 < #(Finset.univ.filter fun w ↦ D₀.Adj v₀.1 w))
    have hvu₀ : D₀.Adj v₀.1 u₀ := (Finset.mem_filter.mp hu₀).2
    have hu₀_high : 3 * d + 1 ≤ Digraph.totalDegree D₀ u₀ :=
      counter_low_neighbours hd hD₀ (Or.inr hvu₀) hv₀_le
    exact ⟨⟨⟨u₀, by simp [isLowElimVertex_def]; omega⟩, by dsimp only; omega⟩⟩
  have hN_pos : 1 ≤ Fintype.card A := Fintype.card_pos
  have hH_pos : 1 ≤ Fintype.card (A ⊕ TwinPairs) := by
    rw [Fintype.card_sum]; omega
  have hH_nonempty : Nonempty (A ⊕ TwinPairs) := Fintype.card_pos_iff.mp hH_pos
  have hmad_H : GH.maxAverageDegree < 2 * (d : ℝ) :=
    mad_lt_two_mul_of_isDegenerate (by omega : 1 ≤ d) hdegGH
  have hTwin_le : #TwinPairs ≤ Fintype.card A * (Fintype.card A - 1) := by
    have hsub : TwinPairs ⊆ Finset.univ.filter fun p : A × A ↦ p.1 ≠ p.2 := by
      intro p hp
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, exLowVertInHigh_ne_outHigh hd hD₀ b⟩
    have hcard_off : #(Finset.univ.filter fun p : A × A ↦ p.1 ≠ p.2) =
        Fintype.card A * (Fintype.card A - 1) := by
      have htot : #(Finset.univ.filter fun p : A × A ↦ p.1 ≠ p.2) +
          #(Finset.univ.filter fun p : A × A ↦ ¬ (p.1 ≠ p.2)) = Fintype.card (A × A) :=
        Finset.card_filter_add_card_filter_not _
      have hdiag : #(Finset.univ.filter fun p : A × A ↦ ¬ (p.1 ≠ p.2)) = Fintype.card A := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 = p₁.2 := Classical.not_not.mp (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = p₂.2 := Classical.not_not.mp (Finset.mem_filter.mp hp₂).2
          exact Prod.ext heq (h1.symm.trans (heq.trans h2))
        · intro a _
          exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
      rw [Fintype.card_prod, hdiag] at htot
      cases hN : Fintype.card A with
      | zero => omega
      | succ m =>
        rw [hN] at htot
        simp only [Nat.add_sub_cancel] at *
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
    exact (Finset.card_le_card hsub).trans hcard_off.le
  have hH_le_Nsq : Fintype.card (A ⊕ TwinPairs) ≤ (Fintype.card A) ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_coe]
    cases hN : Fintype.card A with
    | zero => omega
    | succ m =>
      rw [hN] at hTwin_le
      simp only [Nat.add_sub_cancel] at *
      have : (m + 1) + (m + 1) * m = (m + 1) ^ 2 := by ring
      omega
  have hsqrtH_le_N : Real.sqrt (Fintype.card (A ⊕ TwinPairs)) ≤ (Fintype.card A : ℝ) := by
    calc Real.sqrt (Fintype.card (A ⊕ TwinPairs))
        ≤ Real.sqrt (((Fintype.card A : ℝ) ^ 2)) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast hH_le_Nsq
      _ = (Fintype.card A : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hH_le_ex : Fintype.card (A ⊕ TwinPairs) ≤ Fintype.card (ExVertex D₀ d) :=
    Fintype.card_le_of_injective embH embH.injective
  have hH_le_n : (Fintype.card (A ⊕ TwinPairs) : ℝ) ≤
      (1 + 9 * (d : ℝ) ^ 2 / 4) * (n : ℝ) := by
    have h1 : (Fintype.card (A ⊕ TwinPairs) : ℝ) ≤ (Fintype.card (ExVertex D₀ d) : ℝ) :=
      Nat.cast_le.mpr hH_le_ex
    have h2 := exDigraph_card_le D₀ d
    simpa [Fintype.card_fin] using h1.trans h2
  let HA := GH.induce (Set.range (Sum.inl : A → A ⊕ TwinPairs))
  let eA : A ≃ Set.range (Sum.inl : A → A ⊕ TwinPairs) :=
    Equiv.ofInjective Sum.inl Sum.inl_injective
  let X : Finset A := Finset.univ.filter fun a : A ↦ 3 * d ≤ HA.degree (eA a)
  let Y : Finset A := Finset.univ.filter fun a : A ↦ ¬ (3 * d ≤ HA.degree (eA a))
  have hXY_card : #X + #Y = Fintype.card A :=
    Finset.card_filter_add_card_filter_not _
  have hHA_avg : HA.averageDegree < 2 * (d : ℝ) :=
    (HA.averageDegree_le_maxAverageDegree.trans (GH.maxAverageDegree_induce_le _)).trans_lt hmad_H
  have hsum_HA_lt : (∑ a : A, (HA.degree (eA a) : ℝ)) < 2 * (d : ℝ) * (Fintype.card A : ℝ) := by
    have hmul := HA.averageDegree_mul_card_eq_sum_degrees
    have hcard_eA : Fintype.card (Set.range (Sum.inl : A → A ⊕ TwinPairs)) = Fintype.card A :=
      (Fintype.card_congr eA).symm
    rw [hcard_eA] at hmul
    have hsum_eq : (∑ v : Set.range (Sum.inl : A → A ⊕ TwinPairs), (HA.degree v : ℝ)) =
        ∑ a : A, (HA.degree (eA a) : ℝ) := (Equiv.sum_comp eA _).symm
    rw [hsum_eq] at hmul
    have hN_real_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr hN_pos
    nlinarith
  have hX_sum_le : (3 * d * #X : ℝ) ≤ ∑ a : A, (HA.degree (eA a) : ℝ) := by
    have hnat : 3 * d * #X ≤ ∑ a : A, HA.degree (eA a) := by
      calc 3 * d * #X = ∑ _ ∈ X, 3 * d := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ X, HA.degree (eA a) :=
            Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : A, HA.degree (eA a) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h3X_lt_2N : 3 * (#X : ℝ) < 2 * (Fintype.card A : ℝ) := by nlinarith
  have hY_gt_sqrtH : (1 / 3 : ℝ) * Real.sqrt (Fintype.card (A ⊕ TwinPairs)) < (#Y : ℝ) := by
    have hXY_real : (#X : ℝ) + (#Y : ℝ) = (Fintype.card A : ℝ) := by exact_mod_cast hXY_card
    linarith
  have hdeg_Y : ∀ a ∈ Y, coeffD d * Real.sqrt (n : ℝ) ≤ (GH.degree (Sum.inl a) : ℝ) := by
    intro a haY
    have ha_lt : HA.degree (eA a) ≤ 3 * d - 1 := by
      have := (Finset.mem_filter.mp haY).2; omega
    have hdegHA_eq : HA.degree (eA a) =
        #(Finset.univ.filter fun w : A ↦
          (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
          (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ eA.symm y) (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ heq ↦ eA.symm.injective heq) (fun w hw ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hy
        have hadj : GH.Adj (Sum.inl a) (eA (eA.symm y)) := by
          simpa [HA, eA] using hy
        simp only [GH, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq] at hadj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hadj.2⟩
      · refine ⟨eA w, ?_, eA.symm_apply_apply w⟩
        rw [SimpleGraph.mem_neighborFinset]
        have hadj_ex := (Finset.mem_filter.mp hw).2
        have hne_w : (Sum.inl a : A ⊕ TwinPairs) ≠ Sum.inl w := by
          intro h
          have hw_eq : a = w := Sum.inl.inj h
          rcases hw_eq ▸ hadj_ex with h1 | h1 <;>
            exact Digraph.IsOriented.not_adj_symm (exDigraph_isOriented hDG₀.isOriented d) h1 h1
        exact ⟨hne_w, hadj_ex⟩
    have hk_le_a : ({w : A |
          (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
          (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1)} : Set A).ncard ≤ 3 * d - 1 := by
      have hcongr : ({w : A |
            (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
            (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1)} : Set A).ncard =
          HA.degree (eA a) := by
        have hset : ((Finset.univ.filter fun w : A ↦
            (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
            (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1) : Finset A) : Set A) =
            {w : A | (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
              (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1)} := by
          ext w; simp
        rw [← hset, Set.ncard_coe_finset, hdegHA_eq]
      omega
    have hfun := the_fun_bit hd hD₀ a hk_le_a
    dsimp only at hfun
    rw [Fintype.card_fin] at hfun
    set W_shared := Finset.univ.filter fun w : A ↦
      w ≠ a ∧ ∃ b : B,
        ((exDigraph D₀ d).Adj (Sum.inl a.1) b.1 ∨ (exDigraph D₀ d).Adj b.1 (Sum.inl a.1)) ∧
        ((exDigraph D₀ d).Adj (Sum.inl w.1) b.1 ∨ (exDigraph D₀ d).Adj b.1 (Sum.inl w.1))
    have hW_le_twins : #W_shared ≤ #(Finset.univ.filter fun tw : TwinPairs ↦
        GH.Adj (Sum.inl a) (Sum.inr tw)) := by
      have hw_tw : ∀ w : W_shared, ∃ tw : TwinPairs,
          GH.Adj (Sum.inl a) (Sum.inr tw) ∧
          (if tw.1.1 = a then tw.1.2 else tw.1.1) = w.1 := by
        intro w
        obtain ⟨hw_ne, b, hadj_a, hadj_w⟩ := (Finset.mem_filter.mp w.2).2
        let tw : TwinPairs :=
          ⟨(exLowVertInHigh hd hD₀ b, exLowVertOutHigh hd hD₀ b),
            Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
        have ha_cases : a = tw.1.1 ∨ a = tw.1.2 := by
          rcases hadj_a with hab | hba
          · left; dsimp only [tw]
            exact Subtype.ext (Sum.inl.inj
              ((exLowVert_adj_in_iff hd hD₀ b (Sum.inl a.1)).mp hab))
          · right; dsimp only [tw]
            exact Subtype.ext (Sum.inl.inj
              ((exLowVert_adj_out_iff hd hD₀ b (Sum.inl a.1)).mp hba))
        have hw_cases : w.1 = tw.1.1 ∨ w.1 = tw.1.2 := by
          rcases hadj_w with hwb | hbw
          · left; dsimp only [tw]
            exact Subtype.ext (Sum.inl.inj
              ((exLowVert_adj_in_iff hd hD₀ b (Sum.inl w.1.1)).mp hwb))
          · right; dsimp only [tw]
            exact Subtype.ext (Sum.inl.inj
              ((exLowVert_adj_out_iff hd hD₀ b (Sum.inl w.1.1)).mp hbw))
        refine ⟨tw, ?_, ?_⟩
        · simp only [GH, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq]
          refine ⟨by simp, ?_⟩
          rcases ha_cases with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rcases ha_cases with ha1 | ha2
          · simp only [ha1, ↓reduceIte]
            rcases hw_cases with hw1 | hw2
            · exact False.elim (hw_ne (hw1.trans ha1.symm))
            · exact hw2.symm
          · have hne1 : tw.1.1 ≠ a := ha2 ▸ exLowVertInHigh_ne_outHigh hd hD₀ b
            simp only [hne1, ↓reduceIte]
            rcases hw_cases with hw1 | hw2
            · exact hw1.symm
            · exact False.elim (hw_ne (hw2.trans ha2.symm))
      rw [← Finset.card_attach (s := W_shared)]
      refine Finset.card_le_card_of_injOn (fun w : W_shared ↦ (hw_tw w).choose)
        (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw_tw w).choose_spec.1⟩)
        (fun w₁ _ w₂ _ heq ↦ ?_)
      dsimp only at heq
      have h1 := (hw_tw w₁).choose_spec.2
      have h2 := (hw_tw w₂).choose_spec.2
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have htw_le_deg : #(Finset.univ.filter fun tw : TwinPairs ↦
        GH.Adj (Sum.inl a) (Sum.inr tw)) ≤ GH.degree (Sum.inl a) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun tw ↦ (Sum.inr tw : A ⊕ TwinPairs))
        (fun tw htw ↦
          (SimpleGraph.mem_neighborFinset GH (Sum.inl a) (Sum.inr tw)).mpr
            (Finset.mem_filter.mp htw).2)
        (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hW_le_deg_real : (#W_shared : ℝ) ≤ (GH.degree (Sum.inl a) : ℝ) :=
      Nat.cast_le.mpr (hW_le_twins.trans htw_le_deg)
    set k_a := #(Finset.univ.filter fun w : A ↦
      (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
      (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1))
    have hk_a_le : k_a ≤ 3 * d - 1 := by
      have hcongr : k_a = HA.degree (eA a) := by
        dsimp only [k_a]
        rw [hdegHA_eq]
      omega
    have hexp_nonneg : (0 : ℤ) ≤ -(k_a : ℤ) + ((3 * d - 1 : ℕ) : ℤ) := by omega
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(k_a : ℤ) + ((3 * d - 1 : ℕ) : ℤ)) :=
      one_le_zpow₀ (by norm_num) hexp_nonneg
    have hcoeff_nonneg : 0 ≤ coeffD d * Real.sqrt (n : ℝ) := by
      have := coeffD_nonneg d; positivity
    have hk_ncard_eq : ({w : A |
          (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
          (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1)} : Set A).ncard = k_a := by
      have hset : ((Finset.univ.filter fun w : A ↦
          (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
          (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1) : Finset A) : Set A) =
          {w : A | (exDigraph D₀ d).Adj (Sum.inl a.1) (Sum.inl w.1) ∨
            (exDigraph D₀ d).Adj (Sum.inl w.1) (Sum.inl a.1)} := by
        ext w; simp
      rw [← hset, Set.ncard_coe_finset]
    have hW_ncard_eq : ({w : A | w ≠ a ∧ ∃ b : B,
          ((exDigraph D₀ d).Adj (Sum.inl a.1) b.1 ∨ (exDigraph D₀ d).Adj b.1 (Sum.inl a.1)) ∧
          ((exDigraph D₀ d).Adj (Sum.inl w.1) b.1 ∨ (exDigraph D₀ d).Adj b.1 (Sum.inl w.1))} :
          Set A).ncard = #W_shared := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext w; simp [W_shared]
    have hfun' : coeffD d * Real.sqrt (n : ℝ) *
        (2 : ℝ) ^ (-(k_a : ℤ) + ((3 * d - 1 : ℕ) : ℤ)) ≤ (#W_shared : ℝ) := by
      rwa [hk_ncard_eq, hW_ncard_eq] at hfun
    calc coeffD d * Real.sqrt (n : ℝ)
        = coeffD d * Real.sqrt (n : ℝ) * 1 := by ring
      _ ≤ coeffD d * Real.sqrt (n : ℝ) *
            (2 : ℝ) ^ (-(k_a : ℤ) + ((3 * d - 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow_ge1 hcoeff_nonneg
      _ ≤ (#W_shared : ℝ) := hfun'
      _ ≤ (GH.degree (Sum.inl a) : ℝ) := hW_le_deg_real
  have hsum_GH_lt : (∑ x : A ⊕ TwinPairs, (GH.degree x : ℝ)) <
      2 * (d : ℝ) * (Fintype.card (A ⊕ TwinPairs) : ℝ) := by
    have hmul := GH.averageDegree_mul_card_eq_sum_degrees
    have hGH_avg : GH.averageDegree < 2 * (d : ℝ) :=
      GH.averageDegree_le_maxAverageDegree.trans_lt hmad_H
    have hH_real_pos : (0 : ℝ) < (Fintype.card (A ⊕ TwinPairs) : ℝ) := Nat.cast_pos.mpr hH_pos
    nlinarith
  have hsum_Y_le : (#Y : ℝ) * (coeffD d * Real.sqrt (n : ℝ)) ≤
      ∑ x : A ⊕ TwinPairs, (GH.degree x : ℝ) := by
    calc (#Y : ℝ) * (coeffD d * Real.sqrt (n : ℝ))
        = ∑ _ ∈ Y, coeffD d * Real.sqrt (n : ℝ) := by simp [Finset.sum_const]
      _ ≤ ∑ a ∈ Y, (GH.degree (Sum.inl a) : ℝ) := Finset.sum_le_sum hdeg_Y
      _ = ∑ a ∈ Y.map Function.Embedding.inl, (GH.degree a : ℝ) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ x : A ⊕ TwinPairs, (GH.degree x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hc_pos : 0 < coeffD d * Real.sqrt (n : ℝ) := by
    have := coeffD_pos (by omega : 1 ≤ d)
    have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hprod_lt : (1 / 3 : ℝ) * Real.sqrt (Fintype.card (A ⊕ TwinPairs)) *
      (coeffD d * Real.sqrt (n : ℝ)) < 2 * (d : ℝ) * (Fintype.card (A ⊕ TwinPairs) : ℝ) := by
    have h1 : (1 / 3 : ℝ) * Real.sqrt (Fintype.card (A ⊕ TwinPairs)) *
        (coeffD d * Real.sqrt (n : ℝ)) < (#Y : ℝ) * (coeffD d * Real.sqrt (n : ℝ)) :=
      mul_lt_mul_of_pos_right hY_gt_sqrtH hc_pos
    linarith
  have hrad_pos : (0 : ℝ) < 1 + 9 * (d : ℝ) ^ 2 / 4 := by positivity
  have hsqrt_rad_pos : 0 < Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) := Real.sqrt_pos.mpr hrad_pos
  have hlower_eq : (1 / 3 : ℝ) * Real.sqrt (Fintype.card (A ⊕ TwinPairs)) *
      (coeffD d * Real.sqrt (n : ℝ)) =
      2 * (d : ℝ) * (Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) *
        (Real.sqrt (Fintype.card (A ⊕ TwinPairs)) * Real.sqrt (n : ℝ))) := by
    rw [coeffD_def]
    ring
  have hsqrt_prod_ge : (Fintype.card (A ⊕ TwinPairs) : ℝ) ≤
      Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) *
        (Real.sqrt (Fintype.card (A ⊕ TwinPairs)) * Real.sqrt (n : ℝ)) := by
    have hsq : ((Fintype.card (A ⊕ TwinPairs) : ℝ)) ^ 2 ≤
        (Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) *
          (Real.sqrt (Fintype.card (A ⊕ TwinPairs)) * Real.sqrt (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith
    have hY_nonneg : (0 : ℝ) ≤ Real.sqrt (1 + 9 * (d : ℝ) ^ 2 / 4) *
        (Real.sqrt (Fintype.card (A ⊕ TwinPairs)) * Real.sqrt (n : ℝ)) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (A ⊕ TwinPairs))]
  rw [hlower_eq] at hprod_lt
  nlinarith

end CriticalUpper

end Papers.arxiv_2607_22915
