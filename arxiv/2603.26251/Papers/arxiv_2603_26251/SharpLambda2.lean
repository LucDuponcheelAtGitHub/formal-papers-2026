module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yizhe Ji, Xiaopan Lian, Kun
   Yang, "Effect of edge-stretching on Steklov eigenvalues and sharp Steklov eigenvalue bounds
   on leaf--boundary trees", arXiv:2603.26251v1, https://arxiv.org/abs/2603.26251. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.GeneralizedComplete
public import PaperLib.Combinatorics.SpectralGraph.Steklov
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import Papers.arxiv_2603_26251.DirichletToNeumann
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Sharp Upper Bound on `λ_2` and Star Characterization for Leaf--Boundary Trees

This module formalizes Section 2.4 (Lemma 2.9, Lemma 2.10, Lemma 2.11) and Theorem 1.4
(`final2.tex:233-241, 555-658`) of `arXiv:2603.26251v1`.

## Main declarations

- `Papers.arxiv_2603_26251.cutEdgeCount`, `edgeDirichletEnergy_ite_mem`,
  `steklovEigenvalue_two_le_cut`: cut-based upper bound for `λ_2(G, δΩ)`.
- `Papers.arxiv_2603_26251.bridgeBranchBoundaryCard`, `exists_boundaryCentroid`,
  `exists_leafCentroid`, `exists_leafCentroid_component`, `exists_interior_leafCentroid`:
  weighted centroid for boundary sets and leaf-boundary trees.
- `Papers.arxiv_2603_26251.vertexTwoValueFn`, `steklovEigenvalue_two_le_vertexTwoValue`,
  `vertexTwoValue_harmonic_of_eq`: explicit two-value test function on a vertex branch split and
  harmonicity on equality.
- `Papers.arxiv_2603_26251.two_le_maxDegree_iff_three_le_card`,
  `steklovEigenvalue_two_le_maxDegree_div_card_leafFinset`,
  `steklovEigenvalue_two_eq_maxDegree_div_card_leafFinset_iff_isStar`: sharp bound `λ_2 ≤ D / ℓ`
  and star equality characterization.

## Source correspondence

- Lemma 2.9 (`final2.tex:557-570`): `cutEdgeCount`, `steklovEigenvalue_two_le_cut`
  (generalizes the statement by dropping the unused connectedness hypothesis).
- Lemma 2.10 (`final2.tex:572-580`): `exists_boundaryCentroid`, `exists_leafCentroid`,
  `exists_leafCentroid_component`, `exists_interior_leafCentroid`.
- Lemma 2.11 (`final2.tex:582-613`): `vertexTwoValueFn`,
  `steklovEigenvalue_two_le_vertexTwoValue`, `vertexTwoValue_harmonic_of_eq`.
- Theorem 1.4 (`final2.tex:233-241, 615-658`):
  `steklovEigenvalue_two_le_maxDegree_div_card_leafFinset`,
  `steklovEigenvalue_two_eq_maxDegree_div_card_leafFinset_iff_isStar`.

## Formalization Notes

- In `final2.tex:616-623`, the proof of Theorem 1.4 applies Lemma 2.11 (which requires
  `2 ≤ deg(v)`) directly to a leaf centroid `v` from Lemma 2.10. For trees with `ℓ = 2` leaves
  (paths on `≥ 3` vertices), a leaf is itself a valid leaf centroid of degree `1`. When `D ≥ 2`
  (equivalently `|V| ≥ 3`), `exists_interior_leafCentroid` supplies a leaf centroid with
  `2 ≤ deg(v)` so the argument goes through without gap.
-/

public section

namespace Papers.arxiv_2603_26251

open Finset SimpleGraph

section CutBound

/-- Number of edges in `G` crossing between `S` and `Sᶜ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cutEdgeCount {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  {e ∈ G.edgeSet | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}.ncard

theorem cutEdgeCount_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    cutEdgeCount G S = {e ∈ G.edgeSet | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}.ncard := rfl

/-- Dirichlet energy of `if x ∈ S then a else b` equals `cutEdgeCount G S * (a - b) ^ 2`. -/
theorem edgeDirichletEnergy_ite_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [DecidablePred (· ∈ S)] (a b : ℝ) :
    G.edgeDirichletEnergy (fun x ↦ if x ∈ S then a else b) =
      (cutEdgeCount G S : ℝ) * (a - b) ^ 2 := by
  classical
  rw [G.edgeDirichletEnergy_eq_sum_edgeFinset]
  let P : Sym2 V → Prop := fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)
  have hterm : ∀ e : Sym2 V,
      Sym2.lift ⟨fun u v ↦ ((if u ∈ S then a else b) - (if v ∈ S then a else b)) ^ 2,
        fun u v ↦ by ring⟩ e = if P e then (a - b) ^ 2 else 0 := by
    intro e
    rcases e with ⟨u, v⟩
    dsimp only [Sym2.lift_mk]
    by_cases hp : P s(u, v)
    · simp only [hp, ↓reduceIte]
      rcases hp with ⟨u', hu', v', hv', he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hu', hv']
      · simp [hu', hv']; ring
    · simp only [hp, ↓reduceIte]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp [hu, hv]
      · exact (hp ⟨u, hu, v, hv, rfl⟩).elim
      · exact (hp ⟨v, hv, u, hu, Sym2.eq_swap⟩).elim
      · simp [hu, hv]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [cutEdgeCount_def, ← Set.ncard_coe_finset]
  congr 2; ext e; simp [P]

/-- **Cut bound (`lem:cut`, `final2.tex:557-570`)**: for any finite graph `G` (generalizing the
source by dropping the unused connectedness hypothesis), boundary `δΩ`, and vertex subset `S`,
with `p = #(δΩ ∩ S) / #δΩ ∈ (0, 1)`, `λ_2(G, δΩ) ≤ cutEdgeCount G S / (p * (1 - p) * #δΩ)`. -/
theorem steklovEigenvalue_two_le_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (δΩ S : Finset V)
    (hp0 : 0 < (#(δΩ ∩ S) : ℝ) / #δΩ) (hp1 : (#(δΩ ∩ S) : ℝ) / #δΩ < 1) :
    let p : ℝ := (#(δΩ ∩ S) : ℝ) / #δΩ
    G.steklovEigenvalue δΩ 2 ≤ (cutEdgeCount G S : ℝ) / (p * (1 - p) * #δΩ) := by
  intro p
  have hBpos : (0 : ℝ) < #δΩ := by
    by_contra hle; push Not at hle
    simp [le_antisymm hle (Nat.cast_nonneg _)] at hp0
  have hISpos : 0 < #(δΩ ∩ S) := by
    by_contra hle; push Not at hle
    have h0 : (#(δΩ ∩ S) : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    simp [h0] at hp0
  let f : V → ℝ := fun x ↦ if x ∈ S then 1 - p else -p
  have hsum_ite : ∀ (c₁ c₂ : ℝ), ∑ x ∈ δΩ, (if x ∈ S then c₁ else c₂) =
      (#(δΩ ∩ S) : ℝ) * c₁ + ((#δΩ : ℝ) - #(δΩ ∩ S)) * c₂ := fun c₁ c₂ ↦ by
    have h := (Finset.sum_sdiff (Finset.inter_subset_left (s₁ := δΩ) (s₂ := S))
      (f := fun x ↦ if x ∈ S then c₁ else c₂)).symm
    rw [Finset.sdiff_inter_self_left, add_comm] at h
    have h1 : ∑ x ∈ δΩ ∩ S, (if x ∈ S then c₁ else c₂) = (#(δΩ ∩ S) : ℝ) * c₁ := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ c₁) fun x hx ↦ by
        simp only [(Finset.mem_inter.mp hx).2, ↓reduceIte], Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ δΩ \ S, (if x ∈ S then c₁ else c₂) = (#(δΩ \ S) : ℝ) * c₂ := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ c₂) fun x hx ↦ by
        simp only [(Finset.mem_sdiff.mp hx).2, ↓reduceIte], Finset.sum_const, nsmul_eq_mul]
    have hcard : (#(δΩ \ S) : ℝ) = (#δΩ : ℝ) - #(δΩ ∩ S) := by
      have h' : (#(δΩ \ S) : ℝ) + #(δΩ ∩ S) = #δΩ := by
        exact_mod_cast Finset.card_sdiff_add_card_inter δΩ S
      linarith
    rw [h, h1, h2, hcard]
  have hp_mul : p * #δΩ = #(δΩ ∩ S) := div_mul_cancel₀ _ hBpos.ne'
  have hsum : ∑ x ∈ δΩ, f x = 0 := by
    change ∑ x ∈ δΩ, (if x ∈ S then 1 - p else -p) = 0
    rw [hsum_ite]; linarith [hp_mul]
  have hne : ∃ x ∈ δΩ, f x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hISpos
    refine ⟨x₀, (Finset.mem_inter.mp hx₀).1, ?_⟩
    simp only [f, (Finset.mem_inter.mp hx₀).2, ↓reduceIte]
    exact sub_ne_zero.mpr hp1.ne'
  have hnorm : boundaryNormSq δΩ f = p * (1 - p) * #δΩ := by
    rw [boundaryNormSq_def]
    have hsq : ∑ x ∈ δΩ, (f x) ^ 2 = ∑ x ∈ δΩ, (if x ∈ S then (1 - p) ^ 2 else (-p) ^ 2) :=
      Finset.sum_congr rfl fun x _ ↦ by dsimp [f]; split_ifs <;> rfl
    rw [hsq, hsum_ite]
    calc
      (#(δΩ ∩ S) : ℝ) * (1 - p) ^ 2 + ((#δΩ : ℝ) - #(δΩ ∩ S)) * (-p) ^ 2
          = (p * #δΩ) * (1 - p) ^ 2 + ((#δΩ : ℝ) - p * #δΩ) * (-p) ^ 2 := by rw [hp_mul]
      _ = p * (1 - p) * #δΩ := by ring
  have henergy : G.edgeDirichletEnergy f = cutEdgeCount G S := by
    simpa [f] using edgeDirichletEnergy_ite_mem G S (1 - p) (-p)
  exact (G.steklovEigenvalue_two_le_of_sum_eq_zero hsum hne).trans_eq
    (by rw [steklovRayleigh_def, henergy, hnorm])

end CutBound

section LeafCentroid

/-- Number of boundary vertices of `δΩ` lying in the bridge component `T.bridgeReachSet y x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bridgeBranchBoundaryCard {V : Type*} (T : SimpleGraph V) (δΩ : Finset V)
    (y x : V) : ℕ :=
  (T.bridgeReachSet y x ∩ (δΩ : Set V)).ncard

theorem bridgeBranchBoundaryCard_def {V : Type*} (T : SimpleGraph V) (δΩ : Finset V) (y x : V) :
    bridgeBranchBoundaryCard T δΩ y x = (T.bridgeReachSet y x ∩ (δΩ : Set V)).ncard := rfl

theorem bridgeBranchBoundaryCard_eq_card_filter {V : Type*} (T : SimpleGraph V) (δΩ : Finset V)
    (y x : V) [DecidablePred (· ∈ T.bridgeReachSet y x)] :
    bridgeBranchBoundaryCard T δΩ y x = (δΩ.filter (· ∈ T.bridgeReachSet y x)).card := by
  rw [bridgeBranchBoundaryCard_def, ← Set.ncard_coe_finset]
  congr 1; ext z; simp [Set.mem_inter_iff, and_comm]

private lemma bridgeBranchBoundaryCard_add_swap {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (δΩ : Finset V) {x y : V} (hxy : T.Adj x y) :
    bridgeBranchBoundaryCard T δΩ x y + bridgeBranchBoundaryCard T δΩ y x = #δΩ := by
  classical
  rw [bridgeBranchBoundaryCard_eq_card_filter, bridgeBranchBoundaryCard_eq_card_filter]
  have hswap : δΩ.filter (· ∈ T.bridgeReachSet y x) = δΩ.filter (· ∉ T.bridgeReachSet x y) := by
    ext z
    simp [hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem (hT.isBridge_of_adj hxy)]
  rw [hswap, Finset.card_filter_add_card_filter_not]

private lemma bridgeBranchBoundaryCard_sum_neighborFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (δΩ : Finset V) {v : V}
    (hv : v ∉ δΩ) :
    ∑ y ∈ T.neighborFinset v, bridgeBranchBoundaryCard T δΩ y v = #δΩ := by
  classical
  let f : V → Finset V := fun y ↦ δΩ.filter (· ∈ T.bridgeReachSet y v)
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset v : Set V) f := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [f, Finset.mem_filter] at hz₁ hz₂
    exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
      (i := ⟨y₁, (mem_neighborFinset T v y₁).mp hy₁⟩)
      (j := ⟨y₂, (mem_neighborFinset T v y₂).mp hy₂⟩) (fun h ↦ hne (congrArg Subtype.val h)))
      hz₁.2 hz₂.2
  have hbiUnion : (T.neighborFinset v).biUnion f = δΩ := by
    ext z
    simp only [f, Finset.mem_biUnion, mem_neighborFinset, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩
    have hzv : z ∈ ({v}ᶜ : Set V) := fun h ↦ hv (h ▸ hz)
    rw [← hT.biUnion_bridgeReachSet_neighborSet v] at hzv
    simp only [Set.mem_iUnion, mem_neighborSet] at hzv
    obtain ⟨y, hvy, hzy⟩ := hzv
    exact ⟨y, hvy, hz, hzy⟩
  rw [Finset.sum_congr rfl fun y _ ↦ bridgeBranchBoundaryCard_eq_card_filter T δΩ y v,
    ← Finset.card_biUnion hdisj, hbiUnion]

private lemma bridgeReachSet_eq_singleton_of_isLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hv : T.IsLeaf v) (hvw : T.Adj v w) :
    T.bridgeReachSet v w = {v} := by
  rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvw]
  have hempty : T.neighborSet v \ {w} = ∅ := by
    ext z
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    exact fun hvz ↦ hv.eq_of_adj hvz hvw
  simp [hempty]

/-- **Weighted centroid for arbitrary boundary sets (`lem:centroid`, `final2.tex:572-580`)**:
every finite tree `T` admits a vertex `v` all of whose attached branches contain at most `#δΩ / 2`
vertices of `δΩ`. -/
theorem exists_boundaryCentroid {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (δΩ : Finset V) :
    ∃ v : V, ∀ y : V, T.Adj v y → bridgeBranchBoundaryCard T δΩ y v ≤ #δΩ / 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let distSum : V → ℕ := fun x ↦ ∑ u ∈ δΩ, T.dist x u
  obtain ⟨v, -, hv_min⟩ := Finset.exists_min_image Finset.univ distSum
    (Finset.univ_nonempty_iff.mpr hT.connected.nonempty)
  refine ⟨v, fun y hvy ↦ ?_⟩
  have hbr : T.IsBridge s(v, y) := hT.isBridge_of_adj hvy
  let A : Finset V := δΩ.filter (· ∈ T.bridgeReachSet y v)
  let B : Finset V := δΩ.filter (· ∉ T.bridgeReachSet y v)
  have hpart : ∀ x : V, distSum x = (∑ u ∈ A, T.dist x u) + (∑ u ∈ B, T.dist x u) := fun x ↦
    (Finset.sum_filter_add_sum_filter_not δΩ (· ∈ T.bridgeReachSet y v) (fun u ↦ T.dist x u)).symm
  have htermA : ∀ u ∈ A, T.dist v u = T.dist y u + 1 := fun u hu ↦ by
    have hd := hbr.dist_eq_add_one_add_of_adj hvy (T.self_mem_bridgeReachSet v y)
      (Finset.mem_filter.mp hu).2
    rw [SimpleGraph.dist_self, zero_add] at hd; omega
  have htermB : ∀ u ∈ B, T.dist y u = T.dist v u + 1 := fun u hu ↦ by
    have hbr' : T.IsBridge s(y, v) := by rwa [Sym2.eq_swap]
    have hu' := (hT.connected.preconnected.mem_bridgeReachSet_or_swap v y u).resolve_right
      (Finset.mem_filter.mp hu).2
    have hd := hbr'.dist_eq_add_one_add_of_adj hvy.symm (T.self_mem_bridgeReachSet y v) hu'
    rw [SimpleGraph.dist_self, zero_add] at hd; omega
  have hA : ∑ u ∈ A, T.dist v u = (∑ u ∈ A, T.dist y u) + A.card := by
    rw [Finset.sum_congr rfl htermA, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hB : ∑ u ∈ B, T.dist y u = (∑ u ∈ B, T.dist v u) + B.card := by
    rw [Finset.sum_congr rfl htermB, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hle : distSum v ≤ distSum y := hv_min y (Finset.mem_univ y)
  have hcard : A.card + B.card = #δΩ := Finset.card_filter_add_card_filter_not (s := δΩ) _
  have hAB : A.card ≤ B.card := by rw [hpart v, hpart y, hA, hB] at hle; omega
  rw [bridgeBranchBoundaryCard_eq_card_filter]; change A.card ≤ #δΩ / 2; omega

/-- **Leaf centroid (`lem:centroid`, `final2.tex:572-580`)**: every finite tree `T` admits a
vertex `v` all of whose attached branches contain at most `#T.leafFinset / 2` leaves. -/
theorem exists_leafCentroid {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ v : V, ∀ y : V, T.Adj v y →
      bridgeBranchBoundaryCard T T.leafFinset y v ≤ #T.leafFinset / 2 :=
  exists_boundaryCentroid hT T.leafFinset

/-- **Leaf centroid (`lem:centroid`, `final2.tex:572-580`, component form)**: every finite tree
`T` has a vertex `v` such that each connected component `C` of `T.induce {v}ᶜ` contains at most
`T.leafSet.ncard / 2` leaves. -/
theorem exists_leafCentroid_component {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∃ v : V, ∀ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      (Subtype.val '' C.supp ∩ T.leafSet).ncard ≤ T.leafSet.ncard / 2 := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := exists_leafCentroid hT
  refine ⟨v, fun C ↦ ?_⟩
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v
  let y := e.symm C
  have himg := hT.image_val_supp_neighborSetEquivConnectedComponentCompl v y
  rw [e.apply_symm_apply C] at himg
  rw [himg, ← T.card_leafFinset_eq_ncard_leafSet, ← T.coe_leafFinset]
  exact hv y.1 y.2

/-- **Interior leaf centroid**: in any finite tree `T` with `3 ≤ Fintype.card V` (equivalently
`2 ≤ T.maxDegree`), there exists an interior vertex `v` (`2 ≤ T.degree v`) that is a leaf
centroid. This repairs the `ℓ = 2` gap in `final2.tex:616-623` where a leaf is itself a valid
leaf centroid of degree `1`. -/
theorem exists_interior_leafCentroid {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ∃ v : V, 2 ≤ T.degree v ∧
      ∀ y : V, T.Adj v y →
        bridgeBranchBoundaryCard T T.leafFinset y v ≤ #T.leafFinset / 2 := by
  obtain ⟨v, hv⟩ := exists_leafCentroid hT
  by_cases hv_deg : 2 ≤ T.degree v
  · exact ⟨v, hv_deg, hv⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hv_leaf : T.IsLeaf v := not_not.mp ((T.isNonLeaf_iff_not_isLeaf hT.connected).not.mp
      fun h ↦ hv_deg ((T.isNonLeaf_iff_two_le_degree).mp h))
    have hv_leaf' := hv_leaf
    obtain ⟨w, hvw, _⟩ := hv_leaf'
    have hw_deg : 2 ≤ T.degree w := (T.isNonLeaf_iff_two_le_degree).mp
      (hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using hcard) hvw.symm hv_leaf)
    have hbr_vw : bridgeBranchBoundaryCard T T.leafFinset v w = 1 := by
      rw [bridgeBranchBoundaryCard_def, bridgeReachSet_eq_singleton_of_isLeaf hT hv_leaf hvw]
      have hinter : ({v} : Set V) ∩ (T.leafFinset : Set V) = {v} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ((T.mem_leafFinset).mpr hv_leaf))
      rw [hinter, Set.ncard_singleton]
    have hsum_vw := bridgeBranchBoundaryCard_add_swap hT T.leafFinset hvw
    have hwv := hv w hvw
    obtain ⟨u₁, u₂, hu12, hu1_deg, hu2_deg⟩ := hT.exists_ne_and_degree_eq_one
    have h2leaves : 2 ≤ #T.leafFinset := Finset.one_lt_card.mpr
      ⟨u₁, (T.mem_leafFinset).mpr ((T.isLeaf_iff_degree_eq_one).mpr hu1_deg),
       u₂, (T.mem_leafFinset).mpr ((T.isLeaf_iff_degree_eq_one).mpr hu2_deg), hu12⟩
    have hl2 : #T.leafFinset = 2 := by omega
    refine ⟨w, hw_deg, fun y hwy ↦ ?_⟩
    rw [hl2]
    by_cases hyv : y = v
    · rw [hyv, hbr_vw]
    · have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet w
        (i := ⟨y, hwy⟩) (j := ⟨v, hvw.symm⟩) (fun h ↦ hyv (congrArg Subtype.val h))
      have hsub : T.bridgeReachSet y w ⊆ T.bridgeReachSet w v := fun z hz ↦
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
          (hT.isBridge_of_adj hvw) z).mpr (Set.disjoint_left.mp hdisj hz)
      have hle_wv : bridgeBranchBoundaryCard T T.leafFinset y w ≤
          bridgeBranchBoundaryCard T T.leafFinset w v := by
        rw [bridgeBranchBoundaryCard_def, bridgeBranchBoundaryCard_def]
        exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub)
          (T.leafFinset.finite_toSet.subset Set.inter_subset_right)
      omega

end LeafCentroid

section VertexTwoValue

/-- Explicit two-value test function (`lem:vertex2value`, `final2.tex:594-601`): takes value
`1` on `T.bridgeReachSet y₀ v`, `-α` (`α = s / (ℓ - s)`) off `{v} ∪ T.bridgeReachSet y₀ v`,
and `(1 - (r - 1) * α) / r` (`r = T.degree v`) at `v`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vertexTwoValueFn {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v y₀ : V) (s ℓ : ℕ) (x : V) : ℝ := by
  classical
  exact
    let r : ℝ := T.degree v
    let α : ℝ := (s : ℝ) / ((ℓ : ℝ) - s)
    if x = v then (1 - (r - 1) * α) / r
    else if x ∈ T.bridgeReachSet y₀ v then 1
    else -α

@[simp]
theorem vertexTwoValueFn_self {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (v y₀ : V) (s ℓ : ℕ) :
    vertexTwoValueFn T v y₀ s ℓ v =
      (1 - ((T.degree v : ℝ) - 1) * ((s : ℝ) / ((ℓ : ℝ) - s))) / T.degree v := by
  classical simp [vertexTwoValueFn]

theorem vertexTwoValueFn_of_mem {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (v y₀ : V) (s ℓ : ℕ) {x : V} (hxv : x ≠ v) (hx : x ∈ T.bridgeReachSet y₀ v) :
    vertexTwoValueFn T v y₀ s ℓ x = 1 := by
  classical simp [vertexTwoValueFn, hxv, hx]

theorem vertexTwoValueFn_of_notMem {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v y₀ : V) (s ℓ : ℕ) {x : V} (hxv : x ≠ v)
    (hx : x ∉ T.bridgeReachSet y₀ v) :
    vertexTwoValueFn T v y₀ s ℓ x = -((s : ℝ) / ((ℓ : ℝ) - s)) := by
  classical simp [vertexTwoValueFn, hxv, hx]

private lemma sum_leafFinset_split_branch {V : Type*} [Fintype V] {T : SimpleGraph V}
    {y₀ v : V} (g : V → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : ∀ x ∈ T.leafFinset, x ∈ T.bridgeReachSet y₀ v → g x = c₁)
    (hc₂ : ∀ x ∈ T.leafFinset, x ∉ T.bridgeReachSet y₀ v → g x = c₂) :
    let s₀ := bridgeBranchBoundaryCard T T.leafFinset y₀ v
    ∑ x ∈ T.leafFinset, g x = (s₀ : ℝ) * c₁ + ((#T.leafFinset : ℝ) - s₀) * c₂ := by
  classical
  let B₁ := T.leafFinset.filter (· ∈ T.bridgeReachSet y₀ v)
  let B₂ := T.leafFinset.filter (· ∉ T.bridgeReachSet y₀ v)
  have hs₀ : bridgeBranchBoundaryCard T T.leafFinset y₀ v = B₁.card :=
    bridgeBranchBoundaryCard_eq_card_filter T T.leafFinset y₀ v
  have hB₂ : (B₂.card : ℝ) = (#T.leafFinset : ℝ) - B₁.card := by
    have hcard : (B₁.card : ℝ) + B₂.card = #T.leafFinset := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T.leafFinset)
        (· ∈ T.bridgeReachSet y₀ v)
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not T.leafFinset (· ∈ T.bridgeReachSet y₀ v) g]
  change (∑ x ∈ B₁, g x) + (∑ x ∈ B₂, g x) = _
  rw [Finset.sum_congr rfl fun x hx ↦
      hc₁ x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2,
    Finset.sum_congr rfl fun x hx ↦
      hc₂ x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hB₂, hs₀]

private lemma notMem_leafFinset_of_two_le_degree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {v : V} (hv : 2 ≤ T.degree v) :
    ∀ x ∈ T.leafFinset, x ≠ v := fun _ hx heq ↦
  ((T.isNonLeaf_iff_two_le_degree).mpr hv).not_isLeaf ((T.mem_leafFinset).mp (heq ▸ hx))

theorem sum_vertexTwoValueFn_eq_zero {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {v y₀ : V} (hv : 2 ≤ T.degree v)
    (hs_lt : bridgeBranchBoundaryCard T T.leafFinset y₀ v < #T.leafFinset) :
    let s := bridgeBranchBoundaryCard T T.leafFinset y₀ v
    let ℓ := #T.leafFinset
    ∑ x ∈ T.leafFinset, vertexTwoValueFn T v y₀ s ℓ x = 0 := by
  intro s ℓ
  have hne := notMem_leafFinset_of_two_le_degree hv
  rw [sum_leafFinset_split_branch (vertexTwoValueFn T v y₀ s ℓ) 1 (-((s : ℝ) / ((ℓ : ℝ) - s)))
    (fun x hx hmem ↦ vertexTwoValueFn_of_mem T v y₀ s ℓ (hne x hx) hmem)
    (fun x hx hnot ↦ vertexTwoValueFn_of_notMem T v y₀ s ℓ (hne x hx) hnot)]
  have hden : ((ℓ : ℝ) - s) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs_lt.ne')
  change (s : ℝ) * 1 + ((ℓ : ℝ) - s) * -((s : ℝ) / ((ℓ : ℝ) - s)) = 0
  field_simp [hden]; ring

theorem boundaryNormSq_vertexTwoValueFn {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {v y₀ : V} (hv : 2 ≤ T.degree v)
    (hs_lt : bridgeBranchBoundaryCard T T.leafFinset y₀ v < #T.leafFinset) :
    let s := bridgeBranchBoundaryCard T T.leafFinset y₀ v
    let ℓ := #T.leafFinset
    boundaryNormSq T.leafFinset (vertexTwoValueFn T v y₀ s ℓ) = (s : ℝ) * ℓ / (ℓ - s) := by
  intro s ℓ
  have hne := notMem_leafFinset_of_two_le_degree hv
  rw [boundaryNormSq_def, sum_leafFinset_split_branch
    (fun x ↦ (vertexTwoValueFn T v y₀ s ℓ x) ^ 2) 1 ((-((s : ℝ) / ((ℓ : ℝ) - s))) ^ 2)
    (fun x hx hmem ↦ by rw [vertexTwoValueFn_of_mem T v y₀ s ℓ (hne x hx) hmem]; ring)
    (fun x hx hnot ↦ by rw [vertexTwoValueFn_of_notMem T v y₀ s ℓ (hne x hx) hnot])]
  have hden : ((ℓ : ℝ) - s) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs_lt.ne')
  change (s : ℝ) * 1 + ((ℓ : ℝ) - s) * (-((s : ℝ) / ((ℓ : ℝ) - s))) ^ 2 = (s : ℝ) * ℓ / (ℓ - s)
  field_simp [hden]; ring

theorem edgeDirichletEnergy_vertexTwoValueFn {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v y₀ : V} (hvy₀ : T.Adj v y₀) (s ℓ : ℕ) :
    let r : ℝ := T.degree v
    let α : ℝ := (s : ℝ) / ((ℓ : ℝ) - s)
    T.edgeDirichletEnergy (vertexTwoValueFn T v y₀ s ℓ) = ((r - 1) / r) * (1 + α) ^ 2 := by
  intro r α
  classical
  let f := vertexTwoValueFn T v y₀ s ℓ
  have hnonv : ∀ a b : V, a ≠ v → b ≠ v → T.Adj a b → (f a - f b) ^ 2 = 0 := by
    intro a b hav hbv hab
    have hne : s(a, b) ≠ s(y₀, v) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hbv rfl; exact hav rfl]
    have hiff := hab.mem_bridgeReachSet_iff hne
    by_cases ha : a ∈ T.bridgeReachSet y₀ v
    · rw [show f a = 1 from vertexTwoValueFn_of_mem T v y₀ s ℓ hav ha,
        show f b = 1 from vertexTwoValueFn_of_mem T v y₀ s ℓ hbv (hiff.mp ha),
        sub_self, sq, zero_mul]
    · rw [show f a = -α from vertexTwoValueFn_of_notMem T v y₀ s ℓ hav ha,
        show f b = -α from vertexTwoValueFn_of_notMem T v y₀ s ℓ hbv fun hb ↦ ha (hiff.mpr hb),
        sub_self, sq, zero_mul]
  have hrow_v : ∑ b : V, (if T.Adj v b then (f v - f b) ^ 2 else 0) =
      ∑ y ∈ T.neighborFinset v, (f v - f y) ^ 2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext y; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  have hcol_v : ∑ a ∈ Finset.univ.erase v, ∑ b : V, (if T.Adj a b then (f a - f b) ^ 2 else 0) =
      ∑ y ∈ T.neighborFinset v, (f v - f y) ^ 2 := by
    have hinner : ∀ a ∈ Finset.univ.erase v,
        ∑ b : V, (if T.Adj a b then (f a - f b) ^ 2 else 0) =
          if T.Adj v a then (f v - f a) ^ 2 else 0 := fun a ha ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have hrest : ∑ b ∈ Finset.univ.erase v, (if T.Adj a b then (f a - f b) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          split_ifs with hab
          · exact hnonv a b (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab
          · rfl
      rw [hrest, add_zero]
      by_cases hva : T.Adj a v
      · simp [hva, hva.symm]; ring
      · simp [hva, (T.adj_comm a v).not.mp hva]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.ne.symm, trivial⟩, h⟩⟩
  have henergy : T.edgeDirichletEnergy f = ∑ y ∈ T.neighborFinset v, (f v - f y) ^ 2 := by
    rw [T.edgeDirichletEnergy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
      hrow_v, hcol_v]; ring
  have hy₀_mem : y₀ ∈ T.neighborFinset v := (mem_neighborFinset T v y₀).mpr hvy₀
  have hfy₀ : f y₀ = 1 :=
    vertexTwoValueFn_of_mem T v y₀ s ℓ hvy₀.ne.symm (T.self_mem_bridgeReachSet y₀ v)
  have hother : ∀ y ∈ (T.neighborFinset v).erase y₀, f y = -α := fun y hy ↦ by
    have hvy : T.Adj v y := (mem_neighborFinset T v y).mp (Finset.mem_of_mem_erase hy)
    have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet v
      (i := ⟨y, hvy⟩) (j := ⟨y₀, hvy₀⟩) (fun h ↦ Finset.ne_of_mem_erase hy (congrArg Subtype.val h))
    exact vertexTwoValueFn_of_notMem T v y₀ s ℓ hvy.ne.symm
      (Set.disjoint_left.mp hdisj (T.self_mem_bridgeReachSet y v))
  have hr_ge1 : 1 ≤ T.degree v :=
    T.card_neighborFinset_eq_degree v ▸ Finset.card_pos.mpr ⟨y₀, hy₀_mem⟩
  have hr_pos : 0 < r := by change (0 : ℝ) < T.degree v; exact_mod_cast hr_ge1
  have hcard_erase : (((T.neighborFinset v).erase y₀).card : ℝ) = r - 1 := by
    rw [Finset.card_erase_of_mem hy₀_mem, T.card_neighborFinset_eq_degree, Nat.cast_sub hr_ge1,
      Nat.cast_one]
  rw [henergy, ← Finset.add_sum_erase _ _ hy₀_mem, hfy₀,
    Finset.sum_congr rfl fun y hy ↦ by rw [hother y hy], Finset.sum_const, nsmul_eq_mul,
    hcard_erase]
  change (vertexTwoValueFn T v y₀ s ℓ v - 1) ^ 2 +
      (r - 1) * (vertexTwoValueFn T v y₀ s ℓ v - -α) ^ 2 = ((r - 1) / r) * (1 + α) ^ 2
  rw [vertexTwoValueFn_self]
  change ((1 - (r - 1) * α) / r - 1) ^ 2 + (r - 1) * ((1 - (r - 1) * α) / r - -α) ^ 2 =
    ((r - 1) / r) * (1 + α) ^ 2
  field_simp [hr_pos.ne']; ring

private lemma vertexTwoValue_rayleigh_eq {r s ℓ : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hℓ : ℓ ≠ 0)
    (hsub : ℓ - s ≠ 0) :
    ((r - 1) / r * (1 + s / (ℓ - s)) ^ 2) / (s * ℓ / (ℓ - s)) =
      ((r - 1) / r) * (ℓ / (s * (ℓ - s))) := by
  field_simp; ring

/-- **Two-value vertex bound (`lem:vertex2value`, `final2.tex:582-613`)**: for a vertex `v` of
degree `r ≥ 2` and a neighbor `y₀` whose branch contains `s` leaves with `0 < s ≤ ℓ / 2`,
`λ_2(T, T.leafFinset) ≤ ((r - 1) / r) * (ℓ / (s * (ℓ - s)))`. -/
theorem steklovEigenvalue_two_le_vertexTwoValue {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v y₀ : V} (hv : 2 ≤ T.degree v) (hvy₀ : T.Adj v y₀)
    (hs : 0 < bridgeBranchBoundaryCard T T.leafFinset y₀ v)
    (hsℓ : 2 * bridgeBranchBoundaryCard T T.leafFinset y₀ v ≤ #T.leafFinset) :
    let s := bridgeBranchBoundaryCard T T.leafFinset y₀ v
    let ℓ := #T.leafFinset
    T.steklovEigenvalue T.leafFinset 2 ≤
      (((T.degree v : ℝ) - 1) / T.degree v) * ((ℓ : ℝ) / (s * (ℓ - s))) := by
  intro s ℓ
  have hs_lt : s < ℓ := by change s < #T.leafFinset; omega
  have hsum := sum_vertexTwoValueFn_eq_zero hv hs_lt
  have hnorm := boundaryNormSq_vertexTwoValueFn hv hs_lt
  have henergy := edgeDirichletEnergy_vertexTwoValueFn hT hvy₀ s ℓ
  let f := vertexTwoValueFn T v y₀ s ℓ
  have hs_pos : (0 : ℝ) < bridgeBranchBoundaryCard T T.leafFinset y₀ v := by exact_mod_cast hs
  have hℓ_pos : (0 : ℝ) < (#T.leafFinset : ℝ) := by exact_mod_cast lt_trans hs hs_lt
  have hsub_pos : (0 : ℝ) < (#T.leafFinset : ℝ) - bridgeBranchBoundaryCard T T.leafFinset y₀ v :=
    sub_pos.mpr (by exact_mod_cast hs_lt)
  have hnorm_pos : 0 < boundaryNormSq T.leafFinset f := by
    change 0 < boundaryNormSq T.leafFinset (vertexTwoValueFn T v y₀ s ℓ); rw [hnorm]; positivity
  obtain ⟨x₀, hx₀, hfx₀⟩ := (boundaryNormSq_pos_iff T.leafFinset f).mp hnorm_pos
  have hle := T.steklovEigenvalue_two_le_of_sum_eq_zero hsum ⟨x₀, hx₀, hfx₀⟩
  rw [steklovRayleigh_def] at hle; dsimp only [s, ℓ] at hle ⊢; rw [henergy, hnorm] at hle
  exact hle.trans_eq (vertexTwoValue_rayleigh_eq (by positivity) hs_pos.ne' hℓ_pos.ne' hsub_pos.ne')

/-- **Harmonicity on equality in `lem:vertex2value` (`final2.tex:637-639`)**: if equality holds in
`steklovEigenvalue_two_le_vertexTwoValue`, then `vertexTwoValueFn T v y₀ s ℓ` is harmonic at every
interior vertex `w ∉ T.leafFinset`. -/
theorem vertexTwoValue_harmonic_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v y₀ : V}
    (hv : 2 ≤ T.degree v) (hvy₀ : T.Adj v y₀)
    (hs : 0 < bridgeBranchBoundaryCard T T.leafFinset y₀ v)
    (hsℓ : 2 * bridgeBranchBoundaryCard T T.leafFinset y₀ v ≤ #T.leafFinset)
    (heq : T.steklovEigenvalue T.leafFinset 2 =
      (((T.degree v : ℝ) - 1) / T.degree v) *
        ((#T.leafFinset : ℝ) / (bridgeBranchBoundaryCard T T.leafFinset y₀ v *
          ((#T.leafFinset : ℝ) - bridgeBranchBoundaryCard T T.leafFinset y₀ v)))) :
    let s := bridgeBranchBoundaryCard T T.leafFinset y₀ v
    let ℓ := #T.leafFinset
    ∀ w ∉ T.leafFinset, T.discreteLaplacian (vertexTwoValueFn T v y₀ s ℓ) w = 0 := by
  intro s ℓ w hw
  have hs_lt : s < ℓ := by change s < #T.leafFinset; omega
  let δΩ := T.leafFinset
  let f := vertexTwoValueFn T v y₀ s ℓ
  let g : {x : V // x ∈ δΩ} → ℝ := fun b ↦ f b.1
  let fh := harmonicExt T δΩ g
  have hne_bnd : δΩ.Nonempty := Finset.card_pos.mp (lt_trans hs hs_lt)
  have hsum_f := sum_vertexTwoValueFn_eq_zero hv hs_lt
  have hnorm_f := boundaryNormSq_vertexTwoValueFn hv hs_lt
  have henergy_f := edgeDirichletEnergy_vertexTwoValueFn hT hvy₀ s ℓ
  have hs_pos : (0 : ℝ) < bridgeBranchBoundaryCard T T.leafFinset y₀ v := by exact_mod_cast hs
  have hℓ_pos : (0 : ℝ) < (#T.leafFinset : ℝ) := by exact_mod_cast lt_trans hs hs_lt
  have hsub_pos : (0 : ℝ) < (#T.leafFinset : ℝ) - bridgeBranchBoundaryCard T T.leafFinset y₀ v :=
    sub_pos.mpr (by exact_mod_cast hs_lt)
  have hnorm_pos : 0 < boundaryNormSq δΩ f := by
    change 0 < boundaryNormSq T.leafFinset (vertexTwoValueFn T v y₀ s ℓ); rw [hnorm_f]; positivity
  have hfh_bnd : ∀ x ∈ δΩ, fh x = f x := fun x hx ↦ harmonicExt_apply_mem T δΩ g hx
  have hsum_fh : ∑ x ∈ δΩ, fh x = 0 := (Finset.sum_congr rfl hfh_bnd).trans hsum_f
  have hnorm_fh : boundaryNormSq δΩ fh = boundaryNormSq δΩ f := by
    simp only [boundaryNormSq_def]; exact Finset.sum_congr rfl fun x hx ↦ by rw [hfh_bnd x hx]
  obtain ⟨x₀, hx₀, hfx₀⟩ := (boundaryNormSq_pos_iff δΩ f).mp hnorm_pos
  have hlam_le_fh := T.steklovEigenvalue_two_le_of_sum_eq_zero hsum_fh
    ⟨x₀, hx₀, by rwa [hfh_bnd x₀ hx₀]⟩
  have henergy_le := edgeDirichletEnergy_harmonicExt_le hT.connected hne_bnd g f fun _ _ ↦ rfl
  have hray_f : T.steklovRayleigh δΩ f = T.steklovEigenvalue δΩ 2 := by
    rw [steklovRayleigh_def]
    change T.edgeDirichletEnergy (vertexTwoValueFn T v y₀ s ℓ) /
      boundaryNormSq T.leafFinset (vertexTwoValueFn T v y₀ s ℓ) = _
    rw [henergy_f, hnorm_f, heq]; dsimp only [s, ℓ]
    exact vertexTwoValue_rayleigh_eq (by positivity) hs_pos.ne' hℓ_pos.ne' hsub_pos.ne'
  have henergy_eq : T.edgeDirichletEnergy f = T.edgeDirichletEnergy fh := by
    rw [steklovRayleigh_def, hnorm_fh, le_div_iff₀ hnorm_pos] at hlam_le_fh
    have hlam_f : T.steklovEigenvalue δΩ 2 * boundaryNormSq δΩ f = T.edgeDirichletEnergy f := by
      rw [← hray_f, steklovRayleigh_def, div_mul_cancel₀ _ hnorm_pos.ne']
    linarith
  have hf_eq : f = fh :=
    (edgeDirichletEnergy_eq_harmonicExt_iff hT.connected hne_bnd g f fun _ _ ↦ rfl).mp henergy_eq
  change T.discreteLaplacian f w = 0
  rw [hf_eq]; exact harmonicExt_discreteLaplacian_notMem hT.connected hne_bnd g hw

end VertexTwoValue

section SharpLambda2Bound

/-- In a finite tree `T`, `2 ≤ T.maxDegree` if and only if `3 ≤ Fintype.card V`. -/
theorem two_le_maxDegree_iff_three_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    2 ≤ T.maxDegree ↔ 3 ≤ Fintype.card V := by
  constructor
  · intro hD
    have : Nonempty V := hT.connected.nonempty; have hlt := T.maxDegree_lt_card_verts; omega
  · intro hcard; obtain ⟨v, hv⟩ := hT.connected.exists_isNonLeaf (by simpa using hcard)
    exact ((T.isNonLeaf_iff_two_le_degree).mp hv).trans (T.degree_le_maxDegree v)

private lemma vertexTwoValue_bound_le_div {r ℓ s : ℝ} (hr : 2 ≤ r) (hs : 0 < s)
    (hsℓ : 2 * s ≤ ℓ) (hrs : ℓ ≤ r * s) :
    ((r - 1) / r) * (ℓ / (s * (ℓ - s))) ≤ r / ℓ := by
  have hℓ : 0 < ℓ := by linarith
  have hsub : 0 < ℓ - s := by linarith
  have hr0 : 0 < r := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hℓ]
  have hfac : 0 ≤ (r * s - ℓ) * (r * (ℓ - s) - ℓ) := mul_nonneg (by linarith) (by nlinarith)
  nlinarith

private lemma exists_max_branch_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hD : 2 ≤ T.maxDegree) :
    ∃ v y₀ : V,
      2 ≤ T.degree v ∧ T.Adj v y₀ ∧
      0 < bridgeBranchBoundaryCard T T.leafFinset y₀ v ∧
      2 * bridgeBranchBoundaryCard T T.leafFinset y₀ v ≤ #T.leafFinset ∧
      T.steklovEigenvalue T.leafFinset 2 ≤
        (((T.degree v : ℝ) - 1) / T.degree v) *
          ((#T.leafFinset : ℝ) / (bridgeBranchBoundaryCard T T.leafFinset y₀ v *
            ((#T.leafFinset : ℝ) - bridgeBranchBoundaryCard T T.leafFinset y₀ v))) ∧
      (((T.degree v : ℝ) - 1) / T.degree v) *
        ((#T.leafFinset : ℝ) / (bridgeBranchBoundaryCard T T.leafFinset y₀ v *
          ((#T.leafFinset : ℝ) - bridgeBranchBoundaryCard T T.leafFinset y₀ v))) ≤
        (T.maxDegree : ℝ) / #T.leafFinset := by
  have hcard : 3 ≤ Fintype.card V := (two_le_maxDegree_iff_three_le_card hT).mp hD
  obtain ⟨v, hv_deg, hv_cent⟩ := exists_interior_leafCentroid hT hcard
  have hv_not : v ∉ T.leafFinset := fun h ↦
    ((T.isNonLeaf_iff_two_le_degree).mpr hv_deg).not_isLeaf ((T.mem_leafFinset).mp h)
  have hne_nb : (T.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, T.card_neighborFinset_eq_degree]; omega
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := Finset.exists_max_image (T.neighborFinset v)
    (fun y ↦ bridgeBranchBoundaryCard T T.leafFinset y v) hne_nb
  have hvy₀ : T.Adj v y₀ := (mem_neighborFinset T v y₀).mp hy₀_mem
  let s := bridgeBranchBoundaryCard T T.leafFinset y₀ v
  have hsum := bridgeBranchBoundaryCard_sum_neighborFinset hT T.leafFinset hv_not
  have hmul : #T.leafFinset ≤ T.degree v * s := by
    calc
      #T.leafFinset = ∑ y ∈ T.neighborFinset v, bridgeBranchBoundaryCard T T.leafFinset y v :=
        hsum.symm
      _ ≤ ∑ _y ∈ T.neighborFinset v, s := Finset.sum_le_sum fun y hy ↦ hy₀_max y hy
      _ = T.degree v * s := by rw [Finset.sum_const, smul_eq_mul, T.card_neighborFinset_eq_degree]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₁, _, _, hu1_deg, _⟩ := hT.exists_ne_and_degree_eq_one
  have hℓ_pos : 0 < #T.leafFinset := Finset.card_pos.mpr
    ⟨u₁, (T.mem_leafFinset).mpr ((T.isLeaf_iff_degree_eq_one).mpr hu1_deg)⟩
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, mul_zero] at hmul; omega
  have hsℓ : 2 * s ≤ #T.leafFinset := by have h := hv_cent y₀ hvy₀; omega
  have hstep := steklovEigenvalue_two_le_vertexTwoValue hT hv_deg hvy₀ hs_pos hsℓ
  have hbound := vertexTwoValue_bound_le_div (r := (T.degree v : ℝ)) (ℓ := (#T.leafFinset : ℝ))
    (s := (s : ℝ)) (by exact_mod_cast hv_deg) (by exact_mod_cast hs_pos)
    (by exact_mod_cast hsℓ) (by exact_mod_cast hmul)
  have hD_le : (T.degree v : ℝ) / #T.leafFinset ≤ (T.maxDegree : ℝ) / #T.leafFinset :=
    div_le_div_of_nonneg_right (by exact_mod_cast T.degree_le_maxDegree v) (by positivity)
  exact ⟨v, y₀, hv_deg, hvy₀, hs_pos, hsℓ, hstep, hbound.trans hD_le⟩

/-- **Sharp `λ_2` bound (`thm:lambda2sharp`, `final2.tex:233-241`)**: for any finite tree `T`
with maximum degree `D ≥ 2` and leaf boundary `δΩ = T.leafFinset`, `λ_2(T, δΩ) ≤ D / #δΩ`. -/
theorem steklovEigenvalue_two_le_maxDegree_div_card_leafFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hD : 2 ≤ T.maxDegree) :
    T.steklovEigenvalue T.leafFinset 2 ≤ (T.maxDegree : ℝ) / #T.leafFinset := by
  obtain ⟨_, _, _, _, _, _, h1, h2⟩ := exists_max_branch_bound hT hD
  exact h1.trans h2

private lemma isStarGraph_of_harmonic_vertexTwoValueFn {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v y₀ : V} (hv : 2 ≤ T.degree v)
    (hvy₀ : T.Adj v y₀) (hs : 0 < bridgeBranchBoundaryCard T T.leafFinset y₀ v)
    (hsℓ : 2 * bridgeBranchBoundaryCard T T.leafFinset y₀ v ≤ #T.leafFinset)
    (hharm : ∀ w ∉ T.leafFinset,
      T.discreteLaplacian
        (vertexTwoValueFn T v y₀ (bridgeBranchBoundaryCard T T.leafFinset y₀ v) #T.leafFinset) w =
        0) :
    PaperLib.SimpleGraph.IsStarGraph T := by
  let s := bridgeBranchBoundaryCard T T.leafFinset y₀ v
  let ℓ := #T.leafFinset
  let f := vertexTwoValueFn T v y₀ s ℓ
  have hy_not_mem : ∀ y : V, T.Adj v y → y ≠ y₀ → y ∉ T.bridgeReachSet y₀ v := fun y hvy hyy₀ ↦
    Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet v
      (i := ⟨y, hvy⟩) (j := ⟨y₀, hvy₀⟩) (fun h ↦ hyy₀ (congrArg Subtype.val h)))
      (T.self_mem_bridgeReachSet y v)
  have hbranch_sing : ∀ y : V, T.Adj v y → T.bridgeReachSet y v = {y} := by
    intro y hvy; by_contra hne
    have hex : ∃ z ∈ T.bridgeReachSet y v, z ≠ y := by
      by_contra hno; push Not at hno
      exact hne (Set.eq_singleton_iff_unique_mem.mpr ⟨T.self_mem_bridgeReachSet y v, hno⟩)
    obtain ⟨z, hz, hzy⟩ := hex
    obtain ⟨p⟩ := (T.connected_induce_bridgeReachSet y v)
      ⟨y, T.self_mem_bridgeReachSet y v⟩ ⟨z, hz⟩
    cases p with
    | nil => exact hzy rfl
    | @cons _ u _ hyu _ =>
      have huv : u.1 ≠ v := fun h ↦
        (hT.isBridge_of_adj hvy).notMem_bridgeReachSet_swap (by have hu := u.2; rwa [h] at hu)
      have hy_not : y ∉ T.leafFinset := fun h ↦ SimpleGraph.IsNonLeaf.not_isLeaf
        ⟨v, hvy.symm, u.1, hyu, fun h' ↦ huv h'.symm⟩ ((T.mem_leafFinset).mp h)
      have hsame : ∀ x ∈ (T.neighborFinset y).erase v, f x = f y := fun x hx ↦ by
        have hxv : x ≠ v := Finset.ne_of_mem_erase hx
        have hyx : T.Adj y x := (mem_neighborFinset T y x).mp (Finset.mem_of_mem_erase hx)
        have hene : s(y, x) ≠ s(y, v) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, hxv'⟩ | ⟨hyv, _⟩ <;>
            [exact hxv hxv'; exact hvy.ne hyv.symm]
        have hx_br : x ∈ T.bridgeReachSet y v :=
          (hyx.mem_bridgeReachSet_iff hene).mp (T.self_mem_bridgeReachSet y v)
        by_cases hyy₀ : y = y₀
        · rw [hyy₀] at hx_br
          rw [show f x = 1 from vertexTwoValueFn_of_mem T v y₀ s ℓ hxv hx_br,
            show f y = 1 from vertexTwoValueFn_of_mem T v y₀ s ℓ hvy.ne.symm
              (by rw [hyy₀]; exact T.self_mem_bridgeReachSet y₀ v)]
        · have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet v
            (i := ⟨y, hvy⟩) (j := ⟨y₀, hvy₀⟩) (fun h ↦ hyy₀ (congrArg Subtype.val h))
          rw [show f x = -((s : ℝ) / ((ℓ : ℝ) - s)) from vertexTwoValueFn_of_notMem T v y₀ s ℓ hxv
              (Set.disjoint_left.mp hdisj hx_br),
            show f y = -((s : ℝ) / ((ℓ : ℝ) - s)) from vertexTwoValueFn_of_notMem T v y₀ s ℓ
              hvy.ne.symm (hy_not_mem y hvy hyy₀)]
      have hlap_eq : T.discreteLaplacian f y = f y - f v := by
        rw [T.discreteLaplacian_apply_eq_sum]
        have hflt : ∑ x : V, (if T.Adj y x then f y - f x else 0) =
            ∑ x ∈ T.neighborFinset y, (f y - f x) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext x; simp [mem_neighborFinset]) fun _ _ ↦ rfl
        rw [hflt, ← Finset.add_sum_erase _ _ ((mem_neighborFinset T y v).mpr hvy.symm),
          Finset.sum_eq_zero fun x hx ↦ by rw [hsame x hx, sub_self], add_zero]
      have hfy_eq : f y = f v := sub_eq_zero.mp (hlap_eq.symm.trans (hharm y hy_not))
      have hs_lt : s < ℓ := by change s < #T.leafFinset; omega
      set α : ℝ := (s : ℝ) / ((ℓ : ℝ) - s)
      have hα_pos : 0 < α := div_pos (by exact_mod_cast hs) (sub_pos.mpr (by exact_mod_cast hs_lt))
      have hr_ge : (2 : ℝ) ≤ T.degree v := by exact_mod_cast hv
      have hr0 : (T.degree v : ℝ) ≠ 0 := by linarith
      rw [show f v = (1 - ((T.degree v : ℝ) - 1) * α) / T.degree v from
        vertexTwoValueFn_self T v y₀ s ℓ] at hfy_eq
      by_cases hyy₀ : y = y₀
      · rw [show f y = 1 from vertexTwoValueFn_of_mem T v y₀ s ℓ hvy.ne.symm
          (by rw [hyy₀]; exact T.self_mem_bridgeReachSet y₀ v)] at hfy_eq
        field_simp [hr0] at hfy_eq; nlinarith
      · rw [show f y = -α from
          vertexTwoValueFn_of_notMem T v y₀ s ℓ hvy.ne.symm (hy_not_mem y hvy hyy₀)] at hfy_eq
        field_simp [hr0] at hfy_eq; nlinarith
  have huniv : T.IsUniversal v := fun w hvw ↦ by
    have hw_compl : w ∈ ({v}ᶜ : Set V) := hvw.symm
    rw [← hT.biUnion_bridgeReachSet_neighborSet v] at hw_compl
    simp only [Set.mem_iUnion, mem_neighborSet] at hw_compl
    obtain ⟨y, hvy, hwy⟩ := hw_compl
    rw [hbranch_sing y hvy, Set.mem_singleton_iff] at hwy; rwa [hwy]
  exact ⟨v, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩

private lemma steklovEigenvalue_two_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {c : V} (hTc : T = starGraph c)
    (hcard : 3 ≤ Fintype.card V) :
    T.steklovEigenvalue T.leafFinset 2 = (T.maxDegree : ℝ) / #T.leafFinset := by
  classical
  have hT : T.IsTree := hTc ▸ isTree_starGraph c
  have : Nonempty V := hT.connected.nonempty
  have hc_nb : T.neighborFinset c = Finset.univ.erase c := by ext y; simp [hTc, ne_comm]
  have hc_deg : T.degree c = Fintype.card V - 1 := by
    rw [← T.card_neighborFinset_eq_degree, hc_nb, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ]
  have hleaf_eq : T.leafFinset = Finset.univ.erase c := by
    ext x; simp only [T.mem_leafFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hx hxc ↦ ?_, fun hxc ↦ ⟨c, ?_, fun u hu ↦ ?_⟩⟩
    · subst hxc; exact ((T.isNonLeaf_iff_two_le_degree).mpr (by omega)).not_isLeaf hx
    · rw [hTc]; exact starGraph_center_adj' hxc.symm
    · rw [hTc, starGraph_adj] at hu; exact hu.2.resolve_left hxc
  have hℓ_eq : #T.leafFinset = Fintype.card V - 1 := by
    rw [hleaf_eq, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  have hmax_eq : T.maxDegree = Fintype.card V - 1 :=
    le_antisymm (by have := T.maxDegree_lt_card_verts; omega) (hc_deg ▸ T.degree_le_maxDegree c)
  have hℓ_ge2 : 2 ≤ #T.leafFinset := by omega
  have hℓ_ne : (#T.leafFinset : ℝ) ≠ 0 := by positivity
  rw [show (T.maxDegree : ℝ) / #T.leafFinset = 1 by rw [hmax_eq, ← hℓ_eq, div_self hℓ_ne]]
  refine le_antisymm (steklovEigenvalue_le_one_of_isTree hT hcard (by decide) hℓ_ge2) ?_
  rw [T.steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero hℓ_ge2]
  have hS_ne : {r : ℝ | ∃ f : V → ℝ, (∑ x ∈ T.leafFinset, f x = 0) ∧
      (∃ x ∈ T.leafFinset, f x ≠ 0) ∧ T.steklovRayleigh T.leafFinset f = r}.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #T.leafFinset)
    let f : V → ℝ := fun x ↦ if x = u then 1 else if x = v then -1 else 0
    have hsub : ({u, v} : Finset V) ⊆ T.leafFinset := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        [exact hu; exact (Finset.mem_singleton.mp hx') ▸ hv]
    have hfsum : ∑ x ∈ T.leafFinset, f x = 0 := by
      rw [← Finset.sum_subset hsub fun x _ hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [f, hx.1, hx.2],
        Finset.sum_pair huv]
      simp [f, huv.symm]
    exact ⟨T.steklovRayleigh T.leafFinset f, f, hfsum, ⟨u, hu, by simp [f]⟩, rfl⟩
  refine le_csInf hS_ne fun r ⟨f, hsum, hne, hr⟩ ↦ ?_
  rw [← hr, steklovRayleigh_def, le_div_iff₀ ((boundaryNormSq_pos_iff T.leafFinset f).mpr hne),
    one_mul]
  have hrow_c : ∑ b : V, (if T.Adj c b then (f c - f b) ^ 2 else 0) =
      ∑ x ∈ T.leafFinset, (f x - f c) ^ 2 := by
    rw [hleaf_eq, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [hTc, ne_comm]) fun x _ ↦ by ring
  have hrow_other : ∑ a ∈ T.leafFinset, ∑ b : V, (if T.Adj a b then (f a - f b) ^ 2 else 0) =
      ∑ x ∈ T.leafFinset, (f x - f c) ^ 2 := Finset.sum_congr rfl fun a ha ↦ by
    have hac : a ≠ c := (Finset.mem_erase.mp (hleaf_eq ▸ ha)).1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    have hrest : ∑ b ∈ Finset.univ.erase c, (if T.Adj a b then (f a - f b) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hnadj : ¬ T.Adj a b := by simp [hTc, starGraph_adj, hac, Finset.ne_of_mem_erase hb]
        simp [hnadj]
    have hadj : T.Adj a c := by rw [hTc]; exact starGraph_center_adj' hac.symm
    simp [hrest, hadj]
  have henergy : T.edgeDirichletEnergy f = ∑ x ∈ T.leafFinset, (f x - f c) ^ 2 := by
    rw [T.edgeDirichletEnergy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
      ← hleaf_eq, hrow_c, hrow_other]; ring
  have hexpand : ∑ x ∈ T.leafFinset, (f x - f c) ^ 2 =
      boundaryNormSq T.leafFinset f + (#T.leafFinset : ℝ) * (f c) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, boundaryNormSq_def]
    rw [show ∑ x ∈ T.leafFinset, 2 * f x * f c = 2 * f c * ∑ x ∈ T.leafFinset, f x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, mul_zero, sub_zero]
  rw [henergy, hexpand]
  have hpos : 0 ≤ (#T.leafFinset : ℝ) * (f c) ^ 2 := by positivity
  linarith

/-- **Star equality characterization (`thm:lambda2sharp`, `final2.tex:233-241, 615-658`)**:
for a finite tree `T` with `2 ≤ T.maxDegree`, equality
`T.steklovEigenvalue T.leafFinset 2 = T.maxDegree / #T.leafFinset` holds if and only if `T` is
a star graph (`T.IsStarGraph`). -/
theorem steklovEigenvalue_two_eq_maxDegree_div_card_leafFinset_iff_isStar {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hD : 2 ≤ T.maxDegree) :
    T.steklovEigenvalue T.leafFinset 2 = (T.maxDegree : ℝ) / #T.leafFinset ↔
      PaperLib.SimpleGraph.IsStarGraph T := by
  classical
  constructor
  · intro heq
    obtain ⟨v, y₀, hv_deg, hvy₀, hs_pos, hsℓ, h1, h2⟩ := exists_max_branch_bound hT hD
    exact isStarGraph_of_harmonic_vertexTwoValueFn hT hv_deg hvy₀ hs_pos hsℓ
      (vertexTwoValue_harmonic_of_eq hT hv_deg hvy₀ hs_pos hsℓ (by linarith))
  · rintro ⟨c, hTc⟩
    exact steklovEigenvalue_two_starGraph hTc ((two_le_maxDegree_iff_three_le_card hT).mp hD)

end SharpLambda2Bound

end Papers.arxiv_2603_26251
