module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04715.Defs

/-!
# Ultrametrics and Exact Dynamic Programming (Section 5 and Appendix A)

Formalizes Section 5 and Appendix A of Emmerich, Pereverdieva, and Deutz,
*On the Complexity of Minimum Riesz s-Energy Subset Selection in Euclidean and Ultrametric
Spaces* (`arXiv:2605.04715`):

* **Rooted binary ultrametric trees** (`BinaryUltrametricTree`, `WellFormed`,
  `RepresentsUltrametric`): every well-formed rooted binary tree with positive nondecreasing
  merge distances `Δ_u` equips its leaf set with a genuine `MetricSpace` satisfying
  `IsUltrametricDist`, and realizes `dist x y = Δ_u` for every cross-subtree leaf pair.
* **Cross-subtree energy decomposition** (`Emmerich2026RieszEuclideanAndUltrametric.tex:770`):
  `E_s(A ∪ B) = E_s(A) + E_s(B) + |A| * |B| * Δ_u ^ (-s)` for `A ⊆ L(v)` and `B ⊆ L(w)`.
* **Theorem 3 (`\label{thm:ultra}`, Ultrametric recurrence)**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:605-615, 774-780`):
  `F_ℓ(0) = 0`, `F_ℓ(1) = 0`, and
  `F_u(t) = min_{t_v + t_w = t} (F_v(t_v) + F_w(t_w) + t_v t_w Δ_u ^ (-s))`.
* **Algorithm 1 and Corollary 1**
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:617-619, 782-814`): bottom-up postorder dynamic
  programming algorithm solving minimum Riesz `s`-energy `k`-subset selection (both optimal
  energy value and an optimal `k`-subset witness) on a rooted binary ultrametric tree with `n`
  leaves using `O(n k²)` candidate evaluations and `O(n k)` stored table entries.
* **Worked 6-taxon ultrametric tree example** (Appendix A.3,
  `Emmerich2026RieszEuclideanAndUltrametric.tex:816-866`): exact verification of
  `E_1({a, c, e}) = 3 / 11 < 25 / 77 = E_1({a, b, e})` and optimality of `3 / 11`.
-/

public section

open PaperLib

namespace Papers.arxiv_2605_04715

/-! ### Rooted binary ultrametric trees -/

/-- A rooted binary ultrametric tree whose leaves hold points of `α` and whose internal binary
nodes carry their common cross-subtree leaf distance `Δ_u : ℝ` (twice the least-common-ancestor
height; `Emmerich2026RieszEuclideanAndUltrametric.tex:266, 605-615`). -/
inductive BinaryUltrametricTree (α : Type*) where
  /-- Leaf node `ℓ` carrying a single point. -/
  | leaf (val : α) : BinaryUltrametricTree α
  /-- Internal binary node `u` with cross-subtree distance `delta` and child subtrees `left` and
  `right`. -/
  | node (delta : ℝ) (left right : BinaryUltrametricTree α) : BinaryUltrametricTree α

namespace BinaryUltrametricTree

variable {α : Type*}

/-- Ordered list of leaves below a node `u`. -/
def leaves : BinaryUltrametricTree α → List α
  | leaf x => [x]
  | node _ v w => v.leaves ++ w.leaves

/-- Finite set `L(u)` of leaves below a node `u`. -/
def leafFinset [DecidableEq α] (T : BinaryUltrametricTree α) : Finset α :=
  T.leaves.toFinset

/-- Number of leaves `n = |L(u)|` below a node `u`. -/
def numLeaves : BinaryUltrametricTree α → ℕ
  | leaf _ => 1
  | node _ v w => v.numLeaves + w.numLeaves

/-- Number of internal binary nodes in `T`. -/
def numInternal : BinaryUltrametricTree α → ℕ
  | leaf _ => 0
  | node _ v w => 1 + v.numInternal + w.numInternal

/-- Total number of nodes (leaves plus internal nodes) in `T`. -/
def numNodes : BinaryUltrametricTree α → ℕ
  | leaf _ => 1
  | node _ v w => 1 + v.numNodes + w.numNodes

/-- Root separation scale of `T`: `0` at a leaf and `Δ_u` at an internal node `u`. -/
def rootDelta : BinaryUltrametricTree α → ℝ
  | leaf _ => 0
  | node Δ _ _ => Δ

/-- Every rooted binary tree has at least one leaf. -/
theorem numLeaves_pos : ∀ T : BinaryUltrametricTree α, 0 < T.numLeaves
  | leaf _ => Nat.one_pos
  | node _ v _ => Nat.add_pos_left v.numLeaves_pos _

/-- `T.leaves.length = T.numLeaves`. -/
@[simp]
theorem length_leaves : ∀ T : BinaryUltrametricTree α, T.leaves.length = T.numLeaves
  | leaf _ => rfl
  | node _ v w => by simp only [leaves, List.length_append, numLeaves, length_leaves]

/-- A rooted binary tree with `n` leaves has exactly `n - 1` internal binary nodes. -/
theorem numInternal_eq_numLeaves_sub_one :
    ∀ T : BinaryUltrametricTree α, T.numInternal + 1 = T.numLeaves
  | leaf _ => rfl
  | node _ v w => by
      have hv := v.numInternal_eq_numLeaves_sub_one
      have hw := w.numInternal_eq_numLeaves_sub_one
      simp only [numInternal, numLeaves]
      omega

/-- A rooted binary tree with `n` leaves has `2 n - 1` nodes in total. -/
theorem numNodes_eq_two_mul_numLeaves_sub_one :
    ∀ T : BinaryUltrametricTree α, T.numNodes + 1 = 2 * T.numLeaves
  | leaf _ => rfl
  | node _ v w => by
      have hv := v.numNodes_eq_two_mul_numLeaves_sub_one
      have hw := w.numNodes_eq_two_mul_numLeaves_sub_one
      simp only [numNodes, numLeaves]
      omega

/-- Hierarchical monotonicity and leaf-distinctness condition making a `BinaryUltrametricTree`
induce an ultrametric on its leaves: leaves are distinct, internal distances are strictly
positive, and child merge distances do not exceed parent merge distances. -/
def IsHierarchical : BinaryUltrametricTree α → Prop
  | leaf _ => True
  | node Δ v w =>
      0 < Δ ∧ v.rootDelta ≤ Δ ∧ w.rootDelta ≤ Δ ∧
        (∀ x ∈ v.leaves, x ∉ w.leaves) ∧ v.IsHierarchical ∧ w.IsHierarchical

/-- Every hierarchically ordered binary tree has duplicate-free leaf list. -/
theorem IsHierarchical.nodup_leaves :
    ∀ {T : BinaryUltrametricTree α}, T.IsHierarchical → T.leaves.Nodup
  | leaf _, _ => List.nodup_singleton _
  | node _ _ _, ⟨_, _, _, hdisj, hv, hw⟩ =>
      List.nodup_append.mpr ⟨hv.nodup_leaves, hw.nodup_leaves, fun x hxv _ hyw hxy ↦
        hdisj x hxv (hxy ▸ hyw)⟩

/-- Pairwise leaf distance induced by least-common-ancestor merge labels in `T`. -/
noncomputable def inducedDist (T : BinaryUltrametricTree α) (x y : α) : ℝ :=
  let _ : DecidableEq α := Classical.typeDecidableEq α
  match T with
  | leaf _ => 0
  | node Δ v w =>
      if x ∈ v.leaves then
        if y ∈ v.leaves then v.inducedDist x y
        else if y ∈ w.leaves then Δ else 0
      else if x ∈ w.leaves then
        if y ∈ w.leaves then w.inducedDist x y
        else if y ∈ v.leaves then Δ else 0
      else 0

private theorem inducedDist_self : ∀ (T : BinaryUltrametricTree α) (x : α),
    T.inducedDist x x = 0
  | leaf _, _ => rfl
  | node _ v w, x => by
      classical
      simp only [inducedDist]
      split_ifs
      · exact inducedDist_self v x
      · exact inducedDist_self w x
      · rfl

private theorem inducedDist_le_rootDelta :
    ∀ {T : BinaryUltrametricTree α}, T.IsHierarchical →
      ∀ x y : α, T.inducedDist x y ≤ T.rootDelta
  | leaf _, _, _, _ => le_rfl
  | node Δ v w, ⟨hΔ, hvΔ, hwΔ, _, hv, hw⟩, x, y => by
      classical
      simp only [inducedDist, rootDelta]
      split_ifs
      · exact (inducedDist_le_rootDelta hv x y).trans hvΔ
      · exact le_rfl
      · exact hΔ.le
      · exact (inducedDist_le_rootDelta hw x y).trans hwΔ
      · exact le_rfl
      · exact hΔ.le
      · exact hΔ.le

private theorem inducedDist_pos_of_ne :
    ∀ {T : BinaryUltrametricTree α}, T.IsHierarchical →
      ∀ {x y : α}, x ∈ T.leaves → y ∈ T.leaves → x ≠ y → 0 < T.inducedDist x y
  | leaf _, _, _, _, hx, hy, hxy => by
      rw [leaves, List.mem_singleton] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
  | node Δ v w, ⟨hΔ, _, _, hdisj, hv, hw⟩, x, y, hx, hy, hxy => by
      classical
      rw [leaves, List.mem_append] at hx hy
      rcases hx with hxv | hxw <;> rcases hy with hyv | hyw
      · simp only [inducedDist, hxv, hyv, ↓reduceIte]
        exact inducedDist_pos_of_ne hv hxv hyv hxy
      · have hy_nv : y ∉ v.leaves := fun h ↦ hdisj y h hyw
        simp only [inducedDist, hxv, hy_nv, hyw, ↓reduceIte]
        exact hΔ
      · have hx_nv : x ∉ v.leaves := fun h ↦ hdisj x h hxw
        have hy_nw : y ∉ w.leaves := hdisj y hyv
        simp only [inducedDist, hx_nv, hxw, hy_nw, hyv, ↓reduceIte]
        exact hΔ
      · have hx_nv : x ∉ v.leaves := fun h ↦ hdisj x h hxw
        simp only [inducedDist, hx_nv, hxw, hyw, ↓reduceIte]
        exact inducedDist_pos_of_ne hw hxw hyw hxy

private theorem inducedDist_comm :
    ∀ {T : BinaryUltrametricTree α}, T.IsHierarchical →
      ∀ x y : α, T.inducedDist x y = T.inducedDist y x
  | leaf _, _, _, _ => rfl
  | node Δ v w, ⟨_, _, _, hdisj, hv, hw⟩, x, y => by
      classical
      by_cases hxv : x ∈ v.leaves <;> by_cases hyv : y ∈ v.leaves
      · simp only [inducedDist, hxv, hyv, ↓reduceIte]
        exact inducedDist_comm hv x y
      · have hx_nw : x ∉ w.leaves := hdisj x hxv
        by_cases hyw : y ∈ w.leaves <;>
          simp only [inducedDist, hxv, hyv, hx_nw, hyw, ↓reduceIte]
      · have hy_nw : y ∉ w.leaves := hdisj y hyv
        by_cases hxw : x ∈ w.leaves <;>
          simp only [inducedDist, hxv, hyv, hy_nw, hxw, ↓reduceIte]
      · by_cases hxw : x ∈ w.leaves <;> by_cases hyw : y ∈ w.leaves <;>
          simp only [inducedDist, hxv, hyv, hxw, hyw, ↓reduceIte]
        exact inducedDist_comm hw x y

private theorem inducedDist_cross {Δ : ℝ} {v w : BinaryUltrametricTree α}
    (hdisj : ∀ a ∈ v.leaves, a ∉ w.leaves) {x y : α} (hx : x ∈ v.leaves) (hy : y ∈ w.leaves) :
    (node Δ v w).inducedDist x y = Δ := by
  classical
  have hy_nv : y ∉ v.leaves := fun h ↦ hdisj y h hy
  simp only [inducedDist, hx, hy_nv, hy, ↓reduceIte]

private theorem inducedDist_triangle_max :
    ∀ {T : BinaryUltrametricTree α}, T.IsHierarchical →
      ∀ {x y z : α}, x ∈ T.leaves → y ∈ T.leaves → z ∈ T.leaves →
        T.inducedDist x z ≤ max (T.inducedDist x y) (T.inducedDist y z)
  | leaf _, _, _, _, _, _, _, _ => by
      simp only [inducedDist, max_self, le_refl]
  | node Δ v w, hT, x, y, z, hx, hy, hz => by
      classical
      obtain ⟨hΔ, hvΔ, hwΔ, hdisj, hv, hw⟩ := hT
      have hT' : (node Δ v w).IsHierarchical := ⟨hΔ, hvΔ, hwΔ, hdisj, hv, hw⟩
      have hleft : ∀ {a b}, a ∈ v.leaves → b ∈ v.leaves →
          (node Δ v w).inducedDist a b = v.inducedDist a b := by
        intro a b ha hb
        simp only [inducedDist, ha, hb, ↓reduceIte]
      have hright : ∀ {a b}, a ∈ w.leaves → b ∈ w.leaves →
          (node Δ v w).inducedDist a b = w.inducedDist a b := by
        intro a b ha hb
        have han : a ∉ v.leaves := fun h ↦ hdisj a h ha
        simp only [inducedDist, han, ha, hb, ↓reduceIte]
      have hcr_vw : ∀ {a b}, a ∈ v.leaves → b ∈ w.leaves →
          (node Δ v w).inducedDist a b = Δ := fun ha hb ↦ inducedDist_cross hdisj ha hb
      have hcr_wv : ∀ {a b}, a ∈ w.leaves → b ∈ v.leaves →
          (node Δ v w).inducedDist a b = Δ := by
        intro a b ha hb
        rw [inducedDist_comm hT', hcr_vw hb ha]
      rw [leaves, List.mem_append] at hx hy hz
      rcases hx with hxv | hxw <;> rcases hy with hyv | hyw <;> rcases hz with hzv | hzw
      · rw [hleft hxv hzv, hleft hxv hyv, hleft hyv hzv]
        exact inducedDist_triangle_max hv hxv hyv hzv
      · rw [hcr_vw hxv hzw, hcr_vw hyv hzw]
        exact le_max_right _ _
      · rw [hleft hxv hzv, hcr_vw hxv hyw]
        exact ((inducedDist_le_rootDelta hv x z).trans hvΔ).trans (le_max_left _ _)
      · rw [hcr_vw hxv hzw, hcr_vw hxv hyw]
        exact le_max_left _ _
      · rw [hcr_wv hxw hzv, hcr_wv hxw hyv]
        exact le_max_left _ _
      · rw [hright hxw hzw, hcr_wv hxw hyv]
        exact ((inducedDist_le_rootDelta hw x z).trans hwΔ).trans (le_max_left _ _)
      · rw [hcr_wv hxw hzv, hcr_wv hyw hzv]
        exact le_max_right _ _
      · rw [hright hxw hzw, hright hxw hyw, hright hyw hzw]
        exact inducedDist_triangle_max hw hxw hyw hzw

private theorem inducedDist_nonneg {T : BinaryUltrametricTree α} (hT : T.IsHierarchical)
    {x y : α} (hx : x ∈ T.leaves) (hy : y ∈ T.leaves) : 0 ≤ T.inducedDist x y := by
  by_cases hxy : x = y
  · rw [hxy, inducedDist_self]
  · exact (inducedDist_pos_of_ne hT hx hy hxy).le

/-- Every hierarchical rooted binary tree induces a canonical `MetricSpace` on its leaves. -/
@[instance_reducible]
noncomputable def leafMetricSpace {T : BinaryUltrametricTree α} (hT : T.IsHierarchical) :
    MetricSpace {x : α // x ∈ T.leaves} where
  dist x y := T.inducedDist x.1 y.1
  dist_self x := inducedDist_self T x.1
  dist_comm x y := inducedDist_comm hT x.1 y.1
  dist_triangle x y z :=
    (inducedDist_triangle_max hT x.2 y.2 z.2).trans
      (max_le_add_of_nonneg (inducedDist_nonneg hT x.2 y.2) (inducedDist_nonneg hT y.2 z.2))
  eq_of_dist_eq_zero {x y} h := by
    apply Subtype.ext
    by_contra hne
    linarith [inducedDist_pos_of_ne hT x.2 y.2 hne]

/-- The leaf metric space induced by a hierarchical rooted binary tree is an ultrametric space
(`IsUltrametricDist`). -/
theorem leafIsUltrametric {T : BinaryUltrametricTree α} (hT : T.IsHierarchical) :
    @IsUltrametricDist {x : α // x ∈ T.leaves} (leafMetricSpace hT).toDist :=
  @IsUltrametricDist.mk {x : α // x ∈ T.leaves} (leafMetricSpace hT).toDist
    fun x y z ↦ inducedDist_triangle_max hT x.2 y.2 z.2

/-- Predicate expressing that `T` is a rooted binary ultrametric tree representation of a subset
of a metric space `(X, d)`: distinct leaves, and at every internal node `u = node Δ_u v w`,
`Δ_u > 0` is the common distance between every leaf of `v` and every leaf of `w`
(`Emmerich2026RieszEuclideanAndUltrametric.tex:606-615, 768`). -/
def RepresentsMetric {X : Type*} [Dist X] : BinaryUltrametricTree X → Prop
  | leaf _ => True
  | node Δ v w =>
      0 < Δ ∧
        (∀ x ∈ v.leaves, x ∉ w.leaves) ∧
        (∀ x ∈ v.leaves, ∀ y ∈ w.leaves, dist x y = Δ) ∧
        v.RepresentsMetric ∧ w.RepresentsMetric

/-- Every `RepresentsMetric` tree has duplicate-free leaves, so `|leafFinset T| = T.numLeaves`. -/
theorem RepresentsMetric.nodup_leaves {X : Type*} [Dist X] :
    ∀ {T : BinaryUltrametricTree X}, T.RepresentsMetric → T.leaves.Nodup
  | leaf _, _ => List.nodup_singleton _
  | node _ _ _, ⟨_, hdisj, _, hv, hw⟩ =>
      List.nodup_append.mpr ⟨hv.nodup_leaves, hw.nodup_leaves, fun x hxv _ hyw hxy ↦
        hdisj x hxv (hxy ▸ hyw)⟩

/-- Cardinality of `T.leafFinset` equals `T.numLeaves` when `T.RepresentsMetric`. -/
theorem RepresentsMetric.card_leafFinset {X : Type*} [Dist X] [DecidableEq X]
    {T : BinaryUltrametricTree X} (hT : T.RepresentsMetric) :
    T.leafFinset.card = T.numLeaves := by
  rw [leafFinset, List.toFinset_card_of_nodup hT.nodup_leaves, length_leaves]

/-- Functorial map on leaf labels preserving tree shape and internal `Δ_u` labels. -/
def mapLeaves {β γ : Type*} (f : β → γ) : BinaryUltrametricTree β → BinaryUltrametricTree γ
  | leaf b => leaf (f b)
  | node Δ l r => node Δ (mapLeaves f l) (mapLeaves f r)

/-- Lifting a hierarchical tree `T` to its induced ultrametric leaf space `{x // x ∈ T.leaves}`. -/
def attachLeaves : (T : BinaryUltrametricTree α) → BinaryUltrametricTree {x : α // x ∈ T.leaves}
  | leaf x => leaf ⟨x, List.mem_singleton_self x⟩
  | node Δ v w =>
      node Δ
        (mapLeaves (fun z ↦ ⟨z.1, List.mem_append_left w.leaves z.2⟩) v.attachLeaves)
        (mapLeaves (fun z ↦ ⟨z.1, List.mem_append_right v.leaves z.2⟩) w.attachLeaves)

private theorem leaves_mapLeaves {β γ : Type*} (f : β → γ) :
    ∀ T : BinaryUltrametricTree β, (mapLeaves f T).leaves = T.leaves.map f
  | leaf _ => rfl
  | node _ _ _ => by simp only [mapLeaves, leaves, leaves_mapLeaves, List.map_append]

private theorem numLeaves_mapLeaves {β γ : Type*} (f : β → γ) :
    ∀ T : BinaryUltrametricTree β, (mapLeaves f T).numLeaves = T.numLeaves
  | leaf _ => rfl
  | node _ _ _ => by simp only [mapLeaves, numLeaves, numLeaves_mapLeaves]

/-- `numLeaves` is preserved by `attachLeaves`. -/
@[simp]
theorem numLeaves_attachLeaves :
    ∀ T : BinaryUltrametricTree α, T.attachLeaves.numLeaves = T.numLeaves
  | leaf _ => rfl
  | node _ _ _ => by simp only [attachLeaves, numLeaves, numLeaves_mapLeaves,
      numLeaves_attachLeaves]

private theorem mapLeaves_mapLeaves {β γ δ : Type*} (g : γ → δ) (f : β → γ) :
    ∀ U : BinaryUltrametricTree β, mapLeaves g (mapLeaves f U) = mapLeaves (g ∘ f) U
  | leaf _ => rfl
  | node _ l r => by simp only [mapLeaves, mapLeaves_mapLeaves g f l, mapLeaves_mapLeaves g f r]

/-- Every hierarchical rooted binary tree satisfies `RepresentsMetric` on its induced leaf
ultrametric space. -/
theorem IsHierarchical.representsMetric_attachLeaves {T : BinaryUltrametricTree α}
    (hT : T.IsHierarchical) :
    @RepresentsMetric {x : α // x ∈ T.leaves} (leafMetricSpace hT).toDist T.attachLeaves := by
  classical
  have haux : ∀ {S : BinaryUltrametricTree α} (hS : S.IsHierarchical)
      (emb : {x : α // x ∈ S.leaves} → {x : α // x ∈ T.leaves})
      (hemb : ∀ z, (emb z).1 = z.1)
      (hdist : ∀ a b : {x : α // x ∈ S.leaves},
        T.inducedDist (emb a).1 (emb b).1 = S.inducedDist a.1 b.1),
      @RepresentsMetric {x : α // x ∈ T.leaves} (leafMetricSpace hT).toDist
        (mapLeaves emb S.attachLeaves) := by
    intro S hS emb hemb hdist
    induction S with
    | leaf _ => exact True.intro
    | node Δ v w ihv ihw =>
        obtain ⟨hΔ, _, _, hdisj, hv, hw⟩ := hS
        let embV : {x // x ∈ v.leaves} → {x // x ∈ (node Δ v w).leaves} :=
          fun z ↦ ⟨z.1, List.mem_append_left w.leaves z.2⟩
        let embW : {x // x ∈ w.leaves} → {x // x ∈ (node Δ v w).leaves} :=
          fun z ↦ ⟨z.1, List.mem_append_right v.leaves z.2⟩
        change @RepresentsMetric {x : α // x ∈ T.leaves} (leafMetricSpace hT).toDist
          (node Δ (mapLeaves emb (mapLeaves embV v.attachLeaves))
            (mapLeaves emb (mapLeaves embW w.attachLeaves)))
        rw [mapLeaves_mapLeaves, mapLeaves_mapLeaves]
        have hmemV : ∀ p ∈ (mapLeaves (emb ∘ embV) v.attachLeaves).leaves,
            p.1 ∈ v.leaves := by
          intro p hp
          rw [leaves_mapLeaves, List.mem_map] at hp
          obtain ⟨q, _, rfl⟩ := hp
          simp only [Function.comp_apply, hemb]
          exact q.2
        have hmemW : ∀ p ∈ (mapLeaves (emb ∘ embW) w.attachLeaves).leaves,
            p.1 ∈ w.leaves := by
          intro p hp
          rw [leaves_mapLeaves, List.mem_map] at hp
          obtain ⟨q, _, rfl⟩ := hp
          simp only [Function.comp_apply, hemb]
          exact q.2
        refine ⟨hΔ, fun p hp hpW ↦ hdisj p.1 (hmemV p hp) (hmemW p hpW),
          fun p hp q hq ↦ ?_,
          ihv hv (emb ∘ embV) (fun z ↦ hemb (embV z)) fun a b ↦ ?_,
          ihw hw (emb ∘ embW) (fun z ↦ hemb (embW z)) fun a b ↦ ?_⟩
        · rw [leaves_mapLeaves, List.mem_map] at hp hq
          obtain ⟨a, _, rfl⟩ := hp
          obtain ⟨b, _, rfl⟩ := hq
          change T.inducedDist (emb (embV a)).1 (emb (embW b)).1 = Δ
          rw [hdist (embV a) (embW b)]
          exact inducedDist_cross hdisj a.2 b.2
        · simp only [Function.comp_apply]
          rw [hdist (embV a) (embV b)]
          simp only [inducedDist, embV, a.2, b.2, ↓reduceIte]
        · simp only [Function.comp_apply]
          rw [hdist (embW a) (embW b)]
          have ha : a.1 ∉ v.leaves := fun h ↦ hdisj a.1 h a.2
          simp only [inducedDist, embW, ha, a.2, b.2, ↓reduceIte]
  have hid : ∀ U : BinaryUltrametricTree {x : α // x ∈ T.leaves},
      mapLeaves id U = U := by
    intro U
    induction U with
    | leaf _ => rfl
    | node _ _ _ ihl ihr => simp only [mapLeaves, ihl, ihr]
  have hres := haux hT id (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  rwa [hid] at hres

end BinaryUltrametricTree

/-! ### Section 5 & Appendix A.1: Cross-subtree decomposition and Theorem 3 -/

section UltrametricRecurrence

variable {X : Type*} [PseudoMetricSpace X]

/-- **Appendix A.1 cross-subtree energy identity**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:770, 777`): at an internal node `u = node Δ v w`
of a rooted binary ultrametric tree, for any `A ⊆ L(v)` and `B ⊆ L(w)`,
`E_s(A ∪ B) = E_s(A) + E_s(B) + |A| * |B| * Δ ^ (-s)`. -/
theorem ultrametric_cross_subtree_rieszEnergy [DecidableEq X] (s : ℝ) {Δ : ℝ}
    {v w : BinaryUltrametricTree X} (hu : (BinaryUltrametricTree.node Δ v w).RepresentsMetric)
    {A B : Finset X} (hA : A ⊆ v.leafFinset) (hB : B ⊆ w.leafFinset) :
    rieszEnergy s (A ∪ B) =
      rieszEnergy s A + rieszEnergy s B + (A.card : ℝ) * (B.card : ℝ) * Δ ^ (-s) := by
  obtain ⟨_, hdisj_vw, hcross, _, _⟩ := hu
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
    hdisj_vw x (List.mem_toFinset.mp (hA hxA)) (List.mem_toFinset.mp (hB hxB))
  exact PaperLib.Metric.rieszEnergy_disjoint_union_of_dist_eq s hAB fun a ha b hb ↦
    hcross a (List.mem_toFinset.mp (hA ha)) b (List.mem_toFinset.mp (hB hb))

/-- Optimal subtree Riesz `s`-energy `F_u(t)` valued in `WithTop ℝ`: the minimum of `E_s(S)` over
all `t`-element subsets `S ⊆ L(u)`, equal to `⊤` (`+∞`) when `t > |L(u)|`
(`Emmerich2026RieszEuclideanAndUltrametric.tex:606, 804`). -/
noncomputable def subtreeMinEnergy (s : ℝ) (u : BinaryUltrametricTree X) (t : ℕ) : WithTop ℝ :=
  let _ : DecidableEq X := Classical.typeDecidableEq X
  (u.leafFinset.powersetCard t).inf fun S ↦ (rieszEnergy s S : WithTop ℝ)

private theorem subtreeMinEnergy_eq_inf [inst : DecidableEq X] (s : ℝ)
    (u : BinaryUltrametricTree X) (t : ℕ) :
    subtreeMinEnergy s u t =
      (u.leafFinset.powersetCard t).inf fun S ↦ (rieszEnergy s S : WithTop ℝ) := by
  unfold subtreeMinEnergy
  cases Subsingleton.elim (Classical.typeDecidableEq X) inst
  rfl

/-- Whenever `t ≤ |L(u)|`, `subtreeMinEnergy s u t` is attained by a concrete `t`-subset of
`L(u)`. -/
theorem exists_subset_eq_subtreeMinEnergy [DecidableEq X] (s : ℝ)
    {u : BinaryUltrametricTree X} (hu : u.RepresentsMetric) {t : ℕ} (ht : t ≤ u.numLeaves) :
    ∃ S : Finset X, IsMinRieszEnergySubsetIn u.leafFinset s t S ∧
      subtreeMinEnergy s u t = (rieszEnergy s S : WithTop ℝ) := by
  rw [subtreeMinEnergy_eq_inf]
  have hne : (u.leafFinset.powersetCard t).Nonempty :=
    Finset.powersetCard_nonempty.mpr (hu.card_leafFinset.symm ▸ ht)
  obtain ⟨S, hSmem, hSeq⟩ :=
    Finset.exists_mem_eq_inf (u.leafFinset.powersetCard t) hne
      fun T ↦ (rieszEnergy s T : WithTop ℝ)
  obtain ⟨hSu, hSc⟩ := Finset.mem_powersetCard.mp hSmem
  refine ⟨S, ?_, hSeq⟩
  refine ⟨hSu, hSc, fun T hTu hTc ↦ ?_⟩
  have hle : (rieszEnergy s S : WithTop ℝ) ≤ (rieszEnergy s T : WithTop ℝ) := by
    rw [← hSeq]
    exact Finset.inf_le (f := fun R ↦ (rieszEnergy s R : WithTop ℝ))
      (Finset.mem_powersetCard.mpr ⟨hTu, hTc⟩)
  exact WithTop.coe_le_coe.mp hle

/-- Whenever `t > |L(u)|`, `subtreeMinEnergy s u t = ⊤` (`+∞`). -/
theorem subtreeMinEnergy_eq_top_of_gt (s : ℝ) {u : BinaryUltrametricTree X}
    (hu : u.RepresentsMetric) {t : ℕ} (ht : u.numLeaves < t) :
    subtreeMinEnergy s u t = ⊤ := by
  classical
  rw [subtreeMinEnergy_eq_inf,
    Finset.powersetCard_eq_empty.mpr (hu.card_leafFinset.symm ▸ ht), Finset.inf_empty]

/-- **Theorem 3, leaf initialization**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:607-609`): for a leaf `ℓ`,
`F_ℓ(0) = 0` and `F_ℓ(1) = 0` (and `F_ℓ(t) = ⊤` for `t ≥ 2`). -/
theorem ultrametric_recurrence_leaf (s : ℝ) (x : X) :
    subtreeMinEnergy s (.leaf x) 0 = 0 ∧
      subtreeMinEnergy s (.leaf x) 1 = 0 ∧
      ∀ t : ℕ, 2 ≤ t → subtreeMinEnergy s (.leaf x) t = ⊤ := by
  classical
  have hlf : (BinaryUltrametricTree.leaf x).leafFinset = {x} := by
    simp only [BinaryUltrametricTree.leafFinset, BinaryUltrametricTree.leaves,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  refine ⟨?_, ?_, fun t ht ↦ subtreeMinEnergy_eq_top_of_gt s (u := .leaf x) trivial ht⟩
  · rw [subtreeMinEnergy_eq_inf, Finset.powersetCard_zero, Finset.inf_singleton]
    simp only [PaperLib.Metric.rieszEnergy_empty, WithTop.coe_zero]
  · rw [subtreeMinEnergy_eq_inf, hlf]
    have hself : ({x} : Finset X).powersetCard 1 = {{x}} := by
      simpa only [Finset.card_singleton] using Finset.powersetCard_self ({x} : Finset X)
    rw [hself, Finset.inf_singleton]
    simp only [PaperLib.Metric.rieszEnergy_singleton, WithTop.coe_zero]

/-- **Theorem 3 (`\label{thm:ultra}`, Ultrametric recurrence)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:605-615, 774-780`): for an internal binary node
`u` with children `v` and `w` and common cross-subtree leaf distance `Δ_u`,
`F_u(t) = min_{t_v + t_w = t} (F_v(t_v) + F_w(t_w) + t_v * t_w * Δ_u ^ (-s))`. -/
theorem ultrametric_recurrence_node (s : ℝ) (Δ : ℝ) (v w : BinaryUltrametricTree X)
    (hu : (BinaryUltrametricTree.node Δ v w).RepresentsMetric) (t : ℕ) :
    subtreeMinEnergy s (.node Δ v w) t =
      (Finset.range (t + 1)).inf fun tv ↦
        subtreeMinEnergy s v tv + subtreeMinEnergy s w (t - tv) +
          (((tv : ℝ) * ((t - tv : ℕ) : ℝ) * Δ ^ (-s) : ℝ) : WithTop ℝ) := by
  classical
  have hdisj_vw : Disjoint v.leafFinset w.leafFinset :=
    Finset.disjoint_left.mpr fun x hxv hxw ↦
      hu.2.1 x (List.mem_toFinset.mp hxv) (List.mem_toFinset.mp hxw)
  have hleaf_union : (BinaryUltrametricTree.node Δ v w).leafFinset =
      v.leafFinset ∪ w.leafFinset := by
    simp only [BinaryUltrametricTree.leafFinset, BinaryUltrametricTree.leaves,
      List.toFinset_append]
  rw [subtreeMinEnergy_eq_inf]
  refine le_antisymm ?_ ?_
  · -- `F_u(t) ≤ RHS`: any pair of subsets `A ⊆ L(v)` of size `tv` and `B ⊆ L(w)` of size `t - tv`
    -- gives `A ∪ B ⊆ L(u)` of size `t`.
    refine Finset.le_inf fun tv htv ↦ ?_
    have htv_le : tv ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp htv)
    by_cases h1 : tv ≤ v.numLeaves
    · by_cases h2 : t - tv ≤ w.numLeaves
      · obtain ⟨A, hA, hAeq⟩ := exists_subset_eq_subtreeMinEnergy s hu.2.2.2.1 h1
        obtain ⟨hAv, hAc, _⟩ := hA
        obtain ⟨B, hB, hBeq⟩ := exists_subset_eq_subtreeMinEnergy s hu.2.2.2.2 h2
        obtain ⟨hBw, hBc, _⟩ := hB
        have hAB_disj : Disjoint A B :=
          Finset.disjoint_of_subset_left hAv (Finset.disjoint_of_subset_right hBw hdisj_vw)
        have hAB_mem : A ∪ B ∈ (BinaryUltrametricTree.node Δ v w).leafFinset.powersetCard t := by
          rw [hleaf_union, Finset.mem_powersetCard]
          exact ⟨Finset.union_subset_union hAv hBw,
            by rw [Finset.card_union_of_disjoint hAB_disj, hAc, hBc]; omega⟩
        rw [hAeq, hBeq, ← WithTop.coe_add, ← WithTop.coe_add]
        refine (Finset.inf_le (f := fun R ↦ (rieszEnergy s R : WithTop ℝ)) hAB_mem).trans ?_
        rw [ultrametric_cross_subtree_rieszEnergy s hu hAv hBw, hAc, hBc]
      · rw [subtreeMinEnergy_eq_top_of_gt s hu.2.2.2.2 (lt_of_not_ge h2),
          WithTop.add_top, WithTop.top_add]
        exact le_top
    · rw [subtreeMinEnergy_eq_top_of_gt s hu.2.2.2.1 (lt_of_not_ge h1),
        WithTop.top_add, WithTop.top_add]
      exact le_top
  · -- `RHS ≤ F_u(t)`: any `t`-subset `S ⊆ L(u)` splits as `(S ∩ L(v)) ∪ (S ∩ L(w))`.
    refine Finset.le_inf fun S hS ↦ ?_
    rw [hleaf_union, Finset.mem_powersetCard] at hS
    obtain ⟨hSu, hSc⟩ := hS
    set A := S ∩ v.leafFinset
    set B := S ∩ w.leafFinset
    have hAv : A ⊆ v.leafFinset := Finset.inter_subset_right
    have hBw : B ⊆ w.leafFinset := Finset.inter_subset_right
    have hAB_disj : Disjoint A B :=
      Finset.disjoint_of_subset_left hAv (Finset.disjoint_of_subset_right hBw hdisj_vw)
    have hS_eq : S = A ∪ B := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (hSu hx) with hxv | hxw
        · exact Or.inl ⟨hx, hxv⟩
        · exact Or.inr ⟨hx, hxw⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard_split : A.card + B.card = t := by
      rw [← Finset.card_union_of_disjoint hAB_disj, ← hS_eq, hSc]
    have hBc : B.card = t - A.card := by omega
    have hA_range : A.card ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have hA_le : subtreeMinEnergy s v A.card ≤ (rieszEnergy s A : WithTop ℝ) := by
      rw [subtreeMinEnergy_eq_inf]
      exact Finset.inf_le (Finset.mem_powersetCard.mpr ⟨hAv, rfl⟩)
    have hB_le : subtreeMinEnergy s w (t - A.card) ≤ (rieszEnergy s B : WithTop ℝ) := by
      rw [subtreeMinEnergy_eq_inf, ← hBc]
      exact Finset.inf_le (Finset.mem_powersetCard.mpr ⟨hBw, rfl⟩)
    refine (Finset.inf_le hA_range).trans ?_
    rw [hS_eq, ultrametric_cross_subtree_rieszEnergy s hu hAv hBw, hBc,
      WithTop.coe_add, WithTop.coe_add]
    exact add_le_add (add_le_add hA_le hB_le) le_rfl

/-! ### Appendix A.2 and Corollary 1: Algorithm 1 and `O(nk²)` bounds -/

/-- Dynamic-programming convolution combining child DP tables `fv` and `fw` (each of length
`k + 1`) at an internal node with cross-subtree distance `Δ_u`
(**Algorithm 1, lines 803–810**, `Emmerich2026RieszEuclideanAndUltrametric.tex:803-810`). -/
noncomputable def dpCombineTables (s Δ : ℝ) (k : ℕ) (fv fw : List (WithTop ℝ)) :
    List (WithTop ℝ) :=
  (List.range (k + 1)).map fun t ↦
    (List.range (t + 1)).foldl
      (fun acc tv ↦
        let tw := t - tv
        let cand := fv.getD tv ⊤ + fw.getD tw ⊤ +
          (((tv : ℝ) * (tw : ℝ) * Δ ^ (-s) : ℝ) : WithTop ℝ)
        min acc cand)
      ⊤

/-- Leaf DP table initialization `F_ℓ(0) ← 0`, `F_ℓ(1) ← 0`, and `F_ℓ(t) ← +∞` for `2 ≤ t ≤ k`
(**Algorithm 1, lines 798–800**, `Emmerich2026RieszEuclideanAndUltrametric.tex:798-800`). -/
def dpLeafTable (k : ℕ) : List (WithTop ℝ) :=
  (List.range (k + 1)).map fun t ↦ if t ≤ 1 then 0 else ⊤

/-- Postorder bottom-up dynamic program computing `[F_u(0), F_u(1), …, F_u(k)]`
(**Algorithm 1, `\label{alg:ultra-dp}`**,
`Emmerich2026RieszEuclideanAndUltrametric.tex:793-814`). -/
noncomputable def ultrametricDPTable (s : ℝ) (k : ℕ) :
    BinaryUltrametricTree X → List (WithTop ℝ)
  | .leaf _ => dpLeafTable k
  | .node Δ v w => dpCombineTables s Δ k (ultrametricDPTable s k v) (ultrametricDPTable s k w)

/-- **Algorithm 1** root output `F_r(k)` for minimum Riesz `s`-energy
`k`-subset selection on a rooted binary ultrametric tree `T`. -/
noncomputable def ultrametricDP (s : ℝ) (k : ℕ) (T : BinaryUltrametricTree X) : WithTop ℝ :=
  (ultrametricDPTable s k T).getD k ⊤

private theorem foldl_min_eq_finset_inf {β : Type*} [LinearOrder β] [OrderTop β] (f : ℕ → β) :
    ∀ n : ℕ, (List.range n).foldl (fun acc i ↦ min acc (f i)) ⊤ = (Finset.range n).inf f
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_min_eq_finset_inf f n, Finset.range_add_one, Finset.inf_insert, inf_comm]

omit [PseudoMetricSpace X] in
/-- Length of every DP table computed by Algorithm 1 is `k + 1`. -/
@[simp]
theorem length_ultrametricDPTable (s : ℝ) (k : ℕ) :
    ∀ T : BinaryUltrametricTree X, (ultrametricDPTable s k T).length = k + 1
  | .leaf _ => by simp only [ultrametricDPTable, dpLeafTable, List.length_map, List.length_range]
  | .node _ _ _ => by
      simp only [ultrametricDPTable, dpCombineTables, List.length_map, List.length_range]

/-- **Exactness of Algorithm 1**: for every rooted binary ultrametric
tree `T`, exponent `s`, budget `k`, and index `t ≤ k`, entry `t` of `ultrametricDPTable s k T`
equals the exact subtree minimum Riesz `s`-energy `F_T(t) = subtreeMinEnergy s T t`. -/
theorem ultrametricDPTable_getD_eq (s : ℝ) (k : ℕ) :
    ∀ {T : BinaryUltrametricTree X}, T.RepresentsMetric →
      ∀ {t : ℕ}, t ≤ k → (ultrametricDPTable s k T).getD t ⊤ = subtreeMinEnergy s T t
  | .leaf x, _, t, htk => by
      have hlt : t < k + 1 := Nat.lt_succ_of_le htk
      obtain ⟨h0, h1, hge⟩ := ultrametric_recurrence_leaf s x
      simp only [ultrametricDPTable, dpLeafTable, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt, Option.map_some, Option.getD_some]
      rcases t with _ | _ | t'
      · simp only [Nat.zero_le, ↓reduceIte, h0]
      · simp only [le_refl, ↓reduceIte, h1]
      · have hnot : ¬t' + 2 ≤ 1 := by omega
        simp only [hnot, ↓reduceIte, hge (t' + 2) (by omega)]
  | .node Δ v w, hu, t, htk => by
      have hlt : t < k + 1 := Nat.lt_succ_of_le htk
      rw [ultrametric_recurrence_node s Δ v w hu t]
      simp only [ultrametricDPTable, dpCombineTables, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
      rw [foldl_min_eq_finset_inf]
      refine Finset.inf_congr rfl fun tv htv ↦ ?_
      have htv_t : tv ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp htv)
      have ihv := ultrametricDPTable_getD_eq s k hu.2.2.2.1 (htv_t.trans htk)
      have ihw := ultrametricDPTable_getD_eq s k hu.2.2.2.2 ((Nat.sub_le t tv).trans htk)
      simp only [List.getD_eq_getElem?_getD] at ihv ihw
      rw [ihv, ihw]

/-- **Exactness of `ultrametricDP`**: the root value returned by Algorithm 1 equals the exact
minimum Riesz `s`-energy over all `k`-subsets of leaves of `T`. -/
theorem ultrametricDP_eq_subtreeMinEnergy (s : ℝ) (k : ℕ) {T : BinaryUltrametricTree X}
    (hT : T.RepresentsMetric) :
    ultrametricDP s k T = subtreeMinEnergy s T k :=
  ultrametricDPTable_getD_eq s k hT le_rfl

/-- Exact number of inner-loop split evaluations performed by **Algorithm 1**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:803-810`) across the postorder traversal of `T`. -/
def ultrametricDPTimeSteps (k : ℕ) : BinaryUltrametricTree X → ℕ
  | .leaf _ => 0
  | .node _ v w =>
      ultrametricDPTimeSteps k v + ultrametricDPTimeSteps k w +
        ∑ t ∈ Finset.range (k + 1), (t + 1)

/-- Exact total number of DP table entries `F_u(t)` (`0 ≤ t ≤ k`) stored across all nodes `u`
of `T` in **Algorithm 1**. -/
def ultrametricDPSpaceEntries (k : ℕ) : BinaryUltrametricTree X → ℕ
  | .leaf _ => k + 1
  | .node _ v w => (k + 1) + ultrametricDPSpaceEntries k v + ultrametricDPSpaceEntries k w

private theorem two_dvd_mul_succ (a : ℕ) : 2 ∣ a * (a + 1) := by
  rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (r + r + 1), by ring⟩
  · exact ⟨(2 * r + 1) * (r + 1), by ring⟩

private theorem sum_range_add_one_eq (k : ℕ) :
    (∑ t ∈ Finset.range (k + 1), (t + 1)) = (k + 1) * (k + 2) / 2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
        Nat.mul_div_cancel' (two_dvd_mul_succ (m + 1))
      have h2 : 2 * ((m + 1 + 1) * (m + 1 + 2) / 2) = (m + 1 + 1) * (m + 1 + 2) :=
        Nat.mul_div_cancel' (two_dvd_mul_succ (m + 2))
      have hmul : (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
      omega

omit [PseudoMetricSpace X] in
/-- Exact closed form for the inner-loop evaluation count of Algorithm 1:
`(n - 1) * (k + 1) * (k + 2) / 2` on a binary tree with `n` leaves. -/
theorem ultrametricDPTimeSteps_eq (k : ℕ) :
    ∀ T : BinaryUltrametricTree X,
      ultrametricDPTimeSteps k T = T.numInternal * ((k + 1) * (k + 2) / 2)
  | .leaf _ => by simp only [ultrametricDPTimeSteps, BinaryUltrametricTree.numInternal, zero_mul]
  | .node _ v w => by
      simp only [ultrametricDPTimeSteps, BinaryUltrametricTree.numInternal,
        ultrametricDPTimeSteps_eq k v, ultrametricDPTimeSteps_eq k w, sum_range_add_one_eq]
      ring

omit [PseudoMetricSpace X] in
/-- Exact closed form for the DP table space of Algorithm 1: `(2 n - 1) * (k + 1)` entries. -/
theorem ultrametricDPSpaceEntries_eq (k : ℕ) :
    ∀ T : BinaryUltrametricTree X,
      ultrametricDPSpaceEntries k T = T.numNodes * (k + 1)
  | .leaf _ => by simp only [ultrametricDPSpaceEntries, BinaryUltrametricTree.numNodes, one_mul]
  | .node _ v w => by
      simp only [ultrametricDPSpaceEntries, BinaryUltrametricTree.numNodes,
        ultrametricDPSpaceEntries_eq k v, ultrametricDPSpaceEntries_eq k w]
      ring

/-- **Corollary 1**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:617-619, 782-784`): on any rooted binary
ultrametric tree `T` with `n = T.numLeaves` leaves and target cardinality `1 ≤ k ≤ n`,
Algorithm 1 (`ultrametricDP`) computes the exact minimum Riesz `s`-energy over all `k`-subsets of
leaves using `O(n k²)` split evaluations (`≤ 3 * n * k ^ 2`) and `O(n k)` table entries
(`≤ 4 * n * k`). -/
theorem ultrametric_dp_exact_and_complexity [DecidableEq X] (s : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {T : BinaryUltrametricTree X} (hT : T.RepresentsMetric) (hkn : k ≤ T.numLeaves) :
    (∃ S : Finset X, IsMinRieszEnergySubsetIn T.leafFinset s k S ∧
      ultrametricDP s k T = (rieszEnergy s S : WithTop ℝ)) ∧
      ultrametricDPTimeSteps k T ≤ 3 * T.numLeaves * k ^ 2 ∧
      ultrametricDPSpaceEntries k T ≤ 4 * T.numLeaves * k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ultrametricDP_eq_subtreeMinEnergy s k hT]
    exact exists_subset_eq_subtreeMinEnergy s hT hkn
  · rw [ultrametricDPTimeSteps_eq]
    have hint : T.numInternal ≤ T.numLeaves := by
      have := T.numInternal_eq_numLeaves_sub_one
      omega
    have hquad : (k + 1) * (k + 2) / 2 ≤ 3 * k ^ 2 := by
      have h1 : (k + 1) * (k + 2) ≤ 6 * k ^ 2 := by nlinarith
      omega
    calc
      T.numInternal * ((k + 1) * (k + 2) / 2)
          ≤ T.numLeaves * (3 * k ^ 2) := Nat.mul_le_mul hint hquad
      _ = 3 * T.numLeaves * k ^ 2 := by ring
  · rw [ultrametricDPSpaceEntries_eq]
    have hnodes : T.numNodes ≤ 2 * T.numLeaves := by
      have := T.numNodes_eq_two_mul_numLeaves_sub_one
      omega
    have hk1 : k + 1 ≤ 2 * k := by omega
    calc
      T.numNodes * (k + 1) ≤ (2 * T.numLeaves) * (2 * k) := Nat.mul_le_mul hnodes hk1
      _ = 4 * T.numLeaves * k := by ring

end UltrametricRecurrence

/-! ### Appendix A.3: Worked six-taxon abstract ultrametric tree example -/

/-- The six taxa `{a, b, c, d, e, f}` of Appendix A.3
(`Emmerich2026RieszEuclideanAndUltrametric.tex:818-866`). -/
inductive SixTaxon where
  /-- Taxon `a` (first cherry with `b`, height `3.5`, distance `7`). -/
  | a
  /-- Taxon `b` (first cherry with `a`, height `3.5`, distance `7`). -/
  | b
  /-- Taxon `c` (second cherry with `d`, height `4`, distance `8`). -/
  | c
  /-- Taxon `d` (second cherry with `c`, height `4`, distance `8`). -/
  | d
  /-- Taxon `e` (attached at top height `5.5`, distance `11`). -/
  | e
  /-- Taxon `f` (attached at top height `5.5`, distance `11`). -/
  | f
  deriving DecidableEq, Repr

/-- Rooted binary ultrametric tree realizing the six-taxon example of Appendix A.3
(Figure 2, `Emmerich2026RieszEuclideanAndUltrametric.tex:818-856`), with cherry distances
`d(a, b) = 7` (`2 * 3.5`), `d(c, d) = 8` (`2 * 4`), and top-level distance `11` (`2 * 5.5`). -/
def sixTaxonTree : BinaryUltrametricTree SixTaxon :=
  .node 11
    (.node 11
      (.node 7 (.leaf .a) (.leaf .b))
      (.node 8 (.leaf .c) (.leaf .d)))
    (.node 11 (.leaf .e) (.leaf .f))

/-- Pairwise ultrametric distance on `SixTaxon` from Appendix A.3:
`d(a, b) = 7`, `d(c, d) = 8`, and `d(x, y) = 11` for all other distinct pairs. -/
def sixTaxonDist (x y : SixTaxon) : ℝ :=
  if x = y then 0
  else match x, y with
    | .a, .b | .b, .a => 7
    | .c, .d | .d, .c => 8
    | _, _ => 11

/-- Canonical `MetricSpace` on `SixTaxon`. -/
noncomputable instance instMetricSpaceSixTaxon : MetricSpace SixTaxon where
  dist := sixTaxonDist
  dist_self x := by simp only [sixTaxonDist, ↓reduceIte]
  dist_comm x y := by cases x <;> cases y <;> simp only [sixTaxonDist] <;> norm_num
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;> simp only [sixTaxonDist] <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    cases x <;> cases y <;> simp only [sixTaxonDist] at h <;> first | rfl | norm_num at h

/-- `SixTaxon` is an ultrametric space (`IsUltrametricDist`). -/
instance instIsUltrametricDistSixTaxon : IsUltrametricDist SixTaxon where
  dist_triangle_max x y z := by
    cases x <;> cases y <;> cases z <;>
      change sixTaxonDist _ _ ≤ max (sixTaxonDist _ _) (sixTaxonDist _ _) <;>
      simp only [sixTaxonDist] <;> norm_num

/-- `sixTaxonTree` represents the ultrametric on `SixTaxon`. -/
theorem sixTaxonTree_representsMetric : sixTaxonTree.RepresentsMetric := by
  have hcheck : ∀ (l₁ l₂ : List SixTaxon) (Δ : ℝ),
      (∀ x ∈ l₁, ∀ y ∈ l₂, sixTaxonDist x y = Δ) →
      (∀ x ∈ l₁, ∀ y ∈ l₂, dist x y = Δ) := fun _ _ _ h ↦ h
  refine ⟨by norm_num, by decide, hcheck [.a, .b, .c, .d] [.e, .f] 11 ?_,
    ⟨by norm_num, by decide, hcheck [.a, .b] [.c, .d] 11 ?_,
      ⟨by norm_num, by decide, hcheck [.a] [.b] 7 ?_, trivial, trivial⟩,
      ⟨by norm_num, by decide, hcheck [.c] [.d] 8 ?_, trivial, trivial⟩⟩,
    ⟨by norm_num, by decide, hcheck [.e] [.f] 11 ?_, trivial, trivial⟩⟩
  all_goals
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [sixTaxonDist] <;> norm_num

/-- **Appendix A.3 worked example and joint non-vacuity witness**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:848-866`): at `s = 1` on the six-taxon
ultrametric tree, `E_1({a, c, e}) = 3 / 11`, `E_1({a, b, e}) = 25 / 77`, `3 / 11 < 25 / 77`, and
Algorithm 1 returns the exact optimum `F_r(3) = 3 / 11`. -/
theorem sixTaxon_worked_example :
    rieszEnergy 1 ({SixTaxon.a, .c, .e} : Finset SixTaxon) = 3 / 11 ∧
      rieszEnergy 1 ({SixTaxon.a, .b, .e} : Finset SixTaxon) = 25 / 77 ∧
      (3 / 11 : ℝ) < 25 / 77 ∧
      ultrametricDP 1 3 sixTaxonTree = ((3 / 11 : ℝ) : WithTop ℝ) := by
  have heval_pair : ∀ (x y z : SixTaxon), x ≠ y → x ≠ z → y ≠ z →
      rieszEnergy 1 ({x, y, z} : Finset SixTaxon) =
        (sixTaxonDist x y)⁻¹ + (sixTaxonDist x z)⁻¹ + (sixTaxonDist y z)⁻¹ := by
    intro x y z hxy hxz hyz
    have hx_not : x ∉ ({y, z} : Finset SixTaxon) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hxz⟩
    change PaperLib.Metric.rieszEnergy 1 ({x, y, z} : Finset SixTaxon) = _
    rw [PaperLib.Metric.rieszEnergy_insert 1 hx_not,
      PaperLib.Metric.rieszEnergy_pair 1 hyz, Finset.sum_pair hyz]
    change (sixTaxonDist y z) ^ (-(1 : ℝ)) +
        ((sixTaxonDist x y) ^ (-(1 : ℝ)) + (sixTaxonDist x z) ^ (-(1 : ℝ))) = _
    simp only [Real.rpow_neg_one]
    ring
  have hace : rieszEnergy 1 ({SixTaxon.a, .c, .e} : Finset SixTaxon) = 3 / 11 := by
    rw [heval_pair .a .c .e (by decide) (by decide) (by decide)]
    simp only [sixTaxonDist]
    norm_num
  have habe : rieszEnergy 1 ({SixTaxon.a, .b, .e} : Finset SixTaxon) = 25 / 77 := by
    rw [heval_pair .a .b .e (by decide) (by decide) (by decide)]
    simp only [sixTaxonDist]
    norm_num
  refine ⟨hace, habe, by norm_num, ?_⟩
  rw [ultrametricDP_eq_subtreeMinEnergy 1 3 sixTaxonTree_representsMetric,
    subtreeMinEnergy_eq_inf]
  refine le_antisymm ?_ (Finset.le_inf fun S hS ↦ ?_)
  · rw [← hace]
    refine Finset.inf_le (Finset.mem_powersetCard.mpr ⟨by decide, by decide⟩)
  · obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.mp hS
    rw [WithTop.coe_le_coe]
    have hle11 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dist u v ≤ 11 := fun u _ v _ _ ↦ by
      cases u <;> cases v <;> change sixTaxonDist _ _ ≤ 11 <;>
        simp only [sixTaxonDist] <;> norm_num
    have hlb := PaperLib.Metric.choose_mul_rpow_le_rieszEnergy zero_lt_one hle11
    rw [hSc, show Nat.choose 3 2 = 3 by decide, Real.rpow_neg_one] at hlb
    linarith

end Papers.arxiv_2605_04715
