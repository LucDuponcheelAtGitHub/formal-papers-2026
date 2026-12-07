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

public import Papers.arxiv_2607_23155.GeneralBounds

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Caterpillar Halin Spine Structure and Algorithm 2 Counterexample (Section 5, Part 1)

This module constructs the canonical internal spine `CaterpillarSpine H` of any non-wheel
caterpillar Halin graph (`main.tex:855-862`), proves the planar-rotation adjacency property
between the leaves of the root fan center `r` and its spine child `c(r)` (`main.tex:914, 919`),
and constructs an explicit 7-vertex non-wheel caterpillar Halin counterexample
(`algo2Literal_not_isVertexCover_counterexample`) witnessing that excluding `r` from `F` in the
literal statement of Algorithm 2 (`main.tex:884`, `clm:classes_of_same_size` at
`main.tex:926-935`) can produce a `C₂` that is not a vertex cover.
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 1. Spine Structure for Non-Wheel Caterpillar Halin Graphs -/

section SpineStructure

variable {V : Type*}

/-- The internal spine `P(T) = (x₀, x₁, …, x_{len-1})` of a non-wheel caterpillar Halin graph `H`,
rooted at the fan center `r = x₀` with far fan center `f = x_{len-1}` (`main.tex:855-862`). -/
structure CaterpillarSpine (H : HalinGraph V) where
  /-- Number of internal (spine) vertices `|P(T)|`. -/
  len : ℕ
  /-- Non-wheel assumption: at least two spine vertices. -/
  two_le_len : 2 ≤ len
  /-- Bijective ordering of the internal vertices along the spine, starting at `r = vert 0`. -/
  vert : Fin len → V
  /-- Distinct indices give distinct spine vertices. -/
  vert_injective : Function.Injective vert
  /-- The range of `vert` is precisely the set of internal vertices of `H.tree`. -/
  isTreeInternal_iff_mem_range : ∀ v : V, IsTreeInternal H.tree v ↔ v ∈ Set.range vert
  /-- Tree adjacency among spine vertices is exactly consecutive indexing. -/
  tree_adj_vert_iff : ∀ a b : Fin len,
    H.tree.Adj (vert a) (vert b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val

/-- Root index `0` on the spine (`r`). -/
@[expose] def CaterpillarSpine.rootIdx {H : HalinGraph V} (sp : CaterpillarSpine H) : Fin sp.len :=
  ⟨0, by have := sp.two_le_len; omega⟩

/-- Child-of-root index `1` on the spine (`c(r)`). -/
@[expose] def CaterpillarSpine.childRootIdx {H : HalinGraph V} (sp : CaterpillarSpine H) :
    Fin sp.len :=
  ⟨1, by have := sp.two_le_len; omega⟩

/-- Far endpoint index `len - 1` on the spine (`f`). -/
@[expose] def CaterpillarSpine.farIdx {H : HalinGraph V} (sp : CaterpillarSpine H) : Fin sp.len :=
  ⟨sp.len - 1, by have := sp.two_le_len; omega⟩

/-- Root fan center `r = vert 0`. -/
@[expose] def CaterpillarSpine.root {H : HalinGraph V} (sp : CaterpillarSpine H) : V :=
  sp.vert sp.rootIdx

/-- Spine child `c(r) = vert 1` of the root fan center `r`. -/
@[expose] def CaterpillarSpine.childRoot {H : HalinGraph V} (sp : CaterpillarSpine H) : V :=
  sp.vert sp.childRootIdx

/-- Far fan center `f = vert (len - 1)`. -/
@[expose] def CaterpillarSpine.far {H : HalinGraph V} (sp : CaterpillarSpine H) : V :=
  sp.vert sp.farIdx

@[simp] theorem CaterpillarSpine.val_rootIdx {H : HalinGraph V} (sp : CaterpillarSpine H) :
    sp.rootIdx.val = 0 := rfl

@[simp] theorem CaterpillarSpine.val_childRootIdx {H : HalinGraph V} (sp : CaterpillarSpine H) :
    sp.childRootIdx.val = 1 := rfl

@[simp] theorem CaterpillarSpine.val_farIdx {H : HalinGraph V} (sp : CaterpillarSpine H) :
    sp.farIdx.val = sp.len - 1 := rfl

/-- Every spine vertex is an internal vertex of `H.tree`. -/
theorem CaterpillarSpine.isTreeInternal_vert {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) : IsTreeInternal H.tree (sp.vert i) :=
  (sp.isTreeInternal_iff_mem_range (sp.vert i)).mpr ⟨i, rfl⟩

/-- No spine vertex is a leaf of `H.tree`. -/
theorem CaterpillarSpine.not_isTreeLeaf_vert {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) : ¬ IsTreeLeaf H.tree (sp.vert i) :=
  fun hl ↦ not_isTreeInternal_of_isTreeLeaf hl (sp.isTreeInternal_vert i)

/-- Every spine vertex is distinct from every outer-cycle vertex. -/
theorem CaterpillarSpine.vert_ne_cycle {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) (t : ZMod H.cycleLen) : sp.vert i ≠ H.cycle t := by
  intro heq
  exact sp.not_isTreeLeaf_vert i (heq ▸ H.isTreeLeaf_cycle t)

/-- `r ≠ f` on a non-wheel caterpillar spine. -/
theorem CaterpillarSpine.root_ne_far {H : HalinGraph V} (sp : CaterpillarSpine H) :
    sp.root ≠ sp.far := by
  intro h
  have := congrArg Fin.val (sp.vert_injective h)
  dsimp [CaterpillarSpine.rootIdx, CaterpillarSpine.farIdx] at this
  have := sp.two_le_len
  omega

/-- Consecutive spine vertices `vert i` and `vert (i + 1)` are adjacent in `H.tree`. -/
theorem CaterpillarSpine.tree_adj_succ {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) (hi : i.val + 1 < sp.len) :
    H.tree.Adj (sp.vert i) (sp.vert ⟨i.val + 1, hi⟩) :=
  (sp.tree_adj_vert_iff i ⟨i.val + 1, hi⟩).mpr (Or.inl rfl)

/-- Consecutive spine vertices `vert i` and `vert (i - 1)` are adjacent in `H.tree`. -/
theorem CaterpillarSpine.tree_adj_pred {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) (hi : 0 < i.val) :
    H.tree.Adj (sp.vert i) (sp.vert ⟨i.val - 1, by omega⟩) :=
  (sp.tree_adj_vert_iff i ⟨i.val - 1, by omega⟩).mpr (Or.inr (by dsimp only; omega))

/-- Consecutive spine vertices `vert i` and `vert (i + 1)` are adjacent in `H.graph`. -/
theorem CaterpillarSpine.graph_adj_succ {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) (hi : i.val + 1 < sp.len) :
    H.graph.Adj (sp.vert i) (sp.vert ⟨i.val + 1, hi⟩) :=
  H.graph_adj_of_tree (sp.tree_adj_succ i hi)

/-- Consecutive spine vertices `vert i` and `vert (i - 1)` are adjacent in `H.graph`. -/
theorem CaterpillarSpine.graph_adj_pred {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) (hi : 0 < i.val) :
    H.graph.Adj (sp.vert i) (sp.vert ⟨i.val - 1, by omega⟩) :=
  H.graph_adj_of_tree (sp.tree_adj_pred i hi)

/-- Exact classification of neighbors of a spine vertex `vert i` in `H.graph`. -/
theorem CaterpillarSpine.graph_adj_vert_cases {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) {w : V} (hadj : H.graph.Adj (sp.vert i) w) :
    (∃ hi : 0 < i.val, w = sp.vert ⟨i.val - 1, by omega⟩) ∨
    (∃ hi : i.val + 1 < sp.len, w = sp.vert ⟨i.val + 1, hi⟩) ∨
    (∃ t : ZMod H.cycleLen, w = H.cycle t ∧ H.tree.Adj (sp.vert i) (H.cycle t)) := by
  rcases H.graph_adj.mp hadj with ht | hc
  · rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
    · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
      exact Or.inr (Or.inr ⟨t, rfl, ht⟩)
    · obtain ⟨j, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
      rcases (sp.tree_adj_vert_iff i j).mp ht with h1 | h2
      · right; left
        refine ⟨by omega, congrArg sp.vert (Fin.ext (by dsimp only; omega))⟩
      · left
        refine ⟨by omega, congrArg sp.vert (Fin.ext (by dsimp only; omega))⟩
  · exfalso
    rcases cycleAdj_iff.mp hc with ⟨t, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact sp.vert_ne_cycle i t h1
    · exact sp.vert_ne_cycle i (t + 1) h1

/-- The root spine vertex `r = vert 0` is a fan center (`main.tex:859`). -/
theorem CaterpillarSpine.isFanCenter_root {H : HalinGraph V} (sp : CaterpillarSpine H) :
    H.IsFanCenter sp.root := by
  rw [H.isFanCenter_iff]
  refine ⟨sp.isTreeInternal_vert sp.rootIdx, fun u₁ u₂ hu₁ ha₁ hu₂ ha₂ ↦ ?_⟩
  obtain ⟨j₁, rfl⟩ := (sp.isTreeInternal_iff_mem_range u₁).mp hu₁
  obtain ⟨j₂, rfl⟩ := (sp.isTreeInternal_iff_mem_range u₂).mp hu₂
  have h1 := (sp.tree_adj_vert_iff sp.rootIdx j₁).mp ha₁
  have h2 := (sp.tree_adj_vert_iff sp.rootIdx j₂).mp ha₂
  dsimp [CaterpillarSpine.rootIdx] at h1 h2
  exact congrArg sp.vert (Fin.ext (by omega))

/-- The far spine vertex `f = vert (len - 1)` is a fan center (`main.tex:859`). -/
theorem CaterpillarSpine.isFanCenter_far {H : HalinGraph V} (sp : CaterpillarSpine H) :
    H.IsFanCenter sp.far := by
  rw [H.isFanCenter_iff]
  refine ⟨sp.isTreeInternal_vert sp.farIdx, fun u₁ u₂ hu₁ ha₁ hu₂ ha₂ ↦ ?_⟩
  obtain ⟨j₁, rfl⟩ := (sp.isTreeInternal_iff_mem_range u₁).mp hu₁
  obtain ⟨j₂, rfl⟩ := (sp.isTreeInternal_iff_mem_range u₂).mp hu₂
  have h1 := (sp.tree_adj_vert_iff sp.farIdx j₁).mp ha₁
  have h2 := (sp.tree_adj_vert_iff sp.farIdx j₂).mp ha₂
  dsimp [CaterpillarSpine.farIdx] at h1 h2
  have := sp.two_le_len
  exact congrArg sp.vert (Fin.ext (by omega))

/-- Every spine vertex has at least one cycle (leaf) neighbor in `H.tree`. -/
theorem CaterpillarSpine.exists_leaf_of_vert {H : HalinGraph V} (sp : CaterpillarSpine H)
    (i : Fin sp.len) : ∃ t : ZMod H.cycleLen, H.tree.Adj (sp.vert i) (H.cycle t) := by
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, ha₁, ha₂, ha₃⟩ :=
    H.no_deg_two (sp.vert i) (sp.isTreeInternal_vert i)
  by_contra hno
  push Not at hno
  have hint : ∀ w, H.tree.Adj (sp.vert i) w → ∃ j : Fin sp.len,
      w = sp.vert j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    intro w hw
    rcases H.isTreeLeaf_or_isTreeInternal w with hlw | hiw
    · obtain ⟨t, rfl⟩ := (H.isTreeLeaf_iff_mem_range w).mp hlw
      exact absurd hw (hno t)
    · obtain ⟨j, rfl⟩ := (sp.isTreeInternal_iff_mem_range w).mp hiw
      exact ⟨j, rfl, (sp.tree_adj_vert_iff i j).mp hw⟩
  obtain ⟨j₁, rfl, hj₁⟩ := hint w₁ ha₁
  obtain ⟨j₂, rfl, hj₂⟩ := hint w₂ ha₂
  obtain ⟨j₃, rfl, hj₃⟩ := hint w₃ ha₃
  have h12' : j₁.val ≠ j₂.val := fun h ↦ h12 (congrArg sp.vert (Fin.ext h))
  have h13' : j₁.val ≠ j₃.val := fun h ↦ h13 (congrArg sp.vert (Fin.ext h))
  have h23' : j₂.val ≠ j₃.val := fun h ↦ h23 (congrArg sp.vert (Fin.ext h))
  omega

/-- The root fan center `r` has at least two distinct cycle neighbors in `H.tree`. -/
theorem CaterpillarSpine.exists_two_leaves_of_root [Finite V] {H : HalinGraph V}
    (sp : CaterpillarSpine H) :
    ∃ t₁ t₂ : ZMod H.cycleLen, t₁ ≠ t₂ ∧
      H.tree.Adj sp.root (H.cycle t₁) ∧ H.tree.Adj sp.root (H.cycle t₂) := by
  obtain ⟨i, h1, h2⟩ := H.fanCenter_exists_two_consec_leaves sp.isFanCenter_root
  refine ⟨i, i + 1, ?_, h1, h2⟩
  intro heq
  have h0 : (1 : ZMod H.cycleLen) = 0 := by
    have := congrArg (· - i) heq; simpa using this.symm
  exact H.one_ne_zero_zmod h0

/-- The far fan center `f` has at least two distinct cycle neighbors in `H.tree`. -/
theorem CaterpillarSpine.exists_two_leaves_of_far [Finite V] {H : HalinGraph V}
    (sp : CaterpillarSpine H) :
    ∃ t₁ t₂ : ZMod H.cycleLen, t₁ ≠ t₂ ∧
      H.tree.Adj sp.far (H.cycle t₁) ∧ H.tree.Adj sp.far (H.cycle t₂) := by
  obtain ⟨i, h1, h2⟩ := H.fanCenter_exists_two_consec_leaves sp.isFanCenter_far
  refine ⟨i, i + 1, ?_, h1, h2⟩
  intro heq
  have h0 : (1 : ZMod H.cycleLen) = 0 := by
    have := congrArg (· - i) heq; simpa using this.symm
  exact H.one_ne_zero_zmod h0

private lemma rot_apply_inv {T : SimpleGraph V} (rot : PlanarRotation T) (d : T.Dart) :
    rot.rot (rot.rot⁻¹ d) = d := by
  rw [Equiv.Perm.inv_def]; exact rot.rot.apply_symm_apply d

private lemma rot_inv_apply {T : SimpleGraph V} (rot : PlanarRotation T) (d : T.Dart) :
    rot.rot⁻¹ (rot.rot d) = d := by
  rw [Equiv.Perm.inv_def]; exact rot.rot.symm_apply_apply d

private lemma rot_inv_fst {T : SimpleGraph V} (rot : PlanarRotation T) (d : T.Dart) :
    (rot.rot⁻¹ d).fst = d.fst := by
  have h := rot.fst_rot (rot.rot⁻¹ d)
  rw [rot_apply_inv] at h
  exact h.symm

private lemma rot_ne_self_of_three_neighbors {T : SimpleGraph V} (rot : PlanarRotation T)
    (d : T.Dart) (w₁ w₂ w₃ : V) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : T.Adj d.fst w₁) (ha₂ : T.Adj d.fst w₂) (ha₃ : T.Adj d.fst w₃) :
    rot.rot d ≠ d ∧ rot.rot⁻¹ d ≠ d ∧ rot.rot d ≠ rot.rot⁻¹ d := by
  have hfix : ∀ d' : T.Dart, rot.rot d' = d' → ∀ d'' : T.Dart, d''.fst = d'.fst → d'' = d' := by
    intro d' hfix' d'' hfst
    obtain ⟨k, hk⟩ := rot.sameCycle_of_fst_eq d' d'' hfst.symm
    have hinv_fix : rot.rot⁻¹ d' = d' := by
      have h := congrArg (fun x ↦ rot.rot⁻¹ x) hfix'
      rw [rot_inv_apply] at h
      exact h.symm
    have hpow : ∀ z : ℤ, (rot.rot ^ z) d' = d' := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by ring, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, ih, hfix']
      | pred n ih =>
        rw [show (-(n : ℤ) - 1) = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih, hinv_fix]
    exact hk.symm.trans (hpow k)
  have hord2 : rot.rot (rot.rot d) = d →
      ∀ d'' : T.Dart, d''.fst = d.fst → d'' = d ∨ d'' = rot.rot d := by
    intro hsq d'' hfst
    obtain ⟨k, hk⟩ := rot.sameCycle_of_fst_eq d d'' hfst.symm
    have hinv1 : rot.rot⁻¹ d = rot.rot d := by
      have h := congrArg (fun x ↦ rot.rot⁻¹ x) hsq
      rw [rot_inv_apply] at h
      exact h.symm
    have hinv2 : rot.rot⁻¹ (rot.rot d) = d := rot_inv_apply rot d
    have hpow : ∀ z : ℤ, (rot.rot ^ z) d = d ∨ (rot.rot ^ z) d = rot.rot d := by
      intro z
      induction z using Int.induction_on with
      | zero => left; simp
      | succ n ih =>
        rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h, hsq]
      | pred n ih =>
        rw [show (-(n : ℤ) - 1) = (-1 : ℤ) + (-(n : ℤ)) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h, hinv1]
        · left; rw [h, hinv2]
    rw [← hk]
    exact hpow k
  let d₁ : T.Dart := ⟨(d.fst, w₁), ha₁⟩
  let d₂ : T.Dart := ⟨(d.fst, w₂), ha₂⟩
  let d₃ : T.Dart := ⟨(d.fst, w₃), ha₃⟩
  have hne12 : d₁ ≠ d₂ := fun h ↦ h12 (congrArg (fun x : T.Dart ↦ x.snd) h)
  have hne13 : d₁ ≠ d₃ := fun h ↦ h13 (congrArg (fun x : T.Dart ↦ x.snd) h)
  have hne23 : d₂ ≠ d₃ := fun h ↦ h23 (congrArg (fun x : T.Dart ↦ x.snd) h)
  have h1 : rot.rot d ≠ d := by
    intro h
    exact hne12 ((hfix d h d₁ rfl).trans (hfix d h d₂ rfl).symm)
  have h2 : rot.rot⁻¹ d ≠ d := by
    intro h
    have h' : d = rot.rot d := by
      have h1 := congrArg (fun x ↦ rot.rot x) h
      rwa [rot_apply_inv] at h1
    exact h1 h'.symm
  have h3 : rot.rot d ≠ rot.rot⁻¹ d := by
    intro h
    have hsq : rot.rot (rot.rot d) = d := by
      have h1 := congrArg (fun x ↦ rot.rot x) h
      rwa [rot_apply_inv] at h1
    rcases hord2 hsq d₁ rfl with h1a | h1b <;>
    rcases hord2 hsq d₂ rfl with h2a | h2b <;>
    rcases hord2 hsq d₃ rfl with h3a | h3b
    · exact hne12 (h1a.trans h2a.symm)
    · exact hne12 (h1a.trans h2a.symm)
    · exact hne13 (h1a.trans h3a.symm)
    · exact hne23 (h2b.trans h3b.symm)
    · exact hne23 (h2a.trans h3a.symm)
    · exact hne13 (h1b.trans h3b.symm)
    · exact hne12 (h1b.trans h2b.symm)
    · exact hne12 (h1b.trans h2b.symm)
  exact ⟨h1, h2, h3⟩

/-- Planar-rotation boundary property (`main.tex:914, 919`): the spine child `c(r)` of the root
fan center `r` has a cycle neighbor `c_t` immediately adjacent along `C` to two consecutive cycle
neighbors of `r`. -/
theorem CaterpillarSpine.exists_childRoot_leaf_consec_root_leaves {H : HalinGraph V}
    (sp : CaterpillarSpine H) :
    ∃ t : ZMod H.cycleLen,
      H.tree.Adj sp.childRoot (H.cycle t) ∧
      ((H.tree.Adj sp.root (H.cycle (t + 1)) ∧ H.tree.Adj sp.root (H.cycle (t + 2))) ∨
       (H.tree.Adj sp.root (H.cycle (t - 1)) ∧ H.tree.Adj sp.root (H.cycle (t - 2)))) := by
  have hru : H.tree.Adj sp.root sp.childRoot := sp.tree_adj_succ sp.rootIdx sp.two_le_len
  let d_ru : H.tree.Dart := ⟨(sp.root, sp.childRoot), hru⟩
  let d_ur : H.tree.Dart := d_ru.symm
  obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, hra1, hra2, hra3⟩ :=
    H.no_deg_two sp.root (sp.isTreeInternal_vert sp.rootIdx)
  obtain ⟨hr_ne1, hr_ne2, hr_ne3⟩ :=
    rot_ne_self_of_three_neighbors H.rot d_ru r₁ r₂ r₃ hr12 hr13 hr23 hra1 hra2 hra3
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hua1, hua2, hua3⟩ :=
    H.no_deg_two sp.childRoot (sp.isTreeInternal_vert sp.childRootIdx)
  obtain ⟨hu_ne1, hu_ne2, hu_ne3⟩ :=
    rot_ne_self_of_three_neighbors H.rot d_ur u₁ u₂ u₃ hu12 hu13 hu23 hua1 hua2 hua3
  have hr_leaf_of_ne : ∀ d : H.tree.Dart, d.fst = sp.root → d ≠ d_ru →
      IsTreeLeaf H.tree d.snd := by
    intro d hfst hne
    rcases H.isTreeLeaf_or_isTreeInternal d.snd with hl | hint
    · exact hl
    · exfalso
      have heq : d.snd = sp.childRoot :=
        sp.isFanCenter_root.eq_of_adj_internal hint (hfst ▸ d.adj)
          (sp.isTreeInternal_vert sp.childRootIdx) hru
      exact hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst heq))
  let d₁ := H.rot.rot d_ru
  let d₂ := H.rot.rot d₁
  have hd₁_fst : d₁.fst = sp.root := H.rot.fst_rot d_ru
  have hd₂_fst : d₂.fst = sp.root := (H.rot.fst_rot d₁).trans hd₁_fst
  have hd₂_ne : d₂ ≠ d_ru := by
    intro h
    have h1 := congrArg (fun x ↦ H.rot.rot⁻¹ x) h
    rw [rot_inv_apply] at h1
    exact hr_ne3 h1
  obtain ⟨i₁, hi₁⟩ := (H.isTreeLeaf_iff_mem_range d₁.snd).mp (hr_leaf_of_ne d₁ hd₁_fst hr_ne1)
  obtain ⟨i₂, hi₂⟩ := (H.isTreeLeaf_iff_mem_range d₂.snd).mp (hr_leaf_of_ne d₂ hd₂_fst hd₂_ne)
  have hi₂_eq : i₂ = i₁ + 1 := H.cycle_succ_of_rot_leaf d₁ i₁ i₂ hi₁.symm hi₂.symm
  let dl := H.rot.rot⁻¹ d_ru
  let dp := H.rot.rot⁻¹ dl
  have hdl_fst : dl.fst = sp.root := rot_inv_fst H.rot d_ru
  have hdp_fst : dp.fst = sp.root := (rot_inv_fst H.rot dl).trans hdl_fst
  have hdp_ne : dp ≠ d_ru := by
    intro h
    have h1 := congrArg (fun x ↦ H.rot.rot x) h
    rw [rot_apply_inv] at h1
    exact hr_ne3 h1.symm
  obtain ⟨il, hil⟩ := (H.isTreeLeaf_iff_mem_range dl.snd).mp (hr_leaf_of_ne dl hdl_fst hr_ne2)
  obtain ⟨ip, hip⟩ := (H.isTreeLeaf_iff_mem_range dp.snd).mp (hr_leaf_of_ne dp hdp_fst hdp_ne)
  have hrot_dp : H.rot.rot dp = dl := rot_apply_inv H.rot dl
  have hil_eq : il = ip + 1 :=
    H.cycle_succ_of_rot_leaf dp ip il hip.symm (by rw [hrot_dp]; exact hil.symm)
  let du_next := H.rot.rot d_ur
  let du_prev := H.rot.rot⁻¹ d_ur
  have hnext_fst : du_next.fst = sp.childRoot := H.rot.fst_rot d_ur
  have hprev_fst : du_prev.fst = sp.childRoot := rot_inv_fst H.rot d_ur
  have hleaf_or : IsTreeLeaf H.tree du_next.snd ∨ IsTreeLeaf H.tree du_prev.snd := by
    by_contra hboth
    push Not at hboth
    have hint1 : IsTreeInternal H.tree du_next.snd :=
      (H.isTreeInternal_iff_not_isTreeLeaf _).mpr hboth.1
    have hint2 : IsTreeInternal H.tree du_prev.snd :=
      (H.isTreeInternal_iff_not_isTreeLeaf _).mpr hboth.2
    obtain ⟨j₁, hj₁⟩ := (sp.isTreeInternal_iff_mem_range _).mp hint1
    obtain ⟨j₂, hj₂⟩ := (sp.isTreeInternal_iff_mem_range _).mp hint2
    have hadj1 : H.tree.Adj (sp.vert sp.childRootIdx) (sp.vert j₁) := by
      change H.tree.Adj sp.childRoot (sp.vert j₁)
      rw [hj₁]; exact hnext_fst ▸ du_next.adj
    have hadj2 : H.tree.Adj (sp.vert sp.childRootIdx) (sp.vert j₂) := by
      change H.tree.Adj sp.childRoot (sp.vert j₂)
      rw [hj₂]; exact hprev_fst ▸ du_prev.adj
    have h1 := (sp.tree_adj_vert_iff sp.childRootIdx j₁).mp hadj1
    have h2 := (sp.tree_adj_vert_iff sp.childRootIdx j₂).mp hadj2
    dsimp [CaterpillarSpine.childRootIdx] at h1 h2
    have hj1_ne0 : j₁.val ≠ 0 := by
      intro hz
      have hsr : du_next.snd = sp.root := hj₁.symm.trans (congrArg sp.vert (Fin.ext hz))
      exact hu_ne1 (SimpleGraph.Dart.ext _ _ (Prod.ext hnext_fst hsr))
    have hj2_ne0 : j₂.val ≠ 0 := by
      intro hz
      have hsr : du_prev.snd = sp.root := hj₂.symm.trans (congrArg sp.vert (Fin.ext hz))
      exact hu_ne2 (SimpleGraph.Dart.ext _ _ (Prod.ext hprev_fst hsr))
    have hjeq : j₁ = j₂ := Fin.ext (by omega)
    have hdeq : du_next = du_prev :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (hnext_fst.trans hprev_fst.symm)
        (hj₁.symm.trans (congrArg sp.vert hjeq |>.trans hj₂)))
    exact hu_ne3 hdeq
  have hfp3_step : ∀ (a : H.tree.Dart) (ta tb : ZMod H.cycleLen),
      a.fst = H.cycle ta →
      H.rot.facePerm a = a.symm →
      ¬ IsTreeLeaf H.tree a.snd →
      ¬ IsTreeLeaf H.tree ((H.rot.facePerm ^ 2) a).fst →
      ((H.rot.facePerm ^ 3) a).fst = H.cycle tb →
      tb = ta + 1 := by
    intro a ta tb hafst hfp1 hnl1 hnl2 hfp3
    obtain ⟨k, hk0, hkfst, hmid⟩ := H.cycle_respects_rot ta a hafst
    have hk_ne1 : k ≠ 1 := by
      rintro rfl; rw [pow_one, hfp1] at hkfst
      change a.snd = H.cycle (ta + 1) at hkfst
      exact hnl1 (hkfst.symm ▸ H.isTreeLeaf_cycle (ta + 1))
    have hk_ne2 : k ≠ 2 := by
      rintro rfl; exact hnl2 (hkfst ▸ H.isTreeLeaf_cycle (ta + 1))
    have hk_le3 : k ≤ 3 := by
      by_contra hgt; push Not at hgt
      exact hmid 3 (by omega) hgt (hfp3 ▸ H.isTreeLeaf_cycle tb)
    have hk3 : k = 3 := by omega
    subst hk3
    exact H.cycle_injective (hfp3.symm.trans hkfst)
  have hnot_root : ¬ IsTreeLeaf H.tree sp.root := sp.not_isTreeLeaf_vert sp.rootIdx
  have hnot_child : ¬ IsTreeLeaf H.tree sp.childRoot := sp.not_isTreeLeaf_vert sp.childRootIdx
  rcases hleaf_or with hnext_leaf | hprev_leaf
  · obtain ⟨t, ht⟩ := (H.isTreeLeaf_iff_mem_range du_next.snd).mp hnext_leaf
    have hfp1 : H.rot.facePerm dl.symm = dl := by
      rw [PlanarRotation.facePerm_apply,
        H.rot_leaf_dart_eq_self dl.symm (by simpa [← hil] using H.isTreeLeaf_cycle il),
        Dart.symm_symm]
    have hfp2 : (H.rot.facePerm ^ 2) dl.symm = d_ur := by
      rw [pow_two, Equiv.Perm.mul_apply, hfp1, PlanarRotation.facePerm_apply]
      rw [rot_apply_inv]
    have hfp3 : (H.rot.facePerm ^ 3) dl.symm = du_next.symm := by
      rw [pow_succ', Equiv.Perm.mul_apply, hfp2, PlanarRotation.facePerm_apply]
    have ht_eq : t = il + 1 := hfp3_step dl.symm il t (by simpa using hil.symm) hfp1
      (by simpa [hdl_fst] using hnot_root)
      (by rw [hfp2]; exact hnot_child)
      (by rw [hfp3]; simpa using ht.symm)
    refine ⟨t, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [ht]; exact hnext_fst ▸ du_next.adj
    · have h1 : t - 1 = il := by rw [ht_eq]; ring
      rw [h1, hil]; exact hdl_fst ▸ dl.adj
    · have h2 : t - 2 = ip := by rw [ht_eq, hil_eq]; ring
      rw [h2, hip]; exact hdp_fst ▸ dp.adj
  · obtain ⟨t, ht⟩ := (H.isTreeLeaf_iff_mem_range du_prev.snd).mp hprev_leaf
    have hfp1 : H.rot.facePerm du_prev.symm = du_prev := by
      rw [PlanarRotation.facePerm_apply,
        H.rot_leaf_dart_eq_self du_prev.symm (by simpa [← ht] using H.isTreeLeaf_cycle t),
        Dart.symm_symm]
    have hfp2 : (H.rot.facePerm ^ 2) du_prev.symm = d_ru := by
      rw [pow_two, Equiv.Perm.mul_apply, hfp1, PlanarRotation.facePerm_apply]
      rw [rot_apply_inv]; exact Dart.symm_symm d_ru
    have hfp3 : (H.rot.facePerm ^ 3) du_prev.symm = d₁.symm := by
      rw [pow_succ', Equiv.Perm.mul_apply, hfp2, PlanarRotation.facePerm_apply]
    have hi₁_eq : i₁ = t + 1 := hfp3_step du_prev.symm t i₁ (by simpa using ht.symm) hfp1
      (by simpa [hprev_fst] using hnot_child)
      (by rw [hfp2]; exact hnot_root)
      (by rw [hfp3]; simpa using hi₁.symm)
    refine ⟨t, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [ht]; exact hprev_fst ▸ du_prev.adj
    · rw [← hi₁_eq, hi₁]; exact hd₁_fst ▸ d₁.adj
    · have h2 : t + 2 = i₂ := by rw [hi₂_eq, hi₁_eq]; ring
      rw [h2, hi₂]; exact hd₂_fst ▸ d₂.adj

end SpineStructure

/-! ### 2. Construction of `CaterpillarSpine` from `IsCaterpillarTree` -/

section SpineExistence

variable {V : Type*}

/-- Subpath between two vertices on a path `p` lies wholly inside `p.support`. -/
private lemma subpath_support_subset {T : SimpleGraph V} {a b u v : V} {p : T.Walk a b}
    (hp : p.IsPath) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : T.Walk u v, q.IsPath ∧ ∀ z ∈ q.support, z ∈ p.support := by
  classical
  let p₁ := p.takeUntil u hu
  let p₂ := p.dropUntil u hu
  have hp_eq : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hu
  have hmem_or : v ∈ p₁.support ∨ v ∈ p₂.support := by
    have hv' : v ∈ (p₁.append p₂).support := hp_eq.symm ▸ hv
    rw [SimpleGraph.Walk.support_append] at hv'
    rcases List.mem_append.mp hv' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hmem_or with hv1 | hv2
  · have hp₁ : p₁.IsPath := hp.takeUntil hu
    refine ⟨(p₁.dropUntil v hv1).reverse, (hp₁.dropUntil hv1).reverse, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    have h1 := SimpleGraph.Walk.support_dropUntil_subset_support p₁ hv1 hz
    exact SimpleGraph.Walk.support_takeUntil_subset_support p hu h1
  · have hp₂ : p₂.IsPath := hp.dropUntil hu
    refine ⟨p₂.takeUntil v hv2, hp₂.takeUntil hv2, fun z hz ↦ ?_⟩
    have h1 := SimpleGraph.Walk.support_takeUntil_subset_support p₂ hv2 hz
    exact SimpleGraph.Walk.support_dropUntil_subset_support p hu h1

/-- Every internal vertex of a caterpillar tree lies on any dominating path. -/
private lemma mem_support_of_isTreeInternal_of_dominating {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    (hdom : ∀ v : V, v ∈ p.support ∨ ∃ u ∈ p.support, T.Adj v u)
    {v : V} (hv : IsTreeInternal T v) : v ∈ p.support := by
  by_contra hv_not
  obtain ⟨u, hu_mem, hvu⟩ := (hdom v).resolve_left hv_not
  rcases isTreeInternal_iff.mp hv with ⟨w₁, w₂, hne12, ha1, ha2⟩
  obtain ⟨w, hwu, hvw⟩ : ∃ w : V, w ≠ u ∧ T.Adj v w := by
    by_cases h1 : w₁ = u
    · exact ⟨w₂, fun h ↦ hne12 (h1.trans h.symm), ha2⟩
    · exact ⟨w₁, h1, ha1⟩
  have hne_vu : v ≠ u := T.ne_of_adj hvu
  have hne_vw : v ≠ w := T.ne_of_adj hvw
  by_cases hw_mem : w ∈ p.support
  · obtain ⟨q, hq_path, hq_sub⟩ := subpath_support_subset hp hu_mem hw_mem
    let r : T.Walk u w := Walk.cons hvu.symm (Walk.cons hvw Walk.nil)
    have hr_path : r.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [r, hne_vu.symm, hwu.symm, hne_vw]
    have hqr : q = r := hT.existsUnique_path u w |>.unique hq_path hr_path
    have hv_in_q : v ∈ q.support := by rw [hqr]; simp [r]
    exact hv_not (hq_sub v hv_in_q)
  · obtain ⟨u', hu'_mem, hwu'⟩ := (hdom w).resolve_left hw_mem
    have hne_wu' : w ≠ u' := T.ne_of_adj hwu'
    have hne_vu' : v ≠ u' := fun h ↦ hv_not (h ▸ hu'_mem)
    by_cases hu_eq : u' = u
    · subst hu_eq
      let q₁ : T.Walk u' w := Walk.cons hwu'.symm Walk.nil
      let q₂ : T.Walk u' w := Walk.cons hvu.symm (Walk.cons hvw Walk.nil)
      have hq₁ : q₁.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp [q₁, hne_wu'.symm]
      have hq₂ : q₂.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp [q₂, hne_vu'.symm, hne_wu'.symm, hne_vw]
      have heq := (hT.existsUnique_path u' w).unique hq₁ hq₂
      have hlen := congrArg Walk.length heq
      simp [q₁, q₂] at hlen
    · obtain ⟨q, hq_path, hq_sub⟩ := subpath_support_subset hp hu_mem hu'_mem
      let r : T.Walk u u' := Walk.cons hvu.symm (Walk.cons hvw (Walk.cons hwu' Walk.nil))
      have hr_path : r.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [r, hne_vu.symm, hwu.symm, Ne.symm hu_eq, hne_vw, hne_vu', hne_wu']
      have hqr : q = r := (hT.existsUnique_path u u').unique hq_path hr_path
      have hv_in_q : v ∈ q.support := by rw [hqr]; simp [r]
      exact hv_not (hq_sub v hv_in_q)

/-- Every non-wheel caterpillar Halin graph admits a canonical `CaterpillarSpine`. -/
theorem exists_caterpillarSpine [Fintype V] (H : HalinGraph V)
    (hcat : IsCaterpillarTree H.tree) (h2 : 2 ≤ H.internalFinset.card) :
    Nonempty (CaterpillarSpine H) := by
  classical
  rcases isCaterpillarTree_iff.mp hcat with ⟨_, a, b, p, hp, hdom⟩
  let L := p.support
  have hL_len : L.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hnodup : L.Nodup := hp.support_nodup
  have hint_mem : ∀ v : V, IsTreeInternal H.tree v → v ∈ L :=
    fun _ hv ↦ mem_support_of_isTreeInternal_of_dominating H.isTree hp hdom hv
  let idxs : Finset ℕ := (Finset.range L.length).filter fun k ↦
    if hk : k < L.length then IsTreeInternal H.tree L[k] else False
  have hidxs_ne : idxs.Nonempty := by
    obtain ⟨v, hv⟩ := H.exists_internal
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hint_mem v hv)
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩⟩
    simp only [hk, ↓reduceDIte, hkv]; exact hv
  have hidxs_card : 2 ≤ idxs.card := by
    have hsub : H.internalFinset ⊆ idxs.image (fun k ↦ if hk : k < L.length then L[k] else a) := by
      intro v hv
      have hv_int : IsTreeInternal H.tree v := (H.mem_internalFinset_iff v).mp hv
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hint_mem v hv_int)
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, ?_⟩
      · simp only [hk, ↓reduceDIte, hkv]; exact hv_int
      · simp only [hk, ↓reduceDIte, hkv]
    calc 2 ≤ H.internalFinset.card := h2
      _ ≤ (idxs.image _).card := Finset.card_le_card hsub
      _ ≤ idxs.card := Finset.card_image_le
  let lo := idxs.min' hidxs_ne
  let hi := idxs.max' hidxs_ne
  have hlo_mem : lo ∈ idxs := Finset.min'_mem idxs hidxs_ne
  have hhi_mem : hi ∈ idxs := Finset.max'_mem idxs hidxs_ne
  have hlo_lt : lo < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hlo_mem).1
  have hhi_lt : hi < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hhi_mem).1
  have hlo_int : IsTreeInternal H.tree L[lo] := by
    have h := (Finset.mem_filter.mp hlo_mem).2; simpa [hlo_lt] using h
  have hhi_int : IsTreeInternal H.tree L[hi] := by
    have h := (Finset.mem_filter.mp hhi_mem).2; simpa [hhi_lt] using h
  have hlo_lt_hi : lo < hi := by
    have hle : lo ≤ hi := Finset.min'_le idxs hi hhi_mem
    by_contra hnot
    have heq : lo = hi := by omega
    have hsub : idxs ⊆ {lo} := by
      intro k hk
      have h1 : lo ≤ k := Finset.min'_le idxs k hk
      have h2 : k ≤ hi := Finset.le_max' idxs k hk
      exact Finset.mem_singleton.mpr (by omega)
    have hc : idxs.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hbetween_int : ∀ k : ℕ, lo ≤ k → k ≤ hi →
      ∃ hk : k < L.length, IsTreeInternal H.tree L[k] := by
    intro k hk1 hk2
    have hk : k < L.length := by omega
    refine ⟨hk, ?_⟩
    by_cases hkl : k = lo
    · subst hkl; exact hlo_int
    · by_cases hkh : k = hi
      · subst hkh; exact hhi_int
      · rw [isTreeInternal_iff]
        refine ⟨L[k - 1]'(by omega), L[k + 1]'(by omega), ?_, ?_, ?_⟩
        · intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq
          omega
        · have hadj : H.tree.Adj (p.getVert (k - 1)) (p.getVert k) := by
            have h := SimpleGraph.Walk.adj_getVert_succ p (i := k - 1) (by omega)
            rwa [show k - 1 + 1 = k by omega] at h
          rw [SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega),
            SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega)]
          exact hadj.symm
        · rw [SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega),
            SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega)]
          exact SimpleGraph.Walk.adj_getVert_succ p (by omega)
  refine ⟨{
    len := hi - lo + 1
    two_le_len := by omega
    vert := fun j ↦ L[lo + j.val]'(by omega)
    vert_injective := fun j₁ j₂ heq ↦ by
      have h := (List.Nodup.getElem_inj_iff hnodup).mp heq
      exact Fin.ext (by omega)
    isTreeInternal_iff_mem_range := fun v ↦ by
      constructor
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hint_mem v hv)
        have hk_mem : k ∈ idxs := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk, by simp only [hk, ↓reduceDIte]; exact hv⟩
        have h1 : lo ≤ k := Finset.min'_le idxs k hk_mem
        have h2 : k ≤ hi := Finset.le_max' idxs k hk_mem
        refine ⟨⟨k - lo, by omega⟩, ?_⟩
        dsimp only
        congr 1; omega
      · rintro ⟨j, rfl⟩
        exact (hbetween_int (lo + j.val) (by omega) (by omega)).2
    tree_adj_vert_iff := fun j₁ j₂ ↦ by
      constructor
      · intro hadj
        have hne : j₁.val ≠ j₂.val := fun h ↦ H.tree.loopless.irrefl _ (by
          have : j₁ = j₂ := Fin.ext h; rwa [this] at hadj)
        by_contra hnot
        push Not at hnot
        have hpath_dist : ∀ x y : Fin (hi - lo + 1), x.val + 2 ≤ y.val →
            H.tree.Adj (L[lo + x.val]'(by omega)) (L[lo + y.val]'(by omega)) → False := by
          intro x y hxy hxy_adj
          have hx_mem : L[lo + x.val]'(by omega) ∈ L := List.getElem_mem _
          have hy_mem : L[lo + y.val]'(by omega) ∈ L := List.getElem_mem _
          let q₁ : H.tree.Walk (L[lo + x.val]'(by omega)) (L[lo + y.val]'(by omega)) :=
            Walk.cons hxy_adj Walk.nil
          have hq₁ : q₁.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [q₁, H.tree.ne_of_adj hxy_adj]
          let mid := L[lo + x.val + 1]'(by omega)
          have hmid_ne_x : mid ≠ L[lo + x.val]'(by omega) := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
          have hmid_ne_y : mid ≠ L[lo + y.val]'(by omega) := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
          let p_drop := p.dropUntil (L[lo + x.val]'(by omega)) hx_mem
          have hdrop_sup : p_drop.support = L.drop (lo + x.val) := by
            have hidx : L.idxOf (L[lo + x.val]'(by omega)) = lo + x.val :=
              List.Nodup.idxOf_getElem hnodup (lo + x.val) (by omega)
            have h2 := SimpleGraph.Walk.take_spec p hx_mem
            have hsup := congrArg Walk.support h2
            rw [SimpleGraph.Walk.support_append] at hsup
            have hlen_take : (p.takeUntil _ hx_mem).support.length = lo + x.val + 1 := by
              have hlen1 := SimpleGraph.Walk.length_takeUntil p hx_mem
              rw [SimpleGraph.Walk.length_support, hlen1,
                show p.support.idxOf (L[lo + x.val]'(by omega)) = lo + x.val from hidx]
            have hdrop_len : p_drop.support.tail = L.drop (lo + x.val + 1) := by
              have := congrArg (List.drop (lo + x.val + 1)) hsup
              rw [List.drop_append_of_le_length (by omega),
                List.drop_eq_nil_of_le (by omega), List.nil_append] at this
              exact this
            have hne_drop : p_drop.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
            cases hcons : p_drop.support with
            | nil => exact absurd hcons hne_drop
            | cons hd tl =>
              have hhd : hd = L[lo + x.val]'(by omega) := by
                simpa [hcons] using SimpleGraph.Walk.head_support p_drop
              have htl : tl = L.drop (lo + x.val + 1) := by
                rw [hcons] at hdrop_len; simpa using hdrop_len
              rw [hhd, htl, List.cons_getElem_drop_succ]
          have hy_in_drop : L[lo + y.val]'(by omega) ∈ p_drop.support := by
            rw [hdrop_sup]
            have hlt_drop : y.val - x.val < (L.drop (lo + x.val)).length := by
              rw [List.length_drop]; omega
            have hget : (L.drop (lo + x.val))[y.val - x.val]'hlt_drop =
                L[lo + y.val]'(by omega) := by
              rw [List.getElem_drop]; congr 1; omega
            rw [← hget]; exact List.getElem_mem hlt_drop
          let q₂ := p_drop.takeUntil (L[lo + y.val]'(by omega)) hy_in_drop
          have hq₂ : q₂.IsPath := (hp.dropUntil hx_mem).takeUntil hy_in_drop
          have hq_eq : q₂ = q₁ := (H.isTree.existsUnique_path _ _).unique hq₂ hq₁
          have hq₂_len : q₂.length = y.val - x.val := by
            rw [SimpleGraph.Walk.length_takeUntil, hdrop_sup]
            have hdn : (L.drop (lo + x.val)).Nodup := hnodup.drop
            have hlt_drop : y.val - x.val < (L.drop (lo + x.val)).length := by
              rw [List.length_drop]; omega
            have hget : (L.drop (lo + x.val))[y.val - x.val]'hlt_drop =
                L[lo + y.val]'(by omega) := by
              rw [List.getElem_drop]; congr 1; omega
            rw [← hget, List.Nodup.idxOf_getElem hdn (y.val - x.val) hlt_drop]
          have hlen_eq : q₂.length = q₁.length := congrArg Walk.length hq_eq
          simp [q₁] at hlen_eq
          omega
        by_cases hlt : j₁.val < j₂.val
        · exact hpath_dist j₁ j₂ (by omega) hadj
        · exact hpath_dist j₂ j₁ (by omega) hadj.symm
      · rintro (h1 | h2)
        · rw [SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega),
            SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega),
            show lo + j₂.val = (lo + j₁.val) + 1 by omega]
          exact SimpleGraph.Walk.adj_getVert_succ p (by omega)
        · rw [SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega),
            SimpleGraph.Walk.support_getElem_eq_getVert p (by rw [hL_len]; omega),
            show lo + j₁.val = (lo + j₂.val) + 1 by omega]
          exact (SimpleGraph.Walk.adj_getVert_succ p (by omega)).symm
  }⟩

end SpineExistence

/-! ### 3. Literal Algorithm 2 (`main.tex:884`) and 7-Vertex Counterexample -/

section Algo2Counterexample

variable {V : Type*}

/-- Literal set `F` from Algorithm 2 (`main.tex:884`), which excludes both `f` and `r`. -/
def algo2LiteralF {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | ∃ (i : Fin sp.len) (hi : i.val + 1 < sp.len),
      v = sp.vert i ∧ v ∉ S ∧ v ≠ sp.far ∧ v ≠ sp.root ∧
      ((∃ t₁ t₂ : ZMod H.cycleLen, t₁ ≠ t₂ ∧
          H.tree.Adj v (H.cycle t₁) ∧ H.tree.Adj v (H.cycle t₂)) ∨
       (∃ t : ZMod H.cycleLen,
          H.tree.Adj (sp.vert ⟨i.val + 1, hi⟩) (H.cycle t) ∧ H.cycle t ∈ S)) }

/-- Literal spine part `P₁ = (P(T) ∩ S) ∪ F ∪ {f}` (`main.tex:885`). -/
def algo2LiteralP1 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | (IsTreeInternal H.tree v ∧ v ∈ S) ∨ v ∈ algo2LiteralF sp S ∨ v = sp.far }

/-- Literal first configuration `C₁ = P₁ ∪ (V(C) ∩ S)` (`main.tex:886`). -/
def algo2LiteralC1 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  algo2LiteralP1 sp S ∪ { v | IsTreeLeaf H.tree v ∧ v ∈ S }

/-- Literal spine part `P₂ = { v ∈ P(T) | p(v) ∈ P₁ } ∪ {r}` (`main.tex:887`). -/
def algo2LiteralP2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | v = sp.root ∨ ∃ (i : Fin sp.len) (hi : 0 < i.val),
      v = sp.vert i ∧ sp.vert ⟨i.val - 1, by omega⟩ ∈ algo2LiteralP1 sp S }

/-- Literal cycle part `Q₂ = { c_{i+1} | c_i ∈ C₁ ∩ V(C) }` (`main.tex:888`). -/
def algo2LiteralQ2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  { v | ∃ i : ZMod H.cycleLen, v = H.cycle (i + 1) ∧ H.cycle i ∈ algo2LiteralC1 sp S }

/-- Literal second configuration `C₂ = P₂ ∪ Q₂` (`main.tex:889`). -/
def algo2LiteralC2 {H : HalinGraph V} (sp : CaterpillarSpine H) (S : Set V) : Set V :=
  algo2LiteralP2 sp S ∪ algo2LiteralQ2 sp S

/-- Underlying caterpillar tree on `Fin 7`: spine `0 — 1`, leaves `2, 3` on `0`,
leaves `4, 5, 6` on `1`. -/
def counterexTree : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5 ∨ v = 6))

private instance : DecidableRel counterexTree.Adj := by
  unfold counterexTree SimpleGraph.fromRel; infer_instance

private lemma counterexTree_adj_iff (u v : Fin 7) :
    counterexTree.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) := by
  simp only [counterexTree, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

private def counterexParent : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1
  | 6 => 1

private def counterexDepth : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2

private lemma counterexTree_isTree : counterexTree.IsTree := by
  have hconn : counterexTree.Connected := by
    have hto0 : ∀ v : Fin 7, counterexTree.Reachable v 0 := by
      intro v
      fin_cases v
      · exact Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ((counterexTree_adj_iff 1 0).mpr (by decide))
      · exact SimpleGraph.Adj.reachable ((counterexTree_adj_iff 2 0).mpr (by decide))
      · exact SimpleGraph.Adj.reachable ((counterexTree_adj_iff 3 0).mpr (by decide))
      · exact (SimpleGraph.Adj.reachable ((counterexTree_adj_iff 4 1).mpr (by decide))).trans
          (SimpleGraph.Adj.reachable ((counterexTree_adj_iff 1 0).mpr (by decide)))
      · exact (SimpleGraph.Adj.reachable ((counterexTree_adj_iff 5 1).mpr (by decide))).trans
          (SimpleGraph.Adj.reachable ((counterexTree_adj_iff 1 0).mpr (by decide)))
      · exact (SimpleGraph.Adj.reachable ((counterexTree_adj_iff 6 1).mpr (by decide))).trans
          (SimpleGraph.Adj.reachable ((counterexTree_adj_iff 1 0).mpr (by decide)))
    exact ⟨fun u v ↦ (hto0 u).trans (hto0 v).symm⟩
  have hcard : Nat.card counterexTree.edgeSet + 1 = Nat.card (Fin 7) := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide
  exact (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, hcard⟩

private def counterexRotNext : Fin 7 → Fin 7 → Fin 7
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 4 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 0
  | _, w => w

private def counterexRotPrev : Fin 7 → Fin 7 → Fin 7
  | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3
  | 1, 4 => 0 | 1, 5 => 4 | 1, 6 => 5 | 1, 0 => 6
  | _, w => w

private def counterexRotPerm : Equiv.Perm counterexTree.Dart where
  toFun d := ⟨(d.fst, counterexRotNext d.fst d.snd), by
    have h := d.adj; rw [counterexTree_adj_iff] at h ⊢
    rcases d with ⟨⟨u, v⟩, _⟩; dsimp only at h ⊢
    fin_cases u <;> fin_cases v <;> simp_all [counterexRotNext]⟩
  invFun d := ⟨(d.fst, counterexRotPrev d.fst d.snd), by
    have h := d.adj; rw [counterexTree_adj_iff] at h ⊢
    rcases d with ⟨⟨u, v⟩, _⟩; dsimp only at h ⊢
    fin_cases u <;> fin_cases v <;> simp_all [counterexRotPrev]⟩
  left_inv d := by
    apply SimpleGraph.Dart.ext; apply Prod.ext; · rfl
    have h := d.adj; rw [counterexTree_adj_iff] at h
    rcases d with ⟨⟨u, v⟩, _⟩; dsimp only at h ⊢
    fin_cases u <;> fin_cases v <;> simp_all [counterexRotNext, counterexRotPrev]
  right_inv d := by
    apply SimpleGraph.Dart.ext; apply Prod.ext; · rfl
    have h := d.adj; rw [counterexTree_adj_iff] at h
    rcases d with ⟨⟨u, v⟩, _⟩; dsimp only at h ⊢
    fin_cases u <;> fin_cases v <;> simp_all [counterexRotNext, counterexRotPrev]

private lemma counterexRotPerm_toProd (d : counterexTree.Dart) :
    (counterexRotPerm d).toProd = (d.fst, counterexRotNext d.fst d.snd) := rfl

private lemma counterexFace_toProd (d : counterexTree.Dart) :
    ((dartRev counterexTree * counterexRotPerm) d).toProd =
      (counterexRotNext d.fst d.snd, d.fst) := rfl

private lemma counterexRotPerm_fst (d : counterexTree.Dart) :
    (counterexRotPerm d).toProd.1 = d.toProd.1 := rfl

private lemma counterexRotPerm_sameCycle :
    ∀ d₁ d₂ : counterexTree.Dart, d₁.fst = d₂.fst → counterexRotPerm.SameCycle d₁ d₂ := by
  have hstep : ∀ {a b : counterexTree.Dart},
      (counterexRotPerm a).toProd = b.toProd → counterexRotPerm.SameCycle a b :=
    fun h ↦ ⟨1, by simpa using SimpleGraph.Dart.ext _ _ h⟩
  rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hfst
  dsimp only at hfst; subst hfst
  have h1' := (counterexTree_adj_iff u₁ v₁).mp h₁
  have h2' := (counterexTree_adj_iff u₁ v₂).mp h₂
  have hu : u₁ = 0 ∨ u₁ = 1 ∨ u₁ = 2 ∨ u₁ = 3 ∨ u₁ = 4 ∨ u₁ = 5 ∨ u₁ = 6 := by
    fin_cases u₁ <;> decide
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : ∀ v (h : counterexTree.Adj 0 v),
        counterexRotPerm.SameCycle ⟨(0, 1), (counterexTree_adj_iff 0 1).mpr (by decide)⟩
          ⟨(0, v), h⟩ := by
      intro v h
      have hv : v = 1 ∨ v = 2 ∨ v = 3 := by
        rw [counterexTree_adj_iff] at h; fin_cases v <;> simp_all
      have c1 : counterexRotPerm.SameCycle ⟨(0, 1), (counterexTree_adj_iff 0 1).mpr (by decide)⟩
          ⟨(0, 2), (counterexTree_adj_iff 0 2).mpr (by decide)⟩ := hstep rfl
      have c2 : counterexRotPerm.SameCycle ⟨(0, 1), (counterexTree_adj_iff 0 1).mpr (by decide)⟩
          ⟨(0, 3), (counterexTree_adj_iff 0 3).mpr (by decide)⟩ := c1.trans (hstep rfl)
      rcases hv with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact c1
      · exact c2
    exact (h0 v₁ h₁).symm.trans (h0 v₂ h₂)
  · have h1 : ∀ v (h : counterexTree.Adj 1 v),
        counterexRotPerm.SameCycle ⟨(1, 0), (counterexTree_adj_iff 1 0).mpr (by decide)⟩
          ⟨(1, v), h⟩ := by
      intro v h
      have hv : v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
        rw [counterexTree_adj_iff] at h; fin_cases v <;> simp_all
      have c1 : counterexRotPerm.SameCycle ⟨(1, 0), (counterexTree_adj_iff 1 0).mpr (by decide)⟩
          ⟨(1, 4), (counterexTree_adj_iff 1 4).mpr (by decide)⟩ := hstep rfl
      have c2 : counterexRotPerm.SameCycle ⟨(1, 0), (counterexTree_adj_iff 1 0).mpr (by decide)⟩
          ⟨(1, 5), (counterexTree_adj_iff 1 5).mpr (by decide)⟩ := c1.trans (hstep rfl)
      have c3 : counterexRotPerm.SameCycle ⟨(1, 0), (counterexTree_adj_iff 1 0).mpr (by decide)⟩
          ⟨(1, 6), (counterexTree_adj_iff 1 6).mpr (by decide)⟩ := c2.trans (hstep rfl)
      rcases hv with rfl | rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact c1
      · exact c2
      · exact c3
    exact (h1 v₁ h₁).symm.trans (h1 v₂ h₂)
  all_goals
    have hv1 : v₁ = v₂ := by fin_cases v₁ <;> fin_cases v₂ <;> simp_all
    subst hv1; exact Equiv.Perm.SameCycle.refl _ _

private lemma counterexFace_mk (u v : Fin 7) (h : counterexTree.Adj u v)
    (h' : counterexTree.Adj (counterexRotNext u v) u) :
    (dartRev counterexTree * counterexRotPerm) ⟨(u, v), h⟩ =
      ⟨(counterexRotNext u v, u), h'⟩ :=
  SimpleGraph.Dart.ext _ _ (counterexFace_toProd ⟨(u, v), h⟩)

private lemma counterexFacePerm_sameCycle :
    ∀ d₁ d₂ : counterexTree.Dart,
      (dartRev counterexTree * counterexRotPerm).SameCycle d₁ d₂ := by
  let fp := dartRev counterexTree * counterexRotPerm
  let mkD : ∀ (u v : Fin 7), counterexTree.Adj u v → counterexTree.Dart := fun u v h ↦ ⟨(u, v), h⟩
  have h20 : counterexTree.Adj 2 0 := (counterexTree_adj_iff 2 0).mpr (by decide)
  have h02 : counterexTree.Adj 0 2 := (counterexTree_adj_iff 0 2).mpr (by decide)
  have h30 : counterexTree.Adj 3 0 := (counterexTree_adj_iff 3 0).mpr (by decide)
  have h03 : counterexTree.Adj 0 3 := (counterexTree_adj_iff 0 3).mpr (by decide)
  have h10 : counterexTree.Adj 1 0 := (counterexTree_adj_iff 1 0).mpr (by decide)
  have h41 : counterexTree.Adj 4 1 := (counterexTree_adj_iff 4 1).mpr (by decide)
  have h14 : counterexTree.Adj 1 4 := (counterexTree_adj_iff 1 4).mpr (by decide)
  have h51 : counterexTree.Adj 5 1 := (counterexTree_adj_iff 5 1).mpr (by decide)
  have h15 : counterexTree.Adj 1 5 := (counterexTree_adj_iff 1 5).mpr (by decide)
  have h61 : counterexTree.Adj 6 1 := (counterexTree_adj_iff 6 1).mpr (by decide)
  have h16 : counterexTree.Adj 1 6 := (counterexTree_adj_iff 1 6).mpr (by decide)
  have h01 : counterexTree.Adj 0 1 := (counterexTree_adj_iff 0 1).mpr (by decide)
  have hstep : ∀ {a b : counterexTree.Dart}, fp a = b → fp.SameCycle a b :=
    fun h ↦ ⟨1, by simpa using h⟩
  have c0 : fp.SameCycle (mkD 2 0 h20) (mkD 2 0 h20) := Equiv.Perm.SameCycle.refl _ _
  have c1 : fp.SameCycle (mkD 2 0 h20) (mkD 0 2 h02) :=
    c0.trans (hstep (counterexFace_mk 2 0 h20 h02))
  have c2 : fp.SameCycle (mkD 2 0 h20) (mkD 3 0 h30) :=
    c1.trans (hstep (counterexFace_mk 0 2 h02 h30))
  have c3 : fp.SameCycle (mkD 2 0 h20) (mkD 0 3 h03) :=
    c2.trans (hstep (counterexFace_mk 3 0 h30 h03))
  have c4 : fp.SameCycle (mkD 2 0 h20) (mkD 1 0 h10) :=
    c3.trans (hstep (counterexFace_mk 0 3 h03 h10))
  have c5 : fp.SameCycle (mkD 2 0 h20) (mkD 4 1 h41) :=
    c4.trans (hstep (counterexFace_mk 1 0 h10 h41))
  have c6 : fp.SameCycle (mkD 2 0 h20) (mkD 1 4 h14) :=
    c5.trans (hstep (counterexFace_mk 4 1 h41 h14))
  have c7 : fp.SameCycle (mkD 2 0 h20) (mkD 5 1 h51) :=
    c6.trans (hstep (counterexFace_mk 1 4 h14 h51))
  have c8 : fp.SameCycle (mkD 2 0 h20) (mkD 1 5 h15) :=
    c7.trans (hstep (counterexFace_mk 5 1 h51 h15))
  have c9 : fp.SameCycle (mkD 2 0 h20) (mkD 6 1 h61) :=
    c8.trans (hstep (counterexFace_mk 1 5 h15 h61))
  have c10 : fp.SameCycle (mkD 2 0 h20) (mkD 1 6 h16) :=
    c9.trans (hstep (counterexFace_mk 6 1 h61 h16))
  have c11 : fp.SameCycle (mkD 2 0 h20) (mkD 0 1 h01) :=
    c10.trans (hstep (counterexFace_mk 1 6 h16 h01))
  have hfrom : ∀ d : counterexTree.Dart, fp.SameCycle (mkD 2 0 h20) d := by
    rintro ⟨⟨u, v⟩, h⟩
    rcases (counterexTree_adj_iff u v).mp h with ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · exact c11
    · exact c1
    · exact c3
    · exact c6
    · exact c8
    · exact c10
    · exact c4
    · exact c0
    · exact c2
    · exact c5
    · exact c7
    · exact c9
  exact fun d₁ d₂ ↦ (hfrom d₁).symm.trans (hfrom d₂)

/-- Outer cycle `2 — 3 — 4 — 5 — 6 — 2` of the 7-vertex counterexample graph. -/
def counterexCycle (i : ZMod 5) : Fin 7 :=
  ⟨i.val + 2, by have := ZMod.val_lt i; omega⟩

private lemma counterexTree_isInternal_iff (v : Fin 7) :
    IsTreeInternal counterexTree v ↔ v = 0 ∨ v = 1 := by
  rw [isTreeInternal_iff]
  fin_cases v
  · exact iff_of_true ⟨1, 2, by decide, (counterexTree_adj_iff 0 1).mpr (by decide),
      (counterexTree_adj_iff 0 2).mpr (by decide)⟩ (Or.inl rfl)
  · exact iff_of_true ⟨0, 4, by decide, (counterexTree_adj_iff 1 0).mpr (by decide),
      (counterexTree_adj_iff 1 4).mpr (by decide)⟩ (Or.inr rfl)
  all_goals
    refine iff_of_false ?_ (by decide)
    rintro ⟨w₁, w₂, hne, h1, h2⟩
    rw [counterexTree_adj_iff] at h1 h2
    fin_cases w₁ <;> fin_cases w₂ <;> simp_all

private lemma counterexTree_isLeaf_iff (v : Fin 7) :
    IsTreeLeaf counterexTree v ↔ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
  rw [isTreeLeaf_iff]
  fin_cases v <;> dsimp only
  · refine iff_of_false ?_ (by decide)
    rintro ⟨u, _, hu⟩
    have h1 := hu 1 ((counterexTree_adj_iff 0 1).mpr (by decide))
    have h2 := hu 2 ((counterexTree_adj_iff 0 2).mpr (by decide))
    have : (1 : Fin 7) = 2 := h1.trans h2.symm
    cases this
  · refine iff_of_false ?_ (by decide)
    rintro ⟨u, _, hu⟩
    have h1 := hu 0 ((counterexTree_adj_iff 1 0).mpr (by decide))
    have h2 := hu 4 ((counterexTree_adj_iff 1 4).mpr (by decide))
    have : (0 : Fin 7) = 4 := h1.trans h2.symm
    cases this
  · exact iff_of_true ⟨0, (counterexTree_adj_iff 2 0).mpr (by decide), fun w hw ↦ by
      dsimp only at hw; rw [counterexTree_adj_iff] at hw; fin_cases w <;> simp_all⟩ (by decide)
  · exact iff_of_true ⟨0, (counterexTree_adj_iff 3 0).mpr (by decide), fun w hw ↦ by
      dsimp only at hw; rw [counterexTree_adj_iff] at hw; fin_cases w <;> simp_all⟩ (by decide)
  · exact iff_of_true ⟨1, (counterexTree_adj_iff 4 1).mpr (by decide), fun w hw ↦ by
      dsimp only at hw; rw [counterexTree_adj_iff] at hw; fin_cases w <;> simp_all⟩ (by decide)
  · exact iff_of_true ⟨1, (counterexTree_adj_iff 5 1).mpr (by decide), fun w hw ↦ by
      dsimp only at hw; rw [counterexTree_adj_iff] at hw; fin_cases w <;> simp_all⟩ (by decide)
  · exact iff_of_true ⟨1, (counterexTree_adj_iff 6 1).mpr (by decide), fun w hw ↦ by
      dsimp only at hw; rw [counterexTree_adj_iff] at hw; fin_cases w <;> simp_all⟩ (by decide)

/-- The 7-vertex non-wheel caterpillar Halin graph (`r = 0`, `f = 1`, leaves `2, 3` on `r`,
leaves `4, 5, 6` on `f`, outer cycle `2-3-4-5-6-2`). -/
def counterexHalin : HalinGraph (Fin 7) where
  tree := counterexTree
  isTree := counterexTree_isTree
  no_deg_two v hv := by
    rcases (counterexTree_isInternal_iff v).mp hv with rfl | rfl
    · exact ⟨1, 2, 3, by decide, by decide, by decide,
        (counterexTree_adj_iff 0 1).mpr (by decide),
        (counterexTree_adj_iff 0 2).mpr (by decide),
        (counterexTree_adj_iff 0 3).mpr (by decide)⟩
    · exact ⟨0, 4, 5, by decide, by decide, by decide,
        (counterexTree_adj_iff 1 0).mpr (by decide),
        (counterexTree_adj_iff 1 4).mpr (by decide),
        (counterexTree_adj_iff 1 5).mpr (by decide)⟩
  exists_internal := ⟨0, (counterexTree_isInternal_iff 0).mpr (Or.inl rfl)⟩
  rot := mkTreePlanarRotation counterexTree_isTree counterexRotPerm
    counterexRotPerm_fst counterexRotPerm_sameCycle counterexFacePerm_sameCycle
  cycleLen := 5
  three_le_cycleLen := by omega
  cycle := counterexCycle
  cycle_injective := fun a b h ↦ by
    apply ZMod.val_injective
    have := congrArg Fin.val h; dsimp [counterexCycle] at this; omega
  isTreeLeaf_iff_mem_range v := by
    rw [counterexTree_isLeaf_iff v, Set.mem_range]
    fin_cases v
    · exact iff_of_false (by decide) (by rintro ⟨i, h⟩; fin_cases i <;> cases h)
    · exact iff_of_false (by decide) (by rintro ⟨i, h⟩; fin_cases i <;> cases h)
    · exact iff_of_true (by decide) ⟨0, rfl⟩
    · exact iff_of_true (by decide) ⟨1, rfl⟩
    · exact iff_of_true (by decide) ⟨2, rfl⟩
    · exact iff_of_true (by decide) ⟨3, rfl⟩
    · exact iff_of_true (by decide) ⟨4, rfl⟩
  cycle_respects_rot i d hd := by
    rw [mkTreePlanarRotation_facePerm]
    let fp := dartRev counterexTree * counterexRotPerm
    have hfp1 : ∀ x : counterexTree.Dart, ((fp ^ 1) x).toProd.1 =
        counterexRotNext x.fst x.snd := fun x ↦ by
      rw [pow_one]; exact congrArg Prod.fst (counterexFace_toProd x)
    have hfp2 : ∀ x : counterexTree.Dart, ((fp ^ 2) x).toProd.1 =
        counterexRotNext (counterexRotNext x.fst x.snd) x.fst := fun x ↦ by
      rw [pow_two, Equiv.Perm.mul_apply]
      have h1 := counterexFace_toProd (fp x)
      have h0 := counterexFace_toProd x
      have hf1 : (fp x).fst = counterexRotNext x.fst x.snd := congrArg Prod.fst h0
      have hs1 : (fp x).snd = x.fst := congrArg Prod.snd h0
      rw [congrArg Prod.fst h1, hf1, hs1]
    have hfp3 : ∀ x : counterexTree.Dart, ((fp ^ 3) x).toProd.1 =
        counterexRotNext (counterexRotNext (counterexRotNext x.fst x.snd) x.fst)
          (counterexRotNext x.fst x.snd) := fun x ↦ by
      rw [pow_succ, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h2 := counterexFace_toProd (fp (fp x))
      have h1 := counterexFace_toProd (fp x)
      have h0 := counterexFace_toProd x
      have hf1 : (fp x).fst = counterexRotNext x.fst x.snd := congrArg Prod.fst h0
      have hs1 : (fp x).snd = x.fst := congrArg Prod.snd h0
      have hf2 : (fp (fp x)).fst = counterexRotNext (counterexRotNext x.fst x.snd) x.fst := by
        rw [congrArg Prod.fst h1, hf1, hs1]
      have hs2 : (fp (fp x)).snd = counterexRotNext x.fst x.snd := by
        rw [congrArg Prod.snd h1, hf1]
      rw [congrArg Prod.fst h2, hf2, hs2]
    rcases d with ⟨⟨u, v⟩, hadj⟩
    dsimp only at hd; subst hd
    have h1 := (counterexTree_adj_iff (counterexCycle i) v).mp hadj
    fin_cases i
    · have hv : v = 0 := by
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
        · exfalso; revert h; decide
      subst hv
      refine ⟨2, by omega, by rw [hfp2]; rfl, fun m hm0 hm2 hl ↦ ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1; rw [hfp1, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide
    · have hv : v = 0 := by
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl
        · exfalso; revert h; decide
      subst hv
      refine ⟨3, by omega, by rw [hfp3]; rfl, fun m hm0 hm3 hl ↦ ?_⟩
      interval_cases m
      · rw [hfp1, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide
      · rw [hfp2, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide
    · have hv : v = 1 := by
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exfalso; revert h; decide
        · rfl
      subst hv
      refine ⟨2, by omega, by rw [hfp2]; rfl, fun m hm0 hm2 hl ↦ ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1; rw [hfp1, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide
    · have hv : v = 1 := by
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exfalso; revert h; decide
        · rfl
      subst hv
      refine ⟨2, by omega, by rw [hfp2]; rfl, fun m hm0 hm2 hl ↦ ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1; rw [hfp1, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide
    · have hv : v = 1 := by
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exfalso; revert h; decide
        · rfl
      subst hv
      refine ⟨3, by omega, by rw [hfp3]; rfl, fun m hm0 hm3 hl ↦ ?_⟩
      interval_cases m
      · rw [hfp1, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide
      · rw [hfp2, counterexTree_isLeaf_iff] at hl; dsimp only at hl; revert hl; decide

/-- The underlying tree of `counterexHalin` is a caterpillar tree (dominating path `0 — 1`). -/
theorem isCaterpillarTree_counterex : IsCaterpillarTree counterexHalin.tree := by
  refine isCaterpillarTree_iff.mpr ⟨counterexTree_isTree, 0, 1,
    Walk.cons ((counterexTree_adj_iff 0 1).mpr (by decide)) Walk.nil, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]; decide
  · intro v
    fin_cases v
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, (counterexTree_adj_iff 2 0).mpr (by decide)⟩
    · exact Or.inr ⟨0, by simp, (counterexTree_adj_iff 3 0).mpr (by decide)⟩
    · exact Or.inr ⟨1, by simp, (counterexTree_adj_iff 4 1).mpr (by decide)⟩
    · exact Or.inr ⟨1, by simp, (counterexTree_adj_iff 5 1).mpr (by decide)⟩
    · exact Or.inr ⟨1, by simp, (counterexTree_adj_iff 6 1).mpr (by decide)⟩

/-- `counterexHalin.graph` is a genuine non-wheel caterpillar Halin graph. -/
theorem isCaterpillarHalin_counterex : IsCaterpillarHalin counterexHalin.graph :=
  isCaterpillarHalin_iff.mpr ⟨counterexHalin, rfl, isCaterpillarTree_counterex⟩

/-- Canonical spine `0 — 1` of `counterexHalin`, with root `r = 0` and far fan center `f = 1`. -/
def counterexSpine : CaterpillarSpine counterexHalin where
  len := 2
  two_le_len := le_rfl
  vert i := ⟨i.val, by omega⟩
  vert_injective a b h := Fin.ext (by simpa using congrArg Fin.val h)
  isTreeInternal_iff_mem_range v := by
    change IsTreeInternal counterexTree v ↔ _
    rw [counterexTree_isInternal_iff, Set.mem_range]
    fin_cases v
    · exact iff_of_true (Or.inl rfl) ⟨0, rfl⟩
    · exact iff_of_true (Or.inr rfl) ⟨1, rfl⟩
    all_goals exact iff_of_false (by decide) (by rintro ⟨i, h⟩; fin_cases i <;> cases h)
  tree_adj_vert_iff a b := by
    change counterexTree.Adj ⟨a.val, _⟩ ⟨b.val, _⟩ ↔ _
    rw [counterexTree_adj_iff]
    fin_cases a <;> fin_cases b <;> decide

/-- Minimum vertex cover `S = {1, 2, 3, 5}` of `counterexHalin.graph` with no three consecutive
cycle vertices (`main.tex:868-873`). -/
def counterexMVC : Set (Fin 7) := {1, 2, 3, 5}

/-- Verification that `counterexMVC = {1, 2, 3, 5}` satisfies all preconditions of Algorithm 2
(`main.tex:877-882`): it is a minimum vertex cover of size `mvc = 4` with no three consecutive
cycle vertices, `c₀ = 2` is adjacent to `r = 0`, and `counterexHalin` is not a wheel. -/
theorem counterexMVC_spec :
    counterexHalin.graph.IsVertexCover counterexMVC ∧
    counterexMVC.encard = mvc counterexHalin.graph ∧
    mvc counterexHalin.graph = 4 ∧
    (∀ i : ZMod counterexHalin.cycleLen,
      ¬ (counterexHalin.cycle i ∈ counterexMVC ∧
         counterexHalin.cycle (i + 1) ∈ counterexMVC ∧
         counterexHalin.cycle (i + 2) ∈ counterexMVC)) ∧
    counterexHalin.tree.Adj counterexSpine.root (counterexHalin.cycle 0) ∧
    2 ≤ counterexHalin.internalFinset.card := by
  have hvc : counterexHalin.graph.IsVertexCover counterexMVC := by
    intro u v hadj
    rcases counterexHalin.graph_adj.mp hadj with ht | hc
    · change counterexTree.Adj u v at ht
      rw [counterexTree_adj_iff] at ht
      fin_cases u <;> fin_cases v <;> simp_all [counterexMVC]
    · rcases cycleAdj_iff.mp hc with ⟨(i : ZMod 5), ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        fin_cases i <;>
        simp only [counterexHalin, counterexCycle, counterexMVC, Set.mem_insert_iff,
          Set.mem_singleton_iff] <;> decide
  have hcardS : counterexMVC.encard = 4 := by
    have hF : (({1, 2, 3, 5} : Finset (Fin 7)) : Set (Fin 7)) = counterexMVC := by
      ext v; simp [counterexMVC]
    rw [← hF, Set.encard_coe_eq_coe_finsetCard]; decide
  have hmvc : mvc counterexHalin.graph = 4 := by
    apply le_antisymm
    · have h := coe_mvc_le_encard hvc
      rw [hcardS] at h
      exact Nat.cast_le.mp h
    · obtain ⟨S, hSvc, hScard⟩ := exists_isVertexCover_card_eq_mvc counterexHalin.graph
      have htri1 : 2 ≤ (S ∩ ({0, 2, 3} : Finset (Fin 7))).card := by
        have h02 : counterexHalin.graph.Adj 0 2 :=
          counterexHalin.graph_adj_of_tree ((counterexTree_adj_iff 0 2).mpr (by decide))
        have h03 : counterexHalin.graph.Adj 0 3 :=
          counterexHalin.graph_adj_of_tree ((counterexTree_adj_iff 0 3).mpr (by decide))
        have h23 : counterexHalin.graph.Adj 2 3 :=
          counterexHalin.graph_adj_of_cycle (cycleAdj_iff.mpr ⟨(0 : ZMod 5), Or.inl ⟨rfl, rfl⟩⟩)
        have e02 := hSvc h02; have e03 := hSvc h03; have e23 := hSvc h23
        by_cases h0 : (0 : Fin 7) ∈ S
        · rcases e23 with h2 | h3
          · have hsub : ({0, 2} : Finset (Fin 7)) ⊆ S ∩ {0, 2, 3} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · simp [h0]
              · simp [Finset.mem_coe.mp h2]
            exact le_trans (by decide) (Finset.card_le_card hsub)
          · have hsub : ({0, 3} : Finset (Fin 7)) ⊆ S ∩ {0, 2, 3} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · simp [h0]
              · simp [Finset.mem_coe.mp h3]
            exact le_trans (by decide) (Finset.card_le_card hsub)
        · have h2 : (2 : Fin 7) ∈ S := e02.resolve_left h0
          have h3 : (3 : Fin 7) ∈ S := e03.resolve_left h0
          have hsub : ({2, 3} : Finset (Fin 7)) ⊆ S ∩ {0, 2, 3} := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h2, h3]
          exact le_trans (by decide) (Finset.card_le_card hsub)
      have htri2 : 2 ≤ (S ∩ ({1, 4, 5} : Finset (Fin 7))).card := by
        have h14 : counterexHalin.graph.Adj 1 4 :=
          counterexHalin.graph_adj_of_tree ((counterexTree_adj_iff 1 4).mpr (by decide))
        have h15 : counterexHalin.graph.Adj 1 5 :=
          counterexHalin.graph_adj_of_tree ((counterexTree_adj_iff 1 5).mpr (by decide))
        have h45 : counterexHalin.graph.Adj 4 5 :=
          counterexHalin.graph_adj_of_cycle (cycleAdj_iff.mpr ⟨(2 : ZMod 5), Or.inl ⟨rfl, rfl⟩⟩)
        have e14 := hSvc h14; have e15 := hSvc h15; have e45 := hSvc h45
        by_cases h1 : (1 : Fin 7) ∈ S
        · rcases e45 with h4 | h5
          · have hsub : ({1, 4} : Finset (Fin 7)) ⊆ S ∩ {1, 4, 5} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · simp [h1]
              · simp [Finset.mem_coe.mp h4]
            exact le_trans (by decide) (Finset.card_le_card hsub)
          · have hsub : ({1, 5} : Finset (Fin 7)) ⊆ S ∩ {1, 4, 5} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · simp [h1]
              · simp [Finset.mem_coe.mp h5]
            exact le_trans (by decide) (Finset.card_le_card hsub)
        · have h4 : (4 : Fin 7) ∈ S := e14.resolve_left h1
          have h5 : (5 : Fin 7) ∈ S := e15.resolve_left h1
          have hsub : ({4, 5} : Finset (Fin 7)) ⊆ S ∩ {1, 4, 5} := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h4, h5]
          exact le_trans (by decide) (Finset.card_le_card hsub)
      have hdisj : Disjoint (S ∩ ({0, 2, 3} : Finset (Fin 7)))
          (S ∩ ({1, 4, 5} : Finset (Fin 7))) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
      have hsub : (S ∩ ({0, 2, 3} : Finset (Fin 7))) ∪ (S ∩ ({1, 4, 5} : Finset (Fin 7))) ⊆ S :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hScard] at hle
      omega
  refine ⟨hvc, by rw [hcardS, hmvc]; rfl, hmvc, ?_, ?_, ?_⟩
  · intro (i : ZMod 5)
    fin_cases i <;>
      simp only [counterexHalin, counterexCycle, counterexMVC, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> decide
  · exact (counterexTree_adj_iff 0 2).mpr (by decide)
  · have hsub : ({0, 1} : Finset (Fin 7)) ⊆ counterexHalin.internalFinset := by
      intro v hv
      rw [counterexHalin.mem_internalFinset_iff]
      change IsTreeInternal counterexTree v
      rw [counterexTree_isInternal_iff]
      simpa using hv
    exact le_trans (by decide) (Finset.card_le_card hsub)

/-- **Counterexample (`main.tex:884`, `clm:classes_of_same_size` at `main.tex:926-935`,
`arXiv:2607.23155`)**: On the 7-vertex non-wheel caterpillar Halin graph `counterexHalin` with
valid minimum vertex cover `counterexMVC = {1, 2, 3, 5}`, the literal definition of `F` in
Algorithm 2 (`v ≠ f, r`) leaves `r = 0 ∉ P₁`, hence `f = 1 ∉ P₂`, and the shifted cycle cover
`Q₂ = {3, 4, 6}` misses `c₃ = 5`, so the tree edge `1 — 5` is uncovered in `C₂`. -/
theorem algo2Literal_not_isVertexCover_counterexample :
    ¬ counterexHalin.graph.IsVertexCover (algo2LiteralC2 counterexSpine counterexMVC) := by
  intro hvc
  have hadj : counterexHalin.graph.Adj (1 : Fin 7) 5 :=
    counterexHalin.graph_adj_of_tree ((counterexTree_adj_iff 1 5).mpr (by decide))
  have h1_not : (1 : Fin 7) ∉ algo2LiteralC2 counterexSpine counterexMVC := by
    rintro (hp2 | hq2)
    · rcases hp2 with h10 | ⟨i, hi, hv, hpar⟩
      · exact absurd h10 (by decide)
      · have hi_val : i.val = 1 := by
          have := i.isLt
          change i.val < 2 at this
          omega
        have hpar0 : (0 : Fin 7) ∈ algo2LiteralP1 counterexSpine counterexMVC := by
          have heq : counterexSpine.vert ⟨i.val - 1, by omega⟩ = (0 : Fin 7) := by
            apply Fin.ext; dsimp [counterexSpine]; omega
          rwa [heq] at hpar
        rcases hpar0 with ⟨_, h0S⟩ | h0F | h0f
        · simp [counterexMVC] at h0S
        · rcases h0F with ⟨_, _, _, _, _, hne_r, _⟩
          exact hne_r rfl
        · exact absurd h0f (by decide)
    · rcases hq2 with ⟨i, h1c, _⟩
      have h1v := congrArg Fin.val h1c
      dsimp [counterexHalin, counterexCycle] at h1v
      omega
  have h5_not : (5 : Fin 7) ∉ algo2LiteralC2 counterexSpine counterexMVC := by
    rintro (hp2 | hq2)
    · rcases hp2 with h50 | ⟨i, _, hv, _⟩
      · exact absurd h50 (by decide)
      · have h5v := congrArg Fin.val hv
        have hlt := i.isLt
        change i.val < 2 at hlt
        dsimp [counterexSpine] at h5v
        omega
    · rcases hq2 with ⟨(i : ZMod 5), h5c, hc1⟩
      have hi1_val : (i + 1).val = 3 := by
        have h5v := congrArg Fin.val h5c
        change 5 = (i + 1).val + 2 at h5v
        omega
      have hi_eq : i = 2 := by
        have h1 : i + 1 = 3 := ZMod.val_injective 5 (by rw [hi1_val]; rfl)
        rw [show i = (i + 1) - 1 by ring, h1]
        decide
      have h4_in : (4 : Fin 7) ∈ algo2LiteralC1 counterexSpine counterexMVC := by
        have heq : counterexHalin.cycle i = (4 : Fin 7) := by
          change counterexCycle i = 4
          rw [hi_eq]; rfl
        rwa [heq] at hc1
      rcases h4_in with hp1 | ⟨_, h4S⟩
      · rcases hp1 with ⟨h4int, _⟩ | ⟨j, _, hj, _⟩ | h4f
        · change IsTreeInternal counterexTree 4 at h4int
          rw [counterexTree_isInternal_iff] at h4int; revert h4int; decide
        · have h4v := congrArg Fin.val hj
          have hlt := j.isLt
          change j.val < 2 at hlt
          dsimp [counterexSpine] at h4v
          omega
        · exact absurd h4f (by decide)
      · simp [counterexMVC] at h4S
  rcases hvc hadj with h1 | h5
  · exact h1_not h1
  · exact h5_not h5

end Algo2Counterexample

end Papers.arxiv_2607_23155
