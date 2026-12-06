module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for
   Verifying Physical Collisions of CNC Programs", arXiv:2605.10437v1,
   https://arxiv.org/abs/2605.10437. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finmap
public import Papers.arxiv_2605_10437.Geometry

import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Tauto

/-!
# Spatial Heap and Separation Logic Satisfaction Relations

This module formalizes Section 6.1, Section 6.8, Section 6.10, and Section 8.1 of Yeonseok Lee,
*"Separation Logic for Verifying Physical Collisions of CNC Programs"*
(`arXiv:2605.10437v1`, `main.tex`).

## Main definitions

- `Status`: single-tool physical voxel occupancy state `{Tool, Environment, Stock, Empty}`
  (Section 6.1.1, `main.tex:546`).
- `DualStatus`: dual-tool occupancy state `{ToolA, ToolB, Environment, Stock, Empty}` for
  collaborative multi-tool scenarios (Section 8.4, `main.tex:1003-1006`).
- `SpatialHeap`: finite partial map `ℤ³ ⇀ σ` implemented via Mathlib's `Finmap`
  (Section 6.1.1, `main.tex:550`).
- `heapDisjoint`, `heapUnion`, `mkRegionHeap`, `filterKeys`: disjointness `h₁ ⊥ h₂`, disjoint
  union `h₁ ⊎ h₂`, constant region heaps, and domain restriction.
- `emp`, `pointsTo`, `region`, `sepConj`, `pure`, `sTrue`, `sFalse`, `entails`, `iterSepConj`:
  satisfaction relations `h ⊨ P` (Section 6.1.2, `main.tex:560-590`).

## Main results

- `heapDisjoint_iff_keys`: `h₁ ⊥ h₂ ↔ dom(h₁) ∩ dom(h₂) = ∅` (`main.tex:555`).
- `sepConj_comm`, `sepConj_assoc`, `emp_sepConj`, `sepConj_emp`: commutative monoid laws for
  separating conjunction.
- `region_iff_iterSepConj`: `ℛ(C, θ) ↔ ⊛_{c ∈ C} (c ↦ θ)` (`main.tex:579`).
- `region_union_of_disjoint`, `region_sdiff_sepConj`: exact region splitting/merging over
  disjoint voxel sets.
- `spatial_disjointness_collision`: Axiom of Spatial Disjointness and Collision (Eq. (10) and
  Eq. (13), `main.tex:704, 766`): `C₁ ∩ C₂ ≠ ∅ → ℛ(C₁, θ₁) ∗ ℛ(C₂, θ₂) ⇒ false`.
- `region_sepConj_satisfiable_iff`: exact equivalence between satisfiability of
  `ℛ(C₁, θ₁) ∗ ℛ(C₂, θ₂)` and set disjointness `Disjoint C₁ C₂`.
-/

public section

namespace Papers.arxiv_2605_10437

/-- Physical voxel occupancy state in the single-tool Spatial Heap
(Section 6.1.1, `main.tex:546`). -/
inductive Status : Type
  | tool
  | environment
  | stock
  | empty
  deriving DecidableEq, Repr

/-- Physical voxel occupancy state for dual-tool collaborative CNC cells
(Section 8.4, `main.tex:1003-1006`). -/
inductive DualStatus : Type
  | toolA
  | toolB
  | environment
  | stock
  | empty
  deriving DecidableEq, Repr

/-- Spatial heap `h : ℤ³ ⇀ σ` modeled as a Mathlib `Finmap` (Section 6.1.1, `main.tex:550`). -/
abbrev SpatialHeap (σ : Type*) := Finmap (fun _ : Voxel ↦ σ)

/-- Separation Logic spatial assertion over `SpatialHeap σ` (Section 6.1.2, `main.tex:562`). -/
abbrev Assertion (σ : Type*) := SpatialHeap σ → Prop

section HeapOperations

variable {σ : Type*}

/-- Disjointness of spatial heaps `h₁ ⊥ h₂` (Section 6.1.1, `main.tex:553-556`). -/
def heapDisjoint (h₁ h₂ : SpatialHeap σ) : Prop := h₁.Disjoint h₂

/-- Union of spatial heaps `h₁ ∪ h₂` (disjoint union `h₁ ⊎ h₂` when `heapDisjoint h₁ h₂`,
Section 6.1.1, `main.tex:558`). -/
abbrev heapUnion (h₁ h₂ : SpatialHeap σ) : SpatialHeap σ := h₁ ∪ h₂

/-- Heap disjointness matches `dom(h₁) ∩ dom(h₂) = ∅` (`main.tex:555`). -/
theorem heapDisjoint_iff_keys (h₁ h₂ : SpatialHeap σ) :
    heapDisjoint h₁ h₂ ↔ Disjoint h₁.keys h₂.keys := by
  rw [heapDisjoint, Finmap.Disjoint, Finset.disjoint_left]
  simp only [Finmap.mem_keys]

theorem heapDisjoint_symm {h₁ h₂ : SpatialHeap σ} (h : heapDisjoint h₁ h₂) :
    heapDisjoint h₂ h₁ :=
  Finmap.Disjoint.symm h₁ h₂ h

@[simp]
theorem heapDisjoint_empty_left (h : SpatialHeap σ) : heapDisjoint ∅ h :=
  Finmap.disjoint_empty h

@[simp]
theorem heapDisjoint_empty_right (h : SpatialHeap σ) : heapDisjoint h ∅ :=
  heapDisjoint_symm (heapDisjoint_empty_left h)

theorem heapDisjoint_union_left {h₁ h₂ h₃ : SpatialHeap σ} :
    heapDisjoint (heapUnion h₁ h₂) h₃ ↔ heapDisjoint h₁ h₃ ∧ heapDisjoint h₂ h₃ := by
  simp only [heapDisjoint_iff_keys, Finmap.keys_union, Finset.disjoint_union_left]

theorem heapDisjoint_union_right {h₁ h₂ h₃ : SpatialHeap σ} :
    heapDisjoint h₁ (heapUnion h₂ h₃) ↔ heapDisjoint h₁ h₂ ∧ heapDisjoint h₁ h₃ := by
  simp only [heapDisjoint_iff_keys, Finmap.keys_union, Finset.disjoint_union_right]

theorem heapUnion_comm_of_disjoint {h₁ h₂ : SpatialHeap σ} (h : heapDisjoint h₁ h₂) :
    heapUnion h₁ h₂ = heapUnion h₂ h₁ :=
  Finmap.union_comm_of_disjoint h

theorem heapUnion_assoc (h₁ h₂ h₃ : SpatialHeap σ) :
    heapUnion (heapUnion h₁ h₂) h₃ = heapUnion h₁ (heapUnion h₂ h₃) :=
  Finmap.union_assoc

theorem heapUnion_empty_left (h : SpatialHeap σ) : heapUnion ∅ h = h :=
  Finmap.empty_union

theorem heapUnion_empty_right (h : SpatialHeap σ) : heapUnion h ∅ = h :=
  Finmap.union_empty

theorem heapUnion_keys (h₁ h₂ : SpatialHeap σ) :
    (heapUnion h₁ h₂).keys = h₁.keys ∪ h₂.keys :=
  Finmap.keys_union

theorem heapUnion_lookup_left {h₁ h₂ : SpatialHeap σ} {c : Voxel} (hc : c ∈ h₁.keys) :
    (heapUnion h₁ h₂).lookup c = h₁.lookup c :=
  Finmap.lookup_union_left (Finmap.mem_keys.mp hc)

theorem heapUnion_lookup_right {h₁ h₂ : SpatialHeap σ} {c : Voxel} (hc : c ∉ h₁.keys) :
    (heapUnion h₁ h₂).lookup c = h₂.lookup c :=
  Finmap.lookup_union_right (fun hm ↦ hc (Finmap.mem_keys.mpr hm))

theorem heapUnion_lookup_right_of_disjoint {h₁ h₂ : SpatialHeap σ} (hd : heapDisjoint h₁ h₂)
    {c : Voxel} (hc : c ∈ h₂.keys) :
    (heapUnion h₁ h₂).lookup c = h₂.lookup c := by
  have hnot : c ∉ h₁.keys :=
    Finset.disjoint_right.mp ((heapDisjoint_iff_keys h₁ h₂).mp hd) hc
  exact heapUnion_lookup_right hnot

/-- Constructive spatial heap assigning constant status `θ` to every voxel in finite set `C`. -/
def mkRegionHeap (C : Finset Voxel) (θ : σ) : SpatialHeap σ :=
  ⟨C.val.map (fun c ↦ (⟨c, θ⟩ : Sigma (fun _ : Voxel ↦ σ))), by
    rw [← Multiset.nodup_keys]
    have hkeys :
        Multiset.keys (C.val.map (fun c ↦ (⟨c, θ⟩ : Sigma (fun _ : Voxel ↦ σ)))) = C.val := by
      simp [Multiset.keys]
    rw [hkeys]
    exact C.nodup⟩

@[simp]
theorem keys_mkRegionHeap (C : Finset Voxel) (θ : σ) :
    (mkRegionHeap C θ).keys = C := by
  ext c
  rw [Finmap.mem_keys, Finmap.mem_def]
  simp [mkRegionHeap, Multiset.keys]

theorem lookup_mkRegionHeap (C : Finset Voxel) (θ : σ) (c : Voxel) :
    (mkRegionHeap C θ).lookup c = if c ∈ C then some θ else none := by
  by_cases hc : c ∈ C
  · simp only [hc, ↓reduceIte]
    have hmem : c ∈ mkRegionHeap C θ := by
      rw [← Finmap.mem_keys, keys_mkRegionHeap]
      exact hc
    obtain ⟨v, hv⟩ := Finmap.mem_iff.mp hmem
    have hent : (⟨c, v⟩ : Sigma (fun _ : Voxel ↦ σ)) ∈ (mkRegionHeap C θ).entries := by
      rw [← Finmap.mem_lookup_iff, Option.mem_def]
      exact hv
    simp only [mkRegionHeap, Multiset.mem_map, Sigma.mk.inj_iff, heq_eq_eq] at hent
    rcases hent with ⟨c', _, rfl, rfl⟩
    exact hv
  · simp only [hc, ↓reduceIte]
    rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, keys_mkRegionHeap]
    exact hc

@[simp]
theorem mkRegionHeap_empty (θ : σ) : mkRegionHeap (∅ : Finset Voxel) θ = ∅ := by
  apply Finmap.ext_lookup
  intro c
  simp [lookup_mkRegionHeap]

@[simp]
theorem mkRegionHeap_singleton (c : Voxel) (θ : σ) :
    mkRegionHeap {c} θ = Finmap.singleton c θ := by
  apply Finmap.ext_lookup
  intro x
  rw [lookup_mkRegionHeap]
  by_cases h : x = c
  · subst h
    simp
  · simp only [Finset.mem_singleton, h, ↓reduceIte]
    symm
    rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, Finmap.keys_singleton, Finset.mem_singleton]
    exact h

/-- Restrict a spatial heap to keys satisfying predicate `p`. -/
def filterKeys (h : SpatialHeap σ) (p : Voxel → Prop) [DecidablePred p] : SpatialHeap σ :=
  ⟨h.entries.filter (fun kv ↦ p kv.1), by
    rw [← Multiset.nodup_keys]
    have hsub : Multiset.keys (h.entries.filter (fun kv ↦ p kv.1)) ≤ h.entries.keys := by
      simp only [Multiset.keys]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
    exact Multiset.nodup_of_le hsub (Multiset.nodup_keys.mpr h.nodupKeys)⟩

@[simp]
theorem keys_filterKeys (h : SpatialHeap σ) (p : Voxel → Prop) [DecidablePred p] :
    (filterKeys h p).keys = h.keys.filter p := by
  ext c
  rw [Finset.mem_filter, Finmap.mem_keys, Finmap.mem_keys, Finmap.mem_def, Finmap.mem_def]
  simp only [filterKeys, Multiset.keys, Multiset.mem_map, Multiset.mem_filter]
  constructor
  · rintro ⟨kv, ⟨hkv, hp⟩, rfl⟩
    exact ⟨⟨kv, hkv, rfl⟩, hp⟩
  · rintro ⟨⟨kv, hkv, rfl⟩, hp⟩
    exact ⟨kv, ⟨hkv, hp⟩, rfl⟩

theorem lookup_filterKeys (h : SpatialHeap σ) (p : Voxel → Prop) [DecidablePred p] (c : Voxel) :
    (filterKeys h p).lookup c = if p c then h.lookup c else none := by
  by_cases hp : p c
  · simp only [hp, ↓reduceIte]
    cases hlook : h.lookup c with
    | none =>
        rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, keys_filterKeys, Finset.mem_filter]
        rw [Finmap.lookup_eq_none, ← Finmap.mem_keys] at hlook
        exact fun ⟨hm, _⟩ ↦ hlook hm
    | some v =>
        rw [← Option.mem_def, Finmap.mem_lookup_iff] at hlook ⊢
        simp [filterKeys, hlook, hp]
  · simp only [hp, ↓reduceIte]
    rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, keys_filterKeys, Finset.mem_filter]
    exact fun ⟨_, hpc⟩ ↦ hp hpc

theorem filterKeys_disjoint_compl (h : SpatialHeap σ) (p : Voxel → Prop) [DecidablePred p] :
    heapDisjoint (filterKeys h p) (filterKeys h (fun c ↦ ¬ p c)) := by
  rw [heapDisjoint_iff_keys, keys_filterKeys, keys_filterKeys, Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [Finset.mem_filter] at hc₁ hc₂
  exact hc₂.2 hc₁.2

theorem filterKeys_union_compl (h : SpatialHeap σ) (p : Voxel → Prop) [DecidablePred p] :
    heapUnion (filterKeys h p) (filterKeys h (fun c ↦ ¬ p c)) = h := by
  apply Finmap.ext_lookup
  intro c
  by_cases hp : p c
  · by_cases hm : c ∈ h.keys
    · have hc₁ : c ∈ (filterKeys h p).keys := by
        rw [keys_filterKeys, Finset.mem_filter]
        exact ⟨hm, hp⟩
      rw [heapUnion_lookup_left hc₁, lookup_filterKeys]
      simp only [hp, ↓reduceIte]
    · have hnot : c ∉ (heapUnion (filterKeys h p) (filterKeys h (fun c ↦ ¬ p c))).keys := by
        rw [heapUnion_keys, keys_filterKeys, keys_filterKeys]
        simp [hm]
      rw [Finmap.lookup_eq_none.mpr (fun hmem ↦ hnot (Finmap.mem_keys.mpr hmem)),
        Finmap.lookup_eq_none.mpr (fun hmem ↦ hm (Finmap.mem_keys.mpr hmem))]
  · have hnot₁ : c ∉ (filterKeys h p).keys := by
      rw [keys_filterKeys, Finset.mem_filter]
      exact fun ⟨_, hpc⟩ ↦ hp hpc
    rw [heapUnion_lookup_right hnot₁, lookup_filterKeys]
    simp only [hp, not_false_eq_true, ↓reduceIte]

/-- Pointwise override of a spatial heap `h` on a finite voxel region `C` with status `θ`,
preserving `dom(h)` when `C ⊆ dom(h)`. -/
def overrideRegion (h : SpatialHeap σ) (C : Finset Voxel) (θ : σ) : SpatialHeap σ :=
  heapUnion (mkRegionHeap C θ) (filterKeys h (fun c ↦ c ∉ C))

theorem keys_overrideRegion (h : SpatialHeap σ) (C : Finset Voxel) (θ : σ) :
    (overrideRegion h C θ).keys = C ∪ h.keys := by
  ext c
  rw [overrideRegion, heapUnion_keys, keys_mkRegionHeap, keys_filterKeys,
    Finset.mem_union, Finset.mem_union, Finset.mem_filter]
  tauto

theorem lookup_overrideRegion (h : SpatialHeap σ) (C : Finset Voxel) (θ : σ) (c : Voxel) :
    (overrideRegion h C θ).lookup c = if c ∈ C then some θ else h.lookup c := by
  by_cases hc : c ∈ C
  · simp only [hc, ↓reduceIte]
    rw [overrideRegion, heapUnion_lookup_left (by rw [keys_mkRegionHeap]; exact hc),
      lookup_mkRegionHeap]
    simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    rw [overrideRegion, heapUnion_lookup_right (by rw [keys_mkRegionHeap]; exact hc),
      lookup_filterKeys]
    simp only [hc, not_false_eq_true, ↓reduceIte]

/-- Heap equality on a finite domain `C` with constant status `θ` uniquely determines the heap. -/
theorem eq_mkRegionHeap_of_keys_lookup {h : SpatialHeap σ} {C : Finset Voxel} {θ : σ}
    (hkeys : h.keys = C) (hlook : ∀ c ∈ C, h.lookup c = some θ) :
    h = mkRegionHeap C θ := by
  apply Finmap.ext_lookup
  intro c
  rw [lookup_mkRegionHeap]
  split_ifs with hc
  · exact hlook c hc
  · rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, hkeys]
    exact hc

end HeapOperations

section Assertions

variable {σ : Type*}

/-- Empty heap assertion `emp`: `h ⊨ emp ↔ dom(h) = ∅` (Section 6.1.2, `main.tex:567`). -/
def emp : Assertion σ := fun h ↦ h.keys = ∅

/-- Single spatial voxel assertion `c ↦ θ`: `h ⊨ c ↦ θ ↔ dom(h) = {c} ∧ h(c) = θ`
(Section 6.1.2, `main.tex:572`). -/
def pointsTo (c : Voxel) (θ : σ) : Assertion σ :=
  fun h ↦ h.keys = {c} ∧ h.lookup c = some θ

/-- Spatial resource allocation `ℛ(C, θ)`: `dom(h) = C ∧ ∀ c ∈ C, h(c) = θ`
(Section 6.1.2, `main.tex:577`). -/
def region (C : Finset Voxel) (θ : σ) : Assertion σ :=
  fun h ↦ h.keys = C ∧ ∀ c ∈ C, h.lookup c = some θ

/-- Separating conjunction `P ∗ Q`: `∃ h₁ h₂, h₁ ⊥ h₂ ∧ h = h₁ ⊎ h₂ ∧ h₁ ⊨ P ∧ h₂ ⊨ Q`
(Section 6.1.2, `main.tex:583`). -/
def sepConj (P Q : Assertion σ) : Assertion σ :=
  fun h ↦ ∃ h₁ h₂, heapDisjoint h₁ h₂ ∧ h = heapUnion h₁ h₂ ∧ P h₁ ∧ Q h₂

/-- Pure logical assertion `φ` independent of the dynamic heap (Section 6.1.2, `main.tex:588`). -/
def pure (φ : Prop) : Assertion σ := fun _ ↦ φ

/-- Spatial wildcard `true` (`main.tex:437`). -/
def sTrue : Assertion σ := pure True

/-- Contradiction assertion `false` (`main.tex:704, 766`). -/
def sFalse : Assertion σ := pure False

/-- Logical entailment `P ⇒ Q` over spatial heaps. -/
def entails (P Q : Assertion σ) : Prop := ∀ h, P h → Q h

theorem emp_iff (h : SpatialHeap σ) : emp h ↔ h.keys = ∅ := Iff.rfl

theorem pointsTo_iff (c : Voxel) (θ : σ) (h : SpatialHeap σ) :
    pointsTo c θ h ↔ h.keys = {c} ∧ h.lookup c = some θ := Iff.rfl

theorem region_iff (C : Finset Voxel) (θ : σ) (h : SpatialHeap σ) :
    region C θ h ↔ h.keys = C ∧ ∀ c ∈ C, h.lookup c = some θ := Iff.rfl

theorem sepConj_iff (P Q : Assertion σ) (h : SpatialHeap σ) :
    sepConj P Q h ↔ ∃ h₁ h₂, heapDisjoint h₁ h₂ ∧ h = heapUnion h₁ h₂ ∧ P h₁ ∧ Q h₂ := Iff.rfl

theorem pure_iff (φ : Prop) (h : SpatialHeap σ) : pure φ h ↔ φ := Iff.rfl

theorem sTrue_holds (h : SpatialHeap σ) : sTrue h := trivial

theorem not_sFalse (h : SpatialHeap σ) : ¬ sFalse h := id

theorem entails_iff (P Q : Assertion σ) : entails P Q ↔ ∀ h, P h → Q h := Iff.rfl

theorem entails_refl (P : Assertion σ) : entails P P := fun _ hp ↦ hp

theorem entails_trans {P Q R : Assertion σ} (h₁ : entails P Q) (h₂ : entails Q R) :
    entails P R := fun h hp ↦ h₂ h (h₁ h hp)

theorem entails_sTrue (P : Assertion σ) : entails P sTrue := fun _ _ ↦ trivial

theorem sFalse_entails (P : Assertion σ) : entails sFalse P := fun _ hf ↦ False.elim hf

@[simp]
theorem emp_iff_eq_empty (h : SpatialHeap σ) : emp h ↔ h = ∅ := by
  constructor
  · intro hk
    apply Finmap.ext_lookup
    intro c
    rw [Finmap.lookup_empty, Finmap.lookup_eq_none, ← Finmap.mem_keys, hk]
    exact Finset.notMem_empty c
  · rintro rfl
    exact Finmap.keys_empty

theorem sepConj_comm (P Q : Assertion σ) : sepConj P Q = sepConj Q P := by
  funext h
  apply propext
  constructor <;> rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩ <;>
    exact ⟨h₂, h₁, heapDisjoint_symm hd, heapUnion_comm_of_disjoint hd, hq, hp⟩

theorem sepConj_assoc (P Q R : Assertion σ) :
    sepConj (sepConj P Q) R = sepConj P (sepConj Q R) := by
  funext h
  apply propext
  constructor
  · rintro ⟨h₁₂, h₃, hd₁₂₃, rfl, ⟨h₁, h₂, hd₁₂, rfl, hp, hq⟩, hr⟩
    rw [heapDisjoint_union_left] at hd₁₂₃
    refine ⟨h₁, heapUnion h₂ h₃, heapDisjoint_union_right.mpr ⟨hd₁₂, hd₁₂₃.1⟩,
      heapUnion_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd₁₂₃.2, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd₁₂₃, rfl, hp, ⟨h₂, h₃, hd₂₃, rfl, hq, hr⟩⟩
    rw [heapDisjoint_union_right] at hd₁₂₃
    refine ⟨heapUnion h₁ h₂, h₃, heapDisjoint_union_left.mpr ⟨hd₁₂₃.2, hd₂₃⟩,
      (heapUnion_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd₁₂₃.1, rfl, hp, hq⟩, hr⟩

@[simp]
theorem emp_sepConj (P : Assertion σ) : sepConj emp P = P := by
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, _, rfl, he, hp⟩
    rw [(emp_iff_eq_empty h₁).mp he, heapUnion_empty_left]
    exact hp
  · intro hp
    exact ⟨∅, h, heapDisjoint_empty_left h, (heapUnion_empty_left h).symm,
      (emp_iff_eq_empty ∅).mpr rfl, hp⟩

@[simp]
theorem sepConj_emp (P : Assertion σ) : sepConj P emp = P := by
  rw [sepConj_comm, emp_sepConj]

theorem sepConj_mono {P₁ P₂ Q₁ Q₂ : Assertion σ}
    (hP : entails P₁ P₂) (hQ : entails Q₁ Q₂) :
    entails (sepConj P₁ Q₁) (sepConj P₂ Q₂) := by
  rintro h ⟨h₁, h₂, hd, rfl, hp, hq⟩
  exact ⟨h₁, h₂, hd, rfl, hP h₁ hp, hQ h₂ hq⟩

theorem entails_sepConj_sTrue (P : Assertion σ) : entails P (sepConj P sTrue) := by
  intro h hp
  exact ⟨h, ∅, heapDisjoint_empty_right h, (heapUnion_empty_right h).symm, hp, trivial⟩

@[simp]
theorem sepConj_sFalse_left (P : Assertion σ) : sepConj sFalse P = sFalse := by
  funext h
  apply propext
  constructor
  · rintro ⟨_, _, _, _, hf, _⟩; exact hf
  · intro hf; exact False.elim hf

@[simp]
theorem sepConj_sFalse_right (P : Assertion σ) : sepConj P sFalse = sFalse := by
  rw [sepConj_comm, sepConj_sFalse_left]

/-- Iterated separating conjunction `⊛_{c ∈ C} f c` over a finite voxel set `C`
(Section 6.1.2, `main.tex:579`). -/
def iterSepConj (C : Finset Voxel) (f : Voxel → Assertion σ) : Assertion σ :=
  @Finset.fold _ _ sepConj ⟨sepConj_comm⟩ ⟨sepConj_assoc⟩ emp f C

@[simp]
theorem iterSepConj_empty (f : Voxel → Assertion σ) :
    iterSepConj (∅ : Finset Voxel) f = emp := by
  simp [iterSepConj]

theorem iterSepConj_insert {C : Finset Voxel} {c : Voxel} (hc : c ∉ C)
    (f : Voxel → Assertion σ) :
    iterSepConj (insert c C) f = sepConj (f c) (iterSepConj C f) := by
  let _ : Std.Commutative (sepConj (σ := σ)) := ⟨sepConj_comm⟩
  let _ : Std.Associative (sepConj (σ := σ)) := ⟨sepConj_assoc⟩
  exact Finset.fold_insert hc

/-- Constructive inhabitation of `ℛ(C, θ)` by `mkRegionHeap C θ`. -/
theorem mkRegionHeap_satisfies_region (C : Finset Voxel) (θ : σ) :
    region C θ (mkRegionHeap C θ) := by
  refine ⟨keys_mkRegionHeap C θ, fun c hc ↦ ?_⟩
  rw [lookup_mkRegionHeap]
  simp only [hc, ↓reduceIte]

/-- Exact uniqueness: `h ⊨ ℛ(C, θ)` iff `h = mkRegionHeap C θ`. -/
theorem region_iff_eq_mkRegionHeap (C : Finset Voxel) (θ : σ) (h : SpatialHeap σ) :
    region C θ h ↔ h = mkRegionHeap C θ := by
  constructor
  · rintro ⟨hkeys, hlook⟩
    exact eq_mkRegionHeap_of_keys_lookup hkeys hlook
  · rintro rfl
    exact mkRegionHeap_satisfies_region C θ

@[simp]
theorem region_empty (θ : σ) : region (∅ : Finset Voxel) θ = emp := by
  funext h
  apply propext
  simp [region, emp]

@[simp]
theorem region_singleton (c : Voxel) (θ : σ) : region {c} θ = pointsTo c θ := by
  funext h
  apply propext
  simp [region, pointsTo]

/-- Splitting/merging of spatial resource assertions over disjoint voxel sets:
if `A ∩ B = ∅`, then `ℛ(A ∪ B, θ) = ℛ(A, θ) ∗ ℛ(B, θ)`. -/
theorem region_union_of_disjoint {A B : Finset Voxel} (hAB : Disjoint A B) (θ : σ) :
    region (A ∪ B) θ = sepConj (region A θ) (region B θ) := by
  funext h
  apply propext
  constructor
  · intro hr
    have hdisj : heapDisjoint (mkRegionHeap A θ) (mkRegionHeap B θ) := by
      rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]
      exact hAB
    refine ⟨mkRegionHeap A θ, mkRegionHeap B θ, hdisj, ?_,
      mkRegionHeap_satisfies_region A θ, mkRegionHeap_satisfies_region B θ⟩
    rw [(region_iff_eq_mkRegionHeap (A ∪ B) θ h).mp hr]
    apply Finmap.ext_lookup
    intro c
    by_cases hcA : c ∈ A
    · rw [heapUnion_lookup_left (by rw [keys_mkRegionHeap]; exact hcA),
        lookup_mkRegionHeap, lookup_mkRegionHeap]
      simp only [Finset.mem_union, hcA, true_or, ↓reduceIte]
    · rw [heapUnion_lookup_right (by rw [keys_mkRegionHeap]; exact hcA),
        lookup_mkRegionHeap, lookup_mkRegionHeap]
      by_cases hcB : c ∈ B
      · simp only [Finset.mem_union, hcB, or_true, ↓reduceIte]
      · simp only [Finset.mem_union, hcA, hcB, or_self, ↓reduceIte]
  · rintro ⟨h₁, h₂, hd, rfl, hr₁, hr₂⟩
    refine ⟨by rw [heapUnion_keys, hr₁.1, hr₂.1], fun c hc ↦ ?_⟩
    rw [Finset.mem_union] at hc
    rcases hc with hcA | hcB
    · rw [heapUnion_lookup_left (by rw [hr₁.1]; exact hcA)]
      exact hr₁.2 c hcA
    · rw [heapUnion_lookup_right_of_disjoint hd (by rw [hr₂.1]; exact hcB)]
      exact hr₂.2 c hcB

/-- Decomposition of `ℛ(B, θ)` along a subset `A ⊆ B`:
`ℛ(B, θ) = ℛ(A, θ) ∗ ℛ(B \ A, θ)`. -/
theorem region_sdiff_sepConj {A B : Finset Voxel} (hAB : A ⊆ B) (θ : σ) :
    region B θ = sepConj (region A θ) (region (B \ A) θ) := by
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hunion, region_union_of_disjoint Finset.disjoint_sdiff]
  simp [hunion]

/-- Equivalence between spatial resource allocation `ℛ(C, θ)` and iterated separating conjunction
`⊛_{c ∈ C} (c ↦ θ)` (Section 6.1.2, `main.tex:579`). -/
theorem region_iff_iterSepConj (C : Finset Voxel) (θ : σ) :
    region C θ = iterSepConj C (fun c ↦ pointsTo c θ) := by
  induction C using Finset.induction_on with
  | empty =>
      rw [region_empty, iterSepConj_empty]
  | insert c s hcs ih =>
      have hdisj : Disjoint ({c} : Finset Voxel) s := Finset.disjoint_singleton_left.mpr hcs
      have hrep : insert c s = {c} ∪ s := (Finset.singleton_union c s).symm
      rw [hrep, region_union_of_disjoint hdisj, region_singleton, ih, ← hrep,
        iterSepConj_insert hcs]

/-- Separating conjunction of two spatial regions implies set disjointness of their footprints. -/
theorem region_sepConj_disjoint {C₁ C₂ : Finset Voxel} {θ₁ θ₂ : σ} {h : SpatialHeap σ}
    (hsat : sepConj (region C₁ θ₁) (region C₂ θ₂) h) :
    Disjoint C₁ C₂ := by
  rcases hsat with ⟨h₁, h₂, hd, _, hr₁, hr₂⟩
  rw [heapDisjoint_iff_keys, hr₁.1, hr₂.1] at hd
  exact hd

/-- **Axiom: Spatial Disjointness and Collision** (Section 6.8 Eq. (10) & Section 6.10 Eq. (13),
`main.tex:704, 766`): whenever `C₁ ∩ C₂ ≠ ∅`, the separating conjunction
`ℛ(C₁, θ₁) ∗ ℛ(C₂, θ₂)` entails `false`. -/
theorem spatial_disjointness_collision {C₁ C₂ : Finset Voxel} (θ₁ θ₂ : σ)
    (hinter : (C₁ ∩ C₂).Nonempty) :
    entails (sepConj (region C₁ θ₁) (region C₂ θ₂)) sFalse := by
  intro h hsat
  have hdisj := region_sepConj_disjoint hsat
  rcases hinter with ⟨c, hc⟩
  rw [Finset.mem_inter] at hc
  exact Finset.disjoint_left.mp hdisj hc.1 hc.2

/-- Exact satisfiability criterion for two spatial regions:
`∃ h, h ⊨ ℛ(C₁, θ₁) ∗ ℛ(C₂, θ₂)` iff `C₁` and `C₂` are disjoint (`main.tex:592`). -/
theorem region_sepConj_satisfiable_iff (C₁ C₂ : Finset Voxel) (θ₁ θ₂ : σ) :
    (∃ h : SpatialHeap σ, sepConj (region C₁ θ₁) (region C₂ θ₂) h) ↔ Disjoint C₁ C₂ := by
  constructor
  · rintro ⟨h, hsat⟩
    exact region_sepConj_disjoint hsat
  · intro hdisj
    refine ⟨heapUnion (mkRegionHeap C₁ θ₁) (mkRegionHeap C₂ θ₂),
      mkRegionHeap C₁ θ₁, mkRegionHeap C₂ θ₂, ?_, rfl,
      mkRegionHeap_satisfies_region C₁ θ₁, mkRegionHeap_satisfies_region C₂ θ₂⟩
    rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]
    exact hdisj

/-- Iterated disjoint heap composition over a list of sub-heaps (Section 8.1, Eq. (14),
`main.tex:932`). -/
def heapBigUnion : List (SpatialHeap σ) → SpatialHeap σ
  | [] => ∅
  | h :: hs => heapUnion h (heapBigUnion hs)

theorem keys_heapBigUnion (hs : List (SpatialHeap σ)) :
    (heapBigUnion hs).keys = hs.foldr (fun h acc ↦ h.keys ∪ acc) ∅ := by
  induction hs with
  | nil => simp [heapBigUnion]
  | cons h hs ih => simp [heapBigUnion, heapUnion_keys, ih]

/-- Pairwise disjointness of a list of sub-heaps guarantees lookup preservation in the
composed global spatial heap `h = h_1 ⊎ h_2 ⊎ ... ⊎ h_k` (Eq. (14), `main.tex:932`). -/
theorem lookup_heapBigUnion_of_pairwise {hs : List (SpatialHeap σ)}
    (hpw : hs.Pairwise heapDisjoint) {h : SpatialHeap σ} (hh : h ∈ hs)
    {c : Voxel} (hc : c ∈ h.keys) :
    (heapBigUnion hs).lookup c = h.lookup c := by
  induction hs with
  | nil => cases hh
  | cons h₀ rest ih =>
      rw [List.pairwise_cons] at hpw
      rw [List.mem_cons] at hh
      rcases hh with rfl | hrest
      · exact heapUnion_lookup_left hc
      · have hd : heapDisjoint h₀ h := hpw.1 h hrest
        have hnot : c ∉ h₀.keys :=
          Finset.disjoint_right.mp ((heapDisjoint_iff_keys h₀ h).mp hd) hc
        rw [heapBigUnion, heapUnion_lookup_right hnot]
        exact ih hpw.2 hrest

end Assertions

attribute [nolint defsWithUnderscore]
  instReprStatus instReprStatus.repr instDecidableEqStatus instReprDualStatus
  instReprDualStatus.repr instDecidableEqDualStatus SpatialHeap Assertion heapDisjoint heapUnion
  mkRegionHeap filterKeys overrideRegion emp pointsTo region sepConj pure sTrue sFalse entails
  iterSepConj heapBigUnion

end Papers.arxiv_2605_10437
