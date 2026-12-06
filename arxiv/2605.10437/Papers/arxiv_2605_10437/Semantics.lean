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

public import Papers.arxiv_2605_10437.SpatialHeap

import Mathlib.Tactic.Tauto

/-!
# Zero-Store Operational Semantics, Proof Rules, and G00/G01 Soundness

This module formalizes Sections 6.2–6.10 of Yeonseok Lee,
*"Separation Logic for Verifying Physical Collisions of CNC Programs"*
(`arXiv:2605.10437v1`, `main.tex`).

## Main definitions

- `Cmd`: zero-store target language with `skip`, heap mutation `[c] := θ`, local spatial
  assertions `assertLocal P`, pure assertions `assertPure φ`, conditional mutation, finite
  region loops `foreach`, sequential composition `seq`, `g00`, and `g01` (Sections 6.2, 6.4–6.5).
- `G00Safe`, `G01Safe`, `motionUpdate`: safety guards and piecewise heap transitions matching
  `S_G00 ∪ F_G00` (`main.tex:644-647`) and `S_G01 ∪ F_G01` (`main.tex:663-670`).
- `Eval`: deterministic, footprint-local big-step operational semantics (`some h'` for normal
  termination, `none` for deterministic `fault`).
- `ValidTriple`: Separation Logic triple validity `⊨ {P} C {Q}` (Section 6.3, `main.tex:625`).

## Main results

- `eval_deterministic`, `eval_total`: determinism and totality of `Eval`.
- `eval_frame_ok`: Yang–O'Hearn frame locality for every command in `Cmd`.
- `frame_rule`: The Frame Rule (Section 6.7.1, Eq. (8), `main.tex:688`).
- `rule_of_consequence`: The Rule of Consequence (Section 6.7.2, Eq. (9), `main.tex:696`).
- `seq_rule`, `mutate_rule`, `assertLocal_rule`, `assertPure_rule`, `foreach_rule`: structural
  and primitive inference rules.
- `g00_reduction_equiv`, `g00_rule`, `g00_rule_swept`, `g00_workspace_rule`:
  G00 reduction, inference rules (Section 6.9.1, Eq. (11), `main.tex:719-729`), and
  `g00_fault_of_obstacle`.
- `g01_rule`, `g01_rule_swept`, `g01_rule_of_disjoint_empty`, `g01_fault_of_environment`:
  G01 inference rules (Section 6.9.2, Eq. (12), `main.tex:739-749`) and sharp postcondition.
- `counterexample_g01_literal_postcondition`, `counterexample_g01_reduction_ghost_tool`,
  `counterexample_total_mutate_breaks_frame_rule`, `counterexample_exact_assert_breaks_frame_rule`,
  `counterexample_g00_g01_without_containment`: counterexamples (`README.md`).
-/

public section

namespace Papers.arxiv_2605_10437

/-- Zero-store target language primitives and CNC motion commands
(Sections 6.2, 6.4–6.5, `main.tex:595-670`). -/
inductive Cmd : Type
  | skip
  | mutate (c : Voxel) (θ : Status)
  | assertLocal (P : Assertion Status)
  | assertPure (φ : Prop)
  | ifEqThenMutate (c : Voxel) (expected target : Status)
  | foreach (V : Finset Voxel) (θ : Status)
  | foreachIfEq (V : Finset Voxel) (expected target : Status)
  | seq (c₁ c₂ : Cmd)
  | g00 (vStart vFinal vPath : Finset Voxel)
  | g01 (vStart vFinal vPath : Finset Voxel)

/-- Piecewise spatial heap update shared by `S_G00` (`main.tex:645`) and `S_G01`
(`main.tex:665`): maps `vFinal` to `Tool`, `vPath \ vFinal` to `Empty`, and preserves all
voxels outside `vPath`. -/
def motionUpdate (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) : SpatialHeap Status :=
  overrideRegion (overrideRegion h (vPath \ vFinal) .empty) vFinal .tool

theorem keys_motionUpdate (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) :
    (motionUpdate h vFinal vPath).keys = vFinal ∪ (vPath \ vFinal) ∪ h.keys := by
  simp only [motionUpdate, keys_overrideRegion, Finset.union_assoc]

theorem keys_motionUpdate_of_subset {h : SpatialHeap Status} {vFinal vPath : Finset Voxel}
    (hfin : vFinal ⊆ vPath) (hdom : vPath ⊆ h.keys) :
    (motionUpdate h vFinal vPath).keys = h.keys := by
  rw [keys_motionUpdate]
  ext c
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro hc
    rcases hc with (hf | ⟨hp, _⟩) | hh
    · exact hdom (hfin hf)
    · exact hdom hp
    · exact hh
  · exact Or.inr

theorem lookup_motionUpdate (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) (c : Voxel) :
    (motionUpdate h vFinal vPath).lookup c =
      if c ∈ vFinal then some .tool
      else if c ∈ vPath \ vFinal then some .empty
      else h.lookup c := by
  simp only [motionUpdate, lookup_overrideRegion]

/-- Safety predicate for `G00` rapid traversal (`S_G00` with footprint ownership `vPath ⊆ dom(h)`
and `vFinal ⊆ vPath`, `main.tex:645`). -/
def G00Safe (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) : Prop :=
  vPath ⊆ h.keys ∧ vFinal ⊆ vPath ∧
    ∀ c ∈ vPath, h.lookup c ≠ some .environment ∧ h.lookup c ≠ some .stock

/-- Safety predicate for `G01` linear cutting (`S_G01` with footprint ownership `vPath ⊆ dom(h)`
and `vFinal ⊆ vPath`, `main.tex:665`). -/
def G01Safe (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) : Prop :=
  vPath ⊆ h.keys ∧ vFinal ⊆ vPath ∧
    ∀ c ∈ vPath, h.lookup c ≠ some .environment

theorem g00Safe_iff (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) :
    G00Safe h vFinal vPath ↔
      vPath ⊆ h.keys ∧ vFinal ⊆ vPath ∧
        ∀ c ∈ vPath, h.lookup c ≠ some .environment ∧ h.lookup c ≠ some .stock :=
  Iff.rfl

theorem g01Safe_iff (h : SpatialHeap Status) (vFinal vPath : Finset Voxel) :
    G01Safe h vFinal vPath ↔
      vPath ⊆ h.keys ∧ vFinal ⊆ vPath ∧
        ∀ c ∈ vPath, h.lookup c ≠ some .environment :=
  Iff.rfl

/-- Conditional region update corresponding to
`foreach c ∈ V do if [c] == expected then [c] := target` (`main.tex:658`). -/
def foreachIfEqUpdate (h : SpatialHeap Status) (V : Finset Voxel) (expected target : Status) :
    SpatialHeap Status :=
  overrideRegion h (V.filter (fun c ↦ h.lookup c = some expected)) target

theorem keys_foreachIfEqUpdate_of_subset {h : SpatialHeap Status} {V : Finset Voxel}
    (hV : V ⊆ h.keys) (expected target : Status) :
    (foreachIfEqUpdate h V expected target).keys = h.keys := by
  rw [foreachIfEqUpdate, keys_overrideRegion]
  ext c
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hv, _⟩ | hh)
    · exact hV hv
    · exact hh
  · exact Or.inr

theorem lookup_foreachIfEqUpdate (h : SpatialHeap Status) (V : Finset Voxel)
    (expected target : Status) (c : Voxel) :
    (foreachIfEqUpdate h V expected target).lookup c =
      if c ∈ V ∧ h.lookup c = some expected then some target else h.lookup c := by
  simp only [foreachIfEqUpdate, lookup_overrideRegion, Finset.mem_filter]

/-- Footprint-local big-step operational semantics `Eval C h r` where `r = some h'` denotes
normal termination in heap `h'` and `r = none` denotes deterministic `fault`
(Sections 6.2–6.5, `main.tex:595-670`). -/
inductive Eval : Cmd → SpatialHeap Status → Option (SpatialHeap Status) → Prop
  | skip (h : SpatialHeap Status) :
      Eval .skip h (some h)
  | mutate_ok {h : SpatialHeap Status} {c : Voxel} {θ : Status} (hc : c ∈ h.keys) :
      Eval (.mutate c θ) h (some (h.insert c θ))
  | mutate_fault {h : SpatialHeap Status} {c : Voxel} {θ : Status} (hc : c ∉ h.keys) :
      Eval (.mutate c θ) h none
  | assertLocal_ok {h : SpatialHeap Status} {P : Assertion Status} (hp : sepConj P sTrue h) :
      Eval (.assertLocal P) h (some h)
  | assertLocal_fault {h : SpatialHeap Status} {P : Assertion Status}
      (hp : ¬ sepConj P sTrue h) :
      Eval (.assertLocal P) h none
  | assertPure_ok {h : SpatialHeap Status} {φ : Prop} (hφ : φ) :
      Eval (.assertPure φ) h (some h)
  | assertPure_fault {h : SpatialHeap Status} {φ : Prop} (hφ : ¬ φ) :
      Eval (.assertPure φ) h none
  | ifEqThenMutate_ok {h : SpatialHeap Status} {c : Voxel} {expected target : Status}
      (hc : c ∈ h.keys) :
      Eval (.ifEqThenMutate c expected target) h
        (some (if h.lookup c = some expected then h.insert c target else h))
  | ifEqThenMutate_fault {h : SpatialHeap Status} {c : Voxel} {expected target : Status}
      (hc : c ∉ h.keys) :
      Eval (.ifEqThenMutate c expected target) h none
  | foreach_ok {h : SpatialHeap Status} {V : Finset Voxel} {θ : Status} (hV : V ⊆ h.keys) :
      Eval (.foreach V θ) h (some (overrideRegion h V θ))
  | foreach_fault {h : SpatialHeap Status} {V : Finset Voxel} {θ : Status} (hV : ¬ V ⊆ h.keys) :
      Eval (.foreach V θ) h none
  | foreachIfEq_ok {h : SpatialHeap Status} {V : Finset Voxel} {expected target : Status}
      (hV : V ⊆ h.keys) :
      Eval (.foreachIfEq V expected target) h (some (foreachIfEqUpdate h V expected target))
  | foreachIfEq_fault {h : SpatialHeap Status} {V : Finset Voxel} {expected target : Status}
      (hV : ¬ V ⊆ h.keys) :
      Eval (.foreachIfEq V expected target) h none
  | seq_ok {c₁ c₂ : Cmd} {h h₁ : SpatialHeap Status} {r : Option (SpatialHeap Status)}
      (h1 : Eval c₁ h (some h₁)) (h2 : Eval c₂ h₁ r) :
      Eval (.seq c₁ c₂) h r
  | seq_fault {c₁ c₂ : Cmd} {h : SpatialHeap Status} (h1 : Eval c₁ h none) :
      Eval (.seq c₁ c₂) h none
  | g00_ok {h : SpatialHeap Status} {vStart vFinal vPath : Finset Voxel}
      (hsafe : G00Safe h vFinal vPath) :
      Eval (.g00 vStart vFinal vPath) h (some (motionUpdate h vFinal vPath))
  | g00_fault {h : SpatialHeap Status} {vStart vFinal vPath : Finset Voxel}
      (hunsafe : ¬ G00Safe h vFinal vPath) :
      Eval (.g00 vStart vFinal vPath) h none
  | g01_ok {h : SpatialHeap Status} {vStart vFinal vPath : Finset Voxel}
      (hsafe : G01Safe h vFinal vPath) :
      Eval (.g01 vStart vFinal vPath) h (some (motionUpdate h vFinal vPath))
  | g01_fault {h : SpatialHeap Status} {vStart vFinal vPath : Finset Voxel}
      (hunsafe : ¬ G01Safe h vFinal vPath) :
      Eval (.g01 vStart vFinal vPath) h none

/-- Operational semantics `Eval` is deterministic: every command from every spatial heap has at
most one outcome (either a unique post-heap or `fault`). -/
theorem eval_deterministic {C : Cmd} {h : SpatialHeap Status} {r₁ r₂ : Option (SpatialHeap Status)}
    (he₁ : Eval C h r₁) (he₂ : Eval C h r₂) : r₁ = r₂ := by
  induction he₁ generalizing r₂ with
  | skip => cases he₂; rfl
  | mutate_ok hc => cases he₂ with
    | mutate_ok => rfl
    | mutate_fault hnc => exact absurd hc hnc
  | mutate_fault hc => cases he₂ with
    | mutate_ok h' => exact absurd h' hc
    | mutate_fault => rfl
  | assertLocal_ok hp => cases he₂ with
    | assertLocal_ok => rfl
    | assertLocal_fault hnp => exact absurd hp hnp
  | assertLocal_fault hp => cases he₂ with
    | assertLocal_ok h' => exact absurd h' hp
    | assertLocal_fault => rfl
  | assertPure_ok hφ => cases he₂ with
    | assertPure_ok => rfl
    | assertPure_fault hnφ => exact absurd hφ hnφ
  | assertPure_fault hφ => cases he₂ with
    | assertPure_ok h' => exact absurd h' hφ
    | assertPure_fault => rfl
  | ifEqThenMutate_ok hc => cases he₂ with
    | ifEqThenMutate_ok => rfl
    | ifEqThenMutate_fault hnc => exact absurd hc hnc
  | ifEqThenMutate_fault hc => cases he₂ with
    | ifEqThenMutate_ok h' => exact absurd h' hc
    | ifEqThenMutate_fault => rfl
  | foreach_ok hV => cases he₂ with
    | foreach_ok => rfl
    | foreach_fault hnV => exact absurd hV hnV
  | foreach_fault hV => cases he₂ with
    | foreach_ok h' => exact absurd h' hV
    | foreach_fault => rfl
  | foreachIfEq_ok hV => cases he₂ with
    | foreachIfEq_ok => rfl
    | foreachIfEq_fault hnV => exact absurd hV hnV
  | foreachIfEq_fault hV => cases he₂ with
    | foreachIfEq_ok h' => exact absurd h' hV
    | foreachIfEq_fault => rfl
  | seq_ok h1 h2 ih1 ih2 => cases he₂ with
    | seq_ok h1' h2' =>
        have hmid := ih1 h1'
        injection hmid with heq
        subst heq
        exact ih2 h2'
    | seq_fault h1' =>
        have := ih1 h1'
        cases this
  | seq_fault h1 ih1 => cases he₂ with
    | seq_ok h1' _ =>
        have := ih1 h1'
        cases this
    | seq_fault => rfl
  | g00_ok hsafe => cases he₂ with
    | g00_ok => rfl
    | g00_fault hn => exact absurd hsafe hn
  | g00_fault hunsafe => cases he₂ with
    | g00_ok hs => exact absurd hs hunsafe
    | g00_fault => rfl
  | g01_ok hsafe => cases he₂ with
    | g01_ok => rfl
    | g01_fault hn => exact absurd hsafe hn
  | g01_fault hunsafe => cases he₂ with
    | g01_ok hs => exact absurd hs hunsafe
    | g01_fault => rfl

/-- Operational semantics `Eval` is total: every command on every spatial heap yields either a
normal post-heap or `fault`. -/
theorem eval_total (C : Cmd) (h : SpatialHeap Status) :
    ∃ r : Option (SpatialHeap Status), Eval C h r := by
  classical
  induction C generalizing h with
  | skip => exact ⟨some h, .skip h⟩
  | mutate c θ =>
      by_cases hc : c ∈ h.keys
      · exact ⟨some (h.insert c θ), .mutate_ok hc⟩
      · exact ⟨none, .mutate_fault hc⟩
  | assertLocal P =>
      by_cases hp : sepConj P sTrue h
      · exact ⟨some h, .assertLocal_ok hp⟩
      · exact ⟨none, .assertLocal_fault hp⟩
  | assertPure φ =>
      by_cases hφ : φ
      · exact ⟨some h, .assertPure_ok hφ⟩
      · exact ⟨none, .assertPure_fault hφ⟩
  | ifEqThenMutate c expected target =>
      by_cases hc : c ∈ h.keys
      · exact ⟨_, .ifEqThenMutate_ok hc⟩
      · exact ⟨none, .ifEqThenMutate_fault hc⟩
  | foreach V θ =>
      by_cases hV : V ⊆ h.keys
      · exact ⟨some (overrideRegion h V θ), .foreach_ok hV⟩
      · exact ⟨none, .foreach_fault hV⟩
  | foreachIfEq V expected target =>
      by_cases hV : V ⊆ h.keys
      · exact ⟨some (foreachIfEqUpdate h V expected target), .foreachIfEq_ok hV⟩
      · exact ⟨none, .foreachIfEq_fault hV⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      obtain ⟨r₁, hr₁⟩ := ih₁ h
      cases r₁ with
      | none => exact ⟨none, .seq_fault hr₁⟩
      | some h₁ =>
          obtain ⟨r₂, hr₂⟩ := ih₂ h₁
          exact ⟨r₂, .seq_ok hr₁ hr₂⟩
  | g00 vStart vFinal vPath =>
      by_cases hs : G00Safe h vFinal vPath
      · exact ⟨some (motionUpdate h vFinal vPath), .g00_ok hs⟩
      · exact ⟨none, .g00_fault hs⟩
  | g01 vStart vFinal vPath =>
      by_cases hs : G01Safe h vFinal vPath
      · exact ⟨some (motionUpdate h vFinal vPath), .g01_ok hs⟩
      · exact ⟨none, .g01_fault hs⟩

private lemma insert_keys_of_mem {h : SpatialHeap Status} {c : Voxel} {θ : Status}
    (hc : c ∈ h.keys) : (h.insert c θ).keys = h.keys := by
  ext x
  rw [Finmap.mem_keys, Finmap.mem_keys, Finmap.mem_insert]
  exact ⟨fun hx ↦ hx.elim (fun heq ↦ heq ▸ Finmap.mem_keys.mp hc) id, Or.inr⟩

private lemma overrideRegion_union_of_subset_disjoint {h₁ h₂ : SpatialHeap Status}
    {V : Finset Voxel} (hV : V ⊆ h₁.keys) (θ : Status) :
    overrideRegion (heapUnion h₁ h₂) V θ = heapUnion (overrideRegion h₁ V θ) h₂ := by
  apply Finmap.ext_lookup
  intro c
  rw [lookup_overrideRegion]
  by_cases hcV : c ∈ V
  · simp only [hcV, ↓reduceIte]
    have hc1 : c ∈ (overrideRegion h₁ V θ).keys := by
      rw [keys_overrideRegion, Finset.mem_union]; exact Or.inl hcV
    rw [heapUnion_lookup_left hc1, lookup_overrideRegion]
    simp only [hcV, ↓reduceIte]
  · simp only [hcV, ↓reduceIte]
    by_cases hc1 : c ∈ h₁.keys
    · have hc1' : c ∈ (overrideRegion h₁ V θ).keys := by
        rw [keys_overrideRegion, Finset.mem_union]; exact Or.inr hc1
      rw [heapUnion_lookup_left hc1, heapUnion_lookup_left hc1', lookup_overrideRegion]
      simp only [hcV, ↓reduceIte]
    · have hc1' : c ∉ (overrideRegion h₁ V θ).keys := by
        rw [keys_overrideRegion, Finset.mem_union]
        exact fun h' ↦ hc1 (h'.elim (fun hv ↦ hV hv) id)
      rw [heapUnion_lookup_right hc1, heapUnion_lookup_right hc1']

private lemma motionUpdate_union_of_subset_disjoint {h₁ h₂ : SpatialHeap Status}
    {vFinal vPath : Finset Voxel} (hfin : vFinal ⊆ vPath) (hdom : vPath ⊆ h₁.keys) :
    motionUpdate (heapUnion h₁ h₂) vFinal vPath =
      heapUnion (motionUpdate h₁ vFinal vPath) h₂ := by
  have hsub1 : vPath \ vFinal ⊆ h₁.keys := Finset.Subset.trans Finset.sdiff_subset hdom
  have hdom1 : (overrideRegion h₁ (vPath \ vFinal) .empty).keys = h₁.keys := by
    rw [keys_overrideRegion]
    exact Finset.union_eq_right.mpr hsub1
  have hfin1 : vFinal ⊆ (overrideRegion h₁ (vPath \ vFinal) .empty).keys := by
    rw [hdom1]
    exact Finset.Subset.trans hfin hdom
  unfold motionUpdate
  rw [overrideRegion_union_of_subset_disjoint hsub1 .empty,
    overrideRegion_union_of_subset_disjoint hfin1 .tool]

/-- Locality (Frame Property) of `Eval`: if `C` executes normally from `h₁` to `h₁'`, then for
every disjoint frame heap `h₂ ⊥ h₁`, `C` executes normally from `h₁ ⊎ h₂` to `h₁' ⊎ h₂` with
`h₁' ⊥ h₂`. -/
theorem eval_frame_ok {C : Cmd} {h₁ h₁' h₂ : SpatialHeap Status}
    (he : Eval C h₁ (some h₁')) (hd : heapDisjoint h₁ h₂) :
    heapDisjoint h₁' h₂ ∧ Eval C (heapUnion h₁ h₂) (some (heapUnion h₁' h₂)) := by
  induction C generalizing h₁ h₁' with
  | skip =>
      cases he
      exact ⟨hd, .skip _⟩
  | mutate c θ =>
      cases he with
      | mutate_ok hc =>
          have hkeys : (h₁.insert c θ).keys = h₁.keys := insert_keys_of_mem hc
          have hd' : heapDisjoint (h₁.insert c θ) h₂ := by
            rw [heapDisjoint_iff_keys, hkeys]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
          have hc' : c ∈ (heapUnion h₁ h₂).keys := by
            rw [heapUnion_keys, Finset.mem_union]; exact Or.inl hc
          have heq : (heapUnion h₁ h₂).insert c θ = heapUnion (h₁.insert c θ) h₂ :=
            Finmap.insert_union
          rw [← heq]
          exact ⟨hd', .mutate_ok hc'⟩
  | assertLocal P =>
      cases he with
      | assertLocal_ok hp =>
          rw [sepConj_iff] at hp
          rcases hp with ⟨ha, hb, hab, rfl, hPa, _⟩
          rw [heapDisjoint_union_left] at hd
          have hp' : sepConj P sTrue (heapUnion (heapUnion ha hb) h₂) :=
            (sepConj_iff P sTrue _).mpr
              ⟨ha, heapUnion hb h₂, heapDisjoint_union_right.mpr ⟨hab, hd.1⟩,
                heapUnion_assoc ha hb h₂, hPa, sTrue_holds _⟩
          exact ⟨heapDisjoint_union_left.mpr hd, .assertLocal_ok hp'⟩
  | assertPure φ =>
      cases he with
      | assertPure_ok hφ =>
          exact ⟨hd, .assertPure_ok hφ⟩
  | ifEqThenMutate c expected target =>
      cases he with
      | ifEqThenMutate_ok hc =>
          have hc' : c ∈ (heapUnion h₁ h₂).keys := by
            rw [heapUnion_keys, Finset.mem_union]; exact Or.inl hc
          have hlook : (heapUnion h₁ h₂).lookup c = h₁.lookup c := heapUnion_lookup_left hc
          by_cases hcond : h₁.lookup c = some expected
          · have hkeys : (h₁.insert c target).keys = h₁.keys := insert_keys_of_mem hc
            have hd' : heapDisjoint (h₁.insert c target) h₂ := by
              rw [heapDisjoint_iff_keys, hkeys]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
            simp only [hcond, ↓reduceIte]
            refine ⟨hd', ?_⟩
            have heval := Eval.ifEqThenMutate_ok (expected := expected) (target := target) hc'
            rw [hlook] at heval
            simp only [hcond, ↓reduceIte, Finmap.insert_union] at heval
            exact heval
          · simp only [hcond, ↓reduceIte]
            refine ⟨hd, ?_⟩
            have heval := Eval.ifEqThenMutate_ok (expected := expected) (target := target) hc'
            rw [hlook] at heval
            simp only [hcond, ↓reduceIte] at heval
            exact heval
  | foreach V θ =>
      cases he with
      | foreach_ok hV =>
          have hkeys : (overrideRegion h₁ V θ).keys = h₁.keys := by
            rw [keys_overrideRegion]; exact Finset.union_eq_right.mpr hV
          have hd' : heapDisjoint (overrideRegion h₁ V θ) h₂ := by
            rw [heapDisjoint_iff_keys, hkeys]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
          have hV' : V ⊆ (heapUnion h₁ h₂).keys := by
            rw [heapUnion_keys]; exact Finset.Subset.trans hV Finset.subset_union_left
          rw [← overrideRegion_union_of_subset_disjoint hV θ]
          exact ⟨hd', .foreach_ok hV'⟩
  | foreachIfEq V expected target =>
      cases he with
      | foreachIfEq_ok hV =>
          have hkeys : (foreachIfEqUpdate h₁ V expected target).keys = h₁.keys :=
            keys_foreachIfEqUpdate_of_subset hV expected target
          have hd' : heapDisjoint (foreachIfEqUpdate h₁ V expected target) h₂ := by
            rw [heapDisjoint_iff_keys, hkeys]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
          have hV' : V ⊆ (heapUnion h₁ h₂).keys := by
            rw [heapUnion_keys]; exact Finset.Subset.trans hV Finset.subset_union_left
          have hfilt : V.filter (fun c ↦ (heapUnion h₁ h₂).lookup c = some expected) =
              V.filter (fun c ↦ h₁.lookup c = some expected) := by
            ext c
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro hcV
            rw [heapUnion_lookup_left (hV hcV)]
          have hsub : V.filter (fun c ↦ h₁.lookup c = some expected) ⊆ h₁.keys :=
            Finset.Subset.trans (Finset.filter_subset _ _) hV
          have heq : foreachIfEqUpdate (heapUnion h₁ h₂) V expected target =
              heapUnion (foreachIfEqUpdate h₁ V expected target) h₂ := by
            unfold foreachIfEqUpdate
            rw [hfilt, overrideRegion_union_of_subset_disjoint hsub target]
          rw [← heq]
          exact ⟨hd', .foreachIfEq_ok hV'⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      cases he with
      | seq_ok h1 h2 =>
          obtain ⟨hd₁, he₁⟩ := ih₁ h1 hd
          obtain ⟨hd₂, he₂⟩ := ih₂ h2 hd₁
          exact ⟨hd₂, .seq_ok he₁ he₂⟩
  | g00 vStart vFinal vPath =>
      cases he with
      | g00_ok hsafe =>
          rcases hsafe with ⟨hdom, hfin, hno⟩
          have hkeys : (motionUpdate h₁ vFinal vPath).keys = h₁.keys :=
            keys_motionUpdate_of_subset hfin hdom
          have hd' : heapDisjoint (motionUpdate h₁ vFinal vPath) h₂ := by
            rw [heapDisjoint_iff_keys, hkeys]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
          have hsafe' : G00Safe (heapUnion h₁ h₂) vFinal vPath := by
            refine ⟨by rw [heapUnion_keys]; exact Finset.Subset.trans hdom Finset.subset_union_left,
              hfin, fun c hc ↦ ?_⟩
            rw [heapUnion_lookup_left (hdom hc)]
            exact hno c hc
          rw [← motionUpdate_union_of_subset_disjoint hfin hdom]
          exact ⟨hd', .g00_ok hsafe'⟩
  | g01 vStart vFinal vPath =>
      cases he with
      | g01_ok hsafe =>
          rcases hsafe with ⟨hdom, hfin, hno⟩
          have hkeys : (motionUpdate h₁ vFinal vPath).keys = h₁.keys :=
            keys_motionUpdate_of_subset hfin hdom
          have hd' : heapDisjoint (motionUpdate h₁ vFinal vPath) h₂ := by
            rw [heapDisjoint_iff_keys, hkeys]; exact (heapDisjoint_iff_keys h₁ h₂).mp hd
          have hsafe' : G01Safe (heapUnion h₁ h₂) vFinal vPath := by
            refine ⟨by rw [heapUnion_keys]; exact Finset.Subset.trans hdom Finset.subset_union_left,
              hfin, fun c hc ↦ ?_⟩
            rw [heapUnion_lookup_left (hdom hc)]
            exact hno c hc
          rw [← motionUpdate_union_of_subset_disjoint hfin hdom]
          exact ⟨hd', .g01_ok hsafe'⟩

/-- Separation Logic triple validity `⊨ {P} C {Q}` (Section 6.3, `main.tex:625`):
for any heap `h ⊨ P`, command `C` does not transition to `fault` and every resulting heap `h'`
satisfies `Q`. -/
def ValidTriple (P : Assertion Status) (C : Cmd) (Q : Assertion Status) : Prop :=
  ∀ h, P h → ¬ Eval C h none ∧ ∀ h', Eval C h (some h') → Q h'

theorem validTriple_iff (P : Assertion Status) (C : Cmd) (Q : Assertion Status) :
    ValidTriple P C Q ↔ ∀ h, P h → ¬ Eval C h none ∧ ∀ h', Eval C h (some h') → Q h' :=
  Iff.rfl

/-- **The Frame Rule** (Section 6.7.1, Eq. (8), `main.tex:688`):
if `{P} C {Q}` is valid, then `{P ∗ R} C {Q ∗ R}` is valid for any frame assertion `R`. -/
theorem frame_rule {P Q R : Assertion Status} {C : Cmd}
    (ht : ValidTriple P C Q) :
    ValidTriple (sepConj P R) C (sepConj Q R) := by
  intro h hpr
  rw [sepConj_iff] at hpr
  rcases hpr with ⟨h₁, h₂, hd, rfl, hp, hr⟩
  obtain ⟨hnf, hpost⟩ := ht h₁ hp
  obtain ⟨r₁, he₁⟩ := eval_total C h₁
  cases r₁ with
  | none => exact absurd he₁ hnf
  | some h₁' =>
      obtain ⟨hd', he_union⟩ := eval_frame_ok he₁ hd
      refine ⟨fun hfault ↦ ?_, fun h' hh' ↦ ?_⟩
      · have := eval_deterministic he_union hfault
        cases this
      · have heq := eval_deterministic he_union hh'
        injection heq with h'eq
        subst h'eq
        exact (sepConj_iff Q R _).mpr ⟨h₁', h₂, hd', rfl, hpost h₁' he₁, hr⟩

/-- **The Rule of Consequence** (Section 6.7.2, Eq. (9), `main.tex:696`):
precondition strengthening and postcondition weakening. -/
theorem rule_of_consequence {P P' Q Q' : Assertion Status} {C : Cmd}
    (hpre : entails P P') (ht : ValidTriple P' C Q') (hpost : entails Q' Q) :
    ValidTriple P C Q := by
  intro h hp
  obtain ⟨hnf, hq'⟩ := ht h ((entails_iff P P').mp hpre h hp)
  exact ⟨hnf, fun h' hh' ↦ (entails_iff Q' Q).mp hpost h' (hq' h' hh')⟩

/-- Sequential composition inference rule: `{P} C₁ {R}` and `{R} C₂ {Q}` imply
`{P} C₁ ; C₂ {Q}`. -/
theorem seq_rule {P R Q : Assertion Status} {C₁ C₂ : Cmd}
    (ht₁ : ValidTriple P C₁ R) (ht₂ : ValidTriple R C₂ Q) :
    ValidTriple P (.seq C₁ C₂) Q := by
  intro h hp
  obtain ⟨hnf₁, hpost₁⟩ := ht₁ h hp
  refine ⟨fun hfault ↦ ?_, fun h' hh' ↦ ?_⟩
  · cases hfault with
    | seq_fault hf₁ => exact hnf₁ hf₁
    | seq_ok h1 hf₂ => exact (ht₂ _ (hpost₁ _ h1)).1 hf₂
  · cases hh' with
    | seq_ok h1 h2 => exact (ht₂ _ (hpost₁ _ h1)).2 h' h2

theorem skip_rule (P : Assertion Status) : ValidTriple P .skip P := by
  intro h hp
  refine ⟨fun hf ↦ (by cases hf), fun h' hh' ↦ ?_⟩
  cases hh'
  exact hp

theorem mutate_rule (c : Voxel) (θ₀ θ₁ : Status) :
    ValidTriple (pointsTo c θ₀) (.mutate c θ₁) (pointsTo c θ₁) := by
  intro h hp
  rw [pointsTo_iff] at hp
  have hc : c ∈ h.keys := by rw [hp.1]; exact Finset.mem_singleton_self c
  refine ⟨fun hf ↦ (by cases hf with | mutate_fault hnc => exact hnc hc), fun h' hh' ↦ ?_⟩
  cases hh' with
  | mutate_ok _ =>
      exact (pointsTo_iff c θ₁ _).mpr ⟨by rw [insert_keys_of_mem hc, hp.1], Finmap.lookup_insert h⟩

theorem assertLocal_rule (P : Assertion Status) :
    ValidTriple P (.assertLocal P) P := by
  intro h hp
  have hst : sepConj P sTrue h := (entails_iff _ _).mp (entails_sepConj_sTrue P) h hp
  refine ⟨fun hf ↦ (by cases hf with | assertLocal_fault hnp => exact hnp hst), fun h' hh' ↦ ?_⟩
  cases hh'
  exact hp

theorem assertPure_rule (P : Assertion Status) {φ : Prop} (hφ : φ) :
    ValidTriple P (.assertPure φ) P := by
  intro h hp
  refine ⟨fun hf ↦ (by cases hf with | assertPure_fault hn => exact hn hφ), fun h' hh' ↦ ?_⟩
  cases hh'
  exact hp

theorem foreach_rule (V : Finset Voxel) (θ₀ θ₁ : Status) :
    ValidTriple (region V θ₀) (.foreach V θ₁) (region V θ₁) := by
  intro h hp
  rw [region_iff] at hp
  have hV : V ⊆ h.keys := by rw [hp.1]
  refine ⟨fun hf ↦ (by cases hf with | foreach_fault hnV => exact hnV hV), fun h' hh' ↦ ?_⟩
  cases hh' with
  | foreach_ok _ =>
      refine (region_iff V θ₁ _).mpr
        ⟨by rw [keys_overrideRegion, hp.1, Finset.union_idempotent], fun c hc ↦ ?_⟩
      rw [lookup_overrideRegion]
      simp only [hc, ↓reduceIte]

/-- Sequential execution of `mutate c θ` over a list of voxels. -/
def seqMutateList (θ : Status) : List Voxel → Cmd
  | [] => .skip
  | c :: cs => .seq (.mutate c θ) (seqMutateList θ cs)

/-- Finite-iteration equivalence (`main.tex:615`): iterating `[c] := θ` over any list
enumeration `l` of a finite voxel set `V` produces the exact same operational result as
`Cmd.foreach V θ`. -/
theorem eval_seqMutateList_equiv (l : List Voxel) (θ : Status) (h : SpatialHeap Status)
    (r : Option (SpatialHeap Status)) :
    Eval (seqMutateList θ l) h r ↔ Eval (.foreach l.toFinset θ) h r := by
  have hmain : ∀ (l : List Voxel) (h : SpatialHeap Status),
      (l.toFinset ⊆ h.keys → Eval (seqMutateList θ l) h (some (overrideRegion h l.toFinset θ))) ∧
      (¬ l.toFinset ⊆ h.keys → Eval (seqMutateList θ l) h none) := by
    intro l
    induction l with
    | nil =>
        intro h
        refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd (Finset.empty_subset _) hnot⟩
        have heq : overrideRegion h ∅ θ = h := by
          apply Finmap.ext_lookup; intro x; simp [lookup_overrideRegion]
        simp only [List.toFinset_nil, heq, seqMutateList]
        exact .skip h
    | cons c cs ih =>
        intro h
        constructor
        · intro hsub
          have hc : c ∈ h.keys := hsub (by simp)
          have hsub_cs : cs.toFinset ⊆ (h.insert c θ).keys := by
            rw [insert_keys_of_mem hc]
            intro x hx
            exact hsub (by simp [hx])
          have hrest := (ih (h.insert c θ)).1 hsub_cs
          have heq : overrideRegion (h.insert c θ) cs.toFinset θ =
              overrideRegion h (c :: cs).toFinset θ := by
            apply Finmap.ext_lookup
            intro x
            rw [lookup_overrideRegion, lookup_overrideRegion, List.toFinset_cons]
            by_cases hxcs : x ∈ cs.toFinset
            · simp only [hxcs, Finset.mem_insert, or_true, ↓reduceIte]
            · by_cases hxc : x = c
              · subst hxc
                simp only [hxcs, Finset.mem_insert, true_or, ↓reduceIte, Finmap.lookup_insert]
              · simp only [hxcs, Finset.mem_insert, hxc, or_self, ↓reduceIte]
                exact Finmap.lookup_insert_of_ne h hxc
          rw [heq] at hrest
          exact .seq_ok (.mutate_ok hc) hrest
        · intro hnsub
          by_cases hc : c ∈ h.keys
          · have hnsub_cs : ¬ cs.toFinset ⊆ (h.insert c θ).keys := by
              rw [insert_keys_of_mem hc]
              intro hsub_cs
              apply hnsub
              intro x hx
              rw [List.toFinset_cons, Finset.mem_insert] at hx
              exact hx.elim (fun heq ↦ heq ▸ hc) (fun hm ↦ hsub_cs hm)
            exact .seq_ok (.mutate_ok hc) ((ih (h.insert c θ)).2 hnsub_cs)
          · exact .seq_fault (.mutate_fault hc)
  constructor
  · intro he
    by_cases hsub : l.toFinset ⊆ h.keys
    · have := eval_deterministic he ((hmain l h).1 hsub)
      subst this
      exact .foreach_ok hsub
    · have := eval_deterministic he ((hmain l h).2 hsub)
      subst this
      exact .foreach_fault hsub
  · intro he
    cases he with
    | foreach_ok hsub => exact (hmain l h).1 hsub
    | foreach_fault hnsub => exact (hmain l h).2 hnsub

/-! ### G00 Rapid Positioning: Reduction Equivalence, Inference Rule, and Fault Semantics -/

/-- Desugared `G00` reduction using `assertLocal` and `foreach` loops
(Section 6.4, `main.tex:634-640`). -/
def g00Reduction (vStart vFinal vPath : Finset Voxel) : Cmd :=
  .seq (.assertLocal (sepConj (region vStart .tool) (region (vPath \ vStart) .empty)))
    (.seq (.foreach (vPath \ vFinal) .empty) (.foreach vFinal .tool))

/-- Equivalence between the desugared `G00` reduction and the atomic `S_G00` semantics
(Section 6.4, `main.tex:634-647`) whenever `vStart ⊆ vPath`, `vFinal ⊆ vPath`, and the `G00`
footprint assertion holds in `h`. -/
theorem g00_reduction_equiv {vStart vFinal vPath : Finset Voxel}
    (hfin : vFinal ⊆ vPath) {h : SpatialHeap Status}
    (hpre : sepConj (sepConj (region vStart .tool) (region (vPath \ vStart) .empty)) sTrue h)
    (r : Option (SpatialHeap Status)) :
    Eval (g00Reduction vStart vFinal vPath) h r ↔ Eval (.g00 vStart vFinal vPath) h r := by
  rw [sepConj_iff] at hpre
  rcases hpre with ⟨h_act, h_rem, hd_rem, rfl, hact, _⟩
  rw [sepConj_iff] at hact
  rcases hact with ⟨h_t, h_e, hd_te, rfl, hrt, hre⟩
  rw [region_iff] at hrt hre
  have hdom : vPath ⊆ (heapUnion (heapUnion h_t h_e) h_rem).keys := by
    intro c hc
    rw [heapUnion_keys, heapUnion_keys, hrt.1, hre.1]
    by_cases hcs : c ∈ vStart
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcs)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hcs⟩))
  have hsafe : G00Safe (heapUnion (heapUnion h_t h_e) h_rem) vFinal vPath := by
    refine ⟨hdom, hfin, fun c hc ↦ ?_⟩
    by_cases hcs : c ∈ vStart
    · have hct : c ∈ h_t.keys := by rw [hrt.1]; exact hcs
      have hcte : c ∈ (heapUnion h_t h_e).keys := by
        rw [heapUnion_keys, Finset.mem_union]; exact Or.inl hct
      rw [heapUnion_lookup_left hcte, heapUnion_lookup_left hct, hrt.2 c hcs]
      simp
    · have hce : c ∈ h_e.keys := by rw [hre.1]; exact Finset.mem_sdiff.mpr ⟨hc, hcs⟩
      have hcte : c ∈ (heapUnion h_t h_e).keys := by
        rw [heapUnion_keys, Finset.mem_union]; exact Or.inr hce
      rw [heapUnion_lookup_left hcte, heapUnion_lookup_right_of_disjoint hd_te hce,
        hre.2 c (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)]
      simp
  have hpre' : sepConj (sepConj (region vStart .tool) (region (vPath \ vStart) .empty)) sTrue
      (heapUnion (heapUnion h_t h_e) h_rem) :=
    (sepConj_iff _ _ _).mpr
      ⟨heapUnion h_t h_e, h_rem, hd_rem, rfl,
        (sepConj_iff _ _ _).mpr ⟨h_t, h_e, hd_te, rfl,
          (region_iff _ _ _).mpr hrt, (region_iff _ _ _).mpr hre⟩,
        sTrue_holds _⟩
  have hsub1 : vPath \ vFinal ⊆ (heapUnion (heapUnion h_t h_e) h_rem).keys :=
    Finset.Subset.trans Finset.sdiff_subset hdom
  have hsub2 :
      vFinal ⊆ (overrideRegion (heapUnion (heapUnion h_t h_e) h_rem)
        (vPath \ vFinal) .empty).keys := by
    rw [keys_overrideRegion]
    exact Finset.Subset.trans (Finset.Subset.trans hfin hdom) Finset.subset_union_right
  have he_red : Eval (g00Reduction vStart vFinal vPath) (heapUnion (heapUnion h_t h_e) h_rem)
      (some (motionUpdate (heapUnion (heapUnion h_t h_e) h_rem) vFinal vPath)) :=
    .seq_ok (.assertLocal_ok hpre') (.seq_ok (.foreach_ok hsub1) (.foreach_ok hsub2))
  have he_g00 : Eval (.g00 vStart vFinal vPath) (heapUnion (heapUnion h_t h_e) h_rem)
      (some (motionUpdate (heapUnion (heapUnion h_t h_e) h_rem) vFinal vPath)) :=
    .g00_ok hsafe
  exact ⟨fun hr ↦ (eval_deterministic he_red hr) ▸ he_g00,
    fun hr ↦ (eval_deterministic he_g00 hr) ▸ he_red⟩

/-- **G00 Local Footprint Rule** (base form for Frame Rule):
`{ℛ(V_start, Tool) ∗ ℛ(V_path \ V_start, Empty)} G00
 {ℛ(V_final, Tool) ∗ ℛ(V_path \ V_final, Empty)}`. -/
theorem g00_local_rule {vStart vFinal vPath : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath) :
    ValidTriple
      (sepConj (region vStart .tool) (region (vPath \ vStart) .empty))
      (.g00 vStart vFinal vPath)
      (sepConj (region vFinal .tool) (region (vPath \ vFinal) .empty)) := by
  intro h hpre
  rw [sepConj_iff] at hpre
  rcases hpre with ⟨h₁, h₂, hd, rfl, hr₁, hr₂⟩
  rw [region_iff] at hr₁ hr₂
  have hkeys : (heapUnion h₁ h₂).keys = vPath := by
    rw [heapUnion_keys, hr₁.1, hr₂.1, Finset.union_sdiff_of_subset hstart]
  have hsafe : G00Safe (heapUnion h₁ h₂) vFinal vPath := by
    refine ⟨by rw [hkeys], hfin, fun c hc ↦ ?_⟩
    by_cases hcs : c ∈ vStart
    · rw [heapUnion_lookup_left (by rw [hr₁.1]; exact hcs), hr₁.2 c hcs]; simp
    · have hce : c ∈ vPath \ vStart := Finset.mem_sdiff.mpr ⟨hc, hcs⟩
      rw [heapUnion_lookup_right_of_disjoint hd (by rw [hr₂.1]; exact hce), hr₂.2 c hce]; simp
  refine ⟨fun hf ↦ (by cases hf with | g00_fault hn => exact hn hsafe), fun h' hh' ↦ ?_⟩
  cases hh' with
  | g00_ok _ =>
      have hd' : heapDisjoint (mkRegionHeap vFinal Status.tool)
          (mkRegionHeap (vPath \ vFinal) Status.empty) := by
        rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]
        exact Finset.disjoint_sdiff
      refine (sepConj_iff _ _ _).mpr
        ⟨mkRegionHeap vFinal Status.tool, mkRegionHeap (vPath \ vFinal) Status.empty, hd', ?_,
          mkRegionHeap_satisfies_region vFinal Status.tool,
          mkRegionHeap_satisfies_region (vPath \ vFinal) Status.empty⟩
      apply Finmap.ext_lookup
      intro c
      rw [lookup_motionUpdate]
      by_cases hcf : c ∈ vFinal
      · simp only [hcf, ↓reduceIte]
        rw [heapUnion_lookup_left (by rw [keys_mkRegionHeap]; exact hcf), lookup_mkRegionHeap]
        simp only [hcf, ↓reduceIte]
      · simp only [hcf, ↓reduceIte]
        conv_rhs =>
          rw [heapUnion_lookup_right (by rw [keys_mkRegionHeap]; exact hcf), lookup_mkRegionHeap]
        by_cases hcp : c ∈ vPath
        · have hsd : c ∈ vPath \ vFinal := Finset.mem_sdiff.mpr ⟨hcp, hcf⟩
          simp only [hsd, ↓reduceIte]
        · have hnsd : c ∉ vPath \ vFinal := fun h' ↦ hcp (Finset.mem_sdiff.mp h').1
          simp only [hnsd, ↓reduceIte]
          rw [Finmap.lookup_eq_none, ← Finmap.mem_keys, hkeys]
          exact hcp

/-- **Operational Inference Rule: G00 Rapid Positioning** (Section 6.9.1, Eq. (11),
`main.tex:719-729`): derived directly from `g00_local_rule` via the Frame Rule Eq. (8)
(under standing Parser containments `vStart ⊆ vPath`, `vFinal ⊆ vPath`; disjointness from
`cEnv` is enforced directly by the separating conjunction in the precondition). -/
theorem g00_rule {vStart vFinal vPath cEnv : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath) :
    ValidTriple
      (sepConj (sepConj (region vStart .tool) (region (vPath \ vStart) .empty))
        (region cEnv .environment))
      (.g00 vStart vFinal vPath)
      (sepConj (sepConj (region vFinal .tool) (region (vPath \ vFinal) .empty))
        (region cEnv .environment)) :=
  frame_rule (g00_local_rule hstart hfin)

/-- Parser-instantiated `G00` rule (Eq. (11)) for Minkowski-swept footprints
`V_start = {c_start} ⊕ V_tool`, `V_final = {c_final} ⊕ V_tool`,
`V_path = path_box(c_start, c_final) ⊕ V_tool`. -/
theorem g00_rule_swept (cStart cFinal : Voxel) (vTool cEnv : Finset Voxel) :
    let vStart := minkowskiSum {cStart} vTool
    let vFinal := minkowskiSum {cFinal} vTool
    let vPath := sweptVolume (pathBox cStart cFinal) vTool
    ValidTriple
      (sepConj (sepConj (region vStart .tool) (region (vPath \ vStart) .empty))
        (region cEnv .environment))
      (.g00 vStart vFinal vPath)
      (sepConj (sepConj (region vFinal .tool) (region (vPath \ vFinal) .empty))
        (region cEnv .environment)) :=
  g00_rule (start_footprint_subset_pathBox_swept cStart cFinal vTool)
    (target_footprint_subset_pathBox_swept cStart cFinal vTool)

/-- **Full-Workspace G00 Inference Rule** (Section 6.9.1, Eq. (11) lifted to a full workspace
partition `W = V_start ⊎ C_stock ⊎ C_empty ⊎ C_env`): given `V_path ⊆ W` and the Eq. (11)
obstacle-free premise `Disjoint vPath (cEnv ∪ cStock)`, `G00` transitions the full workspace
safely via the Frame Rule. -/
theorem g00_workspace_rule {vStart vFinal vPath cStock cEmpty cEnv : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath)
    (hinW : vPath ⊆ vStart ∪ cStock ∪ cEmpty ∪ cEnv)
    (hdisj : Disjoint vPath (cEnv ∪ cStock)) :
    ValidTriple
      (sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment))
      (.g00 vStart vFinal vPath)
      (sepConj (sepConj (sepConj (region vFinal .tool) (region cStock .stock))
        (region ((cEmpty \ vPath) ∪ (vPath \ vFinal)) .empty)) (region cEnv .environment)) := by
  have hswap : ∀ (A B C D : Assertion Status),
      sepConj (sepConj A B) (sepConj C D) = sepConj (sepConj A C) (sepConj B D) := by
    intro A B C D
    rw [sepConj_assoc, ← sepConj_assoc B C D, sepConj_comm B C, sepConj_assoc C B D,
      ← sepConj_assoc]
  have hsubE : vPath \ vStart ⊆ cEmpty := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hcp, hns⟩
    have hmem := hinW hcp
    have hnotES : c ∉ cEnv ∪ cStock := Finset.disjoint_left.mp hdisj hcp
    rw [Finset.mem_union] at hnotES
    simp only [Finset.mem_union] at hmem
    rcases hmem with ((hs | hst) | hem) | henv
    · exact absurd hs hns
    · exact absurd (Or.inr hst) hnotES
    · exact hem
    · exact absurd (Or.inl henv) hnotES
  have hEsplit : region cEmpty Status.empty =
      sepConj (region (vPath \ vStart) Status.empty)
        (region (cEmpty \ (vPath \ vStart)) Status.empty) :=
    region_sdiff_sepConj hsubE Status.empty
  have hpre_ent :
      entails
        (sepConj (sepConj (sepConj (region vStart Status.tool) (region cStock Status.stock))
          (region cEmpty Status.empty)) (region cEnv Status.environment))
        (sepConj
          (sepConj (region vStart Status.tool) (region (vPath \ vStart) Status.empty))
          (sepConj (sepConj (region cStock Status.stock) (region (cEmpty \ vPath) Status.empty))
            (region cEnv Status.environment))) := by
    rw [entails_iff]
    intro h hsat
    have hd13 : Disjoint vStart cEmpty := by
      have hsat' := hsat
      rw [sepConj_iff] at hsat'
      rcases hsat' with ⟨h123, _, _, _, h123s, _⟩
      rw [sepConj_iff] at h123s
      rcases h123s with ⟨h12, h3, hd123, _, h12s, hr3⟩
      rw [sepConj_iff] at h12s
      rcases h12s with ⟨h1, _, _, rfl, hr1, _⟩
      rw [heapDisjoint_union_left] at hd123
      have := (heapDisjoint_iff_keys h1 h3).mp hd123.1
      rwa [((region_iff _ _ _).mp hr1).1, ((region_iff _ _ _).mp hr3).1] at this
    have hsdiff_eq : cEmpty \ (vPath \ vStart) = cEmpty \ vPath := by
      ext c
      simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hce, hn⟩ ↦ ⟨hce, fun hcp ↦ hn ⟨hcp, fun hcs ↦
        Finset.disjoint_left.mp hd13 hcs hce⟩⟩, fun ⟨hce, hnp⟩ ↦ ⟨hce, fun h' ↦ hnp h'.1⟩⟩
    rw [hEsplit, hsdiff_eq, hswap, sepConj_assoc] at hsat
    exact hsat
  have hpost_ent :
      entails
        (sepConj
          (sepConj (region vFinal Status.tool) (region (vPath \ vFinal) Status.empty))
          (sepConj (sepConj (region cStock Status.stock) (region (cEmpty \ vPath) Status.empty))
            (region cEnv Status.environment)))
        (sepConj (sepConj (sepConj (region vFinal Status.tool) (region cStock Status.stock))
          (region ((cEmpty \ vPath) ∪ (vPath \ vFinal)) Status.empty))
          (region cEnv Status.environment)) := by
    have hd_ep : Disjoint (cEmpty \ vPath) (vPath \ vFinal) := by
      rw [Finset.disjoint_left]
      intro c h1' h2'
      exact (Finset.mem_sdiff.mp h1').2 (Finset.mem_sdiff.mp h2').1
    rw [entails_iff]
    intro h hsat
    rw [← sepConj_assoc, hswap, sepConj_comm (region (vPath \ vFinal) Status.empty),
      ← region_union_of_disjoint hd_ep] at hsat
    exact hsat
  exact rule_of_consequence hpre_ent (frame_rule (g00_local_rule hstart hfin)) hpost_ent

/-- Deterministic fault detection `F_G00` (`main.tex:646`): if any voxel in `vPath` holds
`Environment` or `Stock`, `G00` deterministically transitions to `fault`. -/
theorem g00_fault_of_obstacle {h : SpatialHeap Status} {vStart vFinal vPath : Finset Voxel}
    (hobs : ∃ c ∈ vPath, h.lookup c = some .environment ∨ h.lookup c = some .stock) :
    Eval (.g00 vStart vFinal vPath) h none := by
  refine .g00_fault fun hsafe ↦ ?_
  rcases hobs with ⟨c, hc, he | hs⟩
  · exact (hsafe.2.2 c hc).1 he
  · exact (hsafe.2.2 c hc).2 hs

/-! ### G01 Linear Interpolation: Inference Rule, Literal Special Case, and Fault Semantics -/

/-- **Operational Inference Rule: G01 Linear Interpolation** (Section 6.9.2, Eq. (12) sharp repair,
`main.tex:739-749`): under standing Parser containments `vStart ⊆ vPath`, `vFinal ⊆ vPath` and
the premise `vPath \ vStart ⊆ cStock ∪ cEmpty`, `G01` executes safely and transitions the empty
region to `(cEmpty \ vFinal) ∪ (vPath \ vFinal)`. -/
theorem g01_rule {vStart vFinal vPath cStock cEmpty cEnv : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath)
    (hprem : vPath \ vStart ⊆ cStock ∪ cEmpty) :
    ValidTriple
      (sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment))
      (.g01 vStart vFinal vPath)
      (sepConj (sepConj (sepConj (region vFinal .tool) (region (cStock \ vPath) .stock))
        (region ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) .empty)) (region cEnv .environment)) := by
  -- Prove the local triple without `region cEnv .environment` and apply the Frame Rule!
  suffices hlocal :
      ValidTriple
        (sepConj (sepConj (region vStart .tool) (region cStock .stock)) (region cEmpty .empty))
        (.g01 vStart vFinal vPath)
        (sepConj (sepConj (region vFinal .tool) (region (cStock \ vPath) .stock))
          (region ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) .empty)) from
    frame_rule hlocal
  intro h hpre
  rw [sepConj_iff] at hpre
  rcases hpre with ⟨h₁₂, h₃, hd₁₂₃, rfl, h12s, hr₃⟩
  rw [sepConj_iff] at h12s
  rcases h12s with ⟨h₁, h₂, hd₁₂, rfl, hr₁, hr₂⟩
  rw [region_iff] at hr₁ hr₂ hr₃
  have hkeys : (heapUnion (heapUnion h₁ h₂) h₃).keys = vStart ∪ cStock ∪ cEmpty := by
    rw [heapUnion_keys, heapUnion_keys, hr₁.1, hr₂.1, hr₃.1]
  have hpath_sub : vPath ⊆ vStart ∪ cStock ∪ cEmpty := by
    intro c hc
    by_cases hcs : c ∈ vStart
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcs)
    · have := hprem (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)
      rw [Finset.mem_union] at this
      rcases this with hs | he
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
      · exact Finset.mem_union_right _ he
  have hdom : vPath ⊆ (heapUnion (heapUnion h₁ h₂) h₃).keys := by
    rw [hkeys]; exact hpath_sub
  have hsafe : G01Safe (heapUnion (heapUnion h₁ h₂) h₃) vFinal vPath := by
    refine ⟨hdom, hfin, fun c hc ↦ ?_⟩
    by_cases hcs : c ∈ vStart
    · have h1 : c ∈ h₁.keys := by rw [hr₁.1]; exact hcs
      have h12 : c ∈ (heapUnion h₁ h₂).keys := by
        rw [heapUnion_keys, Finset.mem_union]; exact Or.inl h1
      rw [heapUnion_lookup_left h12, heapUnion_lookup_left h1, hr₁.2 c hcs]; simp
    · have hmem := hprem (Finset.mem_sdiff.mpr ⟨hc, hcs⟩)
      rw [Finset.mem_union] at hmem
      rcases hmem with hst | hem
      · have h2 : c ∈ h₂.keys := by rw [hr₂.1]; exact hst
        have h12 : c ∈ (heapUnion h₁ h₂).keys := by
          rw [heapUnion_keys, Finset.mem_union]; exact Or.inr h2
        rw [heapUnion_lookup_left h12, heapUnion_lookup_right_of_disjoint hd₁₂ h2, hr₂.2 c hst]
        simp
      · have h3 : c ∈ h₃.keys := by rw [hr₃.1]; exact hem
        rw [heapUnion_lookup_right_of_disjoint hd₁₂₃ h3, hr₃.2 c hem]
        simp
  refine ⟨fun hf ↦ by cases hf with | g01_fault hn => exact hn hsafe, fun h' hh' ↦ ?_⟩
  cases hh' with
  | g01_ok _ =>
      have hd_ts : Disjoint vFinal (cStock \ vPath) := by
        rw [Finset.disjoint_left]
        intro c hcf hcs
        exact (Finset.mem_sdiff.mp hcs).2 (hfin hcf)
      have hd_se : Disjoint cStock cEmpty := by
        rw [heapDisjoint_union_left] at hd₁₂₃
        have := (heapDisjoint_iff_keys h₂ h₃).mp hd₁₂₃.2
        rwa [hr₂.1, hr₃.1] at this
      have hd_tse : Disjoint (vFinal ∪ (cStock \ vPath))
          ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rw [Finset.mem_union] at hc1 hc2
        rcases hc1 with hcf | hcs
        · rcases hc2 with hce | hcp
          · exact (Finset.mem_sdiff.mp hce).2 hcf
          · exact (Finset.mem_sdiff.mp hcp).2 hcf
        · rcases Finset.mem_sdiff.mp hcs with ⟨hcst, hncp⟩
          rcases hc2 with hce | hcp
          · exact Finset.disjoint_left.mp hd_se hcst (Finset.mem_sdiff.mp hce).1
          · exact hncp (Finset.mem_sdiff.mp hcp).1
      let ht' := mkRegionHeap vFinal Status.tool
      let hs' := mkRegionHeap (cStock \ vPath) Status.stock
      let he' := mkRegionHeap ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) Status.empty
      have hd_ht_hs : heapDisjoint ht' hs' := by
        rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; exact hd_ts
      have hd_hts_he : heapDisjoint (heapUnion ht' hs') he' := by
        rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
          keys_mkRegionHeap]
        exact hd_tse
      refine (sepConj_iff _ _ _).mpr
        ⟨heapUnion ht' hs', he', hd_hts_he, ?_,
          (sepConj_iff _ _ _).mpr ⟨ht', hs', hd_ht_hs, rfl, mkRegionHeap_satisfies_region _ _,
            mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩
      apply Finmap.ext_lookup
      intro c
      rw [lookup_motionUpdate]
      by_cases hcf : c ∈ vFinal
      · simp only [hcf, ↓reduceIte]
        have hc1 : c ∈ ht'.keys := by rw [keys_mkRegionHeap]; exact hcf
        have hc12 : c ∈ (heapUnion ht' hs').keys := by
          rw [heapUnion_keys, Finset.mem_union]; exact Or.inl hc1
        rw [heapUnion_lookup_left hc12, heapUnion_lookup_left hc1, lookup_mkRegionHeap]
        simp only [hcf, ↓reduceIte]
      · simp only [hcf, ↓reduceIte]
        by_cases hcp : c ∈ vPath
        · have hsd : c ∈ vPath \ vFinal := Finset.mem_sdiff.mpr ⟨hcp, hcf⟩
          simp only [hsd, ↓reduceIte]
          have hnot12 : c ∉ (heapUnion ht' hs').keys := by
            rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap, Finset.mem_union,
              Finset.mem_sdiff]
            tauto
          rw [heapUnion_lookup_right hnot12, lookup_mkRegionHeap]
          have hmem_e : c ∈ (cEmpty \ vFinal) ∪ (vPath \ vFinal) := Finset.mem_union_right _ hsd
          simp only [hmem_e, ↓reduceIte]
        · have hnsd : c ∉ vPath \ vFinal := fun h' ↦ hcp (Finset.mem_sdiff.mp h').1
          simp only [hnsd, ↓reduceIte]
          by_cases hcst : c ∈ cStock
          · have hst' : c ∈ cStock \ vPath := Finset.mem_sdiff.mpr ⟨hcst, hcp⟩
            have hc2 : c ∈ hs'.keys := by rw [keys_mkRegionHeap]; exact hst'
            have hc12 : c ∈ (heapUnion ht' hs').keys := by
              rw [heapUnion_keys, Finset.mem_union]; exact Or.inr hc2
            rw [heapUnion_lookup_left hc12, heapUnion_lookup_right_of_disjoint hd_ht_hs hc2,
              lookup_mkRegionHeap]
            simp only [hst', ↓reduceIte]
            have hc_h2 : c ∈ h₂.keys := by rw [hr₂.1]; exact hcst
            have hc_h12 : c ∈ (heapUnion h₁ h₂).keys := by
              rw [heapUnion_keys, Finset.mem_union]; exact Or.inr hc_h2
            rw [heapUnion_lookup_left hc_h12, heapUnion_lookup_right_of_disjoint hd₁₂ hc_h2,
              hr₂.2 c hcst]
          · have hnot12 : c ∉ (heapUnion ht' hs').keys := by
              rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap, Finset.mem_union,
                Finset.mem_sdiff]
              tauto
            rw [heapUnion_lookup_right hnot12, lookup_mkRegionHeap]
            by_cases hcem : c ∈ cEmpty
            · have hmem_e : c ∈ (cEmpty \ vFinal) ∪ (vPath \ vFinal) :=
                Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcem, hcf⟩)
              simp only [hmem_e, ↓reduceIte]
              have hc_h3 : c ∈ h₃.keys := by rw [hr₃.1]; exact hcem
              rw [heapUnion_lookup_right_of_disjoint hd₁₂₃ hc_h3, hr₃.2 c hcem]
            · have hnot_e : c ∉ (cEmpty \ vFinal) ∪ (vPath \ vFinal) := by
                simp [hcem, hcp]
              simp only [hnot_e, ↓reduceIte]
              have hnot_dom : c ∉ (heapUnion (heapUnion h₁ h₂) h₃).keys := by
                rw [hkeys]
                have hns : c ∉ vStart := fun hs ↦ hcp (hstart hs)
                simp [hns, hcst, hcem]
              exact Finmap.lookup_eq_none.mpr (fun hm ↦ hnot_dom (Finmap.mem_keys.mpr hm))

/-- Verbatim Eq. (12) postcondition (`main.tex:746`) recovered whenever the final tool volume is
disjoint from `cEmpty` (e.g., when cutting terminates inside `cStock`, as in Scenario A §7.2). -/
theorem g01_rule_of_disjoint_empty {vStart vFinal vPath cStock cEmpty cEnv : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath)
    (hprem : vPath \ vStart ⊆ cStock ∪ cEmpty) (hdisj : Disjoint vFinal cEmpty) :
    ValidTriple
      (sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment))
      (.g01 vStart vFinal vPath)
      (sepConj (sepConj (sepConj (region vFinal .tool) (region (cStock \ vPath) .stock))
        (region (cEmpty ∪ (vPath \ vFinal)) .empty)) (region cEnv .environment)) := by
  have hsd : cEmpty \ vFinal = cEmpty := Finset.sdiff_eq_self_of_disjoint hdisj.symm
  have h := g01_rule (cEnv := cEnv) hstart hfin hprem
  rwa [hsd] at h

/-- Parser-instantiated `G01` rule (Eq. (12)) for Minkowski-swept footprints
`V_start = {c_start} ⊕ V_tool`, `V_final = {c_final} ⊕ V_tool`,
`V_path = path_lin(c_start, c_final) ⊕ V_tool`. -/
theorem g01_rule_swept (cStart cFinal : Voxel) (vTool cStock cEmpty cEnv : Finset Voxel)
    (hprem : sweptVolume (pathLin cStart cFinal) vTool \ minkowskiSum {cStart} vTool ⊆
      cStock ∪ cEmpty) :
    let vStart := minkowskiSum {cStart} vTool
    let vFinal := minkowskiSum {cFinal} vTool
    let vPath := sweptVolume (pathLin cStart cFinal) vTool
    ValidTriple
      (sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment))
      (.g01 vStart vFinal vPath)
      (sepConj (sepConj (sepConj (region vFinal .tool) (region (cStock \ vPath) .stock))
        (region ((cEmpty \ vFinal) ∪ (vPath \ vFinal)) .empty)) (region cEnv .environment)) :=
  g01_rule (start_footprint_subset_pathLin_swept cStart cFinal vTool)
    (target_footprint_subset_pathLin_swept cStart cFinal vTool) hprem

/-- Deterministic fault detection `F_G01` (`main.tex:669`): if any voxel in `vPath` holds
`Environment`, `G01` deterministically transitions to `fault`. -/
theorem g01_fault_of_environment {h : SpatialHeap Status} {vStart vFinal vPath : Finset Voxel}
    (henv : ∃ c ∈ vPath, h.lookup c = some .environment) :
    Eval (.g01 vStart vFinal vPath) h none := by
  refine .g01_fault fun hsafe ↦ ?_
  rcases henv with ⟨c, hc, hlook⟩
  exact hsafe.2.2 c hc hlook

/-- Repaired desugared `G01` reduction (Section 6.5, `main.tex:655-660`) that clears both
`Stock` and trailing `Tool` voxels across `vPath \ vFinal` before writing `Tool` on `vFinal`. -/
def g01RepairedReduction (vStart vFinal vPath cStock cEmpty cEnv : Finset Voxel) : Cmd :=
  .seq
    (.assertLocal
      (sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment)))
    (.seq (.assertPure (vPath \ vStart ⊆ cStock ∪ cEmpty))
      (.seq (.foreach (vPath \ vFinal) .empty) (.foreach vFinal .tool)))

/-- The repaired `G01` reduction matches `Cmd.g01` identically on every safe workspace heap. -/
theorem g01_repaired_reduction_equiv
    {vStart vFinal vPath cStock cEmpty cEnv : Finset Voxel}
    (hstart : vStart ⊆ vPath) (hfin : vFinal ⊆ vPath)
    (hprem : vPath \ vStart ⊆ cStock ∪ cEmpty) {h : SpatialHeap Status}
    (hpre : sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
      (region cEmpty .empty)) (region cEnv .environment) h)
    (r : Option (SpatialHeap Status)) :
    Eval (g01RepairedReduction vStart vFinal vPath cStock cEmpty cEnv) h r ↔
      Eval (.g01 vStart vFinal vPath) h r := by
  have ht := g01_rule (cEnv := cEnv) hstart hfin hprem h hpre
  obtain ⟨r₀, hr₀⟩ := eval_total (.g01 vStart vFinal vPath) h
  cases r₀ with
  | none => exact absurd hr₀ ht.1
  | some h' =>
      cases hr₀ with
      | g01_ok hsafe =>
          have hsub1 : vPath \ vFinal ⊆ h.keys := Finset.Subset.trans Finset.sdiff_subset hsafe.1
          have hsub2 : vFinal ⊆ (overrideRegion h (vPath \ vFinal) .empty).keys := by
            rw [keys_overrideRegion]
            exact Finset.Subset.trans (Finset.Subset.trans hfin hsafe.1) Finset.subset_union_right
          have he_red :
              Eval (g01RepairedReduction vStart vFinal vPath cStock cEmpty cEnv) h
                (some (motionUpdate h vFinal vPath)) :=
            .seq_ok (.assertLocal_ok ((entails_iff _ _).mp (entails_sepConj_sTrue _) h hpre))
              (.seq_ok (.assertPure_ok hprem)
                (.seq_ok (.foreach_ok hsub1) (.foreach_ok hsub2)))
          exact ⟨fun hr ↦ (eval_deterministic he_red hr) ▸ .g01_ok hsafe,
            fun hr ↦ (eval_deterministic (.g01_ok hsafe) hr) ▸ he_red⟩

/-! ### Formalization-Note Counterexamples and Joint Non-Vacuity Witnesses -/

/-- **Counterexample to the literal G01 Eq. (12) postcondition (`main.tex:739-749`)**:
When a point tool moves via `G01` from `(0, 0, 0)` through stock `{(1, 0, 0)}` into empty air
`{(2, 0, 0)}` (disjoint from fixture `{(5, 0, 0)}`), all standing Parser invariants
(`V_start = {(0,0,0)} ⊆ V_path`, `V_final = {(2,0,0)} ⊆ V_path`, `V_path = path_lin`), the
premise `V_path \ V_start ⊆ C_stock ∪ C_empty`, and the precondition are satisfied on a concrete
heap, yet the literal Eq. (12) postcondition has `V_final ∩ (C_empty ∪ (V_path \ V_final)) ≠ ∅`
and is unsatisfiable (`False`), refuting the literal triple. -/
theorem counterexample_g01_literal_postcondition :
    let vStart : Finset Voxel := {(0, 0, 0)}
    let vFinal : Finset Voxel := {(2, 0, 0)}
    let vPath : Finset Voxel := pathLin (0, 0, 0) (2, 0, 0)
    let cStock : Finset Voxel := {(1, 0, 0)}
    let cEmpty : Finset Voxel := {(2, 0, 0)}
    let cEnv : Finset Voxel := {(5, 0, 0)}
    vStart ⊆ vPath ∧
    vFinal ⊆ vPath ∧
    vPath \ vStart ⊆ cStock ∪ cEmpty ∧
    (∃ h : SpatialHeap Status,
      sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment) h) ∧
    ¬ ValidTriple
        (sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
          (region cEmpty .empty)) (region cEnv .environment))
        (.g01 vStart vFinal vPath)
        (sepConj (sepConj (sepConj (region vFinal .tool) (region (cStock \ vPath) .stock))
          (region (cEmpty ∪ (vPath \ vFinal)) .empty)) (region cEnv .environment)) := by
  intro vStart vFinal vPath cStock cEmpty cEnv
  have hvpath : vPath = {(0, 0, 0), (1, 0, 0), (2, 0, 0)} := by
    have hx := pathLin_xAxis (x₁ := 0) (x₂ := 2) (y := 0) (z := 0) (by decide)
    change pathLin (0, 0, 0) (2, 0, 0) = _
    rw [hx]
    decide
  have hstart : vStart ⊆ vPath := by rw [hvpath]; decide
  have hfin : vFinal ⊆ vPath := by rw [hvpath]; decide
  have hprem : vPath \ vStart ⊆ cStock ∪ cEmpty := by rw [hvpath]; decide
  let h0 : SpatialHeap Status :=
    heapUnion (heapUnion (heapUnion (mkRegionHeap vStart .tool) (mkRegionHeap cStock .stock))
      (mkRegionHeap cEmpty .empty)) (mkRegionHeap cEnv .environment)
  have hsat : sepConj (sepConj (sepConj (region vStart .tool) (region cStock .stock))
      (region cEmpty .empty)) (region cEnv .environment) h0 := by
    refine (sepConj_iff _ _ _).mpr
      ⟨heapUnion (heapUnion (mkRegionHeap vStart .tool) (mkRegionHeap cStock .stock))
        (mkRegionHeap cEmpty .empty), mkRegionHeap cEnv .environment, ?_, rfl, ?_,
        mkRegionHeap_satisfies_region _ _⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
        keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]
      decide
    · refine (sepConj_iff _ _ _).mpr
        ⟨heapUnion (mkRegionHeap vStart .tool) (mkRegionHeap cStock .stock),
          mkRegionHeap cEmpty .empty, ?_, rfl, ?_, mkRegionHeap_satisfies_region _ _⟩
      · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
          keys_mkRegionHeap]
        decide
      · refine (sepConj_iff _ _ _).mpr
          ⟨mkRegionHeap vStart .tool, mkRegionHeap cStock .stock, ?_, rfl,
            mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩
        rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]
        decide
  refine ⟨hstart, hfin, hprem, ⟨h0, hsat⟩, fun hlit ↦ ?_⟩
  obtain ⟨hnf, hpost⟩ := hlit h0 hsat
  obtain ⟨r, hr⟩ := eval_total (.g01 vStart vFinal vPath) h0
  cases r with
  | none => exact hnf hr
  | some h' =>
      have hp' := hpost h' hr
      rw [sepConj_iff] at hp'
      rcases hp' with ⟨h123, _, _, _, h123s, _⟩
      rw [sepConj_iff] at h123s
      rcases h123s with ⟨h12, h3, hd123, _, h12s, hr3⟩
      rw [sepConj_iff] at h12s
      rcases h12s with ⟨h1, _, _, rfl, hr1, _⟩
      rw [region_iff] at hr1 hr3
      rw [heapDisjoint_union_left] at hd123
      have hdisj := (heapDisjoint_iff_keys h1 h3).mp hd123.1
      rw [hr1.1, hr3.1] at hdisj
      have hmem1 : ((2, 0, 0) : Voxel) ∈ vFinal := by simp [vFinal]
      have hmem3 : ((2, 0, 0) : Voxel) ∈ cEmpty ∪ (vPath \ vFinal) := by simp [cEmpty]
      exact Finset.disjoint_left.mp hdisj hmem1 hmem3

/-- **Counterexample to the literal `G01` conditional clearing loop (`main.tex:658`)**:
Executing `foreach c ∈ V_path \ V_final do if [c] == Stock then [c] := Empty ;
foreach c ∈ V_final do [c] := Tool` on a heap with `Tool` at `(0, 0, 0)` and `Stock` at `(1, 0, 0)`
leaves `(0, 0, 0)` mapped to `Tool` (a "ghost tool"), whereas `S_G01` (`main.tex:665`) maps
`(0, 0, 0)` to `Empty`. -/
theorem counterexample_g01_reduction_ghost_tool :
    let vStart : Finset Voxel := {(0, 0, 0)}
    let vFinal : Finset Voxel := {(1, 0, 0)}
    let vPath : Finset Voxel := {(0, 0, 0), (1, 0, 0)}
    let h0 : SpatialHeap Status :=
      heapUnion (mkRegionHeap vStart .tool) (mkRegionHeap {(1, 0, 0)} .stock)
    let literalLoop : Cmd :=
      .seq (.foreachIfEq (vPath \ vFinal) .stock .empty) (.foreach vFinal .tool)
    ∃ hLoop hSem : SpatialHeap Status,
      Eval literalLoop h0 (some hLoop) ∧
      Eval (.g01 vStart vFinal vPath) h0 (some hSem) ∧
      hLoop.lookup (0, 0, 0) = some .tool ∧
      hSem.lookup (0, 0, 0) = some .empty ∧
      hLoop ≠ hSem := by
  intro vStart vFinal vPath h0 literalLoop
  have hkeys : h0.keys = {(0, 0, 0), (1, 0, 0)} := by
    change (heapUnion (mkRegionHeap vStart Status.tool)
      (mkRegionHeap {(1, 0, 0)} Status.stock)).keys = _
    rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap]
    decide
  have hsub1 : vPath \ vFinal ⊆ h0.keys := by rw [hkeys]; decide
  have hsub2 : vFinal ⊆ (foreachIfEqUpdate h0 (vPath \ vFinal) .stock .empty).keys := by
    rw [keys_foreachIfEqUpdate_of_subset hsub1, hkeys]; decide
  have heLoop : Eval literalLoop h0
      (some (overrideRegion (foreachIfEqUpdate h0 (vPath \ vFinal) .stock .empty) vFinal .tool)) :=
    .seq_ok (.foreachIfEq_ok hsub1) (.foreach_ok hsub2)
  have hlook0 : h0.lookup (0, 0, 0) = some .tool := by
    change (heapUnion (mkRegionHeap vStart Status.tool) _).lookup (0, 0, 0) = _
    rw [heapUnion_lookup_left (by rw [keys_mkRegionHeap]; decide), lookup_mkRegionHeap]
    decide
  have hlook1 : h0.lookup (1, 0, 0) = some .stock := by
    change (heapUnion (mkRegionHeap vStart Status.tool) _).lookup (1, 0, 0) = _
    rw [heapUnion_lookup_right (by rw [keys_mkRegionHeap]; decide), lookup_mkRegionHeap]
    decide
  have hsafe : G01Safe h0 vFinal vPath := by
    refine ⟨by rw [hkeys], by decide, fun c hc ↦ ?_⟩
    simp only [vPath, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · rw [hlook0]; simp
    · rw [hlook1]; simp
  refine ⟨overrideRegion (foreachIfEqUpdate h0 (vPath \ vFinal) .stock .empty) vFinal .tool,
    motionUpdate h0 vFinal vPath, heLoop, .g01_ok hsafe, ?_, ?_, ?_⟩
  · rw [lookup_overrideRegion]
    have hnf : ((0, 0, 0) : Voxel) ∉ vFinal := by decide
    simp [hnf, lookup_foreachIfEqUpdate, hlook0]
  · rw [lookup_motionUpdate]
    have hnf : ((0, 0, 0) : Voxel) ∉ vFinal := by decide
    have hsd : ((0, 0, 0) : Voxel) ∈ vPath \ vFinal := by decide
    simp only [hnf, hsd, ↓reduceIte]
  · intro heq
    have h0eq := congrArg (fun m : SpatialHeap Status ↦ m.lookup (0, 0, 0)) heq
    rw [lookup_overrideRegion, lookup_motionUpdate] at h0eq
    have hnf : ((0, 0, 0) : Voxel) ∉ vFinal := by decide
    have hsd : ((0, 0, 0) : Voxel) ∈ vPath \ vFinal := by decide
    simp [hnf, hsd, lookup_foreachIfEqUpdate, hlook0] at h0eq

/-- **Counterexample to the Frame Rule under total-insert mutation (`main.tex:603, 688`)**:
Under total-insert semantics `[[ [c] := θ ]] = { (h, h[c ↦ θ]) }` without faulting when
`c ∉ dom(h)`, `{emp} [c] := Tool {c ↦ Tool}` holds, while framing with `R = (c ↦ Environment)`
fails because `(c ↦ Tool) ∗ (c ↦ Environment)` is unsatisfiable. -/
theorem counterexample_total_mutate_breaks_frame_rule (c : Voxel) :
    let totalValid (P Q : Assertion Status) : Prop :=
      ∀ h, P h → Q (h.insert c .tool)
    totalValid emp (pointsTo c .tool) ∧
    ¬ totalValid (sepConj emp (pointsTo c .environment))
        (sepConj (pointsTo c .tool) (pointsTo c .environment)) := by
  intro totalValid
  refine ⟨fun h he ↦ ?_, fun hframe ↦ ?_⟩
  · rw [(emp_iff_eq_empty h).mp he]
    refine (pointsTo_iff c Status.tool _).mpr ⟨?_, Finmap.lookup_insert ∅⟩
    ext x
    rw [Finmap.mem_keys, Finmap.mem_insert, Finset.mem_singleton]
    simp [Finmap.notMem_empty]
  · have hsat :
        sepConj emp (pointsTo c Status.environment) (Finmap.singleton c Status.environment) := by
      rw [emp_sepConj, pointsTo_iff]
      exact ⟨Finmap.keys_singleton c Status.environment, Finmap.lookup_singleton_eq⟩
    have hpost := hframe (Finmap.singleton c Status.environment) hsat
    have hdisj := region_sepConj_disjoint
      (by simpa [region_singleton] using hpost :
        sepConj (region {c} Status.tool) (region {c} Status.environment) _)
    exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self c)
      (Finset.mem_singleton_self c)

/-- **Counterexample to the Frame Rule under whole-heap exact `assert P` (`main.tex:609, 688`)**:
Under exact semantics `[[assert P]] = {(h, h) | h ⊨ P} ∪ {(h, fault) | h ⊭ P}`,
`{emp} assert emp {emp}` holds, while framing with `R = (c ↦ Tool)` faults on `h = {c ↦ Tool}`. -/
theorem counterexample_exact_assert_breaks_frame_rule (c : Voxel) :
    let exactAssertValid (P A Q : Assertion Status) : Prop :=
      ∀ h, P h → A h ∧ Q h
    exactAssertValid emp emp emp ∧
    ¬ exactAssertValid (sepConj emp (pointsTo c .tool)) emp (sepConj emp (pointsTo c .tool)) := by
  intro exactAssertValid
  refine ⟨fun _ he ↦ ⟨he, he⟩, fun hframe ↦ ?_⟩
  have hsat : sepConj emp (pointsTo c Status.tool) (Finmap.singleton c Status.tool) := by
    rw [emp_sepConj, pointsTo_iff]
    exact ⟨Finmap.keys_singleton c Status.tool, Finmap.lookup_singleton_eq⟩
  have hemp := (emp_iff _).mp (hframe (Finmap.singleton c Status.tool) hsat).1
  have hkeys : (Finmap.singleton (β := fun _ : Voxel ↦ Status) c Status.tool).keys = {c} :=
    Finmap.keys_singleton c Status.tool
  rw [hkeys] at hemp
  exact Finset.singleton_ne_empty c hemp

/-- **Necessity of `V_final ⊆ V_path`**:
without `V_final ⊆ V_path`, both Eq. (11) (`G00`) and Eq. (12) (`G01`) fault on
`h₀ = ℛ({0}, Tool)`. -/
theorem counterexample_g00_g01_without_containment :
    let vStart : Finset Voxel := {(0, 0, 0)}
    let vFinal : Finset Voxel := {(1, 0, 0)}
    (¬ ValidTriple
        (sepConj (sepConj (region vStart .tool) (region (vStart \ vStart) .empty))
          (region ∅ .environment))
        (.g00 vStart vFinal vStart)
        (sepConj (sepConj (region vFinal .tool) (region (vStart \ vFinal) .empty))
          (region ∅ .environment))) ∧
    (¬ ValidTriple
        (sepConj (sepConj (sepConj (region vStart .tool) (region ∅ .stock))
          (region ∅ .empty)) (region ∅ .environment))
        (.g01 vStart vFinal vStart)
        (sepConj (sepConj (sepConj (region vFinal .tool) (region (∅ \ vStart) .stock))
          (region (∅ ∪ (vStart \ vFinal)) .empty)) (region ∅ .environment))) := by
  intro vStart vFinal
  let h0 : SpatialHeap Status := mkRegionHeap vStart Status.tool
  have hh0 : region vStart Status.tool h0 := mkRegionHeap_satisfies_region vStart Status.tool
  have h0_sub : ¬ vFinal ⊆ vStart := by decide
  refine ⟨fun hvt ↦ (hvt h0 (by
      simpa only [Finset.sdiff_self, region_empty, sepConj_emp] using hh0)).1
      (.g00_fault fun hs ↦ h0_sub hs.2.1),
    fun hvt ↦ (hvt h0 (by simpa only [region_empty, sepConj_emp] using hh0)).1
      (.g01_fault fun hs ↦ h0_sub hs.2.1)⟩

/-- Non-degenerate 3D joint-hypothesis witness for `g00_rule` and `g01_rule`. -/
theorem nonvacuity_g00_g01_rules :
    let tool : Finset Voxel := {(0, 0, 0), (0, 1, 0)}
    let vStart : Finset Voxel := minkowskiSum {(0, 0, 0)} tool
    let vMid : Finset Voxel := minkowskiSum {(2, 0, 0)} tool
    let vPathG00 : Finset Voxel := sweptVolume (pathBox (0, 0, 0) (2, 0, 0)) tool
    let vEnd : Finset Voxel := minkowskiSum {(4, 2, 0)} tool
    let vPathG01 : Finset Voxel := sweptVolume (pathLin (2, 0, 0) (4, 2, 0)) tool
    let cStock : Finset Voxel := vPathG01 \ vMid
    let cEmpty : Finset Voxel := vPathG00 \ vMid
    let cEnv : Finset Voxel := {(10, 10, 10), (10, 11, 10)}
    vStart ⊆ vPathG00 ∧ vMid ⊆ vPathG00 ∧ Disjoint vPathG00 (cEnv ∪ cStock) ∧
    vMid ⊆ vPathG01 ∧ vEnd ⊆ vPathG01 ∧ vPathG01 \ vMid ⊆ cStock ∪ cEmpty ∧
    (∃ h : SpatialHeap Status,
      sepConj (sepConj (region vStart .tool) (region (vPathG00 \ vStart) .empty))
        (region cEnv .environment) h) ∧
    (∃ h : SpatialHeap Status,
      sepConj (sepConj (sepConj (region vMid .tool) (region cStock .stock))
        (region cEmpty .empty)) (region cEnv .environment) h) := by
  intro tool vStart vMid vPathG00 vEnd vPathG01 cStock cEmpty cEnv
  have h1 : vStart ⊆ vPathG00 := start_footprint_subset_pathBox_swept _ _ _
  have h2 : vMid ⊆ vPathG00 := target_footprint_subset_pathBox_swept _ _ _
  have h4 : vMid ⊆ vPathG01 := start_footprint_subset_pathLin_swept _ _ _
  have h5 : vEnd ⊆ vPathG01 := target_footprint_subset_pathLin_swept _ _ _
  have h6 : vPathG01 \ vMid ⊆ cStock ∪ cEmpty := Finset.subset_union_left
  have hvPathG00_bounds : ∀ c ∈ vPathG00,
      0 ≤ c.1 ∧ c.1 ≤ 2 ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ 1 ∧ c.2.2 = 0 := by
    intro c hc
    rw [mem_minkowskiSum_iff] at hc
    rcases hc with ⟨p, hp, t, ht, rfl⟩
    rw [mem_pathBox_coord_iff] at hp
    dsimp only at hp
    simp only [tool, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (simp only [Prod.fst_add, Prod.snd_add]; omega)
  have hvPathG01_bounds : ∀ c ∈ vPathG01,
      2 ≤ c.1 ∧ c.1 ≤ 4 ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0 := by
    intro c hc
    have hc' := pathLin_swept_subset_pathBox_swept (2, 0, 0) (4, 2, 0) tool hc
    rw [mem_minkowskiSum_iff] at hc'
    rcases hc' with ⟨p, hp, t, ht, rfl⟩
    rw [mem_pathBox_coord_iff] at hp
    dsimp only at hp
    simp only [tool, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (simp only [Prod.fst_add, Prod.snd_add]; omega)
  have hvMid_mem : ∀ c : Voxel, c ∈ vMid ↔ c = (2, 0, 0) ∨ c = (2, 1, 0) := by
    intro c
    rw [mem_minkowskiSum_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      simp only [Finset.mem_singleton] at ha
      simp only [tool, Finset.mem_insert, Finset.mem_singleton] at hb
      subst ha
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(2, 0, 0), Finset.mem_singleton_self _, (0, 0, 0), by simp [tool], rfl⟩
      · exact ⟨(2, 0, 0), Finset.mem_singleton_self _, (0, 1, 0), by simp [tool], rfl⟩
  have hdisj_g00_stock : Disjoint vPathG00 cStock := by
    rw [Finset.disjoint_left]
    intro c hc0 hcs
    rcases Finset.mem_sdiff.mp hcs with ⟨hc1, hnm⟩
    have hb0 := hvPathG00_bounds c hc0
    have hb1 := hvPathG01_bounds c hc1
    apply hnm
    rw [hvMid_mem]
    rcases c with ⟨x, y, z⟩
    simp only at hb0 hb1
    have hx : x = 2 := by omega
    have hz : z = 0 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hy with rfl | rfl
    · exact Or.inl (by simp [hx, hz])
    · exact Or.inr (by simp [hx, hz])
  have hdisj_g00_env : Disjoint vPathG00 cEnv := by
    rw [Finset.disjoint_left]
    intro c hc0 hce
    have hb0 := hvPathG00_bounds c hc0
    simp only [cEnv, Finset.mem_insert, Finset.mem_singleton] at hce
    rcases hce with rfl | rfl <;> simp at hb0
  have hdisj_g01_env : Disjoint vPathG01 cEnv := by
    rw [Finset.disjoint_left]
    intro c hc1 hce
    have hb1 := hvPathG01_bounds c hc1
    simp only [cEnv, Finset.mem_insert, Finset.mem_singleton] at hce
    rcases hce with rfl | rfl <;> simp at hb1
  have h3 : Disjoint vPathG00 (cEnv ∪ cStock) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_g00_env, hdisj_g00_stock⟩
  have hdisj_g00_1 : Disjoint vStart (vPathG00 \ vStart) := Finset.disjoint_sdiff
  have hdisj_g00_2 : Disjoint (vStart ∪ (vPathG00 \ vStart)) cEnv := by
    rw [Finset.union_sdiff_of_subset h1]
    exact hdisj_g00_env
  have hdisj_g01_1 : Disjoint vMid cStock := Finset.disjoint_sdiff
  have hdisj_g01_2 : Disjoint (vMid ∪ cStock) cEmpty := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_sdiff,
      Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_g00_stock.symm⟩
  have hdisj_g01_3 : Disjoint (vMid ∪ cStock ∪ cEmpty) cEnv := by
    rw [Finset.union_sdiff_of_subset h4, Finset.disjoint_union_left]
    exact ⟨hdisj_g01_env, Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj_g00_env⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · refine ⟨heapUnion (heapUnion (mkRegionHeap vStart Status.tool)
        (mkRegionHeap (vPathG00 \ vStart) Status.empty))
        (mkRegionHeap cEnv Status.environment),
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (mkRegionHeap vStart Status.tool)
            (mkRegionHeap (vPathG00 \ vStart) Status.empty),
          mkRegionHeap cEnv Status.environment, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨mkRegionHeap vStart Status.tool,
              mkRegionHeap (vPathG00 \ vStart) Status.empty, ?_, rfl,
              mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; exact hdisj_g00_2
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; exact hdisj_g00_1
  · refine ⟨heapUnion (heapUnion (heapUnion (mkRegionHeap vMid Status.tool)
        (mkRegionHeap cStock Status.stock)) (mkRegionHeap cEmpty Status.empty))
        (mkRegionHeap cEnv Status.environment),
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (heapUnion (mkRegionHeap vMid Status.tool)
            (mkRegionHeap cStock Status.stock))
          (mkRegionHeap cEmpty Status.empty),
          mkRegionHeap cEnv Status.environment, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨heapUnion (mkRegionHeap vMid Status.tool) (mkRegionHeap cStock Status.stock),
              mkRegionHeap cEmpty Status.empty, ?_, rfl,
              (sepConj_iff _ _ _).mpr
                ⟨mkRegionHeap vMid Status.tool, mkRegionHeap cStock Status.stock, ?_, rfl,
                  mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
              mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩⟩
    · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
        keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; exact hdisj_g01_3
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; exact hdisj_g01_2
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; exact hdisj_g01_1

attribute [nolint defsWithUnderscore] motionUpdate G00Safe G01Safe foreachIfEqUpdate ValidTriple
  seqMutateList g00Reduction g01RepairedReduction

end Papers.arxiv_2605_10437
