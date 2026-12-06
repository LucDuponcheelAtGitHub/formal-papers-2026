module

public import Papers.arxiv_2602_11796.SpreadApprox
public import Papers.arxiv_2602_11796.CaseTwo
public import Papers.arxiv_2602_11796.WangXiao
public import Papers.arxiv_2602_11796.DoubleDerangement

import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Case 3 of Frankl's Diversity Theorem for Permutations (`t ≥ k + 35` and Shared Setup)

Formalizes the spread-approximation reduction and Case 3a (`k ≥ √n / 100`, `k < t ≤ 4k`) of
Section 3 of Inozemtsev and Kupavskii ("Frankl's diversity theorem for permutations"):

1. **Coordinate-shift embedding and cross-intersection bridge**: `shiftPairUp`, compatibility with
   `embedTopLeft`, bijection from `ℱ'_Δ` to `BooleanFunction.perfectMatchingGraphs (n - 1)`,
   injective embedding from `ℱ'_γ` into `partialPermsCard (t - 1) (t - 2)`, and cross-intersection
   under `embedTopLeft`.
2. **Shared counting, avoidance, and core bounds**: `avoidDiagCount`, Pascal telescoping bounds,
   `doubleder_lower_on_shifted_core`, and `spreadApprox_case3_setup`.
3. **Case 3a (`k + 35 ≤ t ≤ 4 * k`)**: `case_three_ge_35`, together with
   `q2_literal_bound_counterexample` refuting the literal `q₂ ≤ 0.75 * n` bound at
   `k = (n + 3) / 4`, `t = n` (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset
open PaperLib

/-! ### 1. Coordinate-Shift Embedding and Cross-Intersection Bridge -/

section ShiftBridge

/-- Shift a pair `(i, j) ∈ Fin m × Fin m` up by `1` in both coordinates into `Fin n × Fin n`
for `m + 1 ≤ n`. -/
@[nolint defsWithUnderscore]
def shiftPairUp {m n : ℕ} (hmn : m + 1 ≤ n) : (Fin m × Fin m) ↪ (Fin n × Fin n) where
  toFun p := (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
  inj' p q h := Prod.ext (Fin.ext (by have := congrArg (fun r ↦ r.1.val) h; dsimp at this; omega))
    (Fin.ext (by have := congrArg (fun r ↦ r.2.val) h; dsimp at this; omega))

/-- Definitional unfolding of `shiftPairUp`. -/
theorem shiftPairUp_def {m n : ℕ} (hmn : m + 1 ≤ n) : shiftPairUp hmn =
    ⟨fun p ↦ (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩),
      fun p q h ↦ Prod.ext
        (Fin.ext (by have := congrArg (fun r ↦ r.1.val) h; dsimp at this; omega))
        (Fin.ext (by have := congrArg (fun r ↦ r.2.val) h; dsimp at this; omega))⟩ := by rfl

/-- Pointwise evaluation of `shiftPairUp`. -/
@[simp, grind =] theorem shiftPairUp_apply {m n : ℕ} (hmn : m + 1 ≤ n) (p : Fin m × Fin m) :
    shiftPairUp hmn p = (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by rfl

/-- Compatibility of `shiftPairUp` with `embedTopLeft`. -/
theorem map_shiftPairUp_eq_map_embedTopLeft {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (B : Finset (Fin (t - 1) × Fin (t - 1))) :
    B.map (shiftPairUp (m := t - 1) (n := n) (by omega)) =
      (B.map (embedTopLeft (by omega : t - 1 ≤ n - 1))).map
        (shiftPairUp (m := n - 1) (n := n) (by omega)) := by
  ext p
  simp only [Finset.mem_map, shiftPairUp_apply, embedTopLeft_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨embedTopLeft (by omega : t - 1 ≤ n - 1) q,
      ⟨q, hq, (embedTopLeft_apply _ _).symm⟩, ?_⟩
    ext <;> simp [embedTopLeft_apply]
  · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩

/-- Map a restricted permutation graph on `[1, n)` down to `Fin (n - 1) × Fin (n - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def graphToMatchDown {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1) × Fin (n - 1)) :=
  (restGraph n σ).preimage (shiftPairUp (m := n - 1) (n := n) (by omega))
    ((shiftPairUp (by omega)).injective.injOn)

/-- Definitional unfolding of `graphToMatchDown`. -/
theorem graphToMatchDown_def {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    graphToMatchDown hn σ =
      (restGraph n σ).preimage (shiftPairUp (m := n - 1) (n := n) (by omega))
        ((shiftPairUp (by omega)).injective.injOn) := by rfl

/-- Membership characterization for `graphToMatchDown`. -/
@[simp, grind =] theorem mem_graphToMatchDown {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    {p : Fin (n - 1) × Fin (n - 1)} :
    p ∈ graphToMatchDown hn σ ↔ shiftPairUp (m := n - 1) (n := n) (by omega) p ∈ restGraph n σ :=
  by rw [graphToMatchDown_def, Finset.mem_preimage]

/-- Mapping `graphToMatchDown` up by `shiftPairUp` recovers `restGraph n σ`. -/
theorem graphToMatchDown_map_shiftPairUp {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (graphToMatchDown hn σ).map (shiftPairUp (m := n - 1) (n := n) (by omega)) =
      restGraph n σ := by
  ext p
  simp only [Finset.mem_map, mem_graphToMatchDown, mem_restGraph, shiftPairUp_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · rintro ⟨hσ, hp1, hp2⟩
    refine ⟨(⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩), ?_, ?_⟩
    · refine ⟨?_, by simp, by simp⟩
      have h1 : (⟨p.1.val - 1 + 1, by omega⟩ : Fin n) = p.1 := Fin.ext (by dsimp; omega)
      have h2 : (⟨p.2.val - 1 + 1, by omega⟩ : Fin n) = p.2 := Fin.ext (by dsimp; omega)
      rwa [h1, h2]
    · ext <;> dsimp <;> omega

private lemma isPartialPerm_map_shiftPairUp {m n : ℕ} (hmn : m + 1 ≤ n)
    {A : Finset (Fin m × Fin m)} (hA : IsPartialPerm m A) :
    IsPartialPerm n (A.map (shiftPairUp hmn)) := by
  rw [isPartialPerm_iff] at hA ⊢
  simp only [Finset.mem_map, shiftPairUp_apply]
  refine ⟨?_, ?_⟩
  · rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ h1
    have h1' : a.1 = b.1 := Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    have h2' := hA.1 a ha b hb h1'
    exact Fin.ext (by dsimp; rw [h2'])
  · rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ h2
    have h2' : a.2 = b.2 := Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
    have h1' := hA.2 a ha b hb h2'
    exact Fin.ext (by dsimp; rw [h1'])

private lemma isPartialPerm_preimage_shiftPairUp {m n : ℕ} (hmn : m + 1 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsPartialPerm n S) :
    IsPartialPerm m (S.preimage (shiftPairUp hmn) ((shiftPairUp hmn).injective.injOn)) := by
  rw [isPartialPerm_iff] at hS ⊢
  simp only [Finset.mem_preimage]
  refine ⟨?_, ?_⟩
  · intro p hp q hq hp1
    have h1 : (shiftPairUp hmn p).1 = (shiftPairUp hmn q).1 := by simp [shiftPairUp_apply, hp1]
    have h2 := congrArg Fin.val (hS.1 _ hp _ hq h1)
    simp only [shiftPairUp_apply] at h2; exact Fin.ext (by omega)
  · intro p hp q hq hp2
    have h2 : (shiftPairUp hmn p).2 = (shiftPairUp hmn q).2 := by simp [shiftPairUp_apply, hp2]
    have h1 := congrArg Fin.val (hS.2 _ hp _ hq h2)
    simp only [shiftPairUp_apply] at h1; exact Fin.ext (by omega)

/-- If `σ 0 = 0`, then `graphToMatchDown hn σ ∈ BooleanFunction.perfectMatchingGraphs (n - 1)`. -/
theorem graphToMatchDown_mem_perfectMatchingGraphs {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} (h0 : σ ⟨0, hn⟩ = ⟨0, hn⟩) :
    graphToMatchDown hn σ ∈ BooleanFunction.perfectMatchingGraphs (n - 1) := by
  have hpp : IsPartialPerm (n - 1) (graphToMatchDown hn σ) :=
    isPartialPerm_preimage_shiftPairUp (by omega) (isPartialPerm_restGraph n σ)
  obtain ⟨τ, hτ⟩ := permWith_nonempty_of_isPartialPerm hpp
  have hdiff : BooleanFunction.permGraph n σ \ restGraph n σ = {(⟨0, hn⟩, ⟨0, hn⟩)} := by
    ext p
    simp only [Finset.mem_sdiff, BooleanFunction.mem_permGraph_iff, mem_restGraph,
      Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨hp, hnot⟩
      by_cases h1 : p.1.val = 0
      · have hp1 : p.1 = ⟨0, hn⟩ := Fin.ext h1
        rw [hp1] at hp; exact ⟨hp1, hp.symm.trans h0⟩
      · have h2 : p.2.val = 0 := by_contra fun h2 ↦ hnot ⟨hp, h1, h2⟩
        have hp2 : p.2 = ⟨0, hn⟩ := Fin.ext h2
        have h1eq : p.1 = ⟨0, hn⟩ := σ.injective (hp.trans (hp2.trans h0.symm))
        exact ⟨h1eq, hp2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨h0, fun ⟨_, hne, _⟩ ↦ hne rfl⟩
  have hsub_pg : restGraph n σ ⊆ BooleanFunction.permGraph n σ := by
    intro p hp; exact BooleanFunction.mem_permGraph_iff.mpr (mem_restGraph.mp hp).1
  have hcard_rest : #(restGraph n σ) = n - 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub_pg
    rw [hdiff, Finset.card_singleton, BooleanFunction.card_permGraph] at hs
    omega
  have hcard_down : #(graphToMatchDown hn σ) = n - 1 := by
    rw [← Finset.card_map (shiftPairUp (m := n - 1) (n := n) (by omega)),
      graphToMatchDown_map_shiftPairUp, hcard_rest]
  have heq : graphToMatchDown hn σ = BooleanFunction.permGraph (n - 1) τ :=
    Finset.eq_of_subset_of_card_le (mem_permWith.mp hτ)
      (by rw [BooleanFunction.card_permGraph, hcard_down])
  exact BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨τ, heq.symm⟩

/-- `graphToMatchDown` is a bijection from `{σ : Equiv.Perm (Fin n) | σ 0 = 0}` onto
`BooleanFunction.perfectMatchingGraphs (n - 1)`. -/
theorem graphToMatchDown_bijective {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (graphToMatchDown hn)
      {σ : Equiv.Perm (Fin n) | σ ⟨0, hn⟩ = ⟨0, hn⟩}
      ((BooleanFunction.perfectMatchingGraphs (n - 1) :
        Set (Finset (Fin (n - 1) × Fin (n - 1))))) := by
  refine ⟨fun σ hσ ↦ graphToMatchDown_mem_perfectMatchingGraphs hn hσ, ?_, ?_⟩
  · intro σ₁ h₁ σ₂ h₂ hEq
    have hrest : restGraph n σ₁ = restGraph n σ₂ := by
      rw [← graphToMatchDown_map_shiftPairUp hn σ₁, ← graphToMatchDown_map_shiftPairUp hn σ₂, hEq]
    exact Equiv.Perm.ext fun i ↦ by
      by_cases hi : i.val = 0
      · have hiz : i = ⟨0, hn⟩ := Fin.ext hi
        rw [hiz, h₁, h₂]
      · have hσi : (σ₁ i).val ≠ 0 := fun h ↦ hi <|
          congrArg Fin.val (σ₁.injective (Fin.ext h |>.trans h₁.symm))
        have hmem : (i, σ₁ i) ∈ restGraph n σ₁ := mem_restGraph.mpr ⟨rfl, hi, hσi⟩
        rw [hrest] at hmem
        exact (mem_restGraph.mp hmem).1.symm
  · intro A hA
    obtain ⟨τ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp (Finset.mem_coe.mp hA)
    let U : Finset (Fin n × Fin n) :=
      insert (⟨0, hn⟩, ⟨0, hn⟩)
        ((BooleanFunction.permGraph (n - 1) τ).map (shiftPairUp (m := n - 1) (n := n) (by omega)))
    have hU_pp : IsPartialPerm n U := by
      have hm_pp := isPartialPerm_map_shiftPairUp (show (n - 1) + 1 ≤ n by omega)
        (isPartialPerm_permGraph (n - 1) τ)
      rw [isPartialPerm_iff] at hm_pp ⊢
      simp only [U, Finset.mem_insert, Finset.mem_map, shiftPairUp_apply]
      refine ⟨?_, ?_⟩
      · rintro p (rfl | ⟨a, ha, rfl⟩) q (rfl | ⟨b, hb, rfl⟩) h1
        · rfl
        · have := congrArg Fin.val h1; dsimp at this; omega
        · have := congrArg Fin.val h1; dsimp at this; omega
        · exact hm_pp.1 _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩) _
            (Finset.mem_map.mpr ⟨b, hb, rfl⟩) h1
      · rintro p (rfl | ⟨a, ha, rfl⟩) q (rfl | ⟨b, hb, rfl⟩) h2
        · rfl
        · have := congrArg Fin.val h2; dsimp at this; omega
        · have := congrArg Fin.val h2; dsimp at this; omega
        · exact hm_pp.2 _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩) _
            (Finset.mem_map.mpr ⟨b, hb, rfl⟩) h2
    obtain ⟨σ, hσ⟩ := permWith_nonempty_of_isPartialPerm hU_pp
    have hσm := mem_permWith_iff_forall.mp hσ
    have h0 : σ ⟨0, hn⟩ = ⟨0, hn⟩ := hσm _ (Finset.mem_insert_self _ _)
    refine ⟨σ, h0, ?_⟩
    have hrest_eq : restGraph n σ =
        (BooleanFunction.permGraph (n - 1) τ).map
          (shiftPairUp (m := n - 1) (n := n) (by omega)) := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro p hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        refine mem_restGraph.mpr ⟨hσm _ (Finset.mem_insert_of_mem hp), ?_, ?_⟩ <;>
          simp [shiftPairUp_apply]
      · have hdiff : BooleanFunction.permGraph n σ \ restGraph n σ = {(⟨0, hn⟩, ⟨0, hn⟩)} := by
          ext p; simp only [Finset.mem_sdiff, BooleanFunction.mem_permGraph_iff, mem_restGraph,
            Finset.mem_singleton, Prod.ext_iff]
          constructor
          · rintro ⟨hp, hnot⟩
            by_cases h1 : p.1.val = 0
            · have hp1 : p.1 = ⟨0, hn⟩ := Fin.ext h1
              rw [hp1] at hp; exact ⟨hp1, hp.symm.trans h0⟩
            · have h2 : p.2.val = 0 := by_contra fun h2 ↦ hnot ⟨hp, h1, h2⟩
              have hp2 : p.2 = ⟨0, hn⟩ := Fin.ext h2
              exact ⟨σ.injective (hp.trans (hp2.trans h0.symm)), hp2⟩
          · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨h0, fun ⟨_, hne, _⟩ ↦ hne rfl⟩
        have hsub : restGraph n σ ⊆ BooleanFunction.permGraph n σ := fun p hp ↦
          BooleanFunction.mem_permGraph_iff.mpr (mem_restGraph.mp hp).1
        have hs := Finset.card_sdiff_add_card_eq_card hsub
        rw [hdiff, Finset.card_singleton, BooleanFunction.card_permGraph] at hs
        rw [Finset.card_map, BooleanFunction.card_permGraph]; omega
    ext q
    rw [mem_graphToMatchDown, hrest_eq, Finset.mem_map]
    exact ⟨fun ⟨r, hr, hEq⟩ ↦ (shiftPairUp (m := n - 1) (n := n) (by omega)).injective hEq ▸ hr,
      fun hq ↦ ⟨q, hq, rfl⟩⟩

/-- Map `restGraph n ρ \ diagInterval n t n` down into `Fin (t - 1) × Fin (t - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def graphToPartialDown {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (ρ : Equiv.Perm (Fin n)) : Finset (Fin (t - 1) × Fin (t - 1)) :=
  (restGraph n ρ \ diagInterval n t n).preimage (shiftPairUp (m := t - 1) (n := n) (by omega))
    ((shiftPairUp (by omega)).injective.injOn)

/-- Definitional unfolding of `graphToPartialDown`. -/
theorem graphToPartialDown_def {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (ρ : Equiv.Perm (Fin n)) :
    graphToPartialDown ht htn ρ =
      (restGraph n ρ \ diagInterval n t n).preimage (shiftPairUp (m := t - 1) (n := n) (by omega))
        ((shiftPairUp (by omega)).injective.injOn) := by rfl

/-- Membership characterization for `graphToPartialDown`. -/
@[simp, grind =] theorem mem_graphToPartialDown {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {ρ : Equiv.Perm (Fin n)} {p : Fin (t - 1) × Fin (t - 1)} :
    p ∈ graphToPartialDown ht htn ρ ↔
      shiftPairUp (m := t - 1) (n := n) (by omega) p ∈ restGraph n ρ \ diagInterval n t n := by
  rw [graphToPartialDown_def, Finset.mem_preimage]

/-- When `diagInterval n t n ⊆ restGraph n ρ`, mapping `graphToPartialDown` up by `shiftPairUp`
recovers `restGraph n ρ \ diagInterval n t n`. -/
theorem graphToPartialDown_map_shiftPairUp {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {ρ : Equiv.Perm (Fin n)} (hdiag : diagInterval n t n ⊆ restGraph n ρ) :
    (graphToPartialDown ht htn ρ).map (shiftPairUp (m := t - 1) (n := n) (by omega)) =
      restGraph n ρ \ diagInterval n t n := by
  ext p
  simp only [Finset.mem_map, mem_graphToPartialDown, Finset.mem_sdiff, mem_restGraph,
    mem_diagInterval, shiftPairUp_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · rintro ⟨⟨hρ, hp1, hp2⟩, hnd⟩
    have hfix : ∀ i : Fin n, t ≤ i.val → ρ i = i := fun i hi ↦
      (mem_restGraph.mp (hdiag (mem_diagInterval (p := (i, i)).mpr ⟨rfl, hi, i.isLt⟩))).1
    have hp1_lt : p.1.val < t := by_contra fun hge ↦
      hnd ⟨(hρ.symm.trans (hfix p.1 (Nat.le_of_not_lt hge))).symm, Nat.le_of_not_lt hge, p.1.isLt⟩
    have hp2_lt : p.2.val < t := by_contra fun hge ↦ by
      have h12 : p.1 = p.2 := ρ.injective (hρ.trans (hfix p.2 (Nat.le_of_not_lt hge)).symm)
      exact hnd ⟨h12, h12 ▸ Nat.le_of_not_lt hge, p.1.isLt⟩
    refine ⟨(⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩), ?_, ?_⟩
    · refine ⟨⟨?_, by simp, by simp⟩, fun ⟨_, hge, _⟩ ↦ by simp at hge; omega⟩
      have h1 : (⟨p.1.val - 1 + 1, by omega⟩ : Fin n) = p.1 := Fin.ext (by dsimp; omega)
      have h2 : (⟨p.2.val - 1 + 1, by omega⟩ : Fin n) = p.2 := Fin.ext (by dsimp; omega)
      rwa [h1, h2]
    · ext <;> dsimp <;> omega

/-- If `ρ 0 ≠ 0` and `diagInterval n t n ⊆ restGraph n ρ`, then `graphToPartialDown ht htn ρ` lies
in `partialPermsCard (t - 1) (t - 2)`. -/
theorem graphToPartialDown_mem_partialPermsCard {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n)
    {ρ : Equiv.Perm (Fin n)} (h0 : ρ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hdiag : diagInterval n t n ⊆ restGraph n ρ) :
    graphToPartialDown (by omega) htn ρ ∈ partialPermsCard (t - 1) (t - 2) := by
  have hpp_rest := isPartialPerm_restGraph n ρ
  have hpp_sdiff : IsPartialPerm n (restGraph n ρ \ diagInterval n t n) := by
    rw [isPartialPerm_iff] at hpp_rest ⊢
    exact ⟨fun p hp q hq ↦ hpp_rest.1 p (Finset.sdiff_subset hp) q (Finset.sdiff_subset hq),
      fun p hp q hq ↦ hpp_rest.2 p (Finset.sdiff_subset hp) q (Finset.sdiff_subset hq)⟩
  have hpp := isPartialPerm_preimage_shiftPairUp (m := t - 1) (n := n) (by omega) hpp_sdiff
  have hcard : #(graphToPartialDown (by omega) htn ρ) = t - 2 := by
    rw [← Finset.card_map (shiftPairUp (m := t - 1) (n := n) (by omega)),
      graphToPartialDown_map_shiftPairUp (by omega) htn hdiag,
      Finset.card_sdiff_of_subset hdiag, card_restGraph (by omega) h0,
      card_diagInterval htn le_rfl]
    omega
  exact mem_partialPermsCard.mpr ⟨hcard, by simpa [graphToPartialDown_def] using hpp⟩

/-- `graphToPartialDown` is injective on `{ρ | ρ 0 ≠ 0 ∧ diagInterval n t n ⊆ restGraph n ρ}`. -/
theorem graphToPartialDown_injOn {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    Set.InjOn (graphToPartialDown ht htn)
      {ρ : Equiv.Perm (Fin n) |
        ρ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ ∧ diagInterval n t n ⊆ restGraph n ρ} := by
  intro ρ₁ h₁ ρ₂ h₂ hEq
  have hn0 : 0 < n := by omega
  let z : Fin n := ⟨0, hn0⟩
  have hrest : restGraph n ρ₁ = restGraph n ρ₂ := by
    have hsdiff : restGraph n ρ₁ \ diagInterval n t n = restGraph n ρ₂ \ diagInterval n t n := by
      rw [← graphToPartialDown_map_shiftPairUp ht htn h₁.2,
        ← graphToPartialDown_map_shiftPairUp ht htn h₂.2, hEq]
    ext p
    by_cases hpd : p ∈ diagInterval n t n
    · exact ⟨fun _ ↦ h₂.2 hpd, fun _ ↦ h₁.2 hpd⟩
    · have hp := Finset.ext_iff.mp hsdiff p
      simp only [Finset.mem_sdiff, hpd, not_false_eq_true, and_true] at hp
      exact hp
  have hne_z : ∀ x : Fin n, x ≠ z → ρ₁ x = ρ₂ x := fun x hx ↦ by
    by_cases h1 : ρ₁ x = z
    · by_contra h2ne
      have hmem : (x, ρ₂ x) ∈ restGraph n ρ₂ :=
        mem_restGraph.mpr ⟨rfl, Fin.val_ne_of_ne hx,
          Fin.val_ne_of_ne fun h ↦ h2ne (h1.trans h.symm)⟩
      rw [← hrest] at hmem
      exact h2ne (mem_restGraph.mp hmem).1
    · have hmem : (x, ρ₁ x) ∈ restGraph n ρ₁ :=
        mem_restGraph.mpr ⟨rfl, Fin.val_ne_of_ne hx, Fin.val_ne_of_ne h1⟩
      rw [hrest] at hmem
      exact (mem_restGraph.mp hmem).1.symm
  exact Equiv.Perm.ext fun x ↦ by
    by_cases hx : x = z
    · subst hx
      by_contra hne
      obtain ⟨y, hy⟩ := ρ₂.surjective (ρ₁ z)
      have hyz : y ≠ z := fun h ↦ hne (by rw [← hy, h])
      exact hyz (ρ₁.injective ((hne_z y hyz).trans hy))
    · exact hne_z x hx

/-- Cross-intersection bridge: `ℱ₁ = ℱ'_Δ_rem.image graphToMatchDown` and
`ℱ₂ = ℱ'_γ.image graphToPartialDown` are cross-intersecting under `embedTopLeft`. -/
theorem crossIntersecting_graphToMatchDown_graphToPartialDown {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    {ℱ'_Δ_rem ℱ'_γ : Finset (Equiv.Perm (Fin n))}
    (hΔ_sub : ℱ'_Δ_rem ⊆ ℱ') (hγ_sub : ℱ'_γ ⊆ ℱ')
    (hΔ_0 : ∀ σ ∈ ℱ'_Δ_rem, σ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hΔ_disj : ∀ σ ∈ ℱ'_Δ_rem, Disjoint (BooleanFunction.permGraph n σ) (diagInterval n t n))
    (hγ_0 : ∀ ρ ∈ ℱ'_γ, ρ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hγ_diag : ∀ ρ ∈ ℱ'_γ, diagInterval n t n ⊆ restGraph n ρ) :
    ∀ A₁ ∈ ℱ'_Δ_rem.image (graphToMatchDown (by omega)),
      ∀ A₂ ∈ ℱ'_γ.image (graphToPartialDown ht htn),
        ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1))) := by
  intro A₁ hA₁ A₂ hA₂ hdisj
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hA₁
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hA₂
  obtain ⟨i, hi⟩ := Equiv.Perm.intersecting_iff.mp
    ((Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) σ (hΔ_sub hσ) ρ (hγ_sub hρ))
  have hi0 : i.val ≠ 0 := fun h ↦
    have hiz : i = ⟨0, by omega⟩ := Fin.ext h
    (hγ_0 ρ hρ) (hiz ▸ hi.symm.trans (hiz ▸ hΔ_0 σ hσ))
  have hσi0 : (σ i).val ≠ 0 := fun h ↦
    hi0 (congrArg Fin.val (σ.injective ((Fin.ext h : σ i = ⟨0, by omega⟩).trans
      (hΔ_0 σ hσ).symm)))
  have hp_rest1 : (i, σ i) ∈ restGraph n σ := mem_restGraph.mpr ⟨rfl, hi0, hσi0⟩
  have hp_rest2 : (i, σ i) ∈ restGraph n ρ := mem_restGraph.mpr ⟨hi.symm, hi0, hσi0⟩
  have hp_nd : (i, σ i) ∉ diagInterval n t n := fun hd ↦
    Finset.disjoint_left.mp (hΔ_disj σ hσ) (BooleanFunction.mem_permGraph_iff.mpr rfl) hd
  have hp_map1 : (i, σ i) ∈ (graphToMatchDown (by omega) σ).map
      (shiftPairUp (m := n - 1) (n := n) (by omega)) := by
    rw [graphToMatchDown_map_shiftPairUp]; exact hp_rest1
  have hp_map2 : (i, σ i) ∈ ((graphToPartialDown ht htn ρ).map
      (embedTopLeft (by omega : t - 1 ≤ n - 1))).map
      (shiftPairUp (m := n - 1) (n := n) (by omega)) := by
    rw [← map_shiftPairUp_eq_map_embedTopLeft ht htn,
      graphToPartialDown_map_shiftPairUp ht htn (hγ_diag ρ hρ)]
    exact Finset.mem_sdiff.mpr ⟨hp_rest2, hp_nd⟩
  obtain ⟨p₁, hp₁, hEq₁⟩ := Finset.mem_map.mp hp_map1
  obtain ⟨p₂, hp₂, hEq₂⟩ := Finset.mem_map.mp hp_map2
  have hp_eq : p₁ = p₂ :=
    (shiftPairUp (m := n - 1) (n := n) (by omega)).injective (hEq₁.trans hEq₂.symm)
  exact Finset.disjoint_left.mp hdisj hp₁ (hp_eq ▸ hp₂)

end ShiftBridge

/-! ### 2. Shared Counting, Avoidance, and Numeric Helpers -/

section SharedHelpers

/-- Lower bound `2 ^ m ≤ n` from `2 ^ 1000 ≤ n` and `m ≤ 1000`. -/
theorem two_pow_ge_of_1000' {n : ℕ} (hn : 2 ^ 1000 ≤ n) {m : ℕ} (hm : m ≤ 1000) :
    2 ^ m ≤ n := (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hm).trans hn

private lemma exp_one_sq_lt_739 : (Real.exp 1) ^ 2 < (7.39 : ℝ) := by
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

/-- Lower bound `0.1353 ≤ (1 - 2 / (n - 2)) / e^2` for `2 ^ 1000 ≤ n`. -/
theorem one_sub_two_div_exp_sq_ge {n : ℕ} (hn : 2 ^ 1000 ≤ n) :
    (0.1353 : ℝ) ≤ (1 - 2 / (((n - 2 : ℕ) : ℝ))) / (Real.exp 1) ^ 2 := by
  have hn1000 : 100000 ≤ n :=
    (by norm_num : 100000 ≤ 2 ^ 20).trans (two_pow_ge_of_1000' hn (by decide))
  have hn2 : (99998 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 99998 ≤ n - 2)
  have hinv : 2 / (((n - 2 : ℕ) : ℝ)) ≤ 2 / 99998 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1 : (0.99997 : ℝ) ≤ 1 - 2 / (((n - 2 : ℕ) : ℝ)) := by linarith
  have h2 := exp_one_sq_lt_739
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ 2 := pow_pos (Real.exp_pos 1) 2
  rw [le_div_iff₀ hexp_pos]
  nlinarith

private lemma n_mul_two_pow_le_sub_eleven_fact {n : ℕ} (hn : 30 ≤ n) :
    n * 2 ^ n ≤ (n - 11).factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have h1 : m + 1 ≤ 2 * m := by omega
    have h2 : 4 ≤ m - 10 := by omega
    have hfac : (m + 1 - 11).factorial = (m - 10) * (m - 11).factorial := by
      rw [show m + 1 - 11 = (m - 11) + 1 by omega, Nat.factorial_succ,
        show m - 11 + 1 = m - 10 by omega]
    calc (m + 1) * 2 ^ (m + 1)
        ≤ (2 * m) * (2 * 2 ^ m) := Nat.mul_le_mul h1 (by rw [pow_succ'])
      _ = 4 * (m * 2 ^ m) := by ring
      _ ≤ (m - 10) * (m - 11).factorial := Nat.mul_le_mul h2 ih
      _ = (m + 1 - 11).factorial := hfac.symm

/-- Lower bound `(n - 2)! / e - 1 ≤ numDerangements (n - 2)`. -/
theorem numDerangements_sub_two_ge {n : ℕ} :
    ((n - 2).factorial : ℝ) / Real.exp 1 - 1 ≤ (numDerangements (n - 2) : ℝ) := by
  have ha := (abs_sub_le_iff.mp (abs_numDerangements_sub_div_exp_le (n - 2))).2
  have hinv : 1 / (((n - 2 : ℕ) : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (n - 2 : ℕ) by positivity]) (by positivity)
  linarith

private lemma numDerangements_le_div_exp_add_one (m : ℕ) :
    (numDerangements m : ℝ) ≤ (m.factorial : ℝ) / Real.exp 1 + 1 := by
  have ha := (abs_sub_le_iff.mp (abs_numDerangements_sub_div_exp_le m)).1
  have hinv : 1 / ((m : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]) (by positivity)
  linarith

/-- Subsets of partial permutations are partial permutations. -/
theorem isPartialPerm_subset {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hsub : S ⊆ T) (hT : IsPartialPerm n T) : IsPartialPerm n S := by
  rw [isPartialPerm_iff] at hT ⊢
  exact ⟨fun p hp q hq ↦ hT.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hT.2 p (hsub hp) q (hsub hq)⟩

/-- Union of partial permutations with disjoint domain and range projections. -/
theorem isPartialPerm_union_of_disjoint_proj {n : ℕ} {A B : Finset (Fin n × Fin n)}
    (hA : IsPartialPerm n A) (hB : IsPartialPerm n B)
    (hd1 : Disjoint (A.image Prod.fst) (B.image Prod.fst))
    (hd2 : Disjoint (A.image Prod.snd) (B.image Prod.snd)) : IsPartialPerm n (A ∪ B) := by
  rw [isPartialPerm_iff] at hA hB ⊢
  refine ⟨?_, ?_⟩ <;> intro p hp q hq hpq <;>
    rcases Finset.mem_union.mp hp with hp' | hp' <;>
    rcases Finset.mem_union.mp hq with hq' | hq'
  · exact hA.1 p hp' q hq' hpq
  · exact absurd (hpq ▸ Finset.mem_image_of_mem _ hq')
      (Finset.disjoint_left.mp hd1 (Finset.mem_image_of_mem _ hp'))
  · exact absurd (Finset.mem_image_of_mem _ hp')
      (Finset.disjoint_left.mp hd1 (hpq ▸ Finset.mem_image_of_mem _ hq'))
  · exact hB.1 p hp' q hq' hpq
  · exact hA.2 p hp' q hq' hpq
  · exact absurd (hpq ▸ Finset.mem_image_of_mem _ hq')
      (Finset.disjoint_left.mp hd2 (Finset.mem_image_of_mem _ hp'))
  · exact absurd (Finset.mem_image_of_mem _ hp')
      (Finset.disjoint_left.mp hd2 (hpq ▸ Finset.mem_image_of_mem _ hq'))
  · exact hB.2 p hp' q hq' hpq

/-- Images of `shiftPairUp` on `[0, t - 1)^2` have projections disjoint from
`diagInterval n t n`. -/
theorem shiftPairUp_disjoint_diagInterval {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (U₀ : Finset (Fin (t - 1) × Fin (t - 1))) :
    let U_full := U₀.map (shiftPairUp (m := t - 1) (n := n) (by omega))
    Disjoint (U_full.image Prod.fst) ((diagInterval n t n).image Prod.fst) ∧
      Disjoint (U_full.image Prod.snd) ((diagInterval n t n).image Prod.snd) := by
  intro U_full
  refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx1 hx2 <;>
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1 <;>
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hx2 <;>
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp <;>
    have hqm := mem_diagInterval.mp hq <;>
    have hv := congrArg Fin.val hqx <;>
    simp only [shiftPairUp_apply] at hv
  · have hqt := hqm.2.1; omega
  · have hq12 := congrArg Fin.val hqm.1; have hqt := hqm.2.1; omega

/-- `{(0, 0)}` has projections disjoint from `U_full ∪ diagInterval n t n`. -/
theorem shiftPairUp_disjoint_singleton_zero {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (U_full : Finset (Fin n × Fin n))
    (hU_sub : U_full ⊆
      (Finset.univ : Finset (Fin (t - 1) × Fin (t - 1))).map
        (shiftPairUp (m := t - 1) (n := n) (by omega))) :
    let z : Fin n := ⟨0, by omega⟩
    Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.fst)
        ((U_full ∪ diagInterval n t n).image Prod.fst) ∧
      Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.snd)
        ((U_full ∪ diagInterval n t n).image Prod.snd) := by
  intro z
  refine ⟨?_, ?_⟩ <;> rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
  · rintro ⟨p, hp, h0⟩
    rcases Finset.mem_union.mp hp with hpU | hpd
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hU_sub hpU)
      have hv := congrArg Fin.val h0; simp [z] at hv
    · have hpt := (mem_diagInterval.mp hpd).2.1
      have hv := congrArg Fin.val h0; simp [z] at hv; omega
  · rintro ⟨p, hp, h0⟩
    rcases Finset.mem_union.mp hp with hpU | hpd
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hU_sub hpU)
      have hv := congrArg Fin.val h0; simp [z] at hv
    · have hpm := mem_diagInterval.mp hpd
      have hv := congrArg Fin.val h0; have h12 := congrArg Fin.val hpm.1; simp [z] at hv; omega

private lemma card_permWith_eq_diff_avoid {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    #(hittingPermFamily n (HFamily n k)) =
      #(permWith n {(⟨0, by omega⟩, ⟨0, by omega⟩)}) -
        #(permWithAvoid n {(⟨0, by omega⟩, ⟨0, by omega⟩)} (diagInterval n k n)) := by
  let z : Fin n := ⟨0, by omega⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hd1 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.fst)
      ((diagInterval n k n).image Prod.fst) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, h0⟩; have hpk := (mem_diagInterval.mp hp).2.1
    have hv := congrArg Fin.val h0; simp [z] at hv; omega
  have hd2 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.snd)
      ((diagInterval n k n).image Prod.snd) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, h0⟩; have hpm := mem_diagInterval.mp hp
    have hv := congrArg Fin.val h0; have h12 := congrArg Fin.val hpm.1; simp [z] at hv; omega
  have havoid :=
    card_permWithAvoid_eq_sum_derangements hB (isPartialPerm_diagInterval n k n) hd1 hd2
  rw [Finset.card_singleton, card_diagInterval hkn le_rfl,
    show n - 1 - (n - k) = k - 1 by omega, show k - 1 + 1 = k by omega] at havoid
  rw [card_hittingPermFamily_hFamily hk hkn, card_permWith_eq_factorial hB,
    Finset.card_singleton, havoid]

/-- Cardinality of `permWithAvoid n {(0, 0)} (U_full ∪ diagInterval n t n)`. -/
theorem card_permWithAvoid_union_shift {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n)
    {U₀ : Finset (Fin (t - 1) × Fin (t - 1))} (hU₀_pp : IsPartialPerm (t - 1) U₀)
    (hU₀_le : #U₀ ≤ t - 2) :
    let z : Fin n := ⟨0, by omega⟩;
    let U_full := U₀.map (shiftPairUp (m := t - 1) (n := n) (by omega));
    #(permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)) =
      ∑ i ∈ Finset.range (t - #U₀), (t - #U₀ - 1).choose i * numDerangements (n - 1 - i) := by
  intro z U_full
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hU_pp : IsPartialPerm n U_full := isPartialPerm_map_shiftPairUp (by omega) hU₀_pp
  have hUd := shiftPairUp_disjoint_diagInterval (by omega) htn U₀
  have hUnion_pp : IsPartialPerm n (U_full ∪ diagInterval n t n) :=
    isPartialPerm_union_of_disjoint_proj hU_pp (isPartialPerm_diagInterval n t n) hUd.1 hUd.2
  have hDisj_z := shiftPairUp_disjoint_singleton_zero (n := n) (by omega) htn U_full
    (Finset.map_subset_map.mpr (Finset.subset_univ U₀))
  have hDisj_sets : Disjoint U_full (diagInterval n t n) :=
    Finset.disjoint_left.mpr fun p hpU hpd ↦
      Finset.disjoint_left.mp hUd.1 (Finset.mem_image_of_mem _ hpU)
        (Finset.mem_image_of_mem _ hpd)
  have hU_card : #(U_full ∪ diagInterval n t n) = #U₀ + (n - t) := by
    rw [Finset.card_union_of_disjoint hDisj_sets, Finset.card_map, card_diagInterval htn le_rfl]
  have havoid := card_permWithAvoid_eq_sum_derangements hB hUnion_pp hDisj_z.1 hDisj_z.2
  rw [Finset.card_singleton, hU_card,
    show n - 1 - (#U₀ + (n - t)) = t - #U₀ - 1 by omega,
    show t - #U₀ - 1 + 1 = t - #U₀ by omega] at havoid
  exact havoid

/-- Double-derangement core lower bound on `#𝒩_k - #ℱ'_Δ` for a shifted core `U₀`. -/
theorem doubleder_lower_on_shifted_core {n k t : ℕ} (hn : 2 ^ 1000 ≤ n)
    (ht : 2 ≤ t) (htn : t ≤ n)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (havoid : ∀ p : Fin n × Fin n, p.1.val ≠ 0 → p.2.val ≠ 0 → p ∉ diagInterval n t n →
      ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2)
    {U₀ : Finset (Fin (t - 1) × Fin (t - 1))} (hU₀_pp : IsPartialPerm (t - 1) U₀)
    {R₁ R_extra : Finset (Equiv.Perm (Fin n))}
    (hR_cov : let z : Fin n := ⟨0, by omega⟩;
      let U_full := U₀.map (shiftPairUp (m := t - 1) (n := n) (by omega));
      ∀ σ ∈ ℱ'.filter (fun σ ↦ σ z = z),
        σ ∈ R₁ ∨ σ ∈ R_extra ∨
          (σ ∈ permWith n {(z, z)} ∧ σ ∉ permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)))
    (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    let z : Fin n := ⟨0, by omega⟩;
    let U_full := U₀.map (shiftPairUp (m := t - 1) (n := n) (by omega));
    (#(hittingPermFamily n (HFamily n k)) : ℝ) -
        (#(ℱ'.filter (fun σ ↦ σ z = z)) : ℝ) ≥
      (#(permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)) : ℝ) -
        (#(permWithAvoid n {(z, z)} (diagInterval n k n)) : ℝ) +
        (#U₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) - (#R₁ : ℝ) - (#R_extra : ℝ) := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  let ℱ'_Δ := ℱ'.filter (fun σ ↦ σ z = z)
  let ℱ'_γ := ℱ'.filter (fun σ ↦ σ z ≠ z)
  let U_full := U₀.map (shiftPairUp (m := t - 1) (n := n) (by omega))
  let U := U_full ∪ diagInterval n t n
  have hU_pp : IsPartialPerm n U := isPartialPerm_union_of_disjoint_proj
    (isPartialPerm_map_shiftPairUp (by omega) hU₀_pp) (isPartialPerm_diagInterval n t n)
    (shiftPairUp_disjoint_diagInterval (by omega) htn U₀).1
    (shiftPairUp_disjoint_diagInterval (by omega) htn U₀).2
  have hDisj_z := shiftPairUp_disjoint_singleton_zero (n := n) (by omega) htn U_full
    (Finset.map_subset_map.mpr (Finset.subset_univ U₀))
  have hzU : (z, z) ∉ U := fun h ↦ Finset.disjoint_left.mp hDisj_z.1
    (Finset.mem_image.mpr ⟨(z, z), Finset.mem_singleton_self _, rfl⟩)
    (Finset.mem_image_of_mem _ h)
  have h200 : 200 ≤ n := le_trans (by norm_num : 200 ≤ 2 ^ 10)
    (two_pow_ge_of_1000' hn (by decide : 10 ≤ 1000))
  have h_each : ∀ x ∈ U_full, ∃ ℬ : Finset (Equiv.Perm (Fin n)),
      ℬ ⊆ permWith n {(z, z)} \ permWithAvoid n {(z, z)} U ∧
      Disjoint ℬ ℱ'_Δ ∧
      (∀ τ ∈ ℬ, τ x.1 = x.2) ∧
      (∀ τ ∈ ℬ, ∀ y ∈ U_full, y ≠ x → τ y.1 ≠ y.2) ∧
      ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 ≤ (#ℬ : ℝ) := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hx
    have hq1 : (shiftPairUp (m := t - 1) (n := n) (by omega) q).1.val ≠ 0 := by simp
    have hq2 : (shiftPairUp (m := t - 1) (n := n) (by omega) q).2.val ≠ 0 := by simp
    have hq_nd : shiftPairUp (m := t - 1) (n := n) (by omega) q ∉ diagInterval n t n := fun h ↦ by
      have hqt := (mem_diagInterval.mp h).2.1; simp at hqt; omega
    obtain ⟨ρ, hρ, hρ_ne⟩ := havoid _ hq1 hq2 hq_nd
    let x' := shiftPairUp (m := t - 1) (n := n) (by omega) q
    refine ⟨permAvoidTwo n (U.erase x') (restGraph n ρ) (z, z) x', ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have hm := mem_permAvoidTwo_iff_forall.mp hτ
      refine Finset.mem_sdiff.mpr ⟨mem_permWith_iff_forall.mpr fun p hp ↦
        (Finset.mem_singleton.mp hp) ▸ hm.1, fun ha ↦ ?_⟩
      exact (mem_permWithAvoid_iff_forall.mp ha).2 x' (Finset.mem_union_left _ hx) hm.2.1
    · rw [Finset.disjoint_left]
      intro τ hτℬ hτΔ
      have hm := mem_permAvoidTwo_iff_forall.mp hτℬ
      have hτ_mem : τ ∈ ℱ' := (Finset.mem_filter.mp hτΔ).1
      have hρ_mem : ρ ∈ ℱ' := (Finset.mem_filter.mp hρ).1
      have hρ0 : ρ z ≠ z := (Finset.mem_filter.mp hρ).2
      obtain ⟨i, hi⟩ := Equiv.Perm.intersecting_iff.mp
        ((Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) τ hτ_mem ρ hρ_mem)
      have hi0 : i.val ≠ 0 := fun h ↦ by
        have hiz : i = z := Fin.ext h
        exact hρ0 (hiz ▸ hi.symm.trans (hiz ▸ hm.1))
      have hρi0 : (ρ i).val ≠ 0 := fun h ↦ by
        have hρiz : ρ i = z := Fin.ext h
        exact hi0 (congrArg Fin.val (τ.injective ((hi.trans hρiz).trans hm.1.symm)))
      exact hm.2.2.2 (i, ρ i) (mem_restGraph.mpr ⟨rfl, hi0, hρi0⟩) hi
    · intro τ hτ
      exact (mem_permAvoidTwo_iff_forall.mp hτ).2.1
    · intro τ hτ y hy hyx
      exact (mem_permAvoidTwo_iff_forall.mp hτ).2.2.1 y
        (Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_left _ hy⟩)
    · have hS_pp : IsPartialPerm n (U.erase x') :=
        isPartialPerm_subset (Finset.erase_subset _ _) hU_pp
      have hpq_pp : IsPartialPerm n {(z, z), x'} := by
        rw [isPartialPerm_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩ <;> rintro a (rfl | rfl) b (rfl | rfl) heq <;> first | rfl |
          (exfalso; have := congrArg Fin.val heq; simp [z, x'] at this)
      have hpq_ne : (z, z) ≠ x' := fun h ↦ by
        have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; simp [z, x'] at this
      have hpq_card : #({(z, z), x'} : Finset (Fin n × Fin n)) = 2 := Finset.card_pair hpq_ne
      have hz_nS : (z, z) ∉ U.erase x' := fun h ↦ hzU (Finset.erase_subset _ _ h)
      have hx_nS : x' ∉ U.erase x' := Finset.notMem_erase _ _
      have hz_nT : (z, z) ∉ restGraph n ρ := fun h ↦ by
        have := (mem_restGraph.mp h).2.1; simp [z] at this
      have hx_nT : x' ∉ restGraph n ρ := fun h ↦ hρ_ne (mem_restGraph.mp h).1
      exact doubleder h200 hS_pp (isPartialPerm_restGraph n ρ) hpq_pp hpq_card
        hz_nS hx_nS hz_nT hx_nT
  choose ℬ hℬ_sub hℬ_disj hℬ_eq hℬ_avoid hℬ_card using h_each
  let ℬ_all := U_full.attach.biUnion fun x ↦ ℬ x.1 x.2
  have hℬ_all_sub : ℬ_all ⊆ permWith n {(z, z)} \ permWithAvoid n {(z, z)} U :=
    Finset.biUnion_subset.mpr fun x _ ↦ hℬ_sub x.1 x.2
  have hℬ_all_disj_Δ : Disjoint ℬ_all ℱ'_Δ :=
    Finset.disjoint_left.mpr fun τ hτ ↦ by
      obtain ⟨x, _, hτx⟩ := Finset.mem_biUnion.mp hτ
      exact Finset.disjoint_left.mp (hℬ_disj x.1 x.2) hτx
  have hℬ_pw : (U_full.attach : Set {x // x ∈ U_full}).PairwiseDisjoint
      fun x ↦ ℬ x.1 x.2 := fun x _ y _ hxy ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro τ hτx hτy
    have hyx : y.1 ≠ x.1 := fun h ↦ hxy (Subtype.ext h.symm)
    exact (hℬ_avoid x.1 x.2 τ hτx y.1 y.2 hyx) (hℬ_eq y.1 y.2 τ hτy)
  have hℬ_all_card : (#U₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
      2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) ≤ (#ℬ_all : ℝ) := by
    have hcard_eq : #ℬ_all = ∑ x ∈ U_full.attach, #(ℬ x.1 x.2) := Finset.card_biUnion hℬ_pw
    have hsum_R : (#ℬ_all : ℝ) = ∑ x ∈ U_full.attach, (#(ℬ x.1 x.2) : ℝ) := by
      rw [hcard_eq, Nat.cast_sum]
    have hconst : ∑ _x ∈ U_full.attach, (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) =
        (#U₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) := by
      rw [Finset.sum_const, Finset.card_attach, Finset.card_map, nsmul_eq_mul]
    rw [hsum_R, ← hconst]
    exact Finset.sum_le_sum fun x _ ↦ hℬ_card x.1 x.2
  let W := permWith n {(z, z)}
  let A := permWithAvoid n {(z, z)} U
  have hAW : A ⊆ W := fun _ hτ ↦ mem_permWith.mpr (mem_permWithAvoid.mp hτ).1
  have hΔ_cov : ℱ'_Δ ⊆ (R₁ ∪ R_extra) ∪ ((W \ A) \ ℬ_all) := fun σ hσ ↦ by
    rcases hR_cov σ hσ with h1 | h2 | ⟨hW, hA⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hW, hA⟩,
        Finset.disjoint_right.mp hℬ_all_disj_Δ hσ⟩)
  have hΔ_card : #ℱ'_Δ + #A + #ℬ_all ≤ #W + #R₁ + #R_extra := by
    have h1 : #ℱ'_Δ ≤ #R₁ + #R_extra + #((W \ A) \ ℬ_all) :=
      (Finset.card_le_card hΔ_cov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 : #((W \ A) \ ℬ_all) = #W - #A - #ℬ_all := by
      rw [Finset.card_sdiff_of_subset hℬ_all_sub, Finset.card_sdiff_of_subset hAW]
    have hA_le : #A ≤ #W := Finset.card_le_card hAW
    have hB_le : #ℬ_all ≤ #W - #A := (Finset.card_le_card hℬ_all_sub).trans_eq
      (Finset.card_sdiff_of_subset hAW)
    omega
  have hdiff := card_permWith_eq_diff_avoid hk2 hkn
  have hAk_le : #(permWithAvoid n {(z, z)} (diagInterval n k n)) ≤ #W :=
    Finset.card_le_card fun _ hτ ↦ mem_permWith.mpr (mem_permWithAvoid.mp hτ).1
  have hW_eq : #W = #(permWith n {(⟨0, by omega⟩, ⟨0, by omega⟩)}) := rfl
  have hAk_eq : #(permWithAvoid n {(z, z)} (diagInterval n k n)) =
      #(permWithAvoid n {(⟨0, by omega⟩, ⟨0, by omega⟩)} (diagInterval n k n)) := rfl
  have hdiff_R : (#(hittingPermFamily n (HFamily n k)) : ℝ) =
      (#W : ℝ) - (#(permWithAvoid n {(z, z)} (diagInterval n k n)) : ℝ) := by
    have h1 : (#(hittingPermFamily n (HFamily n k)) : ℝ) +
        (#(permWithAvoid n {(z, z)} (diagInterval n k n)) : ℝ) = (#W : ℝ) := by
      exact_mod_cast show #(hittingPermFamily n (HFamily n k)) +
        #(permWithAvoid n {(z, z)} (diagInterval n k n)) = #W by omega
    linarith
  have hΔ_card_R : (#ℱ'_Δ : ℝ) + (#A : ℝ) + (#ℬ_all : ℝ) ≤
      (#W : ℝ) + (#R₁ : ℝ) + (#R_extra : ℝ) := by
    exact_mod_cast hΔ_card
  linarith

end SharedHelpers

/-! ### 3. Diagonal Avoidance Counting (`avoidDiagCount`) and Telescoping Bounds -/

section AvoidDiagCount

/-- Number of permutations fixing `0` and avoiding `diagInterval n m n` for `1 ≤ m ≤ n`. -/
@[nolint defsWithUnderscore]
def avoidDiagCount (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (m - 1).choose i * numDerangements (n - 1 - i)

/-- Definitional unfolding of `avoidDiagCount`. -/
theorem avoidDiagCount_def (n m : ℕ) :
    avoidDiagCount n m =
      ∑ i ∈ Finset.range m, (m - 1).choose i * numDerangements (n - 1 - i) := by rfl

/-- For `1 ≤ m ≤ n`, `avoidDiagCount n m = #(permWithAvoid n {(0, 0)} (diagInterval n m n))`. -/
theorem avoidDiagCount_eq_card_permWithAvoid {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let z : Fin n := ⟨0, by omega⟩;
    avoidDiagCount n m = #(permWithAvoid n {(z, z)} (diagInterval n m n)) := by
  intro z
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hd1 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.fst)
      ((diagInterval n m n).image Prod.fst) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, h0⟩
    have hpm := (mem_diagInterval.mp hp).2.1
    have hv := congrArg Fin.val h0; simp [z] at hv; omega
  have hd2 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.snd)
      ((diagInterval n m n).image Prod.snd) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, h0⟩
    have hpm := mem_diagInterval.mp hp
    have hv := congrArg Fin.val h0; have h12 := congrArg Fin.val hpm.1; simp [z] at hv; omega
  have havoid :=
    card_permWithAvoid_eq_sum_derangements hB (isPartialPerm_diagInterval n m n) hd1 hd2
  rw [Finset.card_singleton, card_diagInterval hmn le_rfl,
    show n - 1 - (n - m) = m - 1 by omega, show m - 1 + 1 = m by omega] at havoid
  exact havoid.symm

/-- For `1 ≤ m ≤ n`, `avoidDiagCount n m ≤ (n - 1).factorial`. -/
theorem avoidDiagCount_le_factorial {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    avoidDiagCount n m ≤ (n - 1).factorial := by
  let z : Fin n := ⟨0, by omega⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hav : avoidDiagCount n m = #(permWithAvoid n {(z, z)} (diagInterval n m n)) :=
    avoidDiagCount_eq_card_permWithAvoid hm hmn
  calc avoidDiagCount n m
      = #(permWithAvoid n {(z, z)} (diagInterval n m n)) := hav
    _ ≤ #(permWith n {(z, z)}) :=
        Finset.card_le_card fun _ hσ ↦ mem_permWith.mpr (mem_permWithAvoid.mp hσ).1
    _ = (n - 1).factorial := by rw [card_permWith_eq_factorial hB, Finset.card_singleton]

/-- Pascal recurrence for `avoidDiagCount` (`1 ≤ m`). -/
theorem avoidDiagCount_succ {n m : ℕ} (hm : 1 ≤ m) :
    avoidDiagCount n (m + 1) = avoidDiagCount n m +
      ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [avoidDiagCount_def, avoidDiagCount_def,
    show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega,
    Finset.sum_range_succ' (fun i ↦ (r + 1).choose i * numDerangements (n - 1 - i)),
    Finset.sum_range_succ' (fun i ↦ r.choose i * numDerangements (n - 1 - i))]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Nat.add_mul,
    show ∀ i, n - 1 - (i + 1) = n - 2 - i by intro i; omega]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun i ↦ r.choose (i + 1) * _),
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), zero_mul, add_zero]
  ring

/-- Monotonicity of `avoidDiagCount` in the second argument for `1 ≤ a ≤ b`. -/
theorem avoidDiagCount_mono {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    avoidDiagCount n a ≤ avoidDiagCount n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [avoidDiagCount_succ (ha.trans hm)]
    exact ih.trans (Nat.le_add_right _ _)

/-- Single-step lower bound on `avoidDiagCount n (m + 1) - avoidDiagCount n m`. -/
theorem avoidDiagCount_step_ge {n m : ℕ} (hm : 1 ≤ m) :
    ((n - 2).factorial : ℝ) / Real.exp 1 - 1 ≤
      (avoidDiagCount n (m + 1) : ℝ) - (avoidDiagCount n m : ℝ) := by
  have hterm : numDerangements (n - 2) ≤
      ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) := by
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
    calc numDerangements (n - 2)
        = (m - 1).choose 0 * numDerangements (n - 2 - 0) := by simp
      _ ≤ ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) :=
          Finset.single_le_sum (f := fun j ↦ (m - 1).choose j * numDerangements (n - 2 - j))
            (fun _ _ ↦ Nat.zero_le _) h0
  have heq : avoidDiagCount n (m + 1) = avoidDiagCount n m +
      ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) :=
    avoidDiagCount_succ hm
  have hdiff : (numDerangements (n - 2) : ℝ) ≤
      (avoidDiagCount n (m + 1) : ℝ) - (avoidDiagCount n m : ℝ) := by
    have hle_nat : avoidDiagCount n m + numDerangements (n - 2) ≤ avoidDiagCount n (m + 1) := by
      omega
    have hle_R : ((avoidDiagCount n m + numDerangements (n - 2) : ℕ) : ℝ) ≤
        (avoidDiagCount n (m + 1) : ℝ) := by exact_mod_cast hle_nat
    push_cast at hle_R; linarith
  exact numDerangements_sub_two_ge.trans hdiff

/-- Single-step upper bound on `avoidDiagCount n (m + 1) - avoidDiagCount n m`. -/
theorem avoidDiagCount_step_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    (avoidDiagCount n (m + 1) : ℝ) - (avoidDiagCount n m : ℝ) ≤
      ((n - 2).factorial : ℝ) + (2 : ℝ) ^ (m - 1) := by
  have heq : (avoidDiagCount n (m + 1) : ℝ) - (avoidDiagCount n m : ℝ) =
      ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) * (numDerangements (n - 2 - j) : ℝ) := by
    have hnat := avoidDiagCount_succ (n := n) hm
    have hR := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hR
    linarith
  rw [heq]
  have h1 : ∀ j ∈ Finset.range m,
      ((m - 1).choose j : ℝ) * (numDerangements (n - 2 - j) : ℝ) ≤
        ((m - 1).choose j : ℝ) * (((n - 2 - j).factorial : ℝ) / Real.exp 1 + 1) := fun j _ ↦
    mul_le_mul_of_nonneg_left (numDerangements_le_div_exp_add_one _) (Nat.cast_nonneg _)
  have h2 : ∀ j ∈ Finset.range m,
      ((m - 1).choose j : ℝ) * ((n - 2 - j).factorial : ℝ) ≤
        ((n - 2).factorial : ℝ) / (j.factorial : ℝ) := fun j hj ↦ by
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_n : j ≤ n - 2 := by omega
    have hch_le : (m - 1).choose j ≤ (n - 2).choose j :=
      Nat.choose_le_choose j (by omega)
    have hmul_nat : j.factorial * ((m - 1).choose j * (n - 2 - j).factorial) ≤ (n - 2).factorial :=
      calc j.factorial * ((m - 1).choose j * (n - 2 - j).factorial)
          ≤ j.factorial * ((n - 2).choose j * (n - 2 - j).factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch_le)
        _ = (n - 2).choose j * j.factorial * (n - 2 - j).factorial := by ring
        _ = (n - 2).factorial := Nat.choose_mul_factorial_mul_factorial hj_n
    have hmul_R : (j.factorial : ℝ) * (((m - 1).choose j : ℝ) * ((n - 2 - j).factorial : ℝ)) ≤
        ((n - 2).factorial : ℝ) := by exact_mod_cast hmul_nat
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
      (by linarith)
  have hsum_exp : (∑ j ∈ Finset.range m, ((1 : ℝ) ^ j / (j.factorial : ℝ))) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one m
  have hsum_pow : ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) = (2 : ℝ) ^ (m - 1) := by
    have hnat : ∑ j ∈ Finset.range ((m - 1) + 1), (m - 1).choose j = 2 ^ (m - 1) :=
      Nat.sum_range_choose (m - 1)
    rw [show (m - 1) + 1 = m by omega] at hnat
    exact_mod_cast hnat
  calc ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) * (numDerangements (n - 2 - j) : ℝ)
      ≤ ∑ j ∈ Finset.range m,
          (((m - 1).choose j : ℝ) * ((n - 2 - j).factorial : ℝ) / Real.exp 1 +
            ((m - 1).choose j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          calc ((m - 1).choose j : ℝ) * (numDerangements (n - 2 - j) : ℝ)
              ≤ ((m - 1).choose j : ℝ) * (((n - 2 - j).factorial : ℝ) / Real.exp 1 + 1) :=
                h1 j hj
            _ = ((m - 1).choose j : ℝ) * ((n - 2 - j).factorial : ℝ) / Real.exp 1 +
                  ((m - 1).choose j : ℝ) := by ring
    _ = (∑ j ∈ Finset.range m,
          ((m - 1).choose j : ℝ) * ((n - 2 - j).factorial : ℝ) / Real.exp 1) +
          ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) := Finset.sum_add_distrib
    _ ≤ (∑ j ∈ Finset.range m,
          (((n - 2).factorial : ℝ) / (j.factorial : ℝ)) / Real.exp 1) + (2 : ℝ) ^ (m - 1) := by
          rw [hsum_pow]
          gcongr with j hj
          exact h2 j hj
    _ = (((n - 2).factorial : ℝ) / Real.exp 1) *
          (∑ j ∈ Finset.range m, ((1 : ℝ) ^ j / (j.factorial : ℝ))) + (2 : ℝ) ^ (m - 1) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [one_pow]; ring
    _ ≤ (((n - 2).factorial : ℝ) / Real.exp 1) * Real.exp 1 + (2 : ℝ) ^ (m - 1) := by gcongr
    _ = ((n - 2).factorial : ℝ) + (2 : ℝ) ^ (m - 1) := by
          rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne']

/-- Multi-step lower bound on `avoidDiagCount n b - avoidDiagCount n a`. -/
theorem avoidDiagCount_sub_ge {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / Real.exp 1 - 1) ≤
      (avoidDiagCount n b : ℝ) - (avoidDiagCount n a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep := avoidDiagCount_step_ge (n := n) (m := m) (ha.trans hm)
    have hsub : ((m + 1 - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + 1 := by
      rw [show m + 1 - a = (m - a) + 1 by omega]; push_cast; ring
    rw [hsub]; linarith

/-- Multi-step upper bound on `avoidDiagCount n b - avoidDiagCount n a`. -/
theorem avoidDiagCount_sub_le {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (hn30 : 30 ≤ n) :
    (avoidDiagCount n b : ℝ) - (avoidDiagCount n a : ℝ) ≤
      ((b - a : ℕ) : ℝ) * ((n - 2).factorial : ℝ) + ((n - 11).factorial : ℝ) := by
  have h2pow : ∀ r, a + r ≤ n →
      (avoidDiagCount n (a + r) : ℝ) - (avoidDiagCount n a : ℝ) ≤
        (r : ℝ) * ((n - 2).factorial : ℝ) + (r : ℝ) * (2 : ℝ) ^ n := by
    intro r hr; induction r with
    | zero => simp
    | succ r ihr =>
      have hstep := avoidDiagCount_step_le (n := n) (m := a + r) (by omega) hr
      have hpow : (2 : ℝ) ^ (a + r - 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have ih' := ihr (Nat.le_of_succ_le hr)
      rw [← add_assoc]; push_cast; linarith
  have hb_eq : a + (b - a) = b := Nat.add_sub_cancel' hab
  have hmain := h2pow (b - a) (hb_eq.le.trans hbn)
  rw [hb_eq] at hmain
  have hrn : ((b - a : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ ((n - 11).factorial : ℝ) := by
    have h1 : (b - a) * 2 ^ n ≤ n * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    have h2 : n * 2 ^ n ≤ (n - 11).factorial := n_mul_two_pow_le_sub_eleven_fact hn30
    exact_mod_cast h1.trans h2
  linarith

/-- For `2 ≤ m ≤ n`, `avoidDiagCount n m = (n - 1)! - #(hittingPermFamily n (HFamily n m))`. -/
theorem avoidDiagCount_eq_sub_hittingPermFamily {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (avoidDiagCount n m : ℝ) =
      ((n - 1).factorial : ℝ) - (#(hittingPermFamily n (HFamily n m)) : ℝ) := by
  have h1 := card_hittingPermFamily_hFamily hm hmn
  have hle : avoidDiagCount n m ≤ (n - 1).factorial := avoidDiagCount_le_factorial (by omega) hmn
  have hsum : #(hittingPermFamily n (HFamily n m)) + avoidDiagCount n m = (n - 1).factorial := by
    rw [h1]; change (n - 1).factorial - avoidDiagCount n m + avoidDiagCount n m = (n - 1).factorial
    omega
  have hR : ((#(hittingPermFamily n (HFamily n m)) + avoidDiagCount n m : ℕ) : ℝ) =
      ((n - 1).factorial : ℝ) := by exact_mod_cast hsum
  push_cast at hR; linarith

/-- Exact value `(n - 1)! - avoidDiagCount n n = 0` for `1 ≤ n`. -/
theorem avoidDiagCount_self {n : ℕ} (hn : 1 ≤ n) : avoidDiagCount n n = (n - 1).factorial := by
  let z : Fin n := ⟨0, hn⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hav : avoidDiagCount n n = #(permWithAvoid n {(z, z)} (diagInterval n n n)) :=
    avoidDiagCount_eq_card_permWithAvoid hn le_rfl
  have hdiag_empty : diagInterval n n n = ∅ := by
    ext p; simp only [mem_diagInterval, Finset.notMem_empty, iff_false]
    rintro ⟨_, hge, _⟩; exact absurd hge (not_le_of_gt p.1.isLt)
  have heq : permWithAvoid n {(z, z)} (diagInterval n n n) = permWith n {(z, z)} := by
    ext σ; simp [hdiag_empty, mem_permWithAvoid, mem_permWith]
  rw [hav, heq, card_permWith_eq_factorial hB, Finset.card_singleton]

/-- Exact value `(n - 1)! - avoidDiagCount n (n - 1) = (n - 2)!` for `3 ≤ n`. -/
theorem sub_avoidDiagCount_pred {n : ℕ} (hn : 3 ≤ n) :
    ((n - 1).factorial : ℝ) - (avoidDiagCount n (n - 1) : ℝ) = ((n - 2).factorial : ℝ) := by
  rw [avoidDiagCount_eq_sub_hittingPermFamily (m := n - 1) (by omega) (by omega)]
  have hinex := card_hittingPermFamily_hFamily_eq_inex (n := n) (k := n - 1) (by omega) (by omega)
  rw [show n - (n - 1) = 1 by omega, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton,
    show n - 1 - 1 = n - 2 by omega] at hinex
  norm_num at hinex
  have hN : #(hittingPermFamily n (HFamily n (n - 1))) = (n - 2).factorial := by
    exact_mod_cast hinex
  rw [hN]; ring

/-- Exact value `(n - 1)! - avoidDiagCount n (n - 2) = 2 * (n - 2)! - (n - 3)!` for `4 ≤ n`. -/
theorem sub_avoidDiagCount_sub_two {n : ℕ} (hn : 4 ≤ n) :
    ((n - 1).factorial : ℝ) - (avoidDiagCount n (n - 2) : ℝ) =
      2 * ((n - 2).factorial : ℝ) - ((n - 3).factorial : ℝ) := by
  rw [avoidDiagCount_eq_sub_hittingPermFamily (m := n - 2) (by omega) (by omega)]
  have hinex := card_hittingPermFamily_hFamily_eq_inex (n := n) (k := n - 2) (by omega) (by omega)
  rw [show n - (n - 2) = 2 by omega, show Finset.Ico 1 3 = {1, 2} from rfl,
    Finset.sum_pair (by norm_num)] at hinex
  norm_num [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hinex
  have hle : (n - 3).factorial ≤ 2 * (n - 2).factorial :=
    (Nat.factorial_le (by omega)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hN : #(hittingPermFamily n (HFamily n (n - 2))) =
      2 * (n - 2).factorial - (n - 3).factorial := by zify [hle]; linarith
  rw [hN, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  ring

end AvoidDiagCount

/-! ### 4. Shared Spread-Approximation Setup for Case 3 -/

section SpreadApproxCase3Setup

private lemma k_ge_100_of_le_sq {n k : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2) :
    100 ≤ k := by
  by_contra hlt
  have hk99 : k ≤ 99 := by omega
  have hk_sq : k ^ 2 ≤ 99 ^ 2 := Nat.pow_le_pow_left hk99 2
  have hsmall : 10000 * k ^ 2 < 2 ^ 30 := (Nat.mul_le_mul_left 10000 hk_sq).trans_lt (by norm_num)
  have hbig : 2 ^ 30 ≤ n := two_pow_ge_of_1000' hn (by decide : 30 ≤ 1000)
  exact absurd (hbig.trans hkn_sq) (not_le_of_gt hsmall)

/-- Shared spread-approximation and cross-intersection setup for Case 3 (`k < t ≤ 4k`,
`n ≤ 10000 * k ^ 2`, `2 ^ 1000 ≤ n`). -/
theorem spreadApprox_case3_setup {n k t : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2)
    (hk2 : 2 ≤ k) (hk_le : k ≤ n - 3) (hkt : k < t) (htk : t ≤ 4 * k) (htn : t ≤ n)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hγ_ge : k.factorial - (k - 1).factorial ≤
      #(ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)))
    (hdiag : ∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
      diagInterval n t n ⊆ restGraph n σ) :
    let z : Fin n := ⟨0, by omega⟩;
    let ℱ'_Δ := ℱ'.filter (fun σ ↦ σ z = z);
    let ℱ'_γ := ℱ'.filter (fun σ ↦ σ z ≠ z);
    let ℱ_rest := ℱ'_Δ.filter (fun σ ↦ ∀ i : Fin n, t ≤ i.val → σ i ≠ i);
    ∃ (𝒮₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1))))
      (𝒮₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1))))
      (R₁ ℱ_γ_rem : Finset (Equiv.Perm (Fin n))),
      𝒮₂.Nonempty ∧
      #R₁ ≤ (n - 11).factorial ∧
      #ℱ_γ_rem ≤ (k - 1).factorial ∧
      R₁ ⊆ ℱ_rest ∧
      ℱ_γ_rem ⊆ ℱ'_γ ∧
      (∀ B ∈ 𝒮₂, #B ≤ Nat.ceil (1.1 * ((t : ℝ) - k)) ∧ IsPartialPerm (t - 1) B ∧ #B ≤ t - 2) ∧
      (∀ σ ∈ ℱ'_γ \ ℱ_γ_rem, ∃ B ∈ 𝒮₂, B ⊆ graphToPartialDown (by omega) htn σ) ∧
      (∀ σ ∈ ℱ_rest \ R₁, ∃ A₁ ∈ 𝒮₁, A₁ ⊆ graphToMatchDown (by omega) σ) ∧
      (∀ A₁ ∈ 𝒮₁, ∀ A₂ ∈ 𝒮₂,
        ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1)))) := by
  intro z ℱ'_Δ ℱ'_γ ℱ_rest
  have hn1 : 1 ≤ n := by omega
  have ht2 : 2 ≤ t := by omega
  let ℱ₁ : Finset (Finset (Fin (n - 1) × Fin (n - 1))) :=
    ℱ_rest.image (graphToMatchDown hn1)
  let ℱ₂ : Finset (Finset (Fin (t - 1) × Fin (t - 1))) :=
    ℱ'_γ.image (graphToPartialDown (by omega : 1 ≤ t) htn)
  have hℱ₁_sub : ℱ₁ ⊆ BooleanFunction.perfectMatchingGraphs (n - 1) := by
    intro A hA
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hA
    exact graphToMatchDown_mem_perfectMatchingGraphs hn1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
  have hℱ₂_sub : ℱ₂ ⊆ partialPermsCard (t - 1) (t - 2) := by
    intro B hB
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hB
    exact graphToPartialDown_mem_partialPermsCard ht2 htn (Finset.mem_filter.mp hρ).2
      (hdiag ρ hρ)
  have hΔ_sub : ℱ_rest ⊆ ℱ' := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hγ_sub : ℱ'_γ ⊆ ℱ' := Finset.filter_subset _ _
  have hΔ_0 : ∀ σ ∈ ℱ_rest, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := fun σ hσ ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
  have hΔ_disj : ∀ σ ∈ ℱ_rest, Disjoint (BooleanFunction.permGraph n σ) (diagInterval n t n) :=
    fun σ hσ ↦ Finset.disjoint_left.mpr fun p hp hd ↦ by
      have hσp := BooleanFunction.mem_permGraph_iff.mp hp
      have hdm := mem_diagInterval.mp hd
      exact (Finset.mem_filter.mp hσ).2 p.1 hdm.2.1 (hσp.trans hdm.1.symm)
  have hγ_0 : ∀ ρ ∈ ℱ'_γ, ρ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := fun ρ hρ ↦
    (Finset.mem_filter.mp hρ).2
  have hcross : ∀ A₁ ∈ ℱ₁, ∀ A₂ ∈ ℱ₂,
      ¬ Disjoint A₁ (A₂.map (embedTopLeft (by omega : t - 1 ≤ n - 1))) :=
    crossIntersecting_graphToMatchDown_graphToPartialDown (by omega : 1 ≤ t) htn hℱ'_int
      hΔ_sub hγ_sub hΔ_0 hΔ_disj hγ_0 hdiag
  obtain ⟨⟨𝒮₁, ℱ'₁, h𝒮₁_sz, hℱ'₁_sub, hdiff₁, h𝒮₁_hom, hℱ'₁_bd⟩,
      ⟨𝒮₂, ℱ'₂, h𝒮₂_sz, hℱ'₂_sub, hdiff₂, h𝒮₂_hom, hℱ'₂_bd⟩⟩ :=
    thmapprox hn hkn_sq hkt hℱ₁_sub hℱ₂_sub
  have hinter := leminters hn hkn_sq hk_le hkt htk htn hℱ₁_sub hℱ₂_sub hcross
    h𝒮₁_sz h𝒮₂_sz h𝒮₁_hom h𝒮₂_hom
  let R₁ := ℱ_rest.filter fun σ ↦ graphToMatchDown hn1 σ ∈ ℱ'₁
  let ℱ_γ_rem := ℱ'_γ.filter fun σ ↦ graphToPartialDown (by omega : 1 ≤ t) htn σ ∈ ℱ'₂
  have hR₁_card : #R₁ ≤ (n - 11).factorial := by
    have hinj : Set.InjOn (graphToMatchDown hn1) (R₁ : Set (Equiv.Perm (Fin n))) :=
      (graphToMatchDown_bijective hn1).injOn.mono fun σ hσ ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).1).1 |> fun h ↦
          (Finset.mem_filter.mp h).2
    have himg_sub : R₁.image (graphToMatchDown hn1) ⊆ ℱ'₁ := fun A hA ↦ by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.mem_filter.mp hσ).2
    have hle1 : #R₁ ≤ #ℱ'₁ := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg_sub
    have hle2 : (#ℱ'₁ : ℝ) ≤ ((n - 11).factorial : ℝ) := hℱ'₁_bd.trans (rem₁_card_le hn)
    exact hle1.trans (Nat.cast_le.mp hle2)
  have hγ_rem_card : #ℱ_γ_rem ≤ (k - 1).factorial := by
    have hinj : Set.InjOn (graphToPartialDown (by omega : 1 ≤ t) htn)
        (ℱ_γ_rem : Set (Equiv.Perm (Fin n))) :=
      (graphToPartialDown_injOn (by omega : 1 ≤ t) htn).mono fun σ hσ ↦ by
        have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).1
        exact ⟨(Finset.mem_filter.mp hm).2, hdiag σ hm⟩
    have himg_sub : ℱ_γ_rem.image (graphToPartialDown (by omega : 1 ≤ t) htn) ⊆ ℱ'₂ := by
      intro B hB
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp hσ).2
    have hle1 : #ℱ_γ_rem ≤ #ℱ'₂ := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg_sub
    have hle2 : (#ℱ'₂ : ℝ) ≤ ((k - 1).factorial : ℝ) :=
      hℱ'₂_bd.trans (rem₂_card_le hn hkn_sq hkt htk)
    exact hle1.trans (Nat.cast_le.mp hle2)
  have h𝒮₂_prop : ∀ B ∈ 𝒮₂,
      #B ≤ Nat.ceil (1.1 * ((t : ℝ) - k)) ∧ IsPartialPerm (t - 1) B ∧ #B ≤ t - 2 := by
    intro B hB
    obtain ⟨ℱ_B, hℱ_B_sub, ⟨P, hP⟩, hℱ_B_star, _⟩ := h𝒮₂_hom B hB
    have hBP : B ⊆ P := (Finset.mem_starAt.mp (hℱ_B_star ▸ hP)).2
    have hP_card := mem_partialPermsCard.mp (hℱ₂_sub (hℱ_B_sub hP))
    exact ⟨h𝒮₂_sz B hB, isPartialPerm_subset hBP hP_card.2,
      (Finset.card_le_card hBP).trans hP_card.1.le⟩
  have hγ_cov : ∀ σ ∈ ℱ'_γ \ ℱ_γ_rem,
      ∃ B ∈ 𝒮₂, B ⊆ graphToPartialDown (by omega) htn σ := by
    intro σ hσ
    obtain ⟨hσγ, hσn⟩ := Finset.mem_sdiff.mp hσ
    have hmem : graphToPartialDown (by omega : 1 ≤ t) htn σ ∈ ℱ₂ \ ℱ'₂ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hσγ, fun h ↦
        hσn (Finset.mem_filter.mpr ⟨hσγ, h⟩)⟩
    obtain ⟨_, B, hB, hBsub⟩ := Finset.mem_starUnion.mp (hdiff₂ hmem)
    exact ⟨B, hB, hBsub⟩
  have hΔ_cov : ∀ σ ∈ ℱ_rest \ R₁, ∃ A₁ ∈ 𝒮₁, A₁ ⊆ graphToMatchDown (by omega) σ := by
    intro σ hσ
    obtain ⟨hσr, hσn⟩ := Finset.mem_sdiff.mp hσ
    have hmem : graphToMatchDown hn1 σ ∈ ℱ₁ \ ℱ'₁ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hσr, fun h ↦
        hσn (Finset.mem_filter.mpr ⟨hσr, h⟩)⟩
    obtain ⟨_, A₁, hA₁, hA₁sub⟩ := Finset.mem_starUnion.mp (hdiff₁ hmem)
    exact ⟨A₁, hA₁, hA₁sub⟩
  have hk100 : 100 ≤ k := k_ge_100_of_le_sq hn hkn_sq
  have h𝒮₂_ne : 𝒮₂.Nonempty := by
    have hdiff_pos : 0 < #(ℱ'_γ \ ℱ_γ_rem) := by
      have hk_fact : k.factorial = k * (k - 1).factorial := by
        cases k with | zero => omega | succ m => exact Nat.factorial_succ m
      have hk_gt : 2 * (k - 1).factorial < k.factorial := by
        rw [hk_fact]
        exact Nat.mul_lt_mul_of_pos_right (by omega : 2 < k) (Nat.factorial_pos (k - 1))
      have hsub := Finset.card_sdiff_add_card_eq_card
        (show ℱ_γ_rem ⊆ ℱ'_γ from Finset.filter_subset _ _)
      have hγ_ge' : k.factorial - (k - 1).factorial ≤ #ℱ'_γ := hγ_ge
      omega
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨B, hB, _⟩ := hγ_cov σ hσ
    exact ⟨B, hB⟩
  exact ⟨𝒮₁, 𝒮₂, R₁, ℱ_γ_rem, h𝒮₂_ne, hR₁_card, hγ_rem_card, Finset.filter_subset _ _,
    Finset.filter_subset _ _, h𝒮₂_prop, hγ_cov, hΔ_cov, hinter⟩

end SpreadApproxCase3Setup

/-! ### 5. Case 3a (`k + 35 ≤ t ≤ 4k`) and `q₂ ≤ 0.75 n` Counterexample -/

section CaseThreeGe35

private lemma ceil_eleven_tenths_le_nat {c : ℕ} (_hc : 41 ≤ c) :
    Nat.ceil (1.1 * (c : ℝ)) ≤ (11 * c + 9) / 10 := by
  rw [Nat.ceil_le]
  have hdiv : 11 * c ≤ 10 * ((11 * c + 9) / 10) := by omega
  have hR : (11 : ℝ) * (c : ℝ) ≤ 10 * (((11 * c + 9) / 10 : ℕ) : ℝ) := by exact_mod_cast hdiv
  linarith

private lemma case_three_ge_35_coeff_ge {c ℓ : ℕ} (hc : 35 ≤ c)
    (hℓ : ℓ ≤ Nat.ceil (1.1 * (c : ℝ))) (hcl : c < ℓ) :
    (1.2 : ℝ) ≤ 0.1353 * (ℓ : ℝ) - ((ℓ - c : ℕ) : ℝ) := by
  rw [Nat.cast_sub hcl.le]
  by_cases hc40 : c ≤ 40
  · interval_cases c
    · have hceil : Nat.ceil (1.1 * ((35 : ℕ) : ℝ)) ≤ 39 := Nat.ceil_le.mpr (by norm_num)
      have hℓ' : (ℓ : ℝ) ≤ 39 := by exact_mod_cast hℓ.trans hceil
      linarith
    · have hceil : Nat.ceil (1.1 * ((36 : ℕ) : ℝ)) ≤ 40 := Nat.ceil_le.mpr (by norm_num)
      have hℓ' : (ℓ : ℝ) ≤ 40 := by exact_mod_cast hℓ.trans hceil
      linarith
    · have hceil : Nat.ceil (1.1 * ((37 : ℕ) : ℝ)) ≤ 41 := Nat.ceil_le.mpr (by norm_num)
      have hℓ' : (ℓ : ℝ) ≤ 41 := by exact_mod_cast hℓ.trans hceil
      linarith
    · have hceil : Nat.ceil (1.1 * ((38 : ℕ) : ℝ)) ≤ 42 := Nat.ceil_le.mpr (by norm_num)
      have hℓ' : (ℓ : ℝ) ≤ 42 := by exact_mod_cast hℓ.trans hceil
      linarith
    · have hceil : Nat.ceil (1.1 * ((39 : ℕ) : ℝ)) ≤ 43 := Nat.ceil_le.mpr (by norm_num)
      have hℓ' : (ℓ : ℝ) ≤ 43 := by exact_mod_cast hℓ.trans hceil
      linarith
    · have hceil : Nat.ceil (1.1 * ((40 : ℕ) : ℝ)) ≤ 44 := Nat.ceil_le.mpr (by norm_num)
      have hℓ' : (ℓ : ℝ) ≤ 44 := by exact_mod_cast hℓ.trans hceil
      linarith
  · have hc41 : 41 ≤ c := by omega
    have hnat := hℓ.trans (ceil_eleven_tenths_le_nat hc41)
    have h10 : 10 * ℓ ≤ 11 * c + 9 := by omega
    have h10R : (10 : ℝ) * (ℓ : ℝ) ≤ 11 * (c : ℝ) + 9 := by exact_mod_cast h10
    have hcR : (41 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc41
    linarith

/-- Case 3a (`k + 35 ≤ t ≤ 4k`, `n ≤ 10000 * k^2`, `2 ^ 1000 ≤ n`): `#ℱ' < #(EFamily n k)`. -/
theorem case_three_ge_35 {n k t : ℕ} (hn : 2 ^ 1000 ≤ n) (hkn_sq : n ≤ 10000 * k ^ 2)
    (hk2 : 2 ≤ k) (hk_le : k ≤ n - 3) (hkt : k + 35 ≤ t) (htk : t ≤ 4 * k) (htn : t ≤ n)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hdeg : permDegree ℱ' (⟨0, by omega⟩, ⟨0, by omega⟩) = permMaxDegree ℱ')
    (hγ_ge : k.factorial - (k - 1).factorial ≤
      #(ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)))
    (hdiag : ∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
      diagInterval n t n ⊆ restGraph n σ)
    (havoid : ∀ p : Fin n × Fin n, p.1.val ≠ 0 → p.2.val ≠ 0 → p ∉ diagInterval n t n →
      ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2) :
    #ℱ' < #(EFamily n k) := by
  classical
  have hn0 : 0 < n := by omega
  let z : Fin n := ⟨0, hn0⟩
  let ℱ'_Δ := ℱ'.filter (fun σ ↦ σ z = z)
  let ℱ'_γ := ℱ'.filter (fun σ ↦ σ z ≠ z)
  let ℱ_rest := ℱ'_Δ.filter (fun σ ↦ ∀ i : Fin n, t ≤ i.val → σ i ≠ i)
  have hcard_split : #ℱ' = #ℱ'_Δ + #ℱ'_γ := by
    have h := Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun σ ↦ σ z = z)
    simp only [← ne_eq] at h; exact h.symm
  have hγ_eq_div : #ℱ'_γ = permDiversity ℱ' := by
    have hdeg_eq : permDegree ℱ' (z, z) = #ℱ'_Δ := by rw [permDegree_def, permStar_def]
    have hdiv_add := permDiversity_add_permMaxDegree ℱ'
    have hdeg' : permDegree ℱ' (z, z) = permMaxDegree ℱ' := by simpa [z] using hdeg
    omega
  have hγ_wx : #ℱ'_γ ≤ (n - 2).factorial - (n - 3).factorial :=
    hγ_eq_div ▸ wang_xiao_diversity_le (two_pow_ge_of_1000' hn (by decide)) hℱ'_int
  obtain ⟨𝒮₁, 𝒮₂, R₁, _, h𝒮₂_ne, hR₁_card, _, _, _, h𝒮₂_prop, _, hΔ_cov, hinter⟩ :=
    spreadApprox_case3_setup hn hkn_sq hk2 hk_le (by omega : k < t) htk htn hℱ'_int hγ_ge hdiag
  obtain ⟨U₀, hU₀⟩ := h𝒮₂_ne
  obtain ⟨hU₀_q2, hU₀_pp, hU₀_le⟩ := h𝒮₂_prop U₀ hU₀
  let U_full := U₀.map (shiftPairUp (m := t - 1) (n := n) (by omega))
  have hR_cov : ∀ σ ∈ ℱ'_Δ, σ ∈ R₁ ∨ σ ∈ (∅ : Finset (Equiv.Perm (Fin n))) ∨
      (σ ∈ permWith n {(z, z)} ∧ σ ∉ permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)) := by
    intro σ hσ
    have hσ0 : σ z = z := (Finset.mem_filter.mp hσ).2
    have hσW : σ ∈ permWith n {(z, z)} :=
      mem_permWith_iff_forall.mpr fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ hσ0
    by_cases hfix : ∀ i : Fin n, t ≤ i.val → σ i ≠ i
    · have hσ_rest : σ ∈ ℱ_rest := Finset.mem_filter.mpr ⟨hσ, hfix⟩
      by_cases hR : σ ∈ R₁
      · exact Or.inl hR
      · right; right; refine ⟨hσW, fun ha ↦ ?_⟩
        obtain ⟨A₁, hA₁, hA₁sub⟩ := hΔ_cov σ (Finset.mem_sdiff.mpr ⟨hσ_rest, hR⟩)
        have hnd := hinter A₁ hA₁ U₀ hU₀
        obtain ⟨q, hqA₁, hqU₀⟩ := Finset.not_disjoint_iff.mp hnd
        obtain ⟨u, huU₀, rfl⟩ := Finset.mem_map.mp hqU₀
        have hq_mem : shiftPairUp (m := n - 1) (n := n) (by omega)
            (embedTopLeft (by omega : t - 1 ≤ n - 1) u) ∈ restGraph n σ :=
          graphToMatchDown_map_shiftPairUp (by omega) σ ▸
            Finset.mem_map_of_mem _ (hA₁sub hqA₁)
        have hq_eq : shiftPairUp (m := n - 1) (n := n) (by omega)
            (embedTopLeft (by omega : t - 1 ≤ n - 1) u) =
            shiftPairUp (m := t - 1) (n := n) (by omega) u := by
          ext <;> simp [shiftPairUp_apply, embedTopLeft_apply]
        have hu_rest : shiftPairUp (m := t - 1) (n := n) (by omega) u ∈ restGraph n σ :=
          hq_eq ▸ hq_mem
        exact (mem_permWithAvoid_iff_forall.mp ha).2 _
          (Finset.mem_union_left _ (Finset.mem_map_of_mem _ huU₀)) (mem_restGraph.mp hu_rest).1
    · push Not at hfix
      obtain ⟨i, hit, hii⟩ := hfix
      right; right; refine ⟨hσW, fun ha ↦ ?_⟩
      exact (mem_permWithAvoid_iff_forall.mp ha).2 (i, i)
        (Finset.mem_union_right _ (mem_diagInterval.mpr ⟨rfl, hit, i.isLt⟩)) hii
  have hdd := doubleder_lower_on_shifted_core hn (by omega : 2 ≤ t) htn hℱ'_int havoid hU₀_pp
    hR_cov hk2 (by omega : k ≤ n)
  have hU_avoid : #(permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)) =
      avoidDiagCount n (t - #U₀) := by
    change #(permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)) =
      ∑ i ∈ Finset.range (t - #U₀), (t - #U₀ - 1).choose i * numDerangements (n - 1 - i)
    exact card_permWithAvoid_union_shift (by omega : 2 ≤ t) htn hU₀_pp hU₀_le
  have hk_avoid : #(permWithAvoid n {(z, z)} (diagInterval n k n)) = avoidDiagCount n k :=
    (avoidDiagCount_eq_card_permWithAvoid (by omega : 1 ≤ k) (by omega : k ≤ n)).symm
  have hgain : (0.1353 : ℝ) * ((n - 2).factorial : ℝ) ≤
      ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 := by
    have hfac : ((n - 2).factorial : ℝ) = ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
      rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 2 by omega)
    have hid : ((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
        2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2 =
        ((n - 2).factorial : ℝ) * ((1 - 2 / ((n - 2 : ℕ) : ℝ)) / (Real.exp 1) ^ 2) := by
      rw [hfac]; field_simp
    rw [hid, mul_comm (0.1353 : ℝ)]
    exact mul_le_mul_of_nonneg_left (one_sub_two_div_exp_sq_ge hn) (by positivity)
  have h12 : (1.2 : ℝ) * ((n - 2).factorial : ℝ) - ((n - 11).factorial : ℝ) - (n : ℝ) ≤
      (avoidDiagCount n (t - #U₀) : ℝ) - (avoidDiagCount n k : ℝ) +
        (#U₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by
    by_cases hkl : k ≤ t - #U₀
    · have hsub := avoidDiagCount_sub_ge (n := n) (a := k) (b := t - #U₀) (by omega) hkl
      have htk_sub : ((t - #U₀ - k : ℕ) : ℝ) + (#U₀ : ℝ) = ((t - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t - #U₀ - k + #U₀ = t - k)
      have h35 : (35 : ℝ) ≤ ((t - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 35 ≤ t - k)
      have hn_ge : ((t - #U₀ - k : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : t - #U₀ - k ≤ n)
      have hmul1 : (0.1353 : ℝ) * ((t - #U₀ - k : ℕ) : ℝ) * ((n - 2).factorial : ℝ) ≤
          ((t - #U₀ - k : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / Real.exp 1) := by
        have hF2_nn : (0 : ℝ) ≤ ((n - 2).factorial : ℝ) := by positivity
        have hstep : (0.1353 : ℝ) * ((n - 2).factorial : ℝ) ≤
            ((n - 2).factorial : ℝ) / Real.exp 1 := by
          rw [le_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_one_lt_d9]
        nlinarith [show (0 : ℝ) ≤ ((t - #U₀ - k : ℕ) : ℝ) by positivity]
      have hmul2 : (1.2 : ℝ) * ((n - 2).factorial : ℝ) ≤
          (0.1353 : ℝ) * ((t - k : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
        have : (1.2 : ℝ) ≤ (0.1353 : ℝ) * ((t - k : ℕ) : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc (1.2 : ℝ) * ((n - 2).factorial : ℝ) - ((n - 11).factorial : ℝ) - (n : ℝ)
          ≤ (0.1353 : ℝ) * ((t - k : ℕ) : ℝ) * ((n - 2).factorial : ℝ) - (n : ℝ) := by
              linarith [show (0 : ℝ) ≤ ((n - 11).factorial : ℝ) by positivity]
        _ = (0.1353 : ℝ) * ((t - #U₀ - k : ℕ) : ℝ) * ((n - 2).factorial : ℝ) +
              (#U₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) - (n : ℝ) := by
              rw [← htk_sub]; ring
        _ ≤ ((t - #U₀ - k : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / Real.exp 1) -
              ((t - #U₀ - k : ℕ) : ℝ) + (#U₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by
              linarith
        _ = ((t - #U₀ - k : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / Real.exp 1 - 1) +
              (#U₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by ring
        _ ≤ (avoidDiagCount n (t - #U₀) : ℝ) - (avoidDiagCount n k : ℝ) +
              (#U₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) := by linarith
    · push Not at hkl
      have hn30 : 30 ≤ n :=
        (by norm_num : 30 ≤ 2 ^ 5).trans (two_pow_ge_of_1000' hn (by decide : 5 ≤ 1000))
      have hsub := avoidDiagCount_sub_le (n := n) (a := t - #U₀) (b := k)
        (by omega) hkl.le (by omega) hn30
      have hceil_R : (t : ℝ) - k = ((t - k : ℕ) : ℝ) := (Nat.cast_sub (by omega : k ≤ t)).symm
      rw [hceil_R] at hU₀_q2
      have hcoeff := case_three_ge_35_coeff_ge (c := t - k) (ℓ := #U₀) (by omega) hU₀_q2 (by omega)
      have hk_sub : k - (t - #U₀) = #U₀ - (t - k) := by omega
      rw [hk_sub] at hsub
      have hmul : (1.2 : ℝ) * ((n - 2).factorial : ℝ) ≤
          (0.1353 * (#U₀ : ℝ) - ((#U₀ - (t - k) : ℕ) : ℝ)) * ((n - 2).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hR₁_R : (#R₁ : ℝ) ≤ ((n - 11).factorial : ℝ) := by exact_mod_cast hR₁_card
  have hγ_R : (#ℱ'_γ : ℝ) ≤ ((n - 2).factorial : ℝ) := by
    exact_mod_cast hγ_wx.trans (Nat.sub_le _ _)
  have hbig : (n : ℝ) + 2 * ((n - 11).factorial : ℝ) < 0.2 * ((n - 2).factorial : ℝ) := by
    have hn1000 : 1000 ≤ n :=
      (by norm_num : 1000 ≤ 2 ^ 10).trans (two_pow_ge_of_1000' hn (by decide : 10 ≤ 1000))
    have h3 : 720 ≤ (n - 3).factorial :=
      (by norm_num [Nat.factorial] : 720 ≤ (6 : ℕ).factorial).trans (Nat.factorial_le (by omega))
    have hfac : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
      rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
    have h100n_nat : 100 * n ≤ (n - 2).factorial := by
      calc 100 * n ≤ 720 * (n - 2) := by omega
        _ ≤ (n - 3).factorial * (n - 2) := Nat.mul_le_mul_right _ h3
        _ = (n - 2).factorial := by rw [hfac, mul_comm]
    have h500_nat : 500 * (n - 11).factorial ≤ (n - 2).factorial := by
      calc 500 * (n - 11).factorial
          ≤ (n - 2) * (n - 3).factorial :=
            Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
        _ = (n - 2).factorial := hfac.symm
    have h100n_R : (100 : ℝ) * (n : ℝ) ≤ ((n - 2).factorial : ℝ) := by exact_mod_cast h100n_nat
    have h500_R : (500 : ℝ) * ((n - 11).factorial : ℝ) ≤ ((n - 2).factorial : ℝ) := by
      exact_mod_cast h500_nat
    have hF2_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    linarith
  have hlt_Nk : (#ℱ' : ℝ) < (#(hittingPermFamily n (HFamily n k)) : ℝ) := by
    have hcard_R : (#ℱ' : ℝ) = (#ℱ'_Δ : ℝ) + (#ℱ'_γ : ℝ) := by exact_mod_cast hcard_split
    have hU₀_mul : (#U₀ : ℝ) * (0.1353 * ((n - 2).factorial : ℝ)) ≤
        (#U₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg _)
    have hR_extra : (#(∅ : Finset (Equiv.Perm (Fin n))) : ℝ) = 0 := by simp
    change (#(hittingPermFamily n (HFamily n k)) : ℝ) - (#ℱ'_Δ : ℝ) ≥
      (#(permWithAvoid n {(z, z)} (U_full ∪ diagInterval n t n)) : ℝ) -
        (#(permWithAvoid n {(z, z)} (diagInterval n k n)) : ℝ) +
        (#U₀ : ℝ) * (((n - 2).factorial : ℝ) / (Real.exp 1) ^ 2 -
          2 * ((n - 3).factorial : ℝ) / (Real.exp 1) ^ 2) - (#R₁ : ℝ) -
        (#(∅ : Finset (Equiv.Perm (Fin n))) : ℝ) at hdd
    rw [hU_avoid, hk_avoid, hR_extra] at hdd
    linarith
  have hlt_nat : #ℱ' < #(hittingPermFamily n (HFamily n k)) := Nat.cast_lt.mp hlt_Nk
  rw [card_eFamily]
  omega

/-- Literal counterexample refuting the `q₂ ≤ 0.75 * n` bound claimed in `diversity.tex:499` for
every `n ≥ 100` (with `k = (n + 3) / 4` and `t = n`, inside Case 3 `n ≤ 10000 * k^2`, `t ≤ 4k`). -/
theorem q2_literal_bound_counterexample {n : ℕ} (hn : 100 ≤ n) :
    let k := (n + 3) / 4;
    let t := n;
    n ≤ 10000 * k ^ 2 ∧ 2 ≤ k ∧ k ≤ n - 3 ∧ k < t ∧ t ≤ 4 * k ∧ t ≤ n ∧
      (0.75 : ℝ) * (n : ℝ) < (Nat.ceil (1.1 * ((t : ℝ) - k)) : ℝ) := by
  intro k t
  have hk_ge : 25 ≤ k := by dsimp [k]; omega
  have h4k_le : 4 * k ≤ n + 3 := by dsimp [k]; omega
  have ht_le_4k : t ≤ 4 * k := by dsimp [t, k]; omega
  have hk_lt_t : k < t := by dsimp [t, k]; omega
  have hkn_sq : n ≤ 10000 * k ^ 2 := by nlinarith
  have hk_le_n3 : k ≤ n - 3 := by dsimp [k]; omega
  refine ⟨hkn_sq, by omega, hk_le_n3, hk_lt_t, ht_le_4k, le_rfl, ?_⟩
  have hn_real : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4k_R : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast h4k_le
  have hk_R : (k : ℝ) ≤ (n : ℝ) / 4 + 3 / 4 := by linarith
  have hlt : (0.75 : ℝ) * (n : ℝ) < 1.1 * ((t : ℝ) - k) := by
    change (0.75 : ℝ) * (n : ℝ) < 1.1 * ((n : ℝ) - k)
    linarith
  exact hlt.trans_le (Nat.le_ceil _)

end CaseThreeGe35

end Papers.arxiv_2602_11796
