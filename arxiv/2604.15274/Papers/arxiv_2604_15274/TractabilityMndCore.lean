module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityMndPreorder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completeness and Exact Decision Equivalence for `mndSolvePadded` (`arXiv:2604.15274`)

This module proves completeness of `mndCheckPreorder` relative to
`PreorderILPSolution G' p k (k + 1)` and combines it with **Claim 27**
(`claim_proper_preorder_colorings`), repaired **Claim 28** (`claim_ilp_correctness`),
`mndReduceVerts_spec`, and `mndCheckPreorder_sound` to establish `mndSolvePadded_eq_true_iff` under
standard Lean axioms (zero megatheorems).

The polynomial-time certificates and `FPT(mnd)` theorem (**Theorem 23**) live in `TractabilityMnd`.

## Main results

* `Papers.«arxiv-2604.15274».mndCheckPreorder_complete`: completeness of `mndCheckPreorder`.
* `Papers.«arxiv-2604.15274».mndSolvePadded_eq_true_iff`: exact decision equivalence in the
  zero-truncation regime `P ≥ 2 ^ (10 * (m + 1) ^ 2 + 10)`.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib Turing.MultiTapeTM

/-! ### 1. Completeness of `mndCheckPreorder` -/

private theorem list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1), ih hnd.2]

private theorem filter_getD_len_eq_fin_sum (t : ℕ) (l : List (List Bool)) :
    (l.filter fun ch ↦ ch.getD t false).length =
    ∑ i : Fin l.length, if l[i.1].getD t false = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    dsimp only [List.length_cons]
    rw [List.filter_cons, Fin.sum_univ_succ]
    have htail : (∑ i : Fin xs.length,
        if (a :: xs)[i.succ.1].getD t false = true then 1 else 0) =
        (xs.filter fun ch ↦ ch.getD t false).length := ih.symm
    rw [htail]
    change (if a.getD t false = true then a :: xs.filter fun ch ↦ ch.getD t false
      else xs.filter fun ch ↦ ch.getD t false).length =
      (if a.getD t false = true then 1 else 0) + (xs.filter fun ch ↦ ch.getD t false).length
    by_cases h : a.getD t false = true
    · simp only [h, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; omega

private theorem range_map_sum_eq_fin_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

theorem mndCheckPreorder_complete {G : MixedGraphInstance} {V : List ℕ}
    (hnd : V.Nodup) {k B P ℓ : ℕ} {ps : List (ℕ × ℕ)}
    (hℓ_ge : 2 ≤ ℓ) (hℓ_le : ℓ ≤ 2 * (mndTypeReps G V).length)
    (hps_len : ps.length = (mndTypeReps G V).length)
    (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ)
    (hk_lt : k < 2 ^ B) (hV_lt : V.length < 2 ^ B)
    (hP : 2 ^ (10 * ((mndTypeReps G V).length + 1) ^ 2 + 10) ≤ P)
    (sol : PreorderILPSolution (mndSubgraph G V).toMixedGraph
      (preorderOfList G V ℓ ps hps_len hps_ord) k (k + 1)) :
    mndCheckPreorder (mndSubgraph G V) (mndTypeReps G V)
      (mndTypeSizes G V (mndTypeReps G V)) k B P ℓ ps = true := by
  classical
  set G' := mndSubgraph G V
  set reps := mndTypeReps G V
  set sizes := mndTypeSizes G V reps
  set m := reps.length
  let eT := mndTypeEquiv G V
  let p := preorderOfList G V ℓ ps hps_len hps_ord
  let cV (j : Fin ℓ) : ℕ := sol.cVar j
  let xV (F : Finset (Quotient G'.toMixedGraph.mixedTypeSetoid)) (i : Fin (ℓ - 1)) : ℕ :=
    sol.xVar F i
  have hcV_lt : ∀ j : Fin ℓ, cV j < k + 1 := fun j ↦ sol.cVar_lt j
  have hcV_mono : ∀ (i : ℕ) (hi : i + 1 < ℓ), cV ⟨i, by omega⟩ + 1 ≤ cV ⟨i + 1, hi⟩ :=
    fun i hi ↦ sol.cVar_strictMono i hi
  have hxV_cap : ∀ i : Fin (ℓ - 1),
      (∑ S ∈ allTypeSubsets G'.toMixedGraph, xV S i) ≤
        cV ⟨i.1 + 1, by omega⟩ - cV ⟨i.1, by omega⟩ := fun i ↦ sol.interval_cap i
  have hxV_edge : ∀ (i : Fin (ℓ - 1)) (S : Finset (Quotient G'.toMixedGraph.mixedTypeSetoid)),
      (∃ C₁ ∈ S, ∃ C₂ ∈ S, G'.toMixedGraph.TypeEdge C₁ C₂) → xV S i = 0 :=
    fun i S h ↦ sol.edge_zero i S h
  have hxV_lower : ∀ C : Quotient G'.toMixedGraph.mixedTypeSetoid,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) ↦ i.1 < (p.low C).1),
        ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i = 0 := fun C ↦
    (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦
      Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; rfl) fun _ _ ↦ rfl).trans
      (sol.lower_zero C)
  have hxV_upper : ∀ C : Quotient G'.toMixedGraph.mixedTypeSetoid,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) ↦ (p.high C).1 ≤ i.1),
        ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i = 0 := fun C ↦
    (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦
      Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; rfl) fun _ _ ↦ rfl).trans
      (sol.upper_zero C)
  have hxV_clique : ∀ C : Quotient G'.toMixedGraph.mixedTypeSetoid,
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (ℓ - 1) ↦ (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1),
        ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i =
      (typeClassFinset G'.toMixedGraph C).card := fun C ↦
    (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦
      Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; rfl) fun _ _ ↦ rfl).trans
      (sol.clique_size C)
  have hP_sub : 2 ^ m ≤ P :=
    (Nat.pow_le_pow_right (by decide) (by nlinarith)).trans hP
  have hbits := mndBitstrings_complete hP_sub
  set allSubs := mndBitstrings m P
  set validPerInt := (List.range (ℓ - 1)).map fun i ↦
    allSubs.filter fun S ↦ mndValidSubsetBool G' reps ps i S
  have hallSubs_len : allSubs.length ≤ 2 ^ m := mndBitstrings_length_le m P
  have hvg_eq : ∀ i < ℓ - 1, validPerInt.getD i [] =
      allSubs.filter fun S ↦ mndValidSubsetBool G' reps ps i S := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [validPerInt, hi]),
      Option.getD_some]
    simp only [validPerInt, List.getElem_map, List.getElem_range]
  have hP_modes : (2 ^ m + 1) ^ validPerInt.length ≤ P := by
    have hvl : validPerInt.length ≤ 2 * m := by simp [validPerInt]; omega
    calc (2 ^ m + 1) ^ validPerInt.length
        ≤ (2 ^ (m + 1)) ^ (2 * m) :=
          (Nat.pow_le_pow_left
            (by rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega) _).trans
            (Nat.pow_le_pow_right Nat.one_le_two_pow hvl)
      _ = 2 ^ ((m + 1) * (2 * m)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (10 * (m + 1) ^ 2 + 10) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ P := hP
  have hmodes := mndModes_complete (M := 2 ^ m) (validPerInt := validPerInt)
    (fun cs hcs ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcs
      exact (List.length_filter_le _ _).trans hallSubs_len) hP_modes
  have hk_ge : ¬ k < ℓ - 1 := by
    have hstep : ∀ d, ∀ (i : ℕ) (hi : i + d < ℓ),
        cV ⟨i, by omega⟩ + d ≤ cV ⟨i + d, hi⟩ := by
      intro d; induction d with
      | zero => intro i _; simp
      | succ d ih =>
        intro i hi
        have h1 := ih i (by omega)
        have h2 := hcV_mono (i + d) hi
        have heq : (⟨i + (d + 1), hi⟩ : Fin ℓ) = ⟨i + d + 1, by omega⟩ :=
          Fin.ext (Nat.add_assoc i d 1).symm
        rw [heq]; omega
    have hlast := hstep (ℓ - 1) 0 (by omega)
    have hlt := hcV_lt ⟨0 + (ℓ - 1), by omega⟩
    omega
  rw [mndCheckPreorder_eq_of_le _ _ _ _ _ _ _ _ (by omega)]
  simp only [List.any_eq_true]
  let pickMode (i : ℕ) : List Bool :=
    if hi : i < ℓ - 1 then
      ((validPerInt.getD i []).find? fun S ↦
        decide (0 < xV (mndToFinset G V S) ⟨i, hi⟩)).getD []
    else []
  let mode : List (List Bool) := (List.range (ℓ - 1)).map pickMode
  have hmode_getD : ∀ i < ℓ - 1, mode.getD i [] = pickMode i := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mode, hi]), Option.getD_some]
    simp only [mode, List.getElem_map, List.getElem_range]
  have hmode_mem : mode ∈ mndModes validPerInt P := by
    rw [hmodes]
    refine ⟨by simp [mode, validPerInt], fun i hi ↦ ?_⟩
    have hi' : i < ℓ - 1 := by simpa [validPerInt] using hi
    have hvg : validPerInt[i] = validPerInt.getD i [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hvg]
    simp only [mode, List.getElem_map, List.getElem_range, pickMode, hi', ↓reduceDIte]
    cases hf : (validPerInt.getD i []).find? (fun S ↦
        decide (0 < xV (mndToFinset G V S) ⟨i, hi'⟩)) with
    | none => exact Or.inl rfl
    | some S => exact Or.inr (List.mem_of_find?_eq_some hf)
  have hpick_spec : ∀ (i : ℕ) (hi : i < ℓ - 1),
      (pickMode i = [] ∧ ∀ S ∈ validPerInt.getD i [], xV (mndToFinset G V S) ⟨i, hi⟩ = 0) ∨
      (pickMode i ∈ validPerInt.getD i [] ∧
        0 < xV (mndToFinset G V (pickMode i)) ⟨i, hi⟩ ∧ (pickMode i).length = m) := by
    intro i hi
    simp only [pickMode, hi, ↓reduceDIte]
    cases hf : (validPerInt.getD i []).find? (fun S ↦
        decide (0 < xV (mndToFinset G V S) ⟨i, hi⟩)) with
    | none =>
      left; refine ⟨rfl, fun S hS ↦ ?_⟩
      have := List.find?_eq_none.mp hf S hS
      simp only [decide_eq_true_eq, not_lt, Nat.le_zero] at this
      exact this
    | some S =>
      right
      have hS_in := List.mem_of_find?_eq_some hf
      have hpos : 0 < xV (mndToFinset G V S) ⟨i, hi⟩ :=
        of_decide_eq_true
          (List.find?_some (p := fun S ↦ decide (0 < xV (mndToFinset G V S) ⟨i, hi⟩)) hf)
      exact ⟨hS_in, hpos, (hbits S).mp (List.mem_of_mem_filter (hvg_eq i hi ▸ hS_in))⟩
  have hpos_valid : ∀ (i : Fin (ℓ - 1)) (F : Finset (Quotient G'.toMixedGraph.mixedTypeSetoid)),
      F.Nonempty → 0 < xV F i → mndOfFinset G V F ∈ validPerInt.getD i.1 [] := by
    intro i F hFne hpos
    rw [hvg_eq i.1 i.2, List.mem_filter]
    refine ⟨(hbits _).mpr (mndOfFinset_length G V F),
      (mndValidSubsetBool_iff hps_len hps_ord i.1 (mndOfFinset_length G V F)).mpr
        ⟨by rwa [mndToFinset_ofFinset], fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hte ↦ ?_⟩⟩
    · rw [mndToFinset_ofFinset] at hC
      constructor
      · by_contra hlt; push Not at hlt
        have hz := hxV_lower C
        have h1 : xV F i ≤
            ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i :=
          Finset.single_le_sum (f := fun S ↦ xV S i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨mem_allTypeSubsets _ F, hC⟩)
        have h2 : (∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ - 1) ↦ j.1 < (p.low C).1),
              ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S j :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S j)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        omega
      · by_contra hge; push Not at hge
        have hz := hxV_upper C
        have h1 : xV F i ≤
            ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i :=
          Finset.single_le_sum (f := fun S ↦ xV S i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨mem_allTypeSubsets _ F, hC⟩)
        have h2 : (∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S i) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ - 1) ↦ (p.high C).1 ≤ j.1),
              ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S j :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ S ∈ (allTypeSubsets G'.toMixedGraph).filter (fun S ↦ C ∈ S), xV S j)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
        omega
    · rw [mndToFinset_ofFinset] at hC₁ hC₂
      have hz := hxV_edge i F ⟨C₁, hC₁, C₂, hC₂, hte⟩
      omega
  let xShifted (i : ℕ) (S : List Bool) : ℕ :=
    if hi : i < ℓ - 1 then
      xV (mndToFinset G V S) ⟨i, hi⟩ - if pickMode i = S then 1 else 0
    else 0
  have hnd_v : ∀ i < ℓ - 1, (validPerInt.getD i []).Nodup := fun i hi ↦ by
    rw [hvg_eq i hi]; exact (mndBitstrings_nodup m P).filter _
  have hint_cap_shifted : ∀ i : Fin (ℓ - 1),
      1 + (if (mode.getD i.1 []).isEmpty then 0
        else ((validPerInt.getD i.1 []).map fun S ↦ xShifted i.1 S).sum) ≤
      cV ⟨i.1 + 1, by omega⟩ - cV ⟨i.1, by omega⟩ := by
    intro i
    rw [hmode_getD i.1 i.2]
    rcases hpick_spec i.1 i.2 with ⟨hemp, _⟩ | ⟨hmem_p, hpos_p, hlen_p⟩
    · simp only [hemp, List.isEmpty_nil, ↓reduceIte, add_zero]
      have := hcV_mono i.1 (by omega); omega
    · have hne_p : (pickMode i.1).isEmpty = false := by
        cases h : pickMode i.1 with
        | nil =>
          have hm_pos : 0 < m := by
            have := Nat.lt_of_lt_of_le (show 0 < 2 by decide) hℓ_ge; omega
          simp [h] at hlen_p; omega
        | cons _ _ => rfl
      simp only [hne_p, Bool.false_eq_true, ↓reduceIte]
      have hsum_le : 1 + ((validPerInt.getD i.1 []).map fun S ↦ xShifted i.1 S).sum ≤
          ∑ F ∈ allTypeSubsets G'.toMixedGraph, xV F i := by
        have h1 : ((validPerInt.getD i.1 []).map fun S ↦ xShifted i.1 S).sum =
            ∑ S ∈ (validPerInt.getD i.1 []).toFinset, xShifted i.1 S :=
          list_map_sum_eq_toFinset_sum _ (hnd_v i.1 i.2) _
        rw [h1]
        have hadd1 : 1 + ∑ S ∈ (validPerInt.getD i.1 []).toFinset, xShifted i.1 S =
            ∑ S ∈ (validPerInt.getD i.1 []).toFinset, xV (mndToFinset G V S) i := by
          rw [← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem_p),
            ← Finset.add_sum_erase _ (fun S ↦ xV (mndToFinset G V S) i)
              (List.mem_toFinset.mpr hmem_p)]
          have hrest : ∑ S ∈ (validPerInt.getD i.1 []).toFinset.erase (pickMode i.1),
              xShifted i.1 S =
              ∑ S ∈ (validPerInt.getD i.1 []).toFinset.erase (pickMode i.1),
                xV (mndToFinset G V S) i := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hne : pickMode i.1 ≠ S := (Finset.ne_of_mem_erase hS).symm
            simp [xShifted, i.2, hne]
          rw [hrest]
          simp only [xShifted, i.2, ↓reduceDIte, ↓reduceIte, Fin.eta]
          have hpos' : 0 < xV (mndToFinset G V (pickMode i.1)) i := hpos_p
          omega
        rw [hadd1]
        have hinj : Set.InjOn (mndToFinset G V) (validPerInt.getD i.1 []).toFinset := by
          intro S₁ h1 S₂ h2 heq
          have hl1 := (hbits S₁).mp
            (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp h1))
          have hl2 := (hbits S₂).mp
            (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp h2))
          rw [← mndOfFinset_toFinset G V hl1, ← mndOfFinset_toFinset G V hl2, heq]
        rw [← Finset.sum_image (f := fun F ↦ xV F i) hinj]
        exact Finset.sum_le_sum_of_subset fun F _ ↦ mem_allTypeSubsets _ F
      exact hsum_le.trans (hxV_cap i)
  set used := (List.range m).map fun t ↦ (mode.filter fun ch ↦ ch.getD t false).length
  have htype_eq : ∀ t : Fin m,
      used.getD t.1 0 + ((List.range (ℓ - 1)).map fun i ↦
        if (mode.getD i []).isEmpty then 0
        else ((validPerInt.getD i []).map fun S ↦
          if S.getD t.1 false then xShifted i S else 0).sum).sum =
      sizes.getD t.1 0 := by
    intro t
    have hsz_eq : sizes.getD t.1 0 = (typeClassFinset G'.toMixedGraph (eT t)).card := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [sizes, length_mndTypeSizes]; exact t.2),
        Option.getD_some]
      exact mndTypeSizes_getElem hnd t
    rw [hsz_eq, ← hxV_clique (eT t)]
    have hall_i : (∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ - 1) ↦
          (p.low (eT t)).1 ≤ i.1 ∧ i.1 < (p.high (eT t)).1),
        ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F), xV F i) =
        ∑ i : Fin (ℓ - 1),
          ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F), xV F i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hni
      rcases hni with hlt | hge
      · have hz := hxV_lower (eT t)
        have hle : (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F),
            xV F i) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ - 1) ↦ j.1 < (p.low (eT t)).1),
              ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F), xV F j :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F),
              xV F j)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        omega
      · have hz := hxV_upper (eT t)
        have hle : (∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F),
            xV F i) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ - 1) ↦ (p.high (eT t)).1 ≤ j.1),
              ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F), xV F j :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ F ∈ (allTypeSubsets G'.toMixedGraph).filter (fun F ↦ eT t ∈ F),
              xV F j)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
        omega
    rw [hall_i]
    have hu_get : used.getD t.1 0 = ∑ i : Fin (ℓ - 1),
        if (pickMode i.1).getD t.1 false = true then 1 else 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [used, t.2]),
        Option.getD_some]
      simp only [used, List.getElem_map, List.getElem_range]
      rw [filter_getD_len_eq_fin_sum t.1 mode]
      refine Finset.sum_bij (fun j _ ↦ (⟨j.1, by simpa [mode] using j.2⟩ : Fin (ℓ - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (ℓ - 1) → ℕ) h))
        (fun i _ ↦ ⟨⟨i.1, by simp [mode, i.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ ↦ by
          simp [mode]
    rw [hu_get]
    have hlist_sum : ((List.range (ℓ - 1)).map fun i ↦
          if (mode.getD i []).isEmpty then 0
          else ((validPerInt.getD i []).map fun S ↦
            if S.getD t.1 false then xShifted i S else 0).sum).sum =
        ∑ i : Fin (ℓ - 1),
          if (mode.getD i.1 []).isEmpty then 0
          else ((validPerInt.getD i.1 []).map fun S ↦
            if S.getD t.1 false then xShifted i.1 S else 0).sum :=
      range_map_sum_eq_fin_sum (ℓ - 1) _
    rw [hlist_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmode_getD i.1 i.2]
    rcases hpick_spec i.1 i.2 with ⟨hemp, hall0⟩ | ⟨hmem_p, hpos_p, hlen_p⟩
    · simp only [hemp, List.getD_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, add_zero]
      symm; apply Finset.sum_eq_zero; intro F hF
      by_contra hnz
      have hpos : 0 < xV F i := Nat.pos_of_ne_zero hnz
      have hFne : F.Nonempty := ⟨eT t, (Finset.mem_filter.mp hF).2⟩
      have hmem := hpos_valid i F hFne hpos
      have hz := hall0 (mndOfFinset G V F) hmem
      rw [mndToFinset_ofFinset, Fin.eta] at hz; omega
    · have hne_p : (pickMode i.1).isEmpty = false := by
        cases h : pickMode i.1 with
        | nil =>
          have hm_pos : 0 < m := by
            have := Nat.lt_of_lt_of_le (show 0 < 2 by decide) hℓ_ge; omega
          simp [h] at hlen_p; omega
        | cons _ _ => rfl
      simp only [hne_p, Bool.false_eq_true, ↓reduceIte]
      have h1 : ((validPerInt.getD i.1 []).map fun S ↦
          if S.getD t.1 false then xShifted i.1 S else 0).sum =
          ∑ S ∈ (validPerInt.getD i.1 []).toFinset,
            if S.getD t.1 false then xShifted i.1 S else 0 :=
        list_map_sum_eq_toFinset_sum _ (hnd_v i.1 i.2) _
      rw [h1]
      have hadd1 : (if (pickMode i.1).getD t.1 false = true then 1 else 0) +
          (∑ S ∈ (validPerInt.getD i.1 []).toFinset,
            if S.getD t.1 false then xShifted i.1 S else 0) =
          ∑ S ∈ (validPerInt.getD i.1 []).toFinset,
            if S.getD t.1 false then xV (mndToFinset G V S) i else 0 := by
        rw [← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem_p),
          ← Finset.add_sum_erase _ (fun S ↦ if S.getD t.1 false then xV (mndToFinset G V S) i
            else 0) (List.mem_toFinset.mpr hmem_p)]
        have hrest : ∑ S ∈ (validPerInt.getD i.1 []).toFinset.erase (pickMode i.1),
            (if S.getD t.1 false then xShifted i.1 S else 0) =
            ∑ S ∈ (validPerInt.getD i.1 []).toFinset.erase (pickMode i.1),
              (if S.getD t.1 false then xV (mndToFinset G V S) i else 0) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hne : pickMode i.1 ≠ S := (Finset.ne_of_mem_erase hS).symm
          simp [xShifted, i.2, hne]
        rw [hrest]
        have hpos' : 0 < xV (mndToFinset G V (pickMode i.1)) i := hpos_p
        cases (pickMode i.1).getD t.1 false <;> simp [xShifted, i.2]; omega
      rw [hadd1]
      refine Finset.sum_bij_ne_zero (fun S _ _ ↦ mndToFinset G V S) ?_ ?_ ?_ ?_
      · intro S hS hnz
        refine Finset.mem_filter.mpr ⟨mem_allTypeSubsets _ _, ?_⟩
        have hSt : S.getD t.1 false = true := by
          by_contra hnf
          rw [Bool.eq_false_iff.mpr hnf] at hnz
          exact hnz rfl
        have hSl := (hbits S).mp
          (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp hS))
        exact (mndOfFinset_getD G V (mndToFinset G V S) t).mp
          (by rw [mndOfFinset_toFinset G V hSl]; exact hSt)
      · intro S₁ h1 _ S₂ h2 _ heq
        have hl1 := (hbits S₁).mp
          (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp h1))
        have hl2 := (hbits S₂).mp
          (List.mem_of_mem_filter (hvg_eq i.1 i.2 ▸ List.mem_toFinset.mp h2))
        rw [← mndOfFinset_toFinset G V hl1, ← mndOfFinset_toFinset G V hl2, heq]
      · intro F hF hnz
        have hpos : 0 < xV F i := Nat.pos_of_ne_zero hnz
        have htF : eT t ∈ F := (Finset.mem_filter.mp hF).2
        have hmem := hpos_valid i F ⟨eT t, htF⟩ hpos
        have hgd : (mndOfFinset G V F).getD t.1 false = true :=
          (mndOfFinset_getD G V F t).mpr htF
        refine ⟨mndOfFinset G V F, List.mem_toFinset.mpr hmem, ?_, mndToFinset_ofFinset G V F⟩
        simp only [hgd, ↓reduceIte, mndToFinset_ofFinset G V F]
        exact hnz
      · intro S _ hnz
        have hSt : S.getD t.1 false = true := by
          by_contra hnf
          rw [Bool.eq_false_iff.mpr hnf] at hnz
          exact hnz rfl
        simp only [hSt, ↓reduceIte]
  refine ⟨mode, hmode_mem, ?_⟩
  have hused_ok : ((List.range m).all fun t ↦ decide (used.getD t 0 ≤ sizes.getD t 0)) = true := by
    rw [List.all_eq_true]
    intro t ht
    have htm : t < m := List.mem_range.mp ht
    have h := htype_eq ⟨t, htm⟩
    dsimp only at h
    exact decide_eq_true (by omega)
  change (if ((List.range m).all fun t ↦ decide (used.getD t 0 ≤ sizes.getD t 0)) then
    bitCarrySolve (((List.range (ℓ - 1)).flatMap fun i ↦
      if (mode.getD i []).isEmpty then []
      else (validPerInt.getD i []).map fun S ↦ S ++ [true]) ++
      [List.replicate m false ++ [true]])
      (((List.range m).map fun t ↦ sizes.getD t 0 - used.getD t 0) ++ [k - (ℓ - 1)]) B P
    else false) = true
  simp only [hused_ok, ↓reduceIte]
  set rhs := ((List.range m).map fun t ↦ sizes.getD t 0 - used.getD t 0) ++ [k - (ℓ - 1)]
  set activeCols := ((List.range (ℓ - 1)).flatMap fun i ↦
    if (mode.getD i []).isEmpty then []
    else (validPerInt.getD i []).map fun S ↦ S ++ [true]) ++
    [List.replicate m false ++ [true]]
  have htot_shifted_le : ((List.range (ℓ - 1)).map fun i ↦
      if (mode.getD i []).isEmpty then 0
      else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum).sum ≤ k - (ℓ - 1) := by
    have htele : ∀ (r : ℕ) (hr : r ≤ ℓ - 1),
        ((List.range r).map fun i ↦
          1 + if (mode.getD i []).isEmpty then 0
            else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum).sum ≤
        cV ⟨r, by omega⟩ - cV ⟨0, by omega⟩ := by
      intro r hr; induction r with
      | zero => simp
      | succ r ihr =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have h1 := ihr (by omega)
        have h2 := hint_cap_shifted ⟨r, hr⟩
        dsimp only at h2
        have hmono : cV ⟨0, by omega⟩ ≤ cV ⟨r, by omega⟩ := by
          have hstep : ∀ (d : ℕ) (hd : d ≤ r), cV ⟨0, by omega⟩ ≤ cV ⟨d, by omega⟩ := by
            intro d hd; induction d with
            | zero => exact le_rfl
            | succ d ihd =>
              have := hcV_mono d (by omega)
              have := ihd (by omega)
              omega
          exact hstep r le_rfl
        have hmono2 := hcV_mono r (by omega)
        omega
    have h1 := htele (ℓ - 1) le_rfl
    have h2 := hcV_lt ⟨ℓ - 1, by omega⟩
    have hsplit : ∀ l : List ℕ,
        (l.map fun i ↦ 1 + if (mode.getD i []).isEmpty then 0
          else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum).sum =
        l.length + (l.map fun i ↦ if (mode.getD i []).isEmpty then 0
          else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsplit, List.length_range] at h1
    omega
  let yActive : List ℕ := (List.range (ℓ - 1)).flatMap fun i ↦
    if (mode.getD i []).isEmpty then []
    else (validPerInt.getD i []).map fun S ↦ xShifted i S
  let slack := (k - (ℓ - 1)) - yActive.sum
  let y : List ℕ := yActive ++ [slack]
  have hyActive_sum : yActive.sum = ((List.range (ℓ - 1)).map fun i ↦
      if (mode.getD i []).isEmpty then 0
      else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum).sum := by
    unfold yActive
    have hgen : ∀ l : List ℕ,
        (l.flatMap fun i ↦ if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ xShifted i S).sum =
        (l.map fun i ↦ if (mode.getD i []).isEmpty then 0
          else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons a xs ih =>
        simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
        split_ifs <;> simp
    exact hgen _
  have hcol_len : ∀ col ∈ activeCols, col.length = rhs.length := by
    intro col hcol
    have hrhs_len : rhs.length = m + 1 := by simp [rhs]
    rw [hrhs_len]
    rcases List.mem_append.mp hcol with h1 | h2
    · obtain ⟨i, hi, h1'⟩ := List.mem_flatMap.mp h1
      split_ifs at h1' with he
      · exact nomatch h1'
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h1'
        rw [hvg_eq i (List.mem_range.mp hi)] at hS
        simp [(hbits S).mp (List.mem_of_mem_filter hS)]
    · rw [List.mem_singleton.mp h2]; simp
  have hcol_cnt : activeCols.length ≤ 2 * m * 2 ^ m + 1 := by
    have h1 : ((List.range (ℓ - 1)).flatMap fun i ↦
        if (mode.getD i []).isEmpty then []
        else (validPerInt.getD i []).map fun S ↦ S ++ [true]).length ≤ (ℓ - 1) * 2 ^ m := by
      rw [List.length_flatMap]
      have hsum : ∀ l : List ℕ,
          (l.map fun i ↦ (if (mode.getD i []).isEmpty then []
            else (validPerInt.getD i []).map fun S ↦ S ++ [true]).length).sum ≤
          l.length * 2 ^ m := by
        intro l; induction l with
        | nil => simp
        | cons a xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hlen_a : (if (mode.getD a []).isEmpty then ([] : List (List Bool))
              else (validPerInt.getD a []).map fun S ↦ S ++ [true]).length ≤ 2 ^ m := by
            split_ifs
            · exact Nat.zero_le _
            · rw [List.length_map]
              by_cases ha : a < ℓ - 1
              · rw [hvg_eq a ha]; exact (List.length_filter_le _ _).trans hallSubs_len
              · rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by simp [validPerInt]; omega)]
                exact Nat.zero_le _
          nlinarith
      exact (hsum _).trans (by rw [List.length_range])
    simp only [activeCols, List.length_append, List.length_singleton]
    have : (ℓ - 1) * 2 ^ m ≤ 2 * m * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hP_dp : (2 * activeCols.length + 1) ^ rhs.length ≤ P := by
    have hrhs_len : rhs.length = m + 1 := by simp [rhs]
    rw [hrhs_len]
    have hbase : 2 * activeCols.length + 1 ≤ 2 ^ (2 * m + 3) := by
      have h1 : 2 * (2 * m * 2 ^ m + 1) + 1 = 4 * m * 2 ^ m + 3 := by ring
      have h2 : 4 * m * 2 ^ m ≤ 2 ^ (m + 2) * 2 ^ m := by
        have : 4 * m ≤ 2 ^ (m + 2) := by
          have := Nat.lt_two_pow_self (n := m); rw [pow_succ', pow_succ']; omega
        exact Nat.mul_le_mul_right _ this
      have h3 : 2 ^ (m + 2) * 2 ^ m = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
      have h4 : 3 ≤ 2 ^ (2 * m + 2) := by
        have := Nat.one_le_two_pow (n := 2 * m); rw [pow_succ', pow_succ']; omega
      rw [pow_succ' 2 (2 * m + 2)]; omega
    calc (2 * activeCols.length + 1) ^ (m + 1)
        ≤ (2 ^ (2 * m + 3)) ^ (m + 1) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((2 * m + 3) * (m + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (10 * (m + 1) ^ 2 + 10) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ P := hP
  have hrhs_lt : ∀ b ∈ rhs, b < 2 ^ B := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
      have htm : t < m := List.mem_range.mp ht
      have hsz_le : sizes.getD t 0 ≤ V.length := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [sizes, length_mndTypeSizes]; exact htm),
          Option.getD_some]
        simp only [sizes, getElem_mndTypeSizes]
        exact List.length_filter_le _ _
      omega
    · rw [List.mem_singleton.mp h2]; omega
  rw [bitCarrySolve_eq_true_iff hcol_len hrhs_lt hP_dp]
  have hlen_pair : yActive.length = ((List.range (ℓ - 1)).flatMap fun i ↦
      if (mode.getD i []).isEmpty then []
      else (validPerInt.getD i []).map fun S ↦ S ++ [true]).length := by
    have hgen : ∀ l : List ℕ,
        (l.flatMap fun i ↦ if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ xShifted i S).length =
        (l.flatMap fun i ↦ if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ S ++ [true]).length := by
      intro l; induction l with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.flatMap_cons, List.length_append, ih]
        split_ifs <;> simp
    exact hgen _
  have hy_len : y.length = activeCols.length := by simp [y, activeCols, hlen_pair]
  have hy_lt : ∀ a ∈ y, a < 2 ^ B := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · have hle : a ≤ yActive.sum := List.le_sum_of_mem h1
      rw [hyActive_sum] at hle; omega
    · rw [List.mem_singleton.mp h2]; dsimp only [slack]; omega
  refine ⟨y, hy_len, hy_lt, fun r hr ↦ ?_⟩
  have hzip_sum : ∀ (cs : List (List Bool)) (ys : List ℕ), cs.length = ys.length →
      ((List.range cs.length).map fun j ↦
        if (cs.getD j []).getD r false then ys.getD j 0 else 0).sum =
      (List.zipWith (fun col v ↦ if col.getD r false then v else 0) cs ys).sum := by
    intro cs; induction cs with
    | nil => intro ys h; cases ys <;> simp at h ⊢
    | cons c rest ih =>
      intro ys h; cases ys with
      | nil => simp at h
      | cons v vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
          List.zipWith_cons_cons, List.sum_cons, List.map_map]
        simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih vs h]
  rw [hzip_sum activeCols y hy_len.symm]
  have hzip_app : ∀ (c1 c2 : List (List Bool)) (y1 y2 : List ℕ), c1.length = y1.length →
      List.zipWith (fun col v ↦ if col.getD r false then v else 0) (c1 ++ c2) (y1 ++ y2) =
      List.zipWith (fun col v ↦ if col.getD r false then v else 0) c1 y1 ++
      List.zipWith (fun col v ↦ if col.getD r false then v else 0) c2 y2 := by
    intro c1; induction c1 with
    | nil => intro _ y1 _ h; cases y1 with | nil => rfl | cons _ _ => simp at h
    | cons a as ih =>
      intro c2 y1 y2 h; cases y1 with
      | nil => simp at h
      | cons b bs =>
        simp only [List.cons_append, List.zipWith_cons_cons, ih c2 bs y2 (by simpa using h)]
  rw [hzip_app _ _ _ _ hlen_pair.symm, List.sum_append]
  have hflat_zip : ∀ l : List ℕ, (∀ i ∈ l, i < ℓ - 1) →
      (List.zipWith (fun col v ↦ if col.getD r false then v else 0)
        (l.flatMap fun i ↦ if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ S ++ [true])
        (l.flatMap fun i ↦ if (mode.getD i []).isEmpty then []
          else (validPerInt.getD i []).map fun S ↦ xShifted i S)).sum =
      (l.map fun i ↦ if (mode.getD i []).isEmpty then 0
        else ((validPerInt.getD i []).map fun S ↦
          if (S ++ [true]).getD r false then xShifted i S else 0).sum).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a xs ih =>
      intro hlt
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      have hlen_a : (if (mode.getD a []).isEmpty then ([] : List (List Bool))
          else (validPerInt.getD a []).map fun S ↦ S ++ [true]).length =
          (if (mode.getD a []).isEmpty then ([] : List ℕ)
          else (validPerInt.getD a []).map fun S ↦ xShifted a S).length := by
        split_ifs <;> simp
      rw [hzip_app _ _ _ _ hlen_a, List.sum_append,
        ih fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu)]
      congr 1
      split_ifs
      · rfl
      · have hzw : ∀ bs : List (List Bool),
            List.zipWith (fun col v ↦ if col.getD r false then v else 0)
              (bs.map fun S ↦ S ++ [true]) (bs.map fun S ↦ xShifted a S) =
            bs.map fun S ↦ if (S ++ [true]).getD r false then xShifted a S else 0 := by
          intro bs; induction bs with
          | nil => rfl
          | cons S ss ihb => simp only [List.map_cons, List.zipWith_cons_cons, ihb]
        rw [hzw]
  rw [hflat_zip (List.range (ℓ - 1)) fun i hi ↦ List.mem_range.mp hi]
  have hr_lt : r < m + 1 := by simpa [rhs] using hr
  by_cases hrm : r < m
  · have hlast0 : (List.zipWith (fun col v ↦ if col.getD r false then v else 0)
        [List.replicate m false ++ [true]] [slack]).sum = 0 := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
        add_zero]
      have hbit : (List.replicate m false ++ [true]).getD r false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hrm]),
          List.getElem?_eq_getElem (by simp [hrm]), List.getElem_replicate]; rfl
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    rw [hlast0, add_zero]
    have hrhs_r : rhs[r] = sizes.getD r 0 - used.getD r 0 := by
      dsimp only [rhs]
      rw [List.getElem_append_left (by simp [hrm]), List.getElem_map, List.getElem_range]
    rw [hrhs_r]
    have hmap_eq : ((List.range (ℓ - 1)).map fun i ↦ if (mode.getD i []).isEmpty then 0
        else ((validPerInt.getD i []).map fun S ↦
          if (S ++ [true]).getD r false then xShifted i S else 0).sum) =
        ((List.range (ℓ - 1)).map fun i ↦ if (mode.getD i []).isEmpty then 0
        else ((validPerInt.getD i []).map fun S ↦
          if S.getD r false then xShifted i S else 0).sum) := by
      apply List.map_congr_left
      intro i hi
      have hi_lt : i < ℓ - 1 := List.mem_range.mp hi
      split_ifs
      · rfl
      · congr 1; apply List.map_congr_left
        intro S hS
        have hSl := (hbits S).mp (List.mem_of_mem_filter (hvg_eq i hi_lt ▸ hS))
        have hget : (S ++ [true]).getD r false = S.getD r false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hSl.symm ▸ hrm)]
        rw [hget]
    rw [hmap_eq]
    have ht := htype_eq ⟨r, hrm⟩
    dsimp only at ht
    omega
  · have heq_m : r = m := by omega
    subst heq_m
    have hlast_s : (List.zipWith (fun col v ↦ if col.getD m false then v else 0)
        [List.replicate m false ++ [true]] [slack]).sum = slack := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
        add_zero]
      have hbit : (List.replicate m false ++ [true]).getD m false = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self]; rfl
      simp only [hbit, ↓reduceIte]
    rw [hlast_s]
    have hrhs_m : rhs[m] = k - (ℓ - 1) := by
      dsimp only [rhs]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hrhs_m]
    have hmap_eq : ((List.range (ℓ - 1)).map fun i ↦ if (mode.getD i []).isEmpty then 0
        else ((validPerInt.getD i []).map fun S ↦
          if (S ++ [true]).getD m false then xShifted i S else 0).sum) =
        ((List.range (ℓ - 1)).map fun i ↦ if (mode.getD i []).isEmpty then 0
        else ((validPerInt.getD i []).map fun S ↦ xShifted i S).sum) := by
      apply List.map_congr_left
      intro i hi
      have hi_lt : i < ℓ - 1 := List.mem_range.mp hi
      split_ifs
      · rfl
      · congr 1; apply List.map_congr_left
        intro S hS
        have hSl := (hbits S).mp (List.mem_of_mem_filter (hvg_eq i hi_lt ▸ hS))
        have hget : (S ++ [true]).getD m false = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hSl,
            Nat.sub_self]; rfl
        simp only [hget, ↓reduceIte]
    rw [hmap_eq]
    dsimp only [slack]; rw [hyActive_sum]; omega

/-! ### 2. Full Decision Equivalence `mndSolvePadded_eq_true_iff` -/

private theorem bits_lt_two_pow (m : ℕ) (hm : 0 < m) : m < 2 ^ (encNat m).length := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [encNat_apply]
    by_cases h1 : m = 1
    · subst h1; simp [Nat.bits]
    · have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
      have hih := ih (m / 2) hdiv_lt hdiv_pos
      rw [encNat_apply] at hih
      have hlen : m.bits.length = (m / 2).bits.length + 1 := by
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hk : k ≠ 0 := by omega
          have hdiv : 2 * k / 2 = k := by omega
          rw [hdiv, Nat.bit0_bits k hk]; simp
        · have hdiv : (2 * k + 1) / 2 = k := by omega
          rw [hdiv, Nat.bit1_bits k]; simp
      rw [hlen, pow_succ]
      omega

/-- Exact decision equivalence for `mndSolvePadded` in the zero-truncation regime
`P ≥ 2 ^ (10 * (m + 1) ^ 2 + 10)`
(where `m = (mndTypeReps x.graph (mndReduceVerts x.graph)).length`). -/
theorem mndSolvePadded_eq_true_iff (x : MixedColoringInstance) (P : ℕ)
    (hP : 2 ^ (10 * ((mndTypeReps x.graph (mndReduceVerts x.graph)).length + 1) ^ 2 + 10) ≤ P) :
    x ∈ MixedColoring ↔ mndSolvePadded x P = true := by
  rw [mem_MixedColoring_iff, mndSolvePadded_eq]
  by_cases ha : x.graph.isAcyclicBool = true
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hacyc : x.graph.toMixedGraph.IsAcyclic :=
      (MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mp ha
    set V₀ := x.graph.vertices.dedup
    set k := min (x.graph.vertices.length + 1) x.k
    by_cases hbig : V₀.length ≤ k
    · simp only [decide_eq_true hbig, ↓reduceIte, iff_true]
      have hcard : Fintype.card {v // v ∈ x.graph.vertices} ≤ x.k := by
        have hfs : Fintype.card {v // v ∈ x.graph.vertices} = x.graph.vertices.toFinset.card :=
          Fintype.card_of_subtype x.graph.vertices.toFinset fun _ ↦ List.mem_toFinset
        have hdedup_fs : V₀.toFinset = x.graph.vertices.toFinset := by
          ext v; simp only [List.mem_toFinset, V₀, List.mem_dedup]
        rw [hfs, ← hdedup_fs, List.toFinset_card_of_nodup x.graph.vertices.nodup_dedup]
        exact hbig.trans (Nat.min_le_right _ _)
      exact x.graph.toMixedGraph.colorable_of_isAcyclic_card_le hacyc hcard
    · simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte]
      have hV₀_le : V₀.length ≤ x.graph.vertices.length :=
        List.Sublist.length_le (List.dedup_sublist _)
      have hk_eq : k = x.k := by dsimp only [k] at hbig ⊢; omega
      obtain ⟨hnd', hsub', hclq', hcol', _⟩ := mndReduceVerts_spec x.graph
      set V' := mndReduceVerts x.graph
      by_cases hemp : V'.isEmpty = true
      · simp only [hemp, ↓reduceIte, iff_true]
        have hnil : V' = [] := List.isEmpty_iff.mp hemp
        rw [← hcol' x.k]
        exact ⟨{
          color := fun v ↦ False.elim (by simpa [hnil] using v.2)
          valid_edge := fun {u} _ ↦ False.elim (by simpa [hnil] using u.2)
          valid_arc := fun {u} _ ↦ False.elim (by simpa [hnil] using u.2) }⟩
      · have hne_e : V'.isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hne_e, Bool.false_eq_true, ↓reduceIte]
        set G' := mndSubgraph x.graph V'
        set reps := mndTypeReps x.graph V'
        set sizes := mndTypeSizes x.graph V' reps
        set m := reps.length
        set B := (encNat (x.graph.vertices.length + 1)).length
        have hV'_pos : 0 < V'.length := by
          cases h : V' with | nil => simp [h] at hne_e | cons _ _ => simp
        have hm_pos : 0 < m := by
          obtain ⟨r, hr, _⟩ := (mndTypeReps_inv x.graph V').2.1 V'[0] (List.getElem_mem hV'_pos)
          exact List.length_pos_of_mem hr
        have hV'_le : V'.length ≤ x.graph.vertices.length := by
          have hsub_fs : V'.toFinset ⊆ x.graph.vertices.toFinset := fun v hv ↦
            List.mem_toFinset.mpr (hsub' v (List.mem_toFinset.mp hv))
          have hc := (Finset.card_le_card hsub_fs).trans x.graph.vertices.toFinset_card_le
          rwa [List.toFinset_card_of_nodup hnd'] at hc
        have h2B : x.graph.vertices.length + 1 < 2 ^ B :=
          bits_lt_two_pow (x.graph.vertices.length + 1) (Nat.succ_pos _)
        have hk_lt : k < 2 ^ B := by omega
        have hV'_lt : V'.length < 2 ^ B := by omega
        rw [← hcol' x.k, ← hk_eq]
        simp only [List.any_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq]
        have hP_pre : ∀ ℓ ≤ 2 * m, (ℓ * ℓ) ^ m ≤ P := fun ℓ hℓ ↦ by
          have hbase : ℓ * ℓ ≤ 2 ^ (2 * m + 2) := by
            have h1 : ℓ ≤ 2 ^ (m + 1) := by
              have := Nat.lt_two_pow_self (n := m); rw [pow_succ']; omega
            calc ℓ * ℓ ≤ 2 ^ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul h1 h1
              _ = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
          calc (ℓ * ℓ) ^ m ≤ (2 ^ (2 * m + 2)) ^ m := Nat.pow_le_pow_left hbase m
            _ = 2 ^ ((2 * m + 2) * m) := (pow_mul _ _ _).symm
            _ ≤ 2 ^ (10 * (m + 1) ^ 2 + 10) := Nat.pow_le_pow_right (by decide) (by nlinarith)
            _ ≤ P := hP
        have hprop_iff : ∀ (ℓ : ℕ) (ps : List (ℕ × ℕ)) (hps_len : ps.length = m)
            (hps_ord : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < ℓ),
            mndPreorderProperBool G' reps ps = true ↔
              (preorderOfList x.graph V' ℓ ps hps_len hps_ord).IsProper G'.toMixedGraph := by
          intro ℓ ps hps_len hps_ord
          rw [mndPreorderProperBool_eq_true_iff, TypeEndpointPreorder.isProper_iff]
          have hps_get : ∀ t : Fin m,
              ps.getD t.1 (0, 0) = ps[t.1]'(hps_len.symm ▸ t.2) := fun t ↦ by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hps_len.symm ▸ t.2),
              Option.getD_some]
          constructor
          · intro hall C₁ C₂ hta
            let t₁ := (mndTypeEquiv x.graph V').symm C₁
            let t₂ := (mndTypeEquiv x.graph V').symm C₂
            have hta' : G'.toMixedGraph.TypeArc (mndTypeEquiv x.graph V' t₁)
                (mndTypeEquiv x.graph V' t₂) := by simpa [t₁, t₂] using hta
            have h1 := hall t₁.1 t₁.2 t₂.1 t₂.2 ((mndTypeArcBool_iff x.graph V' t₁ t₂).mpr hta')
            rw [hps_get t₁, hps_get t₂] at h1
            exact Fin.le_def.mpr (by
              rw [preorderOfList_high_val, preorderOfList_low_val]; exact h1)
          · intro hprop t₁ ht₁ t₂ ht₂ ha'
            rw [hps_get ⟨t₁, ht₁⟩, hps_get ⟨t₂, ht₂⟩]
            have hta := (mndTypeArcBool_iff x.graph V' ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩).mp ha'
            have hle := Fin.le_def.mp (hprop _ _ hta)
            simpa [preorderOfList_high_val, preorderOfList_low_val,
              Equiv.symm_apply_apply] using hle
        constructor
        · rintro ⟨c⟩
          obtain ⟨p, hp_le, hp_prop, hp_corr⟩ :=
            (claim_proper_preorder_colorings G'.toMixedGraph k).2 c
          have hmnd_eq : m = G'.toMixedGraph.mixedNeighborhoodDiversity :=
            mndTypeReps_length_eq_mnd x.graph V'
          have hℓ_le : p.numEndpoints ≤ 2 * m := by omega
          have hℓ_ge : 2 ≤ p.numEndpoints := by
            let C₀ := mndTypeEquiv x.graph V' ⟨0, hm_pos⟩
            have h1 := p.low_lt_high C₀
            have h2 := (p.high C₀).2
            omega
          let ps : List (ℕ × ℕ) := (List.range m).map fun t ↦
            if ht : t < m then
              ((p.low (mndTypeEquiv x.graph V' ⟨t, ht⟩)).1,
               (p.high (mndTypeEquiv x.graph V' ⟨t, ht⟩)).1)
            else (0, 0)
          have hps_len : ps.length = m := by simp [ps]
          have hps_ord : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < p.numEndpoints := by
            intro q hq
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
            have htm : t < m := List.mem_range.mp ht
            simp only [htm, ↓reduceDIte]
            exact ⟨p.low_lt_high _, (p.high _).2⟩
          have hps_mem : ps ∈ mndPreorderTuples m p.numEndpoints P :=
            (mndPreorderTuples_complete (hP_pre p.numEndpoints hℓ_le) ps).mpr ⟨hps_len, hps_ord⟩
          have hp_eq : preorderOfList x.graph V' p.numEndpoints ps hps_len hps_ord = p := by
            ext
            · rfl
            · exact heq_of_eq (funext fun C ↦ Fin.ext (by
                have hlt : ((mndTypeEquiv x.graph V').symm C).1 < m :=
                  ((mndTypeEquiv x.graph V').symm C).2
                simp [preorderOfList_low_val, ps, hlt]))
            · exact heq_of_eq (funext fun C ↦ Fin.ext (by
                have hlt : ((mndTypeEquiv x.graph V').symm C).1 < m :=
                  ((mndTypeEquiv x.graph V').symm C).2
                simp [preorderOfList_high_val, ps, hlt]))
          have hprop_b : mndPreorderProperBool G' reps ps = true :=
            (hprop_iff p.numEndpoints ps hps_len hps_ord).mpr (hp_eq.symm ▸ hp_prop)
          obtain ⟨sol⟩ := (claim_ilp_correctness G'.toMixedGraph hclq' p hp_prop k).mpr ⟨c, hp_corr⟩
          have hchk := mndCheckPreorder_complete hnd' hℓ_ge hℓ_le hps_len hps_ord hk_lt hV'_lt hP
            (hp_eq.symm ▸ sol)
          exact ⟨p.numEndpoints, ⟨by omega, hℓ_ge⟩, ps, ⟨hps_mem, hprop_b⟩, hchk⟩
        · rintro ⟨ℓ, ⟨hℓ_lt, hℓ_ge⟩, ps, ⟨hps_mem, hprop_b⟩, hchk⟩
          have hℓ_le : ℓ ≤ 2 * m := by omega
          obtain ⟨hps_len, hps_ord⟩ := (mndPreorderTuples_complete (hP_pre ℓ hℓ_le) ps).mp hps_mem
          have hp_prop : (preorderOfList x.graph V' ℓ ps hps_len hps_ord).IsProper
              G'.toMixedGraph := (hprop_iff ℓ ps hps_len hps_ord).mp hprop_b
          have hsol := mndCheckPreorder_sound hnd' hm_pos hℓ_ge hℓ_le hps_len hps_ord hk_lt hV'_lt
            hP hchk
          obtain ⟨c, _⟩ := (claim_ilp_correctness G'.toMixedGraph hclq'
            (preorderOfList x.graph V' ℓ ps hps_len hps_ord) hp_prop k).mp hsol
          exact ⟨c⟩
  · have haf : x.graph.isAcyclicBool = false := Bool.eq_false_iff.mpr ha
    simp only [haf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
    intro hcol
    exact ha ((MixedGraphInstance.isAcyclicBool_eq_true_iff x.graph).mpr hcol.isAcyclic)

end Papers.arxiv_2604_15274
