module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2603_19212.PrimeDensity
import Papers.arxiv_2603_19212.Propinquity
import Papers.arxiv_2603_19212.SieveCount

/-!
# Lower Bound Reduction to Propinquity Sum (Lemma 3.1)

Formalization under standard Lean axioms of Lemma 3.1 of Jeremy
Schlitt, *Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`,
Section 3, lines 435–438; proof in Section 7, lines 989–1013): reducing a lower bound on
`divisorCountIn Q x y (2 * y)` to a weighted sum of `divisorPropinquity a / a` over squarefree
`a ∈ S_Q ∩ [1, y^(1/8)]`.

## Main declarations

- `Papers.arxiv_2603_19212.exists_divisorCountIn_lower_propinquity`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`, Section 3, Lemma 3.1):
`exists_divisorCountIn_lower_propinquity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open Finset MeasureTheory

/-! ### Step 1: Disjoint Interval Decomposition of `divisorIntervals a` -/

private noncomputable def insertRightInterval (h x : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(x - h, x)]
  | (u, v) :: rest =>
      if x - h ≤ v then (u, x) :: rest else (x - h, x) :: (u, v) :: rest

private lemma insertRightInterval_spec {h lo hi x : ℝ} (hh : 0 < h)
    (hx : lo ≤ x ∧ x ≤ hi) {acc : List (ℝ × ℝ)}
    (hpair : acc.Pairwise (fun p q ↦ q.2 < p.1))
    (hwid : ∀ p ∈ acc, h ≤ p.2 - p.1)
    (hbnd : ∀ p ∈ acc, lo - h ≤ p.1 ∧ p.2 ≤ hi)
    (hle : ∀ p ∈ acc, p.2 ≤ x) :
    let acc' := insertRightInterval h x acc
    acc'.Pairwise (fun p q ↦ q.2 < p.1) ∧
    (∀ p ∈ acc', h ≤ p.2 - p.1) ∧
    (∀ p ∈ acc', lo - h ≤ p.1 ∧ p.2 ≤ hi) ∧
    (∀ p ∈ acc', p.2 ≤ x) ∧
    (⋃ p ∈ acc', Set.Ico p.1 p.2) = (⋃ p ∈ acc, Set.Ico p.1 p.2) ∪ Set.Ico (x - h) x ∧
    (⋃ p ∈ acc', Set.Ioc p.1 p.2) = (⋃ p ∈ acc, Set.Ioc p.1 p.2) ∪ Set.Ioc (x - h) x := by
  cases acc with
  | nil =>
    refine ⟨by simp [insertRightInterval], ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [insertRightInterval, List.mem_singleton] at hp
      subst hp; linarith
    · intro p hp
      simp only [insertRightInterval, List.mem_singleton] at hp
      subst hp; constructor <;> linarith
    · intro p hp
      simp only [insertRightInterval, List.mem_singleton] at hp
      subst hp; exact le_rfl
    · simp [insertRightInterval]
    · simp [insertRightInterval]
  | cons hd rest =>
    rcases hd with ⟨u, v⟩
    have huv_w : h ≤ v - u := hwid (u, v) (by simp)
    have huv_b : lo - h ≤ u ∧ v ≤ hi := hbnd (u, v) (by simp)
    have hvx : v ≤ x := hle (u, v) (by simp)
    have hrest_lt : ∀ q ∈ rest, q.2 < u := (List.pairwise_cons.mp hpair).1
    have hrest_pair : rest.Pairwise (fun p q ↦ q.2 < p.1) := (List.pairwise_cons.mp hpair).2
    by_cases hmerge : x - h ≤ v
    · simp only [insertRightInterval, hmerge, ↓reduceIte]
      have huxh : u ≤ x - h := by linarith
      refine ⟨List.pairwise_cons.mpr ⟨hrest_lt, hrest_pair⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp; linarith
        · exact hwid p (List.mem_cons_of_mem _ hp')
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨huv_b.1, hx.2⟩
        · exact hbnd p (List.mem_cons_of_mem _ hp')
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_rfl
        · exact hle p (List.mem_cons_of_mem _ hp')
      · ext t
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨p, rfl | hp', ht⟩
          · dsimp at ht
            by_cases htv : t < v
            · exact Or.inl ⟨(u, v), Or.inl rfl, ht.1, htv⟩
            · exact Or.inr ⟨by linarith, ht.2⟩
          · exact Or.inl ⟨p, Or.inr hp', ht⟩
        · rintro (⟨p, rfl | hp', ht⟩ | ht)
          · exact ⟨(u, x), Or.inl rfl, ht.1, lt_of_lt_of_le ht.2 hvx⟩
          · exact ⟨p, Or.inr hp', ht⟩
          · exact ⟨(u, x), Or.inl rfl, le_trans huxh ht.1, ht.2⟩
      · ext t
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Set.mem_Ioc]
        constructor
        · rintro ⟨p, rfl | hp', ht⟩
          · dsimp at ht
            by_cases htv : t ≤ v
            · exact Or.inl ⟨(u, v), Or.inl rfl, ht.1, htv⟩
            · exact Or.inr ⟨by linarith, ht.2⟩
          · exact Or.inl ⟨p, Or.inr hp', ht⟩
        · rintro (⟨p, rfl | hp', ht⟩ | ht)
          · exact ⟨(u, x), Or.inl rfl, ht.1, le_trans ht.2 hvx⟩
          · exact ⟨p, Or.inr hp', ht⟩
          · exact ⟨(u, x), Or.inl rfl, lt_of_le_of_lt huxh ht.1, ht.2⟩
    · simp only [insertRightInterval, hmerge, ↓reduceIte]
      have hvlt : v < x - h := lt_of_not_ge hmerge
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hvlt
        · have := hrest_lt q hq'
          linarith
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp; linarith
        · exact hwid p hp'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨by linarith, hx.2⟩
        · exact hbnd p hp'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_rfl
        · exact hle p hp'
      · ext t
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨p, rfl | hp', ht⟩
          · exact Or.inr ht
          · exact Or.inl ⟨p, hp', ht⟩
        · rintro (⟨p, hp', ht⟩ | ht)
          · exact ⟨p, Or.inr hp', ht⟩
          · exact ⟨(x - h, x), Or.inl rfl, ht⟩
      · ext t
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Set.mem_Ioc]
        constructor
        · rintro ⟨p, rfl | hp', ht⟩
          · exact Or.inr ht
          · exact Or.inl ⟨p, hp', ht⟩
        · rintro (⟨p, hp', ht⟩ | ht)
          · exact ⟨p, Or.inr hp', ht⟩
          · exact ⟨(x - h, x), Or.inl rfl, ht⟩

private lemma foldl_insertRightInterval_spec {h lo hi : ℝ} (hh : 0 < h)
    {xs : List ℝ} (hxs : xs.Pairwise (· ≤ ·))
    (hxb : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    {acc : List (ℝ × ℝ)}
    (hpair : acc.Pairwise (fun p q ↦ q.2 < p.1))
    (hwid : ∀ p ∈ acc, h ≤ p.2 - p.1)
    (hbnd : ∀ p ∈ acc, lo - h ≤ p.1 ∧ p.2 ≤ hi)
    (hle : ∀ p ∈ acc, ∀ x ∈ xs, p.2 ≤ x) :
    let res := xs.foldl (fun a x ↦ insertRightInterval h x a) acc
    res.Pairwise (fun p q ↦ q.2 < p.1) ∧
    (∀ p ∈ res, h ≤ p.2 - p.1) ∧
    (∀ p ∈ res, lo - h ≤ p.1 ∧ p.2 ≤ hi) ∧
    (⋃ p ∈ res, Set.Ico p.1 p.2) =
      (⋃ p ∈ acc, Set.Ico p.1 p.2) ∪ ⋃ x ∈ xs, Set.Ico (x - h) x ∧
    (⋃ p ∈ res, Set.Ioc p.1 p.2) =
      (⋃ p ∈ acc, Set.Ioc p.1 p.2) ∪ ⋃ x ∈ xs, Set.Ioc (x - h) x := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨hpair, hwid, hbnd, by simp, by simp⟩
  | cons x rest ih =>
    have hx_b : lo ≤ x ∧ x ≤ hi := hxb x (by simp)
    have hrest_b : ∀ y ∈ rest, lo ≤ y ∧ y ≤ hi := fun y hy ↦ hxb y (List.mem_cons_of_mem _ hy)
    have hx_le_rest : ∀ y ∈ rest, x ≤ y := (List.pairwise_cons.mp hxs).1
    have hrest_pair : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hxs).2
    have hle_x : ∀ p ∈ acc, p.2 ≤ x := fun p hp ↦ hle p hp x (by simp)
    obtain ⟨hp1, hw1, hb1, hle1, hico1, hioc1⟩ :=
      insertRightInterval_spec hh hx_b hpair hwid hbnd hle_x
    have hle_rest : ∀ p ∈ insertRightInterval h x acc, ∀ y ∈ rest, p.2 ≤ y :=
      fun p hp y hy ↦ le_trans (hle1 p hp) (hx_le_rest y hy)
    obtain ⟨hp2, hw2, hb2, hico2, hioc2⟩ :=
      ih hrest_pair hrest_b hp1 hw1 hb1 hle_rest
    refine ⟨hp2, hw2, hb2, ?_, ?_⟩
    · simp only [List.foldl_cons]
      rw [hico2, hico1]
      ext t
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro ((h1 | h2) | ⟨y, hy, ht⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨x, Or.inl rfl, h2⟩
        · exact Or.inr ⟨y, Or.inr hy, ht⟩
      · rintro (h1 | ⟨y, rfl | hy, ht⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ht)
        · exact Or.inr ⟨y, hy, ht⟩
    · simp only [List.foldl_cons]
      rw [hioc2, hioc1]
      ext t
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro ((h1 | h2) | ⟨y, hy, ht⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨x, Or.inl rfl, h2⟩
        · exact Or.inr ⟨y, Or.inr hy, ht⟩
      · rintro (h1 | ⟨y, rfl | hy, ht⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ht)
        · exact Or.inr ⟨y, hy, ht⟩

private lemma measurableSet_biUnion_Ioc_list (I : List (ℝ × ℝ)) :
    MeasurableSet (⋃ p ∈ I, Set.Ioc p.1 p.2) := by
  induction I with
  | nil => simp
  | cons hd rest ih =>
    have hunion : (⋃ p ∈ hd :: rest, Set.Ioc p.1 p.2) =
        Set.Ioc hd.1 hd.2 ∪ ⋃ q ∈ rest, Set.Ioc q.1 q.2 := by
      ext t
      simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
      exact ⟨fun ⟨p, hp, ht⟩ ↦ hp.elim (fun h ↦ Or.inl (h ▸ ht)) (fun h ↦ Or.inr ⟨p, h, ht⟩),
        fun h ↦ h.elim (fun ht ↦ ⟨hd, Or.inl rfl, ht⟩) fun ⟨p, hp, ht⟩ ↦ ⟨p, Or.inr hp, ht⟩⟩
    rw [hunion]
    exact measurableSet_Ioc.union ih

private lemma volume_biUnion_Ioc_list {I : List (ℝ × ℝ)}
    (hpair : I.Pairwise (fun p q ↦ q.2 < p.1))
    (hle : ∀ p ∈ I, p.1 ≤ p.2) :
    volume (⋃ p ∈ I, Set.Ioc p.1 p.2) = ENNReal.ofReal ((I.map fun p ↦ p.2 - p.1).sum) := by
  induction I with
  | nil => simp
  | cons hd rest ih =>
    have hrest_lt : ∀ q ∈ rest, q.2 < hd.1 := (List.pairwise_cons.mp hpair).1
    have hrest_pair : rest.Pairwise (fun p q ↦ q.2 < p.1) := (List.pairwise_cons.mp hpair).2
    have hhd_le : hd.1 ≤ hd.2 := hle hd (by simp)
    have hrest_le : ∀ q ∈ rest, q.1 ≤ q.2 := fun q hq ↦ hle q (List.mem_cons_of_mem _ hq)
    have hunion : (⋃ p ∈ hd :: rest, Set.Ioc p.1 p.2) =
        Set.Ioc hd.1 hd.2 ∪ ⋃ q ∈ rest, Set.Ioc q.1 q.2 := by
      ext t
      simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union]
      exact ⟨fun ⟨p, hp, ht⟩ ↦ hp.elim (fun h ↦ Or.inl (h ▸ ht)) (fun h ↦ Or.inr ⟨p, h, ht⟩),
        fun h ↦ h.elim (fun ht ↦ ⟨hd, Or.inl rfl, ht⟩) fun ⟨p, hp, ht⟩ ↦ ⟨p, Or.inr hp, ht⟩⟩
    have hdisj : Disjoint (Set.Ioc hd.1 hd.2) (⋃ q ∈ rest, Set.Ioc q.1 q.2) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_iUnion, Set.mem_Ioc] at ht1 ht2
      rcases ht2 with ⟨q, hq, _, htq⟩
      linarith [hrest_lt q hq]
    rw [hunion, measure_union hdisj (measurableSet_biUnion_Ioc_list rest),
      ih hrest_pair hrest_le, Real.volume_Ioc]
    have hsum_nn : 0 ≤ (rest.map fun p ↦ p.2 - p.1).sum :=
      List.sum_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
        linarith [hrest_le q hq]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hhd_le) hsum_nn]
    simp

private lemma exists_divisorIntervals_decomp {a : ℕ} (ha : 1 ≤ a) :
    ∃ (m : ℕ) (u v : Fin m → ℝ),
      (∀ i, -Real.log 2 ≤ u i) ∧
      (∀ i, v i ≤ Real.log (a : ℝ)) ∧
      (∀ i, Real.log 2 ≤ v i - u i) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Ico (u i) (v i)) (Set.Ico (u j) (v j))) ∧
      (⋃ d ∈ a.divisors, Set.Ico (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))) =
        ⋃ i : Fin m, Set.Ico (u i) (v i) ∧
      divisorPropinquity a = ∑ i : Fin m, (v i - u i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ds : List ℕ := a.divisors.sort (· ≤ ·)
  let xs : List ℝ := ds.map (fun d : ℕ ↦ Real.log (d : ℝ))
  have hds_mem : ∀ d ∈ ds, d ∈ a.divisors := fun d hd ↦ (Finset.mem_sort (· ≤ ·)).mp hd
  have hxs_pair : xs.Pairwise (· ≤ ·) := by
    dsimp only [xs]
    rw [List.pairwise_map]
    refine (a.divisors.pairwise_sort (· ≤ ·)).imp_of_mem ?_
    intro d₁ d₂ hd₁ _ h12
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (hds_mem d₁ hd₁))
    exact Real.log_le_log hd₁_pos (by exact_mod_cast h12)
  have hxs_bnd : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ Real.log (a : ℝ) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    have hd_mem := hds_mem d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
    have hda : d ≤ a := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd_mem)
    exact ⟨Real.log_nonneg (by exact_mod_cast hd1),
      Real.log_le_log (Nat.cast_pos.mpr hd1) (by exact_mod_cast hda)⟩
  let I : List (ℝ × ℝ) := xs.foldl (fun acc x ↦ insertRightInterval (Real.log 2) x acc) []
  obtain ⟨hpair, hwid, hbnd, hico, hioc⟩ :=
    foldl_insertRightInterval_spec (lo := 0) (hi := Real.log (a : ℝ)) hlog2 hxs_pair hxs_bnd
      List.Pairwise.nil (by simp) (by simp) (by simp)
  have hI_ico_eq : (⋃ p ∈ I, Set.Ico p.1 p.2) =
      ⋃ d ∈ a.divisors, Set.Ico (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ)) := by
    change (⋃ p ∈ xs.foldl (fun acc x ↦ insertRightInterval (Real.log 2) x acc) [],
      Set.Ico p.1 p.2) = _
    rw [hico]
    ext t
    simp only [Set.mem_union, Set.mem_iUnion, List.not_mem_nil, exists_prop, false_and,
      exists_false, false_or, xs, List.mem_map]
    constructor
    · rintro ⟨x, ⟨d, hd, rfl⟩, ht⟩
      exact ⟨d, hds_mem d hd, ht⟩
    · rintro ⟨d, hd, ht⟩
      exact ⟨Real.log (d : ℝ), ⟨d, (Finset.mem_sort (· ≤ ·)).mpr hd, rfl⟩, ht⟩
  have hI_ioc_eq : (⋃ p ∈ I, Set.Ioc p.1 p.2) = divisorIntervals a := by
    change (⋃ p ∈ xs.foldl (fun acc x ↦ insertRightInterval (Real.log 2) x acc) [],
      Set.Ioc p.1 p.2) = _
    rw [hioc, divisorIntervals_def]
    ext t
    simp only [Set.mem_union, Set.mem_iUnion, List.not_mem_nil, exists_prop, false_and,
      exists_false, false_or, xs, List.mem_map]
    constructor
    · rintro ⟨x, ⟨d, hd, rfl⟩, ht⟩
      exact ⟨d, hds_mem d hd, ht⟩
    · rintro ⟨d, hd, ht⟩
      exact ⟨Real.log (d : ℝ), ⟨d, (Finset.mem_sort (· ≤ ·)).mpr hd, rfl⟩, ht⟩
  refine ⟨I.length, fun i ↦ (I[i]).1, fun i ↦ (I[i]).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := (hbnd I[i] (List.getElem_mem i.isLt)).1
    linarith
  · intro i
    exact (hbnd I[i] (List.getElem_mem i.isLt)).2
  · intro i
    exact hwid I[i] (List.getElem_mem i.isLt)
  · intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    dsimp only [I] at hti htj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hsep := List.pairwise_iff_getElem.mp hpair i.1 j.1 i.isLt j.isLt hlt
      exact absurd (lt_of_le_of_lt hti.1 (lt_trans htj.2 hsep)) (lt_irrefl _)
    · have hsep := List.pairwise_iff_getElem.mp hpair j.1 i.1 j.isLt i.isLt hgt
      exact absurd (lt_of_le_of_lt htj.1 (lt_trans hti.2 hsep)) (lt_irrefl _)
  · rw [← hI_ico_eq]
    ext t
    simp only [Set.mem_iUnion, List.mem_iff_getElem]
    constructor
    · rintro ⟨p, ⟨i, hi, rfl⟩, ht⟩
      exact ⟨⟨i, hi⟩, ht⟩
    · rintro ⟨i, ht⟩
      exact ⟨I[i], ⟨i.1, i.isLt, rfl⟩, ht⟩
  · rw [divisorPropinquity_def, ← hI_ioc_eq,
      volume_biUnion_Ioc_list hpair (fun p hp ↦ by linarith [hwid p hp])]
    have hsum_nn : 0 ≤ (I.map fun p ↦ p.2 - p.1).sum :=
      List.sum_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
        linarith [hwid q hq]
    rw [ENNReal.toReal_ofReal hsum_nn]
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 - p.1
    have hlen : (I.map f).length = I.length := List.length_map f
    calc (I.map f).sum
        = ∑ i : Fin (I.map f).length, (I.map f)[i] := (Fin.sum_univ_getElem (I.map f)).symm
      _ = ∑ i : Fin I.length, (I.map f)[i.1]'(by rw [hlen]; exact i.2) :=
          Finset.sum_equiv (finCongr hlen) (by simp) (fun i _ ↦ by simp)
      _ = ∑ i : Fin I.length, (I[i].2 - I[i].1) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [f]

/-! ### Step 2: Prime Reciprocal Sum Lower Bound on `divisorIntervals a` -/

private lemma sum_inv_primes_Ico_lower {Q : Set ℕ} {δ κ c y u v : ℝ}
    (hc0 : 0 < c) (hκ : 2 ≤ κ) (hQ : HasPrimeDensity Q δ κ) (hcδ : c ≤ δ)
    (hy256 : 256 ≤ y) (hylog : Real.exp (32 * κ / c) < y)
    (hu : -Real.log 2 ≤ u) (hv : v ≤ (1 / 8 : ℝ) * Real.log y) (hvu : Real.log 2 ≤ v - u) :
    (c / 4) * (v - u) / Real.log y ≤
      ∑ p ∈ @Finset.filter ℕ (fun p : ℕ ↦ p ∈ Q ∧ Real.log (y / (p : ℝ)) ∈ Set.Ico u v)
          (Classical.decPred _) (Finset.Icc 1 ⌊2 * y⌋₊),
        (1 : ℝ) / (p : ℝ) := by
  classical
  have hy_pos : 0 < y := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := hQ.2.1
  have hδ_le1 : δ ≤ 1 := hQ.2.2.1
  let A : ℝ := y * Real.exp (-v)
  let B : ℝ := y * Real.exp (-u)
  have hA_pos : 0 < A := mul_pos hy_pos (Real.exp_pos _)
  have hB_pos : 0 < B := mul_pos hy_pos (Real.exp_pos _)
  have hAB : A ≤ B := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hy_pos.le
  have hlogA_eq : Real.log A = Real.log y - v := by
    dsimp only [A]
    rw [Real.log_mul hy_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlogB_eq : Real.log B = Real.log y - u := by
    dsimp only [B]
    rw [Real.log_mul hy_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h8log2_le : 8 * Real.log 2 ≤ Real.log y := by
    have h256 : (2 : ℝ) ^ (8 : ℕ) = 256 := by norm_num
    have hle : Real.log ((2 : ℝ) ^ (8 : ℕ)) ≤ Real.log y :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow] at hle
    simpa using hle
  have hlogA_ge : (7 / 8 : ℝ) * Real.log y ≤ Real.log A := by linarith
  have hlogB_le : Real.log B ≤ (9 / 8 : ℝ) * Real.log y := by linarith
  have hlogA_pos : 0 < Real.log A := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  have h2_le_A : 2 ≤ A := by
    have hlog2_le_A : Real.log 2 ≤ Real.log A := by linarith
    exact (Real.log_le_log_iff (by norm_num) hA_pos).mp hlog2_le_A
  have hB_le_2y : B ≤ 2 * y := by
    dsimp only [B]
    calc y * Real.exp (-u)
        ≤ y * Real.exp (Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hy_pos.le
      _ = 2 * y := by rw [Real.exp_log (by norm_num)]; ring
  have hset_eq : @Finset.filter ℕ (fun p : ℕ ↦ p ∈ Q ∧ Real.log (y / (p : ℝ)) ∈ Set.Ico u v)
      (Classical.decPred _) (Finset.Icc 1 ⌊2 * y⌋₊) =
      (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (· ∈ Q) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpQ, hlu, hlv⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
      have hA_lt : A < (p : ℝ) := by
        have h1 : y / (p : ℝ) < Real.exp v := by
          rw [← Real.log_lt_iff_lt_exp (div_pos hy_pos hp_pos)]
          exact hlv
        have h2 : y < Real.exp v * (p : ℝ) := (div_lt_iff₀ hp_pos).mp h1
        dsimp only [A]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos v)]
        linarith
      have hp_le_B : (p : ℝ) ≤ B := by
        have h1 : Real.exp u ≤ y / (p : ℝ) := by
          rw [← Real.le_log_iff_exp_le (div_pos hy_pos hp_pos)]
          exact hlu
        have h2 : Real.exp u * (p : ℝ) ≤ y := (le_div_iff₀ hp_pos).mp h1
        dsimp only [B]
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u)]
        linarith
      exact ⟨⟨(Nat.floor_lt hA_pos.le).mpr hA_lt, Nat.le_floor hp_le_B⟩, hpQ⟩
    · rintro ⟨⟨hAp, hpB⟩, hpQ⟩
      have hA_lt : A < (p : ℝ) := (Nat.floor_lt hA_pos.le).mp hAp
      have hp_le_B : (p : ℝ) ≤ B := (Nat.le_floor_iff hB_pos.le).mp hpB
      have hp1 : 1 ≤ p := by
        have : (1 : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this.le
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
      have hp_le_2y : p ≤ ⌊2 * y⌋₊ := Nat.le_floor (le_trans hp_le_B hB_le_2y)
      have hlu : u ≤ Real.log (y / (p : ℝ)) := by
        rw [Real.le_log_iff_exp_le (div_pos hy_pos hp_pos), le_div_iff₀ hp_pos]
        have h1 : (p : ℝ) ≤ y / Real.exp u := by
          simpa [B, Real.exp_neg, div_eq_mul_inv] using hp_le_B
        have h2 : (p : ℝ) * Real.exp u ≤ y := (le_div_iff₀ (Real.exp_pos u)).mp h1
        linarith
      have hlv : Real.log (y / (p : ℝ)) < v := by
        rw [Real.log_lt_iff_lt_exp (div_pos hy_pos hp_pos), div_lt_iff₀ hp_pos]
        have h1 : y / Real.exp v < (p : ℝ) := by
          simpa [A, Real.exp_neg, div_eq_mul_inv] using hA_lt
        have h2 : y < (p : ℝ) * Real.exp v := (div_lt_iff₀ (Real.exp_pos v)).mp h1
        linarith
      exact ⟨⟨hp1, hp_le_2y⟩, hpQ, hlu, hlv⟩
  rw [hset_eq, ← primeRecipSumIn_sub_eq_sum_Ioc Q hAB]
  have hmert := abs_sum_inv_primes_in_Ioc_sub_le hQ h2_le_A hAB
  have hmain_sub : δ * Real.log (Real.log B / Real.log A) -
      (2 * κ / (Real.log A) ^ 2 + (κ + δ) * (1 / Real.log A - 1 / Real.log B)) ≤
      primeRecipSumIn Q B - primeRecipSumIn Q A := by
    linarith [(abs_le.mp hmert).1]
  have hlog_ratio : (v - u) / Real.log B ≤ Real.log (Real.log B / Real.log A) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hlogB_pos hlogA_pos)
    rw [inv_div] at h1
    have h2 : 1 - Real.log A / Real.log B = (v - u) / Real.log B := by
      field_simp [hlogB_pos.ne']
      linarith [hlogA_eq, hlogB_eq]
    linarith
  have hmain_ge : (8 / 9 : ℝ) * δ * (v - u) / Real.log y ≤
      δ * Real.log (Real.log B / Real.log A) := by
    have h1 : (v - u) / ((9 / 8 : ℝ) * Real.log y) ≤ (v - u) / Real.log B :=
      div_le_div_of_nonneg_left (by linarith) hlogB_pos hlogB_le
    calc (8 / 9 : ℝ) * δ * (v - u) / Real.log y
        = δ * ((v - u) / ((9 / 8 : ℝ) * Real.log y)) := by ring
      _ ≤ δ * ((v - u) / Real.log B) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      _ ≤ δ * Real.log (Real.log B / Real.log A) := mul_le_mul_of_nonneg_left hlog_ratio hδ_pos.le
  have herr1 : 2 * κ / (Real.log A) ^ 2 ≤ (8 * κ / Real.log y) * ((v - u) / Real.log y) := by
    have hA_sq : (1 / 2 : ℝ) * (Real.log y) ^ 2 ≤ (Real.log A) ^ 2 := by
      nlinarith [hlogA_ge, hlogy_pos]
    have h1 : 2 * κ / (Real.log A) ^ 2 ≤ 4 * κ / (Real.log y) ^ 2 := by
      calc 2 * κ / (Real.log A) ^ 2
          ≤ 2 * κ / ((1 / 2 : ℝ) * (Real.log y) ^ 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hA_sq
        _ = 4 * κ / (Real.log y) ^ 2 := by ring
    have h2 : 1 ≤ 2 * (v - u) := by linarith
    calc 2 * κ / (Real.log A) ^ 2
        ≤ 4 * κ / (Real.log y) ^ 2 := h1
      _ = (4 * κ / (Real.log y) ^ 2) * 1 := by ring
      _ ≤ (4 * κ / (Real.log y) ^ 2) * (2 * (v - u)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (8 * κ / Real.log y) * ((v - u) / Real.log y) := by ring
  have herr2 : (κ + δ) * (1 / Real.log A - 1 / Real.log B) ≤
      (4 * κ / Real.log y) * ((v - u) / Real.log y) := by
    have hdiff : 1 / Real.log A - 1 / Real.log B = (v - u) / (Real.log A * Real.log B) := by
      field_simp [hlogA_pos.ne', hlogB_pos.ne']
      linarith [hlogA_eq, hlogB_eq]
    have hprod_ge : (1 / 2 : ℝ) * (Real.log y) ^ 2 ≤ Real.log A * Real.log B := by
      have hlogB_ge : (7 / 8 : ℝ) * Real.log y ≤ Real.log B := by linarith
      nlinarith [hlogA_ge, hlogB_ge, hlogy_pos]
    have hfrac : (v - u) / (Real.log A * Real.log B) ≤ 2 * (v - u) / (Real.log y) ^ 2 := by
      calc (v - u) / (Real.log A * Real.log B)
          ≤ (v - u) / ((1 / 2 : ℝ) * (Real.log y) ^ 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hprod_ge
        _ = 2 * (v - u) / (Real.log y) ^ 2 := by ring
    have hkd : κ + δ ≤ 2 * κ := by linarith
    have hfrac_nn : 0 ≤ (v - u) / (Real.log A * Real.log B) :=
      div_nonneg (by linarith) (by positivity)
    rw [hdiff]
    calc (κ + δ) * ((v - u) / (Real.log A * Real.log B))
        ≤ (2 * κ) * (2 * (v - u) / (Real.log y) ^ 2) :=
          mul_le_mul hkd hfrac hfrac_nn (by linarith)
      _ = (4 * κ / Real.log y) * ((v - u) / Real.log y) := by ring
  have hlogy_ge : 32 * κ / c < Real.log y := by
    rw [← Real.log_exp (32 * κ / c)]
    exact Real.log_lt_log (Real.exp_pos _) hylog
  have herr_small : 12 * κ / Real.log y ≤ (1 / 2 : ℝ) * δ := by
    have h1 : 12 * κ ≤ (1 / 2 : ℝ) * c * Real.log y := by
      have h2 : 32 * κ < Real.log y * c := (div_lt_iff₀ hc0).mp hlogy_ge
      nlinarith
    have h2 : 12 * κ / Real.log y ≤ (1 / 2 : ℝ) * c := by
      rw [div_le_iff₀ hlogy_pos]; linarith
    linarith
  have hvu_div_nn : 0 ≤ (v - u) / Real.log y := div_nonneg (by linarith) hlogy_pos.le
  have herr_tot :
      2 * κ / (Real.log A) ^ 2 + (κ + δ) * (1 / Real.log A - 1 / Real.log B) ≤
        ((1 / 2 : ℝ) * δ) * ((v - u) / Real.log y) := by
    calc 2 * κ / (Real.log A) ^ 2 + (κ + δ) * (1 / Real.log A - 1 / Real.log B)
        ≤ (8 * κ / Real.log y) * ((v - u) / Real.log y) +
          (4 * κ / Real.log y) * ((v - u) / Real.log y) := add_le_add herr1 herr2
      _ = (12 * κ / Real.log y) * ((v - u) / Real.log y) := by ring
      _ ≤ ((1 / 2 : ℝ) * δ) * ((v - u) / Real.log y) :=
          mul_le_mul_of_nonneg_right herr_small hvu_div_nn
  have hfinal : (c / 4) * (v - u) / Real.log y ≤
      (8 / 9 : ℝ) * δ * (v - u) / Real.log y - ((1 / 2 : ℝ) * δ) * ((v - u) / Real.log y) := by
    have hcoeff : c / 4 ≤ (8 / 9 : ℝ) * δ - (1 / 2 : ℝ) * δ := by linarith
    calc (c / 4) * (v - u) / Real.log y
        = (c / 4) * ((v - u) / Real.log y) := by ring
      _ ≤ ((8 / 9 : ℝ) * δ - (1 / 2 : ℝ) * δ) * ((v - u) / Real.log y) :=
          mul_le_mul_of_nonneg_right hcoeff hvu_div_nn
      _ = (8 / 9 : ℝ) * δ * (v - u) / Real.log y -
            ((1 / 2 : ℝ) * δ) * ((v - u) / Real.log y) := by ring
  linarith [hmain_sub, hmain_ge, herr_tot, hfinal]

private lemma sum_inv_primes_divisorIntervalsIco_lower {Q : Set ℕ} {δ κ c y : ℝ} {a : ℕ}
    (hc0 : 0 < c) (hκ : 2 ≤ κ) (hQ : HasPrimeDensity Q δ κ) (hcδ : c ≤ δ)
    (hy256 : 256 ≤ y) (hylog : Real.exp (32 * κ / c) < y)
    (ha1 : 1 ≤ a) (ha_le : (a : ℝ) ≤ y ^ ((1 : ℝ) / 8)) :
    (c / 4) * divisorPropinquity a / Real.log y ≤
      ∑ p ∈ @Finset.filter ℕ
          (fun p : ℕ ↦ p ∈ Q ∧ ∃ d ∈ a.divisors, y < (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y)
          (Classical.decPred _) (Finset.Icc 1 ⌊2 * y⌋₊),
        (1 : ℝ) / (p : ℝ) := by
  classical
  have hy_pos : 0 < y := by linarith
  obtain ⟨m, u, v, hu, hv, hvu, hdisj, hunion, hprop⟩ := exists_divisorIntervals_decomp ha1
  have hloga_le : Real.log (a : ℝ) ≤ (1 / 8 : ℝ) * Real.log y := by
    calc Real.log (a : ℝ)
        ≤ Real.log (y ^ ((1 : ℝ) / 8)) :=
          Real.log_le_log (Nat.cast_pos.mpr ha1) ha_le
      _ = (1 / 8 : ℝ) * Real.log y := Real.log_rpow hy_pos _
  let compSet : Fin m → Finset ℕ := fun i ↦
    @Finset.filter ℕ (fun p : ℕ ↦ p ∈ Q ∧ Real.log (y / (p : ℝ)) ∈ Set.Ico (u i) (v i))
      (Classical.decPred _) (Finset.Icc 1 ⌊2 * y⌋₊)
  have hcomp_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) compSet := by
    intro i _ j _ hij
    change Disjoint (compSet i) (compSet j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [compSet, Finset.mem_filter] at hpi hpj
    exact Set.disjoint_left.mp (hdisj hij) hpi.2.2 hpj.2.2
  have hbiUnion_eq : Finset.univ.biUnion compSet =
      @Finset.filter ℕ
        (fun p : ℕ ↦ p ∈ Q ∧ ∃ d ∈ a.divisors, y < (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y)
        (Classical.decPred _) (Finset.Icc 1 ⌊2 * y⌋₊) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter]
    constructor
    · rintro ⟨i, hpI, hpQ, hlogp⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hpI).1
      have hmem : Real.log (y / (p : ℝ)) ∈
          ⋃ d ∈ a.divisors, Set.Ico (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ)) := by
        rw [hunion]; exact Set.mem_iUnion.mpr ⟨i, hlogp⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨d, hd, hlo, hhi⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hlt : y < (d : ℝ) * (p : ℝ) := by
        have h1 : y / (p : ℝ) < (d : ℝ) :=
          (Real.log_lt_log_iff (div_pos hy_pos hp_pos) hd_pos).mp hhi
        exact (div_lt_iff₀ hp_pos).mp h1
      have hle : (d : ℝ) * (p : ℝ) ≤ 2 * y := by
        have hlog_div : Real.log ((d : ℝ) / 2) = Real.log (d : ℝ) - Real.log 2 :=
          Real.log_div hd_pos.ne' (by norm_num)
        rw [← hlog_div] at hlo
        have h1 : (d : ℝ) / 2 ≤ y / (p : ℝ) :=
          (Real.log_le_log_iff (by positivity) (div_pos hy_pos hp_pos)).mp hlo
        have h2 : (d : ℝ) / 2 * (p : ℝ) ≤ y := (le_div_iff₀ hp_pos).mp h1
        linarith
      exact ⟨hpI, hpQ, d, hd, hlt, hle⟩
    · rintro ⟨hpI, hpQ, d, hd, hlt, hle⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hpI).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hmem : Real.log (y / (p : ℝ)) ∈
          ⋃ d ∈ a.divisors, Set.Ico (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ)) := by
        refine Set.mem_iUnion₂.mpr ⟨d, hd, ?_, ?_⟩
        · have hlog_div : Real.log ((d : ℝ) / 2) = Real.log (d : ℝ) - Real.log 2 :=
            Real.log_div hd_pos.ne' (by norm_num)
          rw [← hlog_div]
          apply Real.log_le_log (by positivity)
          rw [le_div_iff₀ hp_pos]
          linarith
        · apply Real.log_lt_log (div_pos hy_pos hp_pos)
          exact (div_lt_iff₀ hp_pos).mpr hlt
      rw [hunion] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      exact ⟨i, hpI, hpQ, hi⟩
  rw [← hbiUnion_eq, Finset.sum_biUnion hcomp_disj, hprop, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact sum_inv_primes_Ico_lower hc0 hκ hQ hcδ hy256 hylog (hu i) (le_trans (hv i) hloga_le) (hvu i)

/-! ### Step 3: Double-Counting with Multiplicity ≤ 2 and Lemma 3.1 -/

private lemma card_primeFactors_gt_le_one {b : ℕ} {B : ℝ} (hb1 : 1 ≤ b) (hB : 0 ≤ B)
    (hb_lt : (b : ℝ) < B ^ 2) :
    (@Finset.filter ℕ (fun q : ℕ ↦ B < (q : ℝ)) (Classical.decPred _) b.primeFactors).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_filter] at hq₁ hq₂
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁.1
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂.1
  have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq₁_p hq₂_p).mpr hne
  have hdvd : q₁ * q₂ ∣ b :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq₁.1)
      (Nat.dvd_of_mem_primeFactors hq₂.1)
  have hle : q₁ * q₂ ≤ b := Nat.le_of_dvd (by omega) hdvd
  have hle_r : (q₁ : ℝ) * (q₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
  have hprod_gt : B ^ 2 < (q₁ : ℝ) * (q₂ : ℝ) := by
    rw [sq]
    exact mul_lt_mul'' hq₁.2 hq₂.2 hB hB
  linarith

private lemma rpow_256_eval (p q : ℕ) (r : ℝ) (hr : 8 * r = (p : ℝ))
    (h2p : (2 : ℝ) ^ p = (q : ℝ)) : (256 : ℝ) ^ r = (q : ℝ) := by
  calc (256 : ℝ) ^ r
      = ((2 : ℝ) ^ (8 : ℝ)) ^ r := by norm_num
    _ = (2 : ℝ) ^ (8 * r) := by rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (p : ℝ) := by rw [hr]
    _ = (2 : ℝ) ^ p := Real.rpow_natCast 2 p
    _ = (q : ℝ) := h2p

private lemma sieve_card_lower_of_pair {Q : Set ℕ} {δ y_s C₁ x y : ℝ} {a p : ℕ}
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hy_s : Real.exp (Real.exp 1) < y_s) (hC₁ : 0 < C₁)
    (hsieve_ap : ∀ {X z : ℝ}, y_s < X → z ∈ Set.Icc (3 / 2 : ℝ) (X / 2) →
      C₁ * (X / ((Real.log X) ^ (1 - δ) * (Real.log z) ^ δ)) ≤
        (sieveRestrictedCount Q X z : ℝ))
    (hy256 : 256 < y) (hy_s2 : y_s ^ 2 < y) (hy2_le_x : y ^ 2 ≤ x)
    (ha1 : 1 ≤ a) (ha_le : (a : ℝ) ≤ y ^ ((1 : ℝ) / 8))
    (hp1 : 1 ≤ p) (hp_le : (p : ℝ) ≤ 2 * y) :
    let X : ℝ := x / ((a : ℝ) * (p : ℝ))
    let z : ℝ := if X ≤ 4 * y then y ^ ((1 : ℝ) / 4) else 2 * y
    (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) *
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤
      (sieveRestrictedCount Q X z : ℝ) := by
  intro X z
  have hy_pos : 0 < y := by linarith
  have hy_gt1 : 1 < y := by linarith
  have hy_s_pos : 0 < y_s := lt_trans (Real.exp_pos _) hy_s
  have hx_pos : 0 < x := by nlinarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hX_pos : 0 < X := div_pos hx_pos (mul_pos ha_pos hp_pos)
  have hy18_pos : 0 < y ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hy_pos _
  have hap_le : (a : ℝ) * (p : ℝ) ≤ 2 * y ^ ((9 : ℝ) / 8) := by
    have h1 : (a : ℝ) * (p : ℝ) ≤ y ^ ((1 : ℝ) / 8) * (2 * y) :=
      mul_le_mul ha_le hp_le hp_pos.le hy18_pos.le
    have hy1 : y ^ ((1 : ℝ) / 8) * y = y ^ ((9 : ℝ) / 8) := by
      rw [← Real.rpow_add_one hy_pos.ne']; congr 1; norm_num
    linarith
  have hX_ge_y78 : y ^ ((7 : ℝ) / 8) / 2 ≤ X := by
    have hnum : y ^ ((7 : ℝ) / 8) / 2 * (2 * y ^ ((9 : ℝ) / 8)) = y ^ 2 := by
      have hsum : y ^ ((7 : ℝ) / 8) * y ^ ((9 : ℝ) / 8) = y ^ (2 : ℝ) := by
        rw [← Real.rpow_add hy_pos]; congr 1; norm_num
      rw [show y ^ (2 : ℝ) = y ^ (2 : ℕ) by norm_cast] at hsum
      linarith
    calc y ^ ((7 : ℝ) / 8) / 2
        = y ^ 2 / (2 * y ^ ((9 : ℝ) / 8)) := by
          rw [eq_div_iff (by positivity)]; exact hnum
      _ ≤ x / (2 * y ^ ((9 : ℝ) / 8)) := div_le_div_of_nonneg_right hy2_le_x (by positivity)
      _ ≤ X := div_le_div_of_nonneg_left hx_pos.le (mul_pos ha_pos hp_pos) hap_le
  have hy38_ge : (8 : ℝ) ≤ y ^ ((3 : ℝ) / 8) := by
    calc (8 : ℝ) = (256 : ℝ) ^ ((3 : ℝ) / 8) :=
          (rpow_256_eval 3 8 ((3 : ℝ) / 8) (by norm_num) (by norm_num)).symm
      _ ≤ y ^ ((3 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hy256.le (by norm_num)
  have hys_lt_X : y_s < X := by
    have hy12_gt : y_s < y ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt hy_s_pos.le).mpr hy_s2
    have h1 : y ^ ((1 : ℝ) / 2) ≤ y ^ ((7 : ℝ) / 8) / 2 := by
      have hmul : y ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 8) = y ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_add hy_pos]; congr 1; norm_num
      have hy12_pos : 0 < y ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hy_pos _
      nlinarith
    linarith
  have hz_mem : z ∈ Set.Icc (3 / 2 : ℝ) (X / 2) := by
    dsimp only [z]
    split_ifs with hle4
    · constructor
      · have hle4' : (4 : ℝ) ≤ y ^ ((1 : ℝ) / 4) := by
          calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) :=
                (rpow_256_eval 2 4 ((1 : ℝ) / 4) (by norm_num) (by norm_num)).symm
            _ ≤ y ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hy256.le (by norm_num)
        linarith
      · have hy58_ge : (32 : ℝ) ≤ y ^ ((5 : ℝ) / 8) := by
          calc (32 : ℝ) = (256 : ℝ) ^ ((5 : ℝ) / 8) :=
                (rpow_256_eval 5 32 ((5 : ℝ) / 8) (by norm_num) (by norm_num)).symm
            _ ≤ y ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hy256.le (by norm_num)
        have hmul : y ^ ((1 : ℝ) / 4) * y ^ ((5 : ℝ) / 8) = y ^ ((7 : ℝ) / 8) := by
          rw [← Real.rpow_add hy_pos]; congr 1; norm_num
        have hy14_pos : 0 < y ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hy_pos _
        nlinarith
    · constructor <;> linarith
  have hs := hsieve_ap hys_lt_X hz_mem
  have hX_le_x : X ≤ x := by
    have hap1 : (1 : ℝ) ≤ (a : ℝ) * (p : ℝ) := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      nlinarith
    exact div_le_self hx_pos.le hap1
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by
    have h1 : (1 : ℝ) < Real.exp (Real.exp 1) := Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    linarith)
  have hlogX_le : Real.log X ≤ Real.log x := Real.log_le_log hX_pos hX_le_x
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith [hz_mem.1])
  have hlogz_le : Real.log z ≤ 2 * Real.log y := by
    dsimp only [z]
    split_ifs
    · rw [Real.log_rpow hy_pos]; linarith
    · rw [Real.log_mul (by norm_num) hy_pos.ne']
      have : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
      linarith
  have hpowX : (Real.log X) ^ (1 - δ) ≤ (Real.log x) ^ (1 - δ) :=
    Real.rpow_le_rpow hlogX_pos.le hlogX_le (by linarith)
  have hpowz : (Real.log z) ^ δ ≤ 2 * (Real.log y) ^ δ := by
    calc (Real.log z) ^ δ
        ≤ (2 * Real.log y) ^ δ := Real.rpow_le_rpow hlogz_pos.le hlogz_le hδ_pos.le
      _ = (2 : ℝ) ^ δ * (Real.log y) ^ δ := Real.mul_rpow (by norm_num) hlogy_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (Real.log y) ^ δ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_le1) (by positivity)
      _ = 2 * (Real.log y) ^ δ := by rw [Real.rpow_one]
  have hden_le : (Real.log X) ^ (1 - δ) * (Real.log z) ^ δ ≤
      2 * ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ) := by
    calc (Real.log X) ^ (1 - δ) * (Real.log z) ^ δ
        ≤ (Real.log x) ^ (1 - δ) * (2 * (Real.log y) ^ δ) :=
          mul_le_mul hpowX hpowz (by positivity) (by positivity)
      _ = 2 * ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ) := by ring
  have hstep : (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) *
      ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤
      C₁ * (X / ((Real.log X) ^ (1 - δ) * (Real.log z) ^ δ)) := by
    have hdiv : X / (2 * ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) ≤
        X / ((Real.log X) ^ (1 - δ) * (Real.log z) ^ δ) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) hden_le
    have heq : (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) *
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) =
        C₁ * (X / (2 * ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ))) := by
      dsimp only [X]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiv hC₁.le
  exact hstep.trans hs

private lemma fiber_card_le_two {x y : ℝ} (hy256 : 256 < y)
    {Dom : Finset (ℕ × ℕ × ℕ)}
    (hDom_spec : ∀ t ∈ Dom,
      (1 ≤ t.1 ∧ (t.1 : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧ Squarefree t.1) ∧
      (t.2.1.Prime ∧ y ^ ((7 : ℝ) / 8) < (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ 2 * y) ∧
      (1 ≤ t.2.2 ∧ (t.2.2 : ℝ) ≤ x / ((t.1 : ℝ) * (t.2.1 : ℝ)) ∧
        ∀ q ∈ t.2.2.primeFactors,
          (if x / ((t.1 : ℝ) * (t.2.1 : ℝ)) ≤ 4 * y then y ^ ((1 : ℝ) / 4) else 2 * y) < (q : ℝ)))
    (n : ℕ) :
    (Dom.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n)).card ≤ 2 := by
  classical
  have hy_pos : 0 < y := by linarith
  have hy_gt1 : 1 < y := by linarith
  have hy78_pos : 0 < y ^ ((7 : ℝ) / 8) := Real.rpow_pos_of_pos hy_pos _
  have hy14_gt_y18 : y ^ ((1 : ℝ) / 8) < y ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt hy_gt1 (by norm_num)
  have hy78_gt_y18 : y ^ ((1 : ℝ) / 8) < y ^ ((7 : ℝ) / 8) :=
    Real.rpow_lt_rpow_of_exponent_lt hy_gt1 (by norm_num)
  have h4y_lt_y78_sq : 4 * y < (y ^ ((7 : ℝ) / 8)) ^ 2 := by
    have hsq : (y ^ ((7 : ℝ) / 8)) ^ 2 = y * y ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le, ← Real.rpow_one_add' hy_pos.le]
      · congr 1; norm_num
      · norm_num
    have hy34_ge : (64 : ℝ) ≤ y ^ ((3 : ℝ) / 4) := by
      calc (64 : ℝ) = (256 : ℝ) ^ ((3 : ℝ) / 4) :=
            (rpow_256_eval 6 64 ((3 : ℝ) / 4) (by norm_num) (by norm_num)).symm
        _ ≤ y ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hy256.le (by norm_num)
    rw [hsq]
    nlinarith
  let F := Dom.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n)
  by_cases hF : F.Nonempty
  · have ha_eq : ∀ t ∈ F, t.1 =
        ∏ q ∈ n.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ y ^ ((1 : ℝ) / 8)), q := by
      intro ⟨a, p, b⟩ ht
      simp only [F, Finset.mem_filter] at ht
      obtain ⟨⟨ha1, ha_le, hsq⟩, ⟨hp_pr, hp_gt, _⟩, ⟨hb1, _, hbq⟩⟩ := hDom_spec (a, p, b) ht.1
      have hap_ne : a * p ≠ 0 := mul_ne_zero (by omega) hp_pr.ne_zero
      have hb_ne : b ≠ 0 := Nat.ne_of_gt hb1
      have hpf_eq : n.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ y ^ ((1 : ℝ) / 8)) =
          a.primeFactors := by
        ext q
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hqn, hq_le⟩
          rw [← ht.2, Nat.primeFactors_mul hap_ne hb_ne,
            Nat.primeFactors_mul (by omega : a ≠ 0) hp_pr.ne_zero] at hqn
          rcases Finset.mem_union.mp hqn with hqap | hqb
          · rcases Finset.mem_union.mp hqap with hqa | hqp
            · exact hqa
            · rw [Nat.Prime.primeFactors hp_pr, Finset.mem_singleton] at hqp
              subst hqp; linarith
          · have hqz := hbq q hqb
            have hz_ge : y ^ ((1 : ℝ) / 4) ≤
                if x / ((a : ℝ) * (p : ℝ)) ≤ 4 * y then y ^ ((1 : ℝ) / 4) else 2 * y := by
              split_ifs
              · exact le_rfl
              · have h1 : y ^ ((1 : ℝ) / 4) ≤ y := by
                  calc y ^ ((1 : ℝ) / 4) ≤ y ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le hy_gt1.le (by norm_num)
                    _ = y := Real.rpow_one y
                linarith
            linarith
        · intro hqa
          have hq_le_a : q ≤ a := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqa)
          have hq_le : (q : ℝ) ≤ y ^ ((1 : ℝ) / 8) := le_trans (by exact_mod_cast hq_le_a) ha_le
          have hqn : q ∈ n.primeFactors := by
            rw [← ht.2, Nat.primeFactors_mul hap_ne hb_ne,
              Nat.primeFactors_mul (by omega : a ≠ 0) hp_pr.ne_zero]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hqa)
          exact ⟨hqn, hq_le⟩
      rw [hpf_eq]
      exact (Nat.prod_primeFactors_of_squarefree hsq).symm
    let midPrimes : Finset ℕ :=
      n.primeFactors.filter (fun q : ℕ ↦ y ^ ((7 : ℝ) / 8) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * y)
    have hcard_le_mid : F.card ≤ midPrimes.card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ t.2.1) ?_ ?_
      · intro ⟨a, p, b⟩ ht
        simp only [Finset.mem_coe, F, Finset.mem_filter] at ht
        obtain ⟨⟨ha1, _, _⟩, ⟨hp_pr, hp_gt, hp_le⟩, ⟨hb1, _, _⟩⟩ := hDom_spec (a, p, b) ht.1
        have hap_ne : a * p ≠ 0 := mul_ne_zero (by omega) hp_pr.ne_zero
        simp only [Finset.mem_coe, midPrimes, Finset.mem_filter]
        refine ⟨?_, hp_gt, hp_le⟩
        rw [← ht.2, Nat.primeFactors_mul hap_ne (Nat.ne_of_gt hb1),
          Nat.primeFactors_mul (by omega : a ≠ 0) hp_pr.ne_zero]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (by rw [Nat.Prime.primeFactors hp_pr]; exact Finset.mem_singleton_self p))
      · intro ⟨a₁, p₁, b₁⟩ h₁ ⟨a₂, p₂, b₂⟩ h₂ hp_eq
        dsimp at hp_eq
        have h1F : (a₁, p₁, b₁) ∈ F := h₁
        have h2F : (a₂, p₂, b₂) ∈ F := h₂
        have ha12 : a₁ = a₂ := (ha_eq _ h1F).trans (ha_eq _ h2F).symm
        subst ha12; subst hp_eq
        have heq1 : a₁ * p₁ * b₁ = n := (Finset.mem_filter.mp h1F).2
        have heq2 : a₁ * p₁ * b₂ = n := (Finset.mem_filter.mp h2F).2
        obtain ⟨⟨ha₁, _, _⟩, ⟨hp₁, _, _⟩, _⟩ := hDom_spec (a₁, p₁, b₁) (Finset.mem_filter.mp h1F).1
        have hap_pos : 0 < a₁ * p₁ := Nat.mul_pos ha₁ hp₁.pos
        have hb12 : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left hap_pos (heq1.trans heq2.symm)
        subst hb12; rfl
    rcases hF with ⟨⟨a₀, p₀, b₀⟩, h₀⟩
    simp only [F, Finset.mem_filter] at h₀
    obtain ⟨⟨ha₀1, ha₀_le, _⟩, ⟨hp₀_pr, _, _⟩, ⟨hb₀1, hb₀_le_X, hb₀_q⟩⟩ :=
      hDom_spec (a₀, p₀, b₀) h₀.1
    have hap₀_ne : a₀ * p₀ ≠ 0 := mul_ne_zero (by omega) hp₀_pr.ne_zero
    have hmid_sub : midPrimes ⊆
        insert p₀ (b₀.primeFactors.filter
          (fun q : ℕ ↦ y ^ ((7 : ℝ) / 8) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * y)) := by
      intro q hq
      simp only [midPrimes, Finset.mem_filter] at hq
      rw [← h₀.2, Nat.primeFactors_mul hap₀_ne (Nat.ne_of_gt hb₀1),
        Nat.primeFactors_mul (by omega : a₀ ≠ 0) hp₀_pr.ne_zero] at hq
      rcases Finset.mem_union.mp hq.1 with hqap | hqb
      · rcases Finset.mem_union.mp hqap with hqa | hqp
        · have hq_le_a : (q : ℝ) ≤ (a₀ : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqa)
          linarith
        · rw [Nat.Prime.primeFactors hp₀_pr, Finset.mem_singleton] at hqp
          subst hqp; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqb, hq.2⟩)
    have hb_mid_le :
        (b₀.primeFactors.filter
          (fun q : ℕ ↦ y ^ ((7 : ℝ) / 8) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * y)).card ≤ 1 := by
      by_cases hcase : x / ((a₀ : ℝ) * (p₀ : ℝ)) ≤ 4 * y
      · have hb₀_le : (b₀ : ℝ) ≤ 4 * y := le_trans hb₀_le_X hcase
        calc (b₀.primeFactors.filter
              (fun q : ℕ ↦ y ^ ((7 : ℝ) / 8) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * y)).card
            ≤ (@Finset.filter ℕ (fun q : ℕ ↦ y ^ ((7 : ℝ) / 8) < (q : ℝ))
                (Classical.decPred _) b₀.primeFactors).card :=
              Finset.card_le_card (fun q hq ↦ by
                simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
          _ ≤ 1 := card_primeFactors_gt_le_one hb₀1 hy78_pos.le
              (lt_of_le_of_lt hb₀_le h4y_lt_y78_sq)
      · have hempty : b₀.primeFactors.filter
            (fun q : ℕ ↦ y ^ ((7 : ℝ) / 8) < (q : ℝ) ∧ (q : ℝ) ≤ 2 * y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hqb hcond
          have hqz := hb₀_q q hqb
          simp only [hcase, ↓reduceIte] at hqz
          linarith [hcond.2]
        simp [hempty]
    exact le_trans hcard_le_mid
      (le_trans (Finset.card_le_card hmid_sub) (le_trans (Finset.card_insert_le _ _) (by omega)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    simp [F, hF]

/-- **Lemma 3.1**: for `0 < c ≤ 1/10` and `κ ≥ 2`, there exist
`y₀ > exp(exp 1)` and `C > 0` depending only on `c, κ` such that for any prime set `Q` with
`HasPrimeDensity Q δ κ`, `c ≤ δ`, and `y₀ < y ≤ √x`,
`divisorCountIn Q x y (2 * y) ≥ C * (x / ((log x)^(1-δ) * (log y)^(1+δ))) * ∑_a L(a) / a`
where the sum runs over squarefree `a ∈ S_Q ∩ [1, y^(1/8)]`. -/
theorem exists_divisorCountIn_lower_propinquity {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ < y → y ≤ Real.sqrt x →
          C * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
              ∑ a ∈ @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ Squarefree a)
                  (Classical.decPred _) (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊),
                divisorPropinquity a / (a : ℝ) ≤
            (divisorCountIn Q x y (2 * y) : ℝ) := by
  classical
  obtain ⟨y_s, C₁, C₂, hy_s, hC₁, _, hsieve⟩ := sieveRestrictedCount_asymp hc0 hc1 hκ
  let y₀ : ℝ := max (max (Real.exp (Real.exp 1) + 1) 256)
    (max (y_s ^ 2) (Real.exp (32 * κ / c)))
  refine ⟨y₀, C₁ * c / 16, ?_, by positivity, fun {Q δ} hQ hcδ {x y} hy hyx ↦ ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hy256 : 256 < y :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy_s2 : y_s ^ 2 < y :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hylog : Real.exp (32 * κ / c) < y :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy_pos : 0 < y := by linarith
  have hδ_pos : 0 < δ := hQ.2.1
  have hδ_le1 : δ ≤ 1 := hQ.2.2.1
  have hy2_le_x : y ^ 2 ≤ x := by
    have hx_nn : 0 ≤ x := by
      by_contra hneg
      push Not at hneg
      have h0 : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith
    have hsq := Real.sq_sqrt hx_nn
    nlinarith [Real.sqrt_nonneg x]
  have hx_pos : 0 < x := by nlinarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hy18_pos : 0 < y ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hy_pos _
  let A_fin : Finset ℕ := @Finset.filter ℕ (fun a ↦ a ∈ restrictedInts Q ∧ Squarefree a)
    (Classical.decPred _) (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 8)⌋₊)
  let P_fin : ℕ → Finset ℕ := fun a ↦ @Finset.filter ℕ
    (fun p : ℕ ↦ p ∈ Q ∧ ∃ d ∈ a.divisors, y < (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y)
    (Classical.decPred _) (Finset.Icc 1 ⌊2 * y⌋₊)
  let z_cut : ℕ → ℕ → ℝ := fun a p ↦
    if x / ((a : ℝ) * (p : ℝ)) ≤ 4 * y then y ^ ((1 : ℝ) / 4) else 2 * y
  let B_fin : ℕ → ℕ → Finset ℕ := fun a p ↦
    (Finset.Icc 1 ⌊x / ((a : ℝ) * (p : ℝ))⌋₊).filter
      (fun b ↦ b ∈ restrictedInts Q ∧ ∀ q ∈ b.primeFactors, z_cut a p < (q : ℝ))
  let Dom : Finset (ℕ × ℕ × ℕ) :=
    A_fin.biUnion fun a ↦ (P_fin a).biUnion fun p ↦ (B_fin a p).image fun b ↦ (a, p, b)
  let Target : Finset ℕ :=
    (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ n ∈ restrictedInts Q ∧ ∃ D : ℕ, D ∣ n ∧ y < (D : ℝ) ∧ (D : ℝ) ≤ 2 * y)
  have hTarget_card : Target.card = divisorCountIn Q x y (2 * y) := by
    rw [divisorCountIn_def]
    have hset : (Target : Set ℕ) =
        {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x ∧
          ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y} := by
      ext n
      simp only [Target, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, hnx⟩, hnQ, hdiv⟩
        exact ⟨hnQ, (Nat.le_floor_iff hx_pos.le).mp hnx, hdiv⟩
      · rintro ⟨hnQ, hnx, hdiv⟩
        exact ⟨⟨hnQ.1, Nat.le_floor hnx⟩, hnQ, hdiv⟩
    rw [← hset, Set.ncard_coe_finset]
  have hDom_mem : ∀ t ∈ Dom, t.1 ∈ A_fin ∧ t.2.1 ∈ P_fin t.1 ∧ t.2.2 ∈ B_fin t.1 t.2.1 := by
    intro ⟨a, p, b⟩ h
    simp only [Dom, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h
    rcases h with ⟨a', ha', p', hp', b', hb', rfl, rfl, rfl⟩
    exact ⟨ha', hp', hb'⟩
  have hp_bounds : ∀ a ∈ A_fin, ∀ p ∈ P_fin a,
      y ^ ((7 : ℝ) / 8) < (p : ℝ) ∧ (p : ℝ) ≤ 2 * y ∧ p.Prime := by
    intro a ha p hp
    simp only [A_fin, Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [P_fin, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp.2.2 with ⟨d, hd, hlt, _⟩
    have ha_le : (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) := (Nat.le_floor_iff hy18_pos.le).mp ha.1.2
    have hd_le_a : (d : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    have hp_gt : y ^ ((7 : ℝ) / 8) < (p : ℝ) := by
      have hmul : y ^ ((1 : ℝ) / 8) * y ^ ((7 : ℝ) / 8) = y := by
        rw [← Real.rpow_add hy_pos]; norm_num
      have hdp : (d : ℝ) * (p : ℝ) ≤ y ^ ((1 : ℝ) / 8) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right (le_trans hd_le_a ha_le) (Nat.cast_nonneg p)
      nlinarith
    have hp_le : (p : ℝ) ≤ 2 * y := (Nat.le_floor_iff (by positivity)).mp hp.1.2
    exact ⟨hp_gt, hp_le, hQ.1 p hp.2.1⟩
  have hmaps : ∀ t ∈ Dom, t.1 * t.2.1 * t.2.2 ∈ Target := by
    intro ⟨a, p, b⟩ ht
    obtain ⟨ha, hp, hb⟩ := hDom_mem (a, p, b) ht
    simp only [A_fin, Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [P_fin, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [B_fin, Finset.mem_filter, Finset.mem_Icc] at hb
    have hap_pos : (0 : ℝ) < (a : ℝ) * (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr ha.1.1) (Nat.cast_pos.mpr hp.1.1)
    have hb_le : (b : ℝ) ≤ x / ((a : ℝ) * (p : ℝ)) :=
      (Nat.le_floor_iff (div_nonneg hx_pos.le hap_pos.le)).mp hb.1.2
    have hprod_le : ((a * p * b : ℕ) : ℝ) ≤ x := by
      push_cast
      have := (le_div_iff₀ hap_pos).mp hb_le
      linarith
    have hp_mem : p ∈ restrictedInts Q := by
      rw [mem_restrictedInts_iff]
      have hpr := hQ.1 p hp.2.1
      exact ⟨hpr.one_le, fun q hq ↦ by
        rw [Nat.Prime.primeFactors hpr, Finset.mem_singleton] at hq
        exact hq ▸ hp.2.1⟩
    have hnQ : a * p * b ∈ restrictedInts Q :=
      mul_mem_restrictedInts (mul_mem_restrictedInts ha.2.1 hp_mem) hb.2.1
    rcases hp.2.2 with ⟨d, hd, hlt, hle⟩
    have hdiv : d * p ∣ a * p * b := by
      rcases Nat.dvd_of_mem_divisors hd with ⟨k, hk⟩
      exact ⟨k * b, by rw [hk]; ring⟩
    simp only [Target, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hnQ.1, Nat.le_floor hprod_le⟩, hnQ, d * p, hdiv,
      by push_cast; exact hlt, by push_cast; exact hle⟩
  have hDom_spec : ∀ t ∈ Dom,
      (1 ≤ t.1 ∧ (t.1 : ℝ) ≤ y ^ ((1 : ℝ) / 8) ∧ Squarefree t.1) ∧
      (t.2.1.Prime ∧ y ^ ((7 : ℝ) / 8) < (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ 2 * y) ∧
      (1 ≤ t.2.2 ∧ (t.2.2 : ℝ) ≤ x / ((t.1 : ℝ) * (t.2.1 : ℝ)) ∧
        ∀ q ∈ t.2.2.primeFactors, z_cut t.1 t.2.1 < (q : ℝ)) := by
    intro ⟨a, p, b⟩ ht
    obtain ⟨ha, hp, hb⟩ := hDom_mem (a, p, b) ht
    obtain ⟨hp_gt, hp_le, hp_pr⟩ := hp_bounds a ha p hp
    simp only [A_fin, Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [P_fin, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [B_fin, Finset.mem_filter, Finset.mem_Icc] at hb
    have hap_pos : (0 : ℝ) < (a : ℝ) * (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr ha.1.1) (Nat.cast_pos.mpr hp.1.1)
    exact ⟨⟨ha.1.1, (Nat.le_floor_iff hy18_pos.le).mp ha.1.2, ha.2.2⟩,
      ⟨hp_pr, hp_gt, hp_le⟩,
      ⟨hb.1.1, (Nat.le_floor_iff (div_nonneg hx_pos.le hap_pos.le)).mp hb.1.2, hb.2.2⟩⟩
  have hDom_le_2Target : Dom.card ≤ 2 * Target.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ × ℕ ↦ t.1 * t.2.1 * t.2.2)
      (s := Dom) (t := Target) (fun t ht ↦ hmaps t ht)
    rw [hsum]
    calc ∑ n ∈ Target, (Dom.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n)).card
        ≤ ∑ _n ∈ Target, 2 := Finset.sum_le_sum fun n _ ↦ fiber_card_le_two hy256 hDom_spec n
      _ = 2 * Target.card := by simp [mul_comm]
  have hDom_card : Dom.card = ∑ a ∈ A_fin, ∑ p ∈ P_fin a, (B_fin a p).card := by
    dsimp only [Dom]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ by
          injection h with _ h'; injection h')
      · intro p₁ _ p₂ _ hpne
        change Disjoint ((B_fin a p₁).image _) ((B_fin a p₂).image _)
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨_, _, h⟩
        injection h with _ h'
        injection h' with hp'
        exact hpne hp'.symm
    · intro a₁ _ a₂ _ hane
      change Disjoint ((P_fin a₁).biUnion _) ((P_fin a₂).biUnion _)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_biUnion.mp ht₁ with ⟨_, _, ht₁'⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨_, _, ht₂'⟩
      rcases Finset.mem_image.mp ht₁' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht₂' with ⟨_, _, h⟩
      injection h with ha'
      exact hane ha'.symm
  have hB_lower : ∀ a ∈ A_fin, ∀ p ∈ P_fin a,
      (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) *
          ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤ ((B_fin a p).card : ℝ) := by
    intro a ha p hp
    obtain ⟨_, hp_le, _⟩ := hp_bounds a ha p hp
    simp only [A_fin, Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [P_fin, Finset.mem_filter, Finset.mem_Icc] at hp
    have ha_le : (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) := (Nat.le_floor_iff hy18_pos.le).mp ha.1.2
    have hX_pos : 0 < x / ((a : ℝ) * (p : ℝ)) :=
      div_pos hx_pos (mul_pos (Nat.cast_pos.mpr ha.1.1) (Nat.cast_pos.mpr hp.1.1))
    have hB_eq : (B_fin a p).card =
        sieveRestrictedCount Q (x / ((a : ℝ) * (p : ℝ))) (z_cut a p) := by
      rw [sieveRestrictedCount_def]
      have hset : (B_fin a p : Set ℕ) =
          {n : ℕ | n ∈ restrictedInts Q ∧ (n : ℝ) ≤ x / ((a : ℝ) * (p : ℝ)) ∧
            ∀ q ∈ n.primeFactors, z_cut a p < (q : ℝ)} := by
        ext b
        simp only [B_fin, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, hbx⟩, hbQ, hbp⟩
          exact ⟨hbQ, (Nat.le_floor_iff hX_pos.le).mp hbx, hbp⟩
        · rintro ⟨hbQ, hbx, hbp⟩
          exact ⟨⟨hbQ.1, Nat.le_floor hbx⟩, hbQ, hbp⟩
      rw [← hset, Set.ncard_coe_finset]
    rw [hB_eq]
    exact sieve_card_lower_of_pair hδ_pos hδ_le1 hy_s hC₁
      (fun hX hz ↦ (hsieve hQ hcδ hX hz).1) hy256 hy_s2 hy2_le_x ha.1.1 ha_le hp.1.1 hp_le
  have hsum_lower :
      (C₁ * c / 8) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ) ≤ (Dom.card : ℝ) := by
    rw [hDom_card]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha_mem := ha
    simp only [A_fin, Finset.mem_filter, Finset.mem_Icc] at ha_mem
    have ha_le : (a : ℝ) ≤ y ^ ((1 : ℝ) / 8) := (Nat.le_floor_iff hy18_pos.le).mp ha_mem.1.2
    have hinner1 :
        (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) * ((1 : ℝ) / (a : ℝ)) *
            ∑ p ∈ P_fin a, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ P_fin a, ((B_fin a p).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ hB_lower a ha p hp
    have hprime_lb : (c / 4) * divisorPropinquity a / Real.log y ≤
        ∑ p ∈ P_fin a, (1 : ℝ) / (p : ℝ) :=
      sum_inv_primes_divisorIntervalsIco_lower hc0 hκ hQ hcδ hy256.le hylog ha_mem.1.1 ha_le
    have hpref_nn : 0 ≤ (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) *
        ((1 : ℝ) / (a : ℝ)) := by positivity
    have hinner2 := mul_le_mul_of_nonneg_left hprime_lb hpref_nn
    have hpow_add : (Real.log y) ^ (1 + δ) = Real.log y * (Real.log y) ^ δ := by
      rw [Real.rpow_add hlogy_pos, Real.rpow_one]
    have hsimp :
        (C₁ * c / 8) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
            (divisorPropinquity a / (a : ℝ)) =
          (C₁ / 2) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ δ)) *
            ((1 : ℝ) / (a : ℝ)) * ((c / 4) * divisorPropinquity a / Real.log y) := by
      rw [hpow_add]; ring
    rw [hsimp]
    exact hinner2.trans hinner1
  have hDom_le_real : (Dom.card : ℝ) ≤ 2 * (divisorCountIn Q x y (2 * y) : ℝ) := by
    rw [← hTarget_card]
    exact_mod_cast hDom_le_2Target
  have hhalf :
      (C₁ * c / 16) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ) =
        ((C₁ * c / 8) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          ∑ a ∈ A_fin, divisorPropinquity a / (a : ℝ)) / 2 := by ring
  rw [hhalf]
  linarith

end Papers.arxiv_2603_19212

end
