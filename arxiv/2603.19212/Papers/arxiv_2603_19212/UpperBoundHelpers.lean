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

public import Mathlib.Data.Nat.MaxPrimeFac
public import Papers.arxiv_2603_19212.Defs
public import Papers.arxiv_2603_19212.MultiplicativeBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2603_19212.PrimeDensity
import Papers.arxiv_2603_19212.Propinquity
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Upper Bound Auxiliary Lemmas (Section 4 Helpers)

Auxiliary interval-decomposition, prime-reciprocal, squarefull-tail, divisor-sum, and
large-prime squarefree reciprocal bounds supporting Lemma 4.2 and Lemma 4.3 of Jeremy Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_19212.log_y_div_40_le_max`
- `Papers.arxiv_2603_19212.sum_inv_mul_log_rpow_primes_le`
- `Papers.arxiv_2603_19212.isSquarefull`
- `Papers.arxiv_2603_19212.squarefullPart`
- `Papers.arxiv_2603_19212.nat_split_squarefree_squarefullPart`
- `Papers.arxiv_2603_19212.sum_inv_squarefull_tail_le`
- `Papers.arxiv_2603_19212.exists_sum_card_divisors_div_squarefull_le`
- `Papers.arxiv_2603_19212.sum_inv_squarefree_large_primes_le`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`, Section 4):
supporting analytic and arithmetic bounds used in the proofs of `\label{lem UB 1}` and
`\label{lem UB 3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open Finset MeasureTheory
open scoped ENNReal

/-! ### Step A: Disjoint Interval Decomposition and Prime Reciprocal Bounds -/

/-- Auxiliary merge of sorted right endpoints `xs` into disjoint intervals of width at least `h`.
Given an active merged interval `(u, v)` and sorted right endpoints `xs` with `v ≤ x` for all
`x ∈ xs`, merges `(x - h, x]` into `(u, v]` whenever `x - h ≤ v`. -/
private noncomputable def mergeIocAux (h : ℝ) : ℝ → ℝ → List ℝ → List (ℝ × ℝ)
  | u, v, [] => [(u, v)]
  | u, v, x :: xs =>
    if x - h ≤ v then mergeIocAux h u x xs
    else (u, v) :: mergeIocAux h (x - h) x xs

private lemma mergeIocAux_props {h : ℝ} (hh : 0 < h) :
    ∀ (u v : ℝ) (xs : List ℝ), u + h ≤ v → (v :: xs).Pairwise (· ≤ ·) →
      (∀ p ∈ mergeIocAux h u v xs, u ≤ p.1 ∧ h ≤ p.2 - p.1) ∧
      (mergeIocAux h u v xs).Pairwise (fun p q ↦ p.2 < q.1) ∧
      (⋃ p ∈ mergeIocAux h u v xs, Set.Ioc p.1 p.2) =
        Set.Ioc u v ∪ ⋃ x ∈ xs, Set.Ioc (x - h) x ∧
      (⋃ p ∈ mergeIocAux h u v xs, Set.Icc p.1 p.2) =
        Set.Icc u v ∪ ⋃ x ∈ xs, Set.Icc (x - h) x := by
  intro u v xs
  induction xs generalizing u v with
  | nil =>
    intro huv _
    refine ⟨?_, by simp [mergeIocAux], by simp [mergeIocAux], by simp [mergeIocAux]⟩
    simp only [mergeIocAux, List.mem_singleton, forall_eq]
    exact ⟨le_rfl, by linarith⟩
  | cons x xs ih =>
    intro huv hpair
    have hvx : v ≤ x := (List.pairwise_cons.mp hpair).1 x List.mem_cons_self
    have hpair_x : (x :: xs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    simp only [mergeIocAux]
    split_ifs with hle
    · obtain ⟨h1, h2, h3, h4⟩ := ih u x (by linarith) hpair_x
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [h3]; ext t
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, Set.mem_Ioc]
        constructor
        · rintro (⟨hlo, hhi⟩ | ⟨y, hy, hy1, hy2⟩)
          · by_cases htv : t ≤ v
            · exact Or.inl ⟨hlo, htv⟩
            · exact Or.inr ⟨x, Or.inl rfl, by linarith, hhi⟩
          · exact Or.inr ⟨y, Or.inr hy, hy1, hy2⟩
        · rintro (⟨hlo, hhi⟩ | ⟨y, rfl | hy, hy1, hy2⟩)
          · exact Or.inl ⟨hlo, hhi.trans hvx⟩
          · exact Or.inl ⟨by linarith, hy2⟩
          · exact Or.inr ⟨y, hy, hy1, hy2⟩
      · rw [h4]; ext t
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, Set.mem_Icc]
        constructor
        · rintro (⟨hlo, hhi⟩ | ⟨y, hy, hy1, hy2⟩)
          · by_cases htv : t ≤ v
            · exact Or.inl ⟨hlo, htv⟩
            · exact Or.inr ⟨x, Or.inl rfl, by linarith, hhi⟩
          · exact Or.inr ⟨y, Or.inr hy, hy1, hy2⟩
        · rintro (⟨hlo, hhi⟩ | ⟨y, rfl | hy, hy1, hy2⟩)
          · exact Or.inl ⟨hlo, hhi.trans hvx⟩
          · exact Or.inl ⟨by linarith, hy2⟩
          · exact Or.inr ⟨y, hy, hy1, hy2⟩
    · push Not at hle
      obtain ⟨h1, h2, h3, h4⟩ := ih (x - h) x (by linarith) hpair_x
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨le_rfl, by linarith⟩
        · exact ⟨by linarith [(h1 p hp).1], (h1 p hp).2⟩
      · rw [List.pairwise_cons]
        exact ⟨fun p hp ↦ lt_of_lt_of_le hle (h1 p hp).1, h2⟩
      · ext t
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Set.mem_Ioc]
        have h3t := Set.ext_iff.mp h3 t
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Ioc] at h3t
        constructor
        · rintro ⟨p, rfl | hp, ht⟩
          · exact Or.inl ht
          · rcases h3t.mp ⟨p, hp, ht⟩ with hx | ⟨y, hy, hy'⟩
            · exact Or.inr ⟨x, Or.inl rfl, hx⟩
            · exact Or.inr ⟨y, Or.inr hy, hy'⟩
        · rintro (ht | ⟨y, rfl | hy, ht⟩)
          · exact ⟨(u, v), Or.inl rfl, ht⟩
          · obtain ⟨p, hp, hp'⟩ := h3t.mpr (Or.inl ht)
            exact ⟨p, Or.inr hp, hp'⟩
          · obtain ⟨p, hp, hp'⟩ := h3t.mpr (Or.inr ⟨y, hy, ht⟩)
            exact ⟨p, Or.inr hp, hp'⟩
      · ext t
        simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, Set.mem_Icc]
        have h4t := Set.ext_iff.mp h4 t
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Icc] at h4t
        constructor
        · rintro ⟨p, rfl | hp, ht⟩
          · exact Or.inl ht
          · rcases h4t.mp ⟨p, hp, ht⟩ with hx | ⟨y, hy, hy'⟩
            · exact Or.inr ⟨x, Or.inl rfl, hx⟩
            · exact Or.inr ⟨y, Or.inr hy, hy'⟩
        · rintro (ht | ⟨y, rfl | hy, ht⟩)
          · exact ⟨(u, v), Or.inl rfl, ht⟩
          · obtain ⟨p, hp, hp'⟩ := h4t.mpr (Or.inl ht)
            exact ⟨p, Or.inr hp, hp'⟩
          · obtain ⟨p, hp, hp'⟩ := h4t.mpr (Or.inr ⟨y, hy, ht⟩)
            exact ⟨p, Or.inr hp, hp'⟩

private lemma volume_biUnion_pairwise_Ioc :
    ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p.1 ≤ p.2) → L.Pairwise (fun p q ↦ p.2 < q.1) →
      (volume (⋃ p ∈ L, Set.Ioc p.1 p.2)).toReal = (L.map fun p ↦ p.2 - p.1).sum := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons p L ih =>
    intro hle hpair
    have hpair' := List.pairwise_cons.mp hpair
    have hdisj : Disjoint (Set.Ioc p.1 p.2) (⋃ q ∈ L, Set.Ioc q.1 q.2) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_Ioc, Set.mem_iUnion] at ht1 ht2
      rcases ht2 with ⟨q, hq, hq1, _⟩
      linarith [hpair'.1 q hq]
    have hmeas : MeasurableSet (⋃ q ∈ L, Set.Ioc q.1 q.2) := by
      have heq : (⋃ q ∈ L, Set.Ioc q.1 q.2) = ⋃ q ∈ L.toFinset, Set.Ioc q.1 q.2 := by
        ext t; simp
      rw [heq]
      exact Finset.measurableSet_biUnion L.toFinset fun _ _ ↦ measurableSet_Ioc
    have hfin1 : volume (Set.Ioc p.1 p.2) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hfin2 : volume (⋃ q ∈ L, Set.Ioc q.1 q.2) ≠ ⊤ := by
      have hsum_lt : ∑ q ∈ L.toFinset, volume (Set.Ioc q.1 q.2) < ⊤ :=
        ENNReal.sum_lt_top.mpr fun q _ ↦ by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      refine ne_of_lt (lt_of_le_of_lt ?_ hsum_lt)
      calc volume (⋃ q ∈ L, Set.Ioc q.1 q.2)
          = volume (⋃ q ∈ L.toFinset, Set.Ioc q.1 q.2) := by congr 1; ext t; simp
        _ ≤ ∑ q ∈ L.toFinset, volume (Set.Ioc q.1 q.2) := measure_biUnion_finset_le _ _
    have hunion : (⋃ q ∈ p :: L, Set.Ioc q.1 q.2) =
        Set.Ioc p.1 p.2 ∪ ⋃ q ∈ L, Set.Ioc q.1 q.2 := by
      ext t; simp
    rw [hunion, measure_union hdisj hmeas, ENNReal.toReal_add hfin1 hfin2, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hle p List.mem_cons_self)),
      ih (fun q hq ↦ hle q (List.mem_cons_of_mem _ hq)) hpair'.2]
    simp

private lemma exists_disjoint_Ioc_decomp {a : ℕ} (ha : 1 ≤ a) :
    ∃ L : List (ℝ × ℝ),
      (∀ p ∈ L, Real.log 2 ≤ p.2 - p.1) ∧
      (⋃ d ∈ a.divisors, Set.Icc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))) =
        (⋃ p ∈ L, Set.Icc p.1 p.2) ∧
      (L.map fun p ↦ p.2 - p.1).sum = divisorPropinquity a := by
  let ds := a.divisors.sort (· ≤ ·)
  have h1mem : 1 ∈ ds := (Finset.mem_sort _).mpr (Nat.one_mem_divisors.mpr (by omega))
  have hds_ne : ds ≠ [] := List.ne_nil_of_mem h1mem
  let rs := ds.map fun d : ℕ ↦ Real.log (d : ℝ)
  have hrs_pair : rs.Pairwise (· ≤ ·) := by
    have hsorted := a.divisors.pairwise_sort (· ≤ ·)
    have hpos : ∀ d ∈ ds, (0 : ℝ) < (d : ℝ) := fun d hd ↦
      Nat.cast_pos.mpr (Nat.pos_of_mem_divisors ((Finset.mem_sort _).mp hd))
    rw [List.pairwise_map]
    exact hsorted.imp_of_mem fun {d₁ d₂} h₁ h₂ hle ↦
      Real.log_le_log (hpos d₁ h₁) (Nat.cast_le.mpr hle)
  cases hrs : rs with
  | nil => exact absurd (List.map_eq_nil_iff.mp hrs) hds_ne
  | cons r₀ rs' =>
    rw [hrs] at hrs_pair
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let L := mergeIocAux (Real.log 2) (r₀ - Real.log 2) r₀ rs'
    obtain ⟨h1, h2, h3, h4⟩ :=
      mergeIocAux_props hlog2 (r₀ - Real.log 2) r₀ rs' (by linarith) hrs_pair
    have hmem_rs : ∀ r : ℝ, r ∈ r₀ :: rs' ↔ ∃ d ∈ a.divisors, Real.log (d : ℝ) = r := by
      intro r
      rw [← hrs, List.mem_map]
      simp [ds]
    have hIoc_eq : (⋃ p ∈ L, Set.Ioc p.1 p.2) = divisorIntervals a := by
      rw [h3, divisorIntervals_def]
      ext t
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · rintro (ht | ⟨r, hr, ht⟩)
        · obtain ⟨d, hd, hdeq⟩ := (hmem_rs r₀).mp List.mem_cons_self
          exact ⟨d, hd, by rwa [hdeq]⟩
        · obtain ⟨d, hd, hdeq⟩ := (hmem_rs r).mp (List.mem_cons_of_mem _ hr)
          exact ⟨d, hd, by rwa [hdeq]⟩
      · rintro ⟨d, hd, ht⟩
        rcases List.mem_cons.mp ((hmem_rs (Real.log (d : ℝ))).mpr ⟨d, hd, rfl⟩) with heq | hr
        · exact Or.inl (heq ▸ ht)
        · exact Or.inr ⟨Real.log (d : ℝ), hr, ht⟩
    have hIcc_eq : (⋃ d ∈ a.divisors,
          Set.Icc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ))) =
        ⋃ p ∈ L, Set.Icc p.1 p.2 := by
      rw [h4]; ext t
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨d, hd, ht⟩
        rcases List.mem_cons.mp ((hmem_rs (Real.log (d : ℝ))).mpr ⟨d, hd, rfl⟩) with heq | hr
        · exact Or.inl (heq ▸ ht)
        · exact Or.inr ⟨Real.log (d : ℝ), hr, ht⟩
      · rintro (ht | ⟨r, hr, ht⟩)
        · obtain ⟨d, hd, hdeq⟩ := (hmem_rs r₀).mp List.mem_cons_self
          exact ⟨d, hd, by rwa [hdeq]⟩
        · obtain ⟨d, hd, hdeq⟩ := (hmem_rs r).mp (List.mem_cons_of_mem _ hr)
          exact ⟨d, hd, by rwa [hdeq]⟩
    refine ⟨L, fun p hp ↦ (h1 p hp).2, hIcc_eq, ?_⟩
    rw [divisorPropinquity_def, ← hIoc_eq]
    exact (volume_biUnion_pairwise_Ioc L (fun p hp ↦ by linarith [(h1 p hp).2]) h2).symm

/-- Lower bound `max (y^(3/20) / a) (P^+(a)) ≥ (1/40) log y` for all `a ∈ P(2y)` and `y ≥ 1`. -/
lemma log_y_div_40_le_max {y : ℝ} (hy : 1 ≤ y) {a : ℕ}
    (ha : a ∈ smoothSquarefreeFinset (2 * y)) :
    (1 / 40 : ℝ) * Real.log y ≤
      max (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ) := by
  have ha' := mem_smoothSquarefreeFinset_iff.mp ha
  have hy0 : 0 < y := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha'.1
  rcases le_or_gt (a : ℝ) (y ^ ((1 : ℝ) / 20)) with hsm | hlg
  · refine le_trans ?_ (le_max_left _ _)
    have hpow : y ^ ((1 : ℝ) / 10) ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) := by
      have hdiv : y ^ ((3 : ℝ) / 20) / y ^ ((1 : ℝ) / 20) = y ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_sub hy0]; norm_num
      rw [← hdiv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) ha0 hsm
    have hexp : (1 / 40 : ℝ) * Real.log y ≤ y ^ ((1 : ℝ) / 10) := by
      rw [Real.rpow_def_of_pos hy0]
      have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
      linarith [Real.add_one_le_exp (Real.log y * ((1 : ℝ) / 10))]
    exact hexp.trans hpow
  · refine le_trans ?_ (le_max_right _ _)
    have hloga_eq : Real.log (a : ℝ) = ∑ p ∈ a.primeFactors, Real.log (p : ℝ) := by
      rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr
        (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree ha'.2.1]
    have hsub : a.primeFactors ⊆ Nat.primesLE a.maxPrimeFac := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨Nat.le_maxPrimeFac (Nat.pos_iff_ne_zero.mp ha'.1)
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
        Nat.prime_of_mem_primeFactors hp⟩
    have hloga_le : Real.log (a : ℝ) ≤ 2 * (a.maxPrimeFac : ℝ) := by
      calc Real.log (a : ℝ)
          = ∑ p ∈ a.primeFactors, Real.log (p : ℝ) := hloga_eq
        _ ≤ ∑ p ∈ Nat.primesLE a.maxPrimeFac, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
        _ = Chebyshev.theta (a.maxPrimeFac : ℝ) :=
            (Chebyshev.theta_eq_sum_primesLE_log a.maxPrimeFac).symm
        _ ≤ Real.log 4 * (a.maxPrimeFac : ℝ) :=
            Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
        _ ≤ 2 * (a.maxPrimeFac : ℝ) := by
            have hlog4 : Real.log 4 ≤ 2 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
              push_cast
              linarith [Real.log_two_lt_d9]
            exact mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _)
    have hloga_ge : (1 / 20 : ℝ) * Real.log y ≤ Real.log (a : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hy0 _) hlg.le
      rw [Real.log_rpow hy0] at h; linarith
    linarith

/-- Bounding `∑_{p ∈ F} 1 / p` for any finite subset `F ⊆ Q ∩ [A, B]` by
`(primeRecipSumIn Q B - primeRecipSumIn Q A) + 1 / A`. -/
private lemma sum_inv_le_primeRecipSumIn_sub_add {Q : Set ℕ} {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p ∈ Q ∧ A ≤ (p : ℝ) ∧ (p : ℝ) ≤ B) :
    ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (primeRecipSumIn Q B - primeRecipSumIn Q A) + 1 / A := by
  classical
  have hA0 : 0 < A := by linarith
  rw [primeRecipSumIn_sub_eq_sum_Ioc Q hAB]
  rw [← Finset.sum_filter_add_sum_filter_not F (· = ⌊A⌋₊)]
  rw [add_comm]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro p hp
    have ⟨hpF, hpne⟩ := Finset.mem_filter.mp hp
    have ⟨hpQ, hpA, hpB⟩ := hF p hpF
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hpB⟩, hpQ⟩
    have hle : ⌊A⌋₊ ≤ p := by
      have : (⌊A⌋₊ : ℝ) ≤ (p : ℝ) := (Nat.floor_le hA0.le).trans hpA
      exact_mod_cast this
    omega
  · by_cases hmem : ⌊A⌋₊ ∈ F
    · have hfilt : F.filter (· = ⌊A⌋₊) = {⌊A⌋₊} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
      rw [hfilt, Finset.sum_singleton]
      exact one_div_le_one_div_of_le hA0 (hF ⌊A⌋₊ hmem).2.1
    · have hfilt : F.filter (· = ⌊A⌋₊) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hpF heq; exact hmem (heq ▸ hpF)
      rw [hfilt, Finset.sum_empty]; positivity

/-- On each interval `(u, v]` of width `≥ log 2`, primes `p ∈ Q` with `p ≥ A₀` and
`log (y₁ / p) ∈ [u, v]` contribute at most `(4 * δ / log A₀) * (v - u)` to `∑ 1 / p`. -/
private lemma sum_inv_primes_in_comp_le {Q : Set ℕ} {δ κ c A₀ y₁ u v : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hA₀_ge : 2 ≤ A₀) (hlogA₀ : 100 * κ / c ≤ Real.log A₀)
    (hy₁ : 0 < y₁) (hwidth : Real.log 2 ≤ v - u)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p ∈ Q ∧ A₀ ≤ (p : ℝ) ∧
      u ≤ Real.log (y₁ / (p : ℝ)) ∧ Real.log (y₁ / (p : ℝ)) ≤ v) :
    ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (4 * δ / Real.log A₀) * (v - u) := by
  have hδ0 : 0 < δ := hQ.2.1
  have hlogA₀_pos : 0 < Real.log A₀ := Real.log_pos (one_lt_two.trans_le hA₀_ge)
  have hvu_pos : 0 < v - u := lt_of_lt_of_le (Real.log_pos one_lt_two) hwidth
  let A_i := max A₀ (y₁ * Real.exp (-v))
  let B_i := y₁ * Real.exp (-u)
  rcases le_or_gt B_i A_i with hBA | hAB
  · by_cases hFempty : F = ∅
    · rw [hFempty, Finset.sum_empty]; positivity
    · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
      have ⟨_, hpA₀, hlo, hhi⟩ := hF p₀ hp₀
      have hp0 : (0 : ℝ) < (p₀ : ℝ) := by linarith
      have hp_lo : y₁ * Real.exp (-v) ≤ (p₀ : ℝ) := by
        have h1 : y₁ / (p₀ : ℝ) ≤ Real.exp v := by
          simpa [Real.exp_log (div_pos hy₁ hp0)] using Real.exp_le_exp.mpr hhi
        calc y₁ * Real.exp (-v) = (y₁ / Real.exp v) := by rw [Real.exp_neg, div_eq_mul_inv]
          _ ≤ (p₀ : ℝ) := (div_le_iff₀ (Real.exp_pos v)).mpr
              (by linarith [(div_le_iff₀ hp0).mp h1])
      have hp_hi : (p₀ : ℝ) ≤ B_i := by
        have h1 : Real.exp u ≤ y₁ / (p₀ : ℝ) := by
          simpa [Real.exp_log (div_pos hy₁ hp0)] using Real.exp_le_exp.mpr hlo
        have h2 : (p₀ : ℝ) * Real.exp u ≤ y₁ := by linarith [(le_div_iff₀ hp0).mp h1]
        calc (p₀ : ℝ) = ((p₀ : ℝ) * Real.exp u) * Real.exp (-u) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ y₁ * Real.exp (-u) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      have hAB_eq : A_i = B_i := le_antisymm (max_le hpA₀ hp_lo |>.trans hp_hi) hBA
      have hFsub : ∀ p ∈ F, p ∈ Q ∧ A_i ≤ (p : ℝ) ∧ (p : ℝ) ≤ B_i := by
        intro p hp
        have ⟨hpQ, hpA, hplo, hphi⟩ := hF p hp
        have hpp : (0 : ℝ) < (p : ℝ) := by linarith
        refine ⟨hpQ, max_le hpA ?_, ?_⟩
        · have h1 : y₁ / (p : ℝ) ≤ Real.exp v := by
            simpa [Real.exp_log (div_pos hy₁ hpp)] using Real.exp_le_exp.mpr hphi
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos v)]
          linarith [(div_le_iff₀ hpp).mp h1]
        · have h1 : Real.exp u ≤ y₁ / (p : ℝ) := by
            simpa [Real.exp_log (div_pos hy₁ hpp)] using Real.exp_le_exp.mpr hplo
          have h2 : (p : ℝ) * Real.exp u ≤ y₁ := by linarith [(le_div_iff₀ hpp).mp h1]
          calc (p : ℝ) = ((p : ℝ) * Real.exp u) * Real.exp (-u) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ ≤ B_i := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      have hsum := sum_inv_le_primeRecipSumIn_sub_add (hA₀_ge.trans (le_max_left _ _))
        hAB_eq.le F hFsub
      change ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤
        (primeRecipSumIn Q B_i - primeRecipSumIn Q A_i) + 1 / A_i at hsum
      rw [hAB_eq, sub_self, zero_add] at hsum
      have hA_inv : 1 / B_i ≤ 2 / (Real.log A₀) ^ 2 := by
        have hA₀_ge_sq : (Real.log A₀) ^ 2 / 2 ≤ A₀ := by
          have h := Real.pow_div_factorial_le_exp (Real.log A₀) hlogA₀_pos.le 2
          rw [Real.exp_log (by linarith)] at h; norm_num at h; linarith
        calc 1 / B_i = 1 / A_i := by rw [hAB_eq]
          _ ≤ 1 / A₀ := one_div_le_one_div_of_le (by linarith) (le_max_left _ _)
          _ ≤ 1 / ((Real.log A₀) ^ 2 / 2) :=
              one_div_le_one_div_of_le (by positivity) hA₀_ge_sq
          _ = 2 / (Real.log A₀) ^ 2 := by ring
      have hκ : 2 ≤ κ := hQ.2.2.2.1
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h_err : 2 / (Real.log A₀) ^ 2 ≤ (4 * δ / Real.log A₀) * (v - u) := by
        have h1 : 2 ≤ 2 * δ * Real.log A₀ := by
          have : 100 * κ ≤ c * Real.log A₀ := by linarith [(div_le_iff₀ hc0).mp hlogA₀]
          nlinarith
        have h2 : 2 / (Real.log A₀) ^ 2 ≤ 2 * δ / Real.log A₀ := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlogA₀_pos) hlogA₀_pos]; nlinarith
        have h3 : (2 * δ / Real.log A₀) * 1 ≤ (4 * δ / Real.log A₀) * (v - u) := by
          have : 2 * δ / Real.log A₀ = (4 * δ / Real.log A₀) * (1 / 2 : ℝ) := by ring
          rw [mul_one, this]
          exact mul_le_mul_of_nonneg_left (hlog2.trans hwidth) (by positivity)
        linarith
      exact hsum.trans (hA_inv.trans h_err)
  · have hA_ge : 2 ≤ A_i := hA₀_ge.trans (le_max_left _ _)
    have hlogA_ge : Real.log A₀ ≤ Real.log A_i :=
      Real.log_le_log (by linarith) (le_max_left _ _)
    have hlogA_pos : 0 < Real.log A_i := hlogA₀_pos.trans_le hlogA_ge
    have hlogB_pos : 0 < Real.log B_i := hlogA_pos.trans_le (Real.log_le_log (by linarith) hAB.le)
    have hFsub : ∀ p ∈ F, p ∈ Q ∧ A_i ≤ (p : ℝ) ∧ (p : ℝ) ≤ B_i := by
      intro p hp
      have ⟨hpQ, hpA, hplo, hphi⟩ := hF p hp
      have hpp : (0 : ℝ) < (p : ℝ) := by linarith
      refine ⟨hpQ, max_le hpA ?_, ?_⟩
      · have h1 : y₁ / (p : ℝ) ≤ Real.exp v := by
          simpa [Real.exp_log (div_pos hy₁ hpp)] using Real.exp_le_exp.mpr hphi
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos v)]
        linarith [(div_le_iff₀ hpp).mp h1]
      · have h1 : Real.exp u ≤ y₁ / (p : ℝ) := by
          simpa [Real.exp_log (div_pos hy₁ hpp)] using Real.exp_le_exp.mpr hplo
        have h2 : (p : ℝ) * Real.exp u ≤ y₁ := by linarith [(le_div_iff₀ hpp).mp h1]
        calc (p : ℝ) = ((p : ℝ) * Real.exp u) * Real.exp (-u) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ B_i := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hsum := sum_inv_le_primeRecipSumIn_sub_add hA_ge hAB.le F hFsub
    have hpd := (abs_le.mp (abs_sum_inv_primes_in_Ioc_sub_le hQ hA_ge hAB.le)).2
    have hlogBA_le : Real.log B_i - Real.log A_i ≤ v - u := by
      have hlogB_eq : Real.log B_i = Real.log y₁ - u := by
        simp only [B_i, Real.log_mul hy₁.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hlogA_lb : Real.log y₁ - v ≤ Real.log A_i := by
        calc Real.log y₁ - v = Real.log (y₁ * Real.exp (-v)) := by
              rw [Real.log_mul hy₁.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
          _ ≤ Real.log A_i := Real.log_le_log (mul_pos hy₁ (Real.exp_pos _)) (le_max_right _ _)
      linarith
    have hterm1 : δ * Real.log (Real.log B_i / Real.log A_i) ≤ (δ / Real.log A₀) * (v - u) := by
      have hlog1 : Real.log (Real.log B_i / Real.log A_i) ≤
          (Real.log B_i - Real.log A_i) / Real.log A_i := by
        calc Real.log (Real.log B_i / Real.log A_i)
            ≤ Real.log B_i / Real.log A_i - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hlogB_pos hlogA_pos)
          _ = (Real.log B_i - Real.log A_i) / Real.log A_i := by field_simp [hlogA_pos.ne']
      calc δ * Real.log (Real.log B_i / Real.log A_i)
          ≤ δ * ((Real.log B_i - Real.log A_i) / Real.log A_i) :=
            mul_le_mul_of_nonneg_left hlog1 hδ0.le
        _ ≤ δ * ((v - u) / Real.log A₀) := by gcongr
        _ = (δ / Real.log A₀) * (v - u) := by ring
    have hterm2 : (κ + δ) * (1 / Real.log A_i - 1 / Real.log B_i) ≤
        (δ / Real.log A₀) * (v - u) := by
      have hinv : 1 / Real.log A_i - 1 / Real.log B_i ≤ (v - u) / (Real.log A₀) ^ 2 := by
        rw [show 1 / Real.log A_i - 1 / Real.log B_i =
            (Real.log B_i - Real.log A_i) / (Real.log A_i * Real.log B_i) by
          field_simp [hlogA_pos.ne', hlogB_pos.ne']]
        calc (Real.log B_i - Real.log A_i) / (Real.log A_i * Real.log B_i)
            ≤ (v - u) / (Real.log A₀ * Real.log A₀) := by
              refine div_le_div₀ hvu_pos.le hlogBA_le (mul_pos hlogA₀_pos hlogA₀_pos) ?_
              exact mul_le_mul hlogA_ge (hlogA_ge.trans (Real.log_le_log (by linarith) hAB.le))
                hlogA₀_pos.le hlogA_pos.le
          _ = (v - u) / (Real.log A₀) ^ 2 := by rw [sq]
      have hκδ_le : κ + δ ≤ δ * Real.log A₀ := by
        have : 100 * κ ≤ c * Real.log A₀ := by linarith [(div_le_iff₀ hc0).mp hlogA₀]
        have := hQ.2.2.1; have := hQ.2.2.2.1
        nlinarith
      calc (κ + δ) * (1 / Real.log A_i - 1 / Real.log B_i)
          ≤ (κ + δ) * ((v - u) / (Real.log A₀) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (by linarith [hδ0, hQ.2.2.2.1])
        _ ≤ (δ * Real.log A₀) * ((v - u) / (Real.log A₀) ^ 2) := by gcongr
        _ = (δ / Real.log A₀) * (v - u) := by field_simp [hlogA₀_pos.ne']
    have hA_inv : 1 / A_i ≤ 2 / (Real.log A₀) ^ 2 := by
      have hA₀_ge_sq : (Real.log A₀) ^ 2 / 2 ≤ A₀ := by
        have h := Real.pow_div_factorial_le_exp (Real.log A₀) hlogA₀_pos.le 2
        rw [Real.exp_log (by linarith)] at h; norm_num at h; linarith
      calc 1 / A_i ≤ 1 / A₀ := one_div_le_one_div_of_le (by linarith) (le_max_left _ _)
        _ ≤ 1 / ((Real.log A₀) ^ 2 / 2) :=
            one_div_le_one_div_of_le (by positivity) hA₀_ge_sq
        _ = 2 / (Real.log A₀) ^ 2 := by ring
    have hterm3 : 2 * κ / (Real.log A_i) ^ 2 + 1 / A_i ≤ (δ / Real.log A₀) * (v - u) := by
      have h1 : 2 * κ / (Real.log A_i) ^ 2 ≤ 2 * κ / (Real.log A₀) ^ 2 :=
        div_le_div_of_nonneg_left (by linarith [hQ.2.2.2.1]) (sq_pos_of_pos hlogA₀_pos)
          (pow_le_pow_left₀ hlogA₀_pos.le hlogA_ge 2)
      have h2 : 2 * κ + 2 ≤ (1 / 2 : ℝ) * δ * Real.log A₀ := by
        have : 100 * κ ≤ c * Real.log A₀ := by linarith [(div_le_iff₀ hc0).mp hlogA₀]
        have := hQ.2.2.2.1
        nlinarith
      have h3 : (1 / 2 : ℝ) ≤ v - u := by linarith [Real.log_two_gt_d9]
      calc 2 * κ / (Real.log A_i) ^ 2 + 1 / A_i
          ≤ (2 * κ + 2) / (Real.log A₀) ^ 2 := by
            linarith [show (2 * κ + 2) / (Real.log A₀) ^ 2 =
              2 * κ / (Real.log A₀) ^ 2 + 2 / (Real.log A₀) ^ 2 by ring]
        _ ≤ ((1 / 2 : ℝ) * δ * Real.log A₀) / (Real.log A₀) ^ 2 := by gcongr
        _ = (δ / Real.log A₀) * (1 / 2 : ℝ) := by field_simp [hlogA₀_pos.ne']
        _ ≤ (δ / Real.log A₀) * (v - u) :=
            mul_le_mul_of_nonneg_left h3 (div_nonneg hδ0.le hlogA₀_pos.le)
    have h4 : (4 * δ / Real.log A₀) * (v - u) = 4 * ((δ / Real.log A₀) * (v - u)) := by ring
    have hnn : 0 ≤ (δ / Real.log A₀) * (v - u) :=
      mul_nonneg (div_nonneg hδ0.le hlogA₀_pos.le) hvu_pos.le
    linarith

/-- Weighted prime reciprocal sum over primes `p ∈ Q` with `p > P^+(a)` and
`∃ d ∈ a.divisors, y₁ ≤ d * p ≤ 2 * y₁`. -/
lemma sum_inv_mul_log_rpow_primes_le {Q : Set ℕ} {δ κ c y y₁ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hy : 1 ≤ y) (hlogy_lb : 40 * max 4 (Real.exp (100 * κ / c)) ≤ Real.log y)
    (hy₁_lo : y ^ ((3 : ℝ) / 20) ≤ y₁) (hy₁_pos : 0 < y₁)
    {a : ℕ} (ha : a ∈ smoothSquarefreeFinset (2 * y))
    (S_p : Finset ℕ) (hS : ∀ p ∈ S_p, p ∈ Q ∧ a.maxPrimeFac < p ∧
      ∃ d ∈ a.divisors, y₁ ≤ (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y₁) :
    ∑ p ∈ S_p, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ) ≤
      16 * divisorPropinquity a /
        (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ) := by
  have ha' := mem_smoothSquarefreeFinset_iff.mp ha
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha'.1
  let A₀ := max (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ)
  have hA₀_lb : max 4 (Real.exp (100 * κ / c)) ≤ A₀ := by
    have h1 := log_y_div_40_le_max hy ha
    linarith
  have hA₀_ge4 : 4 ≤ A₀ := (le_max_left _ _).trans hA₀_lb
  have hA₀_ge2 : 2 ≤ A₀ := by linarith
  have hlogA₀ : 100 * κ / c ≤ Real.log A₀ := by
    calc 100 * κ / c = Real.log (Real.exp (100 * κ / c)) := (Real.log_exp _).symm
      _ ≤ Real.log A₀ := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hA₀_lb)
  have hlogA₀_pos : 0 < Real.log A₀ := Real.log_pos (by linarith)
  have hp_ge_A₀ : ∀ p ∈ S_p, A₀ ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpQ, hp_gt, d, hd, hlo, hhi⟩ := hS p hp
    have hda : (d : ℝ) ≤ (a : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd ha'.1 (Nat.dvd_of_mem_divisors hd))
    have h1 : y ^ ((3 : ℝ) / 20) / (a : ℝ) ≤ (p : ℝ) := by
      rw [div_le_iff₀ ha0]
      calc y ^ ((3 : ℝ) / 20) ≤ y₁ := hy₁_lo
        _ ≤ (d : ℝ) * (p : ℝ) := hlo
        _ ≤ (a : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hda (Nat.cast_nonneg p)
        _ = (p : ℝ) * (a : ℝ) := mul_comm _ _
    exact max_le h1 (Nat.cast_le.mpr hp_gt.le)
  have hp_in_Icc : ∀ p ∈ S_p,
      Real.log (y₁ / (p : ℝ)) ∈
        ⋃ d ∈ a.divisors, Set.Icc (Real.log (d : ℝ) - Real.log 2) (Real.log (d : ℝ)) := by
    intro p hp
    obtain ⟨_, _, d, hd, hlo, hhi⟩ := hS p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by linarith) (hp_ge_A₀ p hp)
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    refine Set.mem_iUnion₂.mpr ⟨d, hd, ?_, ?_⟩
    · have h1 : (d : ℝ) / 2 ≤ y₁ / (p : ℝ) := by
        rw [div_le_div_iff₀ two_pos hp0]; linarith
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_div hd0.ne' two_ne_zero] at h2
    · exact Real.log_le_log (div_pos hy₁_pos hp0) ((div_le_iff₀ hp0).mpr hlo)
  obtain ⟨L, hL_width, hL_Icc, hL_sum⟩ := exists_disjoint_Ioc_decomp ha'.1
  have hsum_inv : ∑ p ∈ S_p, (1 : ℝ) / (p : ℝ) ≤
      (4 * δ / Real.log A₀) * divisorPropinquity a := by
    have hcover : ∀ p ∈ S_p, ∃ uv ∈ L,
        uv.1 ≤ Real.log (y₁ / (p : ℝ)) ∧ Real.log (y₁ / (p : ℝ)) ≤ uv.2 := by
      intro p hp
      have hmem := hp_in_Icc p hp
      rw [hL_Icc] at hmem
      simpa only [Set.mem_iUnion, Set.mem_Icc, exists_prop] using hmem
    have hle_list : ∀ (M : List (ℝ × ℝ)) (T : Finset ℕ),
        (∀ p ∈ T, p ∈ S_p) →
        (∀ p ∈ T, ∃ uv ∈ M, uv.1 ≤ Real.log (y₁ / (p : ℝ)) ∧ Real.log (y₁ / (p : ℝ)) ≤ uv.2) →
        (∀ uv ∈ M, Real.log 2 ≤ uv.2 - uv.1) →
        ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤
          (4 * δ / Real.log A₀) * (M.map fun uv ↦ uv.2 - uv.1).sum := by
      intro M
      induction M with
      | nil =>
        intro T _ hcov _
        have hTe : T = ∅ := by
          ext p; simp only [Finset.notMem_empty, iff_false]
          intro hp; obtain ⟨_, hmem, _⟩ := hcov p hp; simp at hmem
        rw [hTe, Finset.sum_empty]; simp
      | cons uv M ih =>
        intro T hTS hcov hMw
        let P : ℕ → Prop := fun p ↦
          uv.1 ≤ Real.log (y₁ / (p : ℝ)) ∧ Real.log (y₁ / (p : ℝ)) ≤ uv.2
        let T₁ := T.filter P
        let T₂ := T.filter fun p ↦ ¬ P p
        rw [← Finset.sum_filter_add_sum_filter_not T P]
        have h1 : ∑ p ∈ T₁, (1 : ℝ) / (p : ℝ) ≤ (4 * δ / Real.log A₀) * (uv.2 - uv.1) :=
          sum_inv_primes_in_comp_le hQ hc0 hcδ hA₀_ge2 hlogA₀ hy₁_pos
            (hMw uv List.mem_cons_self) T₁ fun p hp ↦
              ⟨(hS p (hTS p (Finset.mem_filter.mp hp).1)).1,
               hp_ge_A₀ p (hTS p (Finset.mem_filter.mp hp).1),
               (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2⟩
        have h2 : ∑ p ∈ T₂, (1 : ℝ) / (p : ℝ) ≤
            (4 * δ / Real.log A₀) * (M.map fun uv ↦ uv.2 - uv.1).sum := by
          refine ih T₂ (fun p hp ↦ hTS p (Finset.mem_filter.mp hp).1) (fun p hp ↦ ?_)
            (fun q hq ↦ hMw q (List.mem_cons_of_mem _ hq))
          obtain ⟨q, hq_mem, hq⟩ := hcov p (Finset.mem_filter.mp hp).1
          rcases List.mem_cons.mp hq_mem with rfl | hqM
          · exact absurd hq (Finset.mem_filter.mp hp).2
          · exact ⟨q, hqM, hq⟩
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add h1 h2
    rw [← hL_sum]
    exact hle_list L S_p (fun _ h ↦ h) hcover hL_width
  have hlog_step : ∑ p ∈ S_p, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ) ≤
      (1 / (Real.log A₀) ^ δ) * ∑ p ∈ S_p, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpA := hp_ge_A₀ p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp : Real.log A₀ ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hpA
    have hrpow : (Real.log A₀) ^ δ ≤ (Real.log (p : ℝ)) ^ δ :=
      Real.rpow_le_rpow hlogA₀_pos.le hlogp hQ.2.1.le
    calc (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ)
        ≤ (1 : ℝ) / ((p : ℝ) * (Real.log A₀) ^ δ) := by gcongr
      _ = (1 / (Real.log A₀) ^ δ) * ((1 : ℝ) / (p : ℝ)) := by ring
  have hD_le : Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ)) ≤
      2 * Real.log A₀ := by
    have hsum_le : y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ) ≤ A₀ ^ 2 := by
      have h1 : y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ) ≤ 2 * A₀ := by
        linarith [le_max_left (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ),
          le_max_right (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ)]
      nlinarith
    have hpos : 0 < y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ) := by
      have : (1 : ℝ) ≤ (a.maxPrimeFac : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_maxPrimeFac_iff.mpr ha'.1)
      have : 0 ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) :=
        div_nonneg (Real.rpow_nonneg (by linarith) _) ha0.le
      linarith
    calc Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))
        ≤ Real.log (A₀ ^ 2) := Real.log_le_log hpos hsum_le
      _ = 2 * Real.log A₀ := by rw [Real.log_pow]; norm_num
  have hD_pos : 0 < Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ)) := by
    have hge : A₀ ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ) := by
      have : 0 ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) :=
        div_nonneg (Real.rpow_nonneg (by linarith) _) ha0.le
      have : (0 : ℝ) ≤ (a.maxPrimeFac : ℝ) := Nat.cast_nonneg _
      exact max_le (by linarith) (by linarith)
    exact Real.log_pos (by linarith)
  have hD_pow : (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ) ≤
      4 * (Real.log A₀) ^ (1 + δ) := by
    have h1 := Real.rpow_le_rpow hD_pos.le hD_le (by linarith [hQ.2.1] : (0 : ℝ) ≤ 1 + δ)
    rw [Real.mul_rpow two_pos.le hlogA₀_pos.le] at h1
    have h2 : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
      calc (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hQ.2.2.1])
        _ = 4 := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlogA₀_pos.le _))
  have hnn : 0 ≤ divisorPropinquity a := divisorPropinquity_nonneg a
  calc ∑ p ∈ S_p, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ)
      ≤ (1 / (Real.log A₀) ^ δ) * ((4 * δ / Real.log A₀) * divisorPropinquity a) :=
        hlog_step.trans (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
    _ = 4 * δ * divisorPropinquity a / (Real.log A₀) ^ (1 + δ) := by
        rw [Real.rpow_add hlogA₀_pos, Real.rpow_one]; ring
    _ ≤ 4 * divisorPropinquity a / (Real.log A₀) ^ (1 + δ) := by
        have hδ1 : δ ≤ 1 := hQ.2.2.1
        exact div_le_div_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hlogA₀_pos.le _)
    _ ≤ 16 * divisorPropinquity a /
          (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogA₀_pos _) (Real.rpow_pos_of_pos hD_pos _)]
        nlinarith

/-! ### Step B: Squarefree/Squarefull Decomposition and Elementary Reciprocal Sums -/

/-- A positive integer is squarefull if every prime factor appears with exponent at least `2`. -/
def isSquarefull (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p

/-- Characterization of `isSquarefull`. -/
@[simp]
lemma isSquarefull_iff {m : ℕ} :
    isSquarefull m ↔ 1 ≤ m ∧ ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p := Iff.rfl

/-- The squarefull part of a natural number `n`, obtained as the product of prime powers
`p ^ (n.factorization p)` with exponent at least `2`. -/
def squarefullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ n.factorization p = 1), p ^ n.factorization p

private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) {ι : Type*} {s : Finset ι}
    {f : ι → ℕ} (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- Every positive integer `n` factors as `n = n' * squarefullPart n` with `n'` squarefree,
`squarefullPart n` squarefull, and `Nat.Coprime n' (squarefullPart n)`. -/
lemma nat_split_squarefree_squarefullPart {n : ℕ} (hn : 1 ≤ n) :
    ∃ n' : ℕ, n = n' * squarefullPart n ∧ Squarefree n' ∧
      isSquarefull (squarefullPart n) ∧ Nat.Coprime n' (squarefullPart n) := by
  let S₁ := n.primeFactors.filter fun p ↦ n.factorization p = 1
  let S₂ := n.primeFactors.filter fun p ↦ ¬ n.factorization p = 1
  let n' := ∏ p ∈ S₁, p
  let n'' := squarefullPart n
  have hn0 : n ≠ 0 := by omega
  have hprod : n = n' * n'' := by
    have h1 := (Nat.prod_factorization_pow_eq_self hn0).symm
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ n.factorization p = 1)] at h1
    rw [h1]; congr 1
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, pow_one]
  have hsqf : Squarefree n' := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_) fun p hp ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime.squarefree
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq)
  have hn''_pos : 1 ≤ n'' :=
    Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hsqfull : isSquarefull n'' := by
    refine ⟨hn''_pos, fun q hq ↦ ?_⟩
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hpS₂, hqp⟩ := prime_dvd_finset_prod hqP hq_dvd
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS₂).1
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp (hqP.dvd_of_dvd_pow hqp)
    subst hqp_eq
    have hge2 : 2 ≤ n.factorization q := by
      have hne1 := (Finset.mem_filter.mp hpS₂).2
      have hmem_supp : q ∈ n.factorization.support := by
        rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hpS₂).1
      have hne0 : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hmem_supp
      omega
    have hpow_dvd : q ^ n.factorization q ∣ n'' := Finset.dvd_prod_of_mem _ hpS₂
    exact hge2.trans ((hqP.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd)
  have hcop : Nat.Coprime n' n'' := by
    refine Nat.coprime_prod_left_iff.mpr fun p₁ hp₁ ↦
      Nat.coprime_prod_right_iff.mpr fun p₂ hp₂ ↦ ?_
    have hne : p₁ ≠ p₂ := fun h ↦
      (Finset.mem_filter.mp hp₂).2 (h ▸ (Finset.mem_filter.mp hp₁).2)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₂).1)).mpr hne).pow_right _
  exact ⟨n', hprod, hsqf, hsqfull, hcop⟩

private lemma squarefull_eq_sq_mul_cube {m : ℕ} (hm : isSquarefull m) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ m = u ^ 2 * v ^ 3 := by
  let u := ∏ p ∈ m.primeFactors,
    p ^ (if m.factorization p % 2 = 0 then m.factorization p / 2 else (m.factorization p - 3) / 2)
  let v := ∏ p ∈ m.primeFactors, p ^ (if m.factorization p % 2 = 0 then 0 else 1)
  have hu : 1 ≤ u := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hv : 1 ≤ v := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨u, v, hu, hv, ?_⟩
  have hm0 : m ≠ 0 := by have := hm.1; omega
  calc m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hm0).symm
    _ = ∏ p ∈ m.primeFactors,
          (p ^ (if m.factorization p % 2 = 0 then m.factorization p / 2
            else (m.factorization p - 3) / 2)) ^ 2 *
          (p ^ (if m.factorization p % 2 = 0 then 0 else 1)) ^ 3 := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [← pow_mul, ← pow_mul, ← pow_add]
        have hge2 := hm.2 p hp
        congr 1; split_ifs with h <;> omega
    _ = u ^ 2 * v ^ 3 := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow]

private lemma sum_inv_sq_Icc_shift (a : ℕ) (ha : 2 ≤ a) :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc a (a + n), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      1 / ((a : ℝ) - 1) - 1 / ((a + n : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have ha0 : (0 : ℝ) < (a : ℝ) := by positivity
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha; linarith
    rw [show 1 / ((a : ℝ) - 1) - 1 / (a : ℝ) = 1 / ((a : ℝ) * ((a : ℝ) - 1)) by
      field_simp [ha0.ne', ha1.ne']; ring]
    rw [sq]; exact one_div_le_one_div_of_le (mul_pos ha0 ha1) (by nlinarith)
  | succ n ih =>
    have hsplit : Finset.Icc a (a + (n + 1)) = insert (a + n + 1) (Finset.Icc a (a + n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + n + 1 ∉ Finset.Icc a (a + n) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / ((a + n + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((a + n : ℕ) : ℝ) - 1 / ((a + n + 1 : ℕ) : ℝ) := by
      have h0 : (0 : ℝ) < ((a + n : ℕ) : ℝ) := by positivity
      have h1 : (0 : ℝ) < ((a + n + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((a + n + 1 : ℕ) : ℝ) = ((a + n : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [show 1 / ((a + n : ℕ) : ℝ) - 1 / ((a + n + 1 : ℕ) : ℝ) =
          1 / (((a + n : ℕ) : ℝ) * ((a + n + 1 : ℕ) : ℝ)) by
        field_simp [h0.ne', h1.ne']; linarith]
      rw [sq]; exact one_div_le_one_div_of_le (mul_pos h0 h1) (by nlinarith)
    have hcast : ((a + (n + 1) : ℕ) : ℝ) = ((a + n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    linarith

private lemma sum_inv_sq_Icc_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  rcases lt_or_ge b a with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · rcases eq_or_lt_of_le ha with rfl | hgt
    · rcases eq_or_lt_of_le hge with rfl | hb2
      · norm_num
      · have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h2 := sum_inv_sq_Icc_shift 2 le_rfl (b - 2)
        rw [show 2 + (b - 2) = b by omega] at h2
        norm_num at h2 ⊢
        have hb0 : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
        linarith
    · have h2 := sum_inv_sq_Icc_shift a (by omega) (b - a)
      rw [show a + (b - a) = b by omega] at h2
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
      have h1 : 1 / ((a : ℝ) - 1) ≤ 2 / (a : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have hb0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
      linarith

private lemma sum_inv_three_halves_Icc_le (b : ℕ) :
    ∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
  have hshift : ∀ n : ℕ, ∑ k ∈ Finset.Icc 2 (2 + n), (1 : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) ≤
      2 - 2 / Real.sqrt ((2 + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' two_pos.le (by norm_num)]; norm_num
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, h32]
      rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) h2pos.ne']
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt two_pos.le]
      nlinarith
    | succ n ih =>
      have hsplit : Finset.Icc 2 (2 + (n + 1)) = insert (2 + n + 1) (Finset.Icc 2 (2 + n)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      let u : ℝ := ((2 + n : ℕ) : ℝ)
      let v : ℝ := ((2 + n + 1 : ℕ) : ℝ)
      have hu0 : 0 < u := by positivity
      have hv0 : 0 < v := by positivity
      have hv_eq : v = u + 1 := by simp only [u, v]; push_cast; ring
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
      have hsu_le : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt (by linarith)
      have hv32 : v ^ ((3 : ℝ) / 2) = v * Real.sqrt v := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hv0.le (by norm_num)]; norm_num
      have hstep : 1 / v ^ ((3 : ℝ) / 2) ≤ 2 / Real.sqrt u - 2 / Real.sqrt v := by
        rw [hv32]
        have hdiff : 2 / Real.sqrt u - 2 / Real.sqrt v =
            2 / (Real.sqrt u * Real.sqrt v * (Real.sqrt v + Real.sqrt u)) := by
          have hsum_pos : 0 < Real.sqrt v + Real.sqrt u := by linarith
          field_simp [hsu.ne', hsv.ne', hsum_pos.ne']
          nlinarith [Real.sq_sqrt hu0.le, Real.sq_sqrt hv0.le]
        rw [hdiff, div_le_div_iff₀ (mul_pos hv0 hsv) (by positivity)]
        have hmul : Real.sqrt u * (Real.sqrt v + Real.sqrt u) ≤ 2 * v := by
          nlinarith [Real.sq_sqrt hv0.le, Real.sq_sqrt hu0.le]
        nlinarith
      have hcast : ((2 + (n + 1) : ℕ) : ℝ) = v := by simp only [v]; push_cast; ring
      change 1 / v ^ ((3 : ℝ) / 2) + _ ≤ 2 - 2 / Real.sqrt ((2 + (n + 1) : ℕ) : ℝ)
      rw [hcast]
      linarith
  rcases Nat.lt_or_ge b 1 with h0 | h1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · rcases eq_or_lt_of_le h1 with rfl | hb2
    · norm_num
    · have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h2 := hshift (b - 2)
      rw [show 2 + (b - 2) = b by omega] at h2
      have : 0 ≤ 2 / Real.sqrt (b : ℝ) := by positivity
      norm_num at h2 ⊢; linarith

/-- Tail bound for the reciprocal sum of squarefull integers exceeding `T ≥ 1`. -/
lemma sum_inv_squarefull_tail_le {T : ℝ} (hT : 1 ≤ T) (M : ℕ) :
    ∑ m ∈ @Finset.filter ℕ (fun m ↦ isSquarefull m ∧ T < (m : ℝ))
        (Classical.decPred _) (Finset.Icc 1 M), (1 : ℝ) / (m : ℝ) ≤
      8 / T ^ ((1 : ℝ) / 4) := by
  classical
  let S := @Finset.filter ℕ (fun m ↦ isSquarefull m ∧ T < (m : ℝ))
    (Classical.decPred _) (Finset.Icc 1 M)
  let U := ⌊T ^ ((1 : ℝ) / 4)⌋₊ + 1
  let V := ⌊T ^ ((1 : ℝ) / 6)⌋₊ + 1
  have hT0 : 0 < T := by linarith
  have hU_gt : T ^ ((1 : ℝ) / 4) < (U : ℝ) := by
    simpa [U, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T ^ ((1 : ℝ) / 4))
  have hV_gt : T ^ ((1 : ℝ) / 6) < (V : ℝ) := by
    simpa [V, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (T ^ ((1 : ℝ) / 6))
  let Aset := Finset.Icc U M ×ˢ Finset.Icc 1 M
  let Bset := Finset.Icc 1 M ×ˢ Finset.Icc V M
  let sqCube : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 2 * p.2 ^ 3
  have hsub : S ⊆ (Aset ∪ Bset).image sqCube := by
    intro m hm
    have ⟨hI, hsq, hTm⟩ := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hm
    obtain ⟨u, v, hu1, hv1, rfl⟩ := squarefull_eq_sq_mul_cube hsq
    have huM : u ≤ M := by
      have hle := (Finset.mem_Icc.mp hI).2
      have : u ≤ u ^ 2 * v ^ 3 := by nlinarith [pow_pos (by omega : 0 < v) 3]
      omega
    have hvM : v ≤ M := by
      have hle := (Finset.mem_Icc.mp hI).2
      have : v ≤ u ^ 2 * v ^ 3 := by
        have hv2 : 1 ≤ v ^ 2 := by nlinarith
        have hv3 : v ≤ v ^ 3 := by nlinarith [show v ^ 3 = v * v ^ 2 by ring]
        have hu2 : 1 ≤ u ^ 2 := by nlinarith
        nlinarith
      omega
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_union.mpr ?_, rfl⟩
    by_cases hu : T ^ ((1 : ℝ) / 4) < (u : ℝ)
    · left
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, huM⟩, Finset.mem_Icc.mpr ⟨hv1, hvM⟩⟩
      have : ⌊T ^ ((1 : ℝ) / 4)⌋₊ < u := (Nat.floor_lt (Real.rpow_nonneg hT0.le _)).mpr hu
      omega
    · right
      push Not at hu
      have hv : T ^ ((1 : ℝ) / 6) < (v : ℝ) := by
        by_contra hvle; push Not at hvle
        have h1 : ((u : ℝ) ^ 2) * ((v : ℝ) ^ 3) ≤ T := by
          have h2 : (u : ℝ) ^ 2 ≤ T ^ ((1 : ℝ) / 2) := by
            calc (u : ℝ) ^ 2 ≤ (T ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg u) hu 2
              _ = T ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
          have h3 : (v : ℝ) ^ 3 ≤ T ^ ((1 : ℝ) / 2) := by
            calc (v : ℝ) ^ 3 ≤ (T ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg v) hvle 3
              _ = T ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
          calc (u : ℝ) ^ 2 * (v : ℝ) ^ 3 ≤ T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 2) :=
                mul_le_mul h2 h3 (by positivity) (by positivity)
            _ = T := by rw [← Real.rpow_add hT0]; norm_num
        have hcast : ((u ^ 2 * v ^ 3 : ℕ) : ℝ) = (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by push_cast; ring
        linarith
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huM⟩, Finset.mem_Icc.mpr ⟨?_, hvM⟩⟩
      have : ⌊T ^ ((1 : ℝ) / 6)⌋₊ < v := (Nat.floor_lt (Real.rpow_nonneg hT0.le _)).mpr hv
      omega
  have h1 : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤
      ∑ p ∈ Aset, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3) +
      ∑ p ∈ Bset, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3) := by
    have hunion :
        ∑ p ∈ Aset ∪ Bset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) ≤
          ∑ p ∈ Aset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) +
          ∑ p ∈ Bset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) := by
      have hEq := Finset.sum_union_inter (s₁ := Aset) (s₂ := Bset)
        (f := fun p : ℕ × ℕ ↦ (1 : ℝ) / ((sqCube p : ℕ) : ℝ))
      have hnn : 0 ≤ ∑ p ∈ Aset ∩ Bset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ (Aset ∪ Bset).image sqCube, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ p ∈ Aset ∪ Bset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ ≤ ∑ p ∈ Aset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) +
          ∑ p ∈ Bset, (1 : ℝ) / ((sqCube p : ℕ) : ℝ) := hunion
      _ = _ := by
          congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by simp only [sqCube]; push_cast; ring
  have hA_bound : ∑ p ∈ Aset, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3) ≤
      4 / T ^ ((1 : ℝ) / 4) := by
    rw [Finset.sum_product]
    calc ∑ u ∈ Finset.Icc U M, ∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / ((u : ℝ) ^ 2 * (v : ℝ) ^ 3)
        = (∑ u ∈ Finset.Icc U M, (1 : ℝ) / (u : ℝ) ^ 2) *
            (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / (v : ℝ) ^ 3) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ (2 / (U : ℝ)) * (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / (v : ℝ) ^ 2) := by
          refine mul_le_mul (sum_inv_sq_Icc_le (by omega) M) (Finset.sum_le_sum fun v hv ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hv).1
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ ≤ (2 / T ^ ((1 : ℝ) / 4)) * (2 / (1 : ℝ)) := by
          refine mul_le_mul (div_le_div_of_nonneg_left two_pos.le (by positivity) hU_gt.le)
            (by simpa using sum_inv_sq_Icc_le le_rfl M)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 4 / T ^ ((1 : ℝ) / 4) := by ring
  have hB_bound : ∑ p ∈ Bset, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3) ≤
      4 / T ^ ((1 : ℝ) / 4) := by
    rw [Finset.sum_product]
    have hV_sum : ∑ v ∈ Finset.Icc V M, (1 : ℝ) / (v : ℝ) ^ 3 ≤ 2 / T ^ ((1 : ℝ) / 4) := by
      calc ∑ v ∈ Finset.Icc V M, (1 : ℝ) / (v : ℝ) ^ 3
          ≤ (1 / (V : ℝ)) * ∑ v ∈ Finset.Icc V M, (1 : ℝ) / (v : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
            have hvV : (V : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hv).1
            have hV0 : (0 : ℝ) < (V : ℝ) := by positivity
            rw [show (1 : ℝ) / (v : ℝ) ^ 3 = (1 / (v : ℝ)) * (1 / (v : ℝ) ^ 2) by ring]
            gcongr
        _ ≤ (1 / (V : ℝ)) * (2 / (V : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (by omega) M) (by positivity)
        _ = 2 / (V : ℝ) ^ 2 := by ring
        _ ≤ 2 / (T ^ ((1 : ℝ) / 6)) ^ 2 :=
            div_le_div_of_nonneg_left two_pos.le (by positivity)
              (pow_le_pow_left₀ (by positivity) hV_gt.le 2)
        _ = 2 / T ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
        _ ≤ 2 / T ^ ((1 : ℝ) / 4) :=
            div_le_div_of_nonneg_left two_pos.le (by positivity)
              (Real.rpow_le_rpow_of_exponent_le hT (by norm_num))
    calc ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc V M, (1 : ℝ) / ((u : ℝ) ^ 2 * (v : ℝ) ^ 3)
        = (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ) ^ 2) *
            (∑ v ∈ Finset.Icc V M, (1 : ℝ) / (v : ℝ) ^ 3) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ (2 / (1 : ℝ)) * (2 / T ^ ((1 : ℝ) / 4)) :=
          mul_le_mul (by simpa using sum_inv_sq_Icc_le le_rfl M) hV_sum
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 4 / T ^ ((1 : ℝ) / 4) := by ring
  calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ)
      ≤ ∑ p ∈ Aset, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3) +
          ∑ p ∈ Bset, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3) := h1
    _ ≤ 4 / T ^ ((1 : ℝ) / 4) + 4 / T ^ ((1 : ℝ) / 4) := add_le_add hA_bound hB_bound
    _ = 8 / T ^ ((1 : ℝ) / 4) := by ring

/-- Uniform absolute bound for `∑_{m ≤ M, isSquarefull m} τ(m) / m`. -/
lemma exists_sum_card_divisors_div_squarefull_le :
    ∃ C_sf : ℝ, 0 < C_sf ∧ ∀ M : ℕ,
      ∑ m ∈ @Finset.filter ℕ isSquarefull (Classical.decPred _) (Finset.Icc 1 M),
        (m.divisors.card : ℝ) / (m : ℝ) ≤ C_sf := by
  classical
  obtain ⟨C_d, hC_d, htau⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨6 * C_d, by positivity, fun M ↦ ?_⟩
  let S := @Finset.filter ℕ isSquarefull (Classical.decPred _) (Finset.Icc 1 M)
  let P := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let sqCube : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 2 * p.2 ^ 3
  have hsub : S ⊆ P.image sqCube := by
    intro m hm
    have ⟨hI, hsq⟩ := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hm
    obtain ⟨u, v, hu1, hv1, rfl⟩ := squarefull_eq_sq_mul_cube hsq
    have hle := (Finset.mem_Icc.mp hI).2
    have huM : u ≤ M := by
      have : u ≤ u ^ 2 * v ^ 3 := by nlinarith [pow_pos (by omega : 0 < v) 3]
      omega
    have hvM : v ≤ M := by
      have hle := (Finset.mem_Icc.mp hI).2
      have : v ≤ u ^ 2 * v ^ 3 := by
        have hv2 : 1 ≤ v ^ 2 := by nlinarith
        have hv3 : v ≤ v ^ 3 := by nlinarith [show v ^ 3 = v * v ^ 2 by ring]
        have hu2 : 1 ≤ u ^ 2 := by nlinarith
        nlinarith
      omega
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hu1, huM⟩, Finset.mem_Icc.mpr ⟨hv1, hvM⟩⟩, rfl⟩
  calc ∑ m ∈ S, (m.divisors.card : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ S, C_d * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by
          have := (Finset.mem_Icc.mp
            ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hm).1).1
          omega)
        calc (m.divisors.card : ℝ) / (m : ℝ)
            ≤ (C_d * (m : ℝ) ^ ((1 : ℝ) / 4)) / (m : ℝ) :=
              div_le_div_of_nonneg_right (htau m) hm0.le
          _ = C_d * (m : ℝ) ^ (-(3 : ℝ) / 4) := by
              rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (m : ℝ),
                ← Real.rpow_add hm0]; norm_num
    _ ≤ C_d * ∑ m ∈ P.image sqCube, (m : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) hC_d.le
    _ ≤ C_d * ∑ p ∈ P, ((sqCube p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity) hC_d.le
    _ ≤ C_d * ((∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ) ^ ((3 : ℝ) / 2)) *
        (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / (v : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_d.le
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hu).1
        have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hv).1
        have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
        have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
        have hcast : ((sqCube (u, v) : ℕ) : ℝ) = (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by
          simp only [sqCube]; push_cast; ring
        rw [hcast, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (u : ℝ), ← Real.rpow_natCast (v : ℝ),
          ← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le]
        have h1 : (u : ℝ) ^ ((2 : ℕ) * (-(3 : ℝ) / 4)) = 1 / (u : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [one_div, ← Real.rpow_neg hu0.le]; congr 1; norm_num
        have h2 : (v : ℝ) ^ ((3 : ℕ) * (-(3 : ℝ) / 4)) ≤ 1 / (v : ℝ) ^ 2 := by
          rw [one_div, ← Real.rpow_natCast (v : ℝ), ← Real.rpow_neg hv0.le]
          exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ C_d * (3 * (2 / (1 : ℝ))) := by
        gcongr
        · exact sum_inv_three_halves_Icc_le M
        · simpa using sum_inv_sq_Icc_le le_rfl M
    _ = 6 * C_d := by ring

/-! ### Step C Helpers: Large-Prime Squarefree Sums -/

/-- Reciprocal sum over squarefree integers `b ∈ S_Q ∩ [1, x₁]` all of whose prime factors
exceed `p`. -/
lemma sum_inv_squarefree_large_primes_le {Q : Set ℕ} {δ κ c x₁ x : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hx₁ : 0 ≤ x₁) (hx₁_le : x₁ ≤ x) (hx_ge : 2 ≤ x)
    {p : ℕ} (hp_ge : 2 ≤ (p : ℝ)) (hp_le : (p : ℝ) ≤ x)
    (hlogp : 100 * κ / c ≤ Real.log (p : ℝ))
    (S_b : Finset ℕ)
    (hSb : ∀ b ∈ S_b, b ∈ restrictedInts Q ∧ Squarefree b ∧ (b : ℝ) ≤ x₁ ∧
      ∀ r ∈ b.primeFactors, p < r) :
    ∑ b ∈ S_b, (1 : ℝ) / (b : ℝ) ≤
      Real.exp 1 * ((Real.log x) ^ δ / (Real.log (p : ℝ)) ^ δ) := by
  classical
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_two.trans_le hp_ge)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx_ge)
  have hlog_px : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hp_le
  let P_p := (Finset.Icc 1 ⌊x₁⌋₊).filter fun r ↦ r ∈ Q ∧ p < r
  have hprod_bound : ∑ b ∈ S_b, (1 : ℝ) / (b : ℝ) ≤
      Real.exp (∑ r ∈ P_p, (1 : ℝ) / (r : ℝ)) := by
    have hinj : Set.InjOn (fun b : ℕ ↦ b.primeFactors) (S_b : Set ℕ) := by
      intro b₁ h₁ b₂ h₂ heq
      dsimp only at heq
      rw [← Nat.prod_primeFactors_of_squarefree (hSb b₁ h₁).2.1,
        ← Nat.prod_primeFactors_of_squarefree (hSb b₂ h₂).2.1, heq]
    have hsub : S_b.image (fun b : ℕ ↦ b.primeFactors) ⊆ P_p.powerset := by
      intro s hs
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      refine Finset.mem_powerset.mpr fun r hr ↦ ?_
      have hrP := Nat.prime_of_mem_primeFactors hr
      have hrb : r ≤ b := Nat.le_of_dvd (mem_restrictedInts_iff.mp (hSb b hb).1).1
        (Nat.dvd_of_mem_primeFactors hr)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hrP.pos, Nat.le_floor ((Nat.cast_le.mpr hrb).trans (hSb b hb).2.2.1)⟩,
         (mem_restrictedInts_iff.mp (hSb b hb).1).2 r hr, (hSb b hb).2.2.2 r hr⟩
    calc ∑ b ∈ S_b, (1 : ℝ) / (b : ℝ)
        = ∑ b ∈ S_b, ∏ r ∈ b.primeFactors, (1 : ℝ) / (r : ℝ) := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
            Nat.prod_primeFactors_of_squarefree (hSb b hb).2.1]
      _ = ∑ s ∈ (S_b.image fun b : ℕ ↦ b.primeFactors), ∏ r ∈ s, (1 : ℝ) / (r : ℝ) :=
          (Finset.sum_image (f := fun s : Finset ℕ ↦ ∏ r ∈ s, (1 : ℝ) / (r : ℝ)) hinj).symm
      _ ≤ ∑ s ∈ P_p.powerset, ∏ r ∈ s, (1 : ℝ) / (r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ by positivity
      _ = ∏ r ∈ P_p, ((1 : ℝ) / (r : ℝ) + 1) := by
          simpa using (Finset.prod_add (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))
            (g := fun _ : ℕ ↦ (1 : ℝ)) P_p).symm
      _ ≤ ∏ r ∈ P_p, Real.exp ((1 : ℝ) / (r : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦
            Real.add_one_le_exp ((1 : ℝ) / (r : ℝ))
      _ = Real.exp (∑ r ∈ P_p, (1 : ℝ) / (r : ℝ)) := (Real.exp_sum _ _).symm
  rcases lt_or_ge x₁ (p : ℝ) with hlt | hge
  · have hPempty : P_p = ∅ := by
      ext r; simp only [P_p, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hrfl⟩, _, hpr⟩
      have h1 : (r : ℝ) ≤ x₁ := (Nat.cast_le.mpr hrfl).trans (Nat.floor_le hx₁)
      have h2 : (p : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hpr
      linarith
    rw [hPempty, Finset.sum_empty, Real.exp_zero] at hprod_bound
    have hge1 : 1 ≤ (Real.log x) ^ δ / (Real.log (p : ℝ)) ^ δ :=
      (one_le_div (Real.rpow_pos_of_pos hlogp_pos _)).mpr
        (Real.rpow_le_rpow hlogp_pos.le hlog_px hQ.2.1.le)
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact hprod_bound.trans (by nlinarith)
  · have hPeq : P_p = (Finset.Ioc ⌊(p : ℝ)⌋₊ ⌊x₁⌋₊).filter (· ∈ Q) := by
      ext r; simp only [P_p, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
      exact ⟨fun ⟨⟨_, hr2⟩, hrQ, hpr⟩ ↦ ⟨⟨hpr, hr2⟩, hrQ⟩,
        fun ⟨⟨hpr, hr2⟩, hrQ⟩ ↦ ⟨⟨by omega, hr2⟩, hrQ, hpr⟩⟩
    have hsum_eq : ∑ r ∈ P_p, (1 : ℝ) / (r : ℝ) =
        primeRecipSumIn Q x₁ - primeRecipSumIn Q (p : ℝ) := by
      rw [hPeq, ← primeRecipSumIn_sub_eq_sum_Ioc Q hge]
    have hpd := (abs_le.mp (abs_sum_inv_primes_in_Ioc_sub_le hQ hp_ge hge)).2
    have hlogx₁_pos : 0 < Real.log x₁ := hlogp_pos.trans_le (Real.log_le_log (by linarith) hge)
    have herr : 2 * κ / (Real.log (p : ℝ)) ^ 2 +
        (κ + δ) * (1 / Real.log (p : ℝ) - 1 / Real.log x₁) ≤ 1 := by
      have hκ : 2 ≤ κ := hQ.2.2.2.1
      have hδ1 : δ ≤ 1 := hQ.2.2.1
      have h100 : 100 * κ ≤ c * Real.log (p : ℝ) := by linarith [(div_le_iff₀ hc0).mp hlogp]
      have hlogp_ge_10 : 10 * κ ≤ Real.log (p : ℝ) := by
        have hc_le : c ≤ 1 := hcδ.trans hδ1
        nlinarith
      have h1 : 2 * κ / (Real.log (p : ℝ)) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogp_pos)]; nlinarith
      have h2 : (κ + δ) * (1 / Real.log (p : ℝ) - 1 / Real.log x₁) ≤ 1 / 2 := by
        have hpos_inv : 0 ≤ 1 / Real.log x₁ := by positivity
        have h3 : (κ + δ) / Real.log (p : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hlogp_pos]; nlinarith
        calc (κ + δ) * (1 / Real.log (p : ℝ) - 1 / Real.log x₁)
            ≤ (κ + δ) * (1 / Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith [hQ.2.1])
          _ = (κ + δ) / Real.log (p : ℝ) := by ring
          _ ≤ 1 / 2 := h3
      linarith
    calc ∑ b ∈ S_b, (1 : ℝ) / (b : ℝ)
        ≤ Real.exp (δ * Real.log (Real.log x₁ / Real.log (p : ℝ)) + 1) := by
          refine hprod_bound.trans (Real.exp_le_exp.mpr ?_)
          rw [hsum_eq]; linarith
      _ = Real.exp 1 * (Real.log x₁ / Real.log (p : ℝ)) ^ δ := by
          rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos (div_pos hlogx₁_pos hlogp_pos),
            mul_comm δ]
      _ ≤ Real.exp 1 * (Real.log x / Real.log (p : ℝ)) ^ δ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hx₁_le) hlogp_pos.le)
              hQ.2.1.le)
            (Real.exp_pos 1).le
      _ = Real.exp 1 * ((Real.log x) ^ δ / (Real.log (p : ℝ)) ^ δ) := by
          rw [Real.div_rpow hlogx_pos.le hlogp_pos.le]

end Papers.arxiv_2603_19212
