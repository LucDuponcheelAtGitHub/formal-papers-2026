module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.OneStepStabilization
public import PaperLib.Combinatorics.ParkingFunction.MonotoneInversion
public import TauCeti.Combinatorics.Enumerative.Catalan

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Catalan and Exponential Upper Bounds for Stabilization Levels $|S_{n,k}|$

Formalization of Section 6.2 (`Upper bound for |S_{n,k}|`) of `arXiv:2608.24476v2`:

1. **Sorted sequences and injectivity of $(\mathbf{sort}, \Theta)$** (`lem_injectivity`):
   defining `sortSeq σ := σ ∘ Tuple.sort σ`, any two sequences `σ, σ' : Fin n → α` over a
   linear order with `sortSeq σ = sortSeq σ'` and `lehmerTheta σ = lehmerTheta σ'` are equal
   (`eq_of_sortSeq_eq_of_lehmerTheta_eq`). We specialize this to integer sequences
   (`eq_of_sortSeq_eq_of_lehmerThetaInt_eq`) and to `InversionSequence n`
   (`eq_of_sort_eq_of_invSeqTheta_eq`, `injective_sort_pair_invSeqTheta`).
2. **Catalan recurrence upper bound** (`thm:Catalan_bound`): mapping `I_{n, k + 1}` injectively
   into `(monotone inversion sequences) × I_{n, k}` via `σ ↦ (sort σ, invSeqTheta σ)` yields
   $|I_{n, k + 1}| \le C_n \cdot |S_{n, k + 1}|$ (`card_invSeqStabilizeSet_le_catalan_mul`)
   and hence $|S_{n, k}| \le C_n^k = \bigl(\frac{1}{n + 1}\binom{2n}{n}\bigr)^k$ for all
   $n, k \ge 0$ (`card_permStabilizeSet_le_catalan_pow`,
   `card_permStabilizeSet_le_centralBinom_div_pow`).
3. **Exponential upper bound**: combining `card_permStabilizeSet_le_catalan_pow` with
   $C_n \le 4^n$ (`Nat.catalan_le_four_pow`) gives $|S_{n, k}| \le (4^k)^n$ for all $n, k \ge 0$
   (`card_permStabilizeSet_le_four_pow`).

All results are proved under standard Lean axioms.

## Source correspondence

- `v1.tex`, Section 6.2:
  - Definition of $\mathbf{sort}(\sigma)$: `Papers.arxiv_2608_24476.sortSeq`.
  - `\label{lem_injectivity}`:
    `Papers.arxiv_2608_24476.eq_of_sortSeq_eq_of_lehmerTheta_eq`,
    `Papers.arxiv_2608_24476.eq_of_sortSeq_eq_of_lehmerThetaInt_eq`,
    `Papers.arxiv_2608_24476.eq_of_sort_eq_of_invSeqTheta_eq`,
    `Papers.arxiv_2608_24476.injective_sort_pair_invSeqTheta`.
  - `\eqref{eq:sort_Theta}`:
    `Papers.arxiv_2608_24476.card_permStabilizeSet_succ_succ_le_image_mul`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_le_catalan_mul`.
  - `\label{thm:Catalan_bound}`:
    `Papers.arxiv_2608_24476.card_permStabilizeSet_le_catalan_pow`,
    `Papers.arxiv_2608_24476.card_permStabilizeSet_le_centralBinom_div_pow`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_le_catalan_pow`.
  - Section 6.2 exponential bound $|S_{n,k}| \le (4^k)^n$:
    `Papers.arxiv_2608_24476.card_permStabilizeSet_le_four_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics
open Combinatorics.InversionSequence

section SortSequence

/-- Nondecreasing rearrangement $\mathbf{sort}(\sigma)$ of a sequence `σ : Fin n → α` over a
linear order, obtained by precomposing `σ` with `Tuple.sort σ`. -/
@[expose] def sortSeq {n : ℕ} {α : Type*} [LinearOrder α] (σ : Fin n → α) : Fin n → α :=
  σ ∘ Tuple.sort σ

theorem sortSeq_def {n : ℕ} {α : Type*} [LinearOrder α] (σ : Fin n → α) :
    sortSeq σ = σ ∘ Tuple.sort σ := rfl

@[simp, grind =]
theorem val_sortSeq {n : ℕ} {α : Type*} [LinearOrder α] (σ : Fin n → α) (i : Fin n) :
    sortSeq σ i = σ (Tuple.sort σ i) := rfl

/-- The sorted sequence `sortSeq σ` is monotone (nondecreasing). -/
theorem monotone_sortSeq {n : ℕ} {α : Type*} [LinearOrder α] (σ : Fin n → α) :
    Monotone (sortSeq σ) :=
  Tuple.monotone_sort σ

/-- `sortSeq σ` fixes `σ` if and only if `σ` is already monotone. -/
theorem sortSeq_eq_self_iff {n : ℕ} {α : Type*} [LinearOrder α] (σ : Fin n → α) :
    sortSeq σ = σ ↔ Monotone σ := by
  constructor
  · intro h
    rw [← h]
    exact monotone_sortSeq σ
  · intro h
    rw [sortSeq_def, Tuple.sort_eq_refl_iff_monotone.mpr h, Equiv.coe_refl, Function.comp_id]

/-- `List.ofFn (sortSeq σ)` is a permutation of `List.ofFn σ`. -/
theorem list_ofFn_sortSeq_perm {n : ℕ} {α : Type*} [LinearOrder α] (σ : Fin n → α) :
    List.Perm (List.ofFn (sortSeq σ)) (List.ofFn σ) := by
  rw [sortSeq_def]
  exact (Tuple.sort σ).ofFn_comp_perm σ

/-- Two sequences have the same sorted rearrangement if and only if their entry lists are
permutations of one another (same multiset of values). -/
theorem sortSeq_eq_sortSeq_iff_perm {n : ℕ} {α : Type*} [LinearOrder α]
    (σ σ' : Fin n → α) :
    sortSeq σ = sortSeq σ' ↔ List.Perm (List.ofFn σ) (List.ofFn σ') := by
  constructor
  · intro h
    refine (list_ofFn_sortSeq_perm σ).symm.trans ?_
    rw [h]
    exact list_ofFn_sortSeq_perm σ'
  · intro hperm
    have hsorted : List.Perm (List.ofFn (sortSeq σ)) (List.ofFn (sortSeq σ')) :=
      (list_ofFn_sortSeq_perm σ).trans (hperm.trans (list_ofFn_sortSeq_perm σ').symm)
    exact List.ofFn_injective
      (hsorted.eq_of_pairwise' (monotone_sortSeq σ).sortedLE_ofFn.pairwise
        (monotone_sortSeq σ').sortedLE_ofFn.pairwise)

/-- Removing equal final entries from two sequences with equal `sortSeq` preserves equality of
`sortSeq` on the prefixes of length `m`. -/
theorem sortSeq_comp_castSucc_eq_of_last_eq {m : ℕ} {α : Type*} [LinearOrder α]
    {σ σ' : Fin (m + 1) → α} (hsort : sortSeq σ = sortSeq σ')
    (hlast : σ (Fin.last m) = σ' (Fin.last m)) :
    sortSeq (σ ∘ Fin.castSucc) = sortSeq (σ' ∘ Fin.castSucc) := by
  rw [sortSeq_eq_sortSeq_iff_perm] at hsort ⊢
  rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append, hlast]
    at hsort
  exact (List.perm_append_right_iff [σ' (Fin.last m)]).mp hsort

/-- Reordering `σ` into `sortSeq σ` preserves the count of entries strictly below `x`. -/
theorem card_filter_lt_eq_sortSeq {n : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] (σ : Fin n → α) (x : α) :
    #{i : Fin n | σ i < x} = #{k : Fin n | sortSeq σ k < x} := by
  symm
  refine Finset.card_bij (fun k _ ↦ Tuple.sort σ k) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ (Tuple.sort σ).injective h) (fun i hi ↦ ?_)
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2⟩
  · rw [Finset.mem_filter] at hi
    refine ⟨(Tuple.sort σ).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (Tuple.sort σ).apply_symm_apply i⟩
    rw [val_sortSeq, Equiv.apply_symm_apply]
    exact hi.2

/-- Sequences with identical `sortSeq` have the same number of entries strictly below any `x`. -/
theorem card_filter_lt_eq_of_sortSeq_eq {n : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ σ' : Fin n → α}
    (hsort : sortSeq σ = sortSeq σ') (x : α) :
    #{i : Fin n | σ i < x} = #{i : Fin n | σ' i < x} := by
  rw [card_filter_lt_eq_sortSeq σ x, hsort, ← card_filter_lt_eq_sortSeq σ' x]

/-- Compatibility of `Combinatorics.InversionSequence.sort` with `sortSeq` on `ℕ`-valued
coordinates. -/
theorem val_sort_eq_sortSeq {n : ℕ} (σ : InversionSequence n) (i : Fin n) :
    (sort σ i : ℕ) = sortSeq (fun j : Fin n ↦ (σ j : ℕ)) i := by
  rw [val_sort, val_sortSeq]

end SortSequence

section InjectivityLemma

/-- At the final index `Fin.last m`, `lehmerTheta σ (Fin.last m)` counts all entries of `σ`
strictly smaller than `σ (Fin.last m)`. -/
theorem lehmerTheta_last_eq_card_filter_lt {m : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] (σ : Fin (m + 1) → α) :
    (lehmerTheta σ (Fin.last m) : ℕ) = #{i : Fin (m + 1) | σ i < σ (Fin.last m)} := by
  rw [val_lehmerTheta]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hlt
  refine lt_of_le_of_ne (Fin.le_last i) ?_
  rintro rfl
  exact lt_irrefl _ hlt

/-- If two sequences of length `m + 1` have the same multiset of values (`sortSeq σ = sortSeq σ'`)
and agree in the final coordinate of `lehmerTheta`, then their final entries coincide. -/
theorem last_eq_of_sortSeq_eq_of_lehmerTheta_last_eq {m : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ σ' : Fin (m + 1) → α}
    (hsort : sortSeq σ = sortSeq σ')
    (hlast : (lehmerTheta σ (Fin.last m) : ℕ) = (lehmerTheta σ' (Fin.last m) : ℕ)) :
    σ (Fin.last m) = σ' (Fin.last m) := by
  rw [lehmerTheta_last_eq_card_filter_lt, lehmerTheta_last_eq_card_filter_lt] at hlast
  rcases lt_trichotomy (σ (Fin.last m)) (σ' (Fin.last m)) with hlt | heq | hgt
  · exfalso
    have hss :
        (Finset.univ.filter fun i : Fin (m + 1) ↦ σ i < σ (Fin.last m)) ⊂
          Finset.univ.filter fun i : Fin (m + 1) ↦ σ i < σ' (Fin.last m) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans hlt
      · have hmem : Fin.last m ∈ Finset.univ.filter
            fun i : Fin (m + 1) ↦ σ i < σ' (Fin.last m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [← heq] at hmem
        exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hcard := Finset.card_lt_card hss
    rw [card_filter_lt_eq_of_sortSeq_eq hsort (σ' (Fin.last m))] at hcard
    exact hcard.ne hlast
  · exact heq
  · exfalso
    have hss :
        (Finset.univ.filter fun i : Fin (m + 1) ↦ σ' i < σ' (Fin.last m)) ⊂
          Finset.univ.filter fun i : Fin (m + 1) ↦ σ' i < σ (Fin.last m) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans hgt
      · have hmem : Fin.last m ∈ Finset.univ.filter
            fun i : Fin (m + 1) ↦ σ' i < σ (Fin.last m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [← heq] at hmem
        exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hcard := Finset.card_lt_card hss
    rw [card_filter_lt_eq_of_sortSeq_eq hsort.symm (σ (Fin.last m))] at hcard
    exact hcard.ne hlast.symm

/-- Restricting `σ : Fin (m + 1) → α` to its length-`m` prefix commutes with `lehmerTheta`
via `initSeq`. -/
theorem lehmerTheta_comp_castSucc {m : ℕ} {α : Type*} [LT α]
    [DecidableRel ((· < ·) : α → α → Prop)] (σ : Fin (m + 1) → α) :
    lehmerTheta (σ ∘ Fin.castSucc) = initSeq (lehmerTheta σ) := by
  ext i
  rw [val_lehmerTheta, val_initSeq, val_lehmerTheta]
  refine Finset.card_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hj.1, hj.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_lt : k.1 < m := (Fin.lt_def.mp hk.1).trans i.isLt
    refine ⟨⟨k.1, hk_lt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨Fin.lt_def.mpr hk.1, hk.2⟩

/-- `lem_injectivity` (general linear-order form): if `sortSeq σ = sortSeq σ'` and
`lehmerTheta σ = lehmerTheta σ'`, then `σ = σ'`. -/
theorem eq_of_sortSeq_eq_of_lehmerTheta_eq {n : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ σ' : Fin n → α}
    (hsort : sortSeq σ = sortSeq σ') (htheta : lehmerTheta σ = lehmerTheta σ') :
    σ = σ' := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    have hlast_θ : (lehmerTheta σ (Fin.last m) : ℕ) = (lehmerTheta σ' (Fin.last m) : ℕ) :=
      congrArg (fun τ : InversionSequence (m + 1) ↦ (τ (Fin.last m) : ℕ)) htheta
    have hlast : σ (Fin.last m) = σ' (Fin.last m) :=
      last_eq_of_sortSeq_eq_of_lehmerTheta_last_eq hsort hlast_θ
    have hsort_pref : sortSeq (σ ∘ Fin.castSucc) = sortSeq (σ' ∘ Fin.castSucc) :=
      sortSeq_comp_castSucc_eq_of_last_eq hsort hlast
    have htheta_pref : lehmerTheta (σ ∘ Fin.castSucc) = lehmerTheta (σ' ∘ Fin.castSucc) := by
      rw [lehmerTheta_comp_castSucc, lehmerTheta_comp_castSucc, htheta]
    have hpref : σ ∘ Fin.castSucc = σ' ∘ Fin.castSucc := ih hsort_pref htheta_pref
    funext i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    exact congrFun hpref j

/-- Injectivity of `(sortSeq σ, lehmerTheta σ)` on sequences `Fin n → α` over a linear order. -/
theorem injective_sortSeq_pair_lehmerTheta (n : ℕ) (α : Type*) [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] :
    Function.Injective (fun σ : Fin n → α ↦ (sortSeq σ, lehmerTheta σ)) := by
  intro σ σ' h
  rw [Prod.ext_iff] at h
  exact eq_of_sortSeq_eq_of_lehmerTheta_eq h.1 h.2

/-- `lem_injectivity` (integer-sequence form): if `sortSeq σ = sortSeq σ'` and
`lehmerThetaInt σ = lehmerThetaInt σ'`, then `σ = σ'`. -/
theorem eq_of_sortSeq_eq_of_lehmerThetaInt_eq {n : ℕ} {σ σ' : Fin n → ℤ}
    (hsort : sortSeq σ = sortSeq σ') (htheta : lehmerThetaInt σ = lehmerThetaInt σ') :
    σ = σ' := by
  refine eq_of_sortSeq_eq_of_lehmerTheta_eq hsort ?_
  ext i
  have hi := congrFun htheta i
  rw [lehmerThetaInt_apply, lehmerThetaInt_apply] at hi
  exact Int.ofNat.inj hi

/-- `lem_injectivity` on `InversionSequence n`: if `sort σ = sort σ'` and
`invSeqTheta σ = invSeqTheta σ'`, then `σ = σ'`. -/
theorem eq_of_sort_eq_of_invSeqTheta_eq {n : ℕ} {σ σ' : InversionSequence n}
    (hsort : sort σ = sort σ') (htheta : invSeqTheta σ = invSeqTheta σ') :
    σ = σ' := by
  have hsortSeq : sortSeq (fun i : Fin n ↦ (σ i : ℕ)) =
      sortSeq (fun i : Fin n ↦ (σ' i : ℕ)) := by
    funext i
    rw [← val_sort_eq_sortSeq, ← val_sort_eq_sortSeq]
    exact congrArg (fun τ : InversionSequence n ↦ (τ i : ℕ)) hsort
  have hth : lehmerTheta (fun i : Fin n ↦ (σ i : ℕ)) =
      lehmerTheta (fun i : Fin n ↦ (σ' i : ℕ)) := by
    rwa [← invSeqTheta_def, ← invSeqTheta_def]
  have hfun := eq_of_sortSeq_eq_of_lehmerTheta_eq hsortSeq hth
  ext i
  exact congrFun hfun i

/-- Injectivity of `σ ↦ (sort σ, invSeqTheta σ)` on `InversionSequence n`. -/
theorem injective_sort_pair_invSeqTheta (n : ℕ) :
    Function.Injective (fun σ : InversionSequence n ↦ (sort σ, invSeqTheta σ)) := by
  intro σ σ' h
  rw [Prod.ext_iff] at h
  exact eq_of_sort_eq_of_invSeqTheta_eq h.1 h.2

/-- Neither `sort` nor `invSeqTheta` alone is injective on `InversionSequence 3`, whereas the
pair `(sort, invSeqTheta)` separates them. -/
theorem sort_and_invSeqTheta_individually_noninjective_witness :
    let a : InversionSequence 3 := ofBound ![0, 1, 0] (fun i ↦ by fin_cases i <;> decide)
    let b : InversionSequence 3 := ofBound ![0, 0, 1] (fun i ↦ by fin_cases i <;> decide)
    let c : InversionSequence 3 := ofBound ![0, 0, 2] (fun i ↦ by fin_cases i <;> decide)
    (a ≠ b ∧ sort a = sort b ∧ invSeqTheta a ≠ invSeqTheta b) ∧
      (b ≠ c ∧ invSeqTheta b = invSeqTheta c ∧ sort b ≠ sort c) := by
  intro a b c
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro h
    have h1 := congrArg (fun τ : InversionSequence 3 ↦ (τ 1 : ℕ)) h
    simp [a, b] at h1
  · rw [(sort_eq_self_iff b).mpr (by decide : Monotone (fun i : Fin 3 ↦ (b i : ℕ)))]
    exact sort_witness_three.2
  · intro h
    have h1 := congrArg (fun τ : InversionSequence 3 ↦ (τ 1 : ℕ)) h
    simp only [val_invSeqTheta, a, b, val_ofBound] at h1
    revert h1
    decide
  · intro h
    have h2 := congrArg (fun τ : InversionSequence 3 ↦ (τ 2 : ℕ)) h
    simp [b, c] at h2
  · ext i
    simp only [val_invSeqTheta, b, c, val_ofBound]
    fin_cases i <;> decide
  · intro h
    rw [(sort_eq_self_iff b).mpr (by decide : Monotone (fun i : Fin 3 ↦ (b i : ℕ))),
      (sort_eq_self_iff c).mpr (by decide : Monotone (fun i : Fin 3 ↦ (c i : ℕ)))] at h
    have h2 := congrArg (fun τ : InversionSequence 3 ↦ (τ 2 : ℕ)) h
    simp [b, c] at h2

end InjectivityLemma

section CatalanUpperBound

/-- Sorting any subset `S : Finset (InversionSequence n)` produces a subset of monotone
inversion sequences. -/
theorem image_sort_subset_monotone {n : ℕ} (S : Finset (InversionSequence n)) :
    S.image sort ⊆
      Finset.univ.filter fun ρ : InversionSequence n ↦ Monotone (fun i : Fin n ↦ (ρ i : ℕ)) := by
  intro ρ hρ
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hρ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotone_sort σ⟩

/-- Hence `#(S.image sort) ≤ catalan n` for every `S : Finset (InversionSequence n)`. -/
theorem card_image_sort_le_catalan {n : ℕ} (S : Finset (InversionSequence n)) :
    (S.image sort).card ≤ catalan n := by
  rw [← card_filter_monotone n]
  exact Finset.card_le_card (image_sort_subset_monotone S)

/-- Under `invSeqTheta`, `I_{n, k + 1}` maps into `I_{n, k}` (`= Θ(S_{n, k + 1})`). -/
theorem image_invSeqTheta_invSeqStabilizeSet_succ_subset (n k : ℕ) :
    (invSeqStabilizeSet n (k + 1)).image invSeqTheta ⊆ invSeqStabilizeSet n k := by
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
  rw [mem_invSeqStabilizeSet] at hσ ⊢
  rwa [← Function.iterate_succ_apply invSeqTheta k σ]

/-- Consequently `#((invSeqStabilizeSet n (k + 1)).image invSeqTheta) ≤ |S_{n, k + 1}|`. -/
theorem card_image_invSeqTheta_invSeqStabilizeSet_succ_le (n k : ℕ) :
    ((invSeqStabilizeSet n (k + 1)).image invSeqTheta).card ≤
      (permStabilizeSet n (k + 1)).card := by
  rw [card_permStabilizeSet_succ]
  exact Finset.card_le_card (image_invSeqTheta_invSeqStabilizeSet_succ_subset n k)

/-- General cardinality bound via injectivity of `σ ↦ (sort σ, invSeqTheta σ)`:
`S.card ≤ (S.image sort).card * (S.image invSeqTheta).card`. -/
theorem card_le_card_image_sort_mul_image_invSeqTheta {n : ℕ}
    (S : Finset (InversionSequence n)) :
    S.card ≤ (S.image sort).card * (S.image invSeqTheta).card := by
  let f : InversionSequence n → InversionSequence n × InversionSequence n :=
    fun σ ↦ (sort σ, invSeqTheta σ)
  have hsub : S.image f ⊆ S.image sort ×ˢ S.image invSeqTheta := by
    intro p hp
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem sort hσ, Finset.mem_image_of_mem invSeqTheta hσ⟩
  calc
    S.card = (S.image f).card :=
      (Finset.card_image_of_injective S (injective_sort_pair_invSeqTheta n)).symm
    _ ≤ (S.image sort ×ˢ S.image invSeqTheta).card := Finset.card_le_card hsub
    _ = (S.image sort).card * (S.image invSeqTheta).card := Finset.card_product _ _

/-- Equation `\eqref{eq:sort_Theta}`:
`|S_{n, k + 2}| ≤ |sort(I_{n, k + 1})| * |Θ(I_{n, k + 1})|`. -/
theorem card_permStabilizeSet_succ_succ_le_image_mul (n k : ℕ) :
    (permStabilizeSet n (k + 2)).card ≤
      ((invSeqStabilizeSet n (k + 1)).image sort).card *
        ((invSeqStabilizeSet n (k + 1)).image invSeqTheta).card := by
  rw [card_permStabilizeSet_succ n (k + 1)]
  exact card_le_card_image_sort_mul_image_invSeqTheta (invSeqStabilizeSet n (k + 1))

/-- One-step Catalan bound for inversion sequences:
`|I_{n, k + 1}| ≤ C_n * |S_{n, k + 1}|` for all `n, k : ℕ`. -/
theorem card_invSeqStabilizeSet_le_catalan_mul (n k : ℕ) :
    (invSeqStabilizeSet n (k + 1)).card ≤ catalan n * (permStabilizeSet n (k + 1)).card := by
  calc
    (invSeqStabilizeSet n (k + 1)).card
        ≤ ((invSeqStabilizeSet n (k + 1)).image sort).card *
            ((invSeqStabilizeSet n (k + 1)).image invSeqTheta).card :=
          card_le_card_image_sort_mul_image_invSeqTheta (invSeqStabilizeSet n (k + 1))
    _ ≤ catalan n * (permStabilizeSet n (k + 1)).card :=
      Nat.mul_le_mul (card_image_sort_le_catalan _)
        (card_image_invSeqTheta_invSeqStabilizeSet_succ_le n k)

/-- `thm:Catalan_bound`: for all $n, k \ge 0$, $|S_{n, k}| \le C_n^k$. -/
theorem card_permStabilizeSet_le_catalan_pow (n k : ℕ) :
    (permStabilizeSet n k).card ≤ catalan n ^ k := by
  induction k with
  | zero =>
    rw [permStabilizeSet_zero, Finset.card_singleton, pow_zero]
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one, card_permStabilizeSet_one]
    | succ k =>
      calc
        (permStabilizeSet n (k + 2)).card
            = (invSeqStabilizeSet n (k + 1)).card := card_permStabilizeSet_succ n (k + 1)
        _ ≤ catalan n * (permStabilizeSet n (k + 1)).card :=
          card_invSeqStabilizeSet_le_catalan_mul n k
        _ ≤ catalan n * catalan n ^ (k + 1) := Nat.mul_le_mul_left _ ih
        _ = catalan n ^ (k + 2) := by ring

/-- Binomial-coefficient form of `thm:Catalan_bound`:
$|S_{n, k}| \le \left(\frac{1}{n + 1}\binom{2n}{n}\right)^k$ for all $n, k \ge 0$. -/
theorem card_permStabilizeSet_le_centralBinom_div_pow (n k : ℕ) :
    (permStabilizeSet n k).card ≤ (Nat.centralBinom n / (n + 1)) ^ k := by
  rw [← catalan_eq_centralBinom_div]
  exact card_permStabilizeSet_le_catalan_pow n k

/-- Inversion-sequence Catalan bound: $|I_{n, k}| \le C_n^{k + 1}$ for all $n, k \ge 0$. -/
theorem card_invSeqStabilizeSet_le_catalan_pow (n k : ℕ) :
    (invSeqStabilizeSet n k).card ≤ catalan n ^ (k + 1) := by
  rw [← card_permStabilizeSet_succ]
  exact card_permStabilizeSet_le_catalan_pow n (k + 1)

/-- Section 6.2 exponential consequence: for all $n, k \ge 0$, $|S_{n, k}| \le (4^k)^n$. -/
theorem card_permStabilizeSet_le_four_pow (n k : ℕ) :
    (permStabilizeSet n k).card ≤ (4 ^ k) ^ n := by
  calc
    (permStabilizeSet n k).card ≤ catalan n ^ k := card_permStabilizeSet_le_catalan_pow n k
    _ ≤ (4 ^ n) ^ k := Nat.pow_le_pow_left (Nat.catalan_le_four_pow n) k
    _ = (4 ^ k) ^ n := by rw [← pow_mul, Nat.mul_comm n k, pow_mul]

end CatalanUpperBound

end Papers.arxiv_2608_24476
