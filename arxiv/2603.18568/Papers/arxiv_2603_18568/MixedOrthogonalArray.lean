module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrthogonalArray.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Orthogonal Arrays, Singleton-Type Bound, and MDS / Almost-MDS Characterization

Formalizes Section 3 of Maryam Bajalan, Peter Boyvalenkov, and Ferruh Özbudak, *Some structural
properties of mixed orthogonal arrays and their irredundancy* (`arXiv:2603.18568v1`), under
standard Lean axioms (examples over `𝔽_4`, `𝔽_2` are in `MixedOrthogonalArrayExamples`).

## Main declarations

- `IsMixedOrthogonalArray`, `subarrayIndex`, `minIndex`: MOA of strength `t` over alphabets
  `α : Fin s → Type*`, subset index `λ_{i_1, ..., i_t}`, minimum index `λ_{\min}`, downward
  strength monotonicity (`isMixedOrthogonalArray_of_le`), and bridges `subarrayIndex_eq_of_card_eq`,
  `isMixedOrthogonalArray_iff_isOrthogonalArray_of_const` to `OrthogonalArray.IsOrthogonalArray`.
- `IsMixedOrthogonalArray.eq_zero_of_forall_smul_col_eq_zero`,
  `IsMixedOrthogonalArray.linearIndependent_cols`, `IsLinearMOA`,
  `IsLinearMOA.eq_zero_of_forall_smul_col_eq_zero`, `IsLinearMOA.linearIndependent_cols`:
  `F`-linear independence of any `t` columns of an MOA of strength `t` (Theorem 3.3).
- `arrayMinHammingDist`, `moa_singleton_bound`, `prod_tail_eq_prod_head_of_const`: minimum Hamming
  distance `d_H`, generalized Singleton-type bound (Theorem 3.4), and upper-bound
  equality for constant exponents.
- `IsMOAMDS`, `isMOAMDS_iff_minIndex_eq_one_of_dist_eq`, `isMOAMDS_iff_minIndex_eq_one_of_sum_eq`,
  `sum_tail_eq_sum_head_iff_dist_eq_of_const`, `isMOAMDS_iff_singletonDefect_eq_zero`: MDS MOAs and
  characterizations via `λ_{\min} = 1` and `δ(C) = 0` (Corollary 3.7, Remark 3.8).
- `singletonDefect`, `IsAlmostMDSMOA`, `isAlmostMDSMOA_iff_minIndex_eq_one`,
  `isAlmostMDSMOA_iff_singletonDefect_eq_one_of_card_eq_pow`: Singleton defect `δ(C)`, almost-MDS
  MOAs, and Theorem 3.10.

## Source correspondence

- Definition 3.1 of MOA, index `λ_{i_1, ..., i_t}` (Eq. (5)), and uniform-alphabet OA bridge:
  `IsMixedOrthogonalArray`, `subarrayIndex`, `subarrayIndex_eq_of_card_eq`,
  `isMixedOrthogonalArray_iff_isOrthogonalArray_of_const`.
- Theorem 3.3 (Eq. (6)): `IsMixedOrthogonalArray.eq_zero_of_forall_smul_col_eq_zero`,
  `IsMixedOrthogonalArray.linearIndependent_cols`, `IsLinearMOA.eq_zero_of_forall_smul_col_eq_zero`,
  `IsLinearMOA.linearIndependent_cols`.
- Theorem 3.4 (Eq. (7)) & Remark 3.5: `moa_singleton_bound`,
  `prod_tail_eq_prod_head_of_const`.
- Minimum index `λ_{\min}`, Corollary 3.7, and Remark 3.8(2): `minIndex`,
  `minIndex_le_subarrayIndex`, `minIndex_eq_div_prod_init`, `minIndex_eq_one_iff`,
  `isMOAMDS_iff_minIndex_eq_one_of_dist_eq`, `isMOAMDS_iff_minIndex_eq_one_of_sum_eq`,
  `sum_tail_eq_sum_head_iff_dist_eq_of_const`.
- Singleton defect, almost-MDS MOA, and Theorem 3.10: `singletonDefect`,
  `IsAlmostMDSMOA`, `isMOAMDS_iff_singletonDefect_eq_zero`,
  `isAlmostMDSMOA_iff_singletonDefect_eq_one_of_card_eq_pow`, `isAlmostMDSMOA_iff_minIndex_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18568

/-! ### Definition of Mixed Orthogonal Arrays and Subset Indices -/

/-- An `M × s` array `A : ι → ∀ j : Fin s, α j` with row index set `ι` and column alphabets
`α j` is a mixed orthogonal array (MOA) of strength `t` if `ι` and each alphabet `α j` are
nonempty (`0 < Fintype.card ι`, `∀ j, 0 < Fintype.card (α j)`) and for every injective choice of
`t` columns `cols : Fin t ↪ Fin s`, every `t`-tuple in `∀ k : Fin t, α (cols k)` appears the same
number of times among the projected rows of `A`. -/
@[expose] def IsMixedOrthogonalArray {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)]
    (A : ι → ∀ j : Fin s, α j) (t : ℕ) : Prop := by
  classical
  exact 0 < Fintype.card ι ∧ (∀ j : Fin s, 0 < Fintype.card (α j)) ∧
    ∀ (cols : Fin t ↪ Fin s) (u v : ∀ k : Fin t, α (cols k)),
      Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols k)) = u) =
        Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols k)) = v)

lemma isMixedOrthogonalArray_iff {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (A : ι → ∀ j : Fin s, α j) (t : ℕ) :
    IsMixedOrthogonalArray A t ↔
      ∀ (cols : Fin t ↪ Fin s) (u v : ∀ k : Fin t, α (cols k)),
        Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols k)) = u) =
          Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols k)) = v) := by
  have hι : 0 < Fintype.card ι := Fintype.card_pos
  have hα : ∀ j : Fin s, 0 < Fintype.card (α j) := fun j ↦
    @Fintype.card_pos _ _ ⟨A (Classical.arbitrary ι) j⟩
  exact ⟨fun h ↦ by convert h.2.2, fun h ↦ ⟨hι, hα, by convert h⟩⟩

/-- The subset index `λ_{i_1, ..., i_t} = |ι| / ∏_{k} |α (cols k)|` associated with a selection
of `t` columns `cols : Fin t ↪ Fin s`. -/
def subarrayIndex {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (_A : ι → ∀ j : Fin s, α j) {t : ℕ} (cols : Fin t ↪ Fin s) : ℕ :=
  Fintype.card ι / ∏ k : Fin t, Fintype.card (α (cols k))

theorem subarrayIndex_def {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j) {t : ℕ} (cols : Fin t ↪ Fin s) :
    subarrayIndex A cols = Fintype.card ι / ∏ k : Fin t, Fintype.card (α (cols k)) := by
  unfold subarrayIndex; rfl

private lemma prod_col_card_pos {ι : Type*} [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j)
    {t : ℕ} (cols : Fin t ↪ Fin s) :
    0 < ∏ k : Fin t, Fintype.card (α (cols k)) :=
  Finset.prod_pos fun k _ ↦ @Fintype.card_pos _ _ ⟨A (Classical.arbitrary ι) (cols k)⟩

private lemma card_eq_sum_card_proj_fiber {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (A : ι → ∀ j : Fin s, α j) {t : ℕ} (cols : Fin t ↪ Fin s) :
    Fintype.card ι =
      ∑ v : ∀ k : Fin t, α (cols k),
        Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols k)) = v) := by
  rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _

/-- In an MOA of strength `t`, each `t`-tuple in a chosen `t`-column subarray occurs
`subarrayIndex A cols` times. -/
theorem IsMixedOrthogonalArray.card_filter_eq_subarrayIndex {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ} (hA : IsMixedOrthogonalArray A t)
    (cols : Fin t ↪ Fin s) (u : ∀ k : Fin t, α (cols k)) :
    Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols k)) = u) =
      subarrayIndex A cols := by
  rw [isMixedOrthogonalArray_iff] at hA
  have hsum := card_eq_sum_card_proj_fiber A cols
  rw [Finset.sum_congr rfl fun v _ ↦ hA cols v u, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, smul_eq_mul] at hsum
  rw [subarrayIndex_def, hsum, Nat.mul_div_cancel_left _ (prod_col_card_pos A cols)]

/-- For every `t`-column selection in an MOA of strength `t`, the product of the `t` alphabet
sizes divides the number of rows `|ι|`. -/
theorem IsMixedOrthogonalArray.prod_card_dvd_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ} (hA : IsMixedOrthogonalArray A t)
    (cols : Fin t ↪ Fin s) :
    (∏ k : Fin t, Fintype.card (α (cols k))) ∣ Fintype.card ι := by
  classical
  have hfib := card_eq_sum_card_proj_fiber A cols
  rw [Finset.sum_congr rfl fun v _ ↦ hA.card_filter_eq_subarrayIndex cols v, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, smul_eq_mul] at hfib
  exact ⟨subarrayIndex A cols, hfib⟩

/-- Every `t`-column subset index of an MOA of strength `t` is at least `1`. -/
theorem IsMixedOrthogonalArray.one_le_subarrayIndex {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ} (hA : IsMixedOrthogonalArray A t)
    (cols : Fin t ↪ Fin s) :
    1 ≤ subarrayIndex A cols := by
  obtain ⟨k, hk⟩ := hA.prod_card_dvd_card cols
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
  rw [subarrayIndex_def, hk, Nat.mul_div_cancel_left _ (prod_col_card_pos A cols)]; omega

/-- Every `t`-column product of alphabet sizes in an MOA of strength `t` is at most `|ι|`. -/
theorem IsMixedOrthogonalArray.prod_card_le_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ} (hA : IsMixedOrthogonalArray A t)
    (cols : Fin t ↪ Fin s) :
    ∏ k : Fin t, Fintype.card (α (cols k)) ≤ Fintype.card ι :=
  Nat.le_of_dvd Fintype.card_pos (hA.prod_card_dvd_card cols)

/-- Downward strength monotonicity: any MOA of strength `t ≤ s` is also an MOA of any smaller
strength `t' ≤ t`. -/
theorem IsMixedOrthogonalArray.isMixedOrthogonalArray_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)]
    {A : ι → ∀ j : Fin s, α j} {t t' : ℕ} (hA : IsMixedOrthogonalArray A t)
    (ht' : t' ≤ t) (ht : t ≤ s) :
    IsMixedOrthogonalArray A t' := by
  classical
  refine ⟨hA.1, hA.2.1, fun cols' u' v' ↦ ?_⟩
  let used : Finset (Fin s) := Finset.univ.image cols'
  have hrem_le : t - t' ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ cols'.injective, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hrem_le
  let ext : Fin (t - t') ↪ Fin s :=
    ⟨fun m ↦ ((extra.equivFinOfCardEq hextra_card).symm m).1,
      fun _ _ hm ↦ (extra.equivFinOfCardEq hextra_card).symm.injective (Subtype.ext hm)⟩
  have hdisj : ∀ (k : Fin t') (m : Fin (t - t')), cols' k ≠ ext m := fun k m hkm ↦
    (Finset.mem_sdiff.mp (hextra_sub ((extra.equivFinOfCardEq hextra_card).symm m).2)).2
      (by change ext m ∈ used; rw [← hkm]; exact Finset.mem_image_of_mem cols' (Finset.mem_univ k))
  let splitEquiv : Fin t ≃ Fin t' ⊕ Fin (t - t') :=
    (finCongr (Nat.add_sub_of_le ht').symm).trans finSumFinEquiv.symm
  let cols : Fin t ↪ Fin s :=
    ⟨fun i ↦ Sum.elim cols' ext (splitEquiv i), by
      intro i₁ i₂ h; apply splitEquiv.injective
      rcases h₁ : splitEquiv i₁ with k₁ | m₁ <;> rcases h₂ : splitEquiv i₂ with k₂ | m₂
      · simp only [h₁, h₂, Sum.elim_inl] at h; exact congrArg Sum.inl (cols'.injective h)
      · simp only [h₁, h₂, Sum.elim_inl, Sum.elim_inr] at h; exact absurd h (hdisj k₁ m₂)
      · simp only [h₁, h₂, Sum.elim_inr, Sum.elim_inl] at h; exact absurd h.symm (hdisj k₂ m₁)
      · simp only [h₁, h₂, Sum.elim_inr] at h; exact congrArg Sum.inr (ext.injective h)⟩
  have hfiber_eq :
      ∀ w' : ∀ k : Fin t', α (cols' k),
        Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols' k)) = w') =
          (∏ m : Fin (t - t'), Fintype.card (α (ext m))) * subarrayIndex A cols := by
    intro w'
    let combine : (∀ m : Fin (t - t'), α (ext m)) → (∀ i : Fin t, α (cols i)) := fun z i ↦
      Sum.casesOn (motive := fun s ↦ α (Sum.elim cols' ext s))
        (splitEquiv i) (fun k ↦ w' k) (fun m ↦ z m)
    have hpart :
        Finset.card (Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols' k)) = w') =
          ∑ z : ∀ m : Fin (t - t'), α (ext m),
            Finset.card ((Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols' k)) = w').filter
              fun r ↦ (fun m ↦ A r (ext m)) = z) :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    have hinner :
        ∀ z : ∀ m : Fin (t - t'), α (ext m),
          ((Finset.univ.filter fun r : ι ↦ (fun k ↦ A r (cols' k)) = w').filter
            fun r ↦ (fun m ↦ A r (ext m)) = z) =
            Finset.univ.filter fun r : ι ↦ (fun i ↦ A r (cols i)) = combine z := by
      intro z; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      refine ⟨fun ⟨hw, hz⟩ i ↦ ?_, fun hall ↦ ⟨fun k ↦ ?_, fun m ↦ ?_⟩⟩
      · change A r (Sum.elim cols' ext (splitEquiv i)) =
          Sum.casesOn (motive := fun s ↦ α (Sum.elim cols' ext s))
            (splitEquiv i) (fun k ↦ w' k) (fun m ↦ z m)
        cases splitEquiv i with | inl k => exact hw k | inr m => exact hz m
      · have hi := hall (splitEquiv.symm (Sum.inl k))
        have hs := splitEquiv.apply_symm_apply (Sum.inl k)
        change A r (Sum.elim cols' ext (splitEquiv (splitEquiv.symm (Sum.inl k)))) =
          Sum.casesOn (motive := fun s ↦ α (Sum.elim cols' ext s))
            (splitEquiv (splitEquiv.symm (Sum.inl k))) (fun k ↦ w' k) (fun m ↦ z m) at hi
        rwa [hs] at hi
      · have hi := hall (splitEquiv.symm (Sum.inr m))
        have hs := splitEquiv.apply_symm_apply (Sum.inr m)
        change A r (Sum.elim cols' ext (splitEquiv (splitEquiv.symm (Sum.inr m)))) =
          Sum.casesOn (motive := fun s ↦ α (Sum.elim cols' ext s))
            (splitEquiv (splitEquiv.symm (Sum.inr m))) (fun k ↦ w' k) (fun m ↦ z m) at hi
        rwa [hs] at hi
    rw [hpart]; simp_rw [hinner, hA.card_filter_eq_subarrayIndex cols]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
  rw [hfiber_eq u', hfiber_eq v']

/-- When all column alphabets have the same cardinality (Eq. (5)), the subset index
`subarrayIndex A cols` does not depend on the `t`-column selection `cols`. -/
theorem subarrayIndex_eq_of_card_eq {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j)
    (hcard : ∀ i j, Fintype.card (α i) = Fintype.card (α j))
    {t : ℕ} (cols₁ cols₂ : Fin t ↪ Fin s) :
    subarrayIndex A cols₁ = subarrayIndex A cols₂ := by
  simp only [subarrayIndex_def]
  exact congrArg (Fintype.card ι / ·) (Finset.prod_congr rfl fun k _ ↦ hcard (cols₁ k) (cols₂ k))

private lemma card_filter_emb_eq_card_filter_image {ι α₀ : Type*} [Fintype ι] [DecidableEq α₀]
    {s t : ℕ} (A : ι → Fin s → α₀) (cols : Fin t ↪ Fin s) (w : Fin t → α₀) :
    ∃ (S : Finset (Fin s)) (wS : S → α₀), S.card = t ∧
      (Finset.univ.filter fun r : ι ↦ (fun k : Fin t ↦ A r (cols k)) = w).card =
        (Finset.univ.filter fun r : ι ↦ (fun i : S ↦ A r i) = wS).card := by
  let S : Finset (Fin s) := Finset.univ.image cols
  have hS : S.card = t :=
    (Finset.card_image_of_injective Finset.univ cols.injective).trans (Finset.card_fin t)
  let e : Fin t ≃ S := Equiv.ofBijective
    (fun k ↦ ⟨cols k, Finset.mem_image_of_mem cols (Finset.mem_univ k)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ cols.injective (congrArg Subtype.val h), by simp [hS]⟩)
  refine ⟨S, fun i ↦ w (e.symm i), hS, congrArg Finset.card ?_⟩
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (e.symm i)
    have he : (e (e.symm i)).1 = i.1 := congrArg Subtype.val (e.apply_symm_apply i)
    change A r (e (e.symm i)).1 = w (e.symm i) at hk; rwa [he] at hk
  · have hi := h (e k); rw [e.symm_apply_apply] at hi; exact hi

/-- Over a uniform finite alphabet `α₀`, a mixed orthogonal array of strength `t ≤ s` is
equivalent to a classical symmetric orthogonal array `OrthogonalArray.IsOrthogonalArray` of
strength `t` and global index `|ι| / |α₀|^t`. -/
theorem isMixedOrthogonalArray_iff_isOrthogonalArray_of_const {ι α₀ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype α₀] [DecidableEq α₀]
    {s : ℕ} (A : ι → Fin s → α₀) {t : ℕ} (ht : t ≤ s) :
    IsMixedOrthogonalArray A t ↔
      OrthogonalArray.IsOrthogonalArray A t (Fintype.card ι / (Fintype.card α₀) ^ t) := by
  constructor
  · intro hA S hS w
    let e : Fin t ≃ S := (S.equivFinOfCardEq hS).symm
    let cols : Fin t ↪ Fin s := ⟨fun k ↦ (e k).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have hfilt :
        (Finset.univ.filter fun r : ι ↦ (fun i : S ↦ A r i) = w) =
          Finset.univ.filter fun r : ι ↦ (fun k : Fin t ↦ A r (cols k)) = fun k ↦ w (e k) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      refine ⟨fun h k ↦ h (e k), fun h i ↦ ?_⟩
      have hk := h (e.symm i); have he := e.apply_symm_apply i
      have hcol : cols (e.symm i) = i.1 := congrArg Subtype.val he
      rwa [hcol, he] at hk
    rw [hfilt, (hA.isMixedOrthogonalArray_of_le le_rfl ht).card_filter_eq_subarrayIndex cols,
      subarrayIndex_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro hOA
    rw [isMixedOrthogonalArray_iff]; intro cols u v
    obtain ⟨Su, wu, hSu, hcu⟩ := card_filter_emb_eq_card_filter_image A cols u
    obtain ⟨Sv, wv, hSv, hcv⟩ := card_filter_emb_eq_card_filter_image A cols v
    rw [hcu, hcv, hOA Su hSu wu, hOA Sv hSv wv]

/-! ### Minimum Index `λ_{\min}` -/

/-- The minimum index `λ_{\min} = \min_{\{i_1, \dots, i_t\} \subseteq \{1, \dots, s\}}
λ_{i_1, \dots, i_t}` of an array `A` at strength `t` (defined as `0` when `t > s`). -/
def minIndex {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)]
    (_A : ι → ∀ j : Fin s, α j) (t : ℕ) : ℕ :=
  if ht : t ≤ s then
    (Finset.univ.powersetCard t).inf'
      (Finset.powersetCard_nonempty.mpr (by simpa using ht))
      (fun S ↦ Fintype.card ι / ∏ i ∈ S, Fintype.card (α i))
  else 0

theorem minIndex_def {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*} [∀ j, Fintype (α j)]
    (A : ι → ∀ j : Fin s, α j) (t : ℕ) :
    minIndex A t =
      if ht : t ≤ s then
        (Finset.univ.powersetCard t).inf'
          (Finset.powersetCard_nonempty.mpr (by simpa using ht))
          (fun S ↦ Fintype.card ι / ∏ i ∈ S, Fintype.card (α i))
      else 0 := by
  unfold minIndex; rfl

private lemma map_castLEEmb_eq_filter_lt {s t : ℕ} (ht : t ≤ s) :
    Finset.univ.map (Fin.castLEEmb ht) = Finset.univ.filter (fun i : Fin s ↦ i.1 < t) := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Fin.coe_castLEEmb]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩

private lemma fin_val_ge_of_strictMono {t s : ℕ} {φ : Fin t → Fin s} (hφ : StrictMono φ)
    (k : Fin t) : k.1 ≤ (φ k).1 := by
  cases t with
  | zero => exact Fin.elim0 k
  | succ n =>
    induction k using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (@Fin.castSucc_lt_succ n k)))

private lemma prod_le_prod_init_of_antitone {s t : ℕ} {f : Fin s → ℕ}
    (hf : Antitone f) (ht : t ≤ s) {S : Finset (Fin s)} (hS : S.card = t) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), f i := by
  let iso : Fin t ≃o S := S.orderIsoOfFin hS
  have hprodS : ∏ i ∈ S, f i = ∏ k : Fin t, f (iso k).1 := by
    rw [← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv iso.toEquiv _ _ fun _ ↦ rfl).symm
  rw [hprodS, ← map_castLEEmb_eq_filter_lt ht, Finset.prod_map]
  exact Finset.prod_le_prod fun k _ ↦
    hf (Fin.mk_le_mk.mpr (fin_val_ge_of_strictMono (fun _ _ h ↦ iso.strictMono h) k))

/-- Unconditionally, `minIndex A t ≤ subarrayIndex A cols` for every `t`-column selection
`cols : Fin t ↪ Fin s`. -/
theorem minIndex_le_subarrayIndex {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j)
    {t : ℕ} (ht : t ≤ s) (cols : Fin t ↪ Fin s) :
    minIndex A t ≤ subarrayIndex A cols := by
  simp only [minIndex_def, ht, ↓reduceDIte, subarrayIndex_def]
  have hmem : Finset.univ.image cols ∈ Finset.univ.powersetCard t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ cols.injective).trans (Finset.card_fin t)⟩
  rw [← Finset.prod_image (f := fun i : Fin s ↦ Fintype.card (α i))
    fun _ _ _ _ h ↦ cols.injective h]
  exact Finset.inf'_le (fun S ↦ Fintype.card ι / ∏ i ∈ S, Fintype.card (α i)) hmem

/-- Under non-increasing alphabet sizes `|α 0| ≥ |α 1| ≥ ... ≥ |α (s-1)|` and `t ≤ s`,
`minIndex A t = |ι| / ∏_{i < t} |α i|`. -/
theorem minIndex_eq_div_prod_init {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] (A : ι → ∀ j : Fin s, α j)
    (hanti : Antitone (fun j : Fin s ↦ Fintype.card (α j)))
    {t : ℕ} (ht : t ≤ s) :
    minIndex A t =
      Fintype.card ι / ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), Fintype.card (α i) := by
  have hT_mem : Finset.univ.filter (fun i : Fin s ↦ i.1 < t) ∈ Finset.univ.powersetCard t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [← map_castLEEmb_eq_filter_lt ht, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  simp only [minIndex_def, ht, ↓reduceDIte]
  refine le_antisymm (Finset.inf'_le _ hT_mem) (Finset.le_inf' _ _ fun S hS ↦ ?_)
  by_cases hpos : 0 < ∏ i ∈ S, Fintype.card (α i)
  · exact Nat.div_le_div_left
      (prod_le_prod_init_of_antitone hanti ht (Finset.mem_powersetCard.mp hS).2) hpos
  · obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp (by omega : ∏ i ∈ S, Fintype.card (α i) = 0)
    have : IsEmpty ι := ⟨fun r ↦ (Fintype.card_eq_zero_iff.mp hj0).false (A r j)⟩
    simp [Fintype.card_eq_zero]

/-- For an MOA `A` of strength `t ≤ s` with non-increasing alphabet sizes, `minIndex A t = 1` if
and only if `|ι| = ∏_{i < t} |α i|`. -/
theorem minIndex_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsMixedOrthogonalArray A t)
    (hanti : Antitone (fun j : Fin s ↦ Fintype.card (α j))) (ht : t ≤ s) :
    minIndex A t = 1 ↔
      Fintype.card ι =
        ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), Fintype.card (α i) := by
  let cols₀ : Fin t ↪ Fin s := Fin.castLEEmb ht
  have hprod :
      ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), Fintype.card (α i) =
        ∏ k : Fin t, Fintype.card (α (cols₀ k)) := by
    rw [← map_castLEEmb_eq_filter_lt ht, Finset.prod_map]
  rw [minIndex_eq_div_prod_init A hanti ht, hprod]
  obtain ⟨k, hk⟩ := hA.prod_card_dvd_card cols₀
  have hpos : 0 < ∏ m : Fin t, Fintype.card (α (cols₀ m)) := prod_col_card_pos A cols₀
  rw [hk, Nat.mul_div_cancel_left _ hpos]
  exact ⟨fun hk1 ↦ by rw [hk1, mul_one],
    fun hmul ↦ Nat.eq_of_mul_eq_mul_left hpos (hmul.trans (mul_one _).symm)⟩

/-! ### `F`-Linear Mixed Orthogonal Arrays and Linear Independence of Columns -/

/-- A subspace `C` of `∀ j : Fin s, E j` over a field `F` is an `F`-linear mixed orthogonal
array of strength `t` if the inclusion `C → ∀ j : Fin s, E j` is an MOA of strength `t`. -/
@[expose] def IsLinearMOA (F : Type*) [Field F] {s : ℕ} {E : Fin s → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module F (E j)] [∀ j, Fintype (E j)]
    (C : Submodule F (∀ j : Fin s, E j)) (t : ℕ) : Prop := by
  classical
  exact @IsMixedOrthogonalArray C (Fintype.ofFinite C) s E _
    (fun c : C ↦ (c : ∀ j : Fin s, E j)) t

private lemma algebraMap_injective_of_field (F R : Type*) [Field F] [Ring R] [Nontrivial R]
    [Algebra F R] : Function.Injective (algebraMap F R) := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  have h1 : (algebraMap F R) (x⁻¹ * x) = 0 := by rw [map_mul, hx, mul_zero]
  rw [inv_mul_cancel₀ hx0, map_one] at h1; exact one_ne_zero h1

private lemma exists_row_eq_single {ι : Type*} [Fintype ι] {s : ℕ} {E : Fin s → Type*}
    [∀ j, Ring (E j)] [∀ j, Fintype (E j)] {A : ι → ∀ j : Fin s, E j} {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) (cols : Fin t ↪ Fin s) (k₀ : Fin t) :
    ∃ r : ι, ∀ k : Fin t, A r (cols k) = (Pi.single k₀ 1 : ∀ k : Fin t, E (cols k)) k := by
  classical
  have hι : Nonempty ι := Fintype.card_pos_iff.mp hA.1
  have h1 := hA.one_le_subarrayIndex cols
  rw [← hA.card_filter_eq_subarrayIndex cols (Pi.single k₀ 1), Finset.one_le_card] at h1
  obtain ⟨r, hr⟩ := h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff] at hr
  exact ⟨r, hr⟩

/-- **Theorem `ma16` (coordinatewise form)**: for any mixed orthogonal array `A` of strength `t`
whose column alphabets `E j` are `F`-algebras, any `t` columns are coordinatewise `F`-linearly
independent (`a k • A r (cols k) = 0` for all rows `r` and `k` implies `a = 0`). -/
theorem IsMixedOrthogonalArray.eq_zero_of_forall_smul_col_eq_zero {ι : Type*} [Fintype ι]
    {F : Type*} [Field F] {s : ℕ} {E : Fin s → Type*} [∀ j, Ring (E j)] [∀ j, Nontrivial (E j)]
    [∀ j, Algebra F (E j)] [∀ j, Fintype (E j)] {A : ι → ∀ j : Fin s, E j} {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) (cols : Fin t ↪ Fin s) (a : Fin t → F)
    (ha : ∀ (r : ι) (k : Fin t), a k • A r (cols k) = 0) :
    a = 0 := by
  classical
  ext k₀
  obtain ⟨r, hr⟩ := exists_row_eq_single hA cols k₀
  have hrk := ha r k₀
  rw [hr k₀, Pi.single_eq_same, Algebra.smul_def, mul_one] at hrk
  exact algebraMap_injective_of_field F (E (cols k₀)) (hrk.trans (map_zero _).symm)

/-- **Theorem `ma16` (ambient-algebra form)**: for any mixed orthogonal array `A` of strength `t`
whose column alphabets `E j` embed into a nontrivial `F`-algebra `K` via `ι j : E j →ₐ[F] K`, any
`t` columns are `F`-linearly independent in `ι → K`. -/
theorem IsMixedOrthogonalArray.linearIndependent_cols {ι : Type*} [Fintype ι]
    {F : Type*} [Field F] {s : ℕ} {E : Fin s → Type*} [∀ j, Ring (E j)]
    [∀ j, Algebra F (E j)] [∀ j, Fintype (E j)] {A : ι → ∀ j : Fin s, E j} {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) (cols : Fin t ↪ Fin s)
    {K : Type*} [Ring K] [Nontrivial K] [Algebra F K] (ιK : ∀ j : Fin s, E j →ₐ[F] K) :
    LinearIndependent F (fun (k : Fin t) (r : ι) ↦ ιK (cols k) (A r (cols k))) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro a hsum k₀
  obtain ⟨r, hr⟩ := exists_row_eq_single hA cols k₀
  have heval := congrFun hsum r
  rw [Finset.sum_apply, Pi.zero_apply] at heval
  simp only [Pi.smul_apply, hr] at heval
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀), Pi.single_eq_same, map_one,
    Algebra.smul_def, mul_one] at heval
  exact algebraMap_injective_of_field F K (heval.trans (map_zero _).symm)

/-- Specialization of Theorem `ma16` (coordinatewise form) to `F`-linear MOAs. -/
theorem IsLinearMOA.eq_zero_of_forall_smul_col_eq_zero {F : Type*} [Field F] {s : ℕ}
    {E : Fin s → Type*} [∀ j, Ring (E j)] [∀ j, Nontrivial (E j)] [∀ j, Algebra F (E j)]
    [∀ j, Fintype (E j)] {C : Submodule F (∀ j : Fin s, E j)} {t : ℕ}
    (hC : IsLinearMOA F C t) (cols : Fin t ↪ Fin s) (a : Fin t → F)
    (ha : ∀ (c : C) (k : Fin t), a k • (c : ∀ j, E j) (cols k) = 0) :
    a = 0 :=
  @IsMixedOrthogonalArray.eq_zero_of_forall_smul_col_eq_zero C (Fintype.ofFinite C) F _ s E
    _ _ _ _ (fun c : C ↦ (c : ∀ j : Fin s, E j)) t hC cols a ha

/-- Specialization of Theorem `ma16` (ambient-algebra form) to `F`-linear MOAs. -/
theorem IsLinearMOA.linearIndependent_cols {F : Type*} [Field F] {s : ℕ}
    {E : Fin s → Type*} [∀ j, Ring (E j)] [∀ j, Algebra F (E j)]
    [∀ j, Fintype (E j)] {C : Submodule F (∀ j : Fin s, E j)} {t : ℕ}
    (hC : IsLinearMOA F C t) (cols : Fin t ↪ Fin s)
    {K : Type*} [Ring K] [Nontrivial K] [Algebra F K] (ι : ∀ j : Fin s, E j →ₐ[F] K) :
    LinearIndependent F (fun (k : Fin t) (c : C) ↦ ι (cols k) ((c : ∀ j, E j) (cols k))) :=
  @IsMixedOrthogonalArray.linearIndependent_cols C (Fintype.ofFinite C) F _ s E
    _ _ _ (fun c : C ↦ (c : ∀ j : Fin s, E j)) t hC cols K _ _ _ ι

/-! ### Minimum Hamming Distance and Generalized Singleton-Type Bound -/

/-- The minimum Hamming distance `d_H(A)` of the set of rows of an array `A`. -/
@[expose] noncomputable def arrayMinHammingDist {ι : Type*} {s : ℕ} {α : Fin s → Type*}
    [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) : ℕ :=
  Set.hammingMinDist (Set.range A)

theorem arrayMinHammingDist_def {ι : Type*} {s : ℕ} {α : Fin s → Type*}
    [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) :
    arrayMinHammingDist A = Set.hammingMinDist (Set.range A) :=
  rfl

private def tailEmb {s d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) : Fin (s - d + 1) ↪ Fin s :=
  ⟨fun k ↦ ⟨(d - 1) + k.1, by have := k.2; omega⟩, fun a b h ↦ by
    have hv : (d - 1) + a.1 = (d - 1) + b.1 := congrArg Fin.val h; exact Fin.ext (by omega)⟩

private lemma map_tailEmb_eq_filter {s d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) :
    Finset.univ.map (tailEmb hd1 hds) = Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1) := by
  ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨by rintro ⟨k, rfl⟩; change d ≤ (d - 1) + k.1 + 1; omega, fun hi ↦ ?_⟩
  refine ⟨⟨i.1 - (d - 1), by omega⟩, Fin.ext ?_⟩
  change (d - 1) + (i.1 - (d - 1)) = i.1; omega

private lemma map_headEmb_eq_filter {s d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) :
    Finset.univ.map (Fin.castLEEmb (by omega : s - d + 1 ≤ s)) =
      Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - d + 1) := by
  ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Fin.coe_castLEEmb]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩

private lemma prod_tail_le_prod_head_of_antitone {s d : ℕ} {f : Fin s → ℕ}
    (hf : Antitone f) (hd1 : 1 ≤ d) (hds : d ≤ s) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1), f i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - d + 1), f i := by
  rw [← map_tailEmb_eq_filter hd1 hds, ← map_headEmb_eq_filter hd1 hds,
    Finset.prod_map, Finset.prod_map]
  exact Finset.prod_le_prod fun k _ ↦ hf (Fin.mk_le_mk.mpr (by omega))

private lemma antitone_card_of_antitone_exp {ι : Type*} [Fintype ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] {A : ι → ∀ j : Fin s, α j} {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) {q : ℕ} {n : Fin s → ℕ}
    (hn_anti : Antitone n) (hcard : ∀ j, Fintype.card (α j) = q ^ n j) :
    Antitone (fun j : Fin s ↦ Fintype.card (α j)) := by
  intro a b hab; dsimp only; rw [hcard a, hcard b]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hn0 : ∀ j, n j = 0 := fun j ↦ by
      have hp := hA.2.1 j; rw [hcard j] at hp; by_contra hne; simp [zero_pow hne] at hp
    simp [hn0 a, hn0 b]
  · exact Nat.pow_le_pow_right hq (hn_anti hab)

/-- **Remark (Section 3.1)**: for an orthogonal array with constant block exponents
`n_0 = n_1 = ... = n_{s-1}` and `1 ≤ d ≤ s`, the two upper bounds in the Singleton-type bound
coincide: `∏_{d ≤ i + 1} q^{n_i} = ∏_{i + 1 ≤ s - d + 1} q^{n_i}`. -/
theorem prod_tail_eq_prod_head_of_const {s d : ℕ} (q : ℕ) (n : Fin s → ℕ)
    (hn_const : ∀ i j, n i = n j) (hd1 : 1 ≤ d) (hds : d ≤ s) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1), q ^ n i =
      ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - d + 1), q ^ n i := by
  rw [← map_tailEmb_eq_filter hd1 hds, ← map_headEmb_eq_filter hd1 hds,
    Finset.prod_map, Finset.prod_map]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hn_const _ _]

/-- The generalized Singleton-type bound for a mixed orthogonal array `A` of strength `t ≤ s`
with row count `M = |ι|`, minimum Hamming distance `d_H`, and non-increasing alphabet exponents
`n_0 ≥ n_1 ≥ ... ≥ n_{s-1} ≥ 1`:
`∏_{i < t} q^{n_i} ≤ M ≤ ∏_{d_H ≤ i + 1} q^{n_i} ≤ ∏_{i + 1 ≤ s - d_H + 1} q^{n_i}`. -/
theorem moa_singleton_bound {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} (hA_inj : Function.Injective A) {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) (ht : t ≤ s) (q : ℕ) (n : Fin s → ℕ)
    (hn_anti : Antitone n) (hn_pos : ∀ j, 1 ≤ n j)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), q ^ n i ≤ Fintype.card ι) ∧
      (Fintype.card ι ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), q ^ n i) ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), q ^ n i ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - arrayMinHammingDist A + 1),
          q ^ n i) := by
  have hq_anti : Antitone (fun j : Fin s ↦ q ^ n j) := fun a b hab ↦ by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [zero_pow (by have := hn_pos a; omega : n a ≠ 0),
        zero_pow (by have := hn_pos b; omega : n b ≠ 0)]
    · exact Nat.pow_le_pow_right hq (hn_anti hab)
  let d := arrayMinHammingDist A
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.prod_congr rfl fun i _ ↦ (hcard i).symm, ← map_castLEEmb_eq_filter_lt ht,
      Finset.prod_map]
    exact hA.prod_card_le_card (Fin.castLEEmb ht)
  · let SubIdx := {i : Fin s // d ≤ i.1 + 1}
    let proj : ι → (∀ i : SubIdx, α i.1) := fun r i ↦ A r i.1
    have hproj_inj : Function.Injective proj := by
      intro r₁ r₂ hproj; by_contra hne
      have hAr : A r₁ ≠ A r₂ := fun h ↦ hne (hA_inj h)
      have hd_pos : 0 < d := Set.hammingMinDist_pos_iff.mpr
        ⟨A r₁, Set.mem_range_self r₁, A r₂, Set.mem_range_self r₂, hAr⟩
      have hsub : Finset.univ.filter (fun j : Fin s ↦ A r₁ j ≠ A r₂ j) ⊆
          Finset.univ.filter (fun j : Fin s ↦ j.1 + 1 < d) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge; exact hj (congrFun hproj ⟨j, by omega⟩)
      have hcard_lt : (Finset.univ.filter fun j : Fin s ↦ j.1 + 1 < d).card ≤ d - 1 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        refine (Finset.card_le_card (t := Finset.range (d - 1)) fun m hm ↦ ?_).trans
          (Finset.card_range _).le
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr (by omega)
      exact not_lt_of_ge (Set.hammingMinDist_le (x := A r₁) (y := A r₂)
        (Set.mem_range_self r₁) (Set.mem_range_self r₂) hAr)
        ((Finset.card_le_card hsub).trans_lt (hcard_lt.trans_lt (Nat.sub_lt hd_pos Nat.one_pos)))
    calc Fintype.card ι
        ≤ ∏ i : SubIdx, Fintype.card (α i.1) :=
          (Fintype.card_le_of_injective proj hproj_inj).trans_eq Fintype.card_pi
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1), Fintype.card (α i) :=
          Finset.prod_bij (fun i _ ↦ i.1)
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1), q ^ n i :=
          Finset.prod_congr rfl fun i _ ↦ hcard i
  · by_cases hd0 : d = 0
    · have hs1 : Finset.univ.filter (fun i : Fin s ↦ d ≤ i.1 + 1) = Finset.univ := by
        ext i; simp [hd0]
      have hs2 : Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - d + 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hd0]; omega
      rw [hs1, hs2]
    · exact prod_tail_le_prod_head_of_antitone hq_anti (by omega)
        ((Set.hammingMinDist_le_card (C := Set.range A)).trans_eq (Fintype.card_fin s))

/-! ### MDS and Almost-MDS Mixed Orthogonal Arrays -/

/-- A mixed orthogonal array `A` is maximum distance separable (MDS) if it attains the
generalized Singleton-type bound `|ι| = ∏_{d_H ≤ i + 1} |α i|`. -/
def IsMOAMDS {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) : Prop :=
  Fintype.card ι =
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1),
      Fintype.card (α i)

theorem isMOAMDS_iff {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) :
    IsMOAMDS A ↔
      Fintype.card ι =
        ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1),
          Fintype.card (α i) :=
  Iff.rfl

/-- If an MOA `A` of strength `1 ≤ t ≤ s` achieves `d_H = s - t + 1` under non-increasing
alphabet exponents, then `A` is MDS if and only if `minIndex A t = 1` (both hold). -/
theorem isMOAMDS_iff_minIndex_eq_one_of_dist_eq {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} (hA_inj : Function.Injective A) {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) (ht : t ≤ s) (q : ℕ) (n : Fin s → ℕ)
    (hn_anti : Antitone n) (hn_pos : ∀ j, 1 ≤ n j)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j) (hd : arrayMinHammingDist A = s - t + 1) :
    IsMOAMDS A ↔ minIndex A t = 1 := by
  have hd_le : arrayMinHammingDist A ≤ s :=
    (Set.hammingMinDist_le_card (C := Set.range A)).trans_eq (Fintype.card_fin s)
  have ht_pos : 1 ≤ t := by omega
  obtain ⟨h1, h2, h3⟩ := moa_singleton_bound hA_inj hA ht q n hn_anti hn_pos hcard
  have hsub_eq :
      Finset.univ.filter (fun i : Fin s ↦ i.1 + 1 ≤ s - arrayMinHammingDist A + 1) =
        Finset.univ.filter (fun i : Fin s ↦ i.1 < t) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]; omega
  rw [hsub_eq] at h3
  have hprod : ∀ S : Finset (Fin s), ∏ i ∈ S, q ^ n i = ∏ i ∈ S, Fintype.card (α i) :=
    fun S ↦ Finset.prod_congr rfl fun i _ ↦ (hcard i).symm
  rw [isMOAMDS_iff, minIndex_eq_one_iff hA (antitone_card_of_antitone_exp hA hn_anti hcard) ht,
    ← hprod, ← hprod]
  exact ⟨fun _ ↦ le_antisymm (h2.trans h3) h1, fun _ ↦ le_antisymm h2 (h3.trans h1)⟩

/-- If `∑_{j : d_H ≤ j + 1} n_j = ∑_{i < t} n_i`, then an MOA `A` of strength `t ≤ s` with
non-increasing alphabet exponents is MDS if and only if `minIndex A t = 1`. -/
theorem isMOAMDS_iff_minIndex_eq_one_of_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ} (hA : IsMixedOrthogonalArray A t) (ht : t ≤ s)
    (q : ℕ) (n : Fin s → ℕ) (hn_anti : Antitone n)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j)
    (hsum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ arrayMinHammingDist A ≤ j.1 + 1), n j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), n i) :
    IsMOAMDS A ↔ minIndex A t = 1 := by
  have hprod_eq :
      ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ arrayMinHammingDist A ≤ j.1 + 1),
          Fintype.card (α j) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), Fintype.card (α i) := by
    simp_rw [hcard]; rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum]
  rw [isMOAMDS_iff, minIndex_eq_one_iff hA (antitone_card_of_antitone_exp hA hn_anti hcard) ht,
    hprod_eq]

/-- **Remark 3.8(2)**: for constant block sizes `n_0 = n_1 = ... = n_{s-1} = m ≥ 1`,
`t ≤ s`, and `1 ≤ d ≤ s`, the exponent-sum condition `∑_{d ≤ j + 1} n_j = ∑_{i < t} n_i` in
Corollary 3.7 is equivalent to `d = s - t + 1`. -/
theorem sum_tail_eq_sum_head_iff_dist_eq_of_const {s t d m : ℕ} (n : Fin s → ℕ)
    (hn : ∀ i, n i = m) (hm : 1 ≤ m) (ht : t ≤ s) (hd1 : 1 ≤ d) (hds : d ≤ s) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ d ≤ j.1 + 1), n j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), n i) ↔
      d = s - t + 1 := by
  rw [Finset.sum_congr rfl fun j _ ↦ hn j, Finset.sum_congr rfl fun i _ ↦ hn i,
    ← map_tailEmb_eq_filter hd1 hds, ← map_castLEEmb_eq_filter_lt ht, Finset.sum_map,
    Finset.sum_map, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    Nat.mul_left_inj (by omega : m ≠ 0)]
  omega

/-- The Singleton defect `δ(A) = ∑_{i : d_H ≤ i + 1} n_i - log_q |ι|` of a mixed orthogonal
array `A` with alphabet sizes `q^{n_i}`. -/
noncomputable def singletonDefect {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) (q : ℕ) (n : Fin s → ℕ) : ℕ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), n i) -
    Nat.log q (Fintype.card ι)

theorem singletonDefect_def {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) (q : ℕ) (n : Fin s → ℕ) :
    singletonDefect A q n =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), n i) -
        Nat.log q (Fintype.card ι) := by
  unfold singletonDefect; rfl

/-- For an MOA `A` with injective row map, non-increasing positive alphabet exponents `n`, and
alphabet base `q ≥ 2`, `A` is MDS if and only if its Singleton defect `singletonDefect A q n` is
`0`. -/
theorem isMOAMDS_iff_singletonDefect_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} (hA_inj : Function.Injective A) {t : ℕ}
    (hA : IsMixedOrthogonalArray A t) (ht : t ≤ s) {q : ℕ} (hq : 2 ≤ q) (n : Fin s → ℕ)
    (hn_anti : Antitone n) (hn_pos : ∀ j, 1 ≤ n j)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j) :
    IsMOAMDS A ↔ singletonDefect A q n = 0 := by
  have hbound := (moa_singleton_bound hA_inj hA ht q n hn_anti hn_pos hcard).2.1
  rw [Finset.prod_pow_eq_pow_sum] at hbound
  rw [isMOAMDS_iff, Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_pow_eq_pow_sum,
    singletonDefect_def]
  exact ⟨fun h ↦ by rw [h, Nat.log_pow (by omega : 1 < q), Nat.sub_self],
    fun h ↦ le_antisymm hbound
      ((Nat.le_log_iff_pow_le (by omega : 1 < q) (Nat.ne_of_gt Fintype.card_pos)).mp
        (Nat.sub_eq_zero_iff_le.mp h))⟩

/-- A mixed orthogonal array `A` with alphabet sizes `q^{n_i}` is almost-MDS if
`q * |ι| = ∏_{i : d_H ≤ i + 1} q^{n_i}` (corresponding to Singleton defect `1`). -/
noncomputable def IsAlmostMDSMOA {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) (q : ℕ) (n : Fin s → ℕ) : Prop :=
  q * Fintype.card ι =
    ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), q ^ n i

theorem isAlmostMDSMOA_iff {ι : Type*} [Fintype ι] {s : ℕ} {α : Fin s → Type*}
    [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j) (q : ℕ) (n : Fin s → ℕ) :
    IsAlmostMDSMOA A q n ↔
      q * Fintype.card ι =
        ∏ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), q ^ n i :=
  Iff.rfl

/-- An almost-MDS MOA over an alphabet base `q ≥ 2` has Singleton defect `1`. -/
theorem IsAlmostMDSMOA.singletonDefect_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, DecidableEq (α j)] {A : ι → ∀ j : Fin s, α j}
    {q : ℕ} {n : Fin s → ℕ} (hq : 2 ≤ q) (halmost : IsAlmostMDSMOA A q n) :
    singletonDefect A q n = 1 := by
  let E := ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), n i
  have hpow : q * Fintype.card ι = q ^ E := by
    rw [isAlmostMDSMOA_iff, Finset.prod_pow_eq_pow_sum] at halmost; exact halmost
  have hE1 : 1 ≤ E := by
    by_contra hE0; have hE_eq : E = 0 := by omega
    rw [hE_eq, pow_zero] at hpow; have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos; nlinarith
  have hcard_eq : Fintype.card ι = q ^ (E - 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
      (hpow.trans (by rw [← pow_succ', Nat.sub_add_cancel hE1]))
  rw [singletonDefect_def, hcard_eq, Nat.log_pow (by omega : 1 < q)]; omega

/-- For an array `A` whose row count `|ι|` is a power of `q ≥ 2`, `A` is almost-MDS if and only if
its Singleton defect `singletonDefect A q n` equals `1`. -/
theorem isAlmostMDSMOA_iff_singletonDefect_eq_one_of_card_eq_pow {ι : Type*} [Fintype ι]
    {s : ℕ} {α : Fin s → Type*} [∀ j, DecidableEq (α j)] (A : ι → ∀ j : Fin s, α j)
    {q : ℕ} (hq : 2 ≤ q) (n : Fin s → ℕ) (hpow : ∃ k : ℕ, Fintype.card ι = q ^ k) :
    IsAlmostMDSMOA A q n ↔ singletonDefect A q n = 1 := by
  obtain ⟨k, hk⟩ := hpow
  refine ⟨fun halmost ↦
    @IsAlmostMDSMOA.singletonDefect_eq_one ι _
      (Fintype.card_pos_iff.mp (by rw [hk]; exact pow_pos (by omega) k)) s α _ A q n hq halmost,
    fun hdef ↦ ?_⟩
  rw [singletonDefect_def, hk, Nat.log_pow (by omega : 1 < q)] at hdef
  rw [isAlmostMDSMOA_iff, Finset.prod_pow_eq_pow_sum, hk,
    show ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), n i = k + 1
      by omega, pow_succ']

/-- If `(∑_{i < t} n_i) + 1 = ∑_{i : d_H ≤ i + 1} n_i`, then an MOA `A` of strength `t ≤ s`
over alphabet base `q ≥ 1` with non-increasing alphabet exponents is almost-MDS if and only if
`minIndex A t = 1`. -/
theorem isAlmostMDSMOA_iff_minIndex_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    {α : Fin s → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {A : ι → ∀ j : Fin s, α j} {t : ℕ} (hA : IsMixedOrthogonalArray A t) (ht : t ≤ s)
    {q : ℕ} (hq : 1 ≤ q) (n : Fin s → ℕ) (hn_anti : Antitone n)
    (hcard : ∀ j, Fintype.card (α j) = q ^ n j)
    (hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < t), n i) + 1 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ arrayMinHammingDist A ≤ i.1 + 1), n i) :
    IsAlmostMDSMOA A q n ↔ minIndex A t = 1 := by
  rw [isAlmostMDSMOA_iff, Finset.prod_pow_eq_pow_sum, ← hsum, pow_succ',
    minIndex_eq_one_iff hA (antitone_card_of_antitone_exp hA hn_anti hcard) ht,
    Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_pow_eq_pow_sum]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h, fun h ↦ by rw [h]⟩

end Papers.arxiv_2603_18568

end
