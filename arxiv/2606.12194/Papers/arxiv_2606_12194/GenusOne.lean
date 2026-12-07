module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paul Hametner, Fred Tyrrell,
"Beating product constructions for linear equations over finite fields", arXiv:2606.12194 (v2),
https://arxiv.org/abs/2606.12194v1. Original paper copyright (c) 2026 Paul Hametner, Fred Tyrrell,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.LinearEquation

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity

/-!
# Beating Product Constructions for Genus-One Linear Equations

This module formalizes the genus-one linear-equation construction of Paul Hametner and Fred Tyrrell
(`arXiv:2606.12194v2`), showing that over any finite field `F` and for any genus-one
translation-invariant linear form `c : Fin s → F` in `s ≥ 3` variables, no fixed `c`-free set
`A ⊆ Fin n → F` (`n ≥ 1`) achieves an asymptotically optimal exponential growth base by direct
products alone:

1. **Subset counts and block dimension (`partialSubsets`, `genusOneBlockDim`)**: Enumeration of
   nonempty index subsets `I ⊆ Fin s` of size at most `s - 2` (`#(partialSubsets s) = 2 ^ s - s - 2`
   for `3 ≤ s`) and the block dimension multiplier
   `genusOneBlockDim s = (2 ^ s - s - 2) * (1 + 2 * s * (s - 1))`, with `genusOneBlockDim 3 = 39`.
2. **Partial-equation avoidance (`exists_isFormFree_partial_avoidance`)**: Replacing a `c`-free
   subset `A ⊆ Fin n → F` by a direct product of `2 ^ s - s - 2` translates produces a `c`-free
   subset `A' ⊆ Fin ((2 ^ s - s - 2) * n) → F` of size `#A ^ (2 ^ s - s - 2)` avoiding `0` and all
   partial equations `∑ i ∈ I, c i • x i = 0` for nonempty `I` with `#I ≤ s - 2`.
3. **Two-coordinate linear shear (`twoCoordShear`, `twoCoordShearEquiv`,
   `twoCoordShear_no_solution`, `isFormFree_twoCoordShear_image`)**: For distinct indices
   `ℓ ≠ m` in `Fin s`, the shear `(x, y) ↦ (x + (c m / c ℓ) • y, x - y)` is an `F`-linear
   equivalence in arbitrary characteristic because `c ℓ ≠ 0` and `c ℓ + c m ≠ 0`, and prevents
   mixed solutions `c ℓ • y + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • x i = 0` when `A` avoids nonempty
   partial equations of size at most `s - 2`.
4. **Extended zero-block construction and strict product improvement
   (`exists_isFormFree_genusOne_mul`, `exists_isFormFree_genusOne_card_gt_pow`,
   `exists_isFormFree_genusOne_rpow_gt`)**: Combining `A'`, `A' ×ˢ A'`, and all `s * (s - 1)`
   sheared squares in a zero-block union yields `c`-free sets of size
   `r * #A ^ (genusOneBlockDim s * (r - 1))` in dimension `genusOneBlockDim s * n * r`, strictly
   exceeding any direct-product exponential bound `α ^ m` and root-rate `(#A : ℝ) ^ (1 / n)` at
   large `r`.
5. **Single-equation genus-one families and concrete witnesses over `ZMod 5`**: Unconditional
   proof of the `t = 1` case of `Additive.HametnerTyrrellConjectureAt F` across all variable counts
   `s : ℕ` (`exists_isFamilyFree_card_gt_pow_fin_one`), together with concrete multi-dimensional
   witnesses in `Fin 2 → ZMod 5` for `![1, 1, -2]` (`s = 3`) and `![1, 1, 1, -3]` (`s = 4`).

## Main declarations

* `Papers.arxiv_2606_12194.partialSubsets`, `Papers.arxiv_2606_12194.card_partialSubsets`,
  `Papers.arxiv_2606_12194.card_filter_nonempty_card_le_sub_two`,
  `Papers.arxiv_2606_12194.genusOneBlockDim`, `Papers.arxiv_2606_12194.genusOneBlockDim_three`,
  `Papers.arxiv_2606_12194.thirty_nine_le_genusOneBlockDim`: index-subset enumeration and
  block-dimension constant.
* `Papers.arxiv_2606_12194.exists_isFormFree_partial_avoidance`: partial-equation avoidance via
  products of translates.
* `Papers.arxiv_2606_12194.twoCoordShear`, `Papers.arxiv_2606_12194.twoCoordShearEquiv`,
  `Papers.arxiv_2606_12194.twoCoordShear_no_solution`,
  `Papers.arxiv_2606_12194.isFormFree_twoCoordShear_image`: invertible two-coordinate linear shear
  and mixed equation avoidance.
* `Papers.arxiv_2606_12194.exists_isFormFree_genusOne_mul`,
  `Papers.arxiv_2606_12194.exists_isFormFree_genusOne_card_gt_pow`,
  `Papers.arxiv_2606_12194.exists_isFormFree_genusOne_rpow_gt`: extended zero-block construction and
  strict improvement over direct-product bounds.
* `Papers.arxiv_2606_12194.not_isNondegenerateFamily_fin_one_of_lt_three`,
  `Papers.arxiv_2606_12194.exists_isFamilyFree_card_gt_pow_fin_one_of_three_le`,
  `Papers.arxiv_2606_12194.exists_isFamilyFree_card_gt_pow_fin_one`: complete `t = 1`
  specialization for genus-one linear families.
* `Papers.arxiv_2606_12194.unitSquareZModFive`,
  `Papers.arxiv_2606_12194.isGenusOneForm_threeAP_zmod_five`,
  `Papers.arxiv_2606_12194.isFormFree_threeAP_unitSquareZModFive`,
  `Papers.arxiv_2606_12194.exists_isFormFree_threeAP_zmod_five_gt_pow`,
  `Papers.arxiv_2606_12194.isGenusOneForm_fourVar_zmod_five`,
  `Papers.arxiv_2606_12194.isFormFree_fourVar_unitSquareZModFive`,
  `Papers.arxiv_2606_12194.exists_isFormFree_fourVar_zmod_five_gt_pow`: concrete non-vacuity
  witnesses over `ZMod 5`.

## Source correspondence

Corresponds to Section 1.2, Section 3, and Section 4 of `arXiv:2606.12194v2`:

* `\thlabel{partialavoidance}`: `Papers.arxiv_2606_12194.partialSubsets`,
  `Papers.arxiv_2606_12194.card_partialSubsets`,
  `Papers.arxiv_2606_12194.card_filter_nonempty_card_le_sub_two`,
  `Papers.arxiv_2606_12194.exists_isFormFree_partial_avoidance`
* `\thlabel{twocoordinate}`: `Papers.arxiv_2606_12194.twoCoordShear`,
  `Papers.arxiv_2606_12194.twoCoordShearEquiv`,
  `Papers.arxiv_2606_12194.twoCoordShear_no_solution`,
  `Papers.arxiv_2606_12194.isFormFree_twoCoordShear_image`
* `\thlabel{genusmain}`: `Papers.arxiv_2606_12194.genusOneBlockDim`,
  `Papers.arxiv_2606_12194.exists_isFormFree_genusOne_mul`
* `\thlabel{genuscor}` and Abstract:
  `Papers.arxiv_2606_12194.exists_isFormFree_genusOne_card_gt_pow`,
  `Papers.arxiv_2606_12194.exists_isFormFree_genusOne_rpow_gt`
* Section 4 (`d = 39` at `s = 3` and single-equation case `t = 1` of the system conjecture):
  `Papers.arxiv_2606_12194.genusOneBlockDim_three`,
  `Papers.arxiv_2606_12194.thirty_nine_le_genusOneBlockDim`,
  `Papers.arxiv_2606_12194.not_isNondegenerateFamily_fin_one_of_lt_three`,
  `Papers.arxiv_2606_12194.exists_isFamilyFree_card_gt_pow_fin_one_of_three_le`,
  `Papers.arxiv_2606_12194.exists_isFamilyFree_card_gt_pow_fin_one`
-/

@[expose] public section

open Finset Additive
open scoped BigOperators

namespace Papers.arxiv_2606_12194

/-! ### 1. Dimension Constants and Partial-Subset Enumeration -/

section DimensionConstants

/-- The finset of nonempty index subsets `I ⊆ Fin s` of cardinality at most `s - 2`. -/
def partialSubsets (s : ℕ) : Finset (Finset (Fin s)) :=
  Finset.univ.filter fun I : Finset (Fin s) ↦ I.Nonempty ∧ #I ≤ s - 2

theorem partialSubsets_def (s : ℕ) :
    partialSubsets s = Finset.univ.filter fun I : Finset (Fin s) ↦ I.Nonempty ∧ #I ≤ s - 2 :=
  rfl

@[simp, grind =]
theorem mem_partialSubsets_iff {s : ℕ} {I : Finset (Fin s)} :
    I ∈ partialSubsets s ↔ I.Nonempty ∧ #I ≤ s - 2 := by
  simp [partialSubsets_def]

private lemma add_five_le_two_pow {s : ℕ} (hs : 3 ≤ s) : s + 5 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- For `3 ≤ s`, there are `2 ^ s - s - 2` nonempty subsets `I : Finset (Fin s)` of cardinality at
most `s - 2`. -/
theorem card_filter_nonempty_card_le_sub_two {s : ℕ} (hs : 3 ≤ s) :
    #(Finset.univ.filter fun I : Finset (Fin s) ↦ I.Nonempty ∧ #I ≤ s - 2) = 2 ^ s - s - 2 := by
  let compSet : Finset (Finset (Fin s)) :=
    insert ∅ (insert Finset.univ (Finset.univ.image fun i : Fin s ↦ Finset.univ.erase i))
  have hneg_eq :
      (Finset.univ.filter fun I : Finset (Fin s) ↦ ¬ (I.Nonempty ∧ #I ≤ s - 2)) = compSet := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, compSet, Finset.mem_insert,
      Finset.mem_image]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_cases hI : I = ∅
      · exact Or.inl hI
      · have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
        have hnotle : ¬ #I ≤ s - 2 := fun hle ↦ h ⟨hne, hle⟩
        have hgt : s - 2 < #I := by omega
        have hle : #I ≤ s := (Finset.card_le_univ I).trans_eq (Fintype.card_fin s)
        rcases ( show #I = s ∨ #I = s - 1 by omega ) with hfull | hsub
        · exact Or.inr (Or.inl (Finset.eq_univ_of_card I (hfull.trans (Fintype.card_fin s).symm)))
        · right
          right
          have hsdiff : #(Finset.univ \ I) = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
              Fintype.card_fin, hsub]
            omega
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsdiff
          refine ⟨i, ?_⟩
          ext x
          have hx_iff : x ∈ Finset.univ \ I ↔ x = i := by
            rw [hi, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx_iff
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
    · rcases h with rfl | rfl | ⟨i, rfl⟩
      · simp
      · intro ⟨_, hle⟩
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      · intro ⟨_, hle⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin] at hle
        omega
  have herase_inj : Function.Injective (fun i : Fin s ↦ Finset.univ.erase i) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hj : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← hij] at hj
    exact (Finset.mem_erase.mp hj).1 rfl
  have huniv_notMem :
      (Finset.univ : Finset (Fin s)) ∉
        Finset.univ.image (fun i : Fin s ↦ Finset.univ.erase i) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hEq
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hempty_notMem :
      (∅ : Finset (Fin s)) ∉
        insert Finset.univ (Finset.univ.image fun i : Fin s ↦ Finset.univ.erase i) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨?_, fun i hEq ↦ ?_⟩
    · intro hEq
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · have hcard := congrArg Finset.card hEq
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Finset.card_empty] at hcard
      omega
  have hcomp_card : #compSet = s + 2 := by
    dsimp only [compSet]
    rw [Finset.card_insert_of_notMem hempty_notMem, Finset.card_insert_of_notMem huniv_notMem,
      Finset.card_image_of_injective _ herase_inj, Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin s)))) (p := fun I ↦ I.Nonempty ∧ #I ≤ s - 2)
  rw [hneg_eq, hcomp_card, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have hpow : s + 5 ≤ 2 ^ s := add_five_le_two_pow hs
  omega

/-- For `3 ≤ s`, `#(partialSubsets s) = 2 ^ s - s - 2`. -/
@[simp]
theorem card_partialSubsets {s : ℕ} (hs : 3 ≤ s) : #(partialSubsets s) = 2 ^ s - s - 2 :=
  card_filter_nonempty_card_le_sub_two hs

/-- Block-dimension multiplier `(2 ^ s - s - 2) * (1 + 2 * s * (s - 1))` for the genus-one
zero-block product construction in `s` variables. -/
def genusOneBlockDim (s : ℕ) : ℕ :=
  (2 ^ s - s - 2) * (1 + 2 * s * (s - 1))

theorem genusOneBlockDim_def (s : ℕ) :
    genusOneBlockDim s = (2 ^ s - s - 2) * (1 + 2 * s * (s - 1)) :=
  rfl

/-- At `s = 3` variables, the genus-one block-dimension multiplier equals `39`. -/
@[simp]
theorem genusOneBlockDim_three : genusOneBlockDim 3 = 39 :=
  rfl

/-- For every `s ≥ 3`, the block-dimension multiplier satisfies `39 ≤ genusOneBlockDim s`. -/
theorem thirty_nine_le_genusOneBlockDim {s : ℕ} (hs : 3 ≤ s) : 39 ≤ genusOneBlockDim s := by
  rw [genusOneBlockDim_def]
  have h1 : 3 ≤ 2 ^ s - s - 2 := by
    have hpow := add_five_le_two_pow hs
    omega
  have h2 : 13 ≤ 1 + 2 * s * (s - 1) := by
    have hsub : 2 ≤ s - 1 := by omega
    nlinarith
  nlinarith

end DimensionConstants

/-! ### 2. Partial-Equation Avoidance via Direct Products of Translates -/

section PartialAvoidance

private def reindexBlockLinearEquiv (F : Type*) [Semiring F] {ι : Type*} {k : ℕ} (e : ι ≃ Fin k)
    (n : ℕ) : (ι → (Fin n → F)) ≃ₗ[F] (Fin (k * n) → F) where
  toFun u := finBlockLinearEquiv F F k n (fun j ↦ u (e.symm j))
  invFun v J := (finBlockLinearEquiv F F k n).symm v (e J)
  left_inv u := funext fun J ↦ by simp
  right_inv v := by
    change finBlockLinearEquiv F F k n
      (fun j ↦ (finBlockLinearEquiv F F k n).symm v (e (e.symm j))) = v
    have h : (fun j ↦ (finBlockLinearEquiv F F k n).symm v (e (e.symm j))) =
        (finBlockLinearEquiv F F k n).symm v := funext fun j ↦ by simp
    rw [h, LinearEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_addRight_avoid_partial {F : Type*} [Field F] [Finite F] {s n : ℕ}
    (hs : 3 ≤ s) (hn : 1 ≤ n) {c : Fin s → F} (hc : IsGenusOneForm c)
    {A : Finset (Fin n → F)} (hA : IsFormFree c A) {I : Finset (Fin s)}
    (hI_nonempty : I.Nonempty) (hI_le : #I ≤ s - 2) :
    ∃ t : Fin n → F, ∀ x : Fin s → (Fin n → F),
      (∀ i ∈ I, x i ∈ A.map (Equiv.addRight t).toEmbedding) → ∑ i ∈ I, c i • x i ≠ 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S : Finset (Fin n → F) :=
    (Fintype.piFinset fun _ : I ↦ A).image (fun u ↦ ∑ i : I, c i.1 • u i)
  have hS_ne_univ : S ≠ Finset.univ := by
    by_cases hcardA : #A ≤ 1
    · intro hSu
      have hS_le : #S ≤ 1 := Finset.card_image_le.trans <| by
        rw [Fintype.card_piFinset, Finset.prod_const]
        exact (Nat.pow_le_pow_left hcardA _).trans (by simp)
      rw [hSu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hS_le
      have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hpowF : 2 ≤ Fintype.card F ^ n :=
        le_trans (by simpa using hF) (Nat.pow_le_pow_right (by omega) hn)
      omega
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
      have hcomp_gt : 1 < #(Finset.univ \ I) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hcomp_gt
      let w : Fin n → F := -∑ i ∈ Finset.univ \ I, c i • (if i = j₁ then b else a)
      intro hSu
      obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp (hSu ▸ Finset.mem_univ w : w ∈ S)
      let z : Fin s → (Fin n → F) :=
        fun i ↦ if hi : i ∈ I then u ⟨i, hi⟩ else if i = j₁ then b else a
      have hzA : ∀ i : Fin s, z i ∈ A := fun i ↦ by
        dsimp only [z]
        split_ifs with hi
        · exact Fintype.mem_piFinset.mp hu ⟨i, hi⟩
        · exact hb
        · exact ha
      have hz_sum : ∑ i : Fin s, c i • z i = 0 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ I)]
        have h1 : ∑ i ∈ Finset.univ \ I, c i • z i = -w := by
          rw [neg_neg]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [z, (Finset.mem_sdiff.mp hi).2]
        have h2 : ∑ i ∈ I, c i • z i = w := by
          rw [← Finset.sum_coe_sort I (fun i ↦ c i • z i), ← huw]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [z, i.2]
        rw [h1, h2, neg_add_cancel]
      have heq := (isFormFree_iff c A).mp hA z hzA hz_sum j₁ j₂
      simp only [z, (Finset.mem_sdiff.mp hj₁).2, (Finset.mem_sdiff.mp hj₂).2,
        ↓reduceDIte, ↓reduceIte, hj₁₂.symm] at heq
      exact hab heq.symm
  obtain ⟨w, hw_notMem⟩ : ∃ w : Fin n → F, w ∉ S := by
    by_contra! hall
    exact hS_ne_univ (Finset.eq_univ_of_forall hall)
  let σ : F := ∑ i ∈ I, c i
  have hσ : σ ≠ 0 := hc.sum_ne_zero_of_card_lt hI_nonempty (by omega)
  refine ⟨-(σ⁻¹ • w), fun x hx hsum ↦ ?_⟩
  let u : I → (Fin n → F) := fun i ↦ x i.1 - (-(σ⁻¹ • w))
  have hu_mem : u ∈ Fintype.piFinset fun _ : I ↦ A := by
    rw [Fintype.mem_piFinset]
    intro i
    rcases Finset.mem_map.mp (hx i.1 i.2) with ⟨y, hyA, hyx⟩
    dsimp only [u]
    rw [← hyx]
    change (y + -(σ⁻¹ • w)) - -(σ⁻¹ • w) ∈ A
    rwa [add_sub_cancel_right]
  have hu_sum : ∑ i : I, c i.1 • u i = w := by
    rw [Finset.sum_coe_sort I (fun i ↦ c i • (x i - (-(σ⁻¹ • w))))]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [hsum, zero_sub, smul_neg, neg_neg, smul_smul]
    change (σ * σ⁻¹) • w = w
    rw [mul_inv_cancel₀ hσ, one_smul]
  exact hw_notMem (Finset.mem_image.mpr ⟨u, hu_mem, hu_sum⟩)

/-- Over any finite field `F`, given `3 ≤ s`, `1 ≤ n`, a genus-one linear form `c : Fin s → F`, and
a `c`-free subset `A ⊆ Fin n → F`, there exists a `c`-free subset
`A' ⊆ Fin ((2 ^ s - s - 2) * n) → F` of cardinality `#A ^ (2 ^ s - s - 2)` avoiding `0` and all
solutions in `A'` to `∑ i ∈ I, c i • x i = 0` for every nonempty `I : Finset (Fin s)` with
`#I ≤ s - 2`. -/
theorem exists_isFormFree_partial_avoidance {F : Type*} [Field F] [Finite F] {s n : ℕ}
    (hs : 3 ≤ s) (hn : 1 ≤ n) {c : Fin s → F} (hc : IsGenusOneForm c)
    {A : Finset (Fin n → F)} (hA : IsFormFree c A) :
    ∃ A' : Finset (Fin ((2 ^ s - s - 2) * n) → F),
      IsFormFree c A' ∧
      #A' = #A ^ (2 ^ s - s - 2) ∧
      (∀ I : Finset (Fin s), I.Nonempty → #I ≤ s - 2 →
        ∀ x : Fin s → (Fin ((2 ^ s - s - 2) * n) → F),
          (∀ i ∈ I, x i ∈ A') → ∑ i ∈ I, c i • x i ≠ 0) ∧
      (0 : Fin ((2 ^ s - s - 2) * n) → F) ∉ A' := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let k : ℕ := 2 ^ s - s - 2
  have hk_pos : 1 ≤ k := by have := add_five_le_two_pow hs; omega
  rcases A.eq_empty_or_nonempty with rfl | _
  · refine ⟨∅, isFormFree_empty c, ?_, ?_, Finset.notMem_empty _⟩
    · rw [Finset.card_empty, Finset.card_empty, zero_pow (by omega : 2 ^ s - s - 2 ≠ 0)]
    · intro I ⟨i₀, hi₀⟩ _ x hx
      exact absurd (hx i₀ hi₀) (Finset.notMem_empty _)
  · let Idx : Type := {I : Finset (Fin s) // I ∈ partialSubsets s}
    choose t ht using fun J : Idx ↦
      exists_addRight_avoid_partial hs hn hc hA
        (mem_partialSubsets_iff.mp J.2).1 (mem_partialSubsets_iff.mp J.2).2
    let P₀ : Finset (Idx → (Fin n → F)) :=
      Fintype.piFinset fun J : Idx ↦ A.map (Equiv.addRight (t J)).toEmbedding
    have hcard_Idx : Fintype.card Idx = k := (Fintype.card_coe _).trans (card_partialSubsets hs)
    let eIdx : Idx ≃ Fin k := Fintype.equivOfCardEq (hcard_Idx.trans (Fintype.card_fin k).symm)
    let eFlat : (Idx → (Fin n → F)) ≃ₗ[F] (Fin (k * n) → F) := reindexBlockLinearEquiv F eIdx n
    let A' : Finset (Fin (k * n) → F) := P₀.map eFlat.toEquiv.toEmbedding
    have hA'_free : IsFormFree c A' :=
      (IsFormFree.piFinset fun J ↦ hA.map_addRight hc.isTranslationInvariantForm (t J)
        ).map_linearEquiv eFlat
    have hA'_card : #A' = #A ^ k := by
      rw [Finset.card_map, Fintype.card_piFinset]
      simp_rw [Finset.card_map]
      rw [Finset.prod_const, Finset.card_univ, hcard_Idx]
    have hA'_part : ∀ I : Finset (Fin s), I.Nonempty → #I ≤ s - 2 →
        ∀ x : Fin s → (Fin (k * n) → F),
          (∀ i ∈ I, x i ∈ A') → ∑ i ∈ I, c i • x i ≠ 0 := by
      intro I hI₁ hI₂ x hx hsum
      let J : Idx := ⟨I, mem_partialSubsets_iff.mpr ⟨hI₁, hI₂⟩⟩
      let projJ : (Fin (k * n) → F) →ₗ[F] (Fin n → F) :=
        { toFun := fun v ↦ eFlat.symm v J, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hxJ : ∀ i ∈ I, projJ (x i) ∈ A.map (Equiv.addRight (t J)).toEmbedding := fun i hi ↦ by
        rcases Finset.mem_map.mp (hx i hi) with ⟨u, huP₀, hux⟩
        have hsymm : eFlat.symm (x i) = u := by rw [← hux]; exact eFlat.symm_apply_apply u
        change eFlat.symm (x i) J ∈ _
        rw [hsymm]
        exact Fintype.mem_piFinset.mp huP₀ J
      have hsumJ : ∑ i ∈ I, c i • projJ (x i) = 0 := by
        simp_rw [← map_smul]; rw [← map_sum, hsum, map_zero]
      exact ht J (fun i ↦ projJ (x i)) hxJ hsumJ
    have h0_notMem : (0 : Fin (k * n) → F) ∉ A' := fun h0 ↦
      hA'_part {⟨0, by omega⟩} (Finset.singleton_nonempty _) (by simp; omega) (fun _ ↦ 0)
        (fun _ _ ↦ h0) (by simp)
    exact ⟨A', hA'_free, hA'_card, hA'_part, h0_notMem⟩

end PartialAvoidance

/-! ### 3. Two-Coordinate Linear Shear and Mixed-Equation Avoidance -/

section TwoCoordShear

/-- Given coefficients `c : Fin s → F` over a field `F` and indices `ℓ, m : Fin s`, the `F`-linear
shear on `(Fin n → F) × (Fin n → F)` sending `(x, y)` to `(x + (c m / c ℓ) • y, x - y)`. -/
def twoCoordShear {F : Type*} [Field F] {s : ℕ} (c : Fin s → F) (ℓ m : Fin s) (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) →ₗ[F] ((Fin n → F) × (Fin n → F)) where
  toFun p := (p.1 + (c m / c ℓ) • p.2, p.1 - p.2)
  map_add' p q := by
    ext i <;> simp <;> ring
  map_smul' r p := by
    ext i <;> simp <;> ring

theorem twoCoordShear_def {F : Type*} [Field F] {s : ℕ} (c : Fin s → F) (ℓ m : Fin s) (n : ℕ)
    (p : (Fin n → F) × (Fin n → F)) :
    twoCoordShear c ℓ m n p = (p.1 + (c m / c ℓ) • p.2, p.1 - p.2) :=
  rfl

@[simp, grind =]
theorem twoCoordShear_apply {F : Type*} [Field F] {s : ℕ} (c : Fin s → F) (ℓ m : Fin s) (n : ℕ)
    (p : (Fin n → F) × (Fin n → F)) :
    twoCoordShear c ℓ m n p = (p.1 + (c m / c ℓ) • p.2, p.1 - p.2) :=
  rfl

/-- For a genus-one form `c : Fin s → F` in `s ≥ 3` variables and distinct indices `ℓ ≠ m`, the
two-coordinate shear `(x, y) ↦ (x + (c m / c ℓ) • y, x - y)` bundled as an `F`-linear equivalence
on `(Fin n → F) × (Fin n → F)` over a field `F` of arbitrary characteristic. -/
def twoCoordShearEquiv {F : Type*} [Field F] {s : ℕ} {c : Fin s → F} (hc : IsGenusOneForm c)
    (hs : 3 ≤ s) {ℓ m : Fin s} (hℓm : ℓ ≠ m) (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) ≃ₗ[F] ((Fin n → F) × (Fin n → F)) where
  toLinearMap := twoCoordShear c ℓ m n
  invFun q :=
    ((c ℓ / (c ℓ + c m)) • q.1 + (c m / (c ℓ + c m)) • q.2,
     (c ℓ / (c ℓ + c m)) • (q.1 - q.2))
  left_inv p := by
    have hcℓ : c ℓ ≠ 0 := hc.coeff_ne_zero (by omega) ℓ
    have hcℓm : c ℓ + c m ≠ 0 := hc.add_coeff_ne_zero hs hℓm
    ext i <;>
    · dsimp only [twoCoordShear]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  right_inv q := by
    have hcℓ : c ℓ ≠ 0 := hc.coeff_ne_zero (by omega) ℓ
    have hcℓm : c ℓ + c m ≠ 0 := hc.add_coeff_ne_zero hs hℓm
    ext i <;>
    · dsimp only [twoCoordShear]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

theorem twoCoordShearEquiv_def {F : Type*} [Field F] {s : ℕ} {c : Fin s → F}
    (hc : IsGenusOneForm c) (hs : 3 ≤ s) {ℓ m : Fin s} (hℓm : ℓ ≠ m) (n : ℕ) :
    (twoCoordShearEquiv hc hs hℓm n).toLinearMap = twoCoordShear c ℓ m n :=
  rfl

@[simp, grind =]
theorem twoCoordShearEquiv_apply {F : Type*} [Field F] {s : ℕ} {c : Fin s → F}
    (hc : IsGenusOneForm c) (hs : 3 ≤ s) {ℓ m : Fin s} (hℓm : ℓ ≠ m) (n : ℕ)
    (p : (Fin n → F) × (Fin n → F)) :
    twoCoordShearEquiv hc hs hℓm n p = (p.1 + (c m / c ℓ) • p.2, p.1 - p.2) :=
  rfl

@[simp, grind =]
theorem twoCoordShearEquiv_symm_apply {F : Type*} [Field F] {s : ℕ} {c : Fin s → F}
    (hc : IsGenusOneForm c) (hs : 3 ≤ s) {ℓ m : Fin s} (hℓm : ℓ ≠ m) (n : ℕ)
    (q : (Fin n → F) × (Fin n → F)) :
    (twoCoordShearEquiv hc hs hℓm n).symm q =
      ((c ℓ / (c ℓ + c m)) • q.1 + (c m / (c ℓ + c m)) • q.2,
       (c ℓ / (c ℓ + c m)) • (q.1 - q.2)) :=
  rfl

/-- Over any field `F`, if `c : Fin s → F` (`3 ≤ s`) has genus one, `A ⊆ Fin n → F` is `c`-free and
avoids all nonempty partial equations of size at most `s - 2`, and `ℓ ≠ m`, then no
`y ∈ (A ×ˢ A).image (twoCoordShearEquiv hc hs hℓm n)` and `x` with
`∀ i ∈ Finset.univ \ {ℓ, m}, x i ∈ A ×ˢ A` satisfy
`c ℓ • y + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • x i = 0`. -/
theorem twoCoordShear_no_solution {F : Type*} [Field F] [DecidableEq F] {s n : ℕ}
    (hs : 3 ≤ s) {c : Fin s → F} (hc : IsGenusOneForm c) {A : Finset (Fin n → F)}
    (hA : IsFormFree c A)
    (hpart : ∀ I : Finset (Fin s), I.Nonempty → #I ≤ s - 2 →
      ∀ x : Fin s → (Fin n → F), (∀ i ∈ I, x i ∈ A) → ∑ i ∈ I, c i • x i ≠ 0)
    {ℓ m : Fin s} (hℓm : ℓ ≠ m)
    {y : (Fin n → F) × (Fin n → F)}
    (hy : y ∈ (A ×ˢ A).image (twoCoordShearEquiv hc hs hℓm n))
    {x : Fin s → (Fin n → F) × (Fin n → F)}
    (hx : ∀ i ∈ Finset.univ \ {ℓ, m}, x i ∈ A ×ˢ A) :
    c ℓ • y + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • x i ≠ 0 := by
  intro hsum
  obtain ⟨⟨a, b⟩, hab, hy_eq⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  rw [twoCoordShearEquiv_apply] at hy_eq
  let z : Fin s → (Fin n → F) := fun i ↦ if i = ℓ then a else if i = m then b else (x i).1
  have hzA : ∀ i : Fin s, z i ∈ A := fun i ↦ by
    dsimp only [z]
    split_ifs with hiℓ him
    · exact ha
    · exact hb
    · have hi : i ∈ Finset.univ \ {ℓ, m} := by simp [hiℓ, him]
      exact (Finset.mem_product.mp (hx i hi)).1
  have hcℓ : c ℓ ≠ 0 := hc.coeff_ne_zero (by omega) ℓ
  have hz_sum : ∑ i : Fin s, c i • z i = 0 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({ℓ, m} : Finset (Fin s)))]
    have hrest : ∑ i ∈ Finset.univ \ {ℓ, m}, c i • z i =
        ∑ i ∈ Finset.univ \ {ℓ, m}, c i • (x i).1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_not : i ≠ ℓ ∧ i ≠ m := by simpa using hi
      simp [z, hi_not.1, hi_not.2]
    have hpair : ∑ i ∈ ({ℓ, m} : Finset (Fin s)), c i • z i = c ℓ • y.1 := by
      rw [Finset.sum_pair hℓm]
      simp only [z, ↓reduceIte, hℓm.symm, ← hy_eq, smul_add, smul_smul]
      rw [mul_div_cancel₀ (c m) hcℓ]
    have hfst : c ℓ • y.1 + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • (x i).1 = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hsum
    rw [hrest, hpair, add_comm]
    exact hfst
  have hab_eq : a = b := by
    have h := (isFormFree_iff c A).mp hA z hzA hz_sum ℓ m
    simpa [z, hℓm.symm] using h
  have hsnd : c ℓ • y.2 + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • (x i).2 = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hsum
  have hy2 : y.2 = 0 := by
    rw [← hy_eq, hab_eq, sub_self]
  rw [hy2, smul_zero, zero_add] at hsnd
  let I : Finset (Fin s) := Finset.univ \ {ℓ, m}
  have hI_card : #I = s - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hℓm]
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  exact hpart I hI_nonempty (by omega) (fun i ↦ (x i).2)
    (fun i hi ↦ (Finset.mem_product.mp (hx i hi)).2) hsnd

/-- Complete local two-coordinate shear properties: both `A ×ˢ A` and its image under
`twoCoordShearEquiv hc hs hℓm n` are `c`-free of size `#A ^ 2`, and no mixed solution
`c ℓ • y + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • x i = 0` exists. -/
theorem isFormFree_twoCoordShear_image {F : Type*} [Field F] [DecidableEq F] {s n : ℕ}
    (hs : 3 ≤ s) {c : Fin s → F} (hc : IsGenusOneForm c) {A : Finset (Fin n → F)}
    (hA : IsFormFree c A)
    (hpart : ∀ I : Finset (Fin s), I.Nonempty → #I ≤ s - 2 →
      ∀ x : Fin s → (Fin n → F), (∀ i ∈ I, x i ∈ A) → ∑ i ∈ I, c i • x i ≠ 0)
    {ℓ m : Fin s} (hℓm : ℓ ≠ m) :
    IsFormFree c (A ×ˢ A) ∧
      #(A ×ˢ A) = #A ^ 2 ∧
      IsFormFree c ((A ×ˢ A).image (twoCoordShearEquiv hc hs hℓm n)) ∧
      #((A ×ˢ A).image (twoCoordShearEquiv hc hs hℓm n)) = #A ^ 2 ∧
      ∀ y ∈ (A ×ˢ A).image (twoCoordShearEquiv hc hs hℓm n),
        ∀ x : Fin s → (Fin n → F) × (Fin n → F),
          (∀ i ∈ Finset.univ \ {ℓ, m}, x i ∈ A ×ˢ A) →
          c ℓ • y + ∑ i ∈ Finset.univ \ {ℓ, m}, c i • x i ≠ 0 := by
  have hprod_free : IsFormFree c (A ×ˢ A) := hA.product hA
  have hprod_card : #(A ×ˢ A) = #A ^ 2 := by rw [Finset.card_product, sq]
  refine ⟨hprod_free, hprod_card,
    (isFormFree_image_linearEquiv_iff c (A ×ˢ A) (twoCoordShearEquiv hc hs hℓm n)).mpr hprod_free,
    ?_, fun y hy x hx ↦ twoCoordShear_no_solution hs hc hA hpart hℓm hy hx⟩
  rw [Finset.card_image_of_injective _ (twoCoordShearEquiv hc hs hℓm n).injective, hprod_card]

end TwoCoordShear

/-! ### 4. Extended Zero-Block Product Construction and Beating Direct Products -/

section ExtendedProduct

private def offDiagBlockLinearEquiv (F : Type*) [Semiring F] {P : Type*} (V : Type*)
    [AddCommMonoid V] [Module F V] :
    (V × (P → V × V)) ≃ₗ[F] ((Unit ⊕ (P × Bool)) → V) where
  toFun m idx :=
    match idx with
    | Sum.inl () => m.1
    | Sum.inr (p, false) => (m.2 p).1
    | Sum.inr (p, true) => (m.2 p).2
  invFun u :=
    (u (Sum.inl ()), fun p ↦ (u (Sum.inr (p, false)), u (Sum.inr (p, true))))
  left_inv _ := rfl
  right_inv u := funext fun idx ↦ by rcases idx with ⟨⟨⟩⟩ | ⟨p, _ | _⟩ <;> rfl
  map_add' _ _ := funext fun idx ↦ by rcases idx with ⟨⟨⟩⟩ | ⟨p, _ | _⟩ <;> rfl
  map_smul' _ _ := funext fun idx ↦ by rcases idx with ⟨⟨⟩⟩ | ⟨p, _ | _⟩ <;> rfl

private def piMapLinearEquiv (F : Type*) [Semiring F] {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] [Module F M] [Module F N] (r : ℕ) (e : M ≃ₗ[F] N) :
    (Fin r → M) ≃ₗ[F] (Fin r → N) where
  toFun u t := e (u t)
  invFun v t := e.symm (v t)
  left_inv u := funext fun t ↦ e.symm_apply_apply (u t)
  right_inv v := funext fun t ↦ e.apply_symm_apply (v t)
  map_add' u₁ u₂ := funext fun t ↦ map_add e (u₁ t) (u₂ t)
  map_smul' a u := funext fun t ↦ map_smul e a (u t)

private lemma isFormFree_zeroBlockUnion_genusOne {F : Type*} [Field F] [DecidableEq F]
    {s m r : ℕ} (hs : 3 ≤ s) {c : Fin s → F} (hc : IsGenusOneForm c)
    {A' : Finset (Fin m → F)} (hA'_free : IsFormFree c A')
    (hA'_part : ∀ I : Finset (Fin s), I.Nonempty → #I ≤ s - 2 →
      ∀ x : Fin s → (Fin m → F), (∀ i ∈ I, x i ∈ A') → ∑ i ∈ I, c i • x i ≠ 0) :
    let P := {p : Fin s × Fin s // p ∈ (Finset.univ : Finset (Fin s)).offDiag}
    let A₁₀ := A' ×ˢ Fintype.piFinset (fun _ : P ↦ A' ×ˢ A')
    let A₂₀ := A' ×ˢ Fintype.piFinset (fun p : P ↦
      (A' ×ˢ A').image (twoCoordShearEquiv hc hs (Finset.mem_offDiag.mp p.2).2.2 m))
    IsFormFree c (zeroBlockUnion A₁₀ A₂₀ r) := by
  intro P A₁₀ A₂₀
  have hA₁₀_free : IsFormFree c A₁₀ :=
    hA'_free.product (IsFormFree.piFinset fun _ ↦ hA'_free.product hA'_free)
  have hA₂₀_free : IsFormFree c A₂₀ :=
    hA'_free.product (IsFormFree.piFinset fun p ↦
      (isFormFree_image_linearEquiv_iff c (A' ×ˢ A')
        (twoCoordShearEquiv hc hs (Finset.mem_offDiag.mp p.2).2.2 m)).mpr
        (hA'_free.product hA'_free))
  rw [isFormFree_iff]
  intro b hb hsum i₁ i₂
  choose ρ hρ using fun i ↦ mem_zeroBlockUnion_iff.mp (hb i)
  have hsum_block : ∀ t : Fin r, ∑ i : Fin s, c i • b i t = 0 := fun t ↦ by
    simpa [Finset.sum_apply] using congrFun hsum t
  by_cases hcase1 : ∃ j : Fin r, ∀ i : Fin s, ρ i = j
  · obtain ⟨j, hj⟩ := hcase1
    exact (isFormFree_iff c (zeroBlockSlice A₁₀ A₂₀ j)).mp
      (hA₁₀_free.zeroBlockSlice hA₂₀_free j) b (fun i ↦ hj i ▸ hρ i) hsum i₁ i₂
  · by_cases hcase2 : ∃ j : Fin r,
        2 ≤ #(Finset.univ.filter fun i : Fin s ↦ ρ i = j) ∧
        #(Finset.univ.filter fun i : Fin s ↦ ρ i = j) ≤ s - 1
    · obtain ⟨j, hj_ge, hj_le⟩ := hcase2
      let I : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ ¬ ρ i = j
      have htot_card := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s))) (p := fun i ↦ ρ i = j)
      rw [Finset.card_univ, Fintype.card_fin] at htot_card
      have hI_pos : 1 ≤ #I := by
        change 1 ≤ #(Finset.univ.filter fun i : Fin s ↦ ¬ ρ i = j); omega
      have hI_le : #I ≤ s - 2 := by
        change #(Finset.univ.filter fun i : Fin s ↦ ¬ ρ i = j) ≤ s - 2; omega
      have hx_mem : ∀ i ∈ I, (b i j).1 ∈ A' := fun i hi ↦ by
        rcases mem_zeroBlockSlice_iff.mp (hρ i) with ⟨_, hlt, hgt⟩
        rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with hij | hji
        · exact (Finset.mem_product.mp (hgt j hij)).1
        · exact (Finset.mem_product.mp (hlt j hji)).1
      have hx_sum : ∑ i ∈ I, c i • (b i j).1 = 0 := by
        let proj₁ : ((Fin m → F) × (P → (Fin m → F) × (Fin m → F))) →ₗ[F] (Fin m → F) :=
          LinearMap.fst F (Fin m → F) (P → (Fin m → F) × (Fin m → F))
        have hfull : ∑ i : Fin s, c i • (b i j).1 = 0 := by
          change ∑ i : Fin s, c i • proj₁ (b i j) = 0
          simp_rw [← map_smul]; rw [← map_sum, hsum_block j, map_zero]
        rw [Finset.sum_subset (Finset.subset_univ I), hfull]
        intro i _ hiI
        have hρij : ρ i = j := by
          by_contra hne; exact hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hρij ▸ (mem_zeroBlockSlice_iff.mp (hρ i)).1]
      exact absurd hx_sum
        (hA'_part I (Finset.card_pos.mp hI_pos) hI_le (fun i ↦ (b i j).1) hx_mem)
    · have hρ_inj : Function.Injective ρ := by
        intro a₁ a₂ ha
        by_contra hne
        let F_a : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ ρ i = ρ a₁
        have hpair_sub : ({a₁, a₂} : Finset (Fin s)) ⊆ F_a := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with hx1 | hx2
          · exact hx1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, rfl⟩
          · exact Finset.mem_singleton.mp hx2 ▸
              Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, ha.symm⟩
        have hge2 : 2 ≤ #F_a := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hpair_sub)
        have hle_s : #F_a ≤ s := (Finset.card_le_univ F_a).trans_eq (Fintype.card_fin s)
        rcases eq_or_lt_of_le hle_s with heq_s | hlt_s
        · have hF_univ : F_a = Finset.univ :=
            Finset.eq_univ_of_card F_a (heq_s.trans (Fintype.card_fin s).symm)
          refine hcase1 ⟨ρ a₁, fun i ↦ ?_⟩
          have hi : i ∈ F_a := hF_univ.symm ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2
        · exact hcase2 ⟨ρ a₁, hge2, by change #F_a ≤ s - 1; omega⟩
      let Im : Finset (Fin r) := Finset.univ.image ρ
      have hIm_card : #Im = s := by
        rw [Finset.card_image_of_injective _ hρ_inj, Finset.card_univ, Fintype.card_fin]
      have hIm_nonempty : Im.Nonempty := Finset.card_pos.mp (by omega)
      let r₁ : Fin r := Im.min' hIm_nonempty
      obtain ⟨ℓ, _, hρℓ⟩ := Finset.mem_image.mp (Im.min'_mem hIm_nonempty)
      let Im' : Finset (Fin r) := Im.erase r₁
      have hIm'_card : #Im' = s - 1 := by
        rw [Finset.card_erase_of_mem (Im.min'_mem hIm_nonempty), hIm_card]
      have hIm'_nonempty : Im'.Nonempty := Finset.card_pos.mp (by omega)
      let r₂ : Fin r := Im'.min' hIm'_nonempty
      have hr₂_mem : r₂ ∈ Im' := Im'.min'_mem hIm'_nonempty
      have hr₂_ne : r₂ ≠ r₁ := Finset.ne_of_mem_erase hr₂_mem
      have hr₁₂ : r₁ < r₂ :=
        lt_of_le_of_ne (Im.min'_le r₂ (Finset.mem_of_mem_erase hr₂_mem)) hr₂_ne.symm
      obtain ⟨mIdx, _, hρm⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hr₂_mem)
      have hℓm : ℓ ≠ mIdx := fun hEq ↦ hr₂_ne (hρm.symm.trans (congrArg ρ hEq.symm |>.trans hρℓ))
      let p₀ : P :=
        ⟨(ℓ, mIdx), Finset.mem_offDiag.mpr ⟨Finset.mem_univ ℓ, Finset.mem_univ mIdx, hℓm⟩⟩
      have hy_mem : (b ℓ r₂).2 p₀ ∈ (A' ×ˢ A').image (twoCoordShearEquiv hc hs hℓm m) :=
        Fintype.mem_piFinset.mp
          (Finset.mem_product.mp ((mem_zeroBlockSlice_iff.mp (hρ ℓ)).2.2 r₂ (hρℓ.symm ▸ hr₁₂))).2 p₀
      have hx_mem : ∀ i ∈ Finset.univ \ {ℓ, mIdx}, (b i r₂).2 p₀ ∈ A' ×ˢ A' := fun i hi ↦ by
        have hi_not : i ≠ ℓ ∧ i ≠ mIdx := by simpa using hi
        have hρi_Im' : ρ i ∈ Im' := Finset.mem_erase.mpr
          ⟨fun hEq ↦ hi_not.1 (hρ_inj (hEq.trans hρℓ.symm)),
           Finset.mem_image_of_mem ρ (Finset.mem_univ i)⟩
        have hr₂_lt : r₂ < ρ i := lt_of_le_of_ne (Im'.min'_le (ρ i) hρi_Im')
          (fun hEq ↦ hi_not.2 (hρ_inj (hEq.symm.trans hρm.symm)))
        exact Fintype.mem_piFinset.mp
          (Finset.mem_product.mp ((mem_zeroBlockSlice_iff.mp (hρ i)).2.1 r₂ hr₂_lt)).2 p₀
      have hbm0 : b mIdx r₂ = 0 := hρm ▸ (mem_zeroBlockSlice_iff.mp (hρ mIdx)).1
      have hproj_sum :
          c ℓ • (b ℓ r₂).2 p₀ + ∑ i ∈ Finset.univ \ {ℓ, mIdx}, c i • (b i r₂).2 p₀ = 0 := by
        let projP : ((Fin m → F) × (P → (Fin m → F) × (Fin m → F))) →ₗ[F]
            ((Fin m → F) × (Fin m → F)) :=
          { toFun := fun u ↦ u.2 p₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hfull : ∑ i : Fin s, c i • (b i r₂).2 p₀ = 0 := by
          change ∑ i : Fin s, c i • projP (b i r₂) = 0
          simp_rw [← map_smul]; rw [← map_sum, hsum_block r₂, map_zero]
        rw [← Finset.sum_sdiff (Finset.subset_univ ({ℓ, mIdx} : Finset (Fin s))),
          Finset.sum_pair hℓm] at hfull
        have hm_zero : c mIdx • (b mIdx r₂).2 p₀ = 0 := by simp [hbm0]
        rwa [hm_zero, add_zero, add_comm] at hfull
      exact absurd hproj_sum
        (twoCoordShear_no_solution hs hc hA'_free hA'_part hℓm hy_mem hx_mem)

/-- Over any finite field `F`, if `3 ≤ s`, `1 ≤ n`, `1 ≤ r`, `c : Fin s → F` has genus one, and
`A ⊆ Fin n → F` is `c`-free, then there exists a `c`-free subset
`B ⊆ Fin (genusOneBlockDim s * n * r) → F` of cardinality
`r * #A ^ (genusOneBlockDim s * (r - 1))`. -/
theorem exists_isFormFree_genusOne_mul {F : Type*} [Field F] [Finite F] {s n r : ℕ}
    (hs : 3 ≤ s) (hn : 1 ≤ n) (hr : 1 ≤ r) {c : Fin s → F} (hc : IsGenusOneForm c)
    {A : Finset (Fin n → F)} (hA : IsFormFree c A) :
    ∃ B : Finset (Fin (genusOneBlockDim s * n * r) → F),
      IsFormFree c B ∧ #B = r * #A ^ (genusOneBlockDim s * (r - 1)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let k : ℕ := 2 ^ s - s - 2
  obtain ⟨A', hA'_free, hA'_card, hA'_part, h0_notMem⟩ :=
    exists_isFormFree_partial_avoidance hs hn hc hA
  let P : Type := {p : Fin s × Fin s // p ∈ (Finset.univ : Finset (Fin s)).offDiag}
  have hcard_P : Fintype.card P = s * (s - 1) := by
    rw [Fintype.card_coe, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_left_distrib, mul_one]
  let V : Type _ := Fin (k * n) → F
  let M₀ : Type _ := V × (P → V × V)
  let A₁₀ : Finset M₀ := A' ×ˢ Fintype.piFinset (fun _ : P ↦ A' ×ˢ A')
  let A₂₀ : Finset M₀ :=
    A' ×ˢ Fintype.piFinset (fun p : P ↦
      (A' ×ˢ A').image (twoCoordShearEquiv hc hs (Finset.mem_offDiag.mp p.2).2.2 (k * n)))
  have h0₁ : (0 : M₀) ∉ A₁₀ := fun h ↦ h0_notMem (Finset.mem_product.mp h).1
  have h0₂ : (0 : M₀) ∉ A₂₀ := fun h ↦ h0_notMem (Finset.mem_product.mp h).1
  have hA₁₀_card : #A₁₀ = #A ^ genusOneBlockDim s := by
    rw [Finset.card_product, Fintype.card_piFinset]
    simp_rw [Finset.card_product, ← sq]
    rw [Finset.prod_const, Finset.card_univ, hcard_P, ← pow_mul, ← pow_succ', hA'_card, ← pow_mul]
    congr 1; rw [genusOneBlockDim_def]; ring
  have hA₂₀_card : #A₂₀ = #A ^ genusOneBlockDim s := by
    rw [Finset.card_product, Fintype.card_piFinset]
    have hsheared_card : ∀ p : P,
        #((A' ×ˢ A').image
          (twoCoordShearEquiv hc hs (Finset.mem_offDiag.mp p.2).2.2 (k * n))) = #A' ^ 2 :=
      fun p ↦ by
      rw [Finset.card_image_of_injective _
        (twoCoordShearEquiv hc hs (Finset.mem_offDiag.mp p.2).2.2 (k * n)).injective,
        Finset.card_product, sq]
    simp_rw [hsheared_card]
    rw [Finset.prod_const, Finset.card_univ, hcard_P, ← pow_mul, ← pow_succ', hA'_card, ← pow_mul]
    congr 1; rw [genusOneBlockDim_def]; ring
  let B₀ : Finset (Fin r → M₀) := zeroBlockUnion A₁₀ A₂₀ r
  have hB₀_card : #B₀ = r * #A ^ (genusOneBlockDim s * (r - 1)) := by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
    rw [card_zeroBlockUnion h0₁ h0₂ hA₁₀_card hA₂₀_card r, hr', Nat.add_sub_cancel, ← pow_mul]
  have hB₀_free : IsFormFree c B₀ :=
    isFormFree_zeroBlockUnion_genusOne hs hc hA'_free hA'_part
  let mFactor : ℕ := 1 + 2 * s * (s - 1)
  have hcard_IdxM : Fintype.card (Unit ⊕ (P × Bool)) = mFactor := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hcard_P, Fintype.card_bool]
    dsimp only [mFactor]; ring
  let eIdxM : (Unit ⊕ (P × Bool)) ≃ Fin mFactor :=
    Fintype.equivOfCardEq (hcard_IdxM.trans (Fintype.card_fin mFactor).symm)
  have hdim_eq : mFactor * (k * n) = genusOneBlockDim s * n := by
    dsimp only [mFactor, k]; rw [genusOneBlockDim_def]; ring
  let eM : M₀ ≃ₗ[F] (Fin (genusOneBlockDim s * n) → F) :=
    hdim_eq ▸ (offDiagBlockLinearEquiv F V).trans (reindexBlockLinearEquiv F eIdxM (k * n))
  let eTotal : (Fin r → M₀) ≃ₗ[F] (Fin (genusOneBlockDim s * n * r) → F) :=
    (piMapLinearEquiv F r eM).trans (finBlockRightLinearEquiv F F (genusOneBlockDim s * n) r)
  refine ⟨B₀.map eTotal.toEquiv.toEmbedding, hB₀_free.map_linearEquiv eTotal, ?_⟩
  rw [Finset.card_map, hB₀_card]

/-- Over any finite field `F`, given `3 ≤ s`, `1 ≤ n`, a genus-one linear form `c : Fin s → F`, and
a `c`-free subset `A ⊆ Fin n → F` of cardinality `(#A : ℝ) = α ^ n`, there exist a higher dimension
`m > n` and a `c`-free subset `B ⊆ Fin m → F` satisfying `(#B : ℝ) > α ^ m`. -/
theorem exists_isFormFree_genusOne_card_gt_pow {F : Type*} [Field F] [Finite F] {s n : ℕ}
    (hs : 3 ≤ s) (hn : 1 ≤ n) {c : Fin s → F} (hc : IsGenusOneForm c)
    {A : Finset (Fin n → F)} (hA : IsFormFree c A) {α : ℝ} (hcard : (#A : ℝ) = α ^ n) :
    ∃ m > n, ∃ B : Finset (Fin m → F), IsFormFree c B ∧ (#B : ℝ) > α ^ m := by
  by_cases hA0 : #A = 0
  · have hα0 : α = 0 := by
      have hpow0 : α ^ n = 0 := by simpa [hA0] using hcard.symm
      by_contra hne; exact pow_ne_zero n hne hpow0
    refine ⟨n + 1, by omega, {0}, isFormFree_singleton c 0, ?_⟩
    rw [hα0, zero_pow (by omega), Finset.card_singleton]; norm_num
  · have hA_pos : 1 ≤ #A := Nat.one_le_iff_ne_zero.mpr hA0
    let d : ℕ := genusOneBlockDim s
    have hd : 39 ≤ d := thirty_nine_le_genusOneBlockDim hs
    let r : ℕ := #A ^ d + 1
    have hr : 2 ≤ r := by have := Nat.one_le_pow d #A hA_pos; omega
    obtain ⟨B, hB_free, hB_card⟩ :=
      exists_isFormFree_genusOne_mul hs hn (by omega : 1 ≤ r) hc hA
    have hm_gt : d * n * r > n := by
      have hdr : 2 ≤ d * r := by nlinarith
      nlinarith
    have hB_gt_nat : #A ^ (d * r) < #B := by
      rw [hB_card]
      have hmul : (#A ^ d + 1) * #A ^ (d * (r - 1)) = #A ^ (d * r) + #A ^ (d * (r - 1)) := by
        rw [add_mul, one_mul, ← pow_add]
        have hexp : d + d * (r - 1) = d * r := by
          have hr1 : 1 + (r - 1) = r := by omega
          calc d + d * (r - 1) = d * (1 + (r - 1)) := by ring
            _ = d * r := by rw [hr1]
        rw [hexp]
      change #A ^ (d * r) < (#A ^ d + 1) * #A ^ (d * (r - 1))
      rw [hmul]
      have hpos : 1 ≤ #A ^ (d * (r - 1)) := Nat.one_le_pow _ #A hA_pos
      omega
    refine ⟨d * n * r, hm_gt, B, hB_free, ?_⟩
    have hB_gt_real : ((#A : ℝ) ^ (d * r)) < (#B : ℝ) := by exact_mod_cast hB_gt_nat
    have hpow_eq : ((#A : ℝ) ^ (d * r)) = α ^ (d * n * r) := by
      rw [hcard, ← pow_mul]; congr 1; ring
    linarith

/-- Root-rate formulation for genus-one equations: for any `c`-free subset `A ⊆ Fin n → F` (`3 ≤ s`,
`1 ≤ n`), there exist `m > n` and a `c`-free subset `B ⊆ Fin m → F` satisfying
`(#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ))`. -/
theorem exists_isFormFree_genusOne_rpow_gt {F : Type*} [Field F] [Finite F] {s n : ℕ}
    (hs : 3 ≤ s) (hn : 1 ≤ n) {c : Fin s → F} (hc : IsGenusOneForm c)
    {A : Finset (Fin n → F)} (hA : IsFormFree c A) :
    ∃ m > n, ∃ B : Finset (Fin m → F),
      IsFormFree c B ∧ (#B : ℝ) ^ (1 / (m : ℝ)) > (#A : ℝ) ^ (1 / (n : ℝ)) := by
  let α : ℝ := (#A : ℝ) ^ (1 / (n : ℝ))
  have hα_nonneg : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg #A) _
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hcard : (#A : ℝ) = α ^ n := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg #A), one_div_mul_cancel hn_ne,
      Real.rpow_one]
  obtain ⟨m, hmn, B, hB, hBgt⟩ := exists_isFormFree_genusOne_card_gt_pow hs hn hc hA hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_trans hn hmn
  refine ⟨m, hmn, B, hB, ?_⟩
  have hrpow : (α ^ m) ^ (1 / (m : ℝ)) < (#B : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_lt_rpow (pow_nonneg hα_nonneg m) hBgt (one_div_pos.mpr hm_pos)
  have hαm : (α ^ m) ^ (1 / (m : ℝ)) = α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα_nonneg, mul_one_div_cancel hm_pos.ne',
      Real.rpow_one]
  rwa [hαm] at hrpow

end ExtendedProduct

/-! ### 5. Single-Equation (`t = 1`) Case of Genus-One Linear Families -/

section SingleEquationFamily

/-- Over any field `F`, every single-equation genus-one family `C : Fin 1 → Fin s → F` in fewer
than `3` variables (`s < 3`) is degenerate (`¬ IsNondegenerateFamily C`). -/
theorem not_isNondegenerateFamily_fin_one_of_lt_three {F : Type*} [Field F] {s : ℕ}
    (hs : s < 3) {C : Fin 1 → Fin s → F} (hgen : IsGenusOneFamily C) :
    ¬ IsNondegenerateFamily C := by
  rw [isNondegenerateFamily_iff]
  rintro ⟨z, hz, a, b, hab⟩
  rcases (show s ≤ 1 ∨ s = 2 by omega) with hs1 | rfl
  · exact hab (congrArg z (Fin.ext (by omega)))
  · have hC_eq : C = fun _ : Fin 1 ↦ C 0 := funext fun j ↦ by rw [Fin.eq_zero j]
    have hc : IsGenusOneForm (C 0) :=
      (isGenusOneFamily_singleton_iff (C 0)).mp (hC_eq ▸ hgen)
    have hc_sum : C 0 0 + C 0 1 = 0 := by
      have h := hc.isTranslationInvariantForm
      rwa [isTranslationInvariantForm_iff, Fin.sum_univ_two] at h
    have hc0 : C 0 0 ≠ 0 := hc.coeff_ne_zero (by decide) 0
    have hc1 : C 0 1 = -C 0 0 := eq_neg_of_add_eq_zero_right hc_sum
    have hz0 : C 0 0 * z 0 + C 0 1 * z 1 = 0 := by
      simpa [Fin.sum_univ_two] using hz 0
    rw [hc1] at hz0
    have hmul : C 0 0 * (z 0 - z 1) = 0 := by linear_combination hz0
    have hz01 : z 0 = z 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · exact hab hz01
    · exact hab hz01.symm
    · exact hab rfl

/-- Over any finite field `F`, for any single-equation genus-one family `C : Fin 1 → Fin s → F` in
`s ≥ 3` variables and any `C`-free subset `A ⊆ Fin n → F` (`1 ≤ n`) of size `(#A : ℝ) = α ^ n`,
there exist `m > n` and a `C`-free subset `B ⊆ Fin m → F` satisfying `(#B : ℝ) > α ^ m`. -/
theorem exists_isFamilyFree_card_gt_pow_fin_one_of_three_le {F : Type*} [Field F] [Finite F]
    {s n : ℕ} (hs : 3 ≤ s) (hn : 1 ≤ n) {C : Fin 1 → Fin s → F} (hgen : IsGenusOneFamily C)
    {A : Finset (Fin n → F)} (hA : IsFamilyFree C A) {α : ℝ} (hcard : (#A : ℝ) = α ^ n) :
    ∃ m > n, ∃ B : Finset (Fin m → F), IsFamilyFree C B ∧ (#B : ℝ) > α ^ m := by
  have hC_eq : C = fun _ : Fin 1 ↦ C 0 := funext fun j ↦ by rw [Fin.eq_zero j]
  have hc : IsGenusOneForm (C 0) :=
    (isGenusOneFamily_singleton_iff (C 0)).mp (hC_eq ▸ hgen)
  have hA_form : IsFormFree (C 0) A :=
    (isFamilyFree_singleton_iff (C 0) A).mp (hC_eq ▸ hA)
  obtain ⟨m, hmn, B, hB_form, hB_gt⟩ :=
    exists_isFormFree_genusOne_card_gt_pow hs hn hc hA_form hcard
  refine ⟨m, hmn, B, ?_, hB_gt⟩
  rw [hC_eq]
  exact (isFamilyFree_singleton_iff (C 0) B).mpr hB_form

/-- Unconditional verification of the single-equation (`t = 1`) slice of
`Additive.HametnerTyrrellConjectureAt F` over every finite field `F` across all variable counts
`s : ℕ` and positive dimensions `1 ≤ n`. -/
theorem exists_isFamilyFree_card_gt_pow_fin_one {F : Type*} [Field F] [Finite F] {s n : ℕ}
    (hn : 1 ≤ n) {C : Fin 1 → Fin s → F} (hgen : IsGenusOneFamily C)
    (hnondeg : IsNondegenerateFamily C) {A : Finset (Fin n → F)} (hA : IsFamilyFree C A)
    {α : ℝ} (hcard : (#A : ℝ) = α ^ n) :
    ∃ m > n, ∃ B : Finset (Fin m → F), IsFamilyFree C B ∧ (#B : ℝ) > α ^ m := by
  by_cases hs : 3 ≤ s
  · exact exists_isFamilyFree_card_gt_pow_fin_one_of_three_le hs hn hgen hA hcard
  · exact absurd hnondeg (not_isNondegenerateFamily_fin_one_of_lt_three (by omega) hgen)

end SingleEquationFamily

/-! ### 6. Concrete Multi-Dimensional Non-Vacuity Witnesses Over `ZMod 5` -/

section ZModFiveWitnesses

/-- The `4`-element binary unit square `{0, 1}² ⊆ Fin 2 → ZMod 5`. -/
def unitSquareZModFive : Finset (Fin 2 → ZMod 5) :=
  Fintype.piFinset fun _ : Fin 2 ↦ ({0, 1} : Finset (ZMod 5))

theorem unitSquareZModFive_def :
    unitSquareZModFive = Fintype.piFinset fun _ : Fin 2 ↦ ({0, 1} : Finset (ZMod 5)) :=
  rfl

/-- `unitSquareZModFive` has cardinality `4`. -/
@[simp]
theorem card_unitSquareZModFive : #unitSquareZModFive = 4 := by
  rw [unitSquareZModFive_def, Fintype.card_piFinset]; decide

/-- Over `ZMod 5`, the three-term arithmetic progression linear form `![1, 1, -2]` has genus
one. -/
theorem isGenusOneForm_threeAP_zmod_five : IsGenusOneForm (![1, 1, -2] : Fin 3 → ZMod 5) := by
  rw [isGenusOneForm_iff]; decide

/-- In `Fin 2 → ZMod 5`, `unitSquareZModFive` avoids nontrivial solutions to `![1, 1, -2]`. -/
theorem isFormFree_threeAP_unitSquareZModFive :
    IsFormFree (![1, 1, -2] : Fin 3 → ZMod 5) unitSquareZModFive := by
  rw [unitSquareZModFive_def]
  refine IsFormFree.piFinset fun _ ↦ ?_
  rw [isFormFree_iff]
  have h01 : ∀ a ∈ ({0, 1} : Finset (ZMod 5)), ∀ b ∈ ({0, 1} : Finset (ZMod 5)),
      ∀ d ∈ ({0, 1} : Finset (ZMod 5)), a + b - 2 * d = 0 → a = b ∧ b = d := by decide
  intro x hx hsum i j
  rw [Fin.sum_univ_three] at hsum
  have hsum' : x 0 + x 1 - 2 * x 2 = 0 := by
    simpa [smul_eq_mul, sub_eq_add_neg, add_assoc] using hsum
  rcases h01 (x 0) (hx 0) (x 1) (hx 1) (x 2) (hx 2) hsum' with ⟨h01_eq, h12_eq⟩
  have hx0 : ∀ k : Fin 3, x k = x 0 := fun k ↦ by
    fin_cases k
    · rfl
    · exact h01_eq.symm
    · exact (h01_eq.trans h12_eq).symm
  exact (hx0 i).trans (hx0 j).symm

/-- Concrete instantiation of the genus-one beating-products theorem over `ZMod 5` for the
three-term progression form `![1, 1, -2]` on `unitSquareZModFive` (`#A = 4 = 2 ^ 2`). -/
theorem exists_isFormFree_threeAP_zmod_five_gt_pow :
    ∃ m > 2, ∃ B : Finset (Fin m → ZMod 5),
      IsFormFree (![1, 1, -2] : Fin 3 → ZMod 5) B ∧ (#B : ℝ) > (2 : ℝ) ^ m := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine exists_isFormFree_genusOne_card_gt_pow (by decide) (by decide)
    isGenusOneForm_threeAP_zmod_five isFormFree_threeAP_unitSquareZModFive ?_
  rw [card_unitSquareZModFive]; norm_num

/-- Over `ZMod 5`, the four-variable linear form `![1, 1, 1, -3]` has genus one. -/
theorem isGenusOneForm_fourVar_zmod_five : IsGenusOneForm (![1, 1, 1, -3] : Fin 4 → ZMod 5) := by
  rw [isGenusOneForm_iff]; decide

/-- In `Fin 2 → ZMod 5`, `unitSquareZModFive` avoids nontrivial solutions to `![1, 1, 1, -3]`. -/
theorem isFormFree_fourVar_unitSquareZModFive :
    IsFormFree (![1, 1, 1, -3] : Fin 4 → ZMod 5) unitSquareZModFive := by
  rw [unitSquareZModFive_def]
  refine IsFormFree.piFinset fun _ ↦ ?_
  rw [isFormFree_iff]
  have h01 : ∀ a ∈ ({0, 1} : Finset (ZMod 5)), ∀ b ∈ ({0, 1} : Finset (ZMod 5)),
      ∀ d ∈ ({0, 1} : Finset (ZMod 5)), ∀ e ∈ ({0, 1} : Finset (ZMod 5)),
        a + b + d - 3 * e = 0 → a = b ∧ b = d ∧ d = e := by decide
  intro x hx hsum i j
  rw [Fin.sum_univ_four] at hsum
  have hsum' : x 0 + x 1 + x 2 - 3 * x 3 = 0 := by
    simpa [smul_eq_mul, sub_eq_add_neg, add_assoc] using hsum
  rcases h01 (x 0) (hx 0) (x 1) (hx 1) (x 2) (hx 2) (x 3) (hx 3) hsum' with
    ⟨h01_eq, h12_eq, h23_eq⟩
  have hx0 : ∀ k : Fin 4, x k = x 0 := fun k ↦ by
    fin_cases k
    · rfl
    · exact h01_eq.symm
    · exact (h01_eq.trans h12_eq).symm
    · exact ((h01_eq.trans h12_eq).trans h23_eq).symm
  exact (hx0 i).trans (hx0 j).symm

/-- Concrete instantiation of the genus-one beating-products theorem over `ZMod 5` for the
four-variable form `![1, 1, 1, -3]` on `unitSquareZModFive` (`#A = 4 = 2 ^ 2`). -/
theorem exists_isFormFree_fourVar_zmod_five_gt_pow :
    ∃ m > 2, ∃ B : Finset (Fin m → ZMod 5),
      IsFormFree (![1, 1, 1, -3] : Fin 4 → ZMod 5) B ∧ (#B : ℝ) > (2 : ℝ) ^ m := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine exists_isFormFree_genusOne_card_gt_pow (by decide) (by decide)
    isGenusOneForm_fourVar_zmod_five isFormFree_fourVar_unitSquareZModFive ?_
  rw [card_unitSquareZModFive]; norm_num

end ZModFiveWitnesses

end Papers.arxiv_2606_12194
