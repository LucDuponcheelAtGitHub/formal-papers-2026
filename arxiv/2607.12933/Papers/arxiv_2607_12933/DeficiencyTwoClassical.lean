module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, Robin Simoens, "Large sets of
   mutually orthogonal quantum Latin squares", arXiv:2607.12933,
   https://arxiv.org/abs/2607.12933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12933.PatternsAndSudoku
public import Papers.arxiv_2607_12933.TwistedProduct
public import Papers.arxiv_2607_12933.WeightTwoReduction

import Mathlib.Data.Fintype.Card

/-!
# Classicality of `(n - 2)`-MOQLS and Deficiency-Two MOLS Non-Existence

This module formalizes the main classicality theorem for deficiency-two sets of mutually
orthogonal quantum Latin squares (`arXiv:2607.12933v2`, Theorem `thm:n-2`, lines 101–103 and
272–311) together with the order-`4` sharpness equality `M(4) = 1` and the Section 5 bridge to
projective planes and `7` MOLS of order `10`:

1. **Successive family weight-two reduction**: reducing an `(m + 1)`-tuple of mutually orthogonal
   quantum Latin squares of weight at most `2` in standard form to a classical weight-one family
   while pinning a chosen weight-two cell of the first square and preserving standard form,
   supports, and mutual orthogonality (`exists_family_weight_one_reduction_pinned`).
2. **Classicality of `(n - 2)`-MOQLS (`thm:n-2`)**: any mutually orthogonal family of `|α| - 2`
   quantum Latin squares of order `n ≥ 3` is classical (`isClassicalFamily_of_card_sub_two`,
   `isClassicalFamily_fin_sub_two`), yielding `maxNonclassicalMOQLS n ≤ n - 3`
   (`maxNonclassicalMOQLS_le_sub_three`) and `maxNonclassicalMOQLS 4 = 1`
   (`maxNonclassicalMOQLS_four`).
3. **Deficiency-two MOLS non-existence bridge (Section 5, line 424)**: non-existence of a finite
   projective plane of order `n ≠ 4` (`n ≥ 2`) precludes `n - 3` MOLS of order `n`
   (`not_exists_mols_sub_three_of_not_existsFiniteProjectivePlane`,
   `not_exists_seven_mols_ten_of_not_existsFiniteProjectivePlane`).

All declarations are proved unconditionally under standard Lean axioms.

## Source correspondence (`arXiv:2607.12933v2`)

- Section 1 & Section 3, Theorem `thm:n-2` (`large_sets_of_MOQLS.tex`, lines 101–103, 272–311):
  `exists_family_weight_one_reduction_pinned`, `isClassicalFamily_of_card_sub_two`,
  `isClassicalFamily_fin_sub_two`, `maxNonclassicalMOQLS_le_sub_three`,
  `maxNonclassicalMOQLS_four`.
- Section 5, projective plane remark (`large_sets_of_MOQLS.tex`, line 424):
  `not_exists_mols_sub_three_of_not_existsFiniteProjectivePlane`,
  `not_exists_seven_mols_ten_of_not_existsFiniteProjectivePlane`.
-/

public section

open scoped ComplexConjugate

namespace Papers.arxiv_2607_12933

/-! ### Successive family weight-two reduction -/

section FamilyReduction

private theorem exists_family_partial_weight_one_reduction {α : Type*} [Fintype α]
    (i₀ : α) {m : ℕ} (G₀ : Fin (m + 1) → QuantumLatinSquareOn α)
    (hG₀ : QuantumLatinSquareOn.AreMutuallyOrthogonal G₀)
    (hStd₀ : ∀ r, (G₀ r).IsStandardFormAt i₀)
    (hw₀ : ∀ r i j, QuantumLatinSquareOn.vecWeight (G₀ r i j) ≤ 2)
    (h0 : ∀ i j, QuantumLatinSquareOn.vecWeight (G₀ 0 i j) = 1) :
    ∀ k : ℕ, k ≤ m → ∃ H : Fin (m + 1) → QuantumLatinSquareOn α,
      QuantumLatinSquareOn.AreMutuallyOrthogonal H ∧
        (∀ r, (H r).IsStandardFormAt i₀) ∧
        (∀ r : Fin (m + 1), r.1 ≤ k → ∀ i j, QuantumLatinSquareOn.vecWeight (H r i j) = 1) ∧
        (∀ r : Fin (m + 1), k < r.1 → H r = G₀ r) ∧
        (∀ r i j, QuantumLatinSquareOn.vecSupport (H r i j) ⊆
          QuantumLatinSquareOn.vecSupport (G₀ r i j)) ∧
        H 0 = G₀ 0
  | 0, _ => ⟨G₀, hG₀, hStd₀, fun r hr ↦ (Fin.ext (Nat.eq_zero_of_le_zero hr) : r = 0) ▸ h0,
      fun _ _ ↦ rfl, fun _ _ _ ↦ Finset.Subset.rfl, rfl⟩
  | k + 1, hk => by
    classical
    obtain ⟨H, hH_orth, hH_std, hH_wt1, hH_rest, hH_sub, hH_zero⟩ :=
      exists_family_partial_weight_one_reduction i₀ G₀ hG₀ hStd₀ hw₀ h0 k (Nat.le_of_succ_le hk)
    let r₀ : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hr₀_eq : H r₀ = G₀ r₀ := hH_rest r₀ (by simp [r₀])
    have hw_r₀ : ∀ i j, QuantumLatinSquareOn.vecWeight (H r₀ i j) ≤ 2 := by
      rw [hr₀_eq]; exact hw₀ r₀
    obtain ⟨Ψ', hw', hsub', heq1', horth'⟩ := exists_weight_one_reduction (H r₀) hw_r₀
    let H' : Fin (m + 1) → QuantumLatinSquareOn α := Function.update H r₀ Ψ'
    have h0_ne : (0 : Fin (m + 1)) ≠ r₀ := fun h ↦ absurd (congrArg Fin.val h) (by simp [r₀])
    refine ⟨H', QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun r s hrs ↦ ?_,
      fun r ↦ ?_, fun r hr i j ↦ ?_, fun r hr ↦ ?_, fun r i j ↦ ?_, ?_⟩
    · rcases eq_or_ne r r₀ with rfl | hr0
      · simp only [H', Function.update_self, Function.update_of_ne hrs.symm]
        exact horth' (H s) (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hH_orth hrs)
      · rcases eq_or_ne s r₀ with rfl | hs0
        · simp only [H', Function.update_of_ne hr0, Function.update_self]
          exact (horth' (H r)
            (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hH_orth hrs.symm)).symm
        · simp only [H', Function.update_of_ne hr0, Function.update_of_ne hs0]
          exact QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hH_orth hrs
    · rcases eq_or_ne r r₀ with rfl | hr0
      · refine QuantumLatinSquareOn.isStandardFormAt_iff.mpr fun j ↦ ?_
        have hStd_j := QuantumLatinSquareOn.isStandardFormAt_iff.mp (hH_std r₀) j
        have heq_j := heq1' i₀ j (by rw [hStd_j, QuantumLatinSquareOn.vecWeight_basisFun])
        simp only [H', Function.update_self]; exact heq_j.trans hStd_j
      · simp only [H', Function.update_of_ne hr0]; exact hH_std r
    · rcases eq_or_ne r r₀ with rfl | hr0
      · simp only [H', Function.update_self]; exact hw' i j
      · simp only [H', Function.update_of_ne hr0]
        have hrk : r.1 ≤ k := by
          have : r.1 ≠ k + 1 := fun hval ↦ hr0 (Fin.ext (by simp [r₀, hval]))
          omega
        exact hH_wt1 r hrk i j
    · have hr0 : r ≠ r₀ := fun h ↦ by subst h; simp [r₀] at hr
      simp only [H', Function.update_of_ne hr0]; exact hH_rest r (by omega)
    · rcases eq_or_ne r r₀ with rfl | hr0
      · simp only [H', Function.update_self]; exact (hsub' i j).trans (hH_sub r₀ i j)
      · simp only [H', Function.update_of_ne hr0]; exact hH_sub r i j
    · simp only [H', Function.update_of_ne h0_ne]; exact hH_zero

/-- Successive weight-two reduction for an `(m + 1)`-tuple of mutually orthogonal quantum Latin
squares in standard form at `i₀` with entry weights at most `2`: pins cell `(i₁, j₁)` of `G 0`
from `{a, b}` (`a ≠ b`) to `|a⟩`, sends entries of `G 0` with support `{a, b}` orthogonal to
`G 0 i₁ j₁` to support `{b}`, and reduces every square in the tuple to weight one while
preserving standard form, coordinate supports, and mutual orthogonality. -/
theorem exists_family_weight_one_reduction_pinned {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) {m : ℕ} (G : Fin (m + 1) → QuantumLatinSquareOn α)
    (hG : QuantumLatinSquareOn.AreMutuallyOrthogonal G) (hStd : ∀ r, (G r).IsStandardFormAt i₀)
    (hw : ∀ r i j, QuantumLatinSquareOn.vecWeight (G r i j) ≤ 2)
    {i₁ j₁ a b : α} (hab : a ≠ b) (hsupp : QuantumLatinSquareOn.vecSupport (G 0 i₁ j₁) = {a, b}) :
    ∃ G' : Fin (m + 1) → QuantumLatinSquareOn α,
      QuantumLatinSquareOn.AreMutuallyOrthogonal G' ∧
        (∀ r, (G' r).IsStandardFormAt i₀) ∧
        (∀ r i j, QuantumLatinSquareOn.vecWeight (G' r i j) = 1) ∧
        (∀ r i j, QuantumLatinSquareOn.vecSupport (G' r i j) ⊆
          QuantumLatinSquareOn.vecSupport (G r i j)) ∧
        G' 0 i₁ j₁ = EuclideanSpace.basisFun α ℂ a ∧
        (∀ i j, QuantumLatinSquareOn.vecSupport (G 0 i j) = {a, b} →
          inner ℂ (G 0 i₁ j₁) (G 0 i j) = 0 →
          QuantumLatinSquareOn.vecSupport (G' 0 i j) = {b}) := by
  obtain ⟨G0', hw0, hsub0, heq0, horth0, hpin0, hpair0⟩ :=
    exists_weight_one_reduction_pinned (G 0) (hw 0) hab hsupp
  let G₀ : Fin (m + 1) → QuantumLatinSquareOn α := Function.update G 0 G0'
  have hG₀_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal G₀ :=
    QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun r s hrs ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [G₀, Function.update_self, Function.update_of_ne hrs.symm]
        exact horth0 (G s) (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG hrs)
      · rcases eq_or_ne s 0 with rfl | hs0
        · simp only [G₀, Function.update_of_ne hr0, Function.update_self]
          exact (horth0 (G r) (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG hrs.symm)).symm
        · simp only [G₀, Function.update_of_ne hr0, Function.update_of_ne hs0]
          exact QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG hrs
  have hG₀_std : ∀ r, (G₀ r).IsStandardFormAt i₀ := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · refine QuantumLatinSquareOn.isStandardFormAt_iff.mpr fun j ↦ ?_
      have hStd_j := QuantumLatinSquareOn.isStandardFormAt_iff.mp (hStd 0) j
      have heq_j := heq0 i₀ j (by rw [hStd_j, QuantumLatinSquareOn.vecWeight_basisFun])
      simp only [G₀, Function.update_self]; exact heq_j.trans hStd_j
    · simp only [G₀, Function.update_of_ne hr0]; exact hStd r
  have hG₀_wt : ∀ r i j, QuantumLatinSquareOn.vecWeight (G₀ r i j) ≤ 2 := fun r i j ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [G₀, Function.update_self, hw0 i j]; decide
    · simp only [G₀, Function.update_of_ne hr0]; exact hw r i j
  have hG₀_wt0 : ∀ i j, QuantumLatinSquareOn.vecWeight (G₀ 0 i j) = 1 := fun i j ↦ by
    simp only [G₀, Function.update_self, hw0 i j]
  have hG₀_sub : ∀ r i j, QuantumLatinSquareOn.vecSupport (G₀ r i j) ⊆
      QuantumLatinSquareOn.vecSupport (G r i j) := fun r i j ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [G₀, Function.update_self]; exact hsub0 i j
    · simp only [G₀, Function.update_of_ne hr0]; exact Finset.Subset.rfl
  obtain ⟨G', hG'_orth, hG'_std, hG'_wt1, -, hG'_sub₀, hG'_zero⟩ :=
    exists_family_partial_weight_one_reduction i₀ G₀ hG₀_orth hG₀_std hG₀_wt hG₀_wt0 m le_rfl
  refine ⟨G', hG'_orth, hG'_std, fun r i j ↦ hG'_wt1 r (Nat.lt_succ_iff.mp r.2) i j,
    fun r i j ↦ (hG'_sub₀ r i j).trans (hG₀_sub r i j), ?_, fun i j hij hin ↦ ?_⟩
  · rw [hG'_zero]; simp only [G₀, Function.update_self, hpin0]
  · rw [hG'_zero]; simp only [G₀, Function.update_self]; exact hpair0 i j hij hin

end FamilyReduction

/-! ### Classicality of `(n - 2)`-MOQLS (`thm:n-2`) and `M(4) = 1` -/

section MainTheorem

private lemma vecWeight_le_two_of_areMutuallyOrthogonal_isStandardFormAt
    {α : Type*} [Fintype α] {m : ℕ} (hcard : Fintype.card α = m + 3)
    {i₀ : α} {G : Fin (m + 1) → QuantumLatinSquareOn α}
    (hG : QuantumLatinSquareOn.AreMutuallyOrthogonal G) (hStd : ∀ r, (G r).IsStandardFormAt i₀)
    (r : Fin (m + 1)) (i j : α) : QuantumLatinSquareOn.vecWeight (G r i j) ≤ 2 := by
  classical
  by_cases hi : i = i₀
  · rw [hi, QuantumLatinSquareOn.isStandardFormAt_iff.mp (hStd r) j,
      QuantumLatinSquareOn.vecWeight_basisFun]
    decide
  · have hdisj : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
        (fun s ↦ QuantumLatinSquareOn.vecSupport (G s i j)) := fun s₁ _ s₂ _ hne ↦
      (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG hne)
        |>.disjoint_vecSupport_of_isStandardFormAt (hStd s₁) (hStd s₂) hi j
    have hsub : Finset.univ.biUnion (fun s : Fin (m + 1) ↦
        QuantumLatinSquareOn.vecSupport (G s i j)) ⊆ Finset.univ.erase j :=
      Finset.biUnion_subset.mpr fun s _ ↦ (hStd s).vecSupport_subset_erase hi j
    have hsum_le : ∑ s : Fin (m + 1), QuantumLatinSquareOn.vecWeight (G s i j) ≤ m + 2 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, hcard] at hle
      have hle' : ∑ s : Fin (m + 1), QuantumLatinSquareOn.vecWeight (G s i j) ≤ m + 3 - 1 := by
        simpa only [QuantumLatinSquareOn.vecWeight_def] using hle
      omega
    have hge_other : ∑ _s ∈ Finset.univ.erase r, (1 : ℕ) ≤
        ∑ s ∈ Finset.univ.erase r, QuantumLatinSquareOn.vecWeight (G s i j) :=
      Finset.sum_le_sum fun s _ ↦
        QuantumLatinSquareOn.vecWeight_pos_of_norm_eq_one ((G s).norm_apply i j)
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin] at hge_other
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun s ↦ QuantumLatinSquareOn.vecWeight (G s i j)) (Finset.mem_univ r)).symm
    omega

private lemma exists_ne_vecSupport_eq_pair {α : Type*} [Fintype α] [DecidableEq α]
    (B : OrthonormalBasis α ℂ (EuclideanSpace ℂ α))
    (hw : ∀ x : α, QuantumLatinSquareOn.vecWeight (B x) ≤ 2)
    {x₁ a b : α} (hab : a ≠ b) (hsupp : QuantumLatinSquareOn.vecSupport (B x₁) = {a, b}) :
    ∃ x₂ : α, x₂ ≠ x₁ ∧ QuantumLatinSquareOn.vecSupport (B x₂) = {a, b} := by
  let w : EuclideanSpace ℂ α :=
    starRingEnd ℂ (B x₁ b) • EuclideanSpace.basisFun α ℂ a -
      starRingEnd ℂ (B x₁ a) • EuclideanSpace.basisFun α ℂ b
  have hright : ∀ (v : EuclideanSpace ℂ α) (k : α),
      inner ℂ v (EuclideanSpace.basisFun α ℂ k) = starRingEnd ℂ (v k) := fun v k ↦ by
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hwb := congrArg (fun v : EuclideanSpace ℂ α ↦ v b) hw0
    rw [← EuclideanSpace.basisFun_inner (𝕜 := ℂ) (ι := α) w b, PiLp.zero_apply] at hwb
    have horth := orthonormal_iff_ite.mp (EuclideanSpace.basisFun α ℂ).orthonormal
    have hba : (if b = a then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hab
    simp only [w, inner_sub_right, inner_smul_right, horth b a, horth b b, hba, ite_true,
      mul_zero, mul_one, zero_sub, neg_eq_zero, map_eq_zero] at hwb
    exact (QuantumLatinSquareOn.mem_vecSupport.mp (hsupp ▸ Finset.mem_insert_self a {b})) hwb
  have hinner₁ : inner ℂ (B x₁) w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hright]; ring
  have hsum_ne : ∑ x : α, ‖inner ℂ (B x) w‖ ^ 2 ≠ 0 := by
    rw [B.sum_sq_norm_inner_right w]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
  obtain ⟨x₂, -, hx₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hin₂ : inner ℂ (B x₂) w ≠ 0 := fun h0 ↦ hx₂ (by simp [h0])
  have hx₂₁ : x₂ ≠ x₁ := fun heq ↦ hin₂ (heq ▸ hinner₁)
  have h0_12 : inner ℂ (B x₁) (B x₂) = 0 := B.orthonormal.2 hx₂₁.symm
  refine ⟨x₂, hx₂₁, (vecSupport_eq_pair_or_disjoint_of_inner_eq_zero hab hsupp (hw x₂) h0_12)
    |>.resolve_right fun hdisj ↦ hin₂ ?_⟩
  have ha0 : B x₂ a = 0 := by
    by_contra hne
    exact Finset.disjoint_left.mp hdisj (QuantumLatinSquareOn.mem_vecSupport.mpr hne)
      (Finset.mem_insert_self a {b})
  have hb0 : B x₂ b = 0 := by
    by_contra hne
    exact Finset.disjoint_left.mp hdisj (QuantumLatinSquareOn.mem_vecSupport.mpr hne)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [w, inner_sub_right, inner_smul_right, hright, ha0, hb0, map_zero, mul_zero, sub_zero]

private lemma classical_mate_entry_eq_of_vecSupport_eq_pair {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = m + 3) {i₀ a b : α} (hab : a ≠ b)
    {G G' : Fin (m + 1) → QuantumLatinSquareOn α}
    (hG_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal G)
    (hG_std : ∀ r, (G r).IsStandardFormAt i₀)
    (hG'_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal G')
    (hG'_std : ∀ r, (G' r).IsStandardFormAt i₀)
    (hG'_wt1 : ∀ r i j, QuantumLatinSquareOn.vecWeight (G' r i j) = 1)
    (hG'_sub : ∀ r i j, QuantumLatinSquareOn.vecSupport (G' r i j) ⊆
      QuantumLatinSquareOn.vecSupport (G r i j))
    {M : LatinSquare α}
    (hM_avoid : ∀ {i : α}, i ≠ i₀ → ∀ j : α,
      M i j ≠ j ∧ ∀ r, M i j ∉ QuantumLatinSquareOn.vecSupport (G' r i j))
    {i j : α} (hi : i ≠ i₀)
    (hG0_supp : QuantumLatinSquareOn.vecSupport (G 0 i j) = {a, b})
    (hG'0_supp : QuantumLatinSquareOn.vecSupport (G' 0 i j) = {b}) :
    M i j = a := by
  let U : Finset α :=
    Finset.univ.biUnion fun r : Fin (m + 1) ↦ QuantumLatinSquareOn.vecSupport (G' r i j)
  have hU_sub : U ⊆ Finset.univ.erase j :=
    Finset.biUnion_subset.mpr fun r _ ↦ (hG'_std r).vecSupport_subset_erase hi j
  have hU_disj : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
      (fun r ↦ QuantumLatinSquareOn.vecSupport (G' r i j)) := fun r₁ _ r₂ _ hne ↦
    (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG'_orth hne)
      |>.disjoint_vecSupport_of_isStandardFormAt (hG'_std r₁) (hG'_std r₂) hi j
  have hU_card : U.card = m + 1 := by
    rw [Finset.card_biUnion hU_disj]
    have hterm : ∀ r : Fin (m + 1), (QuantumLatinSquareOn.vecSupport (G' r i j)).card = 1 :=
      fun r ↦ by rw [← QuantumLatinSquareOn.vecWeight_def, hG'_wt1 r i j]
    simp [hterm]
  have hdiff_card : (Finset.univ.erase j \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, hcard, hU_card]
    omega
  have hM_mem : M i j ∈ Finset.univ.erase j \ U := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(hM_avoid hi j).1, Finset.mem_univ _⟩,
      fun h ↦ ?_⟩
    rcases Finset.mem_biUnion.mp h with ⟨r, -, hr⟩
    exact (hM_avoid hi j).2 r hr
  have ha_mem : a ∈ Finset.univ.erase j \ U := by
    have ha0 : a ∈ QuantumLatinSquareOn.vecSupport (G 0 i j) := by rw [hG0_supp]; simp
    refine Finset.mem_sdiff.mpr ⟨(hG_std 0).vecSupport_subset_erase hi j ha0, fun h ↦ ?_⟩
    rcases Finset.mem_biUnion.mp h with ⟨r, -, hr⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hG'0_supp, Finset.mem_singleton] at hr; exact hab hr
    · exact Finset.disjoint_left.mp
        ((QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG_orth hr0.symm)
          |>.disjoint_vecSupport_of_isStandardFormAt (hG_std 0) (hG_std r) hi j)
        ha0 (hG'_sub r i j hr)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff_card
  rw [hz, Finset.mem_singleton] at hM_mem ha_mem
  exact hM_mem.trans ha_mem.symm

/-- Any mutually orthogonal family of `|α| - 2` quantum Latin squares on a finite carrier `α` with
`|α| ≥ 3` is classical. -/
theorem isClassicalFamily_of_card_sub_two {ι α : Type*} [Fintype ι] [Fintype α]
    (hn : 3 ≤ Fintype.card α) {F : ι → QuantumLatinSquareOn α}
    (hF : QuantumLatinSquareOn.AreMutuallyOrthogonal F)
    (hcard : Fintype.card ι = Fintype.card α - 2) :
    QuantumLatinSquareOn.IsClassicalFamily F := by
  classical
  by_cases hn3 : Fintype.card α = 3
  · exact QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mpr fun r ↦
      isClassical_of_card_le_three hn3.le (F r)
  · have hn4 : 4 ≤ Fintype.card α := by omega
    let m : ℕ := Fintype.card α - 3
    have hm_card : Fintype.card α = m + 3 := by omega
    have hcard_fin : Fintype.card ι = m + 1 := by omega
    by_contra hnc
    let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard_fin).symm
    let F_fin : Fin (m + 1) → QuantumLatinSquareOn α := fun r ↦ F (e r)
    have hF_fin_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal F_fin :=
      QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun r s hrs ↦
        QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF (e.injective.ne hrs)
    have hF_fin_nc : ¬ QuantumLatinSquareOn.IsClassicalFamily F_fin := fun hc ↦ hnc <|
      QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mpr fun r ↦ by
        simpa [F_fin] using (QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hc)
          (e.symm r)
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    obtain ⟨F_std, hIso, hStd⟩ :=
      QuantumLatinSquareOn.exists_familyIsotopic_isStandardFormAt F_fin i₀
    have hF_std_nc : ¬ QuantumLatinSquareOn.IsClassicalFamily F_std :=
      fun hc ↦ hF_fin_nc (hIso.isClassicalFamily_iff.mpr hc)
    rw [QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical, not_forall] at hF_std_nc
    obtain ⟨r₀, hr₀⟩ := hF_std_nc
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 r₀
    let G : Fin (m + 1) → QuantumLatinSquareOn α := fun r ↦ F_std (σ r)
    have hG_orth : QuantumLatinSquareOn.AreMutuallyOrthogonal G :=
      QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun r s hrs ↦
        QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp (hIso.areMutuallyOrthogonal hF_fin_orth)
          (σ.injective.ne hrs)
    have hG_std : ∀ r, (G r).IsStandardFormAt i₀ := fun r ↦ hStd (σ r)
    have hG0_nc : ¬ (G 0).IsClassical := by simpa [G, σ] using hr₀
    have hG_wt : ∀ r i j, QuantumLatinSquareOn.vecWeight (G r i j) ≤ 2 :=
      vecWeight_le_two_of_areMutuallyOrthogonal_isStandardFormAt hm_card hG_orth hG_std
    have hnot1 : ¬ ∀ i j, QuantumLatinSquareOn.vecWeight (G 0 i j) = 1 :=
      fun h1 ↦ hG0_nc (QuantumLatinSquareOn.isClassical_of_forall_vecWeight_eq_one h1)
    push Not at hnot1
    obtain ⟨i₁, j₁, hne1⟩ := hnot1
    have hpos1 := QuantumLatinSquareOn.vecWeight_pos_of_norm_eq_one ((G 0).norm_apply i₁ j₁)
    have hwt2 : QuantumLatinSquareOn.vecWeight (G 0 i₁ j₁) = 2 := by
      have hle := hG_wt 0 i₁ j₁; omega
    have hi₁ : i₁ ≠ i₀ := fun heq ↦ by
      rw [heq, QuantumLatinSquareOn.isStandardFormAt_iff.mp (hG_std 0) j₁,
        QuantumLatinSquareOn.vecWeight_basisFun] at hne1
      exact hne1 rfl
    rw [QuantumLatinSquareOn.vecWeight_def] at hwt2
    obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hwt2
    obtain ⟨j₂, hj₂₁, hj₂_supp⟩ := exists_ne_vecSupport_eq_pair ((G 0).rowBasis i₁)
      (fun j ↦ by rw [QuantumLatinSquareOn.rowBasis_apply]; exact hG_wt 0 i₁ j) hab
      (by rw [QuantumLatinSquareOn.rowBasis_apply]; exact hsupp)
    simp only [QuantumLatinSquareOn.rowBasis_apply] at hj₂_supp
    obtain ⟨i₂, hi₂₁, hi₂_supp⟩ := exists_ne_vecSupport_eq_pair ((G 0).colBasis j₁)
      (fun i ↦ by rw [QuantumLatinSquareOn.colBasis_apply]; exact hG_wt 0 i j₁) hab
      (by rw [QuantumLatinSquareOn.colBasis_apply]; exact hsupp)
    simp only [QuantumLatinSquareOn.colBasis_apply] at hi₂_supp
    have hi₂ : i₂ ≠ i₀ := fun heq ↦ by
      have h1 : QuantumLatinSquareOn.vecWeight (G 0 i₂ j₁) = 1 := by
        rw [heq, QuantumLatinSquareOn.isStandardFormAt_iff.mp (hG_std 0) j₁,
          QuantumLatinSquareOn.vecWeight_basisFun]
      rw [QuantumLatinSquareOn.vecWeight_def, hi₂_supp, Finset.card_pair hab] at h1
      omega
    obtain ⟨G', hG'_orth, hG'_std, hG'_wt1, hG'_sub, -, hG'_pair⟩ :=
      exists_family_weight_one_reduction_pinned i₀ G hG_orth hG_std hG_wt hab hsupp
    have hG'_i₁j₂ : QuantumLatinSquareOn.vecSupport (G' 0 i₁ j₂) = {b} :=
      hG'_pair i₁ j₂ hj₂_supp ((G 0).inner_row_eq_zero hj₂₁.symm)
    have hG'_i₂j₁ : QuantumLatinSquareOn.vecSupport (G' 0 i₂ j₁) = {b} :=
      hG'_pair i₂ j₁ hi₂_supp ((G 0).inner_col_eq_zero hi₂₁.symm)
    let eCast : Fin (Fintype.card α - 2) ≃ Fin (m + 1) := finCongr (by omega)
    let G'' : Fin (Fintype.card α - 2) → QuantumLatinSquareOn α := fun r ↦ G' (eCast r)
    obtain ⟨M, -, hM_orth, hM_avoid⟩ := exists_classical_mate_isStandardFormAt_sub_two (by omega) i₀
      (F := G'') (QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mpr fun r s hrs ↦
        QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hG'_orth (eCast.injective.ne hrs))
      (fun r ↦ hG'_std (eCast r)) (fun r i j ↦ hG'_wt1 (eCast r) i j)
    have hM_avoid' : ∀ {i : α}, i ≠ i₀ → ∀ j : α,
        M i j ≠ j ∧ ∀ r, M i j ∉ QuantumLatinSquareOn.vecSupport (G' r i j) := fun hi j ↦
      ⟨(hM_avoid hi j).1, fun r ↦ by
        simpa [G'', eCast] using (hM_avoid hi j).2 (eCast.symm r)⟩
    have hM₁ : M i₁ j₂ = a := classical_mate_entry_eq_of_vecSupport_eq_pair hm_card hab
      hG_orth hG_std hG'_orth hG'_std hG'_wt1 hG'_sub hM_avoid' hi₁ hj₂_supp hG'_i₁j₂
    have hM₂ : M i₂ j₁ = a := classical_mate_entry_eq_of_vecSupport_eq_pair hm_card hab
      hG_orth hG_std hG'_orth hG'_std hG'_wt1 hG'_sub hM_avoid' hi₂ hi₂_supp hG'_i₂j₁
    have hG'0_orth_M : (G' 0).Orthogonal (QuantumLatinSquareOn.ofLatinSquare M) := by
      simpa [G'', eCast] using hM_orth (eCast.symm 0)
    have hpq : (i₁, j₂) ≠ (i₂, j₁) := fun heq ↦ hj₂₁ (congrArg Prod.snd heq)
    have hprod := (QuantumLatinSquareOn.orthogonal_iff_inner.mp hG'0_orth_M) i₁ j₂ i₂ j₁ hpq
    have hM_inner : inner ℂ (QuantumLatinSquareOn.ofLatinSquare M i₁ j₂)
        (QuantumLatinSquareOn.ofLatinSquare M i₂ j₁) = 1 := by
      have heq : QuantumLatinSquareOn.ofLatinSquare M i₂ j₁ =
          QuantumLatinSquareOn.ofLatinSquare M i₁ j₂ := by
        rw [QuantumLatinSquareOn.ofLatinSquare_apply, QuantumLatinSquareOn.ofLatinSquare_apply,
          hM₁, hM₂]
      rw [heq]; exact (QuantumLatinSquareOn.ofLatinSquare M).inner_self_apply i₁ j₂
    have hG'0_inner : inner ℂ (G' 0 i₁ j₂) (G' 0 i₂ j₁) ≠ 0 := by
      rw [QuantumLatinSquareOn.inner_eq_sum_inter_vecSupport, hG'_i₁j₂, hG'_i₂j₁,
        Finset.inter_self, Finset.sum_singleton]
      have hb₁ : G' 0 i₁ j₂ b ≠ 0 :=
        QuantumLatinSquareOn.mem_vecSupport.mp (hG'_i₁j₂ ▸ Finset.mem_singleton_self b)
      have hb₂ : G' 0 i₂ j₁ b ≠ 0 :=
        QuantumLatinSquareOn.mem_vecSupport.mp (hG'_i₂j₁ ▸ Finset.mem_singleton_self b)
      exact mul_ne_zero (star_ne_zero.mpr hb₁) hb₂
    rw [hM_inner, mul_one] at hprod
    exact hG'0_inner hprod

/-- Classicality of `(n - 2)`-MOQLS on `Fin n` for `n ≥ 3`: any set of `n - 2` mutually orthogonal
quantum Latin squares of order `n ≥ 3` is classical. -/
theorem isClassicalFamily_fin_sub_two {n : ℕ} (hn : 3 ≤ n)
    (F : Fin (n - 2) → QuantumLatinSquareOn (Fin n))
    (hF : QuantumLatinSquareOn.AreMutuallyOrthogonal F) :
    QuantumLatinSquareOn.IsClassicalFamily F :=
  isClassicalFamily_of_card_sub_two (by simpa using hn) hF (by simp)

/-- Upper bound `maxNonclassicalMOQLS n ≤ n - 3` resulting from the classicality of
`(n - 2)`-MOQLS. -/
theorem maxNonclassicalMOQLS_le_sub_three (n : ℕ) :
    QuantumLatinSquareOn.maxNonclassicalMOQLS n ≤ n - 3 := by
  by_cases hn : n ≤ 3
  · have h0 : QuantumLatinSquareOn.maxNonclassicalMOQLS n = 0 := by
      rcases n with _ | _ | _ | _ | n
      · exact QuantumLatinSquareOn.maxNonclassicalMOQLS_zero
      · exact QuantumLatinSquareOn.maxNonclassicalMOQLS_one
      · exact QuantumLatinSquareOn.maxNonclassicalMOQLS_two
      · exact maxNonclassicalMOQLS_three
      · omega
    omega
  · refine QuantumLatinSquareOn.maxNonclassicalMOQLS_le_of_forall_classical fun t ht F hF ↦ ?_
    by_cases ht2 : t = n - 2
    · subst ht2; exact isClassicalFamily_fin_sub_two (by omega) F hF
    · by_cases ht1 : t = n - 1
      · subst ht1; exact isClassicalFamily_fin_sub_one F hF
      · exact (QuantumLatinSquareOn.not_existsMOQLS_of_sub_one_lt (t := t) (n := n) (by omega)
          (by omega) ((QuantumLatinSquareOn.existsMOQLS_def t n).mpr ⟨F, hF⟩)).elim

/-- Exact value `maxNonclassicalMOQLS 4 = 1`, combining `maxNonclassicalMOQLS_le_sub_three 4` with
the order-four Hadamard-block witness (`one_le_maxNonclassicalMOQLS_four`). -/
theorem maxNonclassicalMOQLS_four : QuantumLatinSquareOn.maxNonclassicalMOQLS 4 = 1 :=
  le_antisymm (by simpa using maxNonclassicalMOQLS_le_sub_three 4)
    QuantumLatinSquareOn.one_le_maxNonclassicalMOQLS_four

end MainTheorem

/-! ### Projective plane and deficiency-three MOLS non-existence bridge -/

section ProjectivePlaneBridge

/-- If `n ≥ 2`, `n ≠ 4`, and no finite projective plane of order `n` exists, then there is no set
of `n - 3` mutually orthogonal Latin squares of order `n`. -/
theorem not_exists_mols_sub_three_of_not_existsFiniteProjectivePlane {n : ℕ} (hn2 : 2 ≤ n)
    (hne4 : n ≠ 4) (hPP : ¬ Configuration.ExistsFiniteProjectivePlane n) :
    ¬ ∃ F : Fin (n - 3) → LatinSquare (Fin n), LatinSquare.AreMutuallyOrthogonal F := by
  rintro ⟨F, hF⟩
  obtain ⟨G, hG, -⟩ := exists_extend_mols_sub_three hne4 hF
  exact hPP (((Configuration.tfae_exists_finiteAffinePlane_finiteProjectivePlane_completeMOLS
    hn2).out 2 3).mpr ((LatinSquare.existsCompleteMOLS_iff).mpr ⟨G, hG⟩))

/-- Non-existence of a finite projective plane of order `10` implies that no `7` mutually
orthogonal Latin squares of order `10` exist. -/
theorem not_exists_seven_mols_ten_of_not_existsFiniteProjectivePlane
    (hPP10 : ¬ Configuration.ExistsFiniteProjectivePlane 10) :
    ¬ ∃ F : Fin 7 → LatinSquare (Fin 10), LatinSquare.AreMutuallyOrthogonal F := by
  simpa using not_exists_mols_sub_three_of_not_existsFiniteProjectivePlane (n := 10)
    (by decide) (by decide) hPP10

end ProjectivePlaneBridge

end Papers.arxiv_2607_12933
