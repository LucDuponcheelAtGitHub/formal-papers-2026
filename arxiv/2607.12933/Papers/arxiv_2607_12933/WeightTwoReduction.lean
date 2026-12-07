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

public import PaperLib.Combinatorics.LatinSquare.MolsCompletion
public import PaperLib.Combinatorics.LatinSquare.Quantum.Sudoku

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shrikhande MOLS Completion and Weight-Two Unitary Reduction

This module formalizes the two technical ingredients for classicality of `(n - 2)`-MOQLS
(`arXiv:2607.12933v2`, Section 3):

1. **Shrikhande completion and standard-form classical mates**: extending `(n - 3)`-MOLS (`n ≠ 4`)
   and `(n - 2)`-MOLS to `(n - 1)`-MOLS (`exists_extend_mols_sub_three`,
   `exists_extend_mols_sub_two`), and finding a standard-form classical mate for `|α| - 2`
   weight-one MOQLS in standard form (`exists_classical_mate_isStandardFormAt_sub_two`).
2. **Weight-two unitary reduction**: orthogonality support dichotomy
   (`vecSupport_eq_pair_or_disjoint_of_inner_eq_zero`), local 2D unitary `weightTwoUnitary`,
   single-step reduction `weightTwoStep`, and iterated reduction (`exists_weight_one_reduction`,
   `exists_isClassical_orthogonal_of_vecWeight_le_two`, `exists_weight_one_reduction_pinned`).

All declarations are proved unconditionally under standard Lean axioms.

## Source correspondence (`arXiv:2607.12933v2`)

- Section 3, completion theorem and remark (`large_sets_of_MOQLS.tex`, lines 252–256):
  `exists_extend_mols_sub_three`, `exists_extend_mols_sub_two`,
  `exists_classical_mate_isStandardFormAt_sub_two`.
- Section 3, weight-two reduction lemma (`large_sets_of_MOQLS.tex`, lines 258–268):
  `vecSupport_eq_pair_or_disjoint_of_inner_eq_zero`, `weightTwoUnitary`, `weightTwoStep`,
  `exists_weight_one_reduction`, `exists_isClassical_orthogonal_of_vecWeight_le_two`,
  `exists_weight_one_reduction_pinned`.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate

namespace Papers.arxiv_2607_12933

/-! ### Shrikhande completion and standard-form classical mates -/

section ShrikhandeAndMate

/-- Shrikhande's completion theorem on `Fin n`: any family of `n - 3` mutually orthogonal Latin
squares of order `n ≠ 4` extends to a complete family of `n - 1` mutually orthogonal Latin
squares. -/
theorem exists_extend_mols_sub_three {n : ℕ} (hne4 : n ≠ 4)
    {F : Fin (n - 3) → LatinSquare (Fin n)} (hF : LatinSquare.AreMutuallyOrthogonal F) :
    ∃ G : Fin (n - 1) → LatinSquare (Fin n),
      LatinSquare.AreMutuallyOrthogonal G ∧ ∀ r : Fin (n - 3), G ⟨r.1, by omega⟩ = F r := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨G', hG', hExt⟩ := LatinSquare.exists_extend_mols_sub_three_to_sub_one (α := Fin n)
    (by rwa [hcard]) (F := fun r ↦ F (r.cast (by rw [hcard])))
    (fun _ _ hrs ↦ hF fun h ↦ hrs (Fin.ext (by simpa using congrArg Fin.val h)))
  exact ⟨fun k ↦ G' (k.cast (by rw [hcard])),
    fun _ _ hjk ↦ hG' fun h ↦ hjk (Fin.ext (by simpa using congrArg Fin.val h)),
    fun r ↦ by simpa using hExt (r.cast (by rw [hcard]))⟩

/-- Deficiency-one MOLS completion on `Fin n`: any family of `n - 2` mutually orthogonal Latin
squares of order `n` extends to a complete family of `n - 1` mutually orthogonal Latin squares. -/
theorem exists_extend_mols_sub_two {n : ℕ}
    {F : Fin (n - 2) → LatinSquare (Fin n)} (hF : LatinSquare.AreMutuallyOrthogonal F) :
    ∃ G : Fin (n - 1) → LatinSquare (Fin n),
      LatinSquare.AreMutuallyOrthogonal G ∧ ∀ r : Fin (n - 2), G ⟨r.1, by omega⟩ = F r := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨G', hG', hExt⟩ := LatinSquare.exists_extend_mols_sub_two_to_sub_one (α := Fin n)
    (F := fun r ↦ F (r.cast (by rw [hcard])))
    (fun _ _ hrs ↦ hF fun h ↦ hrs (Fin.ext (by simpa using congrArg Fin.val h)))
  exact ⟨fun k ↦ G' (k.cast (by rw [hcard])),
    fun _ _ hjk ↦ hG' fun h ↦ hjk (Fin.ext (by simpa using congrArg Fin.val h)),
    fun r ↦ by simpa using hExt (r.cast (by rw [hcard]))⟩

/-- Given `|α| - 2` mutually orthogonal quantum Latin squares on a finite carrier `α` with
`|α| ≥ 2` that are all in standard form at row `i₀` and have entry weight `1` everywhere, there
exists a classical Latin square `M` in standard form at `i₀` that is orthogonal to every `F r` and
avoids `j` and every support `vecSupport (F r i j)` at all rows `i ≠ i₀`. -/
theorem exists_classical_mate_isStandardFormAt_sub_two {α : Type*} [Fintype α]
    (hn : 2 ≤ Fintype.card α) (i₀ : α)
    {F : Fin (Fintype.card α - 2) → QuantumLatinSquareOn α}
    (hF : QuantumLatinSquareOn.AreMutuallyOrthogonal F) (hStd : ∀ r, (F r).IsStandardFormAt i₀)
    (hw : ∀ r i j, QuantumLatinSquareOn.vecWeight (F r i j) = 1) :
    ∃ M : LatinSquare α, (∀ y : α, M i₀ y = y) ∧
      (∀ r, (F r).Orthogonal (QuantumLatinSquareOn.ofLatinSquare M)) ∧
      ∀ {i : α}, i ≠ i₀ → ∀ j : α,
        M i j ≠ j ∧ ∀ r, M i j ∉ QuantumLatinSquareOn.vecSupport (F r i j) := by
  classical
  choose L₀ c hLc using fun r i j ↦
    (QuantumLatinSquareOn.vecWeight_eq_one_iff ((F r).norm_apply i j)).mp (hw r i j)
  have hphase_ne : ∀ {c₁ c₂ : Circle} {k : α},
      inner ℂ ((c₁ : ℂ) • EuclideanSpace.basisFun α ℂ k)
        ((c₂ : ℂ) • EuclideanSpace.basisFun α ℂ k) ≠ 0 := fun {c₁ c₂ k} ↦ by
    rw [inner_smul_left, inner_smul_right, (by simp : inner ℂ
      (EuclideanSpace.basisFun α ℂ k) (EuclideanSpace.basisFun α ℂ k) = 1), mul_one]
    exact mul_ne_zero (star_ne_zero.mpr c₁.coe_ne_zero) c₂.coe_ne_zero
  let L : Fin (Fintype.card α - 2) → LatinSquare α := fun r ↦
    ⟨L₀ r, fun i ↦ Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦ by
        by_contra hne; have h0 := (F r).inner_row_eq_zero (i := i) hne
        rw [hLc r i j₁, hLc r i j₂, hj] at h0; exact hphase_ne h0,
      fun j ↦ Finite.injective_iff_bijective.mp fun i₁ i₂ hi ↦ by
        by_contra hne; have h0 := (F r).inner_col_eq_zero (j := j) hne
        rw [hLc r i₁ j, hLc r i₂ j, hi] at h0; exact hphase_ne h0⟩
  have hofL : ∀ r, QuantumLatinSquareOn.ofLatinSquare (L r) =
      (F r).isotopicMap (Equiv.refl α) (Equiv.refl α)
        (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)) (fun i j ↦ (c r i j)⁻¹) := fun r ↦ by
    refine QuantumLatinSquareOn.ext fun i j ↦ ?_
    rw [QuantumLatinSquareOn.ofLatinSquare_apply, QuantumLatinSquareOn.isotopicMap_apply]
    simp [L, hLc r i j, smul_smul, (c r i j).coe_ne_zero]
  have hF_from_L : ∀ r, F r =
      (QuantumLatinSquareOn.ofLatinSquare (L r)).isotopicMap (Equiv.refl α) (Equiv.refl α)
        (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)) (c r) := fun r ↦ by
    refine QuantumLatinSquareOn.ext fun i j ↦ ?_
    rw [QuantumLatinSquareOn.isotopicMap_apply, QuantumLatinSquareOn.ofLatinSquare_apply]
    simp [L, hLc r i j]
  have hL_orth : LatinSquare.AreMutuallyOrthogonal L :=
    QuantumLatinSquareOn.areMutuallyOrthogonal_ofLatinSquare_iff.mp <| by
      simpa only [← hofL] using hF.isotopicMap (Equiv.refl α) (Equiv.refl α)
        (fun _ ↦ LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)) (fun r i j ↦ (c r i j)⁻¹)
  have hL_std : ∀ r y, L r i₀ y = y := fun r y ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ α ↦ v y)
      (QuantumLatinSquareOn.isStandardFormAt_iff.mp (hStd r) y)
    rw [hLc r i₀ y, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, PiLp.single_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at h0
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim), mul_zero] at h0
    exact one_ne_zero h0.symm
  obtain ⟨M, hM_orth, hM_row⟩ :=
    LatinSquare.exists_orthogonal_mate_reducedRow_of_card_sub_two hn i₀ hL_orth hL_std
  refine ⟨M, hM_row, fun r ↦ ?_, fun {i} hi j ↦ ?_⟩
  · have hM_iso : QuantumLatinSquareOn.ofLatinSquare M =
        (QuantumLatinSquareOn.ofLatinSquare M).isotopicMap (Equiv.refl α) (Equiv.refl α)
          (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)) (fun _ _ ↦ 1) := by
      refine QuantumLatinSquareOn.ext fun x y ↦ ?_
      rw [QuantumLatinSquareOn.isotopicMap_apply, QuantumLatinSquareOn.ofLatinSquare_apply]; simp
    rw [hF_from_L r, hM_iso]
    exact (QuantumLatinSquareOn.orthogonal_ofLatinSquare_iff.mpr (hM_orth r)).isotopicMap
      (Equiv.refl α) (Equiv.refl α) (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      (c r) (fun _ _ ↦ 1)
  · refine ⟨fun hMj ↦ hi (M.col_injective j (hMj.trans (hM_row j).symm)), fun r hmem ↦ ?_⟩
    have hsupp : QuantumLatinSquareOn.vecSupport (F r i j) = {L r i j} := by
      change QuantumLatinSquareOn.vecSupport (F r i j) = {L₀ r i j}
      rw [hLc r i j, QuantumLatinSquareOn.vecSupport_smul_circle,
        QuantumLatinSquareOn.vecSupport_basisFun]
    rw [hsupp, Finset.mem_singleton] at hmem
    exact hi (congrArg Prod.fst ((LatinSquare.orthogonal_iff_injective.mp (hM_orth r))
      (a₁ := (i, j)) (a₂ := (i₀, M i j))
      (Prod.ext (hmem.symm.trans (hL_std r (M i j)).symm) (hM_row (M i j)).symm)))

end ShrikhandeAndMate

/-! ### Weight-two unitary reduction (`lem:weight2`) -/

section WeightTwoReduction

/-- If `u` has support `{a, b}` (`a ≠ b`), `v` has weight at most `2`, and `inner ℂ u v = 0`,
then either `v` has the same support `{a, b}` or its support is disjoint from `{a, b}`. -/
theorem vecSupport_eq_pair_or_disjoint_of_inner_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {u v : EuclideanSpace ℂ α} {a b : α} (hab : a ≠ b)
    (hu : QuantumLatinSquareOn.vecSupport u = {a, b})
    (hv : QuantumLatinSquareOn.vecWeight v ≤ 2) (hinner : inner ℂ u v = 0) :
    QuantumLatinSquareOn.vecSupport v = {a, b} ∨
      Disjoint (QuantumLatinSquareOn.vecSupport v) {a, b} := by
  have hinter_ne_one : (QuantumLatinSquareOn.vecSupport v ∩ {a, b}).card ≠ 1 := fun hcard1 ↦ by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
    have hsum := QuantumLatinSquareOn.inner_eq_sum_inter_vecSupport u v
    rw [hinner, hu, Finset.inter_comm, hk, Finset.sum_singleton] at hsum
    rcases Finset.mem_inter.mp (hk ▸ Finset.mem_singleton_self k) with ⟨hkv, hku⟩
    rcases mul_eq_zero.mp hsum.symm with hu0 | hv0
    · exact (QuantumLatinSquareOn.mem_vecSupport.mp (hu ▸ hku)) (star_eq_zero.mp hu0)
    · exact (QuantumLatinSquareOn.mem_vecSupport.mp hkv) hv0
  have hsub : QuantumLatinSquareOn.vecSupport v ∩ {a, b} ⊆ {a, b} := Finset.inter_subset_right
  have hpair_card : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  rcases Nat.lt_or_eq_of_le ((Finset.card_le_card hsub).trans_eq hpair_card) with hlt | heq2
  · have hzero : (QuantumLatinSquareOn.vecSupport v ∩ {a, b}).card = 0 := by omega
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty] at hzero; exact Or.inr hzero
  · have hcard_v : (QuantumLatinSquareOn.vecSupport v).card ≤ 2 := by
      simpa only [QuantumLatinSquareOn.vecWeight_def] using hv
    exact Or.inl (Finset.eq_of_subset_of_card_le
      ((Finset.eq_of_subset_of_card_le hsub (by rw [heq2, hpair_card])) ▸
        Finset.inter_subset_left) (hpair_card ▸ hcard_v)).symm

private lemma inner_basisFun_left {α : Type*} [Fintype α] (k : α) (v : EuclideanSpace ℂ α) :
    inner ℂ (EuclideanSpace.basisFun α ℂ k) v = v k := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single k
    (fun x _ hxk ↦ by simp [EuclideanSpace.basisFun_apply, hxk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [EuclideanSpace.basisFun_apply, RCLike.inner_apply]

private lemma vec_apply_eq_zero_of_not_mem {α : Type*} [Fintype α] [DecidableEq α]
    {u₀ : EuclideanSpace ℂ α} {a b k : α}
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) (hka : k ≠ a) (hkb : k ≠ b) :
    u₀ k = 0 := by
  by_contra hne
  have hk := QuantumLatinSquareOn.mem_vecSupport.mpr hne
  rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hk; exact hk.elim hka hkb

private lemma sum_eq_add_pair {α R : Type*} [Fintype α] [AddCommMonoid R]
    {a b : α} (hab : a ≠ b) (f : α → R) (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : α, f k = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ _) (s₁ := ({a, b} : Finset α)) fun k _ hk ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hf k hk.1 hk.2,
    Finset.sum_pair hab]

private noncomputable def weightTwoOrthVec {α : Type*} [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (a b : α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun k : α ↦
    if k = a then - starRingEnd ℂ (u₀ b) else if k = b then starRingEnd ℂ (u₀ a) else 0)

private noncomputable def weightTwoBasisVec {α : Type*} [Fintype α] [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (a b k : α) : EuclideanSpace ℂ α :=
  if k = a then u₀ else if k = b then weightTwoOrthVec u₀ a b else EuclideanSpace.basisFun α ℂ k

private lemma orthonormal_weightTwoBasisVec {α : Type*} [Fintype α] [DecidableEq α]
    {u₀ : EuclideanSpace ℂ α} (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) :
    Orthonormal ℂ (weightTwoBasisVec u₀ a b) := by
  have hu_sq : ‖u₀ a‖ ^ 2 + ‖u₀ b‖ ^ 2 = 1 := by
    have hn : ‖u₀‖ ^ 2 = 1 := by rw [hu₀]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, sum_eq_add_pair hab _ fun k hka hkb ↦ by
      rw [show u₀.ofLp k = u₀ k from rfl, vec_apply_eq_zero_of_not_mem hsupp hka hkb,
        norm_zero, zero_pow two_ne_zero]] at hn
    exact hn
  have hnorm₁ : ‖weightTwoOrthVec u₀ a b‖ = 1 := by
    have hv_sq : ‖weightTwoOrthVec u₀ a b‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, sum_eq_add_pair hab _ fun k hka hkb ↦ by
        change ‖weightTwoOrthVec u₀ a b k‖ ^ 2 = 0; simp [weightTwoOrthVec, hka, hkb]]
      simpa [weightTwoOrthVec, hab.symm, norm_neg, RingHomIsometric.norm_map, add_comm] using hu_sq
    nlinarith [norm_nonneg (weightTwoOrthVec u₀ a b)]
  have h01 : inner ℂ u₀ (weightTwoOrthVec u₀ a b) = 0 := by
    rw [PiLp.inner_apply, sum_eq_add_pair hab _ fun k hka hkb ↦ by
      rw [show u₀.ofLp k = u₀ k from rfl, vec_apply_eq_zero_of_not_mem hsupp hka hkb,
        inner_zero_left]]
    simp only [weightTwoOrthVec, hab.symm, ↓reduceIte, RCLike.inner_apply, starRingEnd_apply]; ring
  have hright : ∀ (v : EuclideanSpace ℂ α) (k : α),
      inner ℂ v (EuclideanSpace.basisFun α ℂ k) = starRingEnd ℂ (v k) := fun v k ↦ by
    rw [← inner_conj_symm, inner_basisFun_left]
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · dsimp only [weightTwoBasisVec]; split_ifs
    · exact hu₀
    · exact hnorm₁
    · exact (EuclideanSpace.basisFun α ℂ).orthonormal.1 k
  · dsimp only [weightTwoBasisVec]
    by_cases hk₁a : k₁ = a
    · subst hk₁a; simp only [↓reduceIte, hne.symm]; split_ifs with hk₂b
      · exact h01
      · rw [hright, vec_apply_eq_zero_of_not_mem hsupp hne.symm hk₂b, map_zero]
    · by_cases hk₁b : k₁ = b
      · subst hk₁b; simp only [hab.symm, ↓reduceIte]; split_ifs with hk₂a hk₂b
        · rw [← inner_conj_symm, h01, map_zero]
        · exact absurd hk₂b hne.symm
        · rw [hright]; simp [weightTwoOrthVec, hk₂a, hne.symm]
      · simp only [hk₁a, ↓reduceIte, hk₁b]; split_ifs with hk₂a hk₂b
        · rw [inner_basisFun_left, vec_apply_eq_zero_of_not_mem hsupp hk₁a hk₁b]
        · rw [inner_basisFun_left]; simp [weightTwoOrthVec, hk₁a, hk₁b]
        · exact (EuclideanSpace.basisFun α ℂ).orthonormal.2 hne

private noncomputable def weightTwoBasis {α : Type*} [Fintype α] [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) :
    OrthonormalBasis α ℂ (EuclideanSpace ℂ α) :=
  have horth := orthonormal_weightTwoBasisVec hu₀ hab hsupp
  OrthonormalBasis.mk horth (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card horth.linearIndependent).trans finrank_euclideanSpace.symm)).ge

/-- Unitary equivalence on `EuclideanSpace ℂ α` sending a unit vector `u₀` of support `{a, b}`
(`a ≠ b`) to `EuclideanSpace.basisFun α ℂ a`, its orthogonal partner in `span {e_a, e_b}` to
`EuclideanSpace.basisFun α ℂ b`, and fixing all other standard basis vectors `e_k`
(`k ≠ a, k ≠ b`). -/
noncomputable def weightTwoUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (weightTwoBasis u₀ hu₀ hab hsupp).equiv (EuclideanSpace.basisFun α ℂ) (Equiv.refl α)

/-- `weightTwoUnitary` sends `u₀` to the standard basis vector `EuclideanSpace.basisFun α ℂ a`. -/
theorem weightTwoUnitary_apply_self {α : Type*} [Fintype α] [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) :
    weightTwoUnitary u₀ hu₀ hab hsupp u₀ = EuclideanSpace.basisFun α ℂ a := by
  have hb : weightTwoBasis u₀ hu₀ hab hsupp a = u₀ := by
    rw [weightTwoBasis, OrthonormalBasis.coe_mk]; simp [weightTwoBasisVec]
  rw [weightTwoUnitary]; conv_lhs => arg 2; rw [← hb]
  rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]

/-- `weightTwoUnitary` maps `span {e_a, e_b}` into itself (`vecSupport v ⊆ {a, b}`). -/
theorem vecSupport_weightTwoUnitary_subset {α : Type*} [Fintype α] [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) {v : EuclideanSpace ℂ α}
    (hv : QuantumLatinSquareOn.vecSupport v ⊆ {a, b}) :
    QuantumLatinSquareOn.vecSupport (weightTwoUnitary u₀ hu₀ hab hsupp v) ⊆ {a, b} := by
  intro k hk; by_contra hk_not
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  have hb : weightTwoBasis u₀ hu₀ hab hsupp k = EuclideanSpace.basisFun α ℂ k := by
    rw [weightTwoBasis, OrthonormalBasis.coe_mk]; simp [weightTwoBasisVec, hk_not.1, hk_not.2]
  have hfix : weightTwoUnitary u₀ hu₀ hab hsupp (EuclideanSpace.basisFun α ℂ k) =
      EuclideanSpace.basisFun α ℂ k := by
    rw [weightTwoUnitary]; conv_lhs => arg 2; rw [← hb]
    rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  have hvk : v k = 0 := by_contra fun hne ↦ by
    have hmem := hv (QuantumLatinSquareOn.mem_vecSupport.mpr hne)
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.elim hk_not.1 hk_not.2
  exact QuantumLatinSquareOn.mem_vecSupport.mp hk <| by
    rw [← inner_basisFun_left, ← hfix, LinearIsometryEquiv.inner_map_map, inner_basisFun_left, hvk]

/-- Any unit vector `v` with support `{a, b}` orthogonal to `u₀` is sent by `weightTwoUnitary` to
a weight-one vector supported on `{b}`. -/
theorem vecSupport_weightTwoUnitary_of_inner_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (u₀ : EuclideanSpace ℂ α) (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b}) {v : EuclideanSpace ℂ α}
    (hv_norm : ‖v‖ = 1) (hv_supp : QuantumLatinSquareOn.vecSupport v = {a, b})
    (hinner : inner ℂ u₀ v = 0) :
    QuantumLatinSquareOn.vecSupport (weightTwoUnitary u₀ hu₀ hab hsupp v) = {b} := by
  have hsub := vecSupport_weightTwoUnitary_subset u₀ hu₀ hab hsupp hv_supp.subset
  have ha0 : (weightTwoUnitary u₀ hu₀ hab hsupp v) a = 0 := by
    rw [← inner_basisFun_left, ← weightTwoUnitary_apply_self u₀ hu₀ hab hsupp,
      LinearIsometryEquiv.inner_map_map, hinner]
  refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨QuantumLatinSquareOn.vecSupport_nonempty_of_norm_eq_one
      (by simpa [LinearIsometryEquiv.norm_map] using hv_norm), fun k hk ↦ ?_⟩
  have hmem := hsub hk; rw [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.elim (fun h ↦ absurd (h ▸ ha0) (QuantumLatinSquareOn.mem_vecSupport.mp hk)) id

private lemma inner_stepVec_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {u₀ x y : EuclideanSpace ℂ α} (hu₀ : ‖u₀‖ = 1) {a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport u₀ = {a, b})
    (hx : QuantumLatinSquareOn.vecWeight x ≤ 2) (hy : QuantumLatinSquareOn.vecWeight y ≤ 2)
    (hxy : inner ℂ x y = 0) :
    let U := weightTwoUnitary u₀ hu₀ hab hsupp
    inner ℂ (if QuantumLatinSquareOn.vecSupport x = {a, b} then U x else x)
      (if QuantumLatinSquareOn.vecSupport y = {a, b} then U y else y) = 0 := by
  intro U
  by_cases hsx : QuantumLatinSquareOn.vecSupport x = {a, b} <;>
    by_cases hsy : QuantumLatinSquareOn.vecSupport y = {a, b}
  · simp only [hsx, hsy, ↓reduceIte, U, LinearIsometryEquiv.inner_map_map, hxy]
  · simp only [hsx, hsy, ↓reduceIte]
    have hdisj := (vecSupport_eq_pair_or_disjoint_of_inner_eq_zero hab hsx hy hxy).resolve_left hsy
    exact QuantumLatinSquareOn.inner_eq_zero_of_disjoint_vecSupport <|
      Disjoint.mono_left (vecSupport_weightTwoUnitary_subset u₀ hu₀ hab hsupp hsx.subset) hdisj.symm
  · simp only [hsx, hsy, ↓reduceIte]
    have hyx : inner ℂ y x = 0 := by rw [← inner_conj_symm, hxy, map_zero]
    have hdisj := (vecSupport_eq_pair_or_disjoint_of_inner_eq_zero hab hsy hx hyx).resolve_left hsx
    exact QuantumLatinSquareOn.inner_eq_zero_of_disjoint_vecSupport <|
      Disjoint.mono_right (vecSupport_weightTwoUnitary_subset u₀ hu₀ hab hsupp hsy.subset) hdisj
  · simp only [hsx, hsy, ↓reduceIte, hxy]

/-- Single-step weight-two reduction of a quantum Latin square `Ψ` of maximum entry weight at most
`2`: applies `weightTwoUnitary` at `(i₀, j₀)` simultaneously to all entries of `Ψ` whose support is
`{a, b}`, leaving all other entries unchanged. -/
noncomputable def weightTwoStep {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2)
    (i₀ j₀ a b : α) (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i₀ j₀) = {a, b}) :
    QuantumLatinSquareOn α where
  toFun i j :=
    if QuantumLatinSquareOn.vecSupport (Ψ i j) = {a, b} then
      weightTwoUnitary (Ψ i₀ j₀) (Ψ.norm_apply i₀ j₀) hab hsupp (Ψ i j)
    else Ψ i j
  row_orthonormal i := ⟨fun j ↦ by dsimp only; split_ifs <;> simp [Ψ.norm_apply],
    fun j₁ j₂ hj ↦ inner_stepVec_eq_zero (Ψ.norm_apply i₀ j₀) hab hsupp (hw i j₁) (hw i j₂)
      (Ψ.inner_row_eq_zero hj)⟩
  col_orthonormal j := ⟨fun i ↦ by dsimp only; split_ifs <;> simp [Ψ.norm_apply],
    fun i₁ i₂ hi ↦ inner_stepVec_eq_zero (Ψ.norm_apply i₀ j₀) hab hsupp (hw i₁ j) (hw i₂ j)
      (Ψ.inner_col_eq_zero hi)⟩

/-- Definitional unfolding of the underlying entry function of `weightTwoStep`. -/
theorem weightTwoStep_def {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2)
    (i₀ j₀ a b : α) (hab : a ≠ b) (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i₀ j₀) = {a, b}) :
    (weightTwoStep Ψ hw i₀ j₀ a b hab hsupp).toFun = fun i j ↦
      if QuantumLatinSquareOn.vecSupport (Ψ i j) = {a, b} then
        weightTwoUnitary (Ψ i₀ j₀) (Ψ.norm_apply i₀ j₀) hab hsupp (Ψ i j) else Ψ i j := by
  unfold weightTwoStep; rfl

/-- Entrywise evaluation of `weightTwoStep`. -/
@[simp]
theorem weightTwoStep_apply {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2)
    (i₀ j₀ a b : α) (hab : a ≠ b) (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i₀ j₀) = {a, b})
    (i j : α) :
    weightTwoStep Ψ hw i₀ j₀ a b hab hsupp i j =
      if QuantumLatinSquareOn.vecSupport (Ψ i j) = {a, b} then
        weightTwoUnitary (Ψ i₀ j₀) (Ψ.norm_apply i₀ j₀) hab hsupp (Ψ i j) else Ψ i j := by
  unfold weightTwoStep; rfl

/-- `weightTwoStep` never enlarges coordinate supports, fixes all weight-one entries, maps
`(i₀, j₀)` to `|a⟩`, maps entries of support `{a, b}` orthogonal to `Ψ i₀ j₀` to support `{b}`,
preserves orthogonality with arbitrary mates `Φ`, and strictly decreases the count of weight-two
cells. -/
theorem weightTwoStep_props {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2)
    (i₀ j₀ a b : α) (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i₀ j₀) = {a, b}) :
    let Ψ₁ := weightTwoStep Ψ hw i₀ j₀ a b hab hsupp
    (∀ i j, QuantumLatinSquareOn.vecSupport (Ψ₁ i j) ⊆ QuantumLatinSquareOn.vecSupport (Ψ i j)) ∧
      (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ₁ i j) ≤ 2) ∧
      (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) = 1 → Ψ₁ i j = Ψ i j) ∧
      Ψ₁ i₀ j₀ = EuclideanSpace.basisFun α ℂ a ∧
      (∀ i j, QuantumLatinSquareOn.vecSupport (Ψ i j) = {a, b} →
        inner ℂ (Ψ i₀ j₀) (Ψ i j) = 0 → QuantumLatinSquareOn.vecSupport (Ψ₁ i j) = {b}) ∧
      (∀ Φ : QuantumLatinSquareOn α, Ψ.Orthogonal Φ → Ψ₁.Orthogonal Φ) ∧
      (Finset.univ.filter fun p : α × α ↦
        QuantumLatinSquareOn.vecWeight (Ψ₁ p.1 p.2) = 2).card <
        (Finset.univ.filter fun p : α × α ↦
          QuantumLatinSquareOn.vecWeight (Ψ p.1 p.2) = 2).card := by
  intro Ψ₁
  have hsub : ∀ i j, QuantumLatinSquareOn.vecSupport (Ψ₁ i j) ⊆
      QuantumLatinSquareOn.vecSupport (Ψ i j) := fun i j ↦ by
    dsimp only [Ψ₁]; rw [weightTwoStep_apply]; split_ifs with h
    · rw [h]; exact vecSupport_weightTwoUnitary_subset _ (Ψ.norm_apply i₀ j₀) hab hsupp h.subset
    · exact Finset.Subset.rfl
  have hself : Ψ₁ i₀ j₀ = EuclideanSpace.basisFun α ℂ a := by
    simp only [Ψ₁, weightTwoStep_apply, hsupp, ↓reduceIte, weightTwoUnitary_apply_self]
  refine ⟨hsub, fun i j ↦ ?_, fun i j h1 ↦ ?_, hself, fun i j hij hin ↦ ?_, fun Φ hΦ ↦ ?_, ?_⟩
  · have hwi := hw i j; rw [QuantumLatinSquareOn.vecWeight_def] at hwi ⊢
    exact (Finset.card_le_card (hsub i j)).trans hwi
  · have hne : QuantumLatinSquareOn.vecSupport (Ψ i j) ≠ {a, b} := fun heq ↦ by
      have hc : QuantumLatinSquareOn.vecWeight (Ψ i j) = 2 := by
        rw [QuantumLatinSquareOn.vecWeight_def, heq, Finset.card_pair hab]
      omega
    simp only [Ψ₁, weightTwoStep_apply, hne, ↓reduceIte]
  · simp only [Ψ₁, weightTwoStep_apply, hij, ↓reduceIte]
    exact vecSupport_weightTwoUnitary_of_inner_eq_zero _ (Ψ.norm_apply i₀ j₀) hab hsupp
      (Ψ.norm_apply i j) hij hin
  · refine QuantumLatinSquareOn.orthogonal_of_orthogonal_of_inner_eq_zero hΦ fun i₁ j₁ _ _ _ h0 ↦ ?_
    simp only [Ψ₁, weightTwoStep_apply]
    exact inner_stepVec_eq_zero (Ψ.norm_apply i₀ j₀) hab hsupp (hw i₁ j₁) (hw _ _) h0
  · refine Finset.card_lt_card <| (Finset.ssubset_iff_of_subset ?_).mpr ⟨(i₀, j₀), ?_, ?_⟩
    · intro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hle := Finset.card_le_card (hsub i j); have hwi := hw i j
      rw [QuantumLatinSquareOn.vecWeight_def] at hp hwi ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuantumLatinSquareOn.vecWeight_def,
        hsupp, Finset.card_pair hab]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hself,
        QuantumLatinSquareOn.vecWeight_basisFun]; decide

private theorem exists_weight_one_reduction_aux {α : Type*} [Fintype α] :
    ∀ (k : ℕ) (Ψ : QuantumLatinSquareOn α),
      (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2) →
      (Finset.univ.filter fun p : α × α ↦ QuantumLatinSquareOn.vecWeight (Ψ p.1 p.2) = 2).card ≤ k →
      ∃ Ψ' : QuantumLatinSquareOn α,
        (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ' i j) = 1) ∧
          (∀ i j, QuantumLatinSquareOn.vecSupport (Ψ' i j) ⊆
            QuantumLatinSquareOn.vecSupport (Ψ i j)) ∧
          (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) = 1 → Ψ' i j = Ψ i j) ∧
          (∀ Φ : QuantumLatinSquareOn α, Ψ.Orthogonal Φ → Ψ'.Orthogonal Φ)
  | 0, Ψ, hw, hk => by
    have hnone := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    refine ⟨Ψ, fun i j ↦ ?_, fun _ _ ↦ Finset.Subset.rfl, fun _ _ _ ↦ rfl, fun _ h ↦ h⟩
    have hne2 : QuantumLatinSquareOn.vecWeight (Ψ i j) ≠ 2 := fun heq ↦
      Finset.notMem_empty _ (hnone ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), heq⟩)
    have hpos := QuantumLatinSquareOn.vecWeight_pos_of_norm_eq_one (Ψ.norm_apply i j)
    have hle := hw i j; omega
  | k + 1, Ψ, hw, hk => by
    classical
    let S := Finset.univ.filter fun p : α × α ↦ QuantumLatinSquareOn.vecWeight (Ψ p.1 p.2) = 2
    by_cases hS : S.card ≤ k
    · exact exists_weight_one_reduction_aux k Ψ hw hS
    · obtain ⟨⟨i₀, j₀⟩, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hw2 : QuantumLatinSquareOn.vecWeight (Ψ i₀ j₀) = 2 := (Finset.mem_filter.mp hp).2
      rw [QuantumLatinSquareOn.vecWeight_def] at hw2
      obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hw2
      let Ψ₁ := weightTwoStep Ψ hw i₀ j₀ a b hab hsupp
      obtain ⟨hsub₁, hw₁, heq₁, -, -, horth₁, hlt⟩ := weightTwoStep_props Ψ hw i₀ j₀ a b hab hsupp
      obtain ⟨Ψ', hw', hsub', heq', horth'⟩ :=
        exists_weight_one_reduction_aux k Ψ₁ hw₁ (Nat.le_of_lt_succ (hlt.trans_le hk))
      refine ⟨Ψ', hw', fun i j ↦ (hsub' i j).trans (hsub₁ i j), fun i j h1 ↦ ?_,
        fun Φ hΦ ↦ horth' Φ (horth₁ Φ hΦ)⟩
      have hstep := heq₁ i j h1
      exact (heq' i j (by rw [hstep]; exact h1)).trans hstep

/-- Any quantum Latin square `Ψ` whose entry weights are all at most `2` can be reduced to a
weight-one quantum Latin square `Ψ'` preserving supports (`vecSupport`), weight-one entries, and
orthogonality with every orthogonal mate `Φ`. -/
theorem exists_weight_one_reduction {α : Type*} [Fintype α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2) :
    ∃ Ψ' : QuantumLatinSquareOn α,
      (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ' i j) = 1) ∧
        (∀ i j, QuantumLatinSquareOn.vecSupport (Ψ' i j) ⊆
          QuantumLatinSquareOn.vecSupport (Ψ i j)) ∧
        (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) = 1 → Ψ' i j = Ψ i j) ∧
        (∀ Φ : QuantumLatinSquareOn α, Ψ.Orthogonal Φ → Ψ'.Orthogonal Φ) := by
  classical
  exact exists_weight_one_reduction_aux _ Ψ hw le_rfl

/-- If every entry of `Ψ` has weight at most `2`, then there exists a classical quantum Latin
square `Ψ'` orthogonal to every orthogonal mate `Φ` of `Ψ`. -/
theorem exists_isClassical_orthogonal_of_vecWeight_le_two {α : Type*} [Fintype α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2) :
    ∃ Ψ' : QuantumLatinSquareOn α,
      Ψ'.IsClassical ∧ ∀ Φ : QuantumLatinSquareOn α, Ψ.Orthogonal Φ → Ψ'.Orthogonal Φ := by
  obtain ⟨Ψ', hw', -, -, horth'⟩ := exists_weight_one_reduction Ψ hw
  exact ⟨Ψ', QuantumLatinSquareOn.isClassical_of_forall_vecWeight_eq_one hw', horth'⟩

/-- Pinned weight-two reduction: starting from a cell `(i₁, j₁)` of support `{a, b}` (`a ≠ b`),
reduces `Ψ` to a weight-one quantum Latin square `Ψ'` with `Ψ' i₁ j₁ = |a⟩`, sending every entry
with support `{a, b}` orthogonal to `Ψ i₁ j₁` to support `{b}`, and preserving supports,
weight-one entries, and orthogonality with all mates. -/
theorem exists_weight_one_reduction_pinned {α : Type*} [Fintype α] [DecidableEq α]
    (Ψ : QuantumLatinSquareOn α) (hw : ∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) ≤ 2)
    {i₁ j₁ a b : α} (hab : a ≠ b)
    (hsupp : QuantumLatinSquareOn.vecSupport (Ψ i₁ j₁) = {a, b}) :
    ∃ Ψ' : QuantumLatinSquareOn α,
      (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ' i j) = 1) ∧
        (∀ i j, QuantumLatinSquareOn.vecSupport (Ψ' i j) ⊆
          QuantumLatinSquareOn.vecSupport (Ψ i j)) ∧
        (∀ i j, QuantumLatinSquareOn.vecWeight (Ψ i j) = 1 → Ψ' i j = Ψ i j) ∧
        (∀ Φ : QuantumLatinSquareOn α, Ψ.Orthogonal Φ → Ψ'.Orthogonal Φ) ∧
        Ψ' i₁ j₁ = EuclideanSpace.basisFun α ℂ a ∧
        (∀ i j, QuantumLatinSquareOn.vecSupport (Ψ i j) = {a, b} →
          inner ℂ (Ψ i₁ j₁) (Ψ i j) = 0 →
          QuantumLatinSquareOn.vecSupport (Ψ' i j) = {b}) := by
  let Ψ₁ := weightTwoStep Ψ hw i₁ j₁ a b hab hsupp
  obtain ⟨hsub₁, hw₁, heq₁, hself, hpair, horth₁, -⟩ :=
    weightTwoStep_props Ψ hw i₁ j₁ a b hab hsupp
  obtain ⟨Ψ', hw', hsub', heq', horth'⟩ := exists_weight_one_reduction Ψ₁ hw₁
  refine ⟨Ψ', hw', fun i j ↦ (hsub' i j).trans (hsub₁ i j), fun i j h1 ↦ ?_,
    fun Φ hΦ ↦ horth' Φ (horth₁ Φ hΦ), ?_, fun i j hij hin ↦ ?_⟩
  · have hstep := heq₁ i j h1; exact (heq' i j (by rw [hstep]; exact h1)).trans hstep
  · exact (heq' i₁ j₁ (by rw [hself, QuantumLatinSquareOn.vecWeight_basisFun])).trans hself
  · have hsupp₁ := hpair i j hij hin
    rw [heq' i j (by rw [QuantumLatinSquareOn.vecWeight_def, hsupp₁, Finset.card_singleton]),
      hsupp₁]

end WeightTwoReduction

end Papers.arxiv_2607_12933
